# png-squeeze v2

Squeeze screenshots into the smallest exact PNG, for the make.fun bounty
`png-squeeze-01-run-20261127` (27 November 2026). A Node 22 stdlib-only
entry: it reads PNGs from `MAKEFUN_INPUT_DIR`, writes one exact, smaller
`image.png` per instance to `MAKEFUN_OUTPUT_DIR`.

## How it works

1. **Decode.** A from-scratch PNG decoder (8-bit, colour types 0/2/3/4/6,
   non-interlaced) expands every input to RGBA, including the RGB values of
   fully transparent pixels — exactness is checked per pixel, so nothing is
   ever dropped.
2. **Forms.** Each image is re-expressed in every plausible colour type:
   palette (three index orders: by frequency, by luminance, and a greedy
   nearest-neighbour walk weighted by colour-adjacency frequency), grey,
   grey+alpha, RGB, RGBA, plus a tRNS transparency key when a single fully
   transparent colour exists. Chunk overhead (PLTE/tRNS) is counted in the
   comparison.
3. **Filters.** Every form is tried with fixed filters 0–4, a min-sum
   heuristic, a "pairs" heuristic (fewest distinct adjacent byte pairs),
   and a brute-force per-row filter chosen by a real level-4 deflate cost
   with 32 KiB of context. Candidates are screened with zlib level 6.
4. **Optimal-parse DEFLATE.** The best screened candidate is re-encoded
   with a from-scratch optimal-parse encoder: hash chains, a shortest-path
   DP over a Pareto frontier of matches, length-limited Huffman codes
   (max 15 bits), dynamic headers with RLE code-length codes, and a
   fixed/dynamic/stored choice per 128 KiB block. The parse is first costed
   with fixed Huffman tables, then re-parsed once with dynamic tables from
   the first pass. The runner-up candidate is encoded with zlib level 9
   (default and filtered strategies). The smallest stream wins.
5. **Safety.** Every custom stream is validated by inflating it and
   byte-comparing it to the input; on any failure the encoder falls back
   to the fixed-cost parse, then to zlib level 9. A corrupt stream can
   never be shipped. If an image fails entirely, the entry falls back to
   an exact copy of the input.

Everything is deterministic (no clock, no randomness, no environment
besides the input/output directories) and all file paths are resolved
from the script's own location, never from the working directory.

## Running it

```sh
MAKEFUN_INPUT_DIR=<input dir> MAKEFUN_OUTPUT_DIR=<output dir> node main.ts
```

Practice result (8 instances, kit scorer): **708,698** total points
(mean 708.698), all 8 exact, in **~38 s** — under the 45 s practice
budget for the 60 s grader wall. Per instance: i001 718.370, i002 700.442,
i003 682.609, i004 707.031, i005 742.251, i006 702.928, i007 701.871,
i008 714.083. For comparison, the v1 entry scored 702,508.
