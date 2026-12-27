# ECHO · Reading the final merge

For input **p = (3, 4)**, the two halves contribute equally at the source. Negate slots 128–255 and the same signed pair appears at the root detail instead. Both runs have 25 units of power because 3² + 4² = 25. All 254 other detail ports are zero in both cases.

The arrows represent contributions to the final output after normalization. They do not represent individual slots or physical paths. The bars show the squared length of each output pair, on a common scale from 0 to 25.

## Why the arrows reverse

The [signed tree](https://github.com/KirtusJ/Echo-Hackathon/blob/50ee6d9ba82a83df9e08894820fd476537bc87b6/Echo/Exact.lean) turns a right child by J(a, b) = (−b, a). The receiver undoes that turn before taking the sum and difference. Seven merges within each half give integer pairs 128p and ±128Jp. Eight splits and eight merges give a final divisor of (√2)¹⁶ = 256. The aligned contributions are therefore L = p/2 and R = ±p/2. The source receives L + R. The root detail receives L − R.

A stronger control negates **all** 256 slots. Every port keeps its original power, yet the active pair becomes (−3, −4). A power chart alone misses that error.

## Reproduce

Run `node check-ports.mjs` in this folder. No dependencies are needed beyond Node. It compares integer merges with a separate sum over path rotations, checks the power ledger at every level, and verifies the SVG labels, arrow shafts and active bar lengths. Both runs together reject 512 whole-slot sign changes, 1,024 coordinate sign changes, 256 sibling swaps, two global sign changes and six deliberately damaged SVGs. The checker tests these cases only.

Run `python draw.py` to regenerate the transparent SVG, the 170 mm vector PDF and the 2,000 pixel paper proof. The tested versions were Python 3.12, ReportLab 4.4.10, fontTools 4.61.1 and PyMuPDF 1.26.6. Keep the adjacent fonts directory in place. The PDF embeds selectable Inter text. The SVG uses outlines with a title and description.

These are calculations under the stipulated receiver rules. They provide no observational evidence for the fictional ontology.
