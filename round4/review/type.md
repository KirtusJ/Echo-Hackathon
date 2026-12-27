# The key and clock type

[Type4.lean](../Type4.lean) reads the static TrueType files already supplied with the [Vermilion collection](../../brand/vermilion/fonts/). The collection includes notices for [Bodoni Moda](../../brand/vermilion/fonts/Bodoni-OFL.txt), [Inter](../../brand/vermilion/fonts/Inter-OFL.txt) and [IBM Plex Mono](../../brand/vermilion/fonts/ibmplexmono-OFL.txt). Each identifies the SIL Open Font License, version 1.1. The renderer reads those files directly.

The Lean decoder resolves Unicode map formats 4 and 12, horizontal advance widths, simple outlines and common XY-offset composites. It constructs implied curve points and subdivides quadratic arcs into short chords. Each oriented segment contributes signed area across the pixel row. Accumulating the differences gives the opacity applied to a 3840 × 2160 RGB24 surface. Coordinates refer to a downward screen axis and a text baseline. The size is the em height in screen pixels. Tracking is extra spacing between characters.

A native trial with Lean 4.19.0 loaded all five files and found all 95 printable ASCII characters in each. I inspected a sample of each face at 87 and 38 pixels per em. A second test drew 100 changing 48-pixel mono strings in 190 ms on the working machine. This measures the text operation alone.

The five faces cover the minus sign, bullet, middle dot, plus-minus, multiplication sign and en and em dashes in this decoder. For arrows and geometric markers, check the exact face with `Type4.has` first. The Inter files have circles, squares and triangles. The long arrow U+27F6 in the stress test rendered as a question mark. Unsupported characters deliberately fall back to that glyph.

The parser assumes trusted inputs. It omits shaping, kerning, ligatures, hinting and variable-axis selection. The area computation approximates curved boundaries with chords and blends directly in display RGB. The trial checked availability and inspected letterforms. It does not prove every glyph, establish optical readability after video compression or certify the parser.
