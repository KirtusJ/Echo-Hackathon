# A study of return

Open ECHO-Lab.html in a modern browser. The page includes its own artwork, code, fonts and licence text. It makes no network requests. Its default state is still.

The Notes panel calculates the final mixer from two normalized contributions. The three cases cover no negations, slots 128–255 negated, and all slots negated. It does not recompute the entire tree. Changing cases leaves the decorative surface untouched.

WebGL 2 draws 73,728 triangles per frame. The page requests high-performance rendering and shows the local renderer name in Notes when available. Its rendering preference cannot force GPU availability. The recorded Chromium test used SwiftShader. A 4096 × 4096 PNG export rerenders at full resolution in a separate context with multisampling disabled to reduce peak memory. With WebGL unavailable, the page instead offers four 1100 × 1100 stills with PNG export. Without JavaScript it shows the first plate alone.

## Rebuild and test

From the edition root with Node.js and sharp, run `node web/build.cjs`. It reads the four JPGs in art, the three font families with their licences in fonts, identity/seal.svg and src/plate.js. The output is ECHO-Lab.html.

With Playwright and Chromium installed, run `CHROME=/path/to/chromium node web/check.cjs` in a controlled local environment. This local QA driver uses Chromium's software WebGL option and disables the sandbox for the packaged file. It writes preview images to web. The verified browser run and its limits are recorded in check.log. Mobile results use desktop Chromium at narrow viewport widths.
