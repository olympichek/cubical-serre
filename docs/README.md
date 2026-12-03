# Documentation

The [project README](../README.md) is the site homepage. The build starts from the [Serre module](../src/Serre.lagda.md), whose imports reach every literate Agda module in `src/`. Agda checks the code blocks and links identifiers to their definitions. Pandoc renders each module’s prose, mathematics, and checked code on one page. The site also includes an alphabetical module index and pages for imported library definitions.

From the repository root, run

```sh
python3 docs/build.py
python3 -m http.server --bind 127.0.0.1 --directory _build/html 8000
```

The preview is available at `http://localhost:8000/`. To use an alternate Agda library registry, pass `--library-file PATH` to the build script.

GitHub Actions checks the library and builds the site on pushes and pull requests. Successful builds on `main` publish the documentation to [GitHub Pages](https://olympichek.github.io/cubical-serre/).
