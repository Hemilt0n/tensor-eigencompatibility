# Application study v0.1: cyclic compatibility-constrained tensor field learning

Exploratory extension of the algebraic manuscript in `paper/main.tex` at repository root. No authorship, license, or priority claim is assigned. The primary objects are the **joint polynomial mode fields**, not arbitrary tensor entries or a complete set of eigenpairs.

## Reproduce

```sh
python -m pip install -r requirements.txt
python experiment.py
pdflatex main.tex
pdflatex main.tex
```

Tested with Python 3, NumPy 2.3.5, SciPy 1.17.0 and scikit-learn 1.8.0. The script fixes the random seeds and limits BLAS threads. It creates `results/trials.csv`, `summary.csv`, `paired.csv`, `checks.csv`. Data are loaded locally by scikit-learn; no download of user data is required. The image data source is UCI Optdigits (DOI 10.24432/C50P49), specifically the 1,797-image subset redistributed by scikit-learn. No raw images or user data are uploaded.

## Results and scope

- Exact observed-mode fiber dimension `(m-1-r) k` for `1 <= r < m`. One missing complete field is identifiable; two missing fields generally are not.
- Coefficient weighted projection and risk; optimal replication allocation for missing tangential component only.
- Joint ridge, independent ridge (shared and per-role penalty), postproject, radial-only, gradient-only, soft, split, adaptive, plug-in, mean-fill. Six-role settings also use true and permuted band-specific models.
- 2,568 method-run records across 16 settings. Synthetic compatible, mismatch, higher-order, band-order and real image-derived response experiments. Table values are means of per-repetition NMSE, not squared errors of pooled predictions.
- Real images are converted to ordered pixel tuples. Partial probes are simulated; no claim of classification accuracy or real sensor acquisition. The full-image oracle has extra data access. Fourier-specific gains are clear on constructed ordered harmonics but not demonstrated relative to permuted bands on the image experiment.
- Incompatible responses can make hard constraints harmful. Validation has no direct information about a completely missing mode. Small state dimensions and repeated real-data splits limit generalization. Unreviewed; independent novelty check remains pending.

`results/summary_compact.csv` and `paired_compact.csv` are rounded display tables from the actual run. `results/checks.csv` is the direct numerical verification. The complete local ZIP contains the original full-precision trial CSV, full summary and paired data, and compiled manuscript; regenerate all numerical records with `experiment.py`.

The repository now also contains the original full-precision `results/trials.csv`, `results/summary.csv` and `results/paired.csv`, verified against the local Git blob hashes. The compiled PDF and ZIP are available as conversation attachments; build the PDF from the tracked TeX source.
