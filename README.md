# Tensor eigencompatibility: cyclic Fourier structure

**Working research draft v0.5 | 2026-12-09 | not submitted or peer reviewed.**

高阶张量特征相容性簇的循环傅里叶结构、维数与定义方程。研究对象为全部输出指标的射影特征方程，而非单个 Z-特征对的数值求解。英文 LaTeX 研究稿、精确计算验证、研究笔记和第四轮研究档案已提交。原本地 Git Bundle 包含编译版 PDF 和完整历史档案。

## Main results / 主要结果

For vector dimension n >= 2, tensor order m >= 3, let s = C(n+m-1,m), k = n C(n+m-2,m-1)-s, e = 1 for even m and 0 otherwise. The manuscript derives:

- Joint contraction rank R = s + (m-1)k, independent Fourier-mode realization and minimum-norm lift.
- Common kernel dimension n^m - R + e, addressing the linear-kernel question in Abo--Seigal--Sturmfels, Problem 3.8.
- Eigencompatibility variety dimension R - e - 1, with a constructive generic interpolation proof transferring the coefficient model to actual eigenpoint configurations.
- Global set-theoretic rank conditions in projective equation-coefficient coordinates, a prime-ideal saturation description, dimensions of zero-block boundary strata, and the diagonal locus.
- A specialization of Binglin Li's known multidegree theorem to the coefficient model.

These are candidate results, not a certified claim of publication priority. The global ideal in the Hilbert/Chow coordinates remains open in this draft. See `notes/RESEARCH_STATUS.md` for scope, corrections and literature audit.

## Layout

```
paper/main.tex           Self-contained English manuscript
paper/main.pdf           Build locally with LaTeX (in the original bundle)
code/verify.py           Exact modular and rational checks
results/*.csv            Fresh v0.5 results
results/run.log          Verification run summary
notes/RESEARCH_STATUS.md Chinese research/status notes and literature
archive/                v4 snapshot and selected earlier research files
requirements.txt         Python dependencies
```

## Reproduce

Python 3.10+ and NumPy/SymPy:

```sh
python -m pip install -r requirements.txt
python code/verify.py
```

Expected: 11 interpolation ranks, 11 pairs of contraction ranks, 140 boundary decisions, 252 rational curve checks, and a counterexample to the maximal-minor-only condition. The modular and rational tests are exact within their stated fields. They do not replace the general proofs. The five-dimensional order-six row is evaluated from the formula, not a dense rank experiment.

Compile with TeX Live or an equivalent distribution:

```sh
cd paper
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

No author name, affiliation, submission or license has been assumed. Decide these before external publication.

## Repository status

This is an authorized upload to the existing public GitHub repository. No license or final authorship has been assigned. The manuscript is unreviewed and publication priority is unverified.

The original local v0.5 Git bundle/ZIP additionally contains the compiled PDF and the complete binary snapshots for v1--v3. The current upload contains the exact TeX source, current verification code/results, and the original v4 archive; see `archive/README.md` for the archive manifest. PDF can be regenerated with the command above.

## Application study v0.1 (2026-12-09)

See [compatibility-constrained tensor field learning](applications/v0.1/README.md) for the new manuscript, exact identifiability and weighted risk results, synthetic/real-image experiments, Python reproduction code, and full-precision numerical records. This is a separate exploratory application study; see its limitations before interpreting performance claims.
