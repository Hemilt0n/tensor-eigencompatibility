# Dimensions of Tensor Eigencompatibility Varieties via Cyclic Fourier Decomposition

**Working manuscript v0.6 | 2026-12-09 | not submitted or peer reviewed**

高阶张量特征相容性簇的循环傅里叶分解与维数。当前论文聚焦公共核、联合缩并的频率结构及特征相容性簇维数，不以机器学习、压缩或数值加速为主要贡献。

## Current manuscript

- [LaTeX manuscript v0.6](paper/main.tex)
- [Exact rank verification](paper/verify_dimensions.py)
- [Joint, wedge, and projective ranks](paper/results/contraction_ranks.csv)
- [Unit-root interpolation checks](paper/results/interpolation.csv)
- [Dimension table](paper/results/dimensions.csv)
- [Proof audit and research scope](notes/DIMENSION_STATUS_v0.6.md)

Let n >= 2 denote the vector-space dimension and m >= 3 the tensor order. Put
`R = binom(n+m-1,m) + (m-1)^2 binom(n+m-2,m)` and let e be 1 for even m, 0 for odd m.

The main theorem gives:

- Common kernel: `dim K_(n,m) = n^m - R + e`.
- Eigencompatibility variety: `dim EC_(n,m) = R - e - 1`.
- The generic coefficient model and the eigenpoint-configuration variety are birational; in particular the latter is rational.

The proof uses independent realization of the cyclic Fourier modes, the quotient by radial vector fields, and a unit-root-grid interpolation argument that recovers a general vector field from its reduced eigenpoint configuration up to scale and radial addition.

The formulas address [Abo–Seigal–Sturmfels, Problem 3.8](https://arxiv.org/abs/1505.05729) and the dimension part of [Gesmundo, Problem 11](https://arxiv.org/abs/2304.10570). The binary dimension formula was already reported by [Abo, Theorem 5.5](https://agates.mimuw.edu.pl/images/notes_and_reports/Abo_Recent_developments_in_the_theory_of_tensor_eigenvectors.pdf), from joint work with Buczynski and Woo. Priority of the general result remains to be independently confirmed.

## Reproduce the focused checks

Python 3.10+ and NumPy/SymPy:

```sh
python -m pip install -r requirements.txt
python paper/verify_dimensions.py
```

The script writes the CSV files to `paper/results/`. Expected output: 11 interpolation checks and 11 triples of joint, wedge, and projective ranks. The calculations are exact over the indicated finite fields. They test the proof; they are not a general proof or a claim of publication priority. The (n,m)=(5,6) row in the paper is evaluated from the formula, not a dense rank computation.

Compile the current manuscript with TeX Live:

```sh
cd paper
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

## Earlier research preserved

- [Broader v0.5 manuscript](paper/archive/main-v0.5.tex): coefficient equations, boundary strata, multidegree and exploratory extensions.
- `code/verify.py`, `results/`, and `notes/RESEARCH_STATUS.md`: historical v0.5 verification and research record.
- [Application study v0.1](applications/v0.1/README.md): separate compatibility-constrained tensor field learning experiments.
- [Earlier research archives](archive/README.md): earlier numerical and algebraic research snapshots.

The earlier work is preserved for research continuity and is not claimed as a result of the focused v0.6 paper.

No final authorship, affiliation, submission, or license is assumed. This is an authorized upload to the existing public GitHub repository, not a peer-reviewed publication. Independent mathematical review and priority verification are outstanding.
