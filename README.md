# Dimensions of Tensor Eigencompatibility Varieties via Cyclic Fourier Decomposition

**[Read the paper (PDF)](paper/main.pdf)**

A matrix has left and right eigenvectors. A higher-order tensor has one set of eigenvectors for each choice of output index. **We determine how many independent parameters these sets can have when they all come from the same tensor.** We also compute the dimension of the tensor directions invisible to every eigenpoint equation and prove that the variety of compatible configurations is rational. The results hold over the complex numbers for every vector dimension $n \ge 2$ and tensor order $m \ge 3$. The main theorem is verified in Lean 4.

For example, a general $3\times3\times3$ tensor gives three sets of seven points in the projective plane. Three freely chosen sets of seven points have 42 parameters. Requiring a single tensor to produce all three leaves a family of dimension **25**.

[Manuscript v0.6](paper/main.tex) · [Proof appendix](paper/appendix.tex) · [Main theorem in Lean](formal/MainTheorem.lean) · [Lean verification guide](formal/README.md)

## Main result

An eigenpoint is an eigenvector up to nonzero scaling. Write $EC_{n,m}$ for the closure of the tuples of unordered eigenpoint sets of general tensors, with one set per output mode. Write $K_{n,m}$ for the common kernel of the linear maps taking a tensor to the coefficients of its eigenpoint equations in every mode. Put

$$
R=\binom{n+m-1}{m}+(m-1)^2\binom{n+m-2}{m},
\qquad
\varepsilon_m=\begin{cases}1 & m\text{ even},\\ 0 & m\text{ odd}.\end{cases}
$$

The dimensions are

$$
\dim K_{n,m}=n^m-R+\varepsilon_m,
\qquad
\dim EC_{n,m}=R-\varepsilon_m-1.
$$

A cyclic Fourier decomposition shows that the joint contractions consist of one homogeneous form and $m-1$ independently realizable tangential fields. In even order, one additional gradient direction disappears from the eigenpoint equations. On a dense open set, interpolation recovers the normalized equation coefficients from unordered eigenpoints. This identifies the function fields of the coefficient model, the eigencompatibility variety, and the analogous Hilbert-scheme closure.

The common-kernel formula answers Abo–Seigal–Sturmfels's Problem 3.8 over $\mathbb{C}$ in the stated range. The dimension formula answers the dimension part of Gesmundo's Problem 11. The scope here is the dimension and birational type of the configuration closure. Abo reported the binary dimension formula in Theorem 5.5, from joint work with Buczyński and Woo. This is a working manuscript awaiting independent peer review and priority verification for the general case. [Abo–Seigal–Sturmfels](https://arxiv.org/abs/1505.05729) · [Gesmundo](https://arxiv.org/abs/2304.10570) · [Abo, Theorem 5.5](https://agates.mimuw.edu.pl/images/notes_and_reports/Abo_Recent_developments_in_the_theory_of_tensor_eigenvectors.pdf#page=8)

## Reproduce the results

**Verify the Lean proof.** With Elan installed, run the following from the repository root. The project pins Lean and mathlib to v4.19.0. The default build checks the proof modules and audits their transitive axiom dependencies against an allowlist of `propext`, `Classical.choice`, and `Quot.sound`.

```sh
cd formal
lake exe cache get
lake build
```

**Compile the paper.** From the repository root, use TeX Live and `latexmk` to build the manuscript with its appendix.

```sh
cd paper
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

**Run the finite-field checks.** From the repository root, use Python 3.10 or later.

```sh
python -m pip install -r requirements.txt
python paper/verify_dimensions.py
```

The script checks 11 unit-root interpolation ranks and 11 triples of joint, wedge, and projective ranks. The dimension table also includes a formula-only evaluation at $(n,m)=(5,6)$. [Interpolation checks](paper/results/interpolation.csv) · [Rank checks](paper/results/contraction_ranks.csv) · [Dimension table](paper/results/dimensions.csv) · [Proof and scope notes](notes/DIMENSION_STATUS_v0.6.md)

## Earlier work

The [v0.5 manuscript](paper/archive/main-v0.5.tex) explores coefficient equations, boundary strata, and multidegrees. Its [verification script](code/verify.py), [results](results/), and [research notes](notes/RESEARCH_STATUS.md) are preserved alongside the [application study](applications/v0.1/README.md) and [earlier research archives](archive/README.md).
