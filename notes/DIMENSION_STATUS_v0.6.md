# Dimension manuscript v0.6 — proof audit and scope

## What changed

The manuscript now concentrates on the common-kernel and dimension problems, with an explicit cyclic Fourier realization proof and the generic reconstruction step. Earlier coefficient-boundary results and applications remain archived rather than being promoted as main contributions.

## Notation and correction

Let n be the vector dimension, m the tensor order, s = binom(n+m-1,m), and k = n binom(n+m-2,m-1) - s. The correct binomial identity is k = (m-1) binom(n+m-2,m), so R = s + (m-1)k = s + (m-1)^2 binom(n+m-2,m). This corrects an erroneous alternative simplification in the preceding discussion; the v0.5 unsimplified formula was unchanged and correct. For (n,m)=(5,6), R=2310 and the dimension is 2308.

## Proof audit

1. The Fourier transform acts on the joint contractions, not on the eigenpoint sets themselves. The zero frequency is the gradient of the common form divided by m. Each nonzero mode is an arbitrary tangential polynomial field; the partially symmetric coefficient tensor gives an explicit right inverse after projection and multiplication by m-1.
2. The radial-field kernel of wedge multiplication is exactly x times a homogeneous polynomial of degree m-2. On the tangential subspace it vanishes; in the gradient subspace it has dimension one for even m and zero for odd m.
3. Projectivizing each coefficient block could in principle cause extra dimension loss. The shared nonzero class of x^T F modulo (x^T x) permits the relative scales to be recovered on a dense open chart. This yields a birational model, not just an upper bound.
4. Generic recovery from actual unordered eigenpoints is proved by the split unit-root grid and interpolation, followed by openness of the rank condition on the locus of simple finite eigenpoint schemes. This justifies the transition from the coefficient model to the configuration variety and avoids assuming generic reconstruction for degenerate schemes.
5. The dimension statement is restricted to m >= 3. The common-kernel formula includes the matrix case m=2, whereas the generic reconstruction and the eigencompatibility dimension formula do not.

## Exact computational checks

The focused script in paper/verify_dimensions.py passed 11 diagonal-grid interpolation checks and 11 triples of joint, wedge, and projective coefficient-map ranks. See paper/results. The rank checks on coefficient maps and projective differentials give finite-field lower bounds for characteristic-zero ranks of the corresponding integer matrices; the proofs supply the upper bounds. The split-grid interpolation test is a finite-field analogue of the characteristic-zero proof. These are not general proofs or independent peer review.

## Literature and priority

- Abo, Seigal and Sturmfels, Eigenconfigurations of Tensors, Contemp. Math. 685 (2017), 1–25; Problem 3.8 and equation (3.11). https://arxiv.org/abs/1505.05729
- Gesmundo, Geometry of Tensors: Open Problems and Research Directions (2023); Section 2.2, Problem 11. https://arxiv.org/abs/2304.10570
- Abo, Recent Developments in the Theory of Tensor Eigenvectors; Theorem 5.5 reports the binary result from joint work with Buczynski and Woo. https://agates.mimuw.edu.pl/images/notes_and_reports/Abo_Recent_developments_in_the_theory_of_tensor_eigenvectors.pdf

The definitions and problem statements have been rechecked against these primary sources. Their projective-dimension convention is translated in the paper. No publication priority is certified. The current paper does not claim to solve the equations part of Problem 11 or determine the global Chow/Hilbert defining ideal. The v0.5 manuscript retains separate coefficient-coordinate results.

## Before external submission

Obtain independent expert review of the proof and verify priority (including relevant recent or unpublished work). Confirm authorship and affiliation. The repository is public, but the manuscript remains an unreviewed working draft.
