# 第五轮研究记录（2026-12-09）

## 新推进及证明范围

1. 以 s=binom(n+m-1,m), k=n binom(n+m-2,m-1)-s, e=1_{m even} 记号，证明所有模式的联合缩并秩 R=s+(m-1)k；联合特征方程公共核 n^m-R+e。与 Abo–Seigal–Sturmfels (2017) Problem 3.8 直接对应。
2. 证明一般特征相容性簇维数 D=R-e-1。新稿采用对角场 F_i=x_i^(m-1) 的单位根网格插值构造，证明一般有限特征点构型可以恢复唯一系数线，无需仅依赖叶状结构的唯一性引理。这里的维数适用于原文的无序构型闭包及对应一般约化 Hilbert 构型闭包。
3. 全局系数闭包 X 的精确集合判据：令 w_j=L(h_j), b_j=h_j mod G，N=[w_j]，M(c)=((c_j w_j-c_0 w_0)_{j>0}, sum c_j b_j)。则 [h_j]∈X 当且仅当 rank N≤1 且 rank M<m。用有理退化路径证明边界充分性。单独的 M 最大子式有多余解，见 results/rank_counterexample.csv。
4. 设 p=dim P_{m-2}, a=s-p, u=p-e, b=k-u。指定 r 个零 w 块的边界层（0<r<m）余维 max(1,r-b)，全零层余维 a-1+max(1,m-b)，均非空且不可约。系数对角部分为 P(G)∪P(K)，任一这样的系数元组均可由实际张量实现。
5. 系数坐标全局素理想可由规范化开集的理想对乘积 T0 饱和得到；全局秩方程目前只声明集合意义。对一般约化特征点构型，在插值矩阵秩恰好缺一的坐标图内，可通过余子式恢复系数线，代入秩方程进行判定。这不等于已经得到完整 Hilbert/Chow 边界理想。
6. 识别 X 为线性投影到射影空间乘积的像闭包。用 Li 的已有定理得到多重次数为 0 或 1，其非零指标 α 满足 sum α_j=D，任意非空真子集 I 有 sum_{j∈I} α_j≤a-1+|I|k。这属于已有一般理论在本问题的具体应用。

## 算术纠正

此前聊天中部分高维示例将公式代入错误；新稿和 results/dimensions.csv 统一按整数二项式计算。特别是 n=5,m=6 时，原始维数 15625，联合可见维数 2310（不是 1176），可见比例约 14.784%，联合向量场不可见维数 13315，联合楔方程公共核 13316，特征相容性簇维数 2308。n=5,m=4/5 的相容性维数分别为 383/1021，n=4,m=6 为 782。旧档案保留原貌。

## 已核对的文献及归属

- Abo, Seigal, Sturmfels, *Eigenconfigurations of Tensors*, arXiv:1505.05729, Section 3, Problem 3.8 (p.10 in arXiv v2); binary cases and determinantal/saturation equations, general common-kernel question. https://arxiv.org/abs/1505.05729
- Gesmundo, *Geometry of Tensors: Open Problems and Research Directions*, arXiv:2304.10570, §2.2, Problem 11 (p.7). https://arxiv.org/abs/2304.10570
- Abo, *Recent Developments in the Theory of Tensor Eigenvectors*, AGATES report, Theorem 5.5 and Remark 5.6 (p.8): binary dimension and odd binary rank-two-minor equations, joint work with Buczyński and Woo. https://agates.mimuw.edu.pl/index.php/research-reports-and-notes.html
- Beorchia, Galuppi, Venturello, *Eigenschemes of Ternary Tensors*, 2021, https://doi.org/10.1137/20M1355410; *Equations of Tensor Eigenschemes*, 2024, https://doi.org/10.1090/mcom/3882. Existing single-eigenscheme equations and reconstruction results.
- Campillo, Olivares, *Foliations by Curves Uniquely Determined by Minimal Subschemes of Its Singularities*, 2018. https://doi.org/10.5427/jsing.2018.18g. Existing isolated-singularity reconstruction theory.
- Binglin Li, *Images of Rational Maps of Projective Spaces*, IMRN 2018, Thm 1.1. https://doi.org/10.1093/imrn/rnx003. Existing multidegree and Cohen–Macaulay theory for linear projections.

Search phrases: tensor eigencompatibility variety dimension equations; eigencompatibility Buczyński Woo; eigencompatibility 2024–2026; tensor eigenscheme recovery; images of rational maps to products of projective spaces. This is targeted literature verification, not systematic or exhaustive priority clearance. The general-dimension formula and explicit global coefficient criterion remain original candidates until independently reviewed and checked against ongoing research.

## Pending

- Review proof details independently, especially the compactification distinction and the scheme-theoretic role of the coefficient equations.
- Check newer manuscripts and directly related collaborations before making a novelty claim.
- Obtain explicit generators in point/Chow coordinates on the full compactification, not just a birational parameter space; study singularities and boundary fibers.
- Keep v1-v3 numerical perturbation work separate; no numerical speedup claim is made in v0.5.
