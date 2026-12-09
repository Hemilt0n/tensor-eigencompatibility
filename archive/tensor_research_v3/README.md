# 第三轮张量研究复现
Python 3，NumPy、SciPy。所有脚本默认写出本目录 CSV；运行时间随设备变化。

```bash
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python jet.py
python dual.py
python pseudospectrum.py
python enumerate.py 3
python enumerate.py 4
python parameter.py
python radial.py
```

- `manuscript.md`：第三轮理论、证明、数值结果、文献定位、限制。
- `jet.py`、`jet_checks.csv`、`binary_sharp_radius.csv`：最小范数 jet 公式与锋利反例。
- `dual.py`、`dual_checks.csv`：切向变量的一维凹优化验证。
- `pseudospectrum.py`、`pseudospectrum_checks.csv`：伪谱的 LP 对照及显式扰动。
- `enumerate.py`、`enumeration_m3.csv`、`enumeration_m4.csv`：48 个稠密测试，局部精确有理证书和泛型计数饱和。失败保留。
- `parameter.py`、`parameter.csv`：连续参数区间认证；root_tubes 为区间与根盒的组合数。
- `radial.py`、`radial.csv`：高维隐式稀疏径向提升，含精确 Frobenius 范数平方、有理误差上界、浮点残差和端到端时间。输出的是经证明存在的根的 dyadic 近似误差，不是精确向量本身。证书在运行时重建，而非独立保存所有根盒。

注意：数值验证不是新颖性证明。程序尚未经过独立审计。实验不是与 TenEig、HomotopyContinuation.jl、MOSEK 等专业软件的同平台比较；计时仅为单次记录。固定 f 且非对称扰动小的径向提升是专门问题类；不能推断所有高阶稠密张量可快速求解。
