# 非对称张量特征对计算的循环分解与结构化扰动方法
研究原型与可复现材料（非投稿定稿）。Python 3; numpy, scipy, pandas; statsmodels only for stress.py. 建议 OPENBLAS_NUM_THREADS=1。

## 验证与复现
- `python verify_all.py`：从已保存根盒与根管重新进行完整覆盖和有理 SOS 证书验证，无需重新搜索数值根。
- `python sdp.py`：重新求解 24 个小型齐次矩 SDP（ADMM）。浮点结果不是严格证书；`rational_sos.py` 生成独立有理证书，`verify_all.py` 验证。
- `python certify.py`：重新计算终点认证；注意此程序追加 CSV，重新运行前请备份并移除 certification.csv 和 root_boxes.csv。
- `python tubes.py`：参数区间认证。`python grid_extract.py`：从根管提取离散网格点数值解。
- `python benchmark.py`、`python continuation.py`：预测器与延拓比较。
- `python stress.py`：一般随机场及太阳黑子时间序列构造的二阶 Markov 转移张量。
- `python eigenvalue_bounds.py`：根区间诱导的特征值区间。

## 数据定义与限制
生成器使用整数多项式系数，G 由反对称多项式矩阵作用于 x 得到，x^T G(x)=0 精确成立。epsilon 是生成器中的系数幅度参数，不等于 Frobenius 相对扰动量。实验只统计实射影方向；奇数阶张量反向单位向量对应相反特征值。所有根管实验 n=3；预测器实验 n=4,5。区间运算使用浮点 nextafter 外向舍入，针对所生成的精确可表示整数系数，不是任意精度通用认证库。根管验证成功仅适用于所列实例。SDP 使用自编小规模 ADMM，未与商业求解器或 TenEig 直接比较。CPU 时间为单次实验记录，不能当作普适速度结论。太阳黑子案例为探索性示范，不含预测效度检验。grid_comparison.csv 为既有网格对照记录；grid_extract.py 可重跑提取。完整论文论证和结论见同目录 manuscript.md。
