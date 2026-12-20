# 引理 5.3 的形式化验证

## 数据和逻辑

[Checker.lean](../Marton/Checker.lean) 只导入 Init。它定义自然数计算、二分树和组合证书的归纳关系 `Covered`。从一棵树能得到证书的唯一入口是 `check … = true`。两个拼接规则都要求左右两个子证书，且公共端点相同。

[make_certificate.py](../scripts/make_certificate.py) 调用随稿提供的整数程序，输出切分方向、端点和每个矩形的候选步长。Lean 重新计算每一项需要检验的量。候选步长的最优性与启发式切分规则都不属于证明前提。常规 `lake build` 不调用 Python。要复现生成过程，可在项目副本中运行 `python3 scripts/make_certificate.py`。

[Certificates.lean](../Marton/Certificates.lean) 拼接 701 块，分布在 Boxes000 至 Boxes042。855 个标量区间和 21,245 个矩形对应论文的全部叶节点。每块使用 `decide +kernel`，两份总覆盖证明分别是 `Marton.Cert.covered_small` 和 `Marton.Cert.covered_boost`。它们的公理列表均为空。

## 检查器为何可靠

| 模块 | 证明内容 |
| --- | --- |
| RoundUnits、LogPartial | 在尺度 R = 2¹⁴⁴ 下跟踪每一步向下取整，证明每个奇次幂偏差不超过 2 单位。求和到 99 次，余项不超过 1 单位。 |
| LogEnclosure | 真对数与 lnLower 之差至多 201 个单位，适用原稿 256 单位的宽限。用上下界做换底。 |
| EntropyEnclosure | T = 2⁸⁰，D = T²。对整数 0 < n < D，证明两个整数夹住 R h(n/D)。内部计算 log₂(D/n)，使表示量非负。 |
| Secants、Rectangle | 凹函数割线随左右端点右移而下降。由此直接证明歧义熵 2h(p)−h(2p(1−p)) 的单调性和矩形中的增益界。 |
| UpperTests、CostTests | 将三个上界转换为尺度 R² 下的整数最小值，证明 (5.3) 以及矩形中 W 的下界。 |
| GridWindow、GainTests | 证明步长对整个矩形都可用。分别控制两个割线再相乘，消去正的尺度因子。自然数减法下溢时使用非负性或证书中的严格正性。 |
| Soundness | 分别证明叶节点、二分树、分块拼接的实数含义。闭区间覆盖含两个边界，频率 s 仍取论文的开区间 (0,1)。 |

## 端点的解析估计

零到 2⁻³² 见 NearZero、RareLarge、RareSmall 和 Sixteen。低频情形的 16 个比较为整数命题，使用内核归约。

15/32 到 1/2 见 NearHalf。令 x = 1−2p，取 z = x/2。两个偏差恰为 sx 和 (1+s)x。把熵亏损的幂级数逐项比较，得到 F(sx) ≤ s²F(x) 及 F((1+s)x) ≤ (64/63)(1+s)²F(x)。于是增益至少为 F(x)/2，成本至少为 4F(x)/5，乘积足以覆盖 (5.12)。论文第 5.3 节使用同一见证。

## 实测记录

首批 517 个标量区间及检查器构建用了 29.9 秒，随后其余证书和总拼接用了 509 秒。两份增量日志见 [first-blocks.log](../audit/first-blocks.log) 和 [certificates.log](../audit/certificates.log)。[主定理审计](../audit/upper.log) 是直接加载 Sharp.lean 后执行的类型与依赖检查。
