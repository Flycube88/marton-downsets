# 二元下闭集的陪集覆盖指数 · Lean 4

本项目对应 Yixuan Liu 的论文 [*The sharp coset covering exponent for binary downsets*](../marton-downsets.pdf)。[英文导读](../README.md) 列出了主要定理与 Lean 声明的对应关系。

## 当前状态

**原稿各节的编号定理、引理、命题、推论、例 3.3 及公式 (1.1) 均已证明。** [Sharp.lean](Marton/Sharp.lean) 给出了整数主定理、同一固定维数子空间的加强结论、实数推论和任意有限概率律的投影定理。[证书说明](docs/certificates.md) 介绍了引理 5.3 如何从整数运算得到实数结论。[证明范围说明](TODO/WEAKENING.md) 列出了与原稿推导方式不同之处。

```lean
theorem downset_sharp_upper (n : ℕ) (A : Finset (F2 n)) (hA : A.Nonempty)
    (hdown : IsDownset A) :
    ∃ H : AddSubgroup (F2 n), Nat.card H ≤ A.card ∧
      projCount A H * A.card^2 ≤ 2 * (sumset A).card^2
```

唯一的集合假设是非空和逐位向下封闭。结论允许所有自然数维数。投影数取实际商群像的基数，`H = E J` 的坐标构造来自 `Marton.downset_fixed_dimension`。研究目标中 `def … : Prop` 负责固定陈述，证明由同类型的 `theorem` 给出。

## 环境

- Lean 4.24.0（797c613eb9b6d4ec95db23e3e00af9ac6657f24b），Lake 5.0.0。
- Mathlib v4.24.0，固定提交 f897ebcf72cd16f89ab4577d0c826cd14afaafc7。间接依赖见 lake-manifest.json。
- 在安装 elan 后，于项目根目录依次执行 `lake exe cache get`、`lake build`。首次运行需要联网取得工具链和依赖。

## 公式与代码

| 论文位置 | 文件与名称 | 含义 |
| --- | --- | --- |
| §1，§3 | Marton/Basic.lean | F2、sumset、IsDownset、IsShiftMinimalDownset、E、traceOn、sectionOn、projCount、coverNumber |
| §1，§4，§5 | Marton/Law.lean | 有限概率律、独立积、Shannon 熵、条件熵、互信息、自距离、掩码、二元函数 |
| 引理 4.1，定理 4.2，引理 4.3 | Marton/Targets.lean | BinaryComparison、RandomProjection、Fluctuation |
| 引理 5.3、5.4 | Marton/Targets.lean | ScalarEstimate 与 BoostEstimate、ReverseAllocation |
| 定理 5.1 | Marton/Targets.lean | FixedProjection、均匀分布下的 UniformTrace |
| 推论 5.2 | Marton/Targets.lean | SharpEntropy、FixedDimension、SharpUpper、SharpReal |
| 公式 (3.4)–(3.5)，例 3.3 | Marton/Targets.lean | TwoBallCounts、Example33 |
| 定理 2.1，引理 3.1，定理 3.2 | Marton/Rates.lean | HullLimits、BallSurjectivity、TwoBallRates |
| 定理 4.4，公式 (1.1) | Marton/Rates.lean | DownsetProjection、OptimalExponents、Sharpness |

## 证明次序与依赖

1. 证明清零封闭、迹等于截面、坐标子空间大小、商像与不交平移计数。这些给出推论 5.2 的组合部分。
2. 建立有限分布的熵界与链式法则。独立副本的和支撑在 A+A 上。定理 5.1 的均匀特例给出整数迹界，再利用第一步导出同一个 J 的覆盖界。
3. 证明二元比较、随机投影与方差估计。处理引理 5.3 的解析尾部和中间区间证书、引理 5.4 的反向分配，组装定理 5.1。
4. 处理双球的精确计数、引理 3.1 与例 3.3。建立乘积剖面与张量幂极限，再证明渐近下界和最优指数。

设 a = |A|，S = |A+A|，k = ⌊log₂ a⌋。由 2S·|A∩E_J| ≥ a² 和 |π_{E_J} A|·|A∩E_J| ≤ S 可推出 |π_{E_J} A|·a² ≤ 2S²。这里的 J 同时满足 |J| = k 和 2^k ≤ a < 2^(k+1)。论文的熵加强式另列为 SharpEntropy。

论文附带的[两份 Python 脚本](../anc/)可独立复核数值比较。Lean 内核会重新验算引理 5.3 的 855 个区间和 21,245 个矩形，证明不依赖 Python 的计算结果。

## 已通过的主线

- `Marton.binary_comparison` 证明引理 4.1。证明以三项概率质量 p、s−p、1−s 的两种熵分组，代替对差函数求导。见 Perspective.lean 和 Comparison.lean。
- `Marton.random_projection` 完整证明定理 4.2。Chain.lean 与 Xor.lean 实现链式法则与独立模二和。Masks.lean、Rescale.lean、Tilt.lean、Coupling.lean 用有限乘积密度构造条件分布，证明在掩码上平均后得到原分布。Split.lean 与 RandomProjection.lean 给出选择规则和最终期望不等式。
- `Marton.Law.entropy_need` 无条件证明 (5.10)。`Marton.upper_of_fixed_projection` 与 `Marton.sharp_entropy_of_fixed_projection` 证明从定理 5.1 到推论 5.2 的蕴含。该蕴含已在 Sharp.lean 中实例化。
- Counting.lean 给出任意陪集截面的不交平移计数、覆盖数最小值的存在性和两边的基本计数界。Reduction.lean 中 `cover_iff_witness` 证明在任意非空集合上实数界与整数见证形式等价。

- `Marton.fluctuation` 无条件证明引理 4.3。Variance.lean 给出掩码大小的前两阶矩。EntropySeries.lean、Covariance.lean 和 Slack.lean 用实数级数及二次型直接证明方差界。BitBounds.lean 与 Fluctuation.lean 在零附近采用异或分组，其他区间通过三段解析界控制 (4.5)。此证明不依赖区间认证。
- `Marton.reverse_allocation` 证明引理 5.4。Allowance.lean 与 ReverseStep.lean 给出逐步界，Redistribute.lean 与 Reverse.lean 完成反向递推和条件期望的验证。
- Selection.lean、Saving.lean、Rounding.lean、Expected.lean 和 Fixed.lean 将 (5.5)、(5.6) 转为定理 5.1，含 (5.11) 的取整损失。Boost.lean 给出 `fixed_projection_of_numeric` 和 `sharp_upper_of_numeric`，两者的前提恰为引理 5.3 的两条不等式。DeficitBounds.lean 无条件证明了 (5.12)。Sharp.lean 分别以 `scalar_estimate` 和 `boost_estimate` 消去这两个前提，得到 `fixed_projection`。

## 下闭集与左移极小性

- [DownsetProjection.lean](Marton/DownsetProjection.lean) 的 `downset_projection` 给出定理 4.4 的两个有限界、取整损失 (4.7) 与 D ≤ d、R ≤ L+d。TraceBudget 中删去 d 个坐标后截面大小至少保留原来的 2⁻ᵈ。MaskLoss 用二阶矩控制正部的期望。此分支不导入数值证书。
- [ShiftOptimal.lean](Marton/ShiftOptimal.lean) 证明 SMD 可选前 k 个坐标。ShiftSections 通过交换单个坐标，比较同一维数的首段与末段截面。再用商空间的坐标基证明前 k 个坐标在所有 k 维方向中使商像最小。[审计记录](audit/downsets.log) 列出实际类型和依赖。

## 张量幂与凸包

- [HullLimits.lean](Marton/HullLimits.lean) 的 `hull_limits` 证明定理 2.1 的全部结论，覆盖所有非空集合，无须下闭。见 [精确陈述与公理](audit/hull.log)。
- [Profiles.lean](Marton/Profiles.lean) 与 [Sandwich.lean](Marton/Sandwich.lean) 证明固定维数下极值可取及 (2.1)。TwoCosets、Representatives 与 UnitProfiles 证明相邻维数代价最多相差一比特，并将覆盖数精确化为整数预算处的最小投影。
- [Contact.lean](Marton/Contact.lean) 每步选择向右割线中斜率最大者，用有限归纳构造夹住 t 的接触点。Costs 证明 D = t − g(t)、D ≤ R ≤ L + D 和 (2.4)。
- [Convolution.lean](Marton/Convolution.lean) 从任意加法分解推出 (2.5) 和 (2.6)，包含不分裂为直积的方向。Tensor 验证显式坐标编号。TensorRounding 每添加一份就尝试较大的接触维数，超过预算时选较小者。[TensorBounds.lean](Marton/TensorBounds.lean) 对每个 j 证明两项总误差均在 [0,n] 内，除以 j 后推出极限。
- [BallRate.lean](Marton/BallRate.lean) 的 `ball_surjectivity` 证明引理 3.1，涵盖低秩商像、凸包下界、有限阈值和最后的满射条件。

## 双球有限构造

- [TwoCounts.lean](Marton/TwoCounts.lean) 的 `two_ball_counts` 对一切 m ≤ r ≤ s 证明 (3.4)–(3.5) 的精确计数。Support 与 Layers 在原始二元向量上数给定支撑的层。BallShift 与 BallSum 证明左移极小性和每个标签的和集截面。
- [CoordinateBasis.lean](Marton/CoordinateBasis.lean) 选出一组极大线性无关坐标像，逐个消去其余坐标。[BallQuotient.lean](Marton/BallQuotient.lean) 的 `cover_ball_budget` 给出引理 3.1 的整数形式。
- [Example.lean](Marton/Example.lean) 的 `example33` 证明 65,552 维的例 3.3。令 a = |A|，F = |A+A|。核验 `2^65519 < a < 2^65520` 和 `F^9 < 2^160 a^9` 后得到覆盖数恰为 2³³ 且大于 2K^(9/5)。ExampleCheck 用二分区块合并相邻二项式系数的递推，BinomialBlocks 证明其计算值等于原始体积定义。这里不枚举 2^65552 个向量。见 [类型与公理](audit/twoballs.log)。

## 双球渐近下界

[TwoBallRates.lean](Marton/TwoBallRates.lean) 的 `two_ball_rates` 完整证明定理 3.2。半径和维数使用原文的 n = 16m⁶，r = m²⌈log₂ m⌉ 和满足体积阈值的最大 s。项目同时验证了精确覆盖数、K/2ᵐ → 2、R−2m → 0、单副本与张量幂常数 1/2 和 1/4，以及小商像的满射性。详见[类型与公理](audit/rates.log)。

1. LayerMass、BallEntropy 和 [VolumeBounds.lean](Marton/VolumeBounds.lean) 证明 (3.6) 的对数形式与指数形式，含零半径和所有大半径。
2. VolumeTail 把 (3.6) 与已证的熵级数首项结合，直接证明二项式尾界。Scales 和 Threshold 验证整数阈值、相邻层与半径位置。取 w = m²⌈log₂ m⌉²。CentralWindow、WindowSum 证明窗口的 w 层都至少有随后一层一半的大小，对连续增量求和。
3. 令 B = 2^(n−m)，T = |A+A|。CoreVolume、ExampleSize 和 ExampleSum 对充分大的 m 给出 1−3/m ≤ |A|/B < 1 和 |T/2ⁿ − 2| ≤ 5/⌈log₂ m⌉。`LargeScale.cover` 精确证明覆盖数 2^(2m+1)。
4. RelativeLimits、LogLimits 和 RateDeficit 把整数误差转为极限，并证明任意固定 c > 0 时所需的满射条件最终成立。全过程在自然数趋于无穷的滤子上进行。

## 最优指数与稠密截面

- [Sharpness.lean](Marton/Sharpness.lean) 的 `sharpness` 同时给出下闭集和左移极小下闭集的三条最优指数等式 (1.1)。`sharp_limsup` 直接用 Filter.limsup 表述两类集合的上极限。FamilyPoint 记录维数与非空集合，largeDoubling 为倍增常数映射对 atTop 的原像滤子。双球序列证明此滤子非平凡。
- [OptimalRates.lean](Marton/OptimalRates.lean) 与 AsymptoticUpper 证明 (4.8) 的上极限和张量幂上确界，使用第 4 节独立于证书的随机投影界。最后在 Sharpness 中结合推论 5.2，得固定前置常数 2 时指数的最小值。
- DirectionCosts 和 HeadDirection 证明方向代价与剖面优化一致，以及双球首段的两个损失。DenseLimits 得到例 3.3 后的 D/L、P/L、(R−D)/L 三个极限都为 1，且证明最后一个不等式中 L 的系数不能降低。参见[审计](audit/optimal.log)。

## 单球上界

[SingleBall.lean](Marton/SingleBall.lean) 的 `single_ball_uniform` 和 `single_ball_limsup` 证明命题 3.4。倍增常数充分大时，单球的比值统一不超过 1929/1000，故沿任意倍增常数趋于无穷的单球序列，上极限严格小于 193/100。

- SmallRadius 给出 (n/r)ʳ ≤ C(n,r) 的整数归纳证明。对于 r/n ≤ 1/1024，直接用体积界和二项式系数下界。对于 r/n ≥ 1/4，由半体积界处理。
- 中间区间用 [SingleConcavity.lean](Marton/SingleConcavity.lean) 中 h(2p)−c h(p) 的凹性。Junction 通过 Lean 内核比较整数幂，核验 0.4999 < h(0.11) < 0.5 和 h(0.22) > 0.76。SingleGain 与 MiddleRadius 把分段熵界和取整损失合并。详见[单球核验](audit/single.log)。

## 构建与审计

```sh
lake build
lake env lean audit/Final.lean
lake env lean audit/Upper.lean
lake env lean audit/TwoBalls.lean
lake env lean audit/Hull.lean
lake env lean audit/Downsets.lean
lake env lean audit/Rates.lean
lake env lean audit/Optimal.lean
lake env lean audit/Single.lean
python3 scripts/check_audit.py
```

第一条构建所有模块，中间几条显示核心类型和公理依赖。最后一条批量运行 `#print axioms` 并核对完整清单，也可直接运行 `lake env lean audit/Proofs.lean`。日志 [upper.log](audit/upper.log) 显示，主定理只依赖 Lean 标准公理 `propext`、`Classical.choice`、`Quot.sound`。两份覆盖证书本身不依赖公理。各批次逐条运行所得的公理清单汇总在 [proofs.log](audit/proofs.log)。[合并导入检查](audit/final.log) 在同一环境核验各节主要结论。

构建时间与机器、依赖缓存和增量状态有关。数值模块故意排成两条导入链，限制同时执行的内核检查数量。包中不含 .lake、工具链或预编译结果。
