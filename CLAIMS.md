# 定理与证明对照

[论文](PAPER.md) · [完整签名、定义和逐项公理](verification/statements.txt) · [编译、审计、内核重放与输入哈希](verification/check.txt) · [固定依赖](lake-manifest.json)

新增命名空间为 `Rainbow.Stem`。所有正式结果中 $r$、底树、臂表、根和有限操作序列均先固定。未加正预算或集中度约束。

| 论文位置 | 定义或断言 | Lean 位置 |
|---|---|---|
| §1 | 质量、非诱导全局异色、每个充分大阶的每份配额 | [Basic](Rainbow/Basic.lean)、[Graph.Copy 与 Universal](Rainbow/Graph.lean#L16) |
| §1 | 最小起点与实际幂界 | [Start 和 start](Rainbow/Law92.lean)、[Exact](Rainbow/Frame100.lean)、[Rate](Rainbow/Response105.lean#L8) |
| §1–2 | 底点、松链、臂列表与邻接 | [Profile](Rainbow/Target96.lean#L12)、[Tree 和 Handle](Rainbow/Tree105.lean#L9) |
| 定理 1 | 单桥接出短臂树的奇分母定律，出口数一，深点数一或二 | [odd](Rainbow/Grow105.lean#L78) |
| §3 | 奇侧上界、偶侧匹配、双层根供给、颜色删层及同时接臂 | [Laws96](Rainbow/Laws96.lean)、[Frame100](Rainbow/Frame100.lean)、[Supply100](Rainbow/Supply100.lean)、[Forest96](Rainbow/Forest96.lean)、[Attach100](Rainbow/Attach100.lean) |
| 引理 4 | 矩形非单色、两桥、两组重叠 | [rectangle、turn、crossing](Rainbow/Rectangle105.lean#L9) |
| §4 | 相邻层乘积、选三个点、首段 | [balance 与 entrance](Rainbow/Start105.lean#L15)、[initial](Rainbow/Start105.lean#L80) |
| §4 | 延伸短臂底树、在同一实现上装配全图 | [extend 与 assemble](Rainbow/Grow105.lean#L13) |
| 定理 2 | 父链支持、退化度二和连通性 | [ancestors](Rainbow/Tree105.lean#L59)、[two](Rainbow/Tree105.lean#L100)、[connected](Rainbow/Tree105.lean#L155) |
| 定理 2 | 远端偶分母、输入条件和精确二分 | [separated](Rainbow/Criterion105.lean#L15)、[Outside、Eligible 与 classify](Rainbow/Criterion105.lean#L38) |
| 定理 3 | 加入恰好两条新臂，点边双向等式 | [plug、attachment 与 sites](Rainbow/Glue105.lean#L9) |
| 定理 3 | 单步更新、列表合成、状态归纳及输出阶 | [update](Rainbow/Glue105.lean#L71)、[merge、fold](Rainbow/Glue105.lean#L110)、[prediction](Rainbow/Response105.lean#L10) |
| 定理 3 | 对全部同根长度列表的等价关系 | [Equivalent 与 probeLaw](Rainbow/Response105.lean#L48)、[equivalence](Rainbow/Response105.lean#L78) |
| 定理 3 | 分式变化、趋零比值与范围内排除 13/11 | [splitRate 与 noFraction](Rainbow/Response105.lean#L110) |
| 定理 5 | 诱导根球的双向映射、走法与邻接等价 | [within、reflectWalk、LocalIso 与 localIso](Rainbow/Balls105.lean#L51) |
| 定理 5 | 旧证书的短叶阻碍及任意半径严格分离 | [noFrame](Rainbow/Criterion105.lean#L82)、[invisible 与 anyRadius](Rainbow/Invisible105.lean#L30) |
| §6 | 两条链的精确坐标、旧新交点、边集分解 | [overlap、privateSites 与 chainEdges](Rainbow/Chains105.lean#L27) |
| §6 | 一般相邻长度与三片、四片双份比较 | [compareChains 与 threeFour](Rainbow/Chains105.lean#L89) |
| §6 | 不等长臂的全位置响应、冻结的两组实例 | [allSites、testPath 与 testFork](Rainbow/Examples105.lean#L41) |

### 如何复验

使用 Lean 4.19.0（6caaee842e94）、Python 3.12 和 Git。锁文件固定九个外部包。若已有匹配版本且构建好的各包，把下方路径替换为包含这些包的目录。新检出也可先用 `lake exe cache get` 准备依赖，然后省略 `--packages`。

~~~sh
python verify.py --packages PATH_TO_PACKAGES
python experiments.py
python figure.py
python check_records.py
~~~

`verify.py` 核对九个依赖的 HEAD 和已跟踪文件，创建一个空的项目构建目录。只复用外部包的匹配缓存。它先编译 148 个固定上游模块，检查这些源文件未改变，再编译 11 个新增模块和汇总入口。单线程，警告视为错误。主命令省略 `--record` 时不改已存日志。加上它可重写核验记录。可选的 `--await-final` 仅用于在编好固定模块后等候余下源文件，不能跳过任一模块或哈希检查。

[Audit.lean](Audit.lean) 打印定义、具名定理签名及逐项传递公理，再对库内所有不同声明收集公理并检查允许集合。[Replay.lean](Replay.lean) 重新导入只含项目外依赖的环境，拒绝项目自设公理、不安全及部分声明，重放本项目全部声明。重复的定理名只有语句和证明项均相同时才合并。核对重放后每个名字都存在。这里没有重新证明 Lean 本身的可靠性，也没有把数学库整体当作新项目重编。实验、图示和日志检查都不进入证明。
