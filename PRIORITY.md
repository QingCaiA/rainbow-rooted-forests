# 公开记录、逐项查新及优先权边界

检索及证明后复查日期为 2026 年 12 月 13 日。结论限定于本次实际可核对的来源。未找到外部文献给出本文的整套阈值、上下文等价和根球反例。没有证据确认全球首证或首次形式化。没有外部同行评审。

## 时间与问题的范围

* [Gyárfás、Pálvölgyi、Patkós、Wales，2019-03-11](https://arxiv.org/abs/1903.04380) 研究给定各色边数、无彩虹三角形的实现。[Feffer、Fu、Yan，2019-10-30](https://arxiv.org/abs/1910.13623) 改进三角形界。逐色分配和用星形分解支付配额均有历史先例。
* [Yan，2023-03-19 的单作预印本](https://arxiv.org/abs/2303.10748) 已撤回。[Warwick 讲义末页](https://warwick.ac.uk/fac/sci/maths/people/staff/yan/distribution_of_colours_in_rainbow_h-free_colourings.pdf#page=31) 明确问退化度二的增长阶。讲义署期 2023-05-19，不能据此确定首次上传日。
* [Wu、Yan，2023-09-11 16:41 UTC](https://arxiv.org/abs/2309.05606v1) 的[第 1–3 页](https://arxiv.org/pdf/2309.05606v1#page=2)给出一般定义 1.3、问题 1.5 和退化度分类。先固定简单图，正色数、非负逐色配额、某起点以后每一阶、非诱导且目标边全局异色。定理 1.9 对退化度二给一般上下界。定理 2.1 在全局单色类上限下强迫彩虹树，没有指定两种深度的顶点集合。本文的粘合、根等价和局部反例是自行选出的细化问题，没有发现作者在原文专门提出它们。
* [Sudakov、Volec，2015-04-23](https://arxiv.org/abs/1504.06176) 在颜色上限条件下研究给定图的正常或彩虹嵌入。此类工具与从一份困难配额出发的嵌入方向相关，无法替代任给精确配额的规避实现及匹配下界。

## 与同系列固定公开成果的逐项比较

以下均为 QingCaiA 项目。逐项核对过 GitHub 匿名返回的提交与对象树、相应本地版本的核验摘要和所需声明。前作属于同一系列，不是外部独立背书。

| 本文结果 | 最接近的来源 | 依赖、增量和限制 |
|---|---|---|
| 单桥接出，奇分母 | [松链秩 ba40547](https://github.com/QingCaiA/rainbow-triangle-ranks/tree/ba405479f99763a5127a010591df27fe6e59de1a) 和 [混合深度 ef21fa4](https://github.com/QingCaiA/rainbow-rooted-substitution/blob/ef21fa4acf104af2971e6cb53047b683b9976345/Rainbow/Mixed100.lean) | 上界、两层根供给与删行工具均为既有。旧 mixed 要求两类底点间没有边。新证明用相邻尺度的乘积控制两条相邻桥，再接任意浅树。矩形计数本身是初等论证，不主张为新的通用计数方法。 |
| 两类分母 | [森林底图 084253e](https://github.com/QingCaiA/rainbow-quota-spectrum/tree/084253e8b56743a79bafb16fb6e4661e3f1553e7) 和 [Frame100](https://github.com/QingCaiA/rainbow-rooted-substitution/blob/ef21fa4acf104af2971e6cb53047b683b9976345/Rainbow/Frame100.lean) | 偶侧是旧 blockade、evenExact 加祖先链选择的推论。新二分容纳接出的短臂叶，不能说全部覆盖旧森林结果。没有新指数。 |
| 有限次合并及同根等价 | [Compose100](https://github.com/QingCaiA/rainbow-rooted-substitution/blob/ef21fa4acf104af2971e6cb53047b683b9976345/Rainbow/Compose100.lean) 和 [Exponent100](https://github.com/QingCaiA/rainbow-rooted-substitution/blob/ef21fa4acf104af2971e6cb53047b683b9976345/Rainbow/Exponent100.lean) | 先前的不交并合成和特定路径替换已给出分母加一。本文给带尾输入在依次粘合等长臂对下的闭合性和根等价充要条件。逻辑或、指数恒等式及排除 13/11 属于分类推论。 |
| 任意固定半径反例 | [Separation100](https://github.com/QingCaiA/rainbow-rooted-substitution/blob/ef21fa4acf104af2971e6cb53047b683b9976345/Rainbow/Separation100.lean)、[三角蜘蛛 678653d](https://github.com/QingCaiA/rainbow-triangle-spiders/tree/678653d24612ed3ae6846d688324ea251b1e14f8)、[仙人掌 64713c7](https://github.com/QingCaiA/rainbow-triangle-cacti/tree/64713c7310af5c224dc0f004bb38c34ccc3f6161) | 先前的长链内点换根已经有任意多档，也能启发局部不可分辨现象。这里的约束是只在同一图一个根添一对臂，两输出均有短叶而无法满足原深度的 Frame，严格形式化诱导根球同构。既有直径和删叶反例比较不同输入。不能把换根重要或一般局部失效当作首次发现。 |
| 两份短链的共同上下文 | [奇偶删点 d378cb3](https://github.com/QingCaiA/rainbow-chain-powers/tree/d378cb33c6f7399b12588b2a2a6b40470295a789)、[删点反演 cd3d119](https://github.com/QingCaiA/rainbow-deletion-inversion/tree/cd3d1197bad95beb6f2733912936491b671ff49d)、[集中度 facb23e](https://github.com/QingCaiA/rainbow-peak-law/tree/facb23e99710fc2aec32c8742d71292f1a81d137) | 对同一宿主的删点极值、允许正预算的最小起点、对配额加集中条件分别是不同量。本文比较原始逐色阈值。两份链转为两对臂后直接应用新分类。不能外推单份输入或任意删点预算。 |

## 检索方法及空白

从上述原稿的文献表逆查三角形问题，按论文全名、arXiv 号、作者及中英文近义词前查。复检关键词包括 rainbow H-free、colour distribution sequence、prescribed color class sizes、degeneracy two、rainbow tree、triangle cactus、loose chain、rooted gluing、local isomorphism、逐色配额、松链和带根粘合。检索了网页、arXiv 和公开代码。若结果只控制颜色数、只强迫局部正常染色，或只在某个单阶给出存在性，均未作同题解答。

[OpenAlex 的预印本条目](https://openalex.org/W4386655748) 与[前向引文接口](https://api.openalex.org/works?filter=cites:W4386655748) 本次返回记录数 0。Semantic Scholar 引用查询遇到 HTTP 429。GitHub 公开仓库标题关键词搜索无命中，匿名代码检索要求登录，随后在公开范围排除本账号并按 Lean 加 rainbow H-free、Graph.Universal 加 rainbow、2309.05606 加 rainbow 检索，三次均返回 0。更新时差、索引覆盖、合并版本、私有资料、付费全文及异名结果均可能漏检。空结果不能证明不存在先例。

[样本冻结提交](https://github.com/QingCaiA/rainbow-rooted-forests/commit/92a74de07e5254ccd31b971bc8c1efdf90d1fba1) 记录了第一版预测。时间来自本地 Git，后来随证明公开。程序只核查结构，Lean 是数学证明。两者由同一研究过程产生，不是独立团队的外部验证。
