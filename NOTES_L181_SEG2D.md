# NOTES_L181_SEG2D —— 段 2d：双指针搬运机 `copyTM`（右扫到区界、再左扫回）

文件：`PvsNP/InterpBSeg2d.lean`（新文件，未改任何已存在 `.lean`，未改 lakefile）
Gate：`lake env lean PvsNP/InterpBSeg2d.lean` ⇒ **EXIT=0，零 sorry / 零 admit**
公理：全部定理 ⊆ `[propext, Classical.choice, Quot.sound]`（逐条 `#print axioms` 已附在文件尾）

## 判定（先判后做）

段 2c 已把 `pack`/`unpack`/`Blk4` 的接口给全，并留了两条边界形状
`CopyInSpec t seg := (seg = pack t)`、`CopyOutSpec t seg := (seg = pack t)`，
**但反复声明「只给命题、不造双指针机」**。本卡补的就是这台机器 + 它的 `run` 行为。

关键诚实边界：段 2c 的 `pack_transport` 已证明「块级搬运不解错」是**列表层面**的事实；
单带机上把一段**搬去另一个物理位置**是 `Θ(L·n)`（2b/`CodeCopyTM` 已讨论过），
不是线性可行的。所以本卡造的「搬运」= **让读写头把整段右→左过一遍**：
带子内容**一格没动**、块数不变、空间不涨，双指针（右指针撞区界、左指针扫回）语义。
把它写成**具体 `run` 等式**（带形守恒），不退化成 `rfl` 命题。

## 交付（定理签名逐字）

§1 左扫（2b 只有右扫 `sweepRight`，双指针需要左扫）

```lean
def sweepLeft (blank : Γ) (c : Cfg Q Γ) : Cfg Q Γ
theorem sweepLeft_eq_move (M : TM Q Γ) (c) : sweepLeft M.blank c = M.move c.state c.left c.head c.right Dir.left
def sweepRunL (blank : Γ) : ℕ → Cfg Q Γ → Cfg Q Γ
theorem sweepLeft_state (blank) (c) : (sweepLeft blank c).state = c.state
```

§2 双指针机（状态 `Fin 4`，字母表直接用给定的 `Γ`，`δ` 零算术）

```lean
def copyTM (blank markL markR : Γ) : TM (Fin 4) Γ
-- δ：状态 0 右扫（遇 markR 转 1、左移）；状态 1 左扫（遇 markL 转 2、原地）；2 接受 / 3 拒绝
theorem halted_0 / halted_1 : ¬ halted c            -- 工作态不停机
theorem delta_0 (g) (hg : g≠markR) : δ 0 g = (0,g,right)
theorem delta_0_markR : δ 0 markR = (1,markR,left)
theorem delta_1_left (g) (hg : g≠markL) : δ 1 g = (1,g,left)
theorem delta_1_markL : δ 1 markL = (2,markL,stay)
theorem step_0_right (l g r) (hg) : step ⟨0,l,g,r⟩ = ⟨0, g::l, r.headD blank, r.tail⟩
theorem step_0_markR (b l' r)   : step ⟨0, b::l', markR, r⟩ = ⟨1, l', b, markR::r⟩
theorem step_1_left (b l' g r) (hg) : step ⟨1, b::l', g, r⟩ = ⟨1, l', b, g::r⟩
theorem step_1_markL (l r)      : step ⟨1, l, markL, r⟩ = ⟨2, l, markL, r⟩
```

§2.2–2.4 两趟扫的合流引理

```lean
theorem scanR (xs l h tl) (hxs : ∀ x∈h::xs, x≠markR) :
  run (|xs|+1) ⟨0,l,h, xs ++ markR::tl⟩ = ⟨0, xs.reverse ++ (h::l), markR, tl⟩
theorem scanL (mids h r) (hne : ∀ x∈mids++[h], x≠markL) :
  run (|mids|+1) ⟨1, mids ++ [markL], h, r⟩ = ⟨1, [], markL, mids.reverse ++ (h::r)⟩
theorem leftPhase (sr tl) (hne : ∀ x∈sr, x≠markL) :
  run (|sr|+2) ⟨0, sr ++ [markL], markR, tl⟩ = ⟨2, [], markL, sr.reverse ++ markR::tl⟩
```

§3 主定理

```lean
theorem copyTM_run (seg tl) (hRm) (hLm) (hLR : markL≠markR) :
  run (2·|seg|+3) ⟨0, [], markL, seg ++ markR::tl⟩ = ⟨2, [], markL, seg ++ markR::tl⟩
```

§4 步数 / 空间账

```lean
theorem steps_le (seg) : 2·|seg| + 3 ≤ 4·(|seg| + 1)         -- 「≤ C·(块数+1)」C=4
theorem space_eq (markL markR seg tl) : ⟨2,...⟩.space = ⟨0,...⟩.space   -- 搬运前后占格数相等
theorem blocks_eq (markL markR seg tl) : ⟨2,...⟩.left+right 长 = ⟨0,...⟩.left+right 长
```

§5 兑现 2c 的规范（`seg = pack t`，`t : List G10`，`B ≥ 2`）

```lean
theorem pack_cells_are_bits (t) : ∀ x∈pack t, ∃ b, x = bitEmbed b
theorem pack_ne_mark (t) (j : Fin B) : ∀ x∈pack t, x ≠ markEmbed j
theorem mark_z_ne_o (B2 : 2≤B) : markEmbed ⟨0,_⟩ ≠ markEmbed ⟨1,_⟩
theorem copyIn_run (t tl) : run (2·|pack t|+3) ⟨0,[],markL, pack t ++ markR::tl⟩
                                            = ⟨2,[],markL, pack t ++ markR::tl⟩
theorem copyIn_spec (t) : CopyInSpec t (pack t) ∧ unpack (pack t) = some t
theorem copyOut_run (t tl) : ∃ seg, CopyOutSpec t seg ∧ seg = pack t ∧ run … = ⟨2,...⟩
theorem seg2d_summary : （run 带形）/（步数界）/（空间守恒）/（进出形状）一处拿全
```

## 卡点 / 未做（诚实）

- 本卡只做「机器 + 行为 + 步数/空间账」，**不接** `InlineSimSpecB_weak` 的**总预算合并**
  （总装：把 2a/2b/2c/2d + 内层机的 `sA.M` 接起来、论证语言相等），那是后续段。
- `copyTM` 是「过一遍、内容守恒」语义，**不是**物理搬家；`Θ(L·n)` 的物理搬运已在
  2b/`CodeCopyTM` 讨论过为何不纳入线性预算，本卡不重复。
- 段 2d 对 `CopyInSpec` 用 `CopyInSpec t (pack t)` 的 `rfl` 形态兑现，真正的机器内容是
  `copyTM_run`（具体 `run` 等式）+ `space_eq`（块数不变）；两者都已机检。
