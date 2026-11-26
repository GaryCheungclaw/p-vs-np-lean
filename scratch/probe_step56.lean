import PvsNP.StepNavDir
import PvsNP.StepSlotWrite

/-! 探针（第 5、6 步）：`#eval` 真跑两台机 + 逐字核对形状：

* `toSlot0`（左扫回槽位，`x ↦ z`）
* `eraseSlot` / `pushSlot`（无 `z` 版擦格 / 推光标，边界 `s`）
* `dirStepR`（= `StepMove.moveRight`）/ `dirStepL`（`moveLeft ▸ eraseSlot ▸ pushSlot`）
* §5 断言：`moveLeft` 出口右文能不能直接当「无 `z`」扫的入口（本探针的 `g_s5_*` 段） -/

namespace PvsNP
open Lookup StepB

def symName (c : ΓL) : Char :=
  match (c : ℕ) with
  | 0 => 'z' | 1 => 'o' | 2 => 's' | 3 => 'x' | 4 => 'w' | 5 => 'y' | _ => 't'

def showsym (c : ΓL) : String := String.ofList [symName c]

def pred : List ΓL → String
  | [] => ""
  | c :: r => showsym c ++ pred r

def showCfg {Q : Type} [ToString Q] (c : Cfg Q ΓL) : String :=
  pred c.left.reverse ++ " ⟨" ++ showsym c.head ++ "⟩ " ++ pred c.right ++
    "   ‖ 状态 " ++ toString c.state

/-! ## 1. `toSlot0`：真跑 + 形状对照 -/

-- A = []：入口 `s o ⟨o⟩ R`（脚下就是那格第一个 o，扫 0 步）→ 落 `o`
#eval showCfg (toSlot0.run (0 + 3) ⟨(0 : Fin 4), [] ++ o :: s :: [z, w], o, [w, s, o, z]⟩)

-- A = [w, x]（含一个 x，要被改成 z）：左文 `L = [z, w]`
#eval showCfg (toSlot0.run (2 + 3) ⟨(0 : Fin 4), [w, x] ++ o :: s :: [z, w], o, [w, s, o, z]⟩)

-- A = [z, o, w, x, o, x]（6 个）：两个 x 都变 z
#eval showCfg (toSlot0.run (6 + 3) ⟨(0 : Fin 4), [z, o, w, x, o, x] ++ o :: s :: [], w, [o, z]⟩)

-- 步数是 `|A| + 3`，不是 `|A| + 2`：走 `|A|+2` 步时还停在 `s` 上没有右移
#eval showCfg (toSlot0.run (6 + 2) ⟨(0 : Fin 4), [z, o, w, x, o, x] ++ o :: s :: [], w, [o, z]⟩)

/-! ## 2. `eraseSlot`：真跑（v = 2，`o^3 s` → `w^3 s`） -/

#eval showCfg (eraseSlot.run (2 * 2 + 5) ⟨(0 : Fin 5), List.replicate 3 o ++ s :: [z, w], x,
  [o, o, z]⟩)

/-! ## 3. `pushSlot`：真跑（v = 2，`w^3 s` → `x` 推到头，右边全是 w） -/

#eval showCfg (pushSlot.run (4 * 3 + 2) ⟨(0 : Fin 6), List.replicate 3 w ++ s :: [z, w], x,
  [o, o, z]⟩)

/-! ## 4. `dirStepR` / `dirStepL`：真跑 -/

-- dir = 1：moveRight（npad = 2, u = 1）
#eval showCfg (StepMove.moveRight.run (2 + 1 + 3) ⟨(0 : Fin 4), [s], x,
  List.replicate 2 w ++ List.replicate 2 o ++ z :: [w, w, s, o, o, z]⟩)

-- dir = 0：dirStepL（npad = 1, u = 1, v = 1）
#eval showCfg (dirStepL.run (dirStepLsteps 1 1 1)
  ⟨Sum.inl (0 : Fin 4), List.replicate 2 o ++ (List.replicate 1 w ++ z ::
    (List.replicate 2 o ++ s :: [z, o])), x, [o, o, z, w, s, o]⟩)

-- dirStepL 的步数（npad=1,u=1,v=1）= (1+1+3)+1+((2*1+5)+1+(4*2+2)) = 5+1+16 = 22
#eval dirStepLsteps 1 1 1

/-! ## 5. §5 断言：`moveLeft` 出口右文能不能当「无 `z`」扫的入口？

`moveLeft` 出口右文（npad=1, u=1）真跑出来是 `w^1 o^2 z :: R`。
「无 `z`」扫的入口要求是「游标左边的 o-run 以 `s` 为左边界」，即 `o^(v+1) s :: L` 在**左文**。
本段把两件事分别打印出来做对照： -/

-- (a) moveLeft 出口**右文**：`w o o z o o z w`（先本格填充 `w`，再下一格的一元段）
--     ⇒ 右文第一个符号是 `w`，**不能**当「无 z」扫（要 `o` 打头）的入口
#eval showCfg (StepMove.moveLeft.run (1 + 1 + 3) ⟨(0 : Fin 4),
  List.replicate 2 o ++ (List.replicate 1 w ++ z :: (List.replicate 2 o ++ s :: [])), x,
  [o, o, z, w]⟩)

-- (b) 该出口的**左文**末尾 = `o^2`，再往左是上一格；所以「无 z」扫只能往**左**走，
--     边界落在左文里的 `s` 上（dirStepL 就是这么接的）
#eval (StepMove.moveLeft.run (1 + 1 + 3) ⟨(0 : Fin 4),
  List.replicate 2 o ++ (List.replicate 1 w ++ z :: (List.replicate 2 o ++ s :: [])), x,
  [o, o, z, w]⟩).left.reverse

-- (c) 若硬把 moveLeft 出口的右文喂给一个「右边起扫」的机（假设的镜像删格），
--     第一个符号是 `w`（本格填充），不是 `o` —— 这就是 §5 断言验不过的机器级理由
#eval (StepMove.moveLeft.run (1 + 1 + 3) ⟨(0 : Fin 4),
  List.replicate 2 o ++ (List.replicate 1 w ++ z :: (List.replicate 2 o ++ s :: [])), x,
  [o, o, z, w]⟩).right

end PvsNP
