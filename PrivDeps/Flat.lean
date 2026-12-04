import Mathlib.Data.Multiset.Fold

/-!
# The flat lattice

Combining the values seen for a key: nothing, one value, or a conflict. The
join is commutative, associative and idempotent, so it can be folded over a
multiset in any order.

As a set this is `WithBot (WithTop α)`, but the join differs: Mathlib's needs
an order (a `SemilatticeSup`) on `α` and computes `a ⊔ b` inside it, whereas
here any order on `α` is ignored and only equality matters. Two different
values join to `top`: a conflict, not something to upgrade past.
-/

namespace PrivDeps

/-- `bot`: nothing seen; `val a`: exactly `a` seen; `top`: two different things
seen. -/
inductive Flat (α : Type) where
  | bot
  | val (a : α)
  | top

namespace Flat

variable {α : Type} [DecidableEq α]

def join : Flat α → Flat α → Flat α
  | bot, x | x, bot => x
  | val a, val b => if a = b then val a else top
  | _, _ => top

@[simp] theorem bot_join (x : Flat α) : join bot x = x := by cases x <;> rfl
@[simp] theorem join_bot (x : Flat α) : join x bot = x := by cases x <;> rfl
@[simp] theorem top_join (x : Flat α) : join top x = top := by cases x <;> rfl
@[simp] theorem join_top (x : Flat α) : join x top = top := by cases x <;> rfl
@[simp] theorem val_join_val (a b : α) :
    join (val a) (val b) = if a = b then val a else top := rfl

instance : Std.Commutative (join (α := α)) where
  comm x y := by
    cases x <;> cases y <;> simp
    split_ifs <;> simp_all

instance : Std.Associative (join (α := α)) where
  assoc x y z := by
    cases x <;> cases y <;> cases z <;> simp
    all_goals split_ifs <;> simp_all

/-- Fold the join over a multiset. -/
def sup (m : Multiset (Flat α)) : Flat α := m.fold join bot

@[simp] theorem sup_zero : sup (0 : Multiset (Flat α)) = bot := rfl
@[simp] theorem sup_cons (x : Flat α) (m : Multiset (Flat α)) :
    sup (x ::ₘ m) = join x (sup m) := Multiset.fold_cons_left _ _ _ _

/-- What the fold says about a value it contains: that value, or a conflict. -/
theorem sup_of_mem {m : Multiset (Flat α)} {a : α} (h : val a ∈ m) :
    sup m = val a ∨ sup m = top := by
  induction m using Multiset.induction_on with
  | empty => simp at h
  | cons x m ih =>
    rw [sup_cons]
    rcases Multiset.mem_cons.1 h with rfl | h
    · cases hs : sup m <;> simp
      exact em _
    · rcases ih h with hs | hs <;> rw [hs] <;> cases x <;> simp
      split_ifs <;> simp_all

theorem mem_of_sup {m : Multiset (Flat α)} {a : α} (h : sup m = val a) : val a ∈ m := by
  induction m using Multiset.induction_on with
  | empty => simp at h
  | cons x m ih =>
    rw [sup_cons] at h
    cases x <;> cases hs : sup m <;> simp_all
    split_ifs at h
    simp_all

/-- Without `top`, the fold is a conflict only if two different values occur. -/
theorem sup_ne_top {m : Multiset (Flat α)} (hm : top ∉ m)
    (hu : ∀ a b, val a ∈ m → val b ∈ m → a = b) : sup m ≠ top := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x m ih =>
    rw [sup_cons]
    have ih := ih (fun h => hm (Multiset.mem_cons_of_mem h))
      (fun a b ha hb => hu a b (Multiset.mem_cons_of_mem ha) (Multiset.mem_cons_of_mem hb))
    cases x with
    | top => simp at hm
    | bot => simpa using ih
    | val c =>
      cases hs : sup m with
      | bot => simp
      | top => exact absurd hs ih
      | val b =>
        have := hu c b (Multiset.mem_cons_self _ _)
          (Multiset.mem_cons_of_mem (mem_of_sup hs))
        simp [this]

end Flat

end PrivDeps
