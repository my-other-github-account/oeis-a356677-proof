import PeriodAlias
namespace OMA.S_oeis_a356677
open private Z B big big_step stable39 ruler top_ruler last_cat_at from UnitedLeft
open private actualAlias from PeriodAlias
set_option maxRecDepth 64000
private theorem after41 (n : ℕ) : (big B n)[41]? = some 4 := by
 have h:= (stable39 (b:=B) (by
   intro x hx
   have hb : B.all (· ≤ 3) := by decide
   exact of_decide_eq_true (List.all_eq_true.mp hb x hx)) (k:=42) (i:=0) (by decide) n).1
 simp only [Nat.zero_add] at h
 have e := congrArg (fun t : List ℕ => t[41]?) h
 simp only [List.getElem?_take_of_lt (by decide : 41<42)] at e
 exact e.trans (by decide)
private theorem beforeLast (n : ℕ) : (big B n)[(big B n).length-1]? = some (n+4) := by
 cases n with
 | zero => decide
 | succ n =>
   rw [big_step,← List.append_assoc];exact last_cat_at (top_ruler (n+5))
private theorem positiveAlias (m n a : ℕ) (ha : a ≤ (big B m).length) (he : (big B m).length+3226 ≤ a+3268) :
 ¬ (∀ i, a ≤ i → i < a+1634 → (big B m++(Z++big B n))[i]? = (big B m++(Z++big B n))[i+1634]?) := by
 apply actualAlias _ _ _ ha he
 · intro _;rw [beforeLast];simp
 · rw [after41];decide
#print axioms positiveAlias
end OMA.S_oeis_a356677
