import SeamTag
namespace OMA.S_oeis_a356677
open private Z B big from UnitedLeft
set_option maxRecDepth 64000
private theorem periodAlias (w : List ℕ) (a u : ℕ) (ha : a ≤ u) (he : u+3226 ≤ a+3268)
 (left : a < u → w[u-1]? ≠ w[u+1633]?) (right : w[u+1633]? ≠ w[u+3267]?) :
 ¬ (∀ i, a ≤ i → i < a+1634 → w[i]? = w[i+1634]?) := by
 intro h
 by_cases e : a=u
 · subst a; apply right; simpa only [show u+1633+1634=u+3267 by omega] using h (u+1633) (by omega) (by omega)
 · apply left (by omega); simpa only [show u-1+1634=u+1633 by omega] using h (u-1) (by omega) (by omega)
private theorem actualAlias (l r : List ℕ) (a : ℕ) (ha : a ≤ l.length) (he : l.length+3226 ≤ a+3268)
 (left : a < l.length → l[l.length-1]? ≠ some 2) (right : r[41]? ≠ some 2) :
 ¬ (∀ i, a ≤ i → i < a+1634 → (l++(Z++r))[i]? = (l++(Z++r))[i+1634]?) := by
 have len : Z.length=3226 := by decide
 have atZ : (l++(Z++r))[l.length+1633]?=some 2 := by
   rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,List.getElem?_append_left (by omega)];decide
 apply periodAlias _ a l.length ha he
 · intro h; rw [atZ,List.getElem?_append_left (by omega)];exact left h
 · rw [atZ,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_append_right (by omega),len];exact Ne.symm right
#print axioms actualAlias
end OMA.S_oeis_a356677
