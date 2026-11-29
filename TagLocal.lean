import SeamTag
namespace OMA.S_oeis_a356677
open private tag tagPositions from TagPositions
open private Z B big positiveCode grounded39 from UnitedLeft
open private noStraddlingTag from SeamTag
set_option maxRecDepth 64000
private def AtTag (w : List ℕ) (i : ℕ) := ∀ j<9, w[i+j]?=tag[j]?
private theorem tagZloc (i : ℕ) (h : AtTag Z i) : i=0 ∨ i=1634 := by
 apply tagPositions i
 apply List.isPrefixOf_iff_prefix.mpr
 apply List.prefix_iff_eq_take.mpr
 apply List.ext_getElem?;intro j
 change tag[j]?=((Z.drop i).take 9)[j]?
 rw [List.getElem?_take,List.getElem?_drop]
 split
 next hj => exact (h _ hj).symm
 next hj => apply List.getElem?_eq_none;change 9 ≤ j;omega
private theorem notPositive (n i : ℕ) (h : AtTag (big B n) i) : False := by
 have e := h 7 (by decide);have f:=h 8 (by decide)
 exact grounded39 (positiveCode B n) (i+7) e f
private theorem rightStraddle (w : List ℕ) (i : ℕ) (hi : i<Z.length) (endp : Z.length < i+9) (h : AtTag (Z++w) i) : False := by
 let k:=Z.length-i
 apply (noStraddlingTag k (by dsimp [k];omega) (by dsimp [k];omega)).1
 rw [show Z.length-k=i by dsimp [k];omega];apply List.ext_getElem?;intro j
 rw [List.getElem?_take,List.getElem?_drop];split
 next hj => have e:=h j (by dsimp [k] at hj;omega);rwa [List.getElem?_append_left (by dsimp [k] at hj;omega)] at e
 next hj => apply List.getElem?_eq_none;dsimp [k] at hj;omega
private theorem leftStraddle (v w : List ℕ) (i : ℕ) (hi : i<v.length) (endp : v.length < i+9) (h : AtTag (v++(Z++w)) i) : False := by
 let k:=v.length-i
 have hk : k<9 := by dsimp [k];omega
 have zl : 9 ≤ Z.length := by decide
 apply (noStraddlingTag k (by dsimp [k];omega) hk).2
 apply List.ext_getElem?;intro j;rw [List.getElem?_take,List.getElem?_drop];split
 next hj =>
   have e:=h (k+j) (by omega)
   rw [show i+(k+j)=v.length+j by dsimp [k];omega,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_append_left (by omega)] at e
   exact e
 next hj => symm;apply List.getElem?_eq_none;change 9 ≤ k+j;omega
#print axioms leftStraddle
end OMA.S_oeis_a356677
