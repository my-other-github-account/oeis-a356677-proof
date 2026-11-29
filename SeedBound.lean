import NoThreeTag
namespace OMA.S_oeis_a356677
open private Z B big NoSq from UnitedLeft
open private chain from ChainLoc
open private AtTag from TagLocal
open private tag from TagPositions
open private noThreeTag from NoThreeTag
open private marksChain from ChainAlignment
open private tagAtBoth from MiddlePZP
open private starts from ChainLoc
private theorem seedBound (y : List ℕ) (last : y[y.length-1]?=some 3) (ns : List ℕ)
 (a p : ℕ) (cross : a<y.length) (sq : ∀ i, a ≤ i → i < a+p → (y++chain ns)[i]?=(y++chain ns)[i+p]?) : a+2*p ≤ 2*y.length+16 := by
 by_contra! bad
 have mid : y.length+9 ≤ a+p := by omega
 have starts0 : starts ns 0 := by cases ns <;> simp [starts]
 have tags (j) (hj:j<9) : (chain ns)[j]?=tag[j]? := ((by simpa using (marksChain ns 0 starts0).1 j (by omega)) : (chain ns)[j]?=Z[j]?).trans (by simpa using tagAtBoth 0 (Or.inl rfl) j hj)
 have ht : AtTag (chain ns) ((p-1)+1) := by
   intro j hj
   have e:=sq (y.length+j) (by omega) (by omega)
   rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),show y.length+j-y.length=j by omega,show y.length+j+p-y.length=p-1+1+j by omega] at e
   exact e.symm.trans (tags j hj)
 apply noThreeTag ns (p-1) ht
 have e:=sq (y.length-1) (by omega) (by omega)
 rw [List.getElem?_append_left (by omega),List.getElem?_append_right (by omega),show y.length-1+p-y.length=p-1 by omega,last] at e;exact e.symm
#print axioms seedBound
end OMA.S_oeis_a356677
