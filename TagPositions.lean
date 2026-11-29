import UnitedLeft
namespace OMA.S_oeis_a356677
open private Z from UnitedLeft
private def tag : List ℕ := [0,1,0,2,0,3,0,1,2]
private def checkTag (j : ℕ) : List ℕ → Bool
 | [] => true
 | a::l => (!tag.isPrefixOf (a::l) || (j == 0 || j == 1634)) && checkTag (j+1) l
private theorem checkTag_sound (j i : ℕ) (l : List ℕ) (h : checkTag j l)
 (e : tag.isPrefixOf (l.drop i)) : j+i=0 ∨ j+i=1634 := by
 induction l generalizing j i with
 | nil => simp [tag] at e
 | cons a l ih =>
   simp only [checkTag,Bool.and_eq_true] at h
   cases i with
   | zero => simp only [List.drop_zero] at e;simpa [e] using h.1
   | succ i => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (j+1) i h.2 (by simpa using e)
set_option maxRecDepth 64000
set_option maxHeartbeats 1500000
private theorem tagPositions (i : ℕ) (e : tag.isPrefixOf (Z.drop i)) : i=0 ∨ i=1634 := by
 simpa using checkTag_sound 0 i Z (by decide) e
#print axioms tagPositions
end OMA.S_oeis_a356677
