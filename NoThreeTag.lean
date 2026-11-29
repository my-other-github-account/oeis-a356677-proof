import ChainAlignment
namespace OMA.S_oeis_a356677
open private starts chain locChain from ChainLoc
open private Z B big from UnitedLeft
open private marksChain from ChainAlignment
open private AtTag from TagLocal
open private beforeLast from PositiveAlias
set_option maxRecDepth 64000
private theorem beforeThree (ns : List ℕ) (x) (hx : starts ns (x+1)) : (chain ns)[x]? ≠ some 3 := by
 induction ns generalizing x with
 | nil => change x+1=0 at hx;omega
 | cons n ns ih =>
   let u := big B n
   rcases hx with h|⟨t,ht,he⟩
   · omega
   · change x+1=Z.length+u.length+t at he
     change (Z++(u++chain ns))[x]? ≠ some 3
     cases t with
     | zero =>
       have h:=beforeLast n;change u[u.length-1]?=some (n+4) at h
       have pos : 0<u.length := by by_contra! h';rw [List.getElem?_eq_none (by omega)] at h;contradiction
       rw [List.getElem?_append_right (by omega),List.getElem?_append_left (by omega),show x-Z.length=u.length-1 by omega,h];simp
     | succ t =>
       rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),show x-Z.length-u.length=t by omega];exact ih t ht
private theorem noThreeTag (ns : List ℕ) (i) (ht : AtTag (chain ns) (i+1)) : (chain ns)[i]? ≠ some 3 := by
 obtain ⟨y,hy,h|h⟩:=locChain ns (i+1) ht
 · exact beforeThree _ _ (h.symm ▸ hy)
 · have e:=(marksChain ns y hy).1 1633 (by decide)
   rw [show i=y+1633 by omega,e];decide
#print axioms noThreeTag
end OMA.S_oeis_a356677
