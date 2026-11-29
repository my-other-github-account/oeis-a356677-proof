import MiddlePZP
import AlignMarked
namespace OMA.S_oeis_a356677
open private AtTag tagZloc notPositive rightStraddle leftStraddle from TagLocal
open private Z B big from UnitedLeft
private def chain : List ℕ → List ℕ
 | [] => Z
 | n::ns => Z ++ (big B n ++ chain ns)
private def starts : List ℕ → ℕ → Prop
 | [],y => y=0
 | n::ns,y => y=0 ∨ ∃ t, starts ns t ∧ y=Z.length+(big B n).length+t
private theorem tailFrom (ns) : ∃ v, chain ns=Z++v := by cases ns <;> simp [chain]
private theorem locChain (ns : List ℕ) (i) (h : AtTag (chain ns) i) :
 ∃ y, starts ns y ∧ (i=y ∨ i=y+1634) := by
 induction ns generalizing i with
 | nil => exact ⟨0,rfl,tagZloc i h⟩
 | cons n ns ih =>
   let p:=big B n
   change AtTag (Z++(p++chain ns)) i at h
   by_cases hz : i < Z.length
   · by_cases he : i+9 ≤ Z.length
     · refine ⟨0,Or.inl rfl,tagZloc i ?_⟩; intro j hj;have e:=h j hj;rwa [List.getElem?_append_left (by omega)] at e
     · exact (rightStraddle _ i hz (by omega) h).elim
   · let d:=i-Z.length
     have h' : AtTag (p++chain ns) d := by
       intro j hj;have e:=h j hj;rwa [List.getElem?_append_right (by omega),show i+j-Z.length=d+j by dsimp [d];omega] at e
     by_cases hd : d<p.length
     · by_cases he : d+9 ≤ p.length
       · exfalso;apply notPositive n d;intro j hj;have e:=h' j hj;rwa [List.getElem?_append_left (by omega)] at e
       · obtain ⟨v,hv⟩:=tailFrom ns;rw [hv] at h';exact (leftStraddle p v d hd (by omega) h').elim
     · have tail : AtTag (chain ns) (d-p.length) := by
         intro j hj;have e:=h' j hj;rwa [List.getElem?_append_right (by omega),show d+j-p.length=d-p.length+j by omega] at e
       obtain ⟨t,ht,hor⟩:=ih _ tail
       refine ⟨Z.length+p.length+t,Or.inr ⟨t,ht,rfl⟩,?_⟩;dsimp [d] at *;omega
#print axioms locChain
end OMA.S_oeis_a356677
