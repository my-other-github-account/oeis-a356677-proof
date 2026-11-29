import TagLocal
import PositiveAlias
import TwinWindow
namespace OMA.S_oeis_a356677
open private AtTag tagZloc notPositive rightStraddle leftStraddle from TagLocal
open private Z B big from UnitedLeft
open private tag from TagPositions
open private twinWindow sameAt from TwinWindow
open private positiveAlias from PositiveAlias
set_option maxRecDepth 64000
private theorem locPZP (m n i : ℕ) (h : AtTag (big B m ++ (Z ++ big B n)) i) :
 i=(big B m).length ∨ i=(big B m).length+1634 := by
 let l:=big B m;let r:=big B n
 change AtTag (l++(Z++r)) i at h
 by_cases hl : i<l.length
 · by_cases e : i+9 ≤ l.length
   · exfalso;apply notPositive m i; intro j hj; have v:=h j hj; rwa [List.getElem?_append_left (by omega)] at v
   · exact (leftStraddle l r i hl (by omega) h).elim
 · let d:=i-l.length
   have ih : AtTag (Z++r) d := by
     intro j hj;have v:=h j hj; rw [List.getElem?_append_right (by omega),show i+j-l.length=d+j by dsimp [d];omega] at v;exact v
   by_cases hz : d < Z.length
   · by_cases e : d+9 ≤ Z.length
     · have zz:= tagZloc d (by intro j hj;have v:=ih j hj;rwa [List.getElem?_append_left (by omega)] at v)
       change i=l.length ∨ i=l.length+1634;dsimp [d] at zz;omega
     · exact (rightStraddle r d hz (by omega) ih).elim
   · exfalso;apply notPositive n (d-Z.length);intro j hj; have v:=ih j hj
     rwa [List.getElem?_append_right (by omega),show d+j-Z.length=d-Z.length+j by omega] at v
private theorem tagAtBoth (i : ℕ) (hi : i=0 ∨ i=1634) : AtTag Z i := by
 rcases hi with rfl|rfl <;> intro j hj <;> interval_cases j <;> decide
private theorem middlePZP (m n a p : ℕ) (hp : 0<p) (ha : a ≤ (big B m).length) (he : (big B m).length+3226 ≤ a+2*p) :
 ¬ (∀ i, a ≤ i → i<a+p → (big B m++(Z++big B n))[i]?=(big B m++(Z++big B n))[i+p]?) := by
 let l:=big B m;let r:=big B n;let w:=l++(Z++r)
 change a ≤ l.length at ha;change l.length+3226 ≤ a+2*p at he
 intro sq
 obtain ⟨z,t,which,_,_,dist,eq⟩:=twinWindow w a p l.length (l.length+1634) 9 hp ha (by omega) (by omega) sq
 have marker (d) (hd : d=0 ∨ d=1634) : AtTag w (l.length+d) := by
   have zl : Z.length=3226 := by decide
   intro j hj;change (l++(Z++r))[l.length+d+j]?=tag[j]?
   rw [List.getElem?_append_right (by omega),show l.length+d+j-l.length=d+j by omega,List.getElem?_append_left (by omega)];exact tagAtBoth d hd j hj
 have hz : AtTag w z := by
   rcases which with h|h
   · simpa [h] using marker 0 (Or.inl rfl)
   · simpa [h] using marker 1634 (Or.inr rfl)
 have ht := locPZP m n t (by intro j hj;exact (eq j hj).symm.trans (hz j hj))
 change t=l.length ∨ t=l.length+1634 at ht
 have per : p=1634 := by omega
 subst p;exact positiveAlias m n a ha he sq
#print axioms middlePZP
end OMA.S_oeis_a356677
