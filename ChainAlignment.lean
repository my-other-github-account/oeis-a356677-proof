import ChainLoc
namespace OMA.S_oeis_a356677
open private chain starts locChain from ChainLoc
open private AtTag from TagLocal
open private Z B big from UnitedLeft
open private beforeLast after41 from PositiveAlias
open private tagAtBoth from MiddlePZP
open private alignMarked from AlignMarked
set_option maxRecDepth 64000
private theorem marksChain (ns : List ℕ) (y : ℕ) (hy : starts ns y) :
 (∀ j < 3226, (chain ns)[y+j]?=Z[j]?) ∧ (chain ns)[y+3267]? ≠ some 2 ∧ (∀ u, y=u+1 → (chain ns)[u]? ≠ some 2) := by
 have zl : Z.length=3226 := by decide
 induction ns generalizing y with
 | nil =>
   change y=0 at hy;subst y
   refine ⟨by simp [chain],?_,by omega⟩
   change Z[3267]? ≠ some 2;rw [List.getElem?_eq_none (by omega)];decide
 | cons n ns ih =>
   let p:=big B n
   change _ ∧ (Z++(p++chain ns))[y+3267]? ≠ some 2 ∧ _
   rcases hy with h|⟨t,ht,h⟩
   · subst y; refine ⟨?_,?_,by omega⟩
     · intro j hj;change (Z++(p++chain ns))[0+j]?=Z[j]?;rw [Nat.zero_add,List.getElem?_append_left (by omega)]
     · rw [List.getElem?_append_right (by omega),zl];change (p++chain ns)[41]? ≠ some 2
       have e:=after41 n;change p[41]?=some 4 at e
       have bound : 41<p.length := by by_contra! bad;rw [List.getElem?_eq_none bad] at e;contradiction
       rw [List.getElem?_append_left bound,e];decide
   · change y=Z.length+p.length+t at h
     obtain ⟨hz,hr,hl⟩:=ih _ ht
     have shift (j) : (chain (n::ns))[y+j]? = (chain ns)[t+j]? := by
       change (Z++(p++chain ns))[y+j]?=_
       rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),show y+j-Z.length-p.length=t+j by omega]
     refine ⟨fun j hj => (shift j).trans (hz j hj),?_,?_⟩
     · change (chain (n::ns))[y+3267]? ≠ some 2;rw [shift];exact hr
     · intro u hu;cases t with
       | zero =>
         have e:=beforeLast n;change p[p.length-1]?=some (n+4) at e
         have pos : 0<p.length := by by_contra! bad;rw [List.getElem?_eq_none (by omega)] at e;contradiction
         change (Z++(p++chain ns))[u]? ≠ some 2
         rw [List.getElem?_append_right (by omega),List.getElem?_append_left (by omega),show u-Z.length=p.length-1 by omega,e];simp
       | succ v =>
         change (Z++(p++chain ns))[u]? ≠ some 2
         rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),show u-Z.length-p.length=v by omega];exact hl v rfl
private theorem chainAlignment (ns : List ℕ) (a p x) (ax : a ≤ x) (xe : x+3226 ≤ a+2*p) (hx : starts ns x)
 (sq : ∀ i, a ≤ i → i < a+p → (chain ns)[i]?=(chain ns)[i+p]?) :
 ∃ y, starts ns y ∧ (y+p=x ∨ x+p=y) := by
 apply alignMarked (chain ns) (starts ns) (AtTag (chain ns)) a p x ax xe hx _ (locChain ns) _ _ _ _ sq
 · intro y hy;have e:=(marksChain ns y hy).1
   constructor
   · intro j hj;exact (e j (by omega)).trans (by simpa only [Nat.zero_add] using tagAtBoth 0 (Or.inl rfl) j hj)
   · intro j hj;rw [Nat.add_assoc];exact (e _ (by omega)).trans (tagAtBoth _ (Or.inr rfl) j hj)
 · intro z t hz eq j hj;exact (eq j hj).symm.trans (hz j hj)
 · intro y hy;exact ((marksChain ns y hy).1 1633 (by decide)).trans (by decide)
 · intro y hy;exact (marksChain ns y hy).2.1
 · intro y hy;exact (marksChain ns (y+1) hy).2.2 y rfl
#print axioms chainAlignment
end OMA.S_oeis_a356677
