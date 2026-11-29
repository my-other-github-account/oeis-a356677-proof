import ChainAlignment
namespace OMA.S_oeis_a356677
open private chain starts locChain from ChainLoc
open private AtTag from TagLocal
open private Z B big from UnitedLeft
open private beforeLast after41 from PositiveAlias
open private tagAtBoth from MiddlePZP
open private alignMarked from AlignMarked
open private marksChain from ChainAlignment
set_option maxRecDepth 64000
-- A complete zero chunk forces the period to be a difference of chunk starts.
private theorem alignBounds (w : List ℕ) (start : ℕ → Prop) (a p x : ℕ)
 (ax : a ≤ x) (xe : x+3226 ≤ a+2*p) (origin : start x)
 (sq : ∀ i, a ≤ i → i < a+p → w[i]? = w[i+p]?)
 (first : ∀ t, (∀ j < 1634, w[x+j]? = w[t+j]?) → start t)
 (second : ∀ t, (∀ j < 10, w[x+1633+j]? = w[t+j]?) → ∃ y, start y ∧ t=y+1633) :
 ∃ z, start z ∧ start (z+p) ∧ z ≤ a+p ∧ (a ≤ z ∨ a ≤ z+3226) ∧ a ≤ z+p := by
 by_cases h : x+1634≤a+p
 · have he (j) (hj:j<1634) : w[x+j]?=w[x+p+j]? := by simpa only [show x+p+j=x+j+p by omega] using sq (x+j) (by omega) (by omega)
   exact ⟨x,origin,first _ he,by omega,Or.inl ax,by omega⟩
 by_cases h' : a+p≤x
 · have he (j) (hj:j<1634) : w[x+j]?=w[x-p+j]? := by have e:=sq (x-p+j) (by omega) (by omega);rwa [show x-p+j+p=x+j by omega,eq_comm] at e
   exact ⟨x-p,first _ he,by rwa [Nat.sub_add_cancel (by omega)],by omega,Or.inl (by omega),by omega⟩
 · have he' (j) (hj:j<10) : w[x+1633+j]?=w[x+1633-p+j]? := by have e:=sq (x+1633-p+j) (by omega) (by omega);rwa [show x+1633-p+j+p=x+1633+j by omega,eq_comm] at e
   obtain ⟨v,hv,ev⟩:=second _ he'
   exact ⟨v,hv,by rwa [show v+p=x by omega],by omega,Or.inr (by omega),by omega⟩
-- Both tested offsets distinguish the two possible tag origins globally.
private theorem markedBounds (w : List ℕ) (start T : ℕ → Prop) (a p x : ℕ)
 (ax : a ≤ x) (xe : x+3226 ≤ a+2*p) (origin : start x)
 (tags : ∀ y, start y → T y ∧ T (y+1634))
 (loc : ∀ t, T t → ∃ y, start y ∧ (t=y ∨ t=y+1634))
 (copyTag : ∀ z t, T z → (∀ j<9, w[z+j]?=w[t+j]?) → T t)
 (mid : ∀ y, start y → w[y+1633]? = some 2)
 (post : ∀ y, start y → w[y+3267]? ≠ some 2)
 (pre : ∀ y, start (y+1) → w[y]? ≠ some 2)
 (sq : ∀ i, a ≤ i → i < a+p → w[i]? = w[i+p]?) :
 ∃ z, start z ∧ start (z+p) ∧ z ≤ a+p ∧ (a ≤ z ∨ a ≤ z+3226) ∧ a ≤ z+p := by
 apply alignBounds w start a p x ax xe origin sq
 · intro t eq
   obtain ⟨y,hy,h|h⟩ := loc t (copyTag x t (tags x origin).1 (fun j hj => eq j (by omega)))
   · simpa [h] using hy
   · exfalso;apply post y hy
     have h' := eq 1633 (by decide)
     rw [mid x origin,h,show y+1634+1633=y+3267 by omega] at h';exact h'.symm
 · intro t eq
   have ht : T (t+1) := copyTag (x+1634) (t+1) (tags x origin).2 (by
     intro j hj;simpa only [show x+1633+(1+j)=x+1634+j by omega,show t+(1+j)=t+1+j by omega] using eq (1+j) (by omega))
   obtain ⟨y,hy,h|h⟩ := loc _ ht
   · exfalso;apply pre t (h.symm ▸ hy)
     have e:=eq 0 (by decide);simp only [Nat.add_zero,mid x origin] at e;exact e.symm
   · exact ⟨y,hy,by omega⟩
private theorem chainBounds (ns : List ℕ) (a p x) (ax : a ≤ x) (xe : x+3226 ≤ a+2*p) (hx : starts ns x)
 (sq : ∀ i, a ≤ i → i < a+p → (chain ns)[i]?=(chain ns)[i+p]?) :
 ∃ z, starts ns z ∧ starts ns (z+p) ∧ z ≤ a+p ∧ (a ≤ z ∨ a ≤ z+3226) ∧ a ≤ z+p := by
 apply markedBounds (chain ns) (starts ns) (AtTag (chain ns)) a p x ax xe hx _ (locChain ns) _ _ _ _ sq
 · intro y hy;have e:=(marksChain ns y hy).1
   constructor
   · intro j hj;exact (e j (by omega)).trans (by simpa only [Nat.zero_add] using tagAtBoth 0 (Or.inl rfl) j hj)
   · intro j hj;rw [Nat.add_assoc];exact (e _ (by omega)).trans (tagAtBoth _ (Or.inr rfl) j hj)
 · intro z t hz eq j hj;exact (eq j hj).symm.trans (hz j hj)
 · intro y hy;exact ((marksChain ns y hy).1 1633 (by decide)).trans (by decide)
 · intro y hy;exact (marksChain ns y hy).2.1
 · intro y hy;exact (marksChain ns (y+1) hy).2.2 y rfl
#print axioms chainBounds
end OMA.S_oeis_a356677