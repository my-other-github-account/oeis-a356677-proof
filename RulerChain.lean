import ChainSafe
namespace OMA.S_oeis_a356677
open private NoSq ruler ruler_safe Z big B noSq_prefix from UnitedLeft
open private doubleSeam33 from DoubleSeam33
open private chainSafe from ChainSafe
open private chain from ChainLoc
private theorem noFactorSq {ns : List ℕ} (h : NoSq ns) (pre v post : List ℕ) (hne : v≠[]) : ns ≠ pre++v++v++post := by
 rintro rfl
 have pos : 0<v.length := List.length_pos_iff.mpr hne
 apply h pre.length v.length pos (by simp;omega)
 intro i hi ie
 simp only [List.append_assoc,List.getElem?_append_right (show pre.length ≤ i by omega),List.getElem?_append_right (show pre.length ≤ i+v.length by omega)]
 rw [List.getElem?_append_left (by omega),List.getElem?_append_right (by omega),List.getElem?_append_left (by omega),show i+v.length-pre.length-v.length=i-pre.length by omega]
private theorem rulerChain (k : ℕ) (small₀ : NoSq ((Z++big B 0)++Z)) (small₁ : NoSq ((Z++big B 1)++Z)) : NoSq (chain (ruler k)) := by
 apply chainSafe
 · intro n _;cases n with
   | zero => exact small₀
   | succ n => cases n with
     | zero => exact small₁
     | succ n => have h:=doubleSeam33 n;simpa only [Nat.add_comm 2 n] using h
 · exact noSq_prefix (noSq_prefix small₀)
 · exact noFactorSq (ruler_safe k)
#print axioms rulerChain
end OMA.S_oeis_a356677
