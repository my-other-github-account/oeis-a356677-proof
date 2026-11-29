import EndpointD
namespace OMA.S_oeis_a356677
open private D posBig endD prefixD from EndpointD
open private Z from UnitedLeft
private def enc (u : List ℕ) := u.flatMap D
private theorem dpos (n) : 0<(D n).length := by simp [D];have := posBig n;omega
-- At a reversed cut the first letter already determines the level.
private theorem revHead (n) : (D n).reverse[0]?=some (n+4) := by
 rw [List.getElem?_reverse (by have := dpos n;omega)];simpa using endD n
private def revEnc (u : List ℕ) := u.flatMap (fun n => (D n).reverse)
private theorem peelRev (u l : List ℕ) (k : ℕ) (h : (revEnc u).take k = (revEnc l).take k)
 (cover : ∀ a n b, u=a++n::b → (revEnc a).length<k) : u <+: l := by
 induction u generalizing l k with
 | nil => simp
 | cons n ns ih =>
   have hk : 0<k := cover [] n ns rfl
   have e:=congrArg (fun w : List ℕ => w[0]?) h
   simp only [List.getElem?_take_of_lt hk] at e
   cases l with
   | nil =>
     change ((D n).reverse++revEnc ns)[0]?=none at e
     rw [List.getElem?_append_left (by simpa using dpos n),revHead] at e;contradiction
   | cons m ms =>
     change ((D n).reverse++revEnc ns)[0]?=((D m).reverse++revEnc ms)[0]? at e
     rw [List.getElem?_append_left (by simpa using dpos n),List.getElem?_append_left (by simpa using dpos m),revHead,revHead] at e
     have eq : n=m := by simpa using e
     subst m;simp only [List.cons_prefix_cons,true_and]
     apply ih ms (k-(D n).reverse.length)
     · change ((D n).reverse++revEnc ns).take k=((D n).reverse++revEnc ms).take k at h
       simpa [List.take_append] using h
     · intro a i b he;have hv:=cover (n::a) i b (by simp [he]);change ((D n).reverse++revEnc a).length<k at hv;rw [List.length_append] at hv;omega
#print axioms peelRev
end OMA.S_oeis_a356677
