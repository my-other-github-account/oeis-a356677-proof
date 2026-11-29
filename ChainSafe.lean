import FullZSource
import DoubleSeam33
namespace OMA.S_oeis_a356677
open private starts chain tailFrom from ChainLoc
open private Z B big NoSq from UnitedLeft
set_option maxRecDepth 64000
open private fullZSource from FullZSource
private theorem localOrFull (ns : List ℕ) (localOK : ∀ n∈ns, NoSq ((Z++big B n)++Z)) (zok : NoSq Z)
 (a p : ℕ) (hp : 0<p) (hb : a+2*p ≤ (chain ns).length)
 (sq : ∀ i, a ≤ i → i < a+p → (chain ns)[i]?=(chain ns)[i+p]?) :
 ∃ x, starts ns x ∧ a ≤ x ∧ x+Z.length ≤ a+2*p := by
 induction ns generalizing a with
 | nil => exact (zok a p hp hb sq).elim
 | cons n ns ih =>
   let u:=Z++big B n
   have w : chain (n::ns)=u++chain ns := by simp [u,chain,List.append_assoc]
   obtain ⟨post,tail⟩:=tailFrom ns
   by_cases before : a+2*p ≤ u.length+Z.length
   · exfalso;apply localOK n (by simp) a p hp (by change _ ≤ (u++Z).length;simpa using before)
     intro i ai ip;have e:=sq i ai ip
     rw [w,tail,←List.append_assoc,List.getElem?_append_left (show i < (u++Z).length by rw [List.length_append];omega),List.getElem?_append_left (show i+p < (u++Z).length by rw [List.length_append];omega)] at e;exact e
   · by_cases cross : a ≤ u.length
     · exact ⟨u.length,Or.inr ⟨0,by cases ns <;> simp [starts],by simp [u]⟩,cross,by omega⟩
     · have b : a-u.length+2*p ≤ (chain ns).length := by rw [w,List.length_append] at hb;omega
       have e (i) (ai : a-u.length ≤ i) (ip : i<a-u.length+p) : (chain ns)[i]?=(chain ns)[i+p]? := by
         have h:=sq (u.length+i) (by omega) (by omega)
         rw [w,List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),show u.length+i-u.length=i by omega,show u.length+i+p-u.length=i+p by omega] at h;exact h
       obtain ⟨x,hx,ax,xe⟩:=ih (fun m hm => localOK m (by simp [hm])) (a-u.length) b e
       exact ⟨u.length+x,Or.inr ⟨x,hx,by simp [u]⟩,by omega,by omega⟩
private theorem chainSafe (ns : List ℕ) (localOK : ∀ n∈ns, NoSq ((Z++big B n)++Z)) (zok : NoSq Z)
 (source : ∀ pre v post : List ℕ, v≠[] → ns≠pre++v++v++post) : NoSq (chain ns) := by
 intro a p hp hb sq
 obtain ⟨x,hx,ax,xe⟩:=localOrFull ns localOK zok a p hp hb sq
 have zl : Z.length=3226 := by decide
 obtain ⟨pre,v,post,ne,he⟩:=fullZSource ns a p x hp ax (by omega) hx sq
 exact source pre v post ne he
#print axioms chainSafe
end OMA.S_oeis_a356677
