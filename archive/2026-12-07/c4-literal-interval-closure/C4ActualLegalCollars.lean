/- Actual legal collar closure: every decorated child has its actual
physical start and both actual neighbors in the inflated hull. -/
import PscVerif.PeriodicPartnerLocalTopology
import C4CollaredSpectrum

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Psc.C4ActualLegalCollars
open Set Function
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology Psc.C4CollaredSpectrum

variable {α : Type*} (S : LengthSubst α)

/-- Exactly the literal occurrence condition of the whole-tile path
construction, now written on its underlying actual tile set. -/
def Occurs (c : Triple α) (T : Set (α×ℝ)) (x : ℝ) : Prop :=
  (c.1,x-S.ℓ c.1)∈T ∧ (middle c,x)∈T ∧
    (c.2.2,x+S.ℓ (middle c))∈T

def LegalTriple : Set (Triple α) :=
  {c | ∃ (T : LocalHull S) (x : ℝ),Occurs S c T.toHull.1 x}

/-- Ordered decorated child occurrences, retaining the physical
start of *every occurrence*, including repeated identical letters. -/
def located : α→List α→α→ℝ→List (Triple α×ℝ)
  | _, [], _, _ => []
  | l, [a], r, x => [((l,a,r),x)]
  | l, a::b::w, r, x => ((l,a,b),x)::located a (b::w) r (x+S.ℓ a)

theorem located_fst (l r : α) (w : List α) (x : ℝ) :
    (located S l w r x).map Prod.fst=decorate l w r := by
  induction w generalizing l x with
  | nil => rfl
  | cons a w ih =>
    cases w with
    | nil => rfl
    | cons b t => simp [located,decorate,ih]

theorem located_middle (l r : α) (w : List α) (x : ℝ) :
    (located S l w r x).map (fun p=>(middle p.1,p.2))=S.place w x := by
  induction w generalizing l x with
  | nil => rfl
  | cons a w ih =>
    cases w with
    | nil => simp [located,middle,place]
    | cons b t =>
      change (a,x)::((located S a (b::t) r (x+S.ℓ a)).map
        (fun p=>(middle p.1,p.2)))=(a,x)::S.place (b::t) (x+S.ℓ a)
      rw [ih]

/-- Literal placement with the two exterior tile witnesses gives
every decorated occurrence. This does not assume independently legal
seams can be spliced, nor require distinct letter names. -/
theorem located_occurs {T : Set (α×ℝ)} (l r : α) (w : List α) (x : ℝ)
    (hl : (l,x-S.ℓ l)∈T)
    (hr : (r,x+(w.map S.ℓ).sum)∈T)
    (hw : ∀ z∈S.place w x,z∈T)
    (p : Triple α×ℝ) (hp : p∈located S l w r x) :
    Occurs S p.1 T p.2 := by
  induction w generalizing l x with
  | nil => simp [located] at hp
  | cons a w ih =>
    have ha : (a,x)∈T := hw _ (by simp [place])
    cases w with
    | nil =>
      simp only [located,List.mem_singleton] at hp
      subst p
      exact ⟨hl,ha,by simpa [middle] using hr⟩
    | cons b t =>
      have hb : (b,x+S.ℓ a)∈T := hw _ (by simp [place])
      simp only [located,List.mem_cons] at hp
      rcases hp with rfl|hp
      · exact ⟨hl,ha,hb⟩
      · apply ih a (x+S.ℓ a)
        · simpa using ha
        · have hh : x+S.ℓ a+((b::t).map S.ℓ).sum =
              x+((a::b::t).map S.ℓ).sum := by simp [add_assoc]
          rw [hh]
          exact hr
        · intro z hz
          exact hw z (List.mem_cons_of_mem _ hz)
        · exact hp

theorem head_in_place {w : List α} (hw : w≠[]) (x : ℝ) :
    (w.head hw,x)∈S.place w x := by
  cases w with
  | nil => exact False.elim (hw rfl)
  | cons a w => simp [place]

/-- Inflate the *actual* three tile occurrence. The exterior letters
are respectively the last image child of the left tile and the first
image child of the right tile. -/
theorem inflated_located {T : Set (α×ℝ)} {c : Triple α} {x : ℝ}
    (h : Occurs S c T x) (p : Triple α×ℝ)
    (hp : p∈located S ((S.σ c.1).getLast (S.ne_nil c.1))
      (S.σ (middle c)) ((S.σ c.2.2).head (S.ne_nil c.2.2)) (S.β*x)) :
    Occurs S p.1 (S.inflate T) p.2 := by
  apply located_occurs S _ _ _ _ _ _ _ p hp
  · refine ⟨(c.1,x-S.ℓ c.1),h.1,?_⟩
    have hh := S.place_last (S.ne_nil c.1) (S.β*(x-S.ℓ c.1))
    rw [S.eigen] at hh
    change ((S.σ c.1).getLast (S.ne_nil c.1),
       S.β*x-S.ℓ ((S.σ c.1).getLast (S.ne_nil c.1))) ∈ _
    convert hh using 2 <;> ring
  · refine ⟨(c.2.2,x+S.ℓ (middle c)),h.2.2,?_⟩
    have hh := head_in_place S (S.ne_nil c.2.2) (S.β*(x+S.ℓ (middle c)))
    rw [S.eigen]
    convert hh using 2 <;> ring
  · intro z hz
    exact ⟨(middle c,x),h.2.1,hz⟩

variable [Nonempty α]

/-- No extra 'closed legal language' premise remains: the child
occurrences really inhabit the inflation of the witnessing hull. -/
theorem legal_closed {c : Triple α} (hc : c∈LegalTriple S)
    {d : Triple α} (hd : d∈collaredWord S.σ S.ne_nil c) :
    d∈LegalTriple S := by
  obtain ⟨T,x,h⟩ := hc
  have hm : d∈(located S ((S.σ c.1).getLast (S.ne_nil c.1))
      (S.σ (middle c)) ((S.σ c.2.2).head (S.ne_nil c.2.2)) (S.β*x)).map Prod.fst := by
    rw [located_fst]
    exact hd
  obtain ⟨p,hp,hp'⟩ := List.mem_map.mp hm
  refine ⟨PeriodicPartnerLocalTopology.inflate S T,p.2,?_⟩
  rw [← hp']
  exact inflated_located S h p hp

noncomputable def legalWord (c : ↥(LegalTriple S)) : List ↥(LegalTriple S) :=
  restrictedWord (collaredWord S.σ S.ne_nil) (LegalTriple S)
    (fun _ hc _ hd=>legal_closed S hc hd) c

theorem legalWord_literal (c : ↥(LegalTriple S)) :
    (legalWord S c).map Subtype.val=collaredWord S.σ S.ne_nil c.val :=
  restricted_literal _ _ _ c

theorem legalWord_raw (c : ↥(LegalTriple S)) :
    (legalWord S c).map (fun d=>middle d.val)=S.σ (middle c.val) := by
  change ((legalWord S c).map (middle ∘ Subtype.val))=_
  rw [← List.map_map,legalWord_literal,collared_raw]

/-- Exact raw/whole-collar commutation, in occurrence order. -/
theorem legalWord_raw_path (c : ↥(LegalTriple S)) :
    (legalWord S c).flatMap (fun d=>[middle d.val]) =
      ([middle c.val] : List α).flatMap S.σ := by
  rw [List.flatMap_singleton,← List.map_eq_flatMap]
  exact legalWord_raw S c

noncomputable instance legalFintype [Fintype α] : Fintype ↥(LegalTriple S) :=
  Fintype.ofFinite _

section Ternary
open Polynomial Matrix Psc.C4TensorSpectrum
variable (S₃ : LengthSubst (Fin 3))

/-- The actual legal hull fixes the closed language. Only the explicit
minimum image length hypothesis from the two-seam spectral argument
remains (the unit determinant case is excluded only in coprimality). -/
theorem actual_collar_root {L : Type} [Field L] [Algebra ℚ L] {z : L}
    (hlen : ∀ a,2≤(S₃.σ a).length)
    (hz : aeval z (wordMatrix (legalWord S₃)).charpoly=0) :
    aeval z (wordMatrix S₃.σ).charpoly=0 ∨ z=0 ∨ ∃ k : ℕ,0<k ∧ z^k=1 := by
  exact legal_collar_root S₃.σ S₃.ne_nil hlen (LegalTriple S₃)
    (fun _ hc _ hd=>legal_closed S₃ hc hd) hz

theorem actual_collar_coprime
    (hlen : ∀ a,2≤(S₃.σ a).length)
    (hi : Irreducible (wordMatrix S₃.σ).charpoly)
    (hn : 1 < |(wordMatrix S₃.σ).det|)
    (d : ℕ) (hd : 2≤d) :
    IsCoprime (wordMatrix (legalWord S₃)).charpoly
      (tensorPower (wordMatrix S₃.σ) d).charpoly := by
  exact legal_collar_tensor_coprime S₃.σ S₃.ne_nil hlen (LegalTriple S₃)
    (fun _ hc _ he=>legal_closed S₃ hc he) hi hn d hd

end Ternary
end Psc.C4ActualLegalCollars
