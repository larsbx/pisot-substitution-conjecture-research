import C4StackCells

namespace Psc.C4LiteralStackPaths
open Function Set
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology Psc.PeriodicPartnerRealization
open Psc.C4StackRelation Psc.C4StackCells Psc.C4IntervalWords
variable {S : LengthSubst (Fin 3)} (P : PisotData S)
variable (hR : Bijective (inflateH (S := S)))

/-- One actual stack edge is the interval from a class cut to its next
class cut. Its label contains every actual class-member tile covering it. -/
def StackStep (A : LocalHull S) (a b : ℝ) (L : Set (Fin 3 × ℝ)) : Prop :=
  StackCut P hR A a ∧ StackCut P hR A b ∧ a<b ∧
    (∀ x, a<x → x<b → ¬ StackCut P hR A x) ∧ L=StackLabel P hR A a

theorem step_length (hβ : 1 < S.β) {A : LocalHull S} {a b : ℝ} {L : Set (Fin 3 × ℝ)}
    (h : StackStep P hR A a b L) :
    (∃ p ∈ L, b-a=p.2+S.ℓ p.1) ∧ ∀ p ∈ L, b-a≤p.2+S.ℓ p.1 := by
  obtain ⟨d,hd,hcut,hn,hp,hm⟩ := next_cut_of_label P hR hβ A a
  have he : b=a+d := by
    rcases lt_trichotomy b (a+d) with hlt | he | hgt
    · exact False.elim (hn b h.2.2.1 hlt h.2.1)
    · exact he
    · exact False.elim (h.2.2.2.1 (a+d) (by linarith) hgt hcut)
  rw [he,add_sub_cancel_left,h.2.2.2.2]
  exact ⟨hp,hm⟩

theorem step_unique {A : LocalHull S} {a b c : ℝ} {L M : Set (Fin 3 × ℝ)}
    (h : StackStep P hR A a b L) (h' : StackStep P hR A a c M) : b=c ∧ L=M := by
  refine ⟨?_,h.2.2.2.2.trans h'.2.2.2.2.symm⟩
  rcases lt_trichotomy b c with hl | he | hg
  · exact False.elim (h'.2.2.2.1 b h.2.2.1 hl h.2.1)
  · exact he
  · exact False.elim (h.2.2.2.1 c h'.2.2.1 hg h'.2.1)

theorem step_rep {A B : LocalHull S} (h : StackRel P hR A B)
    (a b : ℝ) (L : Set (Fin 3 × ℝ)) :
    StackStep P hR A a b L ↔ StackStep P hR B a b L := by
  unfold StackStep
  simp only [cut_representative P hR h,stackLabel_rep P hR h]

inductive StackPath (A : LocalHull S) : ℝ → ℝ → List (Set (Fin 3 × ℝ)) → Prop
  | nil (a : ℝ) : StackPath A a a []
  | cons {a b c : ℝ} {L : Set (Fin 3 × ℝ)} {w : List (Set (Fin 3 × ℝ))} :
      StackStep P hR A a b L → StackPath A b c w → StackPath A a c (L::w)

theorem path_order {A : LocalHull S} {a b : ℝ} {w : List (Set (Fin 3 × ℝ))}
    (h : StackPath P hR A a b w) : a≤b := by
  induction h with
  | nil => exact le_rfl
  | cons h _ ih => exact h.2.2.1.le.trans ih

theorem path_unique {A : LocalHull S} {a b : ℝ} {w v : List (Set (Fin 3 × ℝ))}
    (h : StackPath P hR A a b w) (h' : StackPath P hR A a b v) : w=v := by
  induction h generalizing v with
  | nil a =>
    cases h' with
    | nil => rfl
    | cons hs ht => exact False.elim (not_lt_of_ge (path_order P hR ht) hs.2.2.1)
  | cons hs ht ih =>
    cases h' with
    | nil => exact False.elim (not_lt_of_ge (path_order P hR ht) hs.2.2.1)
    | cons hs' ht' =>
      obtain ⟨he,hL⟩ := step_unique P hR hs hs'
      subst_vars
      exact congrArg (List.cons _) (ih ht')

theorem path_rep {A B : LocalHull S} (h : StackRel P hR A B)
    {a b : ℝ} {w : List (Set (Fin 3 × ℝ))}
    (hp : StackPath P hR A a b w) : StackPath P hR B a b w := by
  induction hp with
  | nil a => exact .nil a
  | cons hs ht ih => exact .cons ((step_rep P hR h _ _ _).mp hs) ih

/-- Every interval between class-member vertices has a finite literal
stack path. The recursion is bounded by the uniform separation of
class cuts; no limiting or unrealized cell is introduced. -/
theorem exists_path (hβ : 1 < S.β) (A : LocalHull S) {a b : ℝ}
    (hab : a≤b) (ha : StackCut P hR A a) (hb : StackCut P hR A b) :
    ∃ w, StackPath P hR A a b w := by
  obtain ⟨δ,hδ,hgap⟩ := stackCut_gap P hR hβ
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/δ)
  have haux : ∀ n : ℕ, ∀ a b : ℝ, a≤b → b-a≤(n:ℝ)*δ →
      StackCut P hR A a → StackCut P hR A b → ∃ w, StackPath P hR A a b w := by
    intro n
    induction n with
    | zero =>
      intro a b hab hlen ha hb
      have he : b=a := by simp at hlen; linarith
      subst b
      exact ⟨[],.nil a⟩
    | succ n ih =>
      intro a b hab hlen ha hb
      by_cases he : a=b
      · subst b
        exact ⟨[],.nil a⟩
      have hlt : a<b := lt_of_le_of_ne hab he
      obtain ⟨d,hd,hcut,hnext,_,_⟩ := next_cut_of_label P hR hβ A a
      have hdδ : δ≤d := by
        by_contra! hsmall
        have h := hgap A a (a+d) ha hcut (by
          rw [show a-(a+d) = -d by ring,abs_neg,abs_of_pos hd]
          exact hsmall)
        linarith
      have hle : a+d≤b := by
        by_contra! hn
        exact hnext b hlt hn hb
      have hlen' : b-(a+d)≤(n:ℝ)*δ := by
        rw [Nat.cast_succ,add_mul,one_mul] at hlen
        linarith
      obtain ⟨w,hw⟩ := ih (a+d) b hle hlen' hcut hb
      exact ⟨StackLabel P hR A a::w,.cons ⟨ha,hcut,by linarith,hnext,rfl⟩ hw⟩
  exact haux n a b hab ((div_lt_iff₀ hδ).mp hn).le ha hb

/-- Two raw tilings in one actual stack class have exactly the same
literal stack edge path between any pair of shared original cuts. -/
theorem shared_stack_path (hβ : 1 < S.β) {A B : LocalHull S}
    (h : StackRel P hR A B) {a b : ℝ} (hab : a≤b)
    (ha : ∃ c, (c,a)∈A.toHull.1) (hb : ∃ c, (c,b)∈A.toHull.1) :
    ∃ w, StackPath P hR A a b w ∧ StackPath P hR B a b w ∧
      ∀ v, StackPath P hR B a b v → v=w := by
  obtain ⟨w,hw⟩ := exists_path P hR hβ A hab
    ⟨A,stack_reflexive P hR A,ha⟩ ⟨A,stack_reflexive P hR A,hb⟩
  have hw' := path_rep P hR h hw
  exact ⟨w,hw,hw',fun v hv => path_unique P hR hv hw'⟩

end Psc.C4LiteralStackPaths
