import RenewalReflection

/-! Finite seed closure by actual terminal reduction rows. A supplied proof of
native finiteness is erased from the executable worklist loop; the bound
used to justify its termination is not an input to the algorithm. -/
namespace Psc.RenewalEnumeration
open Psc.Descendants Psc.RenewalReflection

abbrev Carrier := Finset Pair

def grow (s : Sigma) (C : Carrier) : Carrier :=
  C ∪ C.biUnion (fun p => (terminalRow s p).toFinset)

theorem mem_grow (s : Sigma) (C : Carrier) (q : Pair) :
    q ∈ grow s C ↔ q ∈ C ∨ ∃ p ∈ C, ChildNC s p q := by
  simp [grow, mem_terminalRow]

theorem subset_grow (s : Sigma) (C : Carrier) : C ⊆ grow s C :=
  fun q hq => (mem_grow s C q).2 (.inl hq)

theorem grow_mono (s : Sigma) {C D : Carrier} (h : C ⊆ D) :
    grow s C ⊆ grow s D := by
  intro q hq
  rcases (mem_grow s C q).1 hq with hq | ⟨p,hp,he⟩
  · exact (mem_grow s D q).2 (.inl (h hq))
  · exact (mem_grow s D q).2 (.inr ⟨p,h hp,he⟩)

theorem native_closed (s : Sigma) {p q : Pair}
    (hp : p ∈ bpaStatesNC s) (h : ChildNC s p q) : q ∈ bpaStatesNC s := by
  obtain ⟨r,hr,hp⟩ := hp
  exact ⟨r,hr,hp.tail h⟩

theorem grow_subset_native (s : Sigma) (C : Carrier) (hC : ↑C ⊆ bpaStatesNC s) :
    ↑(grow s C) ⊆ bpaStatesNC s := by
  intro q hq
  rcases (mem_grow s C q).1 hq with hq | ⟨p,hp,he⟩
  · exact hC hq
  · exact native_closed s (hC hp) he

theorem seeds_native (s : Sigma) :
    ↑(seeds : Carrier) ⊆ bpaStatesNC s := fun r h => ⟨r,h,.refl⟩

/-- Equality is a closure certificate, not just a size or hash comparison. -/
theorem fixed_exact (s : Sigma) (C : Carrier) (hC : ↑C ⊆ bpaStatesNC s)
    (hseed : (seeds : Carrier) ⊆ C) (hfix : grow s C = C) :
    (↑C : Set Pair) = bpaStatesNC s := by
  apply Set.Subset.antisymm hC
  apply bpaStatesNC_subset s hseed
  intro p hp hne q hq
  rw [← hfix]
  exact (mem_grow s C q).2 (.inr ⟨p,hp,⟨hne,hq⟩⟩)

/-- Iterated literal saturation from an arbitrary finite starting set. -/
def layer (s : Sigma) (A : Carrier) : Nat → Carrier
  | 0 => A
  | n+1 => grow s (layer s A n)

theorem layer_step (s : Sigma) (A : Carrier) (n : Nat) :
    layer s A n ⊆ layer s A (n+1) := subset_grow s _

theorem layer_subset (s : Sigma) (A : Carrier) (hA : ↑A ⊆ bpaStatesNC s)
    (n : Nat) : ↑(layer s A n) ⊆ bpaStatesNC s := by
  induction n with
  | zero => exact hA
  | succ n ih => exact grow_subset_native s _ ih

theorem initial_subset_layer (s : Sigma) (A : Carrier) (n : Nat) :
    A ⊆ layer s A n := by
  induction n with
  | zero => exact Finset.Subset.rfl
  | succ n ih => exact ih.trans (layer_step s A n)

/-- Exact length-bounded reachability: a layer is neither an approximation
nor dependent on the input order of a graph supplied by a producer. -/
theorem mem_layer_iff (s : Sigma) (A : Carrier) (n : Nat) (q : Pair) :
    q ∈ layer s A n ↔ ∃ p ∈ A, ∃ k ≤ n, PathN s k p q := by
  induction n generalizing q with
  | zero =>
    constructor
    · intro h; exact ⟨q,h,0,le_rfl,.zero q⟩
    · rintro ⟨p,hp,k,hk,hpath⟩
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst k
      cases hpath
      exact hp
  | succ n ih =>
    change q ∈ grow s (layer s A n) ↔ _
    constructor
    · intro h
      rcases (mem_grow s _ q).1 h with h | ⟨p,hp,he⟩
      · obtain ⟨r,hr,k,hk,hpath⟩ := (ih q).1 h
        exact ⟨r,hr,k,Nat.le_succ_of_le hk,hpath⟩
      · obtain ⟨r,hr,k,hk,hpath⟩ := (ih p).1 hp
        exact ⟨r,hr,k+1,Nat.succ_le_succ hk,hpath.tail he⟩
    · rintro ⟨p,hp,k,hk,hpath⟩
      by_cases hkn : k ≤ n
      · exact (mem_grow s _ q).2 (.inl ((ih q).2 ⟨p,hp,k,hkn,hpath⟩))
      · have hk' : k = n+1 := by omega
        subst k
        -- Split a length-(n+1) path at its final edge.
        have splitPath : ∀ {m : Nat} {u v : Pair}, PathN s (m+1) u v →
            ∃ z, PathN s m u z ∧ ChildNC s z v := by
          intro m
          induction m with
          | zero =>
            intro u v h
            cases h with
            | succ he ht => cases ht; exact ⟨u,.zero u,he⟩
          | succ m hm =>
            intro u v h
            cases h with
            | succ he ht =>
              obtain ⟨z,hz,hl⟩ := hm ht
              exact ⟨z,.succ he hz,hl⟩
        obtain ⟨z,hz,he⟩ := splitPath hpath
        exact (mem_grow s _ q).2 (.inr ⟨z,(ih z).2 ⟨p,hp,n,le_rfl,hz⟩,he⟩)

theorem stable_next (s : Sigma) (A : Carrier) (n : Nat)
    (h : grow s (layer s A n) = layer s A n) :
    grow s (layer s A (n+1)) = layer s A (n+1) := by
  change grow s (grow s (layer s A n)) = grow s (layer s A n)
  rw [h, h]

theorem card_growth (s : Sigma) (A : Carrier) (n : Nat)
    (h : grow s (layer s A n) ≠ layer s A n) :
    A.card + n < (layer s A (n+1)).card := by
  induction n with
  | zero =>
    have hs : A ⊂ grow s A := Finset.ssubset_iff_subset_ne.mpr
      ⟨subset_grow s A, fun e => h e.symm⟩
    simpa [layer] using Finset.card_lt_card hs
  | succ n ih =>
    have hn : grow s (layer s A n) ≠ layer s A n :=
      fun he => h (stable_next s A n he)
    have hc := ih hn
    have hs : layer s A (n+1) ⊂ grow s (layer s A (n+1)) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨subset_grow s _, fun e => h e.symm⟩
    have hcc := Finset.card_lt_card hs
    change A.card + (n+1) < (grow s (layer s A (n+1))).card
    omega

/-- The finite envelope need not be the actual carrier or be closed.
Only containment of every actual layer is required. The bound counts
strict new-state additions, rather than the number of literal edges. -/
theorem fixed_at_card_bound (s : Sigma) (A D : Carrier)
    (hD : ∀ n, layer s A n ⊆ D) :
    grow s (layer s A (D.card - A.card)) = layer s A (D.card - A.card) := by
  by_contra h
  have hg := card_growth s A (D.card - A.card) h
  have ha : A.card ≤ D.card := Finset.card_le_card (hD 0)
  have hb := Finset.card_le_card (hD (D.card - A.card + 1))
  omega

/-- One literal seed-reachable envelope yields exact complete enumeration
at the explicit cardinal budget. -/
theorem exact_at_card_bound (s : Sigma) (D : Carrier)
    (hD : bpaStatesNC s ⊆ (↑D : Set Pair)) :
    (↑(layer s seeds (D.card - (seeds : Carrier).card)) : Set Pair) = bpaStatesNC s := by
  have hs := seeds_native s
  apply fixed_exact s _ (layer_subset s _ hs _) (initial_subset_layer s _ _)
  exact fixed_at_card_bound s seeds D (fun n q hq => hD (layer_subset s _ hs n hq))

/-- This executable bounded loop checks fixed points before returning.
It never returns a finite incomplete set on fuel exhaustion. -/
def scan (s : Sigma) : Nat → Carrier → Option Carrier
  | 0, C => if grow s C = C then some C else none
  | n+1, C => if grow s C = C then some C else scan s n (grow s C)

theorem scan_sound (s : Sigma) (n : Nat) (A C : Carrier)
    (h : scan s n A = some C) :
    A ⊆ C ∧ grow s C = C ∧ ∃ k ≤ n, layer s A k = C := by
  induction n generalizing A with
  | zero =>
    simp only [scan] at h
    split at h
    · next he =>
      obtain rfl := Option.some.inj h
      exact ⟨Finset.Subset.rfl, he, 0, le_rfl, rfl⟩
    · contradiction
  | succ n ih =>
    simp only [scan] at h
    split at h
    · next he =>
      obtain rfl := Option.some.inj h
      exact ⟨Finset.Subset.rfl,he,0,Nat.zero_le _,rfl⟩
    · obtain ⟨hs,hfix,k,hk,hl⟩ := ih _ h
      refine ⟨(subset_grow s A).trans hs,hfix,k+1,Nat.succ_le_succ hk,?_⟩
      have shift : ∀ j, layer s A (j+1) = layer s (grow s A) j := by
        intro j
        induction j with
        | zero => rfl
        | succ j ihj => change grow s (layer s A (j+1)) = grow s (layer s (grow s A) j); rw [ihj]
      exact (shift k).trans hl

theorem scan_complete (s : Sigma) (n : Nat) (A : Carrier)
    (h : grow s (layer s A n) = layer s A n) : ∃ C, scan s n A = some C := by
  induction n generalizing A with
  | zero =>
    change grow s A = A at h
    exact ⟨A, by simp [scan,h]⟩
  | succ n ih =>
    by_cases he : grow s A = A
    · exact ⟨A,by simp [scan,he]⟩
    · have shift : ∀ j, layer s A (j+1) = layer s (grow s A) j := by
        intro j
        induction j with
        | zero => rfl
        | succ j ihj => change grow s (layer s A (j+1)) = grow s (layer s (grow s A) j); rw [ihj]
      rw [shift n] at h
      obtain ⟨C,hC⟩ := ih _ h
      exact ⟨C,by simp [scan,he,hC]⟩

theorem scan_native_exact (s : Sigma) (n : Nat) (C : Carrier)
    (h : scan s n seeds = some C) : (↑C : Set Pair) = bpaStatesNC s := by
  obtain ⟨hs,hfix,k,_,hk⟩ := scan_sound s n seeds C h
  have hC : ↑C ⊆ bpaStatesNC s := by rw [← hk]; exact layer_subset s _ (seeds_native s) k
  exact fixed_exact s C hC hs hfix

theorem scan_native_complete (s : Sigma) (D : Carrier)
    (hD : bpaStatesNC s ⊆ (↑D : Set Pair)) :
    ∃ C, scan s (D.card - (seeds : Carrier).card) seeds = some C ∧
      (↑C : Set Pair) = bpaStatesNC s := by
  obtain ⟨C,hc⟩ := scan_complete s _ seeds
    (fixed_at_card_bound s seeds D (fun n q hq => hD (layer_subset s _ (seeds_native s) n hq)))
  exact ⟨C,hc,scan_native_exact s _ C hc⟩


/-- Any reached state remains inside an actually closed carrier. -/
theorem reachable_in_fixed (s : Sigma) (C : Carrier) (hfix : grow s C = C)
    {p q : Pair} (hp : p ∈ C) (hpath : Relation.ReflTransGen (ChildNC s) p q) : q ∈ C := by
  induction hpath with
  | refl => exact hp
  | tail _ he ih =>
    rw [← hfix]
    exact (mem_grow s C _).2 (.inr ⟨_,ih,he⟩)

/-- The selected coincidence depth is at most N-1 for every productive
state in a certified N-state native envelope. No claim of inevitability. -/
theorem productive_hit_card_bound (s : Sigma) (D : Carrier)
    (hD : bpaStatesNC s ⊆ (↑D : Set Pair)) (p : Pair)
    (hp : p ∈ bpaStatesNC s) (hprod : Psc.StrictSystem.Productive s p) :
    ∃ q, q.1 = q.2 ∧ ∃ k ≤ D.card - 1, PathN s k p q := by
  have ha : ↑({p} : Carrier) ⊆ bpaStatesNC s := by
    intro r hr
    have he : r = p := Finset.mem_singleton.mp hr
    simpa only [he] using hp
  have hcontain : ∀ n, layer s {p} n ⊆ D :=
    fun n r hr => hD (layer_subset s _ ha n hr)
  have hfix := fixed_at_card_bound s {p} D hcontain
  simp only [Finset.card_singleton] at hfix
  obtain ⟨q,hq,hdiag⟩ := hprod
  have hi : p ∈ layer s {p} (D.card - 1) :=
    initial_subset_layer s {p} _ (Finset.mem_singleton_self p)
  have hmem := reachable_in_fixed s _ hfix hi hq
  obtain ⟨r,hr,k,hk,hpath⟩ := (mem_layer_iff s _ _ q).1 hmem
  have he : r = p := Finset.mem_singleton.mp hr
  subst r
  exact ⟨q,hdiag,k,hk,hpath⟩

/-- Literal finite-closure loop with no externally supplied integer budget.
The proof of native finiteness is used only to justify well-founded recursion;
the loop itself tests exact equality and adds actual literal children. -/
def enumerateFrom (s : Sigma) (h : (bpaStatesNC s).Finite)
    (A : Carrier) (hA : ↑A ⊆ bpaStatesNC s) :
    {C : Carrier // (↑C : Set Pair) ⊆ bpaStatesNC s ∧ A ⊆ C ∧ grow s C = C} :=
  if he : grow s A = A then ⟨A,hA,Finset.Subset.rfl,he⟩
  else
    let B := enumerateFrom s h (grow s A) (grow_subset_native s A hA)
    ⟨B.val,B.property.1,(subset_grow s A).trans B.property.2.1,B.property.2.2⟩
termination_by h.toFinset.card - A.card
decreasing_by
  have hsub : grow s A ⊆ h.toFinset := by
    intro p hp
    exact h.mem_toFinset.mpr (grow_subset_native s A hA hp)
  have hsize := Finset.card_le_card hsub
  have hstrict : A ⊂ grow s A :=
    Finset.ssubset_iff_subset_ne.mpr ⟨subset_grow s A,fun e => he e.symm⟩
  have hlt := Finset.card_lt_card hstrict
  omega

/-- Total executable enumeration at the exact mathematical G1 interface.
No cap, supplied state list, or rank guess enters the executable loop. -/
def enumerateNative (s : Sigma) (h : (bpaStatesNC s).Finite) :
    {C : Carrier // (↑C : Set Pair) = bpaStatesNC s} :=
  let C := enumerateFrom s h seeds (seeds_native s)
  ⟨C.val,fixed_exact s C.val C.property.1 C.property.2.1 C.property.2.2⟩

theorem enumerateNative_exact (s : Sigma) (h : (bpaStatesNC s).Finite) :
    (↑(enumerateNative s h).val : Set Pair) = bpaStatesNC s :=
  (enumerateNative s h).property

/-- Finite literal word universe: all ternary words up to length L.
This is an upper envelope, not a substitute for actual reachable states. -/
def wordBall : Nat → Finset (List (Fin 3))
  | 0 => {[]}
  | n+1 => insert [] ((Finset.univ : Finset (Fin 3)).biUnion
      (fun a => (wordBall n).image (List.cons a)))

theorem mem_wordBall (n : Nat) (w : List (Fin 3)) :
    w ∈ wordBall n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero => cases w <;> simp [wordBall]
  | succ n ih =>
    cases w with
    | nil => simp [wordBall]
    | cons a w =>
      simp only [wordBall,Finset.mem_insert, List.cons_ne_nil, false_or,
        Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_image,
        List.cons.injEq,List.length_cons,Nat.add_le_add_iff_right]
      constructor
      · rintro ⟨b,v,hv,hba,hvw⟩
        subst v
        exact (ih w).1 hv
      · intro h
        exact ⟨a,w,(ih w).2 h,rfl,rfl⟩

def wordCount : Nat → Nat
  | 0 => 1
  | n+1 => 1 + 3 * wordCount n

theorem card_wordBall_le (n : Nat) : (wordBall n).card ≤ wordCount n := by
  induction n with
  | zero => simp [wordBall,wordCount]
  | succ n ih =>
    change (insert [] ((Finset.univ : Finset (Fin 3)).biUnion
      (fun a => (wordBall n).image (List.cons a)))).card ≤ 1 + 3 * wordCount n
    have hmul := Finset.card_biUnion_le_card_mul
      (Finset.univ : Finset (Fin 3)) (fun a => (wordBall n).image (List.cons a))
      (wordCount n) (fun _ _ => (Finset.card_image_le).trans ih)
    have h₃ : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
    rw [h₃] at hmul
    exact (Finset.card_insert_le _ _).trans (by omega)

def pairBall (L : Nat) : Carrier := (wordBall L) ×ˢ (wordBall L)

theorem card_pairBall_le (L : Nat) : (pairBall L).card ≤ wordCount L * wordCount L := by
  rw [pairBall,Finset.card_product]
  exact Nat.mul_le_mul (card_wordBall_le L) (card_wordBall_le L)

theorem pairBall_contains (s : Sigma) (L : Nat)
    (hL : ∀ p ∈ bpaStatesNC s, p.1.length ≤ L ∧ p.2.length ≤ L) :
    bpaStatesNC s ⊆ (↑(pairBall L) : Set Pair) := by
  intro p hp
  exact Finset.mem_product.mpr ⟨(mem_wordBall L _).2 (hL p hp).1,
    (mem_wordBall L _).2 (hL p hp).2⟩

/-- Numerical length-envelope budget; no enumeration of the exponentially
large envelope is needed to compute this integer. -/
theorem scan_with_length_budget (s : Sigma) (L : Nat)
    (hL : ∀ p ∈ bpaStatesNC s, p.1.length ≤ L ∧ p.2.length ≤ L) :
    ∃ C, scan s (wordCount L * wordCount L - 6) seeds = some C ∧
      (↑C : Set Pair) = bpaStatesNC s := by
  have hs : (seeds : Carrier).card = 6 := by decide
  have hseedCard : 6 ≤ wordCount L * wordCount L := by
    rw [← hs]
    exact (Finset.card_le_card (fun q hq => pairBall_contains s L hL (seeds_native s hq))).trans
      (card_pairBall_le L)
  by_cases he : grow s (layer s seeds (wordCount L * wordCount L - 6)) =
      layer s seeds (wordCount L * wordCount L - 6)
  · obtain ⟨C,hC⟩ := scan_complete s _ seeds he
    exact ⟨C,hC,scan_native_exact s _ C hC⟩
  · have hg := card_growth s (seeds : Carrier) _ he
    have hc : (layer s seeds (wordCount L * wordCount L - 6 + 1)).card ≤ (pairBall L).card :=
      Finset.card_le_card (fun q hq =>
        pairBall_contains s L hL (layer_subset s _ (seeds_native s) _ hq))
    have hb := card_pairBall_le L
    omega

/-- A certified length bound yields a uniform numerical selected-hit bound. -/
theorem productive_hit_length_bound (s : Sigma) (L : Nat)
    (hL : ∀ p ∈ bpaStatesNC s, p.1.length ≤ L ∧ p.2.length ≤ L)
    (p : Pair) (hp : p ∈ bpaStatesNC s) (hprod : Psc.StrictSystem.Productive s p) :
    ∃ q, q.1 = q.2 ∧ ∃ k ≤ wordCount L * wordCount L - 1, PathN s k p q := by
  obtain ⟨q,hq,k,hk,hpath⟩ := productive_hit_card_bound s (pairBall L)
    (pairBall_contains s L hL) p hp hprod
  exact ⟨q,hq,k,hk.trans (Nat.sub_le_sub_right (card_pairBall_le L) 1),hpath⟩

end Psc.RenewalEnumeration

#print axioms Psc.RenewalEnumeration.mem_layer_iff
#print axioms Psc.RenewalEnumeration.fixed_exact
#print axioms Psc.RenewalEnumeration.fixed_at_card_bound
#print axioms Psc.RenewalEnumeration.exact_at_card_bound
#print axioms Psc.RenewalEnumeration.scan_sound
#print axioms Psc.RenewalEnumeration.scan_native_exact
#print axioms Psc.RenewalEnumeration.scan_native_complete

#print axioms Psc.RenewalEnumeration.productive_hit_card_bound
#print axioms Psc.RenewalEnumeration.enumerateNative
#print axioms Psc.RenewalEnumeration.enumerateNative_exact
#print axioms Psc.RenewalEnumeration.mem_wordBall
#print axioms Psc.RenewalEnumeration.card_wordBall_le
#print axioms Psc.RenewalEnumeration.card_pairBall_le
#print axioms Psc.RenewalEnumeration.scan_with_length_budget

#print axioms Psc.RenewalEnumeration.productive_hit_length_bound
