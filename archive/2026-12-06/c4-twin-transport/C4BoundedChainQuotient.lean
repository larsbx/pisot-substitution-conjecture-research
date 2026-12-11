import C4CollarChainBound

namespace Psc.C4BoundedChainQuotient
open Function Set Topology
variable {X : Type*} (r : X → X → Prop)

/-- Exact length-n relation words, with loops available under reflexivity. -/
def Reach : ℕ → X → X → Prop
  | 0, x, y => x=y
  | n+1, x, y => ∃ z, Reach n x z ∧ r z y

theorem reach_succ_of_reach (hr : ∀ x, r x x) {n : ℕ} {x y : X}
    (h : Reach r n x y) : Reach r (n+1) x y := ⟨y,h,hr y⟩

theorem reach_mono (hr : ∀ x, r x x) {n m : ℕ} (h : n≤m) {x y : X} :
    Reach r n x y → Reach r m x y := by
  have hm : Monotone (fun k : ℕ => {z : X | Reach r k x z}) :=
    monotone_nat_of_le_succ (fun k z hz => reach_succ_of_reach r hr hz)
  exact fun hz => hm h hz

theorem reach_to_chain {n : ℕ} {x y : X} (h : Reach r n x y) : Relation.EqvGen r x y := by
  induction n generalizing y with
  | zero =>
    change x=y at h
    subst y
    exact Relation.EqvGen.refl _
  | succ n ih =>
    obtain ⟨z,hz,hzy⟩ := h
    exact Relation.EqvGen.trans _ _ _ (ih hz) (Relation.EqvGen.rel _ _ hzy)

theorem chain_to_reach (hs : ∀ x y, r x y → r y x) {x y : X}
    (h : Relation.EqvGen r x y) : ∃ n, Reach r n x y := by
  have htrans : ∀ n m x y z, Reach r n x y → Reach r m y z → Reach r (n+m) x z := by
    intro n m
    induction m with
    | zero =>
      intro x y z h1 h2
      change y=z at h2
      subst z
      simpa using h1
    | succ m ih =>
      intro x y z h1 h2
      obtain ⟨w,hw,hwz⟩ := h2
      exact ⟨w,ih x y w h1 hw,hwz⟩
  have hsym : ∀ n x y, Reach r n x y → Reach r n y x := by
    intro n
    induction n with
    | zero => intro x y h; exact h.symm
    | succ n ih =>
      intro x y h
      obtain ⟨z,hz,hzy⟩ := h
      have h1 : Reach r 1 y z := ⟨y,rfl,hs _ _ hzy⟩
      simpa [Nat.add_comm] using htrans 1 n y z x h1 (ih x z hz)
  induction h with
  | rel x y h => exact ⟨1,x,rfl,h⟩
  | refl x => exact ⟨0,rfl⟩
  | symm x y h ih => obtain ⟨n,hn⟩ := ih; exact ⟨n,hsym n x y hn⟩
  | trans x y z h1 h2 ih1 ih2 =>
    obtain ⟨n,hn⟩ := ih1
    obtain ⟨m,hm⟩ := ih2
    exact ⟨n+m,htrans n m x y z hn hm⟩

/-- A uniform finite component cardinality bounds all shortest relation
words. No graph oracle or unbounded search is assumed. -/
theorem chain_bounded (hr : ∀ x, r x x) (hs : ∀ x y, r x y → r y x)
    (N : ℕ) (hfin : ∀ x, ∃ F : Finset X, F.card≤N ∧ ∀ y, Relation.EqvGen r x y ↔ y∈F)
    (x y : X) : Relation.EqvGen r x y ↔ Reach r N x y := by
  classical
  refine ⟨?_,reach_to_chain r⟩
  intro hxy
  obtain ⟨F,hF,hFmem⟩ := hfin x
  let B (n : ℕ) := F.filter (fun z => Reach r n x z)
  have hB (n : ℕ) (z : X) : z∈B n ↔ Reach r n x z := by
    simp only [B,Finset.mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨(hFmem z).mp (reach_to_chain r h),h⟩⟩
  have hmono (n : ℕ) : B n ⊆ B (n+1) := by
    intro z hz
    exact (hB _ _).mpr (reach_succ_of_reach r hr ((hB _ _).mp hz))
  have hst : ∃ k < N, B k=B (k+1) := by
    by_contra! hn
    have hstrict (k : ℕ) (hk : k<N) : (B k).card<(B (k+1)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hmono k,hn k hk⟩)
    have h0 : 0<(B 0).card := Finset.card_pos.mpr ⟨x,(hB 0 x).mpr rfl⟩
    have hlow : ∀ k≤N, k+1≤(B k).card := by
      intro k
      induction k with
      | zero => intro _; omega
      | succ k ih =>
        intro hk
        have h := hstrict k (by omega)
        have hh := ih (by omega)
        omega
    have hup : (B N).card≤N := (Finset.card_le_card (show B N ⊆ F from Finset.filter_subset _ _)).trans hF
    have hh := hlow N le_rfl
    omega
  obtain ⟨k,hk,he⟩ := hst
  have hstable : ∀ m, Reach r m x y → Reach r k x y := by
    have hstable' : ∀ m z, Reach r m x z → Reach r k x z := by
      intro m
      induction m with
      | zero =>
        intro z hz
        exact reach_mono r hr (Nat.zero_le k) hz
      | succ m ih =>
        intro z hz
        obtain ⟨w,hw,hwz⟩ := hz
        have h' : Reach r (k+1) x z := ⟨w,ih w hw,hwz⟩
        apply (hB k z).mp
        rw [he]
        exact (hB _ _).mpr h'
    exact fun m => hstable' m y
  obtain ⟨m,hm⟩ := chain_to_reach r hs hxy
  exact reach_mono r hr hk.le (hstable m hm)

theorem reach_closed [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (hr : IsClosed {z : X×X | r z.1 z.2}) (n : ℕ) :
    IsClosed {z : X×X | Reach r n z.1 z.2} := by
  induction n with
  | zero => exact isClosed_eq continuous_fst continuous_snd
  | succ n ih =>
    let E : Set (X×X×X) := {z | Reach r n z.1 z.2.1 ∧ r z.2.1 z.2.2}
    let f : X×X×X → X×X := fun z => (z.1,z.2.2)
    have hE : IsClosed E := (ih.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).inter
      (hr.preimage ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd)))
    have he : {z : X×X | Reach r (n+1) z.1 z.2}=f '' E := by
      ext z
      constructor
      · rintro ⟨w,hw,hwz⟩
        exact ⟨(z.1,w,z.2),⟨hw,hwz⟩,rfl⟩
      · rintro ⟨⟨x,w,y⟩,⟨hw,hy⟩,rfl⟩
        exact ⟨w,hw,hy⟩
    rw [he]
    exact (hE.isCompact.image (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).isClosed

theorem closed_chain_of_bound [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (hr : ∀ x, r x x) (hs : ∀ x y, r x y → r y x)
    (hc : IsClosed {z : X×X | r z.1 z.2})
    (N : ℕ) (hfin : ∀ x, ∃ F : Finset X, F.card≤N ∧ ∀ y, Relation.EqvGen r x y ↔ y∈F) :
    IsClosed {z : X×X | Relation.EqvGen r z.1 z.2} := by
  have he : {z : X×X | Relation.EqvGen r z.1 z.2} =
    {z : X×X | Reach r N z.1 z.2} := Set.ext (fun z => chain_bounded r hr hs N hfin z.1 z.2)
  rw [he]
  exact reach_closed r hc N

end Psc.C4BoundedChainQuotient

namespace Psc.C4CollarChainQuotient
open Function Set Topology
open Psc.PeriodicPartnerHull Psc.PeriodicPartnerHull.LengthSubst
open Psc.PeriodicPartnerLocalTopology Psc.PeriodicPartnerRealization
open Psc.C4StackRelation Psc.C4CollarStackLink Psc.C4CollarChainBound
open Psc.C4BoundedChainQuotient Psc.H4CollarHull
variable {S : LengthSubst (Fin 3)} (P : PisotData S)
variable (hR : Bijective (inflateH (S := S)))

theorem collarChain_closed (hβ : 1<S.β) {ε : ℝ} (hε : 0<ε)
    (hno : NoSmallDenseShift S (ε/2)) :
    IsClosed {z : Collar S ε×Collar S ε | CollarChain P hR ε z.1 z.2} := by
  let : CompactSpace (LocalHull S) := Psc.PeriodicPartnerRealizationOnto.localHull_compactSpace
  let : CompactSpace (Collar S ε) := inferInstance
  obtain ⟨N,hN⟩ := chain_components_finite P hR hε hno
  apply closed_chain_of_bound (CollarLink P hR ε) _ (fun _ _ h => collarLink_symm P hR ε h)
    (collarLink_closed P hR hβ ε) N hN
  intro x
  obtain ⟨A,hA⟩ := project_surjective S ε x
  exact ⟨A,A,stack_reflexive P hR A,hA,hA⟩

def chainSetoid (ε : ℝ) : Setoid (Collar S ε) where
  r := CollarChain P hR ε
  iseqv := ⟨Relation.EqvGen.refl,Relation.EqvGen.symm _ _,Relation.EqvGen.trans _ _ _⟩

abbrev ChainCollar (ε : ℝ) := Quotient (chainSetoid P hR ε)

theorem chainCollarHausdorff (hβ : 1<S.β) {ε : ℝ} (hε : 0<ε)
    (hno : NoSmallDenseShift S (ε/2)) :
    T2Space (ChainCollar P hR ε) := by
  let : CompactSpace (LocalHull S) := Psc.PeriodicPartnerRealizationOnto.localHull_compactSpace
  exact Psc.BDInverseLimit.quotient_t2Space (chainSetoid P hR ε)
    (collarChain_closed P hR hβ hε hno)

theorem chain_bond_preserves (hβ : 1<S.β) {ε : ℝ} (hε : 0≤ε)
    {x y : Collar S ε} (h : CollarChain P hR ε x y) :
    CollarChain P hR ε (bond S hε hβ.le x) (bond S hε hβ.le y) := by
  induction h with
  | rel x y h => exact Relation.EqvGen.rel _ _ (collarLink_inflate P hR hβ hε h)
  | refl x => exact Relation.EqvGen.refl _
  | symm x y h ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z h1 h2 ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

def chainBond (hβ : 1<S.β) {ε : ℝ} (hε : 0≤ε) :
    ChainCollar P hR ε → ChainCollar P hR ε :=
  Quotient.map (bond S hε hβ.le) (fun _ _ h => chain_bond_preserves P hR hβ hε h)

theorem continuous_chainBond (hβ : 1<S.β) {ε : ℝ} (hε : 0≤ε) :
    Continuous (chainBond P hR hβ hε) := by
  apply (isQuotientMap_quotient_mk' (s:=chainSetoid P hR ε)).continuous_iff.mpr
  exact continuous_quotient_mk'.comp (bond_continuous S hε hβ.le)

end Psc.C4CollarChainQuotient
