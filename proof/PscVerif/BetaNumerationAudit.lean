/- Independent acceptance types for the beta-numeration route.
Each endpoint must have exactly the stated type, be owned by its compiled
module, and depend only on the standard axioms. Every local constant of every
beta module is audited. Weakened or altered contracts must be refused. -/
import PscVerif.BetaGoldenEndpoint
import PscVerif.BetaMetallicUnique
import PscVerif.BetaMetallicNormalForm
import PscVerif.BetaFamilyFixedWord
import PscVerif.BetaFamilyComplexity
import PscVerif.BetaFamilyXi
import PscVerif.BetaFactorBounded
import PscVerif.BetaGoldenCoding
import PscVerif.BetaGoldenMultiplicity
import PscVerif.BetaMetallicCarry
import PscVerif.BetaMetallicSchmidt
import PscVerif.BetaFamilyBalancedPairsData
import PscVerif.BetaFamilyUniform
import PscVerif.BetaFamilyAllK
import PscVerif.BetaFamilyConditional
import PscVerif.BetaFamilyReturnCertificate
import Lean.Util.CollectAxioms

set_option autoImplicit false

namespace Psc.BetaNumerationAudit

open scoped goldenRatio
open Psc.BetaMetallicUnique (Base EndpointsInitial NormalForm carryPair)
open Psc.BetaFamilyFixedWord (word EventuallyPeriodic)
open Psc.BetaFamilyComplexity (factors E)

def GoldenUniqueType : Prop :=
  ∀ d : ℕ → Bool, Psc.BetaGoldenEndpoint.IsUnique d ↔ d = (fun _ => false) ∨ d = (fun _ => true)

def MetallicUniqueType : Prop :=
  ∀ {m : ℕ} {B : Base m} (d : ℕ → Fin (m + 1)), B.IsUnique d ↔ EndpointsInitial d

def NormalFormType : Prop :=
  ∀ {m : ℕ}, 1 ≤ m → ∀ d : ℕ → Fin (m + 1), EndpointsInitial d ↔ NormalForm d

def UncountableType : Prop := ∀ {m : ℕ}, 3 ≤ m → ∀ B : Base m, ¬ B.uniqueSet.Countable

def CountableTwoType : Prop := ∀ B : Base 2, B.uniqueSet.Countable

def InfiniteTwoType : Prop := ∀ B : Base 2, B.uniqueSet.Infinite

def AperiodicType : Prop := ∀ k : ℕ, 1 ≤ k → ¬ EventuallyPeriodic (word k)

def LinearType : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, 1 ≤ n →
    (factors (word k) n).Finite ∧ (factors (word k) n).ncard ≤ 27 * E k ^ 2 * n

universe u in
def BoundedType : Prop :=
  ∀ {β : Type u} (x : ℕ → β) {C : ℕ},
    (∀ n, (factors x n).Finite ∧ (factors x n).ncard ≤ C) → EventuallyPeriodic x

def CodeGreedyType : Prop :=
  ∀ k n : ℕ,
    0 ≤ Psc.BetaGoldenEndpoint.value (Psc.BetaGoldenCoding.gshift (Psc.BetaGoldenCoding.code k) n) ∧
      Psc.BetaGoldenEndpoint.value (Psc.BetaGoldenCoding.gshift (Psc.BetaGoldenCoding.code k) n) < 1 ∧
      ((Psc.BetaGoldenCoding.code k n).toNat : ℤ) =
        ⌊φ * Psc.BetaGoldenEndpoint.value (Psc.BetaGoldenCoding.gshift (Psc.BetaGoldenCoding.code k) n)⌋

def GoldenClassType : Prop :=
  ∀ {x : ℝ}, 0 < x → x < φ →
    ((∃ a b : ℤ, x = a + b * φ) →
        {d : ℕ → Bool | Psc.BetaGoldenEndpoint.value d = x}.Countable ∧
          {d : ℕ → Bool | Psc.BetaGoldenEndpoint.value d = x}.Infinite) ∧
      (¬ (∃ a b : ℤ, x = a + b * φ) →
        ¬ {d : ℕ → Bool | Psc.BetaGoldenEndpoint.value d = x}.Countable)

def SevenType : Prop :=
  ∀ {m : ℕ} (B : Base m) (d e : ℕ → Fin (m + 1)),
    B.value d = B.value e ↔ ∀ n, carryPair d e n ∈ Base.seven m

def ReachType : Prop :=
  ∀ {m : ℕ} (B : Base m), 1 ≤ m → ∀ {q : ℤ × ℤ}, q ∈ Base.seven m →
    ∃ d e : ℕ → Fin (m + 1), B.value d = B.value e ∧ ∃ n, carryPair d e n = q

def SchmidtType : Prop :=
  ∀ {m : ℕ} (B : Base m) (d : ℕ → Fin (m + 1)), (∀ n, B.rem d n < 1) →
    ∀ {a₀ b₀ q : ℤ}, 0 < q → (q : ℝ) * B.value d = a₀ + b₀ * B.beta → EventuallyPeriodic d

def XiNotMemType : Prop :=
  ∀ k m : ℕ, 1 ≤ k → ∀ (hm : 4 ≤ m) (B : Base m),
    ¬ ∃ a b q : ℤ, 0 < q ∧ (q : ℝ) * Psc.BetaFamilyXi.xi k hm B = a + b * B.beta

def XiIrrationalType : Prop :=
  ∀ k m : ℕ, 1 ≤ k → ∀ (hm : 4 ≤ m) (B : Base m), Irrational (Psc.BetaFamilyXi.xi k hm B)

def CodeNotMemType : Prop :=
  ∀ k : ℕ, 1 ≤ k → ¬ ∃ a b q : ℤ, 0 < q ∧
    (q : ℝ) * Psc.BetaGoldenEndpoint.value (Psc.BetaGoldenCoding.code k) = a + b * φ

/-! Altered contracts that the matcher must refuse. -/

def GoldenUniqueFalseOnlyType : Prop :=
  ∀ d : ℕ → Bool, Psc.BetaGoldenEndpoint.IsUnique d ↔ d = (fun _ => false)

def UncountableFromTwoType : Prop := ∀ {m : ℕ}, 2 ≤ m → ∀ B : Base m, ¬ B.uniqueSet.Countable

def AperiodicAllKType : Prop := ∀ k : ℕ, ¬ EventuallyPeriodic (word k)

def SchmidtNonGreedyType : Prop :=
  ∀ {m : ℕ} (B : Base m) (d : ℕ → Fin (m + 1)),
    ∀ {a₀ b₀ q : ℤ}, 0 < q → (q : ℝ) * B.value d = a₀ + b₀ * B.beta → EventuallyPeriodic d

def SevenSomeTimeType : Prop :=
  ∀ {m : ℕ} (B : Base m) (d e : ℕ → Fin (m + 1)),
    B.value d = B.value e ↔ ∃ n, carryPair d e n ∈ Base.seven m

def GoldenClassSwappedType : Prop :=
  ∀ {x : ℝ}, 0 < x → x < φ →
    ((∃ a b : ℤ, x = a + b * φ) → ¬ {d : ℕ → Bool | Psc.BetaGoldenEndpoint.value d = x}.Countable) ∧
      (¬ (∃ a b : ℤ, x = a + b * φ) →
        {d : ℕ → Bool | Psc.BetaGoldenEndpoint.value d = x}.Countable)

open Psc.BetaFamilyBalancedPairs (Certificate) in
def Certificate2Type : Prop :=
  Certificate 2 ([0] ++ Psc.BetaFamilyBalancedPairs.Data.y2, Psc.BetaFamilyBalancedPairs.Data.y2 ++ [0])
    Psc.BetaFamilyBalancedPairs.Data.cert2
open Psc.BetaFamilyBalancedPairs (Certificate) in
def Certificate4Type : Prop :=
  Certificate 4 ([0] ++ Psc.BetaFamilyBalancedPairs.Data.y4, Psc.BetaFamilyBalancedPairs.Data.y4 ++ [0])
    Psc.BetaFamilyBalancedPairs.Data.cert4
open Psc.BetaFamilyBalancedPairs (Certificate) in
def Certificate6Type : Prop :=
  Certificate 6 ([0] ++ Psc.BetaFamilyBalancedPairs.Data.y6, Psc.BetaFamilyBalancedPairs.Data.y6 ++ [0])
    Psc.BetaFamilyBalancedPairs.Data.cert6
open Psc.BetaFamilyBalancedPairs (Certificate) in
def Certificate4WrongParameterType : Prop :=
  Certificate 5 ([0] ++ Psc.BetaFamilyBalancedPairs.Data.y4, Psc.BetaFamilyBalancedPairs.Data.y4 ++ [0])
    Psc.BetaFamilyBalancedPairs.Data.cert4

open Psc.BetaFamilyBalancedPairs (W img split bal) in
open Psc.BetaFamilySymbolic (Tok instL simgL) in
def ImgInstType : Prop := ∀ (k : ℕ) (ts : List Tok), img k (instL k ts) = instL k (simgL ts)

open Psc.BetaFamilyBalancedPairs (W split bal) in
def SplitAppendType : Prop :=
  ∀ (u v u' v' : W), u.length = v.length → bal u v = true →
    split (u ++ u', v ++ v') = split (u, v) ++ split (u', v')

open Psc.BetaFamilyBalancedPairs (W split) in
def SplitAppendUnbalancedType : Prop :=
  ∀ (u v u' v' : W), u.length = v.length → split (u ++ u', v ++ v') = split (u, v) ++ split (u', v')

open Psc.BetaFamilySymbolic (Tok SSt Item eng instL go expandL) in
def EngSoundType : Prop :=
  ∀ (k : ℕ), 5 ≤ k → ∀ (n : ℕ) (A B : List Tok) (s : SSt) (o : List Item) (s' : SSt),
    eng n A B s = some (o, s') →
    (instL k A).length = (instL k B).length ∧
      go (s.inst k) (instL k A) (instL k B) = (expandL k o, s'.inst k)

open Psc.BetaFamilyBalancedPairs (Certificate) in
open Psc.BetaFamilyUniform (yk fam) in
def UniformType : Prop := ∀ k : ℕ, 5 ≤ k → Certificate k ([0] ++ yk k, yk k ++ [0]) (fam k)

open Psc.BetaFamilyBalancedPairs (Certificate) in
open Psc.BetaFamilyUniform (yk fam) in
def UniformFromFourType : Prop := ∀ k : ℕ, 4 ≤ k → Certificate k ([0] ++ yk k, yk k ++ [0]) (fam k)

open Psc.BetaFamilyBalancedPairs (Certificate) in
open Psc.BetaFamilyUniform (yk) in
def AllType : Prop := ∀ k : ℕ, 2 ≤ k → ∃ G, Certificate k ([0] ++ yk k, yk k ++ [0]) G

open Psc.BetaFamilyBalancedPairs (Certificate) in
def Certificate1Type : Prop :=
  Certificate 1 ([0] ++ Psc.BetaFamilyBalancedPairs.K1.y1, Psc.BetaFamilyBalancedPairs.K1.y1 ++ [0])
    Psc.BetaFamilyBalancedPairs.K1.cert1
open Psc.BetaFamilyBalancedPairs (Certificate) in
def Certificate1WrongParameterType : Prop :=
  Certificate 2 ([0] ++ Psc.BetaFamilyBalancedPairs.K1.y1, Psc.BetaFamilyBalancedPairs.K1.y1 ++ [0])
    Psc.BetaFamilyBalancedPairs.K1.cert1

open Psc.BetaFamilyBalancedPairs (Certificate) in
open Psc.BetaFamilyUniform (yk) in
def PosType : Prop := ∀ k : ℕ, 1 ≤ k → ∃ G, Certificate k ([0] ++ yk k, yk k ++ [0]) G

open Psc.BetaFamilyBalancedPairs (Certificate) in
open Psc.BetaFamilyUniform (yk) in
def PosFromZeroType : Prop := ∀ k : ℕ, ∃ G, Certificate k ([0] ++ yk k, yk k ++ [0]) G

open Psc.BetaFamilyConditional (Echoing Lemma8 Theorem9 ReturnCertificate) in
def ConditionalType : Prop :=
  Lemma8 (fun _ u => Echoing u) → Theorem9 (fun _ u => Echoing u) →
    ∀ k m : ℕ, 1 ≤ k → ∀ (hm : 4 ≤ m) (B : Base m), (∃ G, ReturnCertificate k G) →
      Transcendental ℚ (Psc.BetaFamilyXi.xi k hm B)

open Psc.BetaFamilyBalancedPairs (Certificate) in
open Psc.BetaFamilyConditional (Echoing Lemma8 Theorem9) in
def ConditionalSeedOnlyType : Prop :=
  Lemma8 (fun _ u => Echoing u) → Theorem9 (fun _ u => Echoing u) →
    ∀ k m : ℕ, 1 ≤ k → ∀ (hm : 4 ≤ m) (B : Base m), (∃ seed G, Certificate k seed G) →
      Transcendental ℚ (Psc.BetaFamilyXi.xi k hm B)

open Psc.BetaFamilyConditional (Echoing) in
def EchoingPeriodicType : Prop :=
  ∀ {b : ℕ} (u : ℕ → Fin b) {p : ℕ}, 0 < p → (∀ i, u (i + p) = u i) → Echoing u

open Psc.BetaFamilyConditional (Echoing) in
def EchoingAllType : Prop := ∀ {b : ℕ} (u : ℕ → Fin b), Echoing u

open Psc.BetaFamilyConditional (ReturnCertificate) in
def ReturnPosType : Prop := ∀ k : ℕ, 1 ≤ k → ∃ G, ReturnCertificate k G

open Psc.BetaFamilyConditional (ReturnCertificate) in
def ReturnFromZeroType : Prop := ∀ k : ℕ, ∃ G, ReturnCertificate k G

open Psc.BetaFamilyConditional (ReturnCertificate) in
def SeedOnlyNotReturnType : Prop := ¬ ReturnCertificate 2 Psc.BetaFamilyBalancedPairs.Data.cert2

open Psc.BetaFamilyConditional (Echoing Lemma8 Theorem9) in
def KloswType : Prop :=
  Lemma8 (fun _ u => Echoing u) → Theorem9 (fun _ u => Echoing u) →
    ∀ k m : ℕ, 1 ≤ k → ∀ (hm : 4 ≤ m) (B : Base m), Transcendental ℚ (Psc.BetaFamilyXi.xi k hm B)

open Psc.BetaFamilyConditional (Echoing Theorem9) in
def KloswWithoutLemma8Type : Prop :=
  Theorem9 (fun _ u => Echoing u) →
    ∀ k m : ℕ, 1 ≤ k → ∀ (hm : 4 ≤ m) (B : Base m), Transcendental ℚ (Psc.BetaFamilyXi.xi k hm B)

theorem wrongTypeControl : True := trivial

open Lean Elab Command Meta in
run_cmd do
  liftTermElabM do
    let env ← getEnv
    let modules : Array Name := #[
      `PscVerif.BetaGoldenEndpoint, `PscVerif.BetaMetallicUnique,
      `PscVerif.BetaMetallicNormalForm, `PscVerif.BetaFamilyFixedWord,
      `PscVerif.BetaFamilyComplexity, `PscVerif.BetaFamilyXi, `PscVerif.BetaFactorBounded,
      `PscVerif.BetaGoldenCoding, `PscVerif.BetaGoldenMultiplicity,
      `PscVerif.BetaMetallicCarry, `PscVerif.BetaMetallicSchmidt,
      `PscVerif.BetaFamilyBalancedPairs, `PscVerif.BetaFamilyBalancedPairsData,
      `PscVerif.BetaFamilySymbolic, `PscVerif.BetaFamilyUniform, `PscVerif.BetaFamilyIndexed,
      `PscVerif.BetaFamilyBalancedPairsK1Data,
      `PscVerif.BetaFamilyBalancedPairsK1Closed0, `PscVerif.BetaFamilyBalancedPairsK1Closed1,
      `PscVerif.BetaFamilyBalancedPairsK1Closed2, `PscVerif.BetaFamilyBalancedPairsK1Closed3,
      `PscVerif.BetaFamilyBalancedPairsK1Closed4, `PscVerif.BetaFamilyBalancedPairsK1Closed5,
      `PscVerif.BetaFamilyBalancedPairsK1Closed6, `PscVerif.BetaFamilyBalancedPairsK1Closed7,
      `PscVerif.BetaFamilyBalancedPairsK1,
      `PscVerif.BetaFamilyAllK, `PscVerif.BetaFamilyConditional,
      `PscVerif.BetaFamilyReturns, `PscVerif.BetaFamilyReturnCertificate]
    let endpoints : Array (Name × Name × Name) := #[
      (`Psc.BetaGoldenEndpoint.isUnique_iff, ``GoldenUniqueType, `PscVerif.BetaGoldenEndpoint),
      (`Psc.BetaMetallicUnique.Base.isUnique_iff, ``MetallicUniqueType,
        `PscVerif.BetaMetallicUnique),
      (`Psc.BetaMetallicUnique.endpointsInitial_iff, ``NormalFormType,
        `PscVerif.BetaMetallicNormalForm),
      (`Psc.BetaMetallicUnique.unique_not_countable, ``UncountableType,
        `PscVerif.BetaMetallicNormalForm),
      (`Psc.BetaMetallicUnique.unique_two_countable, ``CountableTwoType,
        `PscVerif.BetaMetallicNormalForm),
      (`Psc.BetaMetallicUnique.unique_two_infinite, ``InfiniteTwoType,
        `PscVerif.BetaMetallicNormalForm),
      (`Psc.BetaFamilyFixedWord.word_not_eventuallyPeriodic, ``AperiodicType,
        `PscVerif.BetaFamilyFixedWord),
      (`Psc.BetaFamilyComplexity.factors_finite_and_linear, ``LinearType,
        `PscVerif.BetaFamilyComplexity),
      (`Psc.BetaFactorBounded.eventuallyPeriodic_of_bounded, ``BoundedType,
        `PscVerif.BetaFactorBounded),
      (`Psc.BetaGoldenCoding.code_greedy, ``CodeGreedyType, `PscVerif.BetaGoldenCoding),
      (`Psc.BetaGoldenMultiplicity.golden_classification, ``GoldenClassType,
        `PscVerif.BetaGoldenMultiplicity),
      (`Psc.BetaMetallicUnique.Base.value_eq_iff_seven, ``SevenType,
        `PscVerif.BetaMetallicCarry),
      (`Psc.BetaMetallicUnique.Base.seven_reachable, ``ReachType, `PscVerif.BetaMetallicCarry),
      (`Psc.BetaMetallicUnique.Base.eventuallyPeriodic_of_mem, ``SchmidtType,
        `PscVerif.BetaMetallicSchmidt),
      (`Psc.BetaMetallicUnique.xi_not_mem, ``XiNotMemType, `PscVerif.BetaMetallicSchmidt),
      (`Psc.BetaMetallicUnique.xi_irrational, ``XiIrrationalType, `PscVerif.BetaMetallicSchmidt),
      (`Psc.BetaMetallicUnique.golden_code_not_mem, ``CodeNotMemType,
        `PscVerif.BetaMetallicSchmidt),
      (`Psc.BetaFamilyBalancedPairs.Data.certificate2, ``Certificate2Type,
        `PscVerif.BetaFamilyBalancedPairsData),
      (`Psc.BetaFamilyBalancedPairs.Data.certificate4, ``Certificate4Type,
        `PscVerif.BetaFamilyBalancedPairsData),
      (`Psc.BetaFamilyBalancedPairs.Data.certificate6, ``Certificate6Type,
        `PscVerif.BetaFamilyBalancedPairsData),
      (`Psc.BetaFamilySymbolic.img_instL, ``ImgInstType, `PscVerif.BetaFamilySymbolic),
      (`Psc.BetaFamilySymbolic.split_append, ``SplitAppendType, `PscVerif.BetaFamilySymbolic),
      (`Psc.BetaFamilySymbolic.eng_sound, ``EngSoundType, `PscVerif.BetaFamilySymbolic),
      (`Psc.BetaFamilyUniform.certificate_uniform, ``UniformType, `PscVerif.BetaFamilyUniform),
      (`Psc.BetaFamilyUniform.certificate_all, ``AllType, `PscVerif.BetaFamilyUniform),
      (`Psc.BetaFamilyBalancedPairs.K1.certificate1, ``Certificate1Type,
        `PscVerif.BetaFamilyBalancedPairsK1),
      (`Psc.BetaFamilyUniform.certificate_pos, ``PosType, `PscVerif.BetaFamilyAllK),
      (`Psc.BetaFamilyConditional.xi_transcendental, ``ConditionalType,
        `PscVerif.BetaFamilyConditional),
      (`Psc.BetaFamilyConditional.echoing_of_periodic, ``EchoingPeriodicType,
        `PscVerif.BetaFamilyConditional),
      (`Psc.BetaFamilyReturnCertificate.returnCertificate_pos, ``ReturnPosType,
        `PscVerif.BetaFamilyReturnCertificate),
      (`Psc.BetaFamilyReturnCertificate.seedOnly_not_returnClosed, ``SeedOnlyNotReturnType,
        `PscVerif.BetaFamilyReturnCertificate),
      (`Psc.BetaFamilyReturnCertificate.xi_transcendental_klosw, ``KloswType,
        `PscVerif.BetaFamilyReturnCertificate)]
    let semanticRefusals : Array (Name × Name) := #[
      (`Psc.BetaGoldenEndpoint.isUnique_iff, ``GoldenUniqueFalseOnlyType),
      (`Psc.BetaMetallicUnique.unique_not_countable, ``UncountableFromTwoType),
      (`Psc.BetaFamilyFixedWord.word_not_eventuallyPeriodic, ``AperiodicAllKType),
      (`Psc.BetaMetallicUnique.Base.eventuallyPeriodic_of_mem, ``SchmidtNonGreedyType),
      (`Psc.BetaMetallicUnique.Base.value_eq_iff_seven, ``SevenSomeTimeType),
      (`Psc.BetaGoldenMultiplicity.golden_classification, ``GoldenClassSwappedType),
      (`Psc.BetaFamilyBalancedPairs.Data.certificate4, ``Certificate4WrongParameterType),
      (`Psc.BetaFamilySymbolic.split_append, ``SplitAppendUnbalancedType),
      (`Psc.BetaFamilyUniform.certificate_uniform, ``UniformFromFourType),
      (`Psc.BetaFamilyBalancedPairs.K1.certificate1, ``Certificate1WrongParameterType),
      (`Psc.BetaFamilyUniform.certificate_pos, ``PosFromZeroType),
      (`Psc.BetaFamilyConditional.xi_transcendental, ``ConditionalSeedOnlyType),
      (`Psc.BetaFamilyConditional.echoing_of_periodic, ``EchoingAllType),
      (`Psc.BetaFamilyReturnCertificate.returnCertificate_pos, ``ReturnFromZeroType),
      (`Psc.BetaFamilyReturnCertificate.xi_transcendental_klosw, ``KloswWithoutLemma8Type)]
    let matchesType (name expected : Name) : Term.TermElabM Bool := do
      let some info := env.find? name | return false
      if !info.isTheorem then return false
      let some expectedInfo := env.find? expected | return false
      if info.levelParams.length != expectedInfo.levelParams.length then return false
      withNewMCtxDepth do
        let declaration ← mkConstWithFreshMVarLevels name
        let declarationType ← inferType declaration
        let expectedType := mkConst expected (expectedInfo.levelParams.map Level.param)
        withTransparency .all <| isDefEq declarationType expectedType
    let allowed := #[`propext, `Classical.choice, `Quot.sound]
    let mut totalDeclarations := 0
    let mut totalProofs := 0
    for mod in modules do
      let some index := env.getModuleIdx? mod | throwError "Missing compiled beta module {mod}"
      let data := env.header.moduleData[index.toNat]!
      let mut declarations := 0
      let mut proofs := 0
      for info in data.constants do
        let some owner := env.getModuleIdxFor? info.name | continue
        if owner != index then continue
        if info.isAxiom then throwError "Local beta axiom: {info.name}"
        for ax in ← collectAxioms info.name do
          unless allowed.contains ax do
            throwError "Nonstandard beta axiom in {info.name}: {ax}"
        declarations := declarations + 1
        if info.isTheorem then proofs := proofs + 1
      if declarations == 0 || proofs == 0 then throwError "Empty beta module {mod}"
      Lean.Core.liftIOCore <| IO.println s!"PSC_BETA_MODULE\t{mod}\t{declarations}\t{proofs}"
      totalDeclarations := totalDeclarations + declarations
      totalProofs := totalProofs + proofs
    for (name, expected, mod) in endpoints do
      unless ← matchesType name expected do
        throwError "Missing or wrong-typed beta endpoint: {name}"
      let some owner := env.getModuleIdxFor? name
        | throwError "Beta endpoint has no compiled owner: {name}"
      let some index := env.getModuleIdx? mod | throwError "Missing owner module {mod}"
      unless owner == index do throwError "Wrong beta endpoint owner: {name}"
      Lean.Core.liftIOCore <| IO.println s!"PSC_BETA_ENDPOINT\t{name}"
    let missing := `Psc.BetaNumerationAudit.absentEndpoint
    if (env.find? missing).isSome then throwError "Missing-declaration control collision"
    for (_, expected, _) in endpoints do
      if ← matchesType ``wrongTypeControl expected then
        throwError "Beta matcher accepted a wrong-typed theorem"
      if ← matchesType missing expected then
        throwError "Beta matcher accepted a missing declaration"
    for (name, wrong) in semanticRefusals do
      if ← matchesType name wrong then
        throwError "Beta matcher accepted altered contract {wrong} for {name}"
      Lean.Core.liftIOCore <| IO.println s!"PSC_BETA_CONTRACT_REFUSED\t{name}\t{wrong}"
    Lean.Core.liftIOCore <| IO.println
      s!"PSC_BETA_REFUSAL_CONTROLS\t{2 * endpoints.size + semanticRefusals.size}"
    Lean.Core.liftIOCore <| IO.println
      s!"PSC_BETA_AUDIT_COMPLETE\t{endpoints.size}\t{totalDeclarations}\t{totalProofs}"

end Psc.BetaNumerationAudit
