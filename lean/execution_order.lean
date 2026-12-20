/-!
# execution_order: mandatory lean-first phase ordering (`model -> proof -> native -> witness`)

no native implementation action is admissible until both its lean `model` and lean `proof`
actions are recorded in the prior verified history.
-/

namespace colony.leanonme.order

structure card where
  key : String
  deps : List String
  digest : String
  deriving Repr, DecidableEq

inductive phase where
  | model
  | proof
  | native
  | witness
  deriving Repr, DecidableEq, Inhabited

structure action where
  key : String
  stage : phase
  digest : String
  deriving Repr, DecidableEq

def mk_action (c : card) (s : phase) : action := ⟨c.key, s, c.digest⟩

def expand_card (c : card) : List action :=
  [.model, .proof, .native, .witness].map (mk_action c)

def schedule (cs : List card) : List action :=
  cs.flatMap expand_card

def required (c : card) : phase → List action
  | .model   => []
  | .proof   => [mk_action c .model]
  | .native  => [mk_action c .model, mk_action c .proof]
  | .witness => [mk_action c .model, mk_action c .proof, mk_action c .native]

def ready (prior : List action) (c : card) (p : phase) : Bool :=
  (required c p).all (fun a => prior.contains a) &&
  c.deps.all (fun dep => prior.any (fun a => a.key == dep && a.stage == .witness)) &&
  !(prior.contains (mk_action c p))

theorem native_requires_lean_first (prior : List action) (c : card)
    (h : ready prior c .native = true) :
    mk_action c .model ∈ prior ∧ mk_action c .proof ∈ prior := by
  simp [ready, required] at h
  exact h.1.1

theorem schedule_preserves_phase_order (c : card) (front back : List card) :
    schedule (front ++ c :: back) =
      schedule front ++ [mk_action c .model, mk_action c .proof, mk_action c .native, mk_action c .witness] ++ schedule back := by
  simp [schedule, expand_card, List.append_assoc]

#print axioms native_requires_lean_first
#print axioms schedule_preserves_phase_order

end colony.leanonme.order
