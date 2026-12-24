import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1_H3_R1
import Mathlib
namespace Cert26
def bits (m : Nat) := (List.range 64).filter (fun i => m.testBit i)
def adj (i : Nat) : List Nat :=
  [i ^^^ 1, i ^^^ 2, i ^^^ 4, i ^^^ 8, i ^^^ 16, i ^^^ 32]
def deg (m i : Nat) : Nat := ((adj i).filter m.testBit).length
def sep (m t : Nat) : Bool := (bits m).all fun i =>
  (adj i).all fun j => !m.testBit j || t.testBit i == t.testBit j
def tip (n t : Nat) := (List.range n).map fun i => (t >>> (6*i)) % 64
def bad (l h n p t : Nat) : Bool :=
  let xs := tip n t
  decide xs.Nodup && xs.all fun i => l.testBit i && deg h i ≤ p
def archive : List Nat := [259489400913009600, 262853906493220800, 277083785976584640, 277153055209118400, 280448291556795840, 280517560789329600, 412329284553088050, 424385429548844850, 447658022865496425, 456665222118140265, 457860185099163753, 479183220249749865, 487299608926011753, 488190419502393705, 565314144881318340, 565452683346385860, 568678650461529540, 568817188926597060, 664810277019459090, 664812336489831600, 664812338603760690, 700841099140668600, 711913355142415890, 712476167656752690, 735726713296268400, 771755475947105400, 835950118722477000, 839314624302688200, 853613773018585800, 853683042251119560, 856978278598797000, 857047547831330760, 952620637548420240, 952690937573104800, 952690939687033890, 952759178127416850, 953253855280585770, 953324155305270330, 970635018873838740, 970775618923207860, 970775621037136950, 982691114443917090, 982693279107433770, 988719700223941800, 988790000248626360, 1000142631715391250, 1000707608893244730, 1000775795794020150, 1023535014354857040, 1023605314379541600, 1041549395680275540, 1041689995729644660, 1059634077030378600, 1059704377055063160, 1430005221595519440, 1430143760060586960, 1433369727175730640, 1433508265640798160, 1434000767392507593, 2064153215490498921, 2105541042375204240, 2105681642424573360, 2153345473625032624, 2167274603383884600, 2176455419181641040, 2176596019231010160, 2220895344851258224, 2390788497067881990, 2390790659617469580, 2390790661731398670, 2426819319189091500, 2434527069610627590, 2435089985204179470, 2458340530843695180, 2494369190415317100, 2565332272150879200, 2568696777731090400, 2582995926446988000, 2583065195679521760, 2586360432027199200, 2586429701259732960, 2694957191874504345, 2695026529826592393, 2967249212763420300, 2970653146143399600, 3010987785306165900, 3017756224266356400, 3034799083989645900, 3041567522949836400, 3081902162112602700, 3085306095492582000, 3199360350022559385, 3213643583737747500, 3217008089317958700, 3258463510900218930, 3258531747226672800, 3258602047251357360, 3270519655895975730, 3270590007460267830, 3276408074336181300, 3276477892225637430, 3287971171053520800, 3305985500839331760, 3329446124033109600, 3329516424057794160, 3355521042279746400, 3373535372065557360, 3543289985850651780, 3543360337414943880, 3561304315636462740, 3561445018765046940, 3579388996986565800, 3579459348550857900, 3610839857076877380, 3610910208641169480, 3628854186862688340, 3628994889991272540, 3646938868212791400, 3647009219777083500, 3790170966804568425, 3831519262423627140, 3831659965552211340, 3847912849792923273, 3875959291172459404, 3893252823432307500, 3899069133649852740, 3899209836778436940, 3946873667978896204, 4042725680455176222, 4078334660451948600, 4081699166032159800, 4119818890560894600, 4119889242125186700, 4137695217670403100, 4145893808807531400, 4163908190132949900, 4187368761787120200, 4187439113351412300, 4216808185613968200, 4234822566939386700, 4328353733632493625, 4328353733632493865, 4348832097975507004, 4352196603555718204, 4366565019356682300, 4369929524936893500, 6240342241297373640, 6240342859772664120, 6243706643798369760, 6243707416892482860, 6349164626479100950, 6443001132105407640, 6443011027710055320, 6490081416828061785, 6490081416828062025, 6493278715043329046, 6513913344248327760, 6513926486848250460, 7307665820540548260, 7307715298563786660, 7322969927178424713, 7323251333435658633, 7375213630182472260, 7375266200582163060, 7795840672397170713, 9338676980459395650, 9342041486039606850, 9553177276488371040, 9562429666833951840, 9562499966858636400, 9571191606274182000, 9770601431666497984, 9770739970131565504, 9814983020909309040, 9859282344382089840, 9905706328079703184, 9905846928129072304, 9918432806605857942, 9926844070556385942, 10101968454042429465, 10102861621992582240, 10102929860432965200, 10103494837610818680, 10120944241758383700, 10120946303342685300, 10129497291169254240, 10146948808440728400, 10147019160005020500, 10147513785618581880, 10147581972519357300, 10633111527745808745, 10638657065500517824, 10638795603965585344, 10648365602847155913, 10774974642438678825, 10777226715788110185, 11032907688098083990, 11041845128519171160, 11101767570286880793, 11101767572425967673, 11102929596497672280, 11111019962779839033, 11111527810719263824, 11111655320773671000, 11111668410768632944, 11111670713936456280, 11121236347529553513, 11121236348066424393, 11121236349140165193, 11137514685893863785, 11137796092687968585, 11245882623029315673, 11245882758329182233, 11256344336319211113, 11264667779193785433, 11281629873936165225, 11281911280461850713, 11537596838456735820, 11585260667509727820, 11631684548128126084, 11631825251256710284, 11860621497173449065, 11902100573463459945, 11906536205233372260, 11918364412019828265, 11967633867351403620, 11969450396933666884, 11969591100062251084, 11969604192187919460, 11969606391211174500, 12113318864841136170, 12113916853137619020, 12116683370421347370, 12120685292097809520, 12125692622668358220, 12129096556048337520, 12202825537691228880, 12202826207706126900, 12206190094811047620, 12206190816365553180, 12398804264001374265, 12408634193205767280, 12417325832621312880, 14072237459025254505, 14080092095215396425, 14318090127258889440, 14382283052047343040, 14517392071629151440, 14517392071629184144, 14560531947196942425, 14569539008475867225, 14655858037648731840, 15176012765012900040, 15250325491741832640, 15648886602608098440, 15723196236960578640, 16223472283456545942, 16231883547407073942, 16243370291677574340, 16243370291677607044, 16381849400297077440, 16516955327502433440, 16581132017314511940]
def saved (m : Nat) := m ∈ archive
instance (m : Nat) : Decidable (saved m) := by unfold saved; infer_instance
def separated (m a : Nat) := sep m a &&
    ((bits m).any a.testBit && ((bits m).filter a.testBit).length < 14)
def doneAt (l h k t : Nat) : Bool :=
  if k = 97 then bad l h 5 1 t
  else l == h && (if k = 96 then decide (saved l) else separated l (t % 18446744073709551616))

def run : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _ => 0
  | fuel+1, single, lo, hi, code =>
    let k := code % 128
    let t := code >>> 7
    if k < 32 then
      if single.testBit k then
        let r := run fuel single (lo ||| (1 <<< k)) (hi &&& (18446744073709551615 ^^^ (1 <<< (k+32)))) t
        if r = 0 then 0 else
        run fuel single (lo ||| (1 <<< (k+32))) (hi &&& (18446744073709551615 ^^^ (1 <<< k))) (r-1)
      else 0
    else if k < 96 then
      let i := k - 32
      if lo.testBit i && (2 < deg lo i || deg hi i == 0) then t+1 else 0
    else if doneAt lo hi k t then
      (t >>> (if k = 97 then 30 else if k = 96 then 0 else 64)) + 1
    else 0

def result (d h i code : Nat) : Bool :=
  let single := 4294967295 ^^^ (d ||| h)
  let u := 4294967295 ^^^ h
  single.testBit i && (run 28 single ((d ||| (d <<< 32)) ||| (1 <<< i))
    ((u ||| (u <<< 32)) &&& (18446744073709551615 ^^^ (1 <<< (i+32)))) code == 1)
end Cert26
namespace Cert26
def Fits (v : Nat → Bool) (l h : Nat) :=
  (∀ i, l.testBit i → v i) ∧ ∀ i, v i → h.testBit i

def oriented (v : Nat → Bool) (S : Nat) :=
  ∀ i, i < 32 → S.testBit i →
    (v i = true ∧ v (i+32) = false) ∨ (v (i+32) = true ∧ v i = false)

theorem up {v : Nat → Bool} {l h : Nat} (e : Fits v l h)
    (bd : ∀ i, v i → i < 64) (a b : Nat) (ha : v a) (hb : v b = false) :
    Fits v (l ||| (1 <<< a)) (h &&& (18446744073709551615 ^^^ (1 <<< b))) := by
  constructor
  · intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq, Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with h' | h'
    · exact e.1 i h'
    · exact (of_decide_eq_true h' : a = i) ▸ ha
  · intro i hi
    have ne : b ≠ i := by rintro rfl; simp [hb] at hi
    change (h &&& ((2^64-1) ^^^ (1 <<< b))).testBit i = true
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,bd i hi,e.2 i hi]

theorem mon (l : List Nat) (a b : Nat → Bool) (h : ∀ i, a i → b i) :
    (l.filter a).length ≤ (l.filter b).length := by
  induction l with
  | nil => simp
  | cons i t ih =>
    have := h i
    simp only [List.filter_cons]
    split <;> split <;> (try simp only [List.length_cons]) <;> first | omega | simp_all

set_option maxHeartbeats 1500000 in
theorem sound (v : Nat → Bool) (S : Nat)
    (bd : ∀ i, v i → i < 64) (one : oriented v S)
    (degree : ∀ i, v i → 1 ≤ ((adj i).filter v).length ∧ ((adj i).filter v).length ≤ 2)
    (reject : ∀ m r k t, Fits v m r → doneAt m r k t → False)
    (fuel l h code : Nat) (e : Fits v l h) : run fuel S l h code = 0 := by
  induction fuel generalizing l h code with
  | zero => rfl
  | succ fuel ih =>
    rw [run]
    dsimp only
    split
    next less =>
      split
      next hit =>
        rcases one _ less hit with ⟨a,b⟩|⟨a,b⟩
        · rw [ih _ _ _ (up e bd _ _ a b), if_pos rfl]
        · split
          · rfl
          · exact ih _ _ _ (up e bd _ _ a b)
      next => rfl
    next =>
      split
      · split
        next bad =>
          obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp bad
          have d := degree _ (e.1 _ yes)
          have small := Nat.le_trans (mon _ _ _ e.1) d.2
          have large := Nat.le_trans d.1 (mon _ _ _ e.2)
          simp only [Bool.or_eq_true,beq_iff_eq,deg] at no
          rcases no with lt|zero
          · have := of_decide_eq_true lt; omega
          · omega
        next => rfl
      · split
        next ok => exact False.elim (reject _ _ _ _ e ok)
        next => rfl
end Cert26
namespace Cert26
def act (t i : Nat) : Nat := (t >>> (6*i)) % 64
def CheckMap (t m a : Nat) : Bool := (List.range 64).all fun i =>
  let j := act t i
  (a.testBit j == m.testBit i) &&
    (((adj i).map (act t)).all fun b => (adj j).contains b)

def InvMap (t r : Nat) : Bool :=
  (List.range 64).all fun i => act r (act t i) == i
structure Move (f : Nat → Nat) (m a : Nat) : Prop where
  bd : ∀ i, f i < 64
  inj : ∀ i j, i < 64 → j < 64 → f i = f j → i = j
  adj' : ∀ i j, i < 64 → j < 64 → (f j ∈ adj (f i) ↔ j ∈ adj i)
  bit : ∀ i, i < 64 → a.testBit (f i) = m.testBit i

theorem forward {t m a : Nat} (ok : CheckMap t m a) (i j : Nat) (h : i < 64) (e : j ∈ adj i) :
    act t j ∈ adj (act t i) := by
  have s := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok i (List.mem_range.mpr h))
  exact List.contains_iff_mem.mp (List.all_eq_true.mp s.2 _ (List.mem_map_of_mem e))

theorem moveOf {t r m a : Nat} (ok : CheckMap t m a) (rev : CheckMap r a m) (inv : InvMap t r) :
    Move (act t) m a := by
  have b (i) : act t i < 64 := Nat.mod_lt _ (by decide)
  have v (i) (h : i < 64) : act r (act t i) = i :=
    beq_iff_eq.mp (List.all_eq_true.mp inv _ (List.mem_range.mpr h))
  refine ⟨b,fun i j hi hj e => (v i hi).symm.trans ((congrArg (act r) e).trans (v j hj)),?_,?_⟩
  · intro i j hi hj
    refine ⟨fun e => ?_,forward ok i j hi⟩
    simpa only [v i hi,v j hj] using forward rev _ _ (b i) e
  · intro i hi
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok i (List.mem_range.mpr hi))).1
end Cert26
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26

abbrev Word := Fin 6 → Bool
abbrev X := Fin 28 → Word

def edge6 (x y : Word) := ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j

def seq (u : Nat) (i j : Fin 28) :=
  (i.val + 1 = j.val ∧ i.val ≠ u) ∨ (j.val + 1 = i.val ∧ j.val ≠ u)

def ordered (u : Nat) (x : X) :=
  Function.Injective x ∧ ∀ i j, edge6 (x i) (x j) ↔ seq u i j

end Q6TwoAxis.Pair26
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26
open Cert26
structure Iso (f : Word → Nat) : Prop where
  bd : ∀ i, f i < 64
  inj : Function.Injective f
  link : ∀ i j, f j ∈ Cert26.adj (f i) ↔ edge6 i j

def ends : List (Fin 28) := [0,13,14,27]
end Q6TwoAxis.Pair26
end
namespace Cert26
def tips (m : Nat) := (bits m).filter fun i => deg m i == 1
def donors : List Nat := [9917834937763153035, 13878737616029143179, 13946279653250748555, 13953571614366942347, 14059829242421604555]
end Cert26
namespace Cert26

def mask (b : Bool) (x y z : Nat) := (1 <<< x) ||| (1 <<< y) ||| (if b then 1 <<< z else 0)
theorem marked (b : Bool) (x y z i : Nat) :
    (mask b x y z).testBit i = true ↔ i = x ∨ i = y ∨ (b ∧ i = z) := by
  cases b <;> simp only [mask, Bool.false_eq_true, if_false, if_true, Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,Nat.zero_testBit,Bool.or_eq_true,decide_eq_true_eq] <;> grind

abbrev Action := Nat × Nat × Nat × Nat × Nat
def action (targets : List (Nat × Nat)) (a : Action) : Bool :=
  let (h,w,m,t,r) := a
  targets.contains (h,m) && (if t = 0 then m == w else
    CheckMap t h h && CheckMap r h h && InvMap t r &&
    (List.range 64).all (fun i => m.testBit (act t i) == w.testBit i))

def covers (b : Bool) (xs : List Action) (h : Nat) : Bool :=
  let s := tips h
  s.all fun x => s.all fun y => s.all fun z =>
    x == y || y == z || x == z ||
      xs.any (fun a => a.1 == h && a.2.1 == mask b x y z)

def HasMenu (b : Bool) (targets : List (Nat × Nat)) := ∀ h ∈ donors,
    ∀ x ∈ tips h, ∀ y ∈ tips h, ∀ z ∈ tips h, x ≠ y → y ≠ z → x ≠ z →
    ∃ m, (h,m) ∈ targets ∧ ∃ f, Move f h h ∧
      ∀ i, i < 64 → (m.testBit (f i) = true ↔ i=x ∨ i=y ∨ (b ∧ i=z))

theorem buildMenu (b : Bool) (targets : List (Nat × Nat)) (xs : List Action)
    (ok : xs.all (action targets)) (cv : donors.all (covers b xs)) :
    HasMenu b targets := by
  intro h hh x hx y hy z hz xy yz xz
  have q := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp cv _ hh) _ hx) _ hy) _ hz
  simp only [Bool.or_eq_true,beq_iff_eq,xy,yz,xz,false_or] at q
  obtain ⟨⟨a,w,m,t,r⟩,mem,e⟩ := List.any_eq_true.mp q
  simp only [Bool.and_eq_true,beq_iff_eq] at e
  rcases e with ⟨rfl,rfl⟩
  obtain ⟨tar,valid⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ mem)
  refine ⟨m,List.contains_iff_mem.mp tar,?_⟩
  dsimp only at valid
  split at valid
  · have eq := beq_iff_eq.mp valid
    subst m
    let f := fun i : Nat => i%64
    have e (i : Nat) (hi : i < 64) : f i = i := Nat.mod_eq_of_lt hi
    refine ⟨f,⟨fun _ => Nat.mod_lt _ (by decide),?_,?_,?_⟩,?_⟩
    · intro i j hi hj; rw [e i hi,e j hj]; exact id
    · intro i j hi hj; rw [e i hi,e j hj]
    · intro i hi; rw [e i hi]
    · intro i hi; rw [e i hi,marked]
  · simp only [Bool.and_eq_true] at valid
    refine ⟨_,moveOf valid.1.1.1 valid.1.1.2 valid.1.2,?_⟩
    intro i hi
    rw [beq_iff_eq.mp (List.all_eq_true.mp valid.2 i (List.mem_range.mpr hi)),marked]
end Cert26
namespace Cert26.L3
def budget (m i : Nat) : Nat := if m.testBit i then 1 else 2
def low (m l h i : Nat) := l.testBit i && deg h i < budget m i
def out (m l h k t : Nat) : Bool :=
  let i := t % 64
  let j := (t >>> 6) % 64
  if k = 64 then (bits h).length < 24
  else if k = 65 then 24 < (bits l).length
  else if k = 66 then l.testBit i && budget m i < deg l i
  else if k = 67 then l.testBit i && deg h i + 1 < budget m i
  else i != j && low m l h i && low m l h j

def verify : Nat → Nat → Nat → Nat → Nat → Nat
  | 0,_,_,_,_ => 0
  | fuel+1,m,l,h,c =>
    let k := c%128
    let t := c >>> 7
    if k < 64 then
      let r := verify fuel m (l ||| (1 <<< k)) h t
      if r = 0 then 0 else
      verify fuel m l (h &&& (18446744073709551615 ^^^ (1 <<< k))) (r-1)
    else if out m l h k t then
      (t >>> (if k ≤ 65 then 0 else if k ≤ 67 then 6 else 12)) + 1
    else 0

structure Valid (m : Nat) (v : Nat → Bool) (b : Nat) : Prop where
  bd : ∀ i, v i → i < 64
  size : ((List.range 64).filter v).length = 24
  upper : ∀ i, v i → ((adj i).filter v).length ≤ budget m i
  lower : ∀ i, v i → budget m i ≤ ((adj i).filter v).length + if i = b then 1 else 0

theorem noOut {m b : Nat} {v : Nat → Bool} (good : Valid m v b)
    (l h k t : Nat) (fit : Fits v l h) (e : out m l h k t) : False := by
  have ge (i : Nat) (hi : l.testBit i) : budget m i ≤ deg h i + if i = b then 1 else 0 :=
    (good.lower i (fit.1 _ hi)).trans (Nat.add_le_add_right (mon _ _ _ fit.2) _)
  have eq (i : Nat) (hit : low m l h i) : i = b := by
    obtain ⟨a,d⟩ := Bool.and_eq_true_iff.mp hit
    have z := ge i a
    have y := of_decide_eq_true d
    split at z <;> first | assumption | omega
  unfold out at e
  dsimp only at e
  split at e
  · have z : 24 ≤ (bits h).length := good.size ▸ mon _ _ _ fit.2
    exact Nat.not_lt_of_ge z (of_decide_eq_true e)
  split at e
  · have z : (bits l).length ≤ 24 := (mon _ _ _ fit.1).trans good.size.le
    exact Nat.not_lt_of_ge z (of_decide_eq_true e)
  split at e
  · obtain ⟨a,d⟩ := Bool.and_eq_true_iff.mp e
    exact Nat.not_lt_of_ge ((mon _ _ _ fit.1).trans (good.upper _ (fit.1 _ a))) (of_decide_eq_true d)
  split at e
  · obtain ⟨a,d⟩ := Bool.and_eq_true_iff.mp e
    have z := ge _ a
    have y := of_decide_eq_true d
    split at z <;> omega
  · simp only [Bool.and_eq_true,bne_iff_ne] at e
    exact e.1.1 ((eq _ e.1.2).trans (eq _ e.2).symm)

theorem impossible {m b : Nat} {v : Nat → Bool} (good : Valid m v b)
    (fuel l h c : Nat) (fit : Fits v l h) : verify fuel m l h c = 0 := by
  induction fuel generalizing l h c with
  | zero => rfl
  | succ fuel ih =>
    rw [verify]
    dsimp only
    split
    · by_cases a : v (c%128)
      · have inc : Fits v (l ||| (1 <<< (c%128))) h := by
          refine ⟨?_,fit.2⟩
          intro i hi
          rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
          rcases Bool.or_eq_true_iff.mp hi with h'|h'
          · exact fit.1 _ h'
          · exact (of_decide_eq_true h' : c%128 = i) ▸ a
        rw [ih _ _ _ inc,if_pos rfl]
      split
      · rfl
      · refine ih _ _ _ ⟨fit.1,?_⟩
        intro i hi
        have ne : c%128 ≠ i := fun e => a (e.symm ▸ hi)
        change (h &&& ((2^64-1) ^^^ (1 <<< (c%128)))).testBit i = true
        rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
          Nat.one_mul,Nat.testBit_two_pow]
        simp [ne,good.bd i hi,fit.2 i hi]
    · split
      next e => exact False.elim (noOut good _ _ _ _ fit e)
      next => rfl
end Cert26.L3
namespace Cert26.L3
def targets : List (Nat × Nat) := [(9917834937763153035, 17213423617), (9917834937763153035, 72057594071482369), (9917834937763153035, 72057611217797121), (9917834937763153035, 72057611251351552), (13878737616029143179, 35184376283137), (13878737616029143179, 4611686018431582209), (13946279653250748555, 17184063489), (13946279653250748555, 4611686018431582209), (13953571614366942347, 8796097216513), (13953571614366942347, 4611686018431582209), (14059829242421604555, 4611686155866341377)]
def actions : List Action := [(9917834937763153035, 72057611251351552, 72057611251351552, 0, 0), (9917834937763153035, 17213423617, 17213423617, 0, 0), (9917834937763153035, 72057594071482369, 72057594071482369, 0, 0), (9917834937763153035, 72057611217797121, 72057611217797121, 0, 0), (13878737616029143179, 35184376283137, 35184376283137, 0, 0), (13878737616029143179, 4611721202799476737, 35184376283137, 11295898700977775337387574651606732940491836781245130151229337769613157048014554439720184274218592164550987932957293, 11295898700977775337387574651606732940491836781245130151229337769613157048014554439720184274218592164550987932957293), (13878737616029143179, 4611686018431582209, 4611686018431582209, 0, 0), (13878737616029143179, 4611721202803671040, 4611686018431582209, 11295898700977775337387574651606732940491836781245130151229337769613157048014554439720184274218592164550987932957293, 11295898700977775337387574651606732940491836781245130151229337769613157048014554439720184274218592164550987932957293), (13946279653250748555, 17184063489, 17184063489, 0, 0), (13946279653250748555, 4611686035611451392, 17184063489, 617028081578544722704705210554905992244510540751378075022679131221902698448302707177641927841402871596725540188158, 617028081578544722704705210554905992244510540751378075022679131221902698448302707177641927841402871596725540188158), (13946279653250748555, 4611686018431582209, 4611686018431582209, 0, 0), (13946279653250748555, 4611686035607257089, 4611686018431582209, 617028081578544722704705210554905992244510540751378075022679131221902698448302707177641927841402871596725540188158, 617028081578544722704705210554905992244510540751378075022679131221902698448302707177641927841402871596725540188158), (13953571614366942347, 8796097216513, 8796097216513, 0, 0), (13953571614366942347, 4611694814520410113, 8796097216513, 12527969413572838658249469951291799160618533213519453180225543862225408751819032742356747717783282522919012579584619, 12527969413572838658249469951291799160618533213519453180225543862225408751819032742356747717783282522919012579584619), (13953571614366942347, 4611686018431582209, 4611686018431582209, 0, 0), (13953571614366942347, 4611694814524604416, 4611686018431582209, 12527969413572838658249469951291799160618533213519453180225543862225408751819032742356747717783282522919012579584619, 12527969413572838658249469951291799160618533213519453180225543862225408751819032742356747717783282522919012579584619), (14059829242421604555, 4611686155866341377, 4611686155866341377, 0, 0), (14059829242421604555, 4611686156000559104, 4611686155866341377, 22525358209404084929555470226407729892451294850567910014712919640737149138125092687267903303380482785928886265943707, 22525358209404084929555470226407729892451294850567910014712919640737149138125092687267903303380482785928886265943707), (14059829242421604555, 4611686018561605633, 4611686155866341377, 618249323794392156256651837021792247031817444494976944058649038343954716409287149294302100649613512748355700060158, 618249323794392156256651837021792247031817444494976944058649038343954716409287149294302100649613512748355700060158), (14059829242421604555, 137573171201, 4611686155866341377, 16268326102398923386031614191942144982251975864107640446558419936402775065305359676492628819173006521681113569777957, 16268326102398923386031614191942144982251975864107640446558419936402775065305359676492628819173006521681113569777957)]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem menu : HasMenu true targets :=
  buildMenu true targets actions (by decide +kernel) (by decide +kernel)
end Cert26.L3
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26
open Cert26
theorem endsIn (z : X) (hz : ordered 13 z) (f : Word → Nat) (hf : Iso f)
    (m : Nat) (hm : ∀ a, m.testBit (f a) = true ↔ ∃ i, z i = a)
    (bound : ∀ a, m.testBit a → ∃ i, f (z i) = a) :
    ends.map (f ∘ z) ⊆ tips m := by
  have nd := (show ends.Nodup by decide).map (hf.inj.comp hz.1)
  have sub : ends.map (f ∘ z) ⊆ tips m := by
    intro x h
    obtain ⟨i,e,rfl⟩ := List.mem_map.mp h
    have hit (j) : m.testBit (f (z j)) := (hm _).mpr ⟨j,rfl⟩
    have ex : ∃ j, ∀ k, seq 13 i k ↔ k = j := by
      simp only [ends,List.mem_cons,List.not_mem_nil,or_false] at e
      rcases e with rfl|rfl|rfl|rfl
      · exact ⟨1,by intro k; unfold seq; omega⟩
      · exact ⟨12,by intro k; unfold seq; omega⟩
      · exact ⟨15,by intro k; unfold seq; omega⟩
      · exact ⟨26,by intro k; unfold seq; omega⟩
    obtain ⟨j,hj⟩ := ex
    refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (hf.bd _),hit i⟩,?_⟩
    have one : (Cert26.adj (f (z i))).filter m.testBit = [f (z j)] := by
      have n : ∀ x : Fin 64, (Cert26.adj x.val).Nodup := by decide +kernel
      have mem : f (z j) ∈ (Cert26.adj (f (z i))).filter m.testBit :=
        List.mem_filter.mpr ⟨(hf.link _ _).mpr ((hz.2 _ _).mpr ((hj _).mpr rfl)),hit j⟩
      have sub : (Cert26.adj (f (z i))).filter m.testBit ⊆ [f (z j)] := by
        intro x hx
        obtain ⟨a,b⟩ := List.mem_filter.mp hx
        obtain ⟨k,rfl⟩ := bound x b
        rw [(hj k).mp ((hz.2 _ _).mp ((hf.link _ _).mp a))]
        simp
      have le := ((n ⟨_,hf.bd (z i)⟩).filter m.testBit).length_le_of_subset sub
      revert mem le
      generalize List.filter _ _ = l
      cases l with
      | nil => simp
      | cons a l =>
        intro h b
        have : l = [] := by simpa using b
        subst l; simp at h; rw [h]
    change (deg m (f (z i)) == 1) = true
    rw [deg,one]; rfl
  exact sub


theorem pinMap (flag : Bool) (targets : List (Nat × Nat)) (ok : HasMenu flag targets)
    (small : ∀ p ∈ targets, p.2 < 2^64)
    (z : X) (hz : ordered 13 z) (cl : ∃ h ∈ donors, ∃ f, Iso f ∧ ∀ a, h.testBit (f a) = true ↔ ∃ i, z i = a) :
    ∃ h m, (h,m) ∈ targets ∧ ∃ f, Iso f ∧
      (∀ a, h.testBit (f a) = true ↔ ∃ i, z i = a) ∧
      (∀ i, m.testBit i = true ↔ i = f (z 13) ∨ i = f (z 14) ∨ (flag ∧ i = f (z 27))) := by
  obtain ⟨h,u,f,e,hit⟩ := cl
  have chk : ∀ a ∈ donors, a < 2^64 ∧ (Cert26.bits a).length = 28 := by decide +kernel
  have bound (a) (ha : h.testBit a) : ∃ i, f (z i) = a := by
    let w := f ∘ z
    have nd := (List.nodup_finRange 28).map (e.inj.comp hz.1)
    have sub : (List.finRange 28).map w ⊆ Cert26.bits h := by
      intro j hj
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
      exact List.mem_filter.mpr ⟨List.mem_range.mpr (e.bd _),(hit _).mpr ⟨i,rfl⟩⟩
    have bd : a < 64 := by
      by_contra! l
      have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (chk h u).1 (Nat.pow_le_pow_right (by decide) l))
      simp [this] at ha
    by_contra no
    have n : (a :: (List.finRange 28).map w).Nodup :=
      List.nodup_cons.mpr ⟨fun d => no (by simpa [w] using d),nd⟩
    have big := n.length_le_of_subset (show a :: (List.finRange 28).map w ⊆ Cert26.bits h by
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hh
      · exact List.mem_filter.mpr ⟨List.mem_range.mpr bd,ha⟩
      · exact sub hh)
    simp [(chk h u).2] at big
  have tip (i : Fin 28) (hi : i ∈ ends) : f (z i) ∈ tips h :=
    endsIn z hz f e h hit bound (List.mem_map_of_mem hi)
  have inj := e.inj.comp hz.1
  obtain ⟨m,mem,g,hg,pin⟩ := ok h u _ (tip 13 (by decide)) _ (tip 14 (by decide)) _ (tip 27 (by decide))
    (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
  refine ⟨h,m,mem,g ∘ f,⟨fun _ => hg.bd _,fun {i j} a => e.inj (hg.inj _ _ (e.bd i) (e.bd j) a),
    fun i j => (hg.adj' _ _ (e.bd i) (e.bd j)).trans (e.link i j)⟩,
    fun a => by simp only [Function.comp_apply,hg.bit _ (e.bd a),hit],?_⟩
  intro i
  by_cases hi : i < 64
  · let w : Fin 64 → Fin 64 := fun j => ⟨g j.val,hg.bd _⟩
    have sur : Function.Surjective w := Finite.surjective_of_injective (f := w)
      (fun a b d => Fin.ext (hg.inj _ _ a.isLt b.isLt (congrArg Fin.val d)))
    obtain ⟨j,hj⟩ := sur ⟨i,hi⟩
    have eq (t : Word) : g j.val = g (f t) ↔ j.val = f t :=
      ⟨hg.inj _ _ j.isLt (e.bd _),congrArg g⟩
    rw [← show g j.val = i from congrArg Fin.val hj,pin _ j.isLt]
    simp only [Function.comp_apply,eq]
  have d := Nat.testBit_lt_two_pow (lt_of_lt_of_le (small _ mem) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi)))
  simp only [d,Function.comp_apply,Bool.false_eq_true,false_iff]
  have := hg.bd (f (z 13))
  have := hg.bd (f (z 14))
  have := hg.bd (f (z 27))
  exact fun h => by rcases h with h|h|⟨_,h⟩ <;> omega
end Q6TwoAxis.Pair26
end
noncomputable section
open scoped Classical
namespace Q6TwoAxis.Pair26
open Cert26 Cert26.L3

def along (b : Nat) (i j : Fin 24) :=
  (i.val + 1 = j.val ∧ i.val ≠ b) ∨ (j.val + 1 = i.val ∧ j.val ≠ b)
instance (b : Nat) (i j : Fin 24) : Decidable (along b i j) := by unfold along; infer_instance
def mark (b : Nat) (i : Fin 24) := i.val = 0 ∨ i.val = b ∨ i.val = b+1
instance (b : Nat) (i : Fin 24) : Decidable (mark b i) := by unfold mark; infer_instance
def deg24 (b : Nat) (i : Fin 24) :=
  ((List.finRange 24).filter fun j => decide (along b i j)).length

set_option maxHeartbeats 9000000 in
theorem ranges : ∀ b : Fin 24, 2 ≤ b.val → ∀ i : Fin 24,
    let y := if mark b.val i then 1 else 2
    deg24 b.val i ≤ y ∧ y ≤ deg24 b.val i + if i = 23 then 1 else 0 := by decide +kernel

theorem lengths {α : Type} {s t : List α} (a : s.Nodup) (b : t.Nodup) (h : ∀ z, z ∈ s ↔ z ∈ t) :
    s.length = t.length :=
  Nat.le_antisymm (a.length_le_of_subset (fun z e => (h z).mp e))
    (b.length_le_of_subset (fun z e => (h z).mpr e))

def light (t : Fin 24 → Nat) (z : Nat) := decide (∃ i, t i = z)
theorem good (t : Fin 24 → Nat) (b m : Nat) (bb : 2 ≤ b ∧ b ≤ 23)
    (inj : Function.Injective t) (bd : ∀ i, t i < 64)
    (link : ∀ i j, t j ∈ Cert26.adj (t i) ↔ along b i j)
    (pins : ∀ i, m.testBit (t i) = true ↔ mark b i) :
    Valid m (light t) (t 23) := by
  have nd : ((List.finRange 24).map t).Nodup := (List.nodup_finRange _).map inj
  have inside (z) (hz : light t z) : z < 64 := by
    obtain ⟨i,rfl⟩ := of_decide_eq_true hz
    exact bd i
  have both (i : Fin 24) :
      ((Cert26.adj (t i)).filter (light t)).length ≤ budget m (t i) ∧
      budget m (t i) ≤ ((Cert26.adj (t i)).filter (light t)).length + if t i = t 23 then 1 else 0 := by
    have n : ∀ x : Fin 64, (Cert26.adj x.val).Nodup := by decide +kernel
    let l := (List.finRange 24).filter fun j => decide (along b i j)
    have eq : ((Cert26.adj (t i)).filter (light t)).length = (l.map t).length := by
      refine lengths ((n ⟨_,bd i⟩).filter _) (((List.nodup_finRange _).filter _).map inj) ?_
      intro z
      simp only [List.mem_filter,light,decide_eq_true_eq,List.mem_map,l,List.mem_finRange,true_and]
      constructor
      · rintro ⟨a,j,rfl⟩
        exact ⟨j,(link i j).mp a,rfl⟩
      · rintro ⟨j,h,rfl⟩
        exact ⟨(link _ _).mpr h,j,rfl⟩
    rw [eq,List.length_map,budget]
    simp only [pins,inj.eq_iff]
    exact ranges ⟨b,by omega⟩ bb.1 i
  refine ⟨inside,?_,?_,?_⟩
  · rw [lengths ((List.nodup_range).filter _) nd (by
      intro z
      simp only [List.mem_filter,List.mem_map,List.mem_finRange,true_and,List.mem_range]
      exact ⟨fun h => of_decide_eq_true h.2,fun h => ⟨inside z (decide_eq_true h),decide_eq_true h⟩⟩)]
    simp
  · intro z h
    obtain ⟨i,rfl⟩ := of_decide_eq_true h
    exact (both i).1
  · intro z h
    obtain ⟨i,rfl⟩ := of_decide_eq_true h
    exact (both i).2

def touch (b : Nat) (i : Fin 28) (j : Fin 24) :=
  (i.val = 13 ∧ j.val = 0) ∨ (i.val = 14 ∧ j.val = b) ∨ (i.val = 27 ∧ j.val = b+1)

def hiMask (host m : Nat) := ((2^64-1) ^^^ host) ||| m
def Reject (host m : Nat) := ∀ {v : Nat → Bool} {a : Nat}, Valid m v a → Fits v m (hiMask host m) → False

theorem sceneFit (host b : Nat) (bb : 2 ≤ b ∧ b ≤ 23)
    (z : X)  (y : Fin 24 → Word) (hy : Function.Injective y)
    (ey : ∀ i j, edge6 (y i) (y j) ↔ along b i j)
    (meet : ∀ i j, z i = y j ↔ touch b i j)
    (f : Word → Nat) (hf : Iso f) (hm : ∀ a, host.testBit (f a) = true ↔ ∃ i, z i = a)
    (m : Nat)
    (pin : ∀ i, m.testBit i = true ↔ i=f (z 13) ∨ i=f (z 14) ∨ (b<23 ∧ i=f (z 27))) :
    Fits (light (f ∘ y)) m (hiMask host m) := by
  let t := f ∘ y
  have eq (i j) : t j = f (z i) ↔ touch b i j := by
    rw [←meet,←hf.inj.eq_iff,eq_comm]
    rfl
  have p (j) : m.testBit (t j) = true ↔ mark b j := by
    rw [pin,eq,eq,eq]
    unfold touch mark
    omega
  constructor
  · intro i h
    apply decide_eq_true
    rw [pin] at h
    rcases h with h|h|⟨l,h⟩
    · exact ⟨0,(eq 13 0).mpr (by unfold touch; omega) |>.trans h.symm⟩
    · exact ⟨⟨b,by omega⟩,((eq 14 _).mpr (by unfold touch; dsimp; omega)).trans h.symm⟩
    · exact ⟨⟨b+1,by omega⟩,((eq 27 _).mpr (by unfold touch; dsimp; omega)).trans h.symm⟩
  · intro i h
    obtain ⟨j,rfl⟩ := of_decide_eq_true h
    change (((2^64-1) ^^^ host) ||| m).testBit (f (y j)) = true
    rw [Nat.testBit_or,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true (hf.bd _)]
    cases he : host.testBit (f (y j))
    · rfl
    obtain ⟨i,hi⟩ := (hm _).mp he
    have a := (meet i j).mp hi
    exact Bool.or_eq_true_iff.mpr (.inr ((p j).mpr (by unfold touch at a; unfold mark; omega)))

theorem scene (cuts : ∀ p ∈ targets, Reject p.1 p.2) (b : Nat) (bb : 2 ≤ b ∧ b ≤ 23)
    (z : X) (hz : ordered 13 z) (y : Fin 24 → Word) (hy : Function.Injective y)
    (ey : ∀ i j, edge6 (y i) (y j) ↔ along b i j)
    (meet : ∀ i j, z i = y j ↔ touch b i j) (bx : b < 23) (cl : ∃ h ∈ donors, ∃ f, Iso f ∧ ∀ a, h.testBit (f a) = true ↔ ∃ i, z i = a) : False := by
  obtain ⟨host,m,mem,f,hf,hm,hg⟩ := pinMap _ _ menu (by decide +kernel) z hz cl
  have pin (i) : m.testBit i = true ↔ i=f (z 13) ∨ i=f (z 14) ∨ (b<23 ∧ i=f (z 27)) := by
    rw [hg]
    simp [bx]
  let t := f ∘ y
  have eq (i j) : t j = f (z i) ↔ touch b i j := by
    rw [←meet,←hf.inj.eq_iff,eq_comm]
    rfl
  have p (j) : m.testBit (t j) = true ↔ mark b j := by
    rw [pin,eq,eq,eq]
    unfold touch mark
    omega
  have valid := good t b m bb (hf.inj.comp hy) (fun i => hf.bd _) (fun i j => (hf.link _ _).trans (ey _ _)) p
  exact cuts (host,m) mem valid (sceneFit host b bb z y hy ey meet f hf hm m pin)

end Q6TwoAxis.Pair26
end
namespace Cert26.L3
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_04s2 {v : Nat → Bool} {b : Nat} (g : Valid 17213423617 v b) (f : Fits v 21508390913 8528909153159822197) : False := by
  let c := 0x40810193220c1a16040810202f08a932e7cf4081f426cba07d09b7d0971e78fa040819b1119932f02040810205cc445cbd3974a5583623064418342c081020408100584546854a9d7ae79888fb1120408100584946852b033622335e115265cf9e8103c84f5a40e9888ebe84d9740e9888ebe84dbe84b8f3c7c6204081c991060d0b020408102040161151a152a75ebb97a272fc48102040161251a14ac0e7388cd784549973e79f408103d3220c1a160408102040802c22a342a54ebd77af44f5f8902040802c24a3429581ee7119af08a932e7cf3e810207864418342c0810343220c1a1604081b67119932f02040810206d7445cbd3974a5763626c64418342b6690207d09b2e81f426df425c7bc84d1f3c7acc230e60408103e84b8f3c7d02040810207d0973c7c78f978100584946ab08b852b020408103e84b8f3c7cce040810207d0973c7c78fa7099974611526cc272cc230460408103e84b8f3c7d02040ccb88cc997810204080bc22a4cb9f3d0207d09b2e81f426df425c79e3e17020408103e84b8f3c7c32040161252a6c218149842c6b309cb308c3308889810204080f1710f2e78f85c080fc23c5db842cfc0809c2665db847db842c9b309cb308c33088b30849b8a1328a12a8a123821288212102110021080210402102
  have hit : verify 39 17213423617 21508390913 8528909153159822197 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_04s4 {v : Nat → Bool} {b : Nat} (g : Valid 17213423617 v b) (f : Fits v 17213423621 8528909148864854901) : False := by
  let c := 0x408103366233265e04080c99106151b0204080bc23e4cb9580c991060b08a8d4a16040810204085988842a54ebd73ccc47d98902040802c21a94295819b3119af08a932e7cf4081e427ad2074cc475f426cba074cc475f426df425c79e3e81021622214b01856215613899b1119932ec0b118162306c460c8830a8d60588c2b120407988878fc0cd888cd7847c9972ac1b1183220c161151a942c081a3111a36b98897b1127622408588886040161151b0b1110854a9d7ae79888fb11185e230ac4810183220c1b02042c44429c584352852ac27133622335e115265cf9e81eb111ec081d3111d36f213d690204081021622210a953afe9888ebe84d9740810202f08a932e7fa6223afa136fa12e3cf1f1881020739c4664cbc0810393220c2a3604081017847c9972b0393220c161151a942c08102075cc474f1a36e6e89cdf1399e240e618886040161151b2c242152a75ebb97a272fc4e5789cab12040e4c88306c0812c2429c584352852bca7139ce2335e115265cf9e7d02040f7388cc997810207a64418546c0810202f08f932e5607a644182c22a352858103dd22346dedd13dbe27b3c481ec3110c0802c22a36584842a54ebd77af44f5f89eaf13d5624081e991060d81025848538b086a50a57d4e27b9c466bc22a4cb9f3cfa04081e67119932f02040f0c8830a8d81020405e11f265cac0f0c8830584546a50b02040d3388cc997810206864418546c0810202f08f932e56068644182c22a3528581036862214b03656215d9389b67119932fb0b1361626c6c4d8c8830a8dd8589b2b12040d9e8878fc0db388cd7847c9972bb1b1363220c161151a942b66902075b4474da07d09d7d09b2e81f4275f426df425c7bc84d1f3c7acc230e6040810113220c1a152c081017462173e7a040fa1365d03e84dbe84b8f3c7d0204081f425c79e3e8102040797887973c7d0204081f426cb9e3e810217a2214b0207d09b2e81f426df425cf1f1e3e5e0408102040fa12e3cf1f0c1b0204b090a71610d4aac22e14ac0810207d0971e78fa040810333220c1a152c0819bf10f9e8103e84d9740fa136fa12e3cf1f338102040797887973c7d0204081f426cb9e3e810204078c88306854b0207d09b2e81f426df425cf1f1e3e9c2665d184549b309cb308c1181020664c4664cbc081020405e115265cf9e8103e84d9740fa136fa12e3cf1f40810152e2150a96040810203c5c43c7d2852a9971332e233265e040810204084b88842a54ebd73c5c47cb8902040810212e2214e9429581997119af08a932e7cf4081e427ad20745c475f426cba0745c475f426df425c79e3e170204081f425c79e3e8102066644664cbc0810204054c88549973e7a040fa1365d03e84dbe84b8f3c7c3204081017847c9972b0204b090a7161154a6c218149842c6b309cb308c3308889810204079b887973c7d02040802c22a352858102040810212e2210a953af5d0207909eb481f426cf1710f2e78f85c0810207d0973c7c7a0408100584352852afc23c5db842cfc08102040cde887973c7cce0408100584352852a9c2665db847db842c9b309cb308c33088b30849b8a1328a12a8a1230a106021100210802104
  have hit : verify 39 17213423617 17213423621 8528909148864854901 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_04s7 {v : Nat → Bool} {b : Nat} (g : Valid 17213423617 v b) (f : Fits v 17213423889 8528909148864854897) : False := by
  let c := 0x42
  have hit : verify 39 17213423617 17213423889 8528909148864854897 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_04s9 {v : Nat → Bool} {b : Nat} (g : Valid 17213423617 v b) (f : Fits v 17213489409 8528909148864854881) : False := by
  let c := 0x42
  have hit : verify 39 17213423617 17213489409 8528909148864854881 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_04s11 {v : Nat → Bool} {b : Nat} (g : Valid 17213423617 v b) (f : Fits v 17213424385 8528909148864789345) : False := by
  let c := 0x10204081f425c79e3e8102040fa11e78f9d40817425efaa84e972a8103284e99c0ca13aca1336d14254ca0408e1334302384ce384853c50994509523661396611b661112610d2610b22128221182210c
  have hit : verify 39 17213423617 17213424385 8528909148864789345 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_04s13 {v : Nat → Bool} {b : Nat} (g : Valid 17213423617 v b) (f : Fits v 17230201089 8528909148864788833) : False := by
  let c := 0x102040ce288cc9978111b106c088d883604080bc23e4cb8b086954a1604081020408a188842a54ebd744f4489f8902040802c21a94295819c5119af08a932e7cf4081e427ad207514475f426cba07514475f426df425c79e3e8102067544664cbc0a8d88360546c41b020405e11f265c58434aa50b02040eb388cc99781d1b106c0e8d883604080bc23e4cb8b086954a1604081020401610d2a942b46d0204080bc22a4cb9ffa1363d0207909eb4fa136fa11e78f9d40810200b086954a16040810202f08f932e542c0810339e233265e0408103386233265d0c0802c21a56584842a54ebe040fa1363d03e84dbe8479e5d097beaa13a5caa040810058434aa50b02040802c21a552858103e84b8f40fa12efa11e78f9d40810200b086954a16040810214e2214e942c08102040fa12e78f8f1f810200b086a50abc23e54b93ca13a670204081020401610d2a942bd78d2040fa12e3db4268fb284eb284cdb45095328102040fa12e3cf1f40810207d0971e78fa0408103e84b8f3c7d020408103e84b9e3e3c7e040802c24a342af08f952e4d9c0810207d0971e78fa0408103e84b8f3c7d020408103e84b8f3c7c3604080bc2267cb8b086950a96384cd0c08102040fa11e78f972f810200b086950b3c25e96384ce384853c50994509523661396611b66111221282210c
  have hit : verify 39 17213423617 17230201089 8528909148864788833 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_04s14 {v : Nat → Bool} {b : Nat} (g : Valid 17213423617 v b) (f : Fits v 17213423873 8528909148848011617) : False := by
  let c := 0x44cc4e6289ec513c8a269144da288d9a44444a2288a22322446c48858912b1204081f425c78fc0ce288cd7847c9972b020450c4429e06d1446df425c78584552851a4425033c84d1f3c7ae6246244ac48978913f1227a240a2288a20446c41a442503207514475f426df425cf1f1e3e5e2162446c48102040fa12e3cf1f110940c1b02286221810204081f423cf1f2e5f143110a71610d4aac22e14ac4444a2288a22322446c4885891271338a2338978913f1227a24081143110a781f426df425cf1f1e3e9c2665d2851a4425031184549b309c91648894331143264464d88c8b119562408102040ca13374f8f1f8103284e99af08f932e56042cc443020408103284cdd3e5cbe1662214e2c22a9428d2212819b3313466278cc4f5988f5e348143311440810200b08aa50a34884a066d09a3eca13aca1336dc91139a2228e4c89c9b13916272ac481020408194266e9f1e3f0206509d335e11f265cac0e6188860408102065099ba7cb97cb090a7161154a146910940ce7689ce913ce623c69039a22288102040161154a146910940cda1347d9427594266dbd2227b44451e9913d3627a2c4f5589020408103284cdd3e3c7e040ca13a66bc23e4cb9581ec3110c08102040ca13374f972f961214e2c22a9428d2212819eed13dd223481ed111440810200b08aa50a34884a066d09a3eca13aca1336de1113ca2228f0c89e1b13c16278ac48103c7a21e3f0206509b335e11f265cac0f218886040f2e88b97cb090a7161154a146910940cd0889a5111468644d0d89a0b1345624081a3d10f1f8103284e99af08f932e560690c443020697445cbe5848538b08aa50a34884a0640810200b086954a160408143d10f1f2f0283620d8141b106c081017844cf971610d2a942a8810204081013322133e942952f0204078d8878f9781020405e1133e5cac0812c2429c584552851a4425033284eb284cdb348195111440810200b08aa50a34884a0640ce888a20408100584552851a44250320509c45102040802c22a9428d22128190202f08f95810207d0971e3f020401610d4a157847caa881017847cac081f425c7a0408103e84b8f1f4b017847c58494a851a4425030b9367020110940cfa12efa11eca13375020110940cfa12efa11eca13aca1336de4268f9e3d728911284622844c8889b1111624085188860408102065099ba7cb97c28c4429d2851a442503204081ea311ebc69020110940cda1347d9427594266da050ac4510153620d22128190206d09a3eca13aca1336d0285e22880b9b106910940c8103684d1f6509d65099b68143f114407cd8834884a064081b4268fb284eb284cdb3c444a1e88a1e3223c6c41a4425032040fa12e790204081033862214a9d7ae8100884a067d0973c6703e84f3e84bb284cdd40fa12eda134ca13aca1336cf8f1f2f02065099ba819427594266d8d222506c45102065099ba819427594266d8884a060d8102065099ba43020408103284cdd3e5cbe584853c081b4268fb284eb284cdb0b086a5561170a5724e2749c48100884a0640fa12efa11e78f9d408103d4e23d78d20402212819b4268fb284e9b64bc4e9789020110940c81f425cf2f10f3c7cea04081eaf11ebc69020110940cda1347d94274db27e274fc48102040810217e2210a953af5d020110940cfa12e78f9d408103d7e23d78d20402212819b4268fb284e9b3c444a1e88a1e3223c6c4785890217a2218102e7a22e5f0bd110a74a146910940c81020408102584842a54ebd740804425033e84b9e40804425033e84f3e84b9d40fa13cfa12eda134ca13a6cf8f1f2f020408141b106854aa2040810204b090a74a146910940cca13aca1364e117668c22a4d984e48b264889c9113d22278444d0889b1111b34a888903622236fa11e7503e847ae84bea84e977909a3e78f5ca244454888b9111f2223c4448103e84d9d40ba12faa13a5cf8f1f2f00d2220d8102a84e970b086a5561170a56a222744448101384ccbc0fa136fa11e78f9d40810204084888842a54ebe040fa11e797425efaa84e972308a936613922c991393227a644f0c89a1913632236695191206c6446df423cea07d08f5d097d509d2ef21347cf1eb944c8951913a3224080ac22e1607d09b7d08f3c7cea040810202b08b854a9d7c081f423cf2e84bdf5509d2e2b51913a32240809c2665e07d09b7d08f3c7cea0408102027099974a9d7c081f423cf2e84bdf5509d2e4611526cc272459362726c4f4d89e1b1343626c6c46cd2a36240d8d88dbe8479d40fa11eba12faa13a5de4268f9e3d7289b1153622e6c47cd88f1b12a36240fa13cfa1367503e84dae84bea84e973e3c7cb95a8d89d1b120404e1332f03e84dbe8479e3e75020408109b110a54ebe040fa11e797425efaa84e972308a936613922c8b11956254cc4e99890202f08f9381f426df423cf1f3a81027662275f0207d08f3cba12f7d54274b8b95a9989d3312040fa1363d03e84dbe8479e3e750204085988853af8103e8479e5d097beaa13a5c2c22a97916272ac4e6a89d731204081f426c78fc0e7388cd7847c9be75020733c44ebe0405e11f277425efaa84e97172bcd513ae6240812c2429e07d09e7d09b1e7cea040812c2429d7c081f426c7ae84bdf5509d2e161154be8b13d5627b544f7a8902040fa1363c7e07b9c466bc23e4df3a8103d9e2275f0202f08f93ba12f7d54274b8b95f6a89ef512040f7488d1b40810207b9c4664cb9ffa1363cf9d408102584853af8103e84d8f5d097beaa13a5c2c22a97c16278ac48103c7a21e3f03cce2335e11f265cac0f2188860408154274b97cb090a7161154ba0b1345624081a3d10f1f81a67119af08f932e560690c44302040aa13a5cbe5848538b08aa5d8589b2b1365e26cfc4d9e8878fec9c4db388cd7847c9972bb4b13686221da789b5f1204081b67119972754274b97cb090a7161154ad9a40810202f08f932e56040daa88d8f0b08aa58100584552fd09b7d08f3a81f426df423d7425f54274bbc84d1f3c7ae51162542c4e8589020270999781f426df423cf1f3a81027162275f0207d08f3cba12f7d54274b89d48c4e91890207d09b1e81f426df423cf1f3a81020428c4429d7c081f423cf2e84bdf5509d2e819d5119c08102040fa13678f8f1f4e1332f03ace2338103a7a21e3e9c2665e04081f426c799c08103e84d8f1f4e1332f0202709997fa136fa11e78f9d40809c2665e05f0c4430202709997961214ebe0404e1332f03e84dbe8479e5d097beaa13a5c4d2c0810207d08f3c7cea040ba12f7d54274b95845d1844c58494ab309c910a346408103366233265e0326c41b0193620d810202f08f932e2c21a5528581020739c4664cbc0e4d88360726c41b020405e11f265c58434aa50b02040f7388cc99781e9b106c0f4d883604080bc23e4cb8b086954a16040810058434aa50b02040802c21a55285810206d9c4664cbc0d8d883606c6c41b020405e11f265c58434aa50ad9a4081020401610d2a942b681020405e115265cffd09b1ef21347cf1eb981020226c41a152c0810204081f426cf1f1e3e5e0401610d4aac22e14ac081020666c41a152b3810204081f426cf1f1e3e9c2665d184549b309c91aa13aaa12e2210c5114264a9922250cc450c99119362322c4959890204081f425c79e3e8e13342959562408102040fa12e78f8f1f810216622166bc23e4cb8b092950a34884a0632444a1988a19322326c48102040810207d08f3c7cb97972b02784bc584552851a4425032384ce384853f2444e6888a39322726c4e4589ccb1204081020729c4265cf9e7d1c266852f2ac4810204081f426cb9f1e3f02047090b35e11f265c58494a851a442503392227344451c991393624081020408103e84d8f3e5cbcb95813c25e2c22a9428d22128191c2671c2429fd2227b44451e9913d3627a2c4f6589020408103d4e2132e7cf3e8e1334297d562408102040fa1365cf8f1f8102384859af08f932e2c24a5428d2212819e9113da2228f4c89e9b12040810204081f426c79f2e5e5cac09e12f161154a146910940c8e1338e1214fe1113ca2228f0c89e1b12040811c266852c081017847c997161252a146910940c81e5111440810200b08aa50a34884a0647099c7090a7d0889a5111468644d0d89020408e133429604080bc23e4cb8b092950a34884a0640d2888a20408100584552851a4425032384ce384853ec444da888a363226c6c4d8589b4b12040d93884cbc7099a14bb2b12040d9e8878fc0811c242cd7847c997161252a146910940cd8889b511146c644d8d890204081b5d1172f2e5604f0978b08aa50a34884a0647099c7090a76cd20408e1334303622236fa12e3d0204081017847ca9726ce040810058434a854b1c2668607544475b5111b7d0971e5102047099a181b1911b7d0971e8102384cd0c0d8d88dbe84b8f4081f425c7a0408102040fa12e3c7cb93670207d0971e8e1334296040fa12e3d02040fa12e3c7e0408e12166bc23e4cb8b092950a34884a064081f425c7a0409e12f4b036a2236fa12e3ca2040fa12e3d0207d0971e810204081f423cb97972b02784bc584552851a4425032384ce384853f909a3e78f5ca2444a1188a11322226c4445892a3120408103e84b8f3c7d1c266852851a44250320508c45102040813c25e9428d22128191c2671c2429e050ac4510153620d2212819020110940c8e1338e1214f0285e22880b9b106910940c8100884a0647099c7090a78143f114407cd8834884a0640804425032384ce384853c0a1e88a203c6c41a442503204022128191c2671c2429e040811c266854408102384cd08d221281903e84ebe84dbe84b9e4080442503207d09b7d0973c8e1338e1214ef8f1f2f00c1620c811c26708b110a73488941b11440811c26686047099c7090a72212818360672c467020110940c8e1334302784be384ce3848538b086a5561170a5634e2429c49538898b11336240810207d0971e78f8884a060d0a950c0a1388a20408102784bd2851a4425032384853c6bc4857892af1171622e6c48102040797887973c7c44250306854a86050bc45102040813c25e9428d22128191c2429e37e242fc495f88f8b11f36240810207d09b2e78f8884a060d0a950c0a1f88a20408102784bd2851a4425032384853c6f4485e892bd11e1623c6c4810367a2366844250306854a86050f445102040813c25e9428d22128191c2429e040221281903e84dbe84b9e4080442503207d09b7d0973c8100884a0640fa136fa12e790207d09b2e81f426df425cf0d222506c4510207d09b2e81f426df425cf0884a060d0a950c08102784bd2a881020409e12f4a146910940c81f4275f426df425cf2384853be3c7cbc08102040fa12e3cf1f288102040810207d0971e78f92851a44250323849e384853845d9a308a93661392314265142548e26e2445c4171111288a22888c8911b1204080fc23c5cac080fc22e78584552851a4425031b842cfc4444a2288a22322446c48102027099972b020450c4429c584552851a4425031b847db842c9c0a1b88a20408100584552851a4425032040da1347d9427594266d8b222505c45061710d2e24080b9710b95810212e2214e2c22a9428d221281902040f4b88f5e348100884a066d09a3eca13aca1336c2e0407e11e2f020408194266e9f1e81020401610d4a14abf08f17510203f08f178101f8478bc08101f8478b958101f845cf0b08aa50a34884a064081020402212818f5e348101f845cf6d09a3eca13aca1336cdc2167e0408101e4e21e78f9d4081b4268fb284e9b40810203cbc43cf1f3a8103684d1f6509d3681020407958879e3e750206d09a3eca13a6d0206509d368141b114408194274d8884a060d8102040fa11e78f9d4081b4268fb284e9b0b086a50a54bc0804425033284eb284d93845d9b708fb70859364d9110b2220b81020407e1173cf9d40817425efaa84e9716444167e0408101e2221e78f9d40817425efaa84e973708f96444164db322185c4170204080fc22e79f3a8102e84bdf5509d2e30b882cfc0810203c6443cf1f3a8102e84bdf5509d2e6e11f30b882c9b66c434b882e0408101f845cf3e750205d097beaa13a5c6971059f810204078d8879e3e750205d097beaa13a5cdc23e697105938101b5e2172b0205509d2e161154a58b1152e22e5c42e560408101e2e21e78f9d40817425efaa84e970b08aa5170205509d2e8102040aa13a5cf8f408154274b9f8478b9581020407e1173cf9d40817425efaa84e970b08aa56e10b3f0205509d2e819ab119c08154274b9384ccb958102040fa11e78f9d40817425efaa84e970b08aa56e11f6e10b261468c8102040802c21a55285170203f08f176e10b3f02027099976e11f6e10b27542755425c44218a2284c9540a1b88a2040810058494a851a442503204022128191c2671c2429cb222505c45061710d2e2408102384cd0a580b9710b8b092950a34884a0640a0b88a20408100584552851a4425032384ce3848538b8101f8478bc0810207d0973c7c7a0408102384cd0852afc23c5d44080fc23c5e0407e11e2f020408e13342960407e11e2e2c24a5428d2212819020407e11e2ea20408100584552851a4425032384ce384853b70859f81020408044250302a543020110940c8e1214f0204081020110940c1a152a18100884a0647090a7810255622543020110940c8e1214f020422c4429e0506c45102047090a72212818360408044250310c09e12f8e1214e2c21a942952f020110940c8e1278e1214e11766dc23edc2164e284ca284a91b309cb30889b
  have hit : verify 39 17213423617 17213423873 8528909148848011617 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_04s12 {v : Nat → Bool} {b : Nat} (g : Valid 17213423617 v b) (f : Fits v 17213423873 8528909148864788833) : False := by
  by_cases a : v 24
  · apply Lit3_04s13 g
    change Fits v (17213423873 ||| (1 <<< 24)) 8528909148864788833
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 24 = i) ▸ a
  · apply Lit3_04s14 g
    change Fits v 17213423873 (8528909148864788833 &&& ((2^64-1) ^^^ (1 <<< 24)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 24 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_04s10 {v : Nat → Bool} {b : Nat} (g : Valid 17213423617 v b) (f : Fits v 17213423873 8528909148864789345) : False := by
  by_cases a : v 9
  · apply Lit3_04s11 g
    change Fits v (17213423873 ||| (1 <<< 9)) 8528909148864789345
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 9 = i) ▸ a
  · apply Lit3_04s12 g
    change Fits v 17213423873 (8528909148864789345 &&& ((2^64-1) ^^^ (1 <<< 9)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 9 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_04s8 {v : Nat → Bool} {b : Nat} (g : Valid 17213423617 v b) (f : Fits v 17213423873 8528909148864854881) : False := by
  by_cases a : v 16
  · apply Lit3_04s9 g
    change Fits v (17213423873 ||| (1 <<< 16)) 8528909148864854881
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 16 = i) ▸ a
  · apply Lit3_04s10 g
    change Fits v 17213423873 (8528909148864854881 &&& ((2^64-1) ^^^ (1 <<< 16)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 16 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_04s6 {v : Nat → Bool} {b : Nat} (g : Valid 17213423617 v b) (f : Fits v 17213423873 8528909148864854897) : False := by
  by_cases a : v 4
  · apply Lit3_04s7 g
    change Fits v (17213423873 ||| (1 <<< 4)) 8528909148864854897
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 4 = i) ▸ a
  · apply Lit3_04s8 g
    change Fits v 17213423873 (8528909148864854897 &&& ((2^64-1) ^^^ (1 <<< 4)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 4 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_04s16 {v : Nat → Bool} {b : Nat} (g : Valid 17213423617 v b) (f : Fits v 17213423633 8528909148864854641) : False := by
  let c := 0x11091221a20688c8911b106890830c8918912b1225e244fc489e890221a2068111b106890830c81d4511d7d09b7d0973c7c78f972b1091221a20688c8911b106890830c4611526cc272cc230462122443440d11912040819c5119932f020408101784549973e7a040fa1365d03e84dbe84b8f3c7c4c216344841863309cb308c3308889c8489d0912040fa12e3d03e84bbe8479e3e759891131224054488560408103e84b9e3e3ca8910a9f2e4f284e99e4344e868902040810211a2214a9d7ae81020406068861c973ff425c7a0406068861cfd0977d08f3c7ceb31a2263445c688a8d10abe3447868902040810211a2214a9d7ae810181a21873f425cf1f1e5468854f972794274cc364644e8c890207d0971e81f425df423cf1f3accc889991202a6442b0204081f425cf1f1e54c8854f972794274cf2362746c481020408109b110a54ebd74081020306c430e4b9ffa12e3d020306c430e7e84bbe8479e3e7599b1133622e6c454d8855f3623c6c481020408109b110a54ebd74080c1b10c39fa12e78f8f2a6c42a7cb93ca13a663448418640d86881a06c6c41a2420c320683440d0343620d121061903c1a20681e1b106890830cf5989eb110c40810203c3443c7cb86810204078d8878f971a2420c3198461cbd78d2040fa12e3d0207d09e2e81f4279f425c7834081f425c7a040fa13c5d03e84f3e84b8f0d1210619b4268fb284eb284cdb40446881a0226c41a2420c32040da1347d9427594266da02a3440d0153620d12106190206d09a3eca13aca1336d0171a20680b9b106890830c8103684d1f6509d65099b680f8d103407cd88344841864081b4268fb284eb284cdb3c2447868819e3223c6c41a2420c32040fa12e790204081033862214a9d7ae81004841867d0973c6703e84f3e84bb284cdd40fa12eda134ca13aca1336cf8f1f2e560408103e8479e3e750206d09a3eca13a6d0204080f2f10f3c7cea040da1347d94274da0408103e84b9e3e750206d09a3eca13a6d01e1a20680f1b106890830c8103e84b9e40fa13cfa12e7503e84bb684d3284e9b3e3c7cbc0802420c33284eb284d93845d9a308a936613966118230204081f423cf1f3a81020405448854f972794274cf21a2743448103e84b8f40fa12efa11e78f9d663444c6890151a2158102040fa12e78f8f2a3442a7cb93ca13a6618c262185c4170204081f423cf1f3a81020405e1153e5c9e509d332610b1a2420c320401210619020090830c810048418640f46881a0402610b1a2420c31ebc6902040fa12e3c1a0402610b1a2420c33684d1f6509d65099b666139661186611112c991223024431c8913d1224081b0911b34810281222875e4268f9e3d6048861cb2344606886391a27a344f0689a0d1361a236690281a22881f423d40d1143af21347cf1eb034430e433264460c886393227a6448103632236690205064450ebc84d1f3c7ac1910c3964d88c1b10c726c4f4d89e1b1343626c6c46cd20506c45103e847a83622875e4268f9e3d60d8861c8d121061902e1a2068171b106890830c8178d10340bcd8834484186409c6881a04e6c41a2420c3204a3440d0253620d12106190891211a20684c8909b106890830c42953af810207d09b1e0d02040fa1363c3448418640802420c33e84dbe8479e5d097beaa13aaa1285d0111a2068089b106890830c8102e84bdf5509d508c450ba02a3440d0153620d12106190205d097beaa13aa1588a17405c6881a02e6c41a2420c32040ba12f7d5427542f1142e80f8d103407cd883448418640817425efaa84ea87e2285cf0911e1a20678c88f1b106890830c8103e84d9e4081a5111a3681004841867d09b3c5103e84f3e84daa84a1d40fa136ba12faa13aaa1285cf8f1f2e560404e1332f0331a23381020408140d1143a7c78fa7099970d02027099978199b119c08102040a0d88a1d3e3c7d384ccb8d12106190204081020090830c42953af8103e8479e5d097beaa13aaa1285c8c22a4d984e5984608c0a0488a204081f423cf1f5024450eaa1a25034451d0d12040fa1363d03e84dbe8479e3ea0688a1d0630988617105c08102067444664cba8810207d08f3c7d54250e89842c6890830c810048418640802420c320401210619020090830c8108d10340804c21634484186214a9d7c0802420c3207d09b7d08f3cba12f7d5427554250b9984e598461984444c50992a8c4899891131224054488560408103e84b9e3e3ca8910a9f2e4d9c22449448896384cd0c6344cc68898d1171a22a3442af8d11e1a24081f426cba07d09b7d0973c7c7951a2153e5c9b38468928d112c7099a10d1991333222664480a9910ac0810207d0973c7c795322153e5c9b384c89299112c7099a18cd8999b1133622e6c454d8855f3623c6c48103e84d9740fa136fa12e78f8f2a6c42a7cb936709b125362258e13342344841864094488960408103e8479e3e5d289112af9c68928d112de344b86890207d09b1e81f426df423cf1f2e946889578681299112c0810207d08f3c7cba5322255f39b12536225bcd8971b12040fa1363d03e84dbe8479e3e5d29b112af1a2420c32384ce384853c0446881a0226c41a2420c3204012106191c2671c2429e02a3440d0153620d1210619020090830c8e1338e1214f0171a20680b9b106890830c810048418647099c7090a780f8d103407cd883448418640802420c32384ce384853c0786881a03c6c41a2420c3204012106191c2671c2429e040811c266843408102384cd08d121061903e84ebe84dbe84b9e40802420c3207d09b7d0973c8e1338e1214ef8f1f2e5604095388950c0802420c32384853c0812af112a1810048418647090a7810257e22543020090830c8e1214f0204af444a8604012106191c2429e040fa12e790207d0973c810048418640fa136fa12e78950c0802420c3207d09b7d0973c8e1214ef8f1f2f020090830c8e1278e1214e117668c22a4d984e5984608c081020405448854f9726ce04a2444b1c2668631a2663444c6890151a2158102040fa12e78f8f2a3442a7cb936708d1251a2258e1334218c262185c41702040810178454f9726ce040810207d0971e78f92c7099a12610b1a2420c3204094488957c094688960408103e8479e3e5d28d112af0d00c2e20b8102784957930858d12106191c2671c2429d984e598461984444c5099450952389b89117105c0886881a0446c41a2420c31b842cfc0886881a0446c41a2420c31b847db842c9c0802420c3206509d65099b68058d1034034b88344841864081b4268fb284eb284cdb0b810203f08f170d020407e11e2e344841864081b4268fb284eb284cdb370859f8103284e9b408194274da0408101e5621e78f9d4081b4268fb284e9b152f03284eb284d93845d9b708fb70859365020090830c81542754371142e8058d1034034b883448418640817425efaa84ea82e2285c2e04080fc23c5c3408101f8478b8d12106190205d097beaa13aaa1285cdc2167e040809c2665c3408101384ccb8d12106190205d097beaa13aaa1285cdc23edc2164e284c9540802420c32047099c7090a78058d1034034b883448418640802420c32384ce3848538b810203f08f170d020407e11e2e3448418640802420c32384ce384853b70859f8102384853c0811c2429e04095588950c0802420c32384853952f023849e384853845d9b708fb7085938a1328a12a46cc272cc230cc222cc2126e2162446c41b12b12040810207d0973c7c78fc0ce288cd7847c9971610d2b02286221810204081f423cf1f2e5f143110a7161151610d4b123120446c41b02027099971610d4a4e0230898b0928b086956613966118231131222e20b804c2162c24a2c22a35984e598461984444c08194274ce0408103e8479e3e75020408102040fa12e78f8f1f2e4f284e998d8103284e99c08102040ca13374f8f1f8103284e99af08f932e2c21a56040810203308c397af1a40802c21a57684d1f6509d65099b6810206509d3343020408103284cdd3e5cbe584853c081b4268fb284eb284cdb0b08a8b086a58089b106c08194266d8584352c0802c21a960401610d4b0200b086a58100584352c081f425cea06d09a6509d367c78f9781942759426c9c22ecc9c05611746113161251610d2acc272cc230460408103284cdb172b02065099b6161154a58b1152e24080bc23e4e06509d65099b62e5604084b88853c0ca13aca1336c2c22a945c08194266d89842c58494584546b309cb308c330888965020302c430e60306c4310204081e4268f9e3d60d8861c8d810185621873020408102a84a1d3e3c7e04080cc230e59af08f932e2c21a56040810058434aa75f0207d08f3cba12f7d5427554250ba04080cc230e50c0810198461caf961214f0205d097beaa13aaa1285c2c22a2c21a960226c41b020508c450b8584352c08140b1142e8101384ccbc0aa13aa0d88a170d8101384ccbc0aa13aaa1285c2c21a949c05611746113161251610d2acc272cc2304604081028262285c5cac0814131142e161154a58b1152e24080bc23e4e05509d505c450b8b95810212e2214f02a84ea82e2285c2c22a945c08154250b89842c58494584546b309cb308c33088898a13255020422c442ce047099c22c4429e0426c443020408102040fa12e78f8f1f2e4e13622167020408103e8479e3e5cbe384ce1362214e3604085588859c08e13385588853c0810af110a7810217e2214f02042f44429e0408e1214f03e84dbe84b9e3e3c7e04085388853c08e1278e12166bc23e4cb8b0869581020408102040fa12e78f8f1f2e4d9c080cc230e6384cd0c09e12f8e1338e1214e2c22a2c21a960226c41b02047090a71610d4b0200b086a58100584352c0802c21a960401610d4b02040fa12e78360408e1214e2c21a95f1e3e5e047093c7090a708bb327015845d1844c5849458434ab309cb308c1181020405e11f265cac0811c2429c584552962c454b89020408103e84b9e3e3c7e04084b88859af08f932e560408e1334302384ce3848538b08aa51702047090a72610b16125161151acc272cc230cc22226284ca284a91c088b882e0401610d4adc2167e0401610d4adc23edc2164e0401610d4b02065099b6802c22a2c21a945c08194266da00b08a8b086a56e10b3f020401610d2a5e06509b2708bb36e11f6e10b26ca0401610d4b020505c450ba00b08a8b086a517020550942e802c22a2c21a95b842cfc08154250ba00b08a8b086a56e11f6e10b2714264aa0401610d4b0200b08695802c22a2c21a945c0802c21a5600b08a8b086a56e10b3f020401610d2a5e047090a708bb36e11f6e10b2714265142548d984e5984619844598424d89086090830502110
  have hit : verify 39 17213423617 17213423633 8528909148864854641 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_04s18 {v : Nat → Bool} {b : Nat} (g : Valid 17213423617 v b) (f : Fits v 17213489153 8528909148864854625) : False := by
  let c := 0x4484465089ca113d42278844d108902042844429602684426fa111e4221e3e5d0162202c440d88819106151a80b115422404d0884e03c8443c9a11099f2e55036220644182c22a35285ca13aca1336cd32422668444d088ba111f42240810202064418342a5fa12e3c7d542240808191060d81021422214e2c21a942af08f952e4d9c0810200b08a8d4a17e84bbe847b284cdd40810200b08a8d4a17e84bbe847b284eb284cdb7909a3e78f5ca04c440b882d0362206441880b115422408102040ca13374f8f1f8103284e99af08f938103684d1f6509d65099b62e5604284443020408103284cdd3e5cbe1422214f0206d09a3eca13aca1336c2c22a94d84302930858d6613912c9942272844f5089e211344226c8446cd2a422508445102040802c22a35285d9088dbe847a8422287503642236fa11eba12faa13aa1088a177909a3e78f5ca04c440b882d0362206441880b115422408102040a1088a1d3e3c7e06684466bc23e4e040ba12f7d542754211142e2e560428444302f4222f85088853c0817425efaa84ea8422285c2c22a94d84302930858d661391314264a9942272844f5089e211344226c8446cd23422668444d08901f4221f810200b0928d0abc23e54b93670a112542240810206c8446cb8b95808191060b08a8d0a96384cd0c0810202f08a932e7fa4223ad9088dbe84b8f4081036422365cbe040802c22a342cf097a581d2111d6c8446df425c7a384ce384853f909a3e78f5ca04c440b882d0362206441880b1154222e8447d088f211204085088853c0fa136fa12e78f8f1f4d089023849e14222166bc23e4cb95950890204081f425c79e3e8e1334302784be384ce3848538b08aa53610c0a4c21635984e44c5099450952389088da11102e20b7d088f21120668446703e84bb284cdd3e3cba111542240808191060d81021422214e2c21a942957e11e2f02040f5088f5e348101f845cf6d09a3eca13aca1336c8171059f4d088ba1115422202c440d888191060d81020407908879e3e750206d09a3eca13a6c2c21a942952f02040802c22a35285ca13aca1364e11766dc23e8171059364da11102e20b7d088f21120508445103e84da84222874f8f2e84455089020206441836040850888538b086a50a55f8478bc0810204085088842a54ebe0407e1173d7425efaa84ea8422285c8171059f4d0899a1119ae84455089020206441836040850888538b086a50a55384ccbc0810204085088842a54ebe0407908879e5d097beaa13aa1088a173708fa05c4164e284c953684440b882df4223c8448102384cd0c0fa136fa12e78f8f2e84455089020408e1334296020644182c24a342957e11e2f0204081f425cf1f1e81020401610d4a14abf08f178e1338e1214e8171059f4d088ba1115422202c440d888191060d810204080f2110f2e78f90c09e12f8e1214e2c21a942952f0204080f2110f2e78fa3849e384853845d9b708fa05c4164e284ca284a91b309cb30849b810278a2275f2c5122862214b12f12256215893899c5119932f10b122162446c488c8830a8d8858912b1225e244fc489e8878fc49c4ce288cd7847c9972b11b1223220c161151a942fd144da289a4511a36ba2897c51278a24b1448a1888604081017847c9972b0223220c161151b143110854a9d7ae89e8913f1225e244ac48858911b1223220c1b02286221810207d09b2e5f143110a71610d4a14ac49c4ce288cd784549973e7bc8a27b1447ba45120408100584546a50bd4511d36f213d6974512f8a24f14481143110c0802c22a362862210a953afea288ebe84d9744f4489f8902040802c21a94295819c5119af08a932e7fa8a23afa136fa12e3cf1f40810207d0971e7cf20649c42793f1327a2408102040ca188852a75eba0649c427f425cf1f1e3e5f2162642c4c8d89919106151b90b13256240c93884e0408103e84b9e3e3cbc2267cb95c8d899191060b08a8d4a16040ea188852c0e93884fa7e274f443c7cbf42c4e8589d1b13a3220c2a37a16274ac481d27109c0e9e88797844cf972bd1b13a3220c161151a942c0810200b08a8d4a160408100584546a50b02040bcc88306858102040813991060d0a54bc0810214e2132e86040161151b2c242152a75eba0408100584546a50b02040802c22a352858102040809991060d0a949c08100584352855e1132a5cffd0971e8102040802c22a352857b02040802c22a35285f213d69f425df423cf1f3a81033562152f034ce2348102040819c3110a54ebd74081033562152e7fe84b8f3e7998b133162666c4ccc8830a8dcc5899ab1335e266fc4cde8902040812c2429d7ae8102584853fd0973c7c78f972b99b1333220c161151a942c080fa710f9e81a2711a40810204085388852a75eba03e9c43ff425c79f3c4c58898b1154e2151a98b1154e2154cd889991060b08a8d4a160408101e5e21e5cf9e40857888571622e6c45cc88306854b02040810277e2275eb9f3c810bf110be2c47cd88f991060d0a9604078588146c085e8885e1623c6c478c88306854b0204081f191060d0a960408102e3220c1a152c0810205e644189468581027162051b020426441886040803430c306cb090854a9d7ae810204081e991060d0a95ec0810206864418342a5f213d69f425cf1f1e3f02042ac44296068ac46901e5621e810204085588852a75ef2b10f2e7cf20408101e1621e5cf9e40810203c6c43cb9f3c81020409cc889df2f5d0343223480f1910f4081399113af78c887973e78306c0810204085e887973e7886040810207d08f3c7cb97cb090a71610d4a157847ca972794274ce04081b3d10f1f2f02040d8c8830a8d81020405e1133e5cac0d8c8830584546a50b02040d1e8878f97810206864418546c0810202f0899f2e56068644182c22a352858102078f443c7cbc08103c3220c2a3604081017844cf972b03c3220c161151a942c081ec3110a581ea7109fafc4f5e8878f97f4589e8b13d3627a64418546fa2c4f558903d4e21381ebd10f2f0899f2e57d3627a644182c22a352857af1a408102040802c22a352857af2040810204b090854a9d7fd09e2e81020405e1132a5cffd09e7d0971eda1347d9427594266d9940810207d09b1e7cf2054ac42b527133aa233265ea162542c4a8d89519106151b50b12a562408102040fa13678f8f1f819d5119af08f932e56a36254644182c22a35285810287e21f3d0206d4446cd204081e427ad1b40a1f887fe84d8f3e7942f12856215a13899d1119932f40b128162506c4a0c8830a8da058942b1285e250fc4a1e890206944468da040961214ff426cf1f1e3f427133a22335e11f265cad06c4a0c8830584546a50aa2040ea188852c0e958857a4e2759c4664cbf42c4e8589d1b13a3220c2a37a16274ac48103a7a21e3f03ace2335e11f265caf46c4e8c8830584546a50b02040802c22a352858102040161151a942c081034ce233265e04081a19106151b0204080bc23e4cb9581a191060b08a8d4a15a368102040161151a942c0810200b08a8d4a160408100584352852b02040810333220c1a152b35e115265cffd09b1e8102040802c22a352857b02040802c22a35285f213d69f426df423cf1f550943a8102067744664cbc08102e3220c2a3604081017847c9972b02e3220c161151a942c081033be233265e0408102f862212e94ade6c4bcc8830685810204eac42a342c0810204e64418342959d3899cf119932f02040ce588cc99781036862366902156215853899c3119932e8604081017847c9972b0204081999119972630584546cb090854a9d7c08102040802c22a3528568da0408101784549973ff426c7a040f213d69f426df423cf2e84bdf5509d550942e8a13255020408de8878f97810258e2252b19b1233220c1a16040be388bd746f448df890234e213810200b0928d0abc22654b9f3d0207909eb481d4711d7d09b2e81d4711d7d09b7d0971e78fa040cd58854bc0819cb11295ccd899991060d0b020677c45ebb37a266fc4cd7899ab120672c44b0333220c161251a14a973e7a040f213d6903ace23afa1365d03ace23afa136fa12e3cf1f4081b2711b3480aa710aa66c44cc88306858102f4e22f5cf2711f4e21f3d0207909eb481d2711d7d09b2e81d2711d7d09b7d0971e78fa040812af1128d0b0205ebc45eba040f213d6903e84d9e5e21e5cf1f40810257e2251a16040bdf88bd74081e427ad2074fc475f426cb9e3e810367a23668f0b11e1624af444a342c081f4274da07d09d7d09b2e81f4275f426df425cf1f1e3f0206cac46cd2040bd588bd74081e427ad207d09b3cac43cb9e3e8102040785887973c7d0206d2c46cd2040be588bd74081e427ad207d09b4af443cb9e3e4b0204080f1b10f2e78fa040d8c88d9a4081799117ae8103c84f5a40fa13678c887973c7c30584946855e11f2a5c9b38102042ac42a342c0853884e1562422c484d890991060d0a54bc0817c3117ae85e890bf120429c4270204084c88306855e1132a5cf9e8103c84f5a40ea188ebe84d9740ea188ebe84dbe84b8f3c7d0206d2c46cd204a9c4272bf1257a21e3e5e040be588bd74af4495f89020752c474da0752c475f426cb8b9f3d0207909eb481d4b11d7d09b2e81d4b11d7d09b7d0971e78fa0404c5884cbc081020262c4265cf9e8103e84d9740fa136fa12e3cf1f4081b2b11b348101f5621f3d0207d09b2e81f426df425c79e3e8102040797887973c7d0206c9c46cd2040bd388bd74081e427ad207d09b3c9c43cb9e3e270204081f426cb9e3e810367a236690207d09b2e81f426df425cf1f1e5e1133e5cac08099b1099781020404cd884cb9f3d0207d09b2e81f426df425c79e3e810363223668b99113322132f0205e6445eb9e3223e6445cc88999109973e7a040f213d6903a3223afa1365d03a3223afa136fa12e3cf1f0c161151a152c7099a18102040813991060d0a54bc081020405e1132a5cf9e8103c84f5a40fa136ba788b8f3c7d020408102f3220c1a14a97810204080bc22654b9f3d0207909eb481d5f11d7d09b1e78fa0408172b10a8d0b02e4e213b958970b12e3625c64418342952f0207d09d3681f4275f426c7a07d09d7d09b7d08f3c7cb97c0810257a21e3e5e040810205d2c45cd8b9f3d0207909eb481f426d74b1171e78fa0408102e1622e3cf1f40810205cac45c79e3e810204081e427ad1e3e270204081f425cf1f1e5e1133e5cac0810205c6c45c79e3e81013322132f0204080999109973e7a040f213d6903e84dae3222e3cf1f0c161151a16784bd2c7099c7090a78a1328a12a46cc272cc236cc2126204088588146c08a188862162446c488c88306854b0204081020450c442152a75eba27a244fc4897885cf9e8103c84f5a40ea288ebe84d9740ea288ebe84dbe84b8f3c7d02040819191060d0a960408103e84b8f3e7903386221cc58999b1333220c1a152b38102040e8c88306854b0207d0971e81f425df423cf1f65099ba8102040810207a64418342a57af1a4081f425c7b684d1f6509d65099b66502040815191060d0a960408103e84d8f3e7902886221a058941b1283220c1a152a88102040e8c88306854b0207d09b1e81f426df423cf1f550943a8102040812c242152a75f0207d08f3cba12f7d5427554250ba284c9540810207d0971e78fa040819cb1128d0b02040cd7885cf9e8103e84d9740fa136fa12e3cf1f338102040fa12e3cf1f40810207d0971e78fa0408103e84b8f3c7d0204081f425c79e3e81017322173f020405cc885cf9e8103e84d9740fa136fa12e3cf1f0c1a152c7099a1810204081f423cf1f2e5f020408102040b8c88b8f3c7c306859e12f4b1c2671c2429e284ca284a91b309cb308db3084a308aa3089a108c11
  have hit : verify 39 17213423617 17213489153 8528909148864854625 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_04s19 {v : Nat → Bool} {b : Nat} (g : Valid 17213423617 v b) (f : Fits v 17213423617 8528909148864789089) : False := by
  let c := 0x110113202274044f808970112f0224e04481081110c0802c22a361022210a953af5cf0111f022404c0884e040802c21a942a60442654b9ffa12e3d0180221881034022347ac0110c39fa12efa11e78f9d660444c088b8111f0223c044f808970112f0224e04481081110c0806011060d84088842a54ebd7406008862040d0088d1eb004430e7e84b9e3e3c7d50220a044340886011060d81081110c081020407808879e3e5cbe1022214e2c21a942af08f952e4f284e99ec044d0089e0113d022408101e0221e3e5e04080601106151b02040809811099f2e56018044182c22a352856008861cbd78d2040810180221872f5e40810204084088842a54ebfe84f174081020260442654b9ffa13cfa12e3db4268fb284eb284cdb2204454088b8111f0223c04481981119c0fa12eca1337503684d3284eb284cdb3e3c7cb8a044340886011060d81021022214f03284eb284cdb0b086a5561170a5530222e0447c088f0113202240fa13cfa12e7503e84bb684d3284e9b3e3c7cbc0810201804418342a5ca13aca1364e117668c22a4d984e58022182248110b0220b340886011060a044540890202f08f93819427594266d8b9581021022214f03284eb284cdb0b08aa530088302930858d661396008861984444b264088c0110c72044f4089e011340226c0446cd2a022500445103602236fa11ea0088a1d7909a3e78f58022187370112f0224e04494089081110c0810202f08f932e56018044182c22a361022210a953af81034022346d0204080bc22a4cb9ffa1363d0203004430e7e84dbe8479e5d097beaa13aa0088a172204454088b8111f0223c0448140111440fa136a0088a1d40ba12faa13aa0088a173e3c7cb8a044340886011060d81021022214f02a84ea8022285c2c21a955845c2954c089981119ae0447c088f01120500445103e84da80222874f8f1f4e1332f0204081021022210a953af8103e8479e5d097beaa13aa0088a172308a936613960088608920442c0882cd02218044182811150224080bc23e4e05509d5004450b8b9581021022214f02a84ea8022285c2c22a94c0220c0a4c21635984e5802218661111314264aa3022660444c088b8111f0223c0448103a0223a6d03a0223afa1365d03a0223afa136fa12e78f8f1f5408828112502225340886011060b0928d0abc23e54b93670811250220a04454088b81113022137c088f0112040fa1365d03e84dbe84b9e3e3c9811099f2e54d02218044182c22a342a58e1334338112f0225c0448103a0223a6d03a0223afa1363d03a0223afa136fa11e78f972f94088281115022404c0884e0408102e0222e78f8f26044267cb95340886011060b08a8d0b3c25e96384ce384853a204454088b8111f0223c0448102384cd0c0fa136fa12e790207d0973c8e1338e1214ef8f1f2e28110d0221804418360408e1334302384ce3848538b086a5561170a5530222e0447c088f01123022420449408828110d0221804418342a5430204f097a581f426df425cf2384853be3c7cbc0810207d0971e78fa3849e384853845d9a308a936613960088608920442c0882cd0221804418281115022408102040fa12e78f8f1f810210222166bc23e4cb958102384cd0c08e1338e1214e2c22a94c0220c0a4c21635984e5802218661111314265142548e2022360442c0882e0408103284cdd3e3d02040802c21a942957e11e2f0206d09a3eca13aca1336c5811059f4c088b8111502240806011060d8103284e9b0b086a50a54bc0ca13aca1364e11766dc23e5811059364d8110b0220b8102040a0088a1d3e3d02040802c21a942957e11e2f0205d097beaa13aa0088a1716044167e0660446702040802c21a942954e1332f0205d097beaa13aa0088a173708f96044164e284c95360442c0882e0408103e84b9e3e3d02040802c24a342957e11e2f0203f08f178e1338e1214e5811059f4c088b8111502240806011060d81023848538b086a50a54bc08e1278e1214e11766dc23e581105938a1328a12a46cc272c0110c33088b30849b
  have hit : verify 39 17213423617 17213423617 8528909148864789089 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_04s17 {v : Nat → Bool} {b : Nat} (g : Valid 17213423617 v b) (f : Fits v 17213423617 8528909148864854625) : False := by
  by_cases a : v 16
  · apply Lit3_04s18 g
    change Fits v (17213423617 ||| (1 <<< 16)) 8528909148864854625
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 16 = i) ▸ a
  · apply Lit3_04s19 g
    change Fits v 17213423617 (8528909148864854625 &&& ((2^64-1) ^^^ (1 <<< 16)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 16 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_04s15 {v : Nat → Bool} {b : Nat} (g : Valid 17213423617 v b) (f : Fits v 17213423617 8528909148864854641) : False := by
  by_cases a : v 4
  · apply Lit3_04s16 g
    change Fits v (17213423617 ||| (1 <<< 4)) 8528909148864854641
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 4 = i) ▸ a
  · apply Lit3_04s17 g
    change Fits v 17213423617 (8528909148864854641 &&& ((2^64-1) ^^^ (1 <<< 4)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 4 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_04s5 {v : Nat → Bool} {b : Nat} (g : Valid 17213423617 v b) (f : Fits v 17213423617 8528909148864854897) : False := by
  by_cases a : v 8
  · apply Lit3_04s6 g
    change Fits v (17213423617 ||| (1 <<< 8)) 8528909148864854897
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 8 = i) ▸ a
  · apply Lit3_04s15 g
    change Fits v 17213423617 (8528909148864854897 &&& ((2^64-1) ^^^ (1 <<< 8)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 8 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_04s3 {v : Nat → Bool} {b : Nat} (g : Valid 17213423617 v b) (f : Fits v 17213423617 8528909148864854901) : False := by
  by_cases a : v 2
  · apply Lit3_04s4 g
    change Fits v (17213423617 ||| (1 <<< 2)) 8528909148864854901
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 2 = i) ▸ a
  · apply Lit3_04s5 g
    change Fits v 17213423617 (8528909148864854901 &&& ((2^64-1) ^^^ (1 <<< 2)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 2 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_04 {v : Nat → Bool} {b : Nat} (g : Valid 17213423617 v b) (f : Fits v 17213423617 8528909153159822197) : False := by
  by_cases a : v 32
  · apply Lit3_04s2 g
    change Fits v (17213423617 ||| (1 <<< 32)) 8528909153159822197
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 32 = i) ▸ a
  · apply Lit3_04s3 g
    change Fits v 17213423617 (8528909153159822197 &&& ((2^64-1) ^^^ (1 <<< 32)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 32 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
end Cert26.L3
namespace Cert26.L3
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_05s2 {v : Nat → Bool} {b : Nat} (g : Valid 72057594071482369 v b) (f : Fits v 72057594088259585 8600966730017880949) : False := by
  let c := 0x40810207d08f367cba04094088950c08102784bd2a181025022255f1c242cd3a35c088a8110aa6044cc08990112068044690207d08f2ed0088d1f36650204a0444a860405408854fc7090a7ce13246cc9971408828110d0221804418546ca044840891811050222a044810204081034022346cc9f1e3f03384c97847c9972a68110c0220c161151acd1a114088a8112040810207d09b2e7c78fc08102784bd1b35e11f265ca9a0443008830584546cb090a74a160408103e8479b3e5d025822258e08902582225810205504454f974b0444abd9a34f02f120562158138902f1205621581f8903d12040819c246c9b408194111923fa1365cf8f2f08a9f664cbc02c48058902b12582240bc481f8903d12040813c25e8db40813c246bfe84d973e3c7e04e2408102040815411153e6cc972f819c2653c25e8d9af08f934e5d29580d890191060d0b02040810a7109b364da0550c45502042fc43e7a040aa188a97fd08f367cba15e242ac48458909b1213220c1a14ac29c4ce189943136862690c469020405e1153e7a0405e11f2bf423cbb4862347cd9933265e0408103e8479b3e5d02556215953899cb13296240d2588d2040fa11e5da4b11a3e6cc99932f0204081f425c79f36813ab10ace9c4ce78994f120693c4690207d0971ed2788d1f3664cc9978102040bd3884d9b26d02f56215bd3899df132be240bd5885604081a5f11a3e3cbc22a7db32664cbc0810204081a5d11a3664cc9978102040a93884db336502a56215a93899d5132aa26d544d2a88d1b32664cbaa810204080bc22a4cb9f3d0206d09a32fa11e6d74254f972f4f0204081f423cd9f2e8102040fa11e6cf97408102040fa1365cf8f1f810204081b4268f9b3266bc23e4cb958102040fa11e6cf974081020408102040d0c88d1f1e3e5c9b364da0546445502040810206464464cc9973e7a040d0c88d197d08f367cb860b08a8d961270a960408103e8479b3e5d0234e2138d58918b1233624664418342952f0204081f425c79f36813a7109ceac49c58939b1273220c1a14a978102040bdf887cf3e6d02f4e213bd58978b12f3625e64418342952f020408102e3220c1a14a978102054ac42a342c0a93884ea562542c4a8d895191060d0a54baa810204080bc22654b9f3d0206994468cbe8479b5d0953e5cbd3c0810207d09b1e7cba0408102040810206464418342952e7cf3e5d02040810343220c2a342b48103e847976d09a3e6cca0408103e84d8f3e5d020408103e84d973e3c7e040810204080f1910f367cb860d0abc23e54be7099138e127670c24a8d0a08102040fa11e6cf974081285112a1810204f097a5430204a1444abe384859a746b851150a2154c2899851320a240d0288d2040fa11e5da0511a3e6cca04094288950c080a8510a9f8e1214f9c2648d9932e2851050a21a1443028830a8d942890851230a20a1445428902040810206814468d993e3c7e0670992f08f932e54d0a218144182c22a359a3422851150a2408102040fa1365cf8f1f810204f097a366bc23e4cb95342886051060b08a8d961214e942c0810202634426cd9368150d1154080f8d10f9e8102a1a22a5ff423cd9f2e8c68908d1251a2254318d1211a240810207d0971e7cda784bd2a18128d112c08102a1a22a7cba51a2255f1c242cd3a35c688a8d10aa6344cc68990d1361a26834469020405468854f9e8102a1a22a5ff423cbb41a2347cd99463448468928d112a180a8d10ac0810207d09b2e7c7951a2153f1c2429f384c91b3265c61620c2c43468860d106151b28d1211a24634418588a8d1171a23e3447868998d1321a240fa12ed0688d1b327c78fc0810203c3443cd9f2ece1325e11f265ca9a3443068830584546b3468461622a3445c688f8d11e1a2408102784bd1b681027848d7fd09b2e7c78fa634481020408102a1a22a7cd992e5f03384ca784bd1b35e11f265ca9a3443068830584546cb090a74a143010900281020408e121669d1c05448855312240810206824468f9b328102384853e709923664cbc0810207d08f367cba04094688950c08102784bd2a1810251a2255f1c242cd3a35c688a8d10aa6344cc68990d12068344690207d08f2ed0688d1f36650204a3444a860405468854fc7090a7ce13246cc9970d02040811c242cd3a380a9910aa66448102040d0c88d1f366502047090a7ce13246cc9978102040fa11e6cf97408129b112a1810204f097a5430204a6c44abe384859a746b9b115362154cd8999b13236240d0d88d2040fa11e5da1b11a3e6cca04094d88950c080a9b10a9f8e1214f9c2648d9932e34484186408102040ce13226cd18d810202f08f932e2c21a56040961214e2c22a2c21a9448430484182810900108104e213ce213ae2128661396611b66111661096211062108
  have hit : verify 39 72057594071482369 72057594088259585 8600966730017880949 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_05s4 {v : Nat → Bool} {b : Nat} (g : Valid 72057594071482369 v b) (f : Fits v 216172782147338241 8600966730001103733) : False := by
  let c := 0x408102047090b34e8e02a0442a9811204081034022347cd9940811c2429f384c91b3265c50220a04434088601106151b2811210224604481020405e11f265cac03008830584546b3468604081017847c9972b00c0220c161151b2c2429d2858102040fa11e6cf9740812a1112a1810204f097a5430204a8444abe384859a746ba1115422154d0899a113242240d1088d2040fa11e5da2111a3e6cca04095088950c080aa110a9f8e1214f9c2648d9932e80b110162206c440c8830a8d950890a1123422202c45508902040810206884468d993e3c7e0670992f08f932e55036220644182c22a359a34280b115422408102040fa1365cf8f1f810204f097a366bc23e4cb9540d888191060b08a8d961214e942908102040812c1112af668d3c0815885604e24081588560408103e84d973e3cbc22a7d9932f00b12016240ac496089020408103e84d973e3c7e040813c25e8d9af08f934e5d29580d890191060d0b0204081f423cd9f2e810204084c88306852b0a7133862650c481a4311a4081f423cbb4862347cd9933265e040810204081a4b11a3e6cc99932f020408102040d2788d1f3664cc9978102040810202f08a9f6cc99932f020408102040d2a88d1b32664cbaa8103e8479b5d0953e5cbd3c0810202f08f932e56040810207d08f367cb860b08a8d961270a96040810204664418342952f02040810273220c1a14a978102040817991060d0a54bc08102040815191060d0a54baa8103e8479b5d0953e5cbd3c0810206d09a3e6cca04080bc23e54be7099138e127670c24a8d0810882081020408e121669d1c05488855322240810206844468f9b328102384853e709923664cb902c434888365222424448c8890204081a1111a3e6cca040802c21a54be709913668d0c0348883604080bc23e4cb8b08695961214e942c081015322150a96040810202a6442a159a5430204081099110b35cbe0408e133433c25e953a35cc88a9910c1622e6447cc88f19120408102040d0c88d1b32668d0c081f426cba584853be3c7d2852a9991333226464481a1911a4081f423cbb4322347cd994081020405e11f2a152a181017847cac7090a7ce13246cc9978102040fa11e6cf97408129b112a1810204f097a5430204a6c44abe384859a746b9b115362154cd8999b13236240d0d88d2040fa11e5da1b11a3e6cca04094d88950c080a9b10a9f8e1214f9c2648d9932f0204081f423cd9f2e8108b110c081020682c468f9b3281020408103e84d973e3c7cbe709913668e0408103e8479b3e5d02156221810ab110c08102054ac454f972f85588853b347020408102054bc454f972f4e8e040810204085f88859ae5e9d1c08102040a9e88a972f4e8e04081b4268c9b408174254bfe84d973e3c7e0408101e4e21e6cf9740810206d09a3e6cca0408e1214f9c2648d9af08f932e560408103e8479b3e5d0204081f423cd9f2e8102040fa11e6cf9740810206d09a3e6cca0408102040fa1365cf8f1f2f9c2644d9a343020408174254f972f810206709913673c25e8e5848538b08aa50a34601090010880881020408e121669d1c0542885530a240810206814468f9b328102384853e709923664cb8a1441428868510c0a20c2a3650a2421448c2890204080bc23e4cb95806051060b08a8d668d0c0810202f08f932e56018144182c22a36584853a50b0204081f423cd9f2e810251a22543020409e12f4a8604094688957c7090b34e8d71a22a3442a98d1331a26434481a0d11a4081f423cbb41a2347cd99408128d112a1810151a2153f1c2429f384c91b3265c61620c2c43468860d106151b28d1211a24634418588a8d120408102040d0688d1b327c78fc0ce1325e11f265ca9a3443068830584546b3468461622a344810204081f426cb9f1e3f020409e12f46cd7847c9972a68d10c1a20c161151b2c2429d2850c0424004220042100a040810206709923664cbc08102047090b34e8e02a3442a98d12040810341a2347cd9940811c2429f384c91b3265c3408102040ce13246cc99781020408e121669d1c054d885533624081020686c468f9b328102384853e709923664cb8d12106190200b08695802c22a2c21a94484304841828109001088010840108104e613de213ce213ae21286611b6611166109
  have hit : verify 39 72057594071482369 216172782147338241 8600966730001103733 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_05s6 {v : Nat → Bool} {b : Nat} (g : Valid 72057594071482369 v b) (f : Fits v 72057594071482385 8456851541925247861) : False := by
  let c := 0x70cc4e1189c2b1385e270fc4e1e89f71120703440d0383620d1210618da0703440d0383620d1210619f426cb9f1e3e5caf09c4e1789c3f1387a24081004841863681004841867d09b2e7c78f978102040da1347cd9940811c2429f384c91a708bb34611526478122703440dc19120408102384859a74703856215e13890204081b4268f9b328102384853e709923664cb930858d1210618cc222268662508c4a158942f1287e250f44fa88975112fa224081443110a581004841864f092a34ebd740a06881a0506c41a2420c33e84b9b3e3c7cb95a138942f1287e250f448102040802420c313af5d020090830cfa12e6cf8f1f2f0204081a5111a3e6cca0408e1214f9c2648d3845d9a308a93234091281a206a0c8902040811c242cd3a38142b10ad09c48102040d2888d1f366502047090a7ce13246cc9972610b1a2420c31984444d4cc4a918952b12a5e254fc4a9e89f5512a122543440d51912a3620d1210618d9f1e3e5cad49c4a978953f12a7a27d5448150d10340a8d8834484186367c78f9781020401210618d9940811c2429f384c91a708bb3461152646a122543440d519120408102384859a74702a56215a93890204080bc22a7db328102384853e709923664cb930858d1210618cc22226e6625ecc49d9892b3121662214b02166221810048418642cc442ce784951a75ff3311e6623ecc480c8d1034064d8834484186173e7a0323440d0193620d1210619f423cdae84bdf5c8c4bd189020428c4429604012106193c24a8d3af810202e8c42e7cf40802420c33e8479b5d097beb95897ab1204085588852c0802420c32784951a75f0203eac43e7a0401210619f423cdae84bdf5cbc4bd78902042bc4429604012106193c24a8d3af80f2f10f40802420c31e5e21e6d7425ef9f1223e3440cf9911f3620d121061973d12f7a24ef4495e890bd110a580f0d1034078d88344841864f092a34ebe04081020408e1334e950a30d020408102047099a74a8518d1210619f426d7425ef8f1f2e560408100484186275f0207d08f36ba12f7d02040802420c313af8101e5e21e6d7425efa03e3440d01f3620d121061973d12f7a240786881a03c6c41a2420c313af81004841867d09b5d097be3c7cbc0817425efa040121061902040810348623442953af81b42697425ef9b328102040ba12f7c950c0813c24abe384853e7099234e117668c22a4c8dc244b86881ae322408102040ce13246cc9972610b1a2420c32f1225e3440d79912040810202f08a9f664cb930858d12106190271a20681009842c6890830c8128d10340804c2163448418642244846881a132240810204081a4311a3664cc9972610b1a2420c310a5810048418640846881a0402610b1a2420c310c08103384c898681009842c6890830c8e121673c24a8d3af81f0d10340804c2163448418640786881a0402610b1a2420c3203e3440d020130858d12106190202a2442a4e02a3442b02040c8688c91b3546885498680617105c080bc22a4c9842c6890830c2e7cf4081a0911a3281a0d11a4081033844d1b3d0688d190680617105c081b4268c89842c6890830cfa11e6d7425ef9984444ae54a19122323440cc991193620d12106190111a2068089b106890830c80a8d1034054d8834484186405c6881a02e6c41a2420c3203e3440d01f3620d1210618f0911e1a20678c88f1b106890830c3c7cb95810048418640802420c32040121061901e1a20680f1b106890830c3c7cbc0810207909eb46cca0408e1214f9c2648d3845d9a308a932303d1223d8102040819c2268d9b26de427ad3c1a27a3447ba0d1361a26434481020405468854f972702047090a7ce11346cd936f213d6818c262185c41702040810206709923664cbbd8102040819c2268d9b26de427ad09842c6890830c6611113020090830c81f426df423cba040fa11e5d0207d08f2e8101e5e21e5d0207d09b2e81f426df425c78f972b0202708bb381f426df423cb918454991810207d09b1e0d020130858d1210619020090830cfa136fa11e5ccc22227c84f7c84d1f710943ce998953312e6625ecc481021662214b020090830c9e125469d7ae5502068cc468da040ce113479426ccfa84a99408102040813c24a8d3af5caa0401210619d4254ca04081020409e125469d7ae55020090830cea12a6502040810204f092a34ebd72a8100484186750953281020408102784951a75eb9540802420c33a84a9974f44a9e8973d12f7a240810bd110a581004841864f092a34ebd72a80f0d1034078d883448418675095323c7cb95810048418640802420c320401210619020090830c81020401210618852c0809c22ece784951a75eb95408102040d1e88d1b1e3e5e06509b2708bb3ea12a648c22a4c8c0e86881a0402610b1a2420c320543440d020130858d121061902e1a20681009842c6890830c8178d10340804c2163448418640802420c3204012106190211a20681009842c6890830c42960408108d110b30d020130858d12106193c24a8d3af5caa0401210619020090830c81a0d10340804c21634484186346d02040802420c30b938102384853e7089a3ca13667d4254c9984444c0646881a0326c41a2420c320401210619020090830c810048418640802420c3207d09b7d0971e3e5cac08101384ccb868102027099971a2420c31184549918103e84b8f4081f426cba07d09b7d0971e0d00c2e20b8103e84b8f130858d1210618cc22227a84cba84a9f7109e710943ae1b89c17105c0e06881a0706c41a2420c31b842cfc081c2b10a978103384c91a708bb36e11f6e10b274371282e20b8140d10340a0d8834484186370859f81028562152f02067099234e11766dc23edc2164ea6e2545c41702a1a2068151b106890830c6e10b3f02054ac42a5e040ce132469c22ecdb847db842c9c0810204f092a34ebe04079b8879b5d097beb8b897971204084b88852c0802420c32784951a75f01e2e21e81004841863c5c43cdae84bdf0b810048418640802420c320408100484186214b020090830c9e125469d7c081020401210618d8a9781f426cfc22e7ae84bdf370859f8102e84bdf40817425efa0408100484186275f0203cac43cdae84bdf152f02040817425ef9b328102384853e7099234e11766dc23edc2164d72a51020090830c8058d1034034b88344841860b810203c3443c5c3408101e3621e2e34484186370859f8102040121061854bc0819c2648d3845d9b708fb708593810203c5c43cb85c080fc22e79b842cfc081f423cb9b847db842c9f909ef909a3ee212879020750953281020408102784951a75eb9540802420c33a84a990b81020408102784951a75eb9540802420c33a84a99370859f81020408102784951a75eb9540809c22ecfa84a993708fb70859381020090830c170203f08b9e6e10b3f020090830c6e11f6e10b27d4265d4254fb884f3884a1d33088b30849be1989c23120706c41b0204b090a71610d4a4e0230898b0928b0869523c131382e20b804c2162c24a2c22a35984444d0cc4a11890283620d81025848538b086a527011844c5849458434a91a0989417105c02610b16125161151acc22226a662548c48151b106c0812c2429c58435293808c2262c24a2c21a548d44c4a8b882e0130858b0928b08a8d6611113020408102166221668d3af8103e8479b5d097be81025848538b08a8b086a58089b106c0812c2429c584352c0809c22ece040810205d097be3c7cbc0819c2648d3845d98d81020404e117668d0c0813c246be5848538b086a527015845d1844c5849458434a918102040ba12f7c5cac0812c2429c584552962c454b8902040810212e221668d3af8103e8479b5d097be2e56040810205d097be668d0c0813c246be5848538b08aa5170205d097be2610b16125161151acc2222572a510200b08695802c22a2c21a960401610d4b020404e1176636040961214e2c21a949c046113161251610d2a46040161154b0204080bc23e4cb9581025848538b08aa517009842c58494584546b3088898100584352c0810058435293802c24a2c21a548c081005845528b802c24a2c22a35984444f909ef909a3ee2128790207509532802c22a2c21a960401610d4b02040ea12a6436040961214e2c21a949c046113161251610d2a46040161154b0204081d4254c8b9581025848538b08aa517009842c58494584546b3088898100584352c0810058435293802c24a2c21a548c081005845528b802c24a2c22a35984444f5099750953ee213ce2128750382e20b8100584352b70859f8100584352b708fb70859381417105c0802c21a95b842cfc0802c21a95b847db842c9c0a8b882e0401610d4adc2167e0401610d4adc23edc2164e0401610d4b0205d097be802c22a2c21a945c0817425efa00b08a8b086a56e10b3f0202708bb3802c22a2c21a95b847db842c9ae54a2040802c21a945c0802c21a95b842cfc0802c21a95b847db842c9c080dc2167e03708fb708593f213df21347dc4250f2040802c21a945c0802c21a95b842cfc0802c21a95b847db842c9c080dc2167e03708fb708593ea132ea12a7dc4279c4250e99844598424d89086090830502120021100210802102
  have hit : verify 39 72057594071482369 72057594071482385 8456851541925247861 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_05s8 {v : Nat → Bool} {b : Nat} (g : Valid 72057594071482369 v b) (f : Fits v 72057594071482625 8456851541925247845) : False := by
  let c := 0xc911382222244454888b9111f2223c4443c7cbc03488836040961214e2c21a955845c2954c888b9111f2223c4443c7cbc0810207909eb46cca0408e1214f9c2648d3845d9a308a93448890204081f425c78f978100584352ab08b852b0202708bb381f426df423cb9184549f909ef909a3e788911152222e4447c888f1110f1f2f00d2220d81025848538b086a5561170a57a22254444b88897911204081091110854b0202708bb39e125469d7ae55020407888878f97819426c9c22ecfa84a992308a93448890204081f425c78f978100584352ab08b852b02040811c2429d1b3810207d0971e3e9c2665d184549f5099750953ee213c74478222364442c8882e03c4443d02040802c21a942957888878b96444167e040810200b086a50a54bc0819c2648d3845d9b708f96444164e016444170203f08b9e2c8882cfc080f1110f2e6e11f2c8882c9f909ef909a3e78d9110b2220b81020408102784951a75eb954080f1110f17ea12a645911059f81020408102784951a75eb9540809c22ecfa84a993708f96444164e016444170203f08b9e2c8882cfc0809c2665db847cb2220b27d4265d4254fb884f1d330889b64c89c191113222a6445cc88f9911e3221e3e5cc1624081020408103c84f5a3664cd1a18102784bd1cb090a74aac22e14aa66445cc88f9911e3221e3e5e0408103c84f5a366502047090a7ce132469c22ecd184549a264481015845c2c0fa136fa11e5c560404e1176703e84dbe847972308a93f213df21347cf1132274644a8c8971912f3224081015845c2a58100c162052f3c24a8d3af5caa04080f1910f1f2f02040961214e955845c2f5095322bd1912a3225c644bcc89020404e1332e960404e117673c24a8d3af5caa04080f1910f1f2f03284d93845d9f5095324611526899120408103e84b8f1f2f02040961214e955845c29581020408e1214e8d9c08103e84b8f1f4e1332e8c22a4fa84cba84a9f7109e3a23c1911b322185c41701e3221e8102040812c2429d2852af1910f1730b882cfc08102040812c2429d2852a5e040ce132469c22ecdb847cc2e20b2700c2e20b8101f845cf185c4167e04078c887973708f985c4164fc84f7c84d1f3c6cc88617105c08102040813c24a8d3af5caa04078c8878bf50953230b882cfc08102040813c24a8d3af5caa0404e11767d4254c9b847cc2e20b2700c2e20b8101f845cf185c4167e0404e1332edc23e61710593ea132ea12a7dc4278e998444db26c4e0d8889b1153622e6c47cd88f1b10f1f2e5533622e6c47cd88f1b10f1f2f0204081e427ad1b328102384853e7099234e117668c22a4d13622a6c45cd88f9b1207d09b7d0971e3e5cac0809c22ece07d09b7d08f2e4611527e427be4268f9e226c454d88b9b11f3623c6c43c7cb95e8d8951b12e3625e6c481021362214b0202708bb39e125469d7ae550204078d8878f97819426c9c22ecfa84a992308a9344d88a9b1173623e6c481f426df425c78f972b02040811c2429d1b3810207d0971e3e9c2665d184549f5099750953ee213c74478362366c434b882e03c6c43d0153621578d8878b9a5c4167e04054d8854bc0819c2648d3845d9b708f9a5c4164e01a5c4170203f08b9e34b882cfc080f1b10f2e6e11f34b882c9f909ef909a3e78d9b10d2e20b81020408102784951a75eb954080f1b10f17ea12a646971059f81020408102784951a75eb9540809c22ecfa84a993708f9a5c4164e01a5c4170203f08b9e34b882cfc0809c2665db847cd2e20b27d4265d4254fb884f1d330889be1988c8b11956232bc47d988f3310f1f653890204081e427ad1b3281021662214f9c2648d9af08f932e56566242cc48d9890204081e427ad1b32810203ccc43c7cbe709913668d0c08102a6622a5cbe040819c2644d9cf097a3961214e2c22a95916232ac481017847c9c0fa136fa11e5c5cac08102040fa11e5ccd1a18103e847974b090a7161154be427be4268f9e322c465589d3312a6625ccc4bd9893b3120407998878fc0810b3110b35e11f268d3af5caa040d1988d1b4080bc23e4f284d99f5095322e56566242cc48d9890204080f3310f1f2e4e067089e509b32668d0c0810204f091af5caa040ca13667d4254ca5848538b08aa564588cab1204081f425c78fc08102042cc4429d1b35e11f265cac08102040810207d0971e3e5c9b34686040fa12e3d2c2429c584552f5099750953ee213c7488b138162262c45c588f8b11e1621e3e5e0408103c84f5a3665020422c4429f384c91a708bb381013845d9c0fa136fa11e5de427be4268f9e742c4a858970b12f1624e2c4810203c2c43c7cbc084588853845d9a34ebd72a810203c2c43c7cbc0ca1364e11767d4254ca0408103e84b8f236702040fa12e3c7d384ccbf5099750953ee213c744f84624a8c4851891a3133462648c4d91890202e8c42e7fc84f5a3664cd1a181020548c454b97c08102040f213d68d99339e12f472c2429e0408102040fa11e6cc99a3430207d08f2e961214fe427be4268f9e4a8c4851891a313346240ea12aca13664cd1a181020409e1235eb9540813c25e8fa84a994b090a781020668c4668d0c081f425c7a584853f5099750953ee213c75c4b138862711c48102040fa1363cf97670992708bb3468784e270bc4e1f89c3d12040e23888db40813c246bfe84d973e3c7cbc081020408174254f9b325cbe0670994f097a34e117672c2429e040812bd10f1f2f0204b1c446c93845d9c08102040f213d68d9933810217a21e3e9c2665e34e246bc48df891bd10f1f2f0207909eb4ce1324e117668d0c0811a7111af810235e2235f02046fc446be046f444702054f4454ba37a2235e78f978102040810207909eb46cc952e5f03384ca784bd1a708bb3961214f0207d08f2e8103e8479740810207d0971e3e5e0670992708bb346860404e1176703e84dbe847974b090a7f213df21347cf2040817cb117ae550202708bb3ea12a6502040be188bd72a81013845d9f5095328d3891af1237e246f443c7cbc0810205ef443cbd72ace1324e117668d0c0809c2665e0404e1332f020404e117668e0404e1332f3c246bd72a810204081a3d11a363c7cbc0ca1364e11767d4254ca584853c0809c2665e0404e1332f0204081f425c78f978103e84b8f2708bb34686040813c25e8d9c08103e84b8f1f4e1332f2c2429fa84cba84a9f7109e3a26960408103e8479b3e5d03886221e2789c5f12071544550207d08f36ba12a7cb97a74702040810207b54454b97a746f604081020408e1214e8d9b26de427ad2040fa11e5de427be4268f9e4081020408102384cd0a34ebd72a8103284d99f5095328103e84b8f75099750953ee213c74ac22e8c2262c24a548f0dc4e0b882f816270ac481020408102384859ae5e9d1bf08f172b020408102040da1347cd993346860407e1173d2c2429c584552b70859fe0589c2b12040810387a21e6cf9727099972b02040809c22ecd1a181013845d9cb090a7161154adc23edc2164e0406d7885cac0812c2429c584552962c454b88b9710b958102040810207909eb46cc99a3430204f097a3961214e2c22a945c081e427ad203cac43d0207909eb47e11e2e56040810204081e427ad1b32668d0c0813c25e8e5848538b08aa56e10b3f0202708bb3810206709923670207909eb44e1332e5604081013845d9a3430202708bb3961214e2c22a95b847db842c9c0802c22a960405cb885cac0812c2429c5845528b810200b092952f03e84b9f845cf370859f8102027099972b0204b090a7161154adc23edc2164fc84f7c84d1f3c8101b5e2172b0204b090a7161154a58b1152e22e5c42e56040810206509b32668d0c081d4254ca5848538b08aa517020750953280f2b10f4081d4254c9f8478b958102040819426cc99a3430207509532961214e2c22a95b842cfc081d4254ca040819426cc99c081d4264a9384ccb9581020404e117668d0c081d4254ca5848538b08aa56e11f6e10b270200b08aa5810172e2172b0204b090a7161154a2e040802c24a54bc0fa12e7e1173cdc2167e040809c2665cac0812c2429c584552b708fb708593ea132ea12a7dc4278e998444d851a320408102384859a74701956215653890204081a3311a3e6cca0408e1214f9c2648d9932ec8b1193620d959890b3123662408102068cc468f9b32810200b086952f9c2644d9a3430193620d810202f08f932e2c21a56584853a50b0204044d88342a581020408089b1068566950c08102040fa11e6cf972f8102384cd0cf097a54e8e0408102384cd0a74702040811c266853a381020408e133429d1c08102047099a14e8e040810204f092a34ebd74081b4268cbe84b9b3e3c7cbc08102040810207d08f367cb97a74636040961214e2c21a955845c2958102040961210a9d2c0810204b090854e960408102584842a74b02040812c242153a58102040813c246953af5d0206994468cbe84b9b3e3c7cbc0810206d09a3e6cca0408e1214f9c2648d3845d9a308a932302040812c2429d28581020408e133429d1c034b8836040810204081a1711a3e6cc99a3430200b08695961214e9428b8102040fa12e6cf8f40810200b086a50a55f8478bb70859f8102040802c21a942952f02067099234e11766dc23edc2164d98444df109e7109d51095110862881020409e12f4a9d1c08102040810204b090a77c78fa50a5784e240810206d09a3e6cca0408e1214f9c2648d9932f02040810206709923664cbbd8102040819c2268d9b26de427ad2040fa11e5de427be4268f9e408102040813c24a8d3af5caa040ca13667d4254ca040fa12e3dd4265d4254fb884f1d3308db30889308693085910941108609021200211002102
  have hit : verify 39 72057594071482369 72057594071482625 8456851541925247845 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_05s10 {v : Nat → Bool} {b : Nat} (g : Valid 72057594071482369 v b) (f : Fits v 72057594071613441 8456851541925247589) : False := by
  let c := 0x708c4e1589c2f1387e270f44fb889c011388224081038be22f4e960408e1334f0c24a8d0a0e0289c0d10301090026dc0113882240810205d0952f4e960408e1334f0c24a8d0a0e0289c0d1030109002fa1365cf8f1f2fc0b138362706441837896240e2088820703440c04240093c081c0d10302810c24604204825849d08b086a5561170a5784e270bc4e1f89c3d13ee2270044e208902040e2f88bd3a381025849c2c3091a5428380a2703440c0424009b70044e2089020408174254bd3a381025849c2c3091a5428380a2703440c042400be84d973e3c7cbf19c4e3289c6d138d2234810387e21f3d0200109002fa11e5db4268f9b32e23890388222081c0d10301090024f020703440c0a04309281081208e127439c2648d3845d9a308a93a00895011110222a0445c088f8111e0224081020408e1334e950a3fa136ba12f7c78f971408868110c0220c1b020408102040ba12f7cd993346860409e1235f2c2429c584352ab08b852a9811170223e0447808902040806011060d0a97e84dae84bdf1e3e5f3022640448102040d0088d12a75f03402234ba12f7cd9940810204030088306854a860409e1255f1c2429f384c91a708bb34611526b9550144a82888851150a22e1447c288f05120408102047099a74a851fd09b5d097be3c7cb8a144342886051060d8102040810205d097be6cc99a3430204f091af961214e2c21a955845c2954c288b8511f0a23c144810204030288306854bf426d7425ef8f1f2f9851320a240810206814468953af81a0511a5d097be6cca040810201814418342a5430204f092af8e1214f9c2648d3845d9a308a935caa81a25434444688a8d1171a23e344786890204234442960408128d112b34f08d1251a2403068832384cd3a5428fe84dae84bdf1e3e5c61621a34430688306ca3448468918d1331a2643448178d117c0d0688d2e84bdf3664cd1a18102040810341a2346cc9f334702e84fa7848d7cb090a71610d4aac22e14aa63445c688f8d11e1a2408030b1028d810204030688313a34230b10d1a21834418342a5fa136ba12f7c78f97cc68990d12e1a25e3449c689b0d1341a2344a9d7c0fa11ed0688d2e84bdf366518d1211a24a3441858868d10c1a20c1a152a1810204030688306854b02e84fa784957c7090a7ce132469c22ecd184549ae5418140810207d0971e7cda040810113220c1a152c68c4cd189923120688c4690207d0971ed1188d1f3664cd1a781020408102068ac468f9b32668d3c08102040810345e2347cd9933469e0408102040812bf112af6cc99a34f020408102068f4468d9933469e040810204f092a34ebd74081b4268cbe84b9b3e3c7cbc0810204f097a34e96040810207d0971e7cd860b0928d561170a56040810202664418342a54f02040810173220c1a152a7810204080f991060d0a953c0810204078c88306854a9e040810204f091a54ebd74081a6511a32fa12e6cf8f1f2f0204081b4268f9b32810204f097a54f9c2648d3845d9a308a93a212a821210210240a11022408c48518902040815231152e5e9e04044c88306cb093854b020408103c84f5a3664ce040815231152e5f1c2669e184951a1408851111a2060212004a81120562408102040a9588a972f4e960408e1334f0c24a8d0a054288a8d10301090025c08902f120408102054bc454b97a74b02047099a786125468502e1445c688180848013e04481f89020408102a7e22a5cbd3a58102384cd3c3092a34281f0a23e3440c0424009e02240f4485e892bd1277a25ef44b9e8953d1152e5e9d2c08102040f213d68d99338102054f4454b97c7099a786125468503c14478688180848011e3e5e0408102047099a7468504018588180848014081020408e1334e8d0a08068d103010900230089019121322408102040f213d68d9933810205464454b97c7099a7468501814430688180848010c1b0200109002810204f097a341020409e12f46180848012781020408102040f213d68d993346181408612302102412c24e84584352ab08b852a9811204e2408102040a9388a972f4e8e040961270b0c246950a04c28898d10301090025c08902f120408102054bc454b97a7470204b09385861234a8502e1445c688180848013e04481f89020408102a7e22a5cbd3a381025849c2c3091a54281f0a23e3440c0424009e02240f4485e891bd1277a25ef44b9e8953d1152e5e9d1c08102054f4454b97a78101e3220c1b2c24e161848d2a140f0511e1a206021200478f978102040812c24e152a1410331a20602120050204081025849c2a542820643440c042400bcda27bb447b0204081025849c2a54282040810201834418342a50c042400bc84f5a36650200109002810204f097a541020409e12f4a180848012781020408100c1a20c1a1528605021849408409047093a1ce132469c22ecd184549c08102043092a342820223440c042400a0400212005f426df423cba040021200503e84dbe847974080042400a07d09b3cbc43cba04081020408e127428d9b26d0200109002fa1365d0200109002fa136fa12e3c7cbc081f423cba040fa11e5d020010900281f426df423cb860d810207d08f2e4f020010812096127422c21a955845c29581000848014080042400a040c9f88c9b4080042400be84d8f1f2f02040fa11e6cca0408e127439c2648d3845d9c08102001090023e5e040ce132469c22ecfe84dbe847972308a93f213df21347dc4250f3a462548c4b91897a3127462408102584150a08088d10301090024b020408e13342820223440c042400a784951a75eb95220448118902040961270a960408e127670c24a8d0a04428888d1030109002ea12a65d2b12a5625cac4bd589020408004204810a581000848014f092a34ebd72a810204086125468504054688180848017509532e978952f12e5e25ebc481020400210240852c080042400a784951a75eb95408102043092a3428202e3440c042400ba84a9974fc4a9f8973f12f7e240810200108120429604002120053c24a8d3af5caa0408102184951a14101f1a2060212005d4254cba7a254f44b9e897bd1277a24af4485e8901e3220c0210240852c08102384cd0a080f0d10301090029e125469d7ae54f011207a240810205cf445cbd3a581023849d9c3092a34281e0a23c3440c042400ba84a991e3e5e04081020408004240091a75eb954080042400ba84a994081020408100084801234ebd72a81000848017509532e8c8951912e3225e6449cc89020408e13342820183440c04240091a75eb954081020408e127668d0a08060d1030109002ea12a64306c081d4254ca04081027848d7ae550200109002ea12a649e0408102040ca13664cd18605021848c0840904b093a11610d4aac22e14af4044ea08902040961270a960404e117670c24a8d0a0e8289d0d1030109002a808954112040812c24e152c0809c22ece184951a14150512a1a206021200570112e8224081025849c2a581013845d9c3092a34282e0a25c3440c042400af0225f0448102043092a3670205ef443c7d384ccba14178512f1a20602120050204f0c4428204e3440c042400a04084088842c0810203220c1a160404e1332f2c20a8504081085110858108d110c08060d1060d84688842860212004960408004204810c0810008409021810200108120431bd1217a24080f0b1028d021024084f1f2f02001090028e1214e117673c24a8d3af5cab24e26c9c4d1388d1b64bc4d9789a2f11a36c9f89b3f1347e2346d93d1367a268f4468d8f1f2f0200109002ce123ca1364e11767d4254c9184549a20448118902040961270a96040fa12e3d0c24a8d0a04428888d103010900281020408612546850405468818084801408102043092a3428202e3440c042400a0408102184951a14101f1a20602120050200109002fa136fa12e3c7cbc080042400a0400212005020408103e84b8f2342820183440c042400860d8102001090024f020010812096127422c21a955845c29581020408e1214e8d9c08103e84b8f1f4e1332f020408103e84b8f2746ce04081f425c78fa7099978101384ccbc0810207d08f2e5e9e0408101384ccb8c1b2c24e152c0810207d0971e3e5e047093a708bb38612546850408102047090a746ce04081f425c78fa7099974c68998d12040810201834418342a5430207d0971e8e1214e8d9ae3447c68903e84dbe84b8f1f4e1332e180848012308a93ea132ea12a7dc4279c4250ea0408103e8479b3e5d03886221e0589c1b1383220c1a152f11c4e2189c47138962702c4e0d89c191060d0acd2a1e2789c5f12071544550207d08f36ba12a7cb97c0810207064418342b3812c20b1c26686784bd2a7470204081f425c79f3681443110d02c4a0d894191060d0a9688e2510c4a238944b128162506c4a0c883068566950d13c4be889751120408142f10b9f3d0206944468cbe8479b3e5cbe040810283220c1a159c0961058e133433c25e953a3810206754466c9b40aa18886a162546c4a8c88306854b54712a862551c4aa58950b12a3625464418342b34a86a9e25f5445f02040815191060d0ace04b082c7099a19e12f4a9d1c0810205c64418342a581020408102e3220c1a152b34f743120408102e3220c1a159c0961058e1334e950a38102f5e2173f78b12f1625e6c4bcc883128d0b0204e2c40a36040810af10b9f430204080b9910b9f1836584842a581020422c40a350c08102040d0588146b46cca384859cf092a34ebe0408102047099a74a851c081020408e1334e950a38102040811c2669d2a1470204080b991060d0a9604081020405cc88306854acd3c2bc481020405cc8830685670258416384cd3a5428cb9f3d020408102047099a74a851b481020408e127428d9ed09a32fa11e6d7425ef972a5102040813c25e953a38102040f4c88306854b02040810207a64418342b34a8604081ed51152e5f02047099a19e12f4a9d1bd81020409e12f4a9d1c0810204f097a54e8e0408102584842a74b02040819991060d0a96040810204080b9910b9f18342a5430204f097a58e1214e8d9b26de427ad2040fa1363d03e84dbe847977909ef909a3ee21287902040813c25e953a381020409e12f4a9d1c081020408e1334e950a38102040bcc883128d0b02040961210a960408e133433c24a8d3af5caa0408102040961210a9d2b46d020408e1214e8f284d99f5095328103e84d9740fa136fa12e3dd4265d4254fb884f3884a1d2308aa30898109001081106611b66109
  have hit : verify 39 72057594071482369 72057594071613441 8456851541925247589 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_05s12 {v : Nat → Bool} {b : Nat} (g : Valid 72057594071482369 v b) (f : Fits v 72057594205700097 8456851541925116517) : False := by
  let c := 0x70dc4e0b882f87e270f44fb889038422108102043092a3420422081b40e108842040810c24a8d08108820fa1365cf8f70bc4e1589c0b138362706441836040813c25e8d3c08004220825849d08b086a50a55f8478bf0144e06881808480084401370859fe1389c2f138562702c4e0d89c191060de25890204f091af800424004220093c0e23888e001088010812096127422c21a942952fc67138ca271b44e3488d2070f443d0200108802e1e887976d09a3e6ccb88e240813c25e9600109001088024f020408004220082a5800422004204823849d0e7099234e11766dc23edc2164e86e2505c41740112842210a028940d10301088026e10b3f4271285e250ac4a058941b1283220c1b020511c4468604002110052c2429c584352852a5f3a226544481a5111a4080042200b4a22347cd994081020400211004152a1810008440147090a7ce132469c22ecdb847db842c9d4dc4a8b882ea022548442150512a1a2060211004dc2167ea4e254bc4a958950b12a362546441836040aa3888d0c080042200a5848538b086a50a54be7544caa8902a422108150d10301088026cca0408102001088020a950c080042200a384853e7099234e11766dc23edc2164ee6e25edc49db890216e221810008440142dc442152c06d088420363440c042200a784951a75ff3711e6e21e80da1108406c688180844013cdc43cdae84bdf5c5c4bcb893971252e2425c4430102e2108058d103010880284b88842a52c088817108161442c688180844014f092a34ebfe2e23c5c43c5811102e2102c28858d103010880278b8879b5d097be1770112e42210b828970d1030108802bc0897a11085e144bc68818084401409d0884204e3440c042200a0400211005021422108108d10301088024302040161151a42040802c22a3430108802961210a960407808878bc0790887a040810103220c1a14abc8443c5c84080f0510f1780f0d10f40810201834418342957868878b8602110053c24a8d3aff9f8901f4221080f8d10301088026df2f1202e844210171a2060211004dbe56240550884202a3440c0422009b4081f191060d81000844010b086a581000844014080042200a0206442100c1a2060211004306c081025849d090810204b093a10c0422008584352b60a54bc08102040161151a942908102040802c22a352850c042200be84d9f845cf5d097be6e10b3f72712f4e240810a7110a3810214e2210b3c246953af80f2710f40800422009e4e21e6d7425efae5e25ebc4810215e2214702001088029e1234a9d7c0797887a0400211004f2f10f36ba12f7d72b12f56240550884202a3440c04220093af80f2b10f40800422009e5621e6d7425efa0408102116221469d7c080f0b10f36ba12f7d020408109b110a34ebe04078d8879b5d097beb8c897991273224664484c88851a75f01e3221e81000844013c6443cdae84bdf0c1b0205d097be8102e84bdf40be388be0408de8879b5d097be4686040810237a21e6cf91c0ba13e9e1235f2c2429c584352852a5e040810204b090854a9d7c080042200ae84bdf40c9088420643440c042200a06974469034be23481a4f11a40812c242160690c4430200108802961210ad12a75f03e847b684d2e84bdf36650205d097be8102e84bdf40817425efa0408004220097c080042200ae84bdf054a860408102001088027c152c0ba13e9e1255f1c2429f384c91a708bb36e11f6e10b26b95408101b3220c1a16040810204081a1711a3e6cc99a34f020405cb885d29534b886171060d0a2e0408103e84b9b3e3d02040802c24a342957e11e2edc2167e040810200b0928d0a54bc0819c2648d3845d9b708fb708593a212a82121021100210240a1b022368442103712040812c24e152c0811c2669e184951a10211040d8511b1a2060212002110045811102e21080b89097120408102a2e22a5cbd3c0802c22a365849c2a5810204081e427ad1b326702040a8b88a972f8e1334f0c24a8d081088202c28858d1030109001088021701f422108102043092a3420422081e0223c8442103d12040812c24e152c0811c2669e184951a102110407a02e8442102040861254684084410405508842040810c24a8d081088208100084410408004220820206442102040811c2669d1a10211040306c08102784bd1a781000844104b093a11610d4a14abf08f1780f0510f40810200b086a50a55e0a21e2ef8d11e1a21e5c688a8d1204030688306c0812c2429c584352852af0d10f170c042400422009b842cfc04d08842040810c24695081088208098d10301090010880280ba11084081021848d2a102110410171a206021200211005015422108102043092a342042208202a3440c04240042200a0400211041000848008440140800422082001090010880280819108408102040815191152e5e9d1a1021104100c1a206021200211004306c080042200a0409e1235f0008480084401278102001088024700084400840904b093a11610d4a14a9781000844104002120021100502001088208004240042200bcda27bb447b02001088208004240042200bc84f5a366502001088028102784bd2c00212002110049e0408100084401054b000844008409047093a1ce132469c22ecdb847db842c9c0800422082001090010880281000844017d09b3cdc43cba0205c42102040861254684084410402c6881808480084401408004220820010900108802fa13678b887970b810204081023849d0a366c9b4080042200be84d97408102040811c24e851b364da0400211005f426cba04081020408e127428d9b26d0200108802fa1365d0207d09b2e8103e84d974081020408004220091b364da0400211005f426cb860d810207d09b2e4f020010812096127422c21a942952f0200108802fa136fa12e7e1173cdc2167e04002110050200108802810008440140810200108802183604096127422c21a942952f02040fa11e6cca0408e127439c2648d3845d9c081020401610d4a14a978103384c91a708bb3fa136fa11e5cdc23edc2164fc84f7c84d1f710943ce9b8953712e6e25edc49db890204002102408604002110052c242152c080042208200109001088029e125469d7ae5501b422108102043092a34204220820363440c04240042200ba84a99745c4a8b8971712f2e24e5c494b89097120010880108120430200b08a8d8004240042200a584842a58081710840811c26684084410402c68818084800844014f092a34ebd72a2c088817108405c4810204b093854b02047093b3861254684084410161442c688180848008440175095321703a7a21e81020401610d4a14abf08f1781d0d1030109001088028153d10f40810200b086a50a55f8478bc0a8688180848008440140b9e887a0408100584352852afc23c5e05c3440c04240042200a05ef443d02040802c24a342957e11e2f02f1a2060212002110050203f08f178004240042200a04002110050200108802800422004204810c0802c22a360010900108802961210a96040800422080f40810204080042208060d0a55f8478bc08101e1a21e2e18084800844014f092a34ebd72a8100084410407908842040810c24a8d081088203d0200108820810008441040810200108820183604096127422c21a942957e11e2f0203c1443c5e03c3443d02040802c21a942957868878b86021200211005d4254c9b842cfc08102047093a146ce0408100584352852a9c2665e0743440c04240042200a04081023849d0a36702040802c21a942954e1332f02a1a20602120021100502040811c24e851b381020401610d4a14aa7099978170d10301090010880281020408004220810a36702040802c24a342954e1332f02f1a20602120021100502027099978004240042200a04002110050200108802800422004204810c0802c22a360010900108802961210a960408004204810c081000840902181020010812043020400210240860408004204810c664484c8900084400840902118342952f02001088028e1214e117673c24a8d3af5cab24e26c9c4d1388d1b64bc4d9789a2f11a36c9589b2b134562346d02064644183604096127422c21a96040d8c88306c0812c24e84584352e82c4d0d89a191060d8102001088024f020010812096127422c21a95a360a54bc080042200b3848f284d93845d9f5095326e11f6e10b2701b422108102043092a34204220820363440c042400422008b022205c42101712040812c24e152c0811c2669e184951a1021104058510b1a2060212002110042e040021104100084800844014080042208200109001088028100084410400212002110050200108802810008440140800422082001090010880218360408004220093c08004204825849d08b086a50a54bc080042200be84dbe84b9f845cf370859f810008441040800422082040813c25e953c08004220823849d0a3670200108820810008441040810200108820183604096127422c21a942954e1332f020270999781020408e1214e8d9c0810200b086a50a55384ccb86021200211004dc23edc2164fa84cba84a9f7109e710943a66109
  have hit : verify 39 72057594071482369 72057594205700097 8456851541925116517 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_05s13 {v : Nat → Bool} {b : Nat} (g : Valid 72057594071482369 v b) (f : Fits v 72057594071482369 8456851541790898789) : False := by
  let c := 0x1c3312866254cc4b99897b31276624acc4859888590223284420c851191a20602110050b3110854b1b31216622164088ca110832144646881808440142cc442ce784951a75ff3311e6623ecc464088ca1108321446468818084401173e7990223284420c851191a2060211005f423cdae84bdf2e550204081025662255ecd1a780cab10ab29c480cab10ac0810207d097367c7978454fb3265d9162322c4655892b312040810207d097367c78fc08102784bd1b35e11f269cba52ac9b1193220c1a16884aa08484084400840902864088ca110840cc4859892b31276625ecc4b99895331152e5e9e04081017847c9972b0193220c161151b2c24e152c6cc49d9897b312e66254cc454b97a78102040f213d68d994081017847ca97ce132271c24ece184951a10211040c851191a206021200211005f3313666264cc481020405e11f2a5c9c0811c24e873844d1b364d9e6623ecc481020401610d4a14ac0810326623246cd784549973ff426c7990a2323440c04240042200a0328442102040861254684084410406468818084800844017d09b7d08f2ef213df21347dc4250f3a66254cc4b99897b31276624acc48598902040cd988cc9970211002102408604081017847c9972b0193220c161151b0191a2060212002110052c242152b20446508842066240810204064c88306852a5e384cd0810882064288c8d1030109001088029e125469d7ae5593313666268cc468db3662329c48101e6621e3f020401610d4a157847cac064688180848008440117271b3120409e12f4b00084800844012781020400211004152c00211002102411c24e873844d1e509b33ea12a64c81119422108198902040961270a960408e1334f0c24a8d0810882079988fb3120408100584352852b02040811c24e851b35e115265cffd09b7d0971e64288c8d103010900108802ea132ea12a7dc4279c4250eb8262705c417c1b1383220ce0589c2b1385e270fc4e1e89020400211040da0400211041f426cb9f1e3fc27120408103684d1f36650200108820ce13246cd7847c9f0144e06881808480084401172bc4b120408102e84a9f2e5f02040ce13226ce784bd1c0e0688180848008440127e2189c4712070844210381a2060211004cd1c0861230211002102412c24e845845529b086052610b1b4131282e20ba0d89419106502c4a158940112842210a028940d10301088022e568962510c4a2389028422108140d1030108802668d0c0a1088420503440c042200a5848538b08aa53610c0a4c21636a262545c41751b12a3220ca858952b12a022548442150512a1a20602110045cad52c4aa189547120548442102a1a2060211004cd1a18152110840a8688180844014b090a7161154a6c218149842c6dc4c4bc989393109022204c4204851091a2060211004963262424c443010262108048d103010880284988859cf092a34ebfe2623c4c47c988481110262102428848d10301088022e7cf12044409884090a2123440c042200be8479b5d097beb8b897971272e21604440b8840b0a2163440c04220092c65c484b8884b022205c42058510b1a2060211005097110b39e125469d7fc5c478b88f9710b022205c42058510b1a20602110045cf9e2c088817108161442c688180844017d08f36ba12f7c2ee3625e6c49cd8929b121362214b021362218100084401426c442ce784951a75ff1b11e3623e6c48081b108403468818084401173e7a0206c42100d1a2060211005f423cdae84bdf5c644bcc8939912532242644429633224264443010322108060d103010880284c88859cf092a34ebfe3223c6447cc88601110322103028860d10301088022e7cf1804440c8840c0a2183440c042200be8479b5d097be1970b12f1624e2c48108b110c080042200a116221668d3af810204081020642c4648d9932e7cf4080042200be8479b5d097beb95897ab12756240855888604002110050ab110b3469d7c080fab10f9e81000844017d08f36ba12f7d02e422108170d1030108802817a110840bc68818084401409d0884204e3440c042200a0400211005021422108108d10301088024302040810347a2346cc8f1f819c264bc23e4e384859a34ebe0400211005020408193d11923664e0400211004bc2267cf4081017847c990810202f08f930c042200be8479b5d097be2e5605f2c45f0207d08f36ba12f7d02f8622f8103e8479b5d097be817c7117c081f423cdae84bdf4080042200a05e8442102f1a2060211004be0408102067099132e7cf40819c226cbe8479b5d097be668d0c08103e8479b3e810207d08f367d02001088028102040819c2644cb9f3d02067089b2fa11e6cf99a381000844015d09f4f091af961214e2c22a94d84302930858d5caa040810204f097a5668d3c081020408102040fa12e6c9df1e3e942954c989020408103e84b9b3e3c7e040810204f097a34e942af08f95664cbc08102040d0b88d1f3664ce04080a9710a854b19712040810207d08f367cb97c080a9710a859e12f4acd1a75cb88a9710b1622e5c47cb88f171252e24081027848d7ae8102784bd1fd097364ef8f1f4a14aa65c45cb88f9711e2e24081020409e125469d7ae81033848d97d097367c78faa5c42c589297120408102040d0b88d1b327cb97c0ce1329e12f469d2855e11f2acc997170204081015362153ecc997810204081299112af668d3c054c885533224054c88560408103e84b9b3e3ca9910a9f664cb8c81020409e12f469d2c081017847c997161252a6c218149842c6d109541090810880108120504811102621080989093120408102a2622a5cbd3c0810202f08f932e565849c2a58102040a8988a972f4f02067099138e127670c24a8d081088202428848d1030109001088022c088817108405c484b892971272e25e5c4b8b895171152e5e9cb1622a5c48101e2e21e3f020408103c84f5a3664cd7847c9972b2c24e152c65c49cb8979712e2e2545c454b97a78102040f213d68d994081017847ca97ce132271c24ece184951a1021104058510b1a2060212002110042cd022206c42101b1204081020546c454b97a74b02047093b38612546840844101a1443468818084800844011804440c884203224264494c8939912f3225c644a8c88a972f4e960408102a3222a5cbd3c0819c2644e3849d9c3092a3420422080c0a2183440c042400422008640405884204081023849d9a342042208200c2c40c04240042200a02a8442102040811c24ecd1a102110410151a206021200211005020010882081000844104079088420408102384cd3a3420422080f1f810008441040810207909eb46cca04002110419c2648d9af08f9381017847c9c080f0d10f1f81020670992366bc23e4c30109001088022e56040f213d690008480084401408102040f213d68a972f810206709913673c25e8e040813c25e8c30109001088024f02001088028100084401408103384c89908102067099130c04220099a3810c2460422004204825849d08b08aa53610c0a4c216360408102067089a366c9b40810202f08a932e7fe84d8f40246881808480084401408004220820010900108802fa136fa11e5df171362e2645c481020405e11f2a5c9c0811c24e873844d1b364d9e2e23e5c48102040812c24e852852b02040c8b88c91b35e115265cffd09b1e2c28858d10301090010880280817108408102184951a1021104100b1a206021200211005f426df423cb85c081f426c7a001090010880281000844017d09b7d08f2e8102040819c2268d9b26d0204080a9910a932e7fe84d8f40306881808480084401408004220820010900108802fa136fa11e5c32040021100503e84dbe847974080042200a07d09b7d08f2e81017847c9c00212002110050200108802fa136fa11e5c5cac081f423cba040021100503e84dbe84797278102040fa11e5ccd1c00211002102412c24e845845529b086052610b1be427be4268fb884a1e744c4a898971312f2624e4c4810200108820430204080bc23e4cb95961210b0091a206021200211004960204c42102047099a102110410091a2060212002110053c24a8d3af5cab22626c4c4d0988d1b664c44c9890202f08f9580042400422008b938102001088024f02001081208e127439c2268f284d99f509532e8b8951712e2e25e5c49cb892971212e240810332e233265c084410212c588a971204078b8878fc0ccb88cd7847c9972b2c24214b0a2163440c04240042200929604440b884202e2408100b162052a5e384cd081088202c28858d1030109001088029e125469d7ae559171362e2685c468db32e2265c48101e2e21e3f020408004220812855e11f2b00b1a2060212002110045c9c65c48102784bd2c00212002110049e040810204078b8878f972a152c00211002102411c24e873844d1e509b33ea12a642fa362546c4b8d8979b1273624a6c484d890008440084090214b02001088208004240042200a784951a75eb95646c4d8d89a1b11a36810204002110045c9c0811c24e873844d1e509b33ea12a65d1912a3225c644bcc89399125322426448102066644664cb81088010812042960206442102047099a1021104100c1a2060212002110053c24a8d3af5cab23226c644d0c88d1b666444cc890202a6442a7e00109001088022e4e0408004220093c08004204823849d0e7089a3ca13667d4254c86742c4a858970b12f1624e2c48100084410400212002110048d3af5caa040d0588d1b40819c2268f284d99f509532e958952b12e5625eac49d5890200108820800424004220091a75eb954081a2b11a36810154e213479426ccfa84a994080bc23e4e001090010880281017847c9c00212002110050202f08f938004240042200a0405e11f2700084800844014080bc23e4e00109001088028102040021104078fc0811c242cd7847c9c081017847c9860212002110048d3af5caa0400211005020010880281017844cfc0021200211004d1b40810204002110048cf1f819c246bc23e4f284d99f5095322e56040817cb117ae550206509b33ea12a65020010880281000844014081020408173d10f1f2e4d9a381000844014f091af5caa0408100084401346d0204f097a3ca13667d4254c93c081d4254ca0400211005020408102040bde88bd72a3c7cb93819c2279426cc99a3810c2460422004204825849d08b08aa53610c0a4c216360204c4210204086125468408441040810202f08a932e7fe84dbe84b8f121442468818084800844011604440b884202e24081025849c2a58102384cd3c3092a3420422081e2e23e5c48102040812c24e852852b02040811c24e851b35e115265cffd09b7d0971e2c28858d10301090010880217020010882081f426df425c7a01a3440c04240042200a020644210204086125468408441040810202a6442a4cb9ffa136fa12e3c60510c1a20602120021100432040fa12e3d00084800844014081f425c7a0010900108802810207d0971e3f020408004220811b35e11f27020405e11f261808480084401172b02001088028103e84b8f400212002110049e040810204081f425c78f9726cd1c00211002102412c24e845845529b086052610b1bd4265d4254fb884f3884a1d09
  have hit : verify 39 72057594071482369 72057594071482369 8456851541790898789 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_05s11 {v : Nat → Bool} {b : Nat} (g : Valid 72057594071482369 v b) (f : Fits v 72057594071482369 8456851541925116517) : False := by
  by_cases a : v 27
  · apply Lit3_05s12 g
    change Fits v (72057594071482369 ||| (1 <<< 27)) 8456851541925116517
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 27 = i) ▸ a
  · apply Lit3_05s13 g
    change Fits v 72057594071482369 (8456851541925116517 &&& ((2^64-1) ^^^ (1 <<< 27)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 27 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_05s9 {v : Nat → Bool} {b : Nat} (g : Valid 72057594071482369 v b) (f : Fits v 72057594071482369 8456851541925247589) : False := by
  by_cases a : v 17
  · apply Lit3_05s10 g
    change Fits v (72057594071482369 ||| (1 <<< 17)) 8456851541925247589
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 17 = i) ▸ a
  · apply Lit3_05s11 g
    change Fits v 72057594071482369 (8456851541925247589 &&& ((2^64-1) ^^^ (1 <<< 17)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 17 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_05s7 {v : Nat → Bool} {b : Nat} (g : Valid 72057594071482369 v b) (f : Fits v 72057594071482369 8456851541925247845) : False := by
  by_cases a : v 8
  · apply Lit3_05s8 g
    change Fits v (72057594071482369 ||| (1 <<< 8)) 8456851541925247845
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 8 = i) ▸ a
  · apply Lit3_05s9 g
    change Fits v 72057594071482369 (8456851541925247845 &&& ((2^64-1) ^^^ (1 <<< 8)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 8 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_05s5 {v : Nat → Bool} {b : Nat} (g : Valid 72057594071482369 v b) (f : Fits v 72057594071482369 8456851541925247861) : False := by
  by_cases a : v 4
  · apply Lit3_05s6 g
    change Fits v (72057594071482369 ||| (1 <<< 4)) 8456851541925247861
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 4 = i) ▸ a
  · apply Lit3_05s7 g
    change Fits v 72057594071482369 (8456851541925247861 &&& ((2^64-1) ^^^ (1 <<< 4)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 4 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_05s3 {v : Nat → Bool} {b : Nat} (g : Valid 72057594071482369 v b) (f : Fits v 72057594071482369 8600966730001103733) : False := by
  by_cases a : v 57
  · apply Lit3_05s4 g
    change Fits v (72057594071482369 ||| (1 <<< 57)) 8600966730001103733
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 57 = i) ▸ a
  · apply Lit3_05s5 g
    change Fits v 72057594071482369 (8600966730001103733 &&& ((2^64-1) ^^^ (1 <<< 57)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 57 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_05 {v : Nat → Bool} {b : Nat} (g : Valid 72057594071482369 v b) (f : Fits v 72057594071482369 8600966730017880949) : False := by
  by_cases a : v 24
  · apply Lit3_05s2 g
    change Fits v (72057594071482369 ||| (1 <<< 24)) 8600966730017880949
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 24 = i) ▸ a
  · apply Lit3_05s3 g
    change Fits v 72057594071482369 (8600966730017880949 &&& ((2^64-1) ^^^ (1 <<< 24)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 24 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
end Cert26.L3
namespace Cert26.L3
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_06s2 {v : Nat → Bool} {b : Nat} (g : Valid 72057611217797121 v b) (f : Fits v 72057615512764417 8600966747164195701) : False := by
  let c := 0x10204081c23108952e7e0408102040810158444bbe5cbd3a52b0204081020403610c12f972f4e960403610c122c24a5468581020719c466548c081020404e13322f8f1f81020403610c0a344b708f8b37c2f120408103e84d973e3d01384cd38444d9f810200b0928d0b01384cd3846c8af08f952e4e040810204ac444a9d7ae7d02040810183220c1a2459b61788c2b118462112a5cfb02c4605892b11276225ec44b988901846211810203f08d9e3eac2225df2e5e9d295605892b11276225ec44b98890183220c810204080c2f10b9e3e6c59b086097cb97a74b0183220c810204080ac2225cf9b166c2182458494a8d0ac27118462309c4cd888cca916d888fb111e62240cd888ce0408100584946852a9c26645f1e3ec171182624060c88320404e133226c218146896e11f166d85e23ec447988902068c4468da0408102040806c218246854a9d7fd09b2e7c7a037085a7099a70889b3ec2b120408102040809c2666df2e5e9d2c0806c218245849468580ac20a9c2669c236457847ca9726620408103a462112a5cfc08102040eae88b97a74a560408103aba22e5e9d2c0806c2182458494a8d0b02040eb388cca918103a7a21e3f02040806c218146896e11f166fa5e240e9e887a027099a70889b3f02040161251a16027099a708d915e11f2a5c9c0810202f08f952e4e04081017847ca972702040802c24a54685810203708f8b37020404e111367e0404e11b22bc23e54b9368da04081017847ca97270204080bc23e54b9381020405e11f2a5c9c081020270889b2e4e04080ac2225cac0806c21824584546854a9d7fd09b2e8102040809c2365ca9127020406e10b266e0405e11526fc2365cffd09b7d0971e7dc4230ea04081039462112a5cfc08102040810202b088977cb97a74a560408102040806c21825f2e5e9d2c0806c2182458494a8d0b02040e7388cca918102040809c26645f1e3f02040806c218146896e11f166f95e240810207d09b2e7c7a027099a70889b3f02040161251a16027099a708d915e11f2a5c9c08102040f6588953af5cfa040810207a644183448b37eaf13d5627a8c42254b9ff4589e8b13d9627b3c4f6f89edd1207a8c423020407e11b3c7d58444bbe5cbd3a52be8b13d9627b3c4f6f89edd1207a64419020408101f845cf1f362cd84304be5cbd3a581e99106408102040561112e7cd8b3610c122c24a54685f5389ea313d4e27b9c466548fadc4f5f89ebd1207b9c46702040802c24a342954e13322f8f1ff4b89e931207a6441902027099913610c0a344b708f8b37eaf13d7e27af448103dd22346d0204081020403610c12342a54ebfe84d973e3d01b842d384cd38444d9ff55890204081020404e13336f972f4e960403610c122c24a342c0561054e1334e11b22bc23e54b937bc4275c4230e604081017847ca972702040802c24a54685810203708f8b37020404e111367e0404e11b22bc23e54b937b0204080bc23e54b938102040161252a342c08101b847c59b81020270889b3f0202708d915e11f2a5c9b6f213d690207d09b2e81f426df425c7bc84f7c84d1f7109d7109cf108c3c8a1328a12a8a123821288212102110021080210402102
  have hit : verify 39 72057611217797121 72057615512764417 8600966747164195701 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_06s4 {v : Nat → Bool} {b : Nat} (g : Valid 72057611217797121 v b) (f : Fits v 72057611217797125 8600966742869228405) : False := by
  let c := 0x10204081c23108952e7e040810158444ba52b020403610c12960403610c122c24a5468581020719c466548c081020404e13322f8f1f81020403610c0a344b708f8b37c2f120408103e84d973e3d01384cd38444d9f810200b0928d0b01384cd3846c8af08f952e4e0408102040a2188852a75eb9f408102040a0c8830689166e85e250ac4a118844a973f40b12816240a11884604080fc23c6cfab088974a56816240a0c8832040810203f08b9e3e6c59b086094b0283220c810204080ac2225cf9b166c2182458494a8d0b427128462509c4ce888cca91a1b8943f1287a240ce888ce0408100584946852a9c26645f1e3f41712826240a0c8832040161154a6c218146896e11f166e85e250fc4a1e890206944468da040810204b090854a9d7fd09b2e7c7a037085a7099a70889b3f42b12040809c2666d2c0806c218245849468580ac20a9c2669c236457847ca9726a2040810204085888852a75eb9f40810204060c8830689166d85e230ac46118844a973ec0b11816240611884604080fc23c6cfab088974a5581624060c88320408102030bc42e78f9b166c218252c060c8832040810202b088973e6c59b08609161252a342b09c461188c27133622332a45b6223ec4479889033622338102040161251a14aa7099917c78fb05c4609890183220c81005845529b086051a25b847c59b61788fb111e6224081a3111a368102040810b1110854a9d7fd09b2e7c7a037085a7099a70889b3ec2b12040809c2666d2c0806c218245849468580ac20a9c2669c236457847ca9727431114188102040e918844a973f0204080ac2225d295810201b086094b0201b08609161252a342c08103ace2332a46040e9e8878fc0810201b086051a25b847c59be978903a7a21e809c2669c2226cfc0810058494685809c2669c236457847ca97270204080bc23e54b9381020405e11f2a5c9c0810200b092951a1604080dc23e2cdc0810138444d9f81013846c8af08f952e4da3681020405e11f2a5c9c0810202f08f952e4e04081017847ca972702040810138444d972686040161151b2c242152a75ff426cba040810202708d972a449c08101b842c99b8101784549bf08d973ff426df425c79f710947108c3a8102040e518844a973f0204080ac2225d295810201b086094b0201b08609161252a342c081039ce2332a460408102027099917c78fc0810201b086051a25b847c59be57890204081f426cb9f1e809c2669c2226cfc0810058494685809c2669c236457847ca972702040810207b0c442953af5cfa040810207a644183448b37eaf13d5627a8c42254b9ff4589e8b1207a8c423020407e11e367d58444ba52be8b1207a64419020408101f845cf1f362cd84304a581e99106408102040561112e7cd8b3610c122c24a54685f5389ea313d4e27b9c466548fadc4f5f89ebd1207b9c46702040802c24a342954e13322f8f1ff4b89e931207a644190200b08aa53610c0a344b708f8b37eaf13d7e27af448103dd22346d020408102584842a54ebfe84d973e3d01b842d384cd38444d9ff5589020404e13336960403610c122c24a342c0561054e1334e11b22bc23e54b937bc4275c4251c4230e604081017847ca972702040802c24a54685810203708f8b37020404e111367e0404e11b22bc23e54b937b0204080bc23e54b938102040161252a342c08101b847c59b81020270889b3f0202708d915e11f2a5c9b6f213d690207d09b2e81f426df425c7bc84f7c84d1f7109d7109cf10947108c3c8a1328a12a8a1230a106021100210802104
  have hit : verify 39 72057611217797121 72057611217797125 8600966742869228405 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_06s7 {v : Nat → Bool} {b : Nat} (g : Valid 72057611217797121 v b) (f : Fits v 72057611217797393 8600966742869228401) : False := by
  let c := 0x42
  have hit : verify 39 72057611217797121 72057611217797393 8600966742869228401 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_06s9 {v : Nat → Bool} {b : Nat} (g : Valid 72057611217797121 v b) (f : Fits v 72057611217862913 8600966742869228385) : False := by
  let c := 0x42
  have hit : verify 39 72057611217797121 72057611217862913 8600966742869228385 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_06s11 {v : Nat → Bool} {b : Nat} (g : Valid 72057611217797121 v b) (f : Fits v 72058710729425153 8600966742869162849) : False := by
  let c := 0x4081020448c42254b9f8111b106c088d8836040561112e2c21a94a85810206714466548c0ce288ce0408100584352852a9c26644dc4bc48102040fa1365cf8f404e1334e111367e040802c21a942c04e1334e11b22bc23e54b9381020404e111365c9c0c8d8836040810200b086a5364c8c080bc2267d58444b950b02040819a3108952e7e0666c41b0333620d810158444b8b086a52a16040810200b086a50a548c080dc2167d38444dc080bc23e553846d38444b93670204080ac2225ca8581020404e111365c9c0d0d8836040810200b086a5364c8c080bc2267d58444b950ad20408102040961210a953af5d020407e11b2e7fe84b8f6d09a3eca1336cca040810158444b950b0204080ac2225ca85810138444dc04e11b4e1112e4d9c0810202f08f952e4e040810138444d9727020408100d2e20b3e6c98d810158444b8b086950a96384cd0c08102040fa1363cf972f810200b086950b3c25e96384ce384853c509923e213ce213ae2139a212a221182210c22109
  have hit : verify 39 72057611217797121 72058710729425153 8600966742869162849 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_06s13 {v : Nat → Bool} {b : Nat} (g : Valid 72057611217797121 v b) (f : Fits v 72057611234574593 8600965643357535073) : False := by
  let c := 0x10204081123108952e7e0446c41b0223620d810158444b8b086a52a16040819c511995230338a23381020401610d4a14aa7099913712f120408103e84d973e3d01384cd38444d9f810200b086a50b01384cd3846c8af08f952e4e0408102a462112a5cfc0a8d88360546c41b0202b088971610d4a542c081033aa2332a460675446702040802c21a942954e133226ea5e240810206954468d9f1e809c2669c2226cfc0810058435285809c2669c236457847ca972702040802c21a94a8581020270999137020404e111367e0404e11b22bc23e54b938102040561112e542c08101384cc89b81020270889b3f0202708d915e11f2a5c9c0810273620d0a56040809c26644dc0810138444d9f81013846c8af08f952e4e040810138444d972702040810a3108952e7e040809c26644dc0809c26646027099a70889b2e4d0c0810204034b882cf9b2636040561112e2c21a56584842a54ebe04081017847ca97270204080bc23e54b9381020401610d4a542c08101384cc89b81020270889b3f0202708d915e11f2a5c9b46d0204081013846cb95224e04080dc2164cdc080bc22a4df846cb9ffa1363d7425ef972a81020404e111365c9c0c8d8836040810200b086a5364c8c080bc2267d58444b950b02040819a3108952e7e0666c41b0333620d810158444b8b086a52a16040810200b086a50a548c080dc2167d38444dc080bc23e553846d38444b93670204080ac2225ca8581020404e111365c9c0d0d8836040810200b086a5364c8c080bc2267d58444b950ad20408102040961210a953af5d020407e11b2e7fe84b8f6d09a3eca1336d14254ca040810158444b950b0204080ac2225ca85810138444dc04e11b4e1112e4d9c0810202f08f952e4e040810138444d9727020408100d2e20b3e6c98d810158444b8b086950a96384cd0c08102040fa1363cf972f810200b086950b3c25e96384ce384853c50994509523e213ce213ae21392210c22109
  have hit : verify 39 72057611217797121 72057611234574593 8600965643357535073 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_06s14 {v : Nat → Bool} {b : Nat} (g : Valid 72057611217797121 v b) (f : Fits v 72057611217797377 8600965643340757857) : False := by
  let c := 0x1111122322446c4885892c5122862219e2897c512e8a271144e6289ec511eb981f426df423dc4272e9f2e5f143110a74b12b122462449c4ce288ce0445c4170204081c4272e9f1e6e10b3e9c2666c991897890204081c4272e9f1e81117105bf08f1b3f0338a23381117105a70999b5e11f26ac2225c58494a851a322262446c4885892c5122862219e2897c512e8a24081ec511eb981f423dc4272e9f2e5f143110a74b12b12246240ce288ce040810207109cba7c78fa70999b264604080fc23678fc081c4274e57847c9ab08897161252a146c45c489b8913f1227a24081ec511eb981f425dc4272e9f1e897890224621181020450c4429d2ab088852afc23c5cfc0ce288ce04081020450c4429d2852a9c2665e04081020450c4429d2852a9c2669c22e45b847c99b2610d16442182622224464488d8910b120450c4430205d1445cbe2862214e960408101384ccd93230202f08f93561112e2c24a5428d191131223624081022862214e96040561112e2c24a5428d88b89020407e11e2e7e0404e11722dc23e4cd930868b2210c13111122322446c4810207d0971e4b0202b08897161252a1468c8102040161252a146c08101b847c99b2610d164421827c84f7c84d1f7109d7109cbce2a89cd513daa23d7351112a322546c4a858902a86221817d5117cb090a781036aa2363de427be4268f92d4ac4a9189033aa2338103c84d1f270999b264604081e4268f8fc081e4268f97847c9ab08897161252a1468ca898951b12040812c2429d2c080ac2225c58494a851b5171204080fc23c5cfc0809c22e45b847c99b2610d1702040802c24a5428d810203708f93364c21a2fc84f7c84d1f1108609e213979c11138322706c4e0589c5d138be24081020370859f364e584853af81038d22346d020407e117367fe84d8f5d097be4bc2b13846240e3388ce040ba12f7c9c2666c991810205d097be3f0205d097be5e11f26ac2225c58494a851a338ba2717c4e2789c4b13886221810204080dc23e4cd8b2b009842c584546cb090854a9d7f04c4e0d8902040fa1363c96040561112e2c24a5428de0b89020407e1173c7e0404e11722dc23e4cd930868bba12f7c4421827922272644e4d89c8b139ba2737c481020406e10b3e6c9cb090a75f02073a4468da04080fc22e6cffd09b1eba12f7c979562728c481ce7119c0817425ef9384ccd932302040ba12f7c7e040ba12f7cbc23e4d58444b8b092950a34673744e6f89ccf139962730c443020408101b847c99b16560130858b08a8d961210a953afe4989c9b1204081f426c792c080ac2225c58494a851bc971204080fc22e78fc0809c22e45b847c99b2610d177425ef8884304fa444f4c89e9b13d1627b744f6f8902040f4b882cd9f810207af443c7cbc0f4b882e0404e1112edc2167cd93961214ebfef627bb44f7488d1b7af44810207a8c4224cbc080dc2164df845cd9ffa1363d7425ef92faac4f5189ea713dce2338103d9e2275f0207d09b1eba12f7c9c2666c991f57890207b3c44ebe0407e11b3d7425ef8fc081ecf113af8101384ccddd097be5e11f26ac2225c58494a851a33dba27b7c4f6789ecb13d86221f4589e9313d2e240810158444b9f81013845c8b708f93362cac081020404e111367cb932610b161151b2c242152a75fe9313d3627a2c48103dd22346d020407e11b2e7fe84d8f2581020404e133364c8c080bc23e4d58444b8b092950a37d2e27adc48102040f7488d1b152f03e84d9f845cf1f8101384ccbc04e1334e11722dc23e4cd930868bba12f7c4421825eb9b888971912e3625c2c481edd11ec0dae88dbc84f5a2581020404e133364c8c080bc23e4d58444b8b092950a3465c4c4b8d8902040f213d6896040561112e2c24a5428db8b89020407e11e2e7e0404e11722dc23e4cd930868b2210c1379112f3225e6c4bc5897cb12f862214b02040809c2666c99181017847c9ab08897161252a1468cbc98979b12040be188852c080ac2225c58494a851b7971204080fc23c5cfc0809c22e45b847c99b2610d16442182672224e6449cd8938b1275624e8c4819cf119c080dc2167d384ccd9323020407e11e367e0404e13336bc23e4d58444b950a3464e4c49cd8938b120408101384ccd93230202f08f93561112e5428d9cb89020407e11e2e7e0404e11722dc23e4cd930868b2210c132911253224a6c41a3204a6c41b020406e11f266c9843459108609848890991213620d190931213620d84b89020407e11e2e7e0404e11722dc23e4cd930868b2210c128601a4441b0202b088971610d2a60b120408101384ccd93230202f08f93561112e5604081020370859f364dec081020406e10b3e6c9b6f213d682c22a34640810203708f93362e040561112f0202b08897810202b088973f0202708b916e11f266c5958103c84f5a130858b08a8d2210c132c242152a75f0201108609fa136fa11ef213df2134ba12f7dc4272f1740810200b086a52a16040809c26644dc08101122211367e0404e11b22bc23e54b93810204080899108974a14ac08101384cc89b8102022644226cfc0809c236457847ca9727020408089b108952e7e040809c26644dc0809c26646027099a70889b2e4e0408100b1620b3e6c9c081020406e10b3e6c9a1810204080dc2167cd935f2c2429d2c081020270999b26460405e11f26ac2225c58494a851a3204081017847ca97270204080bc22a7cb93810204b090a74b0202b08897161252a146c0810202f08f952e4e04080fc23c5cfc0809c22e45b847c99b2610d164421827a84fb884f3884e6a84b9d2ae0889c19138362702c4e3289c67120404e1112f013845d38444d9367038d22348103e84b8f6d09a3eca1336c978562708c48102040da1347cd8dc0ca1364e11b664c8c08103284cdb1f81013846d9af08f93561112e2c24a5428d19c65138ce2408102040161251a14a918100984345a70889b81009842c6a708da70889726cf8da271a446902040802c24a5428d810203708f93364c21a2f684d1f65099b62210c13c91139322726c4e4589ce5139ce240809c2225e02708ba70889b26ce073a44690207d0971eda1347d94266d92f2ac4e51890204081b4268f9b1b819426c9c236cc9918102065099b63f0202708db35e11f26ac2225c58494a851a339ca2739c48102040802c24a3429523020130868b4e11137020130858d4e11b4e1112e4d9f3b44e7488d2040810058494a851b020406e11f266c984345ed09a3eca1336c4421827d2227a644f4d89e8b13dca27b9c481ea3108c081020408102584853af5cf8f1f4e1112f020370859f4e1174e111364d9fbb44f7488d20408102584853af5d020407e117367fe84b8f6d09a3eca1336c97d5627a8c4f5389ee51207ba44690207d0971eda1347cd8dc081ebf10f9eca1364e11b664c8fabc481ee7119c081b4268fb284cdb1f8103d2e20b3703284d93846d9af08f93561112e2c24a5428d19ee513dce27a9c4f5189eab12040f4b882d2c02610b161251a14a91810204081020408100584552a75eb9f1e3e146c06e11f2610d169c2226e07a5c41702040161252a149842c6a708da70889726cfdda27ba4469e9313d362408103e84b8f25810158444b8b092950a37d2e2408101f845cf1f81013845c8b708f93364c21a2f684d1f65099b62210c12f5ce4444d88890204080ac2225ca85f213d68db322240809c2226e02708da708897279426ccf23226c64481020405e11f2a5c9f909eb46d999120404e11137013846d38444b93ca1366791b1363624081020270889b2e4fc84f5a36ccd89020270889b809c2369c2225c9e509b33810207909eb46d020404458844d93ca136670206509b33810207909eb46d020404e111364f284d99a18103284d99c0819426cce04081e427ad1b40810138444d93ca13666b97cb090a74b0206509b338103c84f5a40810207909eb46c6e06509b2708db3264604080fc23c6cfc0809c236cd7847c9ab08897161252a1468c810207909eb46d020404e1112e4f284d99c08103c84f5a36810202708897279426cce040ca1366702040ca13666860408103284d99ae5f2c2429d2c0810202708db326460405e11f26ac2225c58494a851b02040f213d68da040809c2225c9e509b338103c84f5a408103c84f5a1e810202b088852afc23c5cfc08103c84f5a36809c22e9c222cdb847c99b2610d164421826040810200b092950a34640804c21a2c884304c08102040161252a1468c81009843459108609810138444bc0809c2225e0404e1112f020404e11136960404e1112e2c24a5428d19020270889b809c2369c2225c88430493670201108609fa12efa11eca1336de427be4268fb884e5e40810202b088972a1604081017847ca972702040809c2226cb93810204b090a74b0202b08897161252a1468c8102040161252a146c08101b847c99b2610d164421827a84fb884f3884e7284db284cdd45095328c88999112040810207109d390a548c0805911059f4e111370202f08f954e11b4e1112e4d9c24449488840b10d2220d8102040805911059f364c8c080bc2267d58444b8b086950a96384cd0ce444bc88971112040f4888f5cc0fa11ee213974f972f9488900d2220d810158444b8b086950b3c25e96384ce384853c6644ccc890204081299112852a4604030b882cfa70889b81017847caa708da70889726ce13224a64430588a991113222664480617105c0810207109cba7c78c2e20b3e6c99181020185c4166c9c080fc23c6d7844cfab088972a152c7099a19cc8979912e3224081e9911eb981f423dc4272e9f2e5f29910c16240810204030b882cf9b26460405e1133eac2225ca859e12f4b1c2671c2429e3362666c48101536215230201a5c4167d38444dc080a9b10a9f4e11b4e1112e4d9c26c494d8896384cd0ce6c494d8896f3625c6c48103d3623d7303e847b884e5d3e5d29b112af8e1338e1214f18b12116221cc589020222c4225e02708ba22c4226c9c22c442ce71625e2c4b85890207a2c47ae607d08f7109cba7cb97c7099c22c4429e58e2672c4812a3108c08102040e213974f8f1f4e1112f020370859f4e1174e111364d9c081020370859f364e0408101b842cf9b270207d09b2e81f426df425c79f3a81020406e10b3e6c9c08103d2e20b367e07a8c42303d2e20b810138444bb70859f364def109d398e133430204081f425c79f3a810204080dc2167cd937bc4274e6784be384ce384853a5810ab110c0810202a5c4167cd9385588859c08102040e213974f972f8e13385588853c0810207d0971e7cea07a8c47bc4274e6040810207109cba7cb97c7099c28c4429e0429c443020408103884e5d3e5cbe14e2214f02042dc4429e0425c443020408103884e5d3e5cbe12e2214e2e04085f88853c0810bd110a781020408e1214ef5cc0fa12ee213974f8f370859f370207109d398e1278e1214e11b664c8c081c4274e6047099c2bc4429e04085f88853c0810bd110a781020408e1214ef5cc0fa12ee213974f8f40810b7110a78103884e9cc08e13384b888538b7e11e367e04085388853c0810b7110a781097110c08102040e213974f972f84b888538b37023849e384853846d9af08f93561112e2c24a5428d1919313326240809c2364602708da70889726ce12624a4c42458902040810204081c4272e9f1e3e6c99181017844cfab088972a152c7099a18cd8999b120404e11b23013846d38444b936709b125362258e133430211622181020222c4225c9c22c442ce58e2672c4810138444dc04e11b4e1112e4d9c0810207d0971e7cea04081020404e111367cb937bc4274e6384cd0a58102156221670207109d398102040810207109cba42f8f1f3702384853846d99323020407e11b3c7e0404e11b66bc23e4d58444b8b092950a3632e2665c4810204094b8894295230202f08f954e1112e4d9c25c494b8858b120404cb884c8c0809971099f561112e542a58e133430336e233810204081c4274e4a854b1c266860408e1334302047099a181020408e13342f5cc0fa12ee213974f8f40811c26686040811c266848c08102384cd0a5561110a55f8478b9f81013845c8c0809c22e460404e117230207109d39810207109d392f0207109d394e11722542a54302384853845d384459b708f93364c21a2e040810207109cba7cb97c0810202b088972a16784bd2c094d88960408103884e5d3e5d29b112af810204081c4272e9f2e5f0202b08897810158444bc080ac2225e040810158444bbd7303e847b884e5d3e5cbcac081c4274e6784bc584552851b020408103884e5d3e5cbe040810158444b950b3c25e960409e12f4b0204081c4272e9f1e810202b088852afc23c5cfc081020409e12f4a14a9781020409e12f4a14aa708b916e11f266c984345c7099c7090a72210c1302040809c2225c9b381020401610d2a152c7099a18102784bd2c7099c7090a781020404e1112e4d9c08102040561112e542a58e133430204f097a58e1338e1214f02040809c2225c9b38129b112c7099a181025362255f1c2671c2429e04084588859c08e13384588853c081020270889b26ce040f213d691c2668604f097c7099c7090a74b02042ac4429e04085188853c08101b842cf9b811c2429c236cc991810203f08f1b3f0202708db35e11f26ac2225c58494a851a320408e1334302047099a18102047099a14b0202b08897161252a146c0811c2668604080fc23c5cfc0809c222cdb847c99b2610d1702040802c22a9428d810203708f93364c21a2e384ce38485391086098103e84b8f408e1338e1214f0207d0971e811c2671c2429e040fa12e3d02384ce384853c081f425c7a0408e1334302384ce384853a581020404e11b664c8c080bc23e4d58444b8b092950a34640810200b092950a3604080dc23e4cd930868b8100984345c7099c7090a72210c13e427be4268fb884eb884e5e450994509523
  have hit : verify 39 72057611217797121 72057611217797377 8600965643340757857 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_06s12 {v : Nat → Bool} {b : Nat} (g : Valid 72057611217797121 v b) (f : Fits v 72057611217797377 8600965643357535073) : False := by
  by_cases a : v 24
  · apply Lit3_06s13 g
    change Fits v (72057611217797377 ||| (1 <<< 24)) 8600965643357535073
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 24 = i) ▸ a
  · apply Lit3_06s14 g
    change Fits v 72057611217797377 (8600965643357535073 &&& ((2^64-1) ^^^ (1 <<< 24)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 24 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_06s10 {v : Nat → Bool} {b : Nat} (g : Valid 72057611217797121 v b) (f : Fits v 72057611217797377 8600966742869162849) : False := by
  by_cases a : v 40
  · apply Lit3_06s11 g
    change Fits v (72057611217797377 ||| (1 <<< 40)) 8600966742869162849
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 40 = i) ▸ a
  · apply Lit3_06s12 g
    change Fits v 72057611217797377 (8600966742869162849 &&& ((2^64-1) ^^^ (1 <<< 40)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 40 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_06s8 {v : Nat → Bool} {b : Nat} (g : Valid 72057611217797121 v b) (f : Fits v 72057611217797377 8600966742869228385) : False := by
  by_cases a : v 16
  · apply Lit3_06s9 g
    change Fits v (72057611217797377 ||| (1 <<< 16)) 8600966742869228385
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 16 = i) ▸ a
  · apply Lit3_06s10 g
    change Fits v 72057611217797377 (8600966742869228385 &&& ((2^64-1) ^^^ (1 <<< 16)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 16 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_06s6 {v : Nat → Bool} {b : Nat} (g : Valid 72057611217797121 v b) (f : Fits v 72057611217797377 8600966742869228401) : False := by
  by_cases a : v 4
  · apply Lit3_06s7 g
    change Fits v (72057611217797377 ||| (1 <<< 4)) 8600966742869228401
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 4 = i) ▸ a
  · apply Lit3_06s8 g
    change Fits v 72057611217797377 (8600966742869228401 &&& ((2^64-1) ^^^ (1 <<< 4)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 4 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_06s17 {v : Nat → Bool} {b : Nat} (g : Valid 72057611217797121 v b) (f : Fits v 72057611217862673 8600966742869228145) : False := by
  let c := 0x42
  have hit : verify 39 72057611217797121 72057611217862673 8600966742869228145 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_06s19 {v : Nat → Bool} {b : Nat} (g : Valid 72057611217797121 v b) (f : Fits v 72057611217797169 8600966742869162609) : False := by
  let c := 0x442c488d891131222e244dc489f8912f10bc4f448103e84d9740a2288a226221874f9f845cf1f81123108c0a2288a22622187503884ea88a2288988861cb708f93362c48d96289143110cf144be28974512040d2288d1b408101f845cd9ffa1363d03884e688a2288988861d3e5cbe2862214e2c21a962562448c4893899c5119c081020408988861d3e3c7e0444c412dc23e2d384ccd932312f12040810226221874f8f40811131048b7e11e367e06714467020444c4122d384ccdaf08f93561112e2c24a2c21a560401610d4b005849458434ac0802c21a57c84f7c84d1f7109d7109cd11445113110c3cc858998b120404458844bc04e1174458844d9367034162348103e84b8f682c468fb284cdb646c4ccd89020226c4225e02708ba26c4226c9b381a1b11a4081f425c7b4362347d94266db2262664c4810112621137013846d1262112e4d9c0d0988d2040fa12e3da1311a3eca1336d9171332e24044b884604081020409cb889d7ae7c78fa25c4225c9b381a1711a4081f425c7b42e2347d94266da066dc46702068dc468fb284cdb4080fc22e7a066bc42f02040819cf113af5cf9f845cf338102068c4430e5a4080fc22e7b684d1f65099b63f02064c4430e604081a3110c39690207d08f2eda1347cda06509b2708ba7088b36e11f266c5891b032862218102040810203f08b9b3e79f2e5f2c2429e0670c4430204081020407e117367cf3e5cbe584853c081021462214e460408102040812c2429d7ae7c78fa7088978101b847c5a708ba70889b26ce040961214f0348622181034ba22e5f2c2429da40810204b090a75eba04080fc22e6cffd0971eda1347d94266d8584352c081020406e11f166c9b381034562347d94266da0668c467020688c468fb284cdb40810344e2347cda0406e11f17020406e11f16d20406e11f17b4268f9b1b810388461ce509b2708db32646040ca1336d020407e11e36ce040da1347d94266d8fc0810204081a1311a3e6c2459b819426c9c236cd7847c9ab08897161251610d2b02040810203708f93362c48d81025848538b086a5810158444b8b0928b0869581020401610d2a4d9c0fa11eca1336de427be4268fb884e7884a388461e40802c21a57a84fb884f3884e7884a388463284db284cdd32a858951b12a262545c4810203f08b9e3f02054c4430e5b847c99b16246c0aa1888605f5445f2c2429c584352c081020270999b26460405e11f26ac2225c5849458434ac0810204080dc23e4cd8b1236040f21347c2c21a96040561112e2c24a2c21a57884e6a62218790204e2c44ebe040fa1363d7425efa0409cd889d7c081f426c7ae84bdf4081393113af8103e84d8f5d097be810272e2275f0207d09b1eba12f7d0205d097be81020409d88861ca75f0203f08b9eba12f7c7e0408102762218729d7c081f423cdae84bdf3708f93362c48d8102e622187302f86221810388461ccb090a75f0204081a3110c3968da04080fc22e6cffd09b1eba12f7c2c21a96040ba12f7d0205d097be810205d097be670205d097be4e133364c8c08102e84bdf1f8102e84bdf2f08f93561112e2c24a2c21a560401610d4b005849458434ac0802c24a3600b0928b0869581020408101b847c99b16246c080ac2225c58434ac096121161151610d4a9d7c0fa11ef213df2134ba12f7dc4273c4230f1740810204080dc23e4cd8b1236040961214e2c21a96040561112e2c24a2c21a57884f3884e788462a84b9440802c21a9600b0928b08695ea13ee213ce2139e2118aa12eaa1287514264aa3162422c44398b120404458844bc04e1174458844d9384588859ce2c4bc58970b12040fa1363d028162286058861d3e5cbe384ce1162214f19b12136221ccd89020226c4225e02708ba26c4226c9c26c442ce73625e6c4b8d890207d09b1e8141b114306c430e9f2e5f1c26709b110a78c989093110e64c4810112621137013846d1262112e4e1262216739312f2625c4c48103e84d8f40a0988a182621874f972f8e13384988853c65c484b888732e24044b884604081020305c430e9f1e3e8971089727097110b39cb8979712e2e24081f426c7a0505c450c1710c3a7cb97c7099c25c4429e0406d88861d40a1b88a1b6221873020408101b6221874f972f8e13385b88853c080fb110c39811c2670bf110a7810185e218750285e2286178861cc081020406178861d3e5cbe384ce15e2214e5e0407988861cc08e13385e88853c081f426cba047099c7090a781c4273c4251c4230e9f3f08b9e3f02046c4430e60408588861d40a2188a216221872860409d88861cc0817b110c398102e62218730207d08f3681c4251c4230e9f2e5f1c2429e047093c7090a708ba7088b36e11f266c5891b2c7133962409518846040810204ac4430e9f1e3e9c2225e0406e11f169c22e9c2226c9b381028622283103884a388461d40e213ae2128e2118731c26686040e21187503884a388461ccf097c7099c7090a71610d4b0215622181020406e11f166c9c2ac442ce0408102030ac430e9f2e5f1c2670ab110a7810184621875028462286118861cc081020406118861d3e5cbe384ce1462214f0214e221810204080c2710c3a7cb97c29c4429e04085b88853c0810bf110a7810217a2214f02047090a781c4251c4230e9f1e3f020425c4429e0424c44302040810182621874f972f84988853896e11f166e040e2118731c24f1c2429c236cc991810185e2187302384ce15e2214f02042fc4429e04085e88853c0811c2429e0710947108c3a7c7a04085b88853c081097110a781018262187302384ce1262214e245bf08f1b3f020429c4429e04085b88853c081097110a781093110c081020406098861d3e5cbe1262214e2459b811c24f1c2429c236cd7847c9ab08897161251610d2b02040810203708f93362c48d81023848538b086a5810158444b8b0928b086958100584352c0161251610d2be427be4268fb884eb884e7884a388461e4509945095231210c12106
  have hit : verify 39 72057611217797121 72057611217797169 8600966742869162609 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_06s20 {v : Nat → Bool} {b : Nat} (g : Valid 72057611217797121 v b) (f : Fits v 72057611217797137 8600966742869162577) : False := by
  let c := 0x11091221a20688c8911b122262445c489b8913f1227a27d144da289a4511a36ba2897c51278a24b1448a188852a75ff426cba07d0977109cd11445113110c3a7c7a25e244ac48918844abf08f173f1271338a2338978912b10aa7099978918912b10aa7099a708b916e11f266c5891a2420c322122443440d119122362444c488b89020407e11e2e7e0404e11722dc23e4cd8b123448418640886881a04081020406e11f266c5891a2420c33c84f7c84d1f7109d7109cd11445113110c3cc848990d10364644c8d899131322e264dc4c9f8993d13eca265744caf8994f132962650c442953af5cf8f64bc4c9589923108957e11e2e7f24e264bc4c958854be48c4c9588553845c8b708f93362c48d12106199891331a206ccc8999b133262665c4cdb899bf1337a27d9c4cee899df1339e2672c4ce188852a75eb9f1ecd7899ab133462112afc23c5cf9b16246890830c4c48898d103266444cd889931132e20b12344841862224444688191322226c444988897105891a2420c3151222a3440ca991153622a4c454b882c48d1210618548c06c6881a0406c988246890830c80f8d1034080f931048d121061901e1a2068101e262091a2420c3207c3440d0207c4c4123448418640b86881a040b8988246890830c8178d10340817931048d12106190271a20681027262091a2420c3204a3440d0204a4c4123448418642244846881a1322426c484988246890830c42953af5cf8f1f8058d1034034b883448418640246881a0504c450c1310c393448868d10340814311141881c4251c4230e44841860d12dc23e2d38444dc05448856040810204081089110a54ebd73e3ca8910a9f5c688a8d10abe34478689f0d12e1a25e3449c68928d1211a2214a9d7ae7c7951a2153e1a02a6442b02040810204084c88852a75eb9f1e54c8854fc054d885604081020408109b110a54ebd73e3ca9b10a9f80a9310ac0810204081021262214a9d7ae7c795262153eb971152e2157cb88f1713e2e25c5c4bcb893971252e2425c442953af5cf8f2a5c42a7c5891a2420c313846d38444b9367b091361a206d8c89b1b1362626c5c4d9b890367a21e81036462112afc23c5cfc081b2b10a9781b2b10aa708b916e11f266c5891a2420c334122683440da19134362684c4d0b89a371347e268f443da2f134562688c42255f8478b9fd1389a2f134562152fa23134562154e11722dc23e4cd8b123448418634f848970912f1224e24494489089110a54ebd73c24481020370898b370202f08a937e11b2e7fe84b8f7c344b868978d1271a24a34484688852a75eb9e1a23e344810202a3442a449c08068d106896e113166e0404468844ac04468845784549bf08d973ff425c7837c644b8c897991273224a64484c88852a75eb9e322408101b844c59b8101784549bf08d973ff425c7be3625c6c4bcd8939b125362426c442953af5cf1b120408069710593370202f08a937e11b2e7fe84b8f7c4c4b89897931272624a4c484988852a75eb9e26240810202a4c42a4499b8101784549bf08d973ff425c7be2e25c5c4bcb893971252e2425c442953af5cf1711f2e240808971089580897108af08a932e7fe84b8f4079b887a040810216e2214a9d7bcdc43cba0408102042fc442953af5d02040810215e2214a9d7ae8102040810ab110a54ebd77c8c4b91897a31274624a8c485188852a75eb88952f0207108c39fa12e7e1173c7e040793887974080f2f10f2e80f2b10f408102042ac442953af79588797152f0203c8c43cba03cac43d02040810ab110a54ebde5621e5c553845c8b708f93362c48d1210619b4268fb284cdb408103c84f5a36810202708897279426ccf21a26c34481020404e111365c9f909eb46d98d120404e11137013846d38444b93ca136661a04081e427ad1b40810138444b93ca1366702040f213d68da040809c2225c9e509b33810207909eb46d020404e1112e4f284d99c08103c84f5a36810202708897279426cce040f213d6902040f213d687a0408103c84f5a112afc23c5cfc08103c84f5a36809c22e9c222cdb847c99b16246890830c810048418640802420c320404e11137013846d38444b936703e84bbe847b284cdb7909ef909a3ee2139e2128e21187902040810138444d97261a04081020406e11f266c5891a2420c33a84fb884f3884e7884a388463284db284cdd32a848950d10354644a8d8951312a2e254dc4a9f8953d13eaa26d544d2a88d1b3e3d52f12a562548c42255f8478b9f819d5119c0a958855384ccbc0a958855384cd3845c8b708f93362c48d121061950912a1a206a8c8951b12a262545c4810203f08f173f0202708b916e11f266c5891a2420c320543440d02040810203708f93362c48d1210619e427be4268fb884e6a622187970912e1a206b8c8971b12e2625c5c4b9b8902e7a21e8102e462112afc23c5cfc0809c2665e027099a708b916e11f266c5891a2420c32f1225e3440d79912f3625e4c4bcb897b71205ef443d0205e8c42255f8478b9f8101384ccbc04e1334e11722dc23e4cd8b12344841864e2449c6881a73224e6c49c9893971276e2409de887a0409d18844abf08f173f0202709997809c2669c22e45b847c99b16246890830c9448928d1034a64494d892931252e24adc4812bd10f40812a3108957e11e2e7e0404e1332f01384cd3845c8b708f93362c48d12106190891211a20684c8909b121262425c485b890bf1217a21e857890ab121462112afc23c5cfc0ce188ce042ac42a9c2665e042ac42a9c2669c22e45b847c99b16246890830c42953aff8489b09134122346cf091204080dc2164cdc080bc22a4df846cb9ffa1363df0d1361a26834468d9e1a23e344810201a3441a245c0809c26645b842c99b810111a2112b0203034430e5784549bf08d973ff426c7837c644d8c89a1911a3678c89020406e10b266e0405e11526fc2365cffd09b1ef8d89b1b134362346cf1b120408069710593370202f08a937e11b2e7fe84d8f7c4c4d8989a1311a367898902040809c2664499b8101784549bf08d973ff426c7be2e26c5c4d0b88d1b3c5c47cb89020225c4225604060b8861caf08a932e7fe84d8f4079b887a068dc468f3710f36810347e2346d02068bc468da040d1588d1b7c8c4d9189a2311a362254bc081c4230e7e84d9f845cf1f8102066f443cd99c08101e5621e6c55384ccbc08101e5621e6c55384cd3845c8b708f93362c48d12106197425efae1225c3440d71912e3625c4c4b8b89020407e11e2e7e0404e11722dc23e4cd8b12344841865e244bc6881af3225e6c4bc9897971204080fc23c5cfc0809c22e45b847c99b16246890830c9c48938d1034e6449cd893931272e2408101f8478b9f81013845c8b708f93362c48d12106192891251a20694c8929b1252624a5c4810203f08f173f0202708b916e11f266c5891a2420c321122423440d099121362424c484b890b712042f443d020428c42255f8478b9f8101384ccbc04e1334e11722dc23e4cd8b1234484186214a9d7c0fa136fa11ef213df2134ba12f7dc4273c4230f174081020222442254b9f810203708f8b370202709991809c2669c2226cb93810201a3441a2c4c0810201a3441a2459b5c688a8d1111a2112a5cfc080a8d10a91810204081a0d11a367c78fc08068d106896e11f166e066344670202f08f954e133230202a3442a7d384cd38444d97261a04081011322112a5cfc08101b847c59b8101384cc8c04e1334e111365c9c081020226c42254b9f810202709991370202709991809c2669c2226cb9381020404498844a973f0202a4c42a46040809c23644ac0808931089b5e1153e5c9c08089710895810152e215230332e23381017847caa7099912e4e0406d18844ac0810204081a43110a568d9f1e810204085188852912afc23c5cfc0809c2665e027099a708b916e11f266c5891a2420c33884f3884e788462a84b944081020270889b2e4e040810111a2112a5cfc08101b847c59b8101384cc8c04e1334e111365c98681020404e111365c9c081020270889b2e4e040810178454f972702040809c26644b93810203f08f173f0202708b916e11f266c5891a2420c33a84fb884f3884e788462a84baa84a1d450992a8c4899891131222224454488548c081020406048861d3e3c7e04034488344b708f8b4e111370151221581020406048861d3e3ca8910a9f4e11b4e1112e4d9c22449448896384cd0c6344cc68898d1111a22a3442a45b1a23e344786890207d09b2e8140d1143034430e9f1e3e58d1091a21a3441a25b847c5a70889b5c688a8d10abe344786890207d09b2e8140d1143034430e9f1e5468854fa708da70889726ce11a24a3444b1c26684346644ccc889991113222a6442a46040810203064430e9f1e3f00c262096e11f169c2226e02a6442b0204080c1910c3a7c795322153e9c2369c2225c9b384c89299112c7099a18cd8999b113362226c454d88548c034b882e040810183621874f8f1a5c4167d38444dc054d8856040810183621874f8f2a6c42a7d3846d38444b936709b125362258e13343193133262264c46c988f9311e2624081f426cba0504c450c1310c3a7c78f9b44988a9310aa708d9180a9310ac081020304c430e9f1e5498854fa708da70889726ce12624a4c44b1c2668632e2665c44cb888971152e21522b971152e2157cb88f1712040fa1365d0282e22860b8861d3e3ca9710a9f4e1112e4d9c25c494b8896384cd0c6dc4cdb88ce16e24adc44b1c2668637e266fc4670bf1257e2258e133431bd1337a23385e892bd112c7099a18103e84d974081a6711a36819df117fd09b2e670207d09b2e81034962346d02f9622ffa1365c96384cd0c0fa12ee2139e2128e211874f8f46bc4cd788ce15e24abc44b1c26686356266ac4670ab125562258e133431a313346233851892a3112c7099a12255f8478b9f8d3891af123562152f1a3123562154e117230a71215e242ac42a5e146242ac42a9c22e4654e24abc49558854bca8c495588553845c8a5430207108c3a81c4251c4230e6384853845d384459b708f93362c48d121061938912512225bc48970912040d0488d1b408101f846cb9ffa1363d03884e68122286048861d3e5d289112af9c68928d112de344b8689f0d1361a26834468d9e1a2408101b844c59b8101784549bf08d973ff426c7a07d08f7109cd034450c0d10c3a7cba51a2255e1a73224a6444b79912e3224081a1911a36810203f08d973ff426c7a07109cd064450c1910c3a7cba5322255f39b12536225bcd8971b12040d0d88d1b408101f846cb9ffa1363d03884e683622860d8861d3e5d29b112af9c989293112de4c4b8989020684c468da04080fc2365cffd09b1e81c4273413114304c430e9f2e94988957ce5c494b8896f2e25c5c4810342e2346d0204080bc22a4cb9ffa1363d03884e682e22860b8861d3e5d297112af9db892b7112dedc4b9b890203cdc43cda050dc450db110c3a7cba56e2255f0257e22581020407d88861d3e5d2bf112af812bd112c0b9e88ba57a2255f0204081a3110c3968da0409e1255ff426cba07109cf10947108c3a7c7a04abc44b0204080c2f10c3a7cba55e2255f0255622581020406158861d3e5d2ab112af9d1892a3112de8c4b9189020688c468da0508c450c2310c3a7cba5462255e44abf08f173f0254e22581020406138861d3e5d2a7112af812af112c08102030bc430e9f2e95788957ceac49558896f5625cac48101e5621e6d028562286158861d3e5d2ab112af2a5e04a8c44b0204080c2310c3a7cba5462255f3ab12556225bd58972b120407958879b40a1588a185621874f974aac44abcaa708b916e11f266c5891a2420c32384ce384853c0811c26686040810138444b93670251a2258e133421a0408e1334302047099a18102384cd0c0811c2668604080fc23c5cfc0809c222cdb847c99b16246890830c810204a3444abc340810204080dc23e4cd8b123448418647099c7090a7810207d0971e0d02040810203708f93362c48d1210619020090830c8e1338e1214fe427be4268fb884eb884e7884a388461e450994509523
  have hit : verify 39 72057611217797121 72057611217797137 8600966742869162577 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_06s18 {v : Nat → Bool} {b : Nat} (g : Valid 72057611217797121 v b) (f : Fits v 72057611217797137 8600966742869162609) : False := by
  by_cases a : v 5
  · apply Lit3_06s19 g
    change Fits v (72057611217797137 ||| (1 <<< 5)) 8600966742869162609
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 5 = i) ▸ a
  · apply Lit3_06s20 g
    change Fits v 72057611217797137 (8600966742869162609 &&& ((2^64-1) ^^^ (1 <<< 5)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 5 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_06s16 {v : Nat → Bool} {b : Nat} (g : Valid 72057611217797121 v b) (f : Fits v 72057611217797137 8600966742869228145) : False := by
  by_cases a : v 16
  · apply Lit3_06s17 g
    change Fits v (72057611217797137 ||| (1 <<< 16)) 8600966742869228145
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 16 = i) ▸ a
  · apply Lit3_06s18 g
    change Fits v 72057611217797137 (8600966742869228145 &&& ((2^64-1) ^^^ (1 <<< 16)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 16 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_06s23 {v : Nat → Bool} {b : Nat} (g : Valid 72057611217797121 v b) (f : Fits v 72057611234639873 8600966742869228129) : False := by
  let c := 0x10204081020450c442953af5cfa0408102044644183448b3712f122562152e7e24e2449c4ce288ccdc49c4ce288ce044ac42b01b842d78454fa70999b2e4e2162442c48958912f1204081022862214ef8f40811131048b7e11e367e06714467020444c4122d384ccdaf08f932e94ac42c48958912f1204464419020407e11e362cd843049f81119106408101384ccd8b3610c12bc23e4cb9588d89119106444c488b89020407e1173c7e0408a188853b708f93362cd843048b08aa51a160408102a6e21b1a2c4c08102040a8c8830689166ea5e254ac42a5cfd49c4a93899d51199ba93899d5119c0a958856037085af08a9f4e133365c9d42c4a858952b12a5e240810206954468d9f1e8102a2620916fc23c6cfc0cea88ce040a8988245a70999b5e11f265d295a858952b12a5e240a8c883204080fc23c6c59b086093f02a3220c81020270999b166c218257847c9972b51b12a3220ca89895171204080fc22e78fc0812c2429db847c99b166c218245845528d0b02040b958854b9f81033ba23337033ba233810178454fa70999b2e4ee1625c2c4b9589020407e11e367e0404e13336bc23e4cba52b70b12e562408100d843049f8100d84304af08f932e5605c644190204080dc23e4cd8b3610c122c22a94685810205eac42a5cfc0819df1199b819df119c080bc22a7d384ccd972778b12f1625eac4be5897c3110974a56f3625e6441979312f2e240810058494a9f810058494ab708f93362cd843048d0b020408138b102952e7e040ce788ccdc0ce788ce0405e1153e9c2666cb939cd893931272e24e6c49cc8830d8b1338b1275624ebc481399106408101f8478d8b3610c127e04e64419020404e133362cd84304af08f932e5428d810204aac42a5cfc0819cb1199b819cb119c080bc22a7d384ccd972702040810b710d8d16260408102042644183448b370af121562152e7e14e2429c4ce188ccdc29c4ce188ce042ac42b01b842d78454fa70999b2e4d0c081020370859f364e04080a931048b37020407e11e367e0404e13336bc23e4cb958102040806171059f364c640810203708f93362cd843048b08a8d961210a953af81020404e133365c9c081020405e11f265d29581020405e11f265cac0806c218245845528d0b02040809c2666cb93810204080bc23e4cba52b0204080bc23e4cb958100d843048b08aa51a160408102068644186c68b13020699c4666e0699c4670202f08a9f4e133365c9e82c4d0589a2b120408103426209166cfc0809c2666d7847c9974a57416268ac48102040806c2182459b3f0201b086095e11f265cac0d0c88320408101b847c99b166c218245845528d0ad1b408101e562152e4e04081020404e133364cba52b020408100d84304932e560403610c122c22a946858102040161154a342c08102040802c22a94685664e0408100d843028d12dc2262cdc0810200b0928d0a5604081020403610c129428d66bc22a4df846cb9ffa1363d7425ef972a8102040819191060d122cdc08103256215364e040810204081943110a54ebd73e3d0202f08a937e11e367cbe42c4c858992b120408103226209166c9c080fc23c6d7844cf974a57216264ac48102040806c2182459b270201b086095e1133e5cac0c8c88320408101b844cf9b166c218245845528d0b02040819b710d8d16260408102066644183448b379af133562152e7f3162662c4cd5899af120408102040961214ebd73e3d020664c4122df8478d9f2e94ae62c4cd5899af1206664419020407e11e362cd843049f2e5606664419020408101f845cf1f362cd843048b08aa51a160404cb882c4c0553885602a9c42b0201b08609161154a342c0810200b08aa51a1604081005845528d0b02040802c22a946858102040161154a342c0810200b08aa51a1604081005845528d0b020409d5885428d81020424c412350c0802c22a36584842a54ebd73e3c7e0408100584546a50b0204054988542a581020426444294640802c22a94d843028d12dc23e2cdc081020403610c129428d8102040806c218252851b020408100d84304a50a36040810201b086094a146c081020403610c129428d8102040be188852851b020409cb882c48d81020425c416250c08100d843048d961210a953af5cf8f1f810152e20b1302040961214e960403610c122c24a342af08f954e11b2e4d9c0810203f08f1b3e5e040810202f0899f2e94ac0810202f0899f2e560403610c122c22a94685810204081a191060d122cdc08103456215364e068f443d0202f08a937e11e367cbe82c4d0589a2b120408103426209166c9c080fc23c6d7844cf974a57416268ac48102040806c2182459b270201b086095e1133e5cac0d0c88320408101b844cf9b166c218245845528d0ad204081005845528d0b02040802c22a9468581020403610c12342c08102040806c21824b950a3604081020405e1153e6c997430200b08a8d961210a953af5d02040802c22a9468581020370898b370202f089957e11b2e7fe84b8f6d09a3eca1336d14254ca0408101f8478d9f2f0204b1c44a56046644190204080dc2267cd8b3610c12342c081033562152e7e040ce58894ac0ccc8832040810200b092953e6c59b086091a160408100d843048d0b020408103e84d973e3c7e0408100d843028d12dc23e2cdc08102040fa1365cf8f1f810200b0928d0abc23e553846cb93670204080fc23c6cf97810204084c8830d8b1308b1215624081020403610c122cd938100d84304af0899f2e5428d8102040812991060d122cdc08102556215364e0408103e84d973e3d0202f08a937e11e367cbc081020370898b3e6e04080a931048b37020408102040bc988bd73e122cd938101f8478daf0899f2e5604081020185c4164cf9b190204080dc2267cd8b3610c122c22a342a58e1334302040810202f0899f2e5428d810204081017844cf972a146c0810204080bc2267cb950a3604081020408100d84304972a146b46d020407e11b2e7fe84d8f3e5cbe0408101f8478d9f2f0204080bc2267cb958100d843048b08a8d0b3c25e96384ce384853c50994509523e213ce213ae2139e212842111
  have hit : verify 39 72057611217797121 72057611234639873 8600966742869228129 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_06s26 {v : Nat → Bool} {b : Nat} (g : Valid 72057611217797121 v b) (f : Fits v 72057611218518017 8600966742852450913) : False := by
  let c := 0x11271338a2338978913f1227a27d144da289a4511a36ba2897c51278a2408a18886040806c218246c50c442152a75ff426cba07d09b7d0977109cd114450e9f1e3e9c2665e26e244fc489e890206914468da04081020450c442152a75ff426cba07d0977109cd114450e9f1e3f117122262446c488c88322162408a18886040810205114450e9f2e5f143110a74a6c218146896e11f169c2669c22e6e0671446702044f443c7d384ccbc080dc23e2d384cd3845cdc0809c2665e027099a708b9bf213df21347dc4275c42734451143cc938992f1327e264f44fb28995d132be2653c4ca589943110e42c48191910640c8b882cd843048d961210a953af5cf8f1f2f9371327e264f44fb28995d132be2653c481943110c081032a22287236584842a54ebd73e3c7f22e2644c481919106408102584853a53610c0a344b708f8b4e117379271325e264fc4c9e8903c84f74ca2347c78f978101b847c5c0f213dd3288d1f2708b9be2139ca888a1e6c9c4d1388d2040810204085388842a54ebd7407d3887fe84b8f689c468fb65e268bc46901e5e21e8102040810af110854a9d7bcbc43cbb45e2347dc3f1287e228e5f89ebf11ed0fc450e767a268f446902040810201b086094a146a881020408100d84304a50a35ef109439fa12eda1347c78f97810367a21e3f02040806c218146896e11f17a371347e268f443c7f42e2684c481a19106408102584853a53610c0a344b708f8b690203cdc43cba040810204085f88842a54ebd74081c4250e7e84b8f1f8101e2e21e5d0203c4c43cba04080f1910f2e1902040961214e94d843028d12dc23e2f684d1f2708b9bf3689eed11ec08102040810201b086094a1469e3e5e0406e11f169c22e6fc84f5a40fa12efa11ef213dda1347dc4273c4250f1b4081020403610c129428d81020408102050fc43e79f2e5e9d2c08141710589a05890283220c814171059b086094a146a88102040806c218252851b020408102040f5f887cf3e5cbd3a58103d2e20b13e8b1207a6441903d2e20b3610c129428d7bc4250e6040f213d6903c84f7c84d1f7109cf10943cca1364e11b4e11767020408102040806c218252851a78f978101b847c5a708b9bea13ee213ce2139e2128ca136ca13374cb8aa273544f6a88f5cc0cea88ce040a9e8878fa7099978101384ccbf909ef909a3e8101b847c5c0f213df21347c9c2669c22e6f884e5e71744e2f89c4f120710c443020403610c1236584842a54ebe0719c46702040fa1363c7d384ccbdd097be8102040812c242152a75f0203708f8bba12f7c9c2669c22e6f9ba2737c4e678903986221810201b086091b2c242152a75f039ce233810207d09b1e3e9c2665ee84bdf408102040961210a953af8101b847c5dd097be4e1334e11737edd13dbe27b3c4f6589ec3110fa2c481e9910640f4b882cd843048d961210a953aff5389ee7119fabc4f5f89020408100d84304a50a37e84d8f1f4e1332f7425efbdba27b7c4f678903d86221810201b086091b2c242152a75f02040fa1363c7e0408100d843028d12dc23e2ee84bdf27099a708b9b7ae6067744670205cf443c7d384ccbc080dc23e2d384cd3845cdc0cef88ce040bde8878fa7099978101b847c5a7099a708b9b819cf119c0813bd10f1f4e1332f0203708f8b4e1334e117370202709997819c3119c0810bd10f1f4e1332e860404e1332f020404e1332e32040809c2665c59b086091b2c2421604080dc23e2d0c08100d843048d961210a9c2669c22e6d2a75f03e84dbe847bc84f7c84d2e84bdf7109cbc5d020408100d84304a50a36040819df117a74b020665c41627316240ccc88320665c4166c218252851ace040810201b086094a146c081020403610c129428d8102040806c218252851b020408100d84304a50a36040810201b086094a146c081034be22f4e96040d0b882c4e82c481a1910640d0b882cd84304a50a35a367c78fa709997810204081020408102584853a50a35a367c78fc0810201b086051a25b847c5a7099a708b9be213ce2139aa12e5102040810201b086094a146b38102040810201b086094a1469e3e9c2665e0406e11f169c2669c22e6fa84fb884f3884e6a84baa84a1d450992a8d3890a71254e2262c44cd88999106264c44cb882cd843048d0a950ce9c4bd38972712040fa1363d03884e684e22874f972f9538898b12026644190132e20b3610c12342cf097a58e1214f1af1215e24abc45c588b9b1173220c5c988b971059b086091a152a19d7897af12e5e24080f2f10f3681c427342f1143a7cb97cabc45c5890173220c80b971059b086091a16784bd2c7090a78df890bf1257e23e2c47cd88f991063e4c47cb882cd843048d0a950cefc4bdf8973f12040d1f88d1b40e2139a1f88a1d3e5cbe57e23e2c480f99106407cb882cd843048d0b3c25e96384853c6f4485e892bd11e1623c6c478c8831e2623c5c4166c218246854a8677a25ef44b9e88b97caf447858901e3220c80f171059b086091a16784bd2c7090a7810348e2346d02f8e22ffa1365d020690c468da05f0c45ff426cba040d2588d1b40be588bfe84d974081a0b11a368178b117fd09b2e8103e84d974081a1911a3681799117fd09b2e190207d09b2e810342e2346d02f2e22ffa1365c2cd843048d0a950c08174f1173681034be2346d0207109439fa1365cbe040ba588b9b408170b11736810205c6445cd86408102e2e22e6c2cd843048d0b3c25e96384853c0811c2429fe84dbe84bb884e7884a1d3e3c7cbc6dc48df891bd12040fa1365d03884e688e22874f8f1f8cb8919312046644190258e2253610c0a344b708f8b85b890bf1217a24081f426cba07109cd10c450e9f1e3f09712126240814431143a81c4275443114391a25b847c5cadc495f892bd12040fa1365d03884e689622874f8f1f94b892931253624a64418344b708f8b6c588f8b11e1624081f426cba07109cd02c450e9f1e3e58b109162096e11f1700d2e20b8102040a0d88a1d3e3c6971059f6cc88617105be64478c890207d09b2e81c42734191143a7c78c2e20b3e31b2623e4c4789890207d09b2e81c42734131143a7c78fc081c4250ea07109d71094396e11f166c218246854a860408102050dc450e9f2e5f0204081437114391a16784bd2c08102040a1f88a1d3e5cbe040810287e22872342cf097a58102e7a22e5f020408143d114391a16784bd2c08103e84d972f8102040fa12e6c342cf097a581f425dc4273c4250e9f1e3f02040810282e22874f972f81020185c418342cf097a58102040814131143a7cb97c02458816784bd2c08129b112af81299112c0810205064450e9f2e94c889578c81020408140b1143a7cb97c081c4250e6784bd29b086051a25b847c5c7090a74e1173702047090a78102384853c0811c2429e04081020403610c12342a5430204f097a58e1214e78f9781020408100d843048d0a950c080dc23e2e384853a708b9b8102040fa12e3c7cbc0811c2429d3845cdf909ef909a3ee213ae2139e212879020408144b112851aa204081f425c79f710943a8102040f65889428d7bc4275c4250e6040f21347dc4275c4273c4250f23849e384853846d3845d9c5099450952346115
  have hit : verify 39 72057611217797121 72057611218518017 8600966742852450913 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_06s27 {v : Nat → Bool} {b : Nat} (g : Valid 72057611217797121 v b) (f : Fits v 72057611217993729 8600966742851926625) : False := by
  let c := 0x1123132462668c467b2313446234f918972312f4624e8c4810a3110c08100d843048d85188842a54ebd73c8c480ba310bc081020403610c0a3448b5d1885cd9ffa12e3da2311a3eca1336de2313d4623dd1189020408100d84304a50a37284cdb7909eb4819a3119c0fa11eca1336de427be4268fb884e684622879020408100d84304a50a37a84fb884f3884e6846228ca136ca13374caa462708c4e5189ea311eb9b91897a31274624a8c4851888511624044c8832040810207909eb43e6c59b086091b0a3110854a9d7c0fa11ef213df2134ba12f7dc4272f17408102f4622f4e9602e8c42eda31112e2224c4122cd9f44d888931112e2226c444c8830d8b1288b11136222644188931112e2368c480ba310bc081034462346cf97462173c7cd8b3610c129428de213ce2139aa12e5102040808931048b367e040810113220c362c4a22c480899106408102040851888539f362cd84304a50a37a84fb884f3884e6a84baa84a1d450992a8d1899a3119c28c49518888b11136222644188931112e2368c47d188ba310bbc8c48103e84d9740e2139a1188a1d3e5d1885cf1f362cd843048d0a96384cd0ce8c4bd18972312040d1188d1b408101746217367fe84d8f40fa11ee2139a1188a1d3e5cbe5462222c444d88899106224c444b88da31202e8c42f02040a1188a1d3e5d1885cf1f362cd843048d0b3c25e96384ce384853c0cd188ce040810201b086091a152c7099a18102784bd2c7099c7090a78103e84b8f408e1338e1214fe427be4268fb884eb884e68462287914265142548e256244bc489f8913d13e8a26d144d2288d1b5d144be2893c51258a2450c442953affa1365d03e84dbe84bb884e688a22874f8f44dc488b8911312236244644183448b7e11e367cbc42c496289143110cf144be28974512040d2288d1b4081020444c4122cd9ffa1363d03e847b884e688a22874f972f8a188853a588d89119106444c488b891371227e244f44810348a2346d0204f1444ebfe84d9740fa12ee2139a2288a1d3e3c7cd8b3610c122c24a355845c2c4ac4897890227a21e810204088c883068916fc23c6cf9781020450c4429d2c0806c21824584946ab08b8581020407e11b3c7cbc0802c24a355845c2f909ef909a3ee213ae2139a2288a1e64ac4cd588cf656268ac4690204081021562214a9d7ae8102040810153220c1a2459b3ff425c7b4562347d94266db25e266bc467b2f1345e23480f2f10f408102042bc442953af7978879768bc468fb284cdb64fc4c9e89f65132ba2657c4ca78994b132862214a9d7ae7c7b26e2645c4c898991b1323220c1a245bf08f1bcdf899bd13ece267744cef899cf133962670c442953af5cf8f66dc4ccb8999313336266644183448b7e11e36ce06cf443d0204081b191060d122df8478de8fc4d1e887b46e2685c4d0989a1b1343220c1a245bf08f1b6902040810217e2214a9d7ae8102040810b7110a54ebd740810204084b88852a75eba04081020424c442953af5d0204081021362214a9d7aef8c8971912f3224e64494c89099110a54ebd70c1a2459b8103884a1cfd0973f08d9eda1347d94266d8f97c858998b119c0d0588d2040fa12e3da0b11a3eca1336d0328622181020408102040c89882459b3e79f2e5f2c2429f3962670c4439cf133be267744fb3899bd1337e266dc4ccb899931048b367cf3e5cbe584853b38102584853c0d218886040d2e88b97cb090a76902040812c2429d7ae810204081021262214e2459b3ff425c7b684d1f65099b64b0323220c81020408102040ca7889d7ae7c78f9b166c21827336266644199931332e266dc4cdf899bd13ece267744cef899cf113af5cf8f1f362cd84304b38100d84304c0d0c8832040810347a21e3e6c59b086096902040fa12e3c32040810207d0971e3e6c59b08609da1347d94266d8584946ab08b8581eab11ec08194266dbc84f5a40f5788f6040ca1336de427ad2040f213d6903d7a23d8103284cdb7909eb43d0207909eb48103c84f5a4081e427ad2040f213d6903d3223d8103284cdb7909eb4183448b7e11e367cbc081e427ad204081e427ad10c0810207909eb45cbe584853a5810207909eb41902040810207909eb43c7cd8b3610c122c24a355845c2c080ac22e160408101f846cf1f2f0200b0928d561170ace07d0977d08f65099b6f213df21347dc4273c4250f20408101f8478d9f2f0200b0928d561170bd427dc4279c4273c42519426d94266e9971544e6a89ed511eb9a958952f12054f443d02040815191060d122df8478dc080fc2367bc84f7c84d1f1f2f50b12040961214f03c84f7c84d1f258100d84304c0f213df21347c2c24a355845c2f109cbce1589c2f138ba2717c4e2789c4b138862214a9d7c08102040e0c8830689166e07d09b3f08d9eba12f7c7cbf02c4810204b090a75f0207d09b1eba12f7c96040e27889d7c0806c21826e84bdf0b0928d561170bcab1395e273744e6f89ccf139962730c442953af810204081c991060d122cdc0fa1367e11b3d7425ef8f97e458902040961214ebe040fa1363d7425ef92c081ccf113af8100d84304dd097be161251aac22e17d5627abc4f6e89edf13d9e27b2c4f6188852a75febf13d6e27a5c4f4989e9b13d3220c1a2459b8103d2e20b13f426cfc2367ae84bdf1f2fe8b13dba27b7c48103d26209172c2429d7c081ee911a368102040f49882459b3ff426c7ae84bdf25f6e89edf13d9e2275f03d3220c810204081f426c78f9b166c21826e84bdf0b0928d561170af5cdcac4b978902e7a21e8102040b8c883068916fc23c6cf97810207909eb44b0201b08609161251aac22e16f5625ebc4817bd10f40810205e644183448b7e11e367cbc0817c3110a58100d843048b0928d561170b3ab1275e2409de887a040810273220c1a245bf08f1b3e5e7162409cc8832040810277a21e3e6c59b086091aac22e16556242ac4432af1215e221812bd10f40810204a644183448b7e11e370bf1217a21e85b89097121262426c484c883068916fc23c6d09f2f0207909eb496121561171610d0a953af81f426df423de427be42697425efb884e5e2e810152e20b36a931152622a5c454d88a991061b1a2c4c0810af110a55c988b931172e236bc436345898101f2e20b130203c5c41626040f8b882c4c081b171058981034862214ba131342e20b12d1b3e3d020364c4123604084b88852c081093110a581021362214b0206864468da532242644429460d122df8478d9f2f020122c4122e040810931048b4302040bc988245af961214e96040806171059b1902040810204081a4f113b46cf8f1f362cd843048b0928d561170bc4279c42735425ca2040810202a644186c68b130204080daf10d8d162604080f17105893d020408102042644429460d122df8478d9f2f02040961214e960403610c122c24a355845c2f509f7109e7109cd5097550943a8a132551ab13356233855892ab112c7099a19d5892ab112deac4b95890207d09b1e81c427342b1143a7cba5562255f1c2671c2429e35e266bc4670af1255e2258e133433af1255e225bd78972f120407978879b40e2139a1788a1d3e5d2af112af8e1338e1214f1bf1337e23385f892bf112c7099a18de899bd119c2f4495e8896384cd0c081f426cba040d3388d1b40cef88bfe84d97338103e84d974081a4b11a36817cb117fd09b2e4b1c2668607d09b7d0977109cf10943a7c7a36e266dc4670b71256e2258e133431971332e23384b89297112c7099a18c989993119c24c49498896384cd0c66c4ccd88ce13624a6c44b1c2668633226664467099125322258e133423068916fc23c6e04afc44b020408143f1143a7cba57e2255f0257a2258173d1174af444abe04081034a222872d1b40813c24abfe84d9740fa12ee2139e212874f8f4095b8896040810286e22874f974adc44abe04a5c44b02040814171143a7cba52e2255f025262258102040a0988a1d3e5d293112af8129b112c081020506c450e9f2e94d88957ce64494c8896f3225c64481034322346d03884e683222874f974a6444abc60d122df8478dc7099c7090a73e5e0502c45102040fa12e3cfa8162287503d1623de213aa0588a1cce2c4bc58970b12040fa1363d03884e681622874f972f8e13384588853cb1c4ce588ce0408102040814131048b367cf3e5102040fa12e3cfb884a1d4081020408103d26209166cf9e7cf7884eb884a1cc7099a18103884a1d40e213ae2128733c25f1c2671c2429d2c08141b1143a81c427541b1143981020408141b1143a7cb97c7099c26c4429e0506445102040fa12e3cfa8322287503d3223de213aa0c88a1cce644bcc8971912040fa1363d03884e683222874f972f8e13384c888538c81028262287503884ea8262287302040810282622874f972f8e13384988853c0814171143a81c4275417114398102040814171143a7cb97c7099c25c4429e040a1b88a1d40e213aa1b88a1cc08102040a1b88a1d3e5cbe384ce16e2214f02050fc450ea07109d50fc450e60408102050fc450e9f2e5f1c2670bf110a7810bd110c0e213aa1e88a1cc08173d1172f8e13385e88853c0810206944450e5a36810205f44450e57fd09b2e810207d09b2e5f1c2671c2429e07d09b7d0977109cf10943a7c78f9b166c21824584946ab08b858102384cd0c08e1338e1214f02047099a1811c2671c2429e040811c26684f408102040811c2668460d122df8478dc080fc23c6e384ce3848539f2f020422c4429e0408e1334302384ce384853a58102042644429c6408102040810bd110a73c7cd8b3610c122c24a355845c2c0811c2429e0408e1214f0204081020408e1214e30689166e07d0973f08d9e3e5e040811c2429d2c0806c21824584946ab08b85f213df21347dc4275c4273c4250f2284ca284a9195
  have hit : verify 39 72057611217797121 72057611217993729 8600966742851926625 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_06s25 {v : Nat → Bool} {b : Nat} (g : Valid 72057611217797121 v b) (f : Fits v 72057611217993729 8600966742852450913) : False := by
  by_cases a : v 19
  · apply Lit3_06s26 g
    change Fits v (72057611217993729 ||| (1 <<< 19)) 8600966742852450913
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 19 = i) ▸ a
  · apply Lit3_06s27 g
    change Fits v 72057611217993729 (8600966742852450913 &&& ((2^64-1) ^^^ (1 <<< 19)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 19 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_06s28 {v : Nat → Bool} {b : Nat} (g : Valid 72057611217797121 v b) (f : Fits v 72057611217862657 8600966742852319841) : False := by
  let c := 0x44844c90899a1113422368447d088f2113e4225c844bd0893a11254224284443015422158102842228722c22a361422210a953af5cf8f1f40b8881311036220644190154221581021422214e2c22a94d843028d12dc23e2cdae8447d088f2113e4225c844bd0893a1125422428444280b12020644190102e20b3610c12361422210a953af5cf8f1f5508880b12042844430204080f2110f3e5cbe1422214e96020644190102e20b3610c122c24a342af08f954e11b2e4d9ec844d1088d3e4225c844bd0893a112542242844430204080bc23e4cb958100d843048b08a8d85088842a54ebd73c8447d0890134221381020403610c0a344a6844262cdc04d0884e040802c24a342a68442655f846cb9ffa12e3da2111a3eca1336d92113642240810203c8443c6cf97810204080bc2267cba52b0204080bc2267cb958100d843048b08aa51a17c84f5a36cd0889a1120407908878fc0810201b086051a25b847c59b8101e4221e3f02040161251a157847caa708d97279426ccf242266844810203708f8b370202f08f954e11b2e4d9c0fa12efa11eca1336de427be4268fb884e6842228790204080f2110f1b3e5e040810202f0899f2e94ac0810202f0899f2e560403610c122c22a94685ea13ee213ce2139a1088a3284db284cdd32a9089c211394227a8447ae6e4225e8449d0892a11214222140588aa11204080f2110f1b3f020270999b5e11f265cac040c88320408101b847c99b166c21824584546c284442152a75f03642236fa11ef213df2134ba12f7dc4272f1740810203684436345898102040808191060d122cdae8445508854b9f4d0889a113342233369a11334223380aa110ac06e10b5508854fa70999b2e4d0162202c455088ba11204081034422346cf8f40808131048b7e11e367e06684467020204c4122d384ccdaf08f932e94aa02c455088ba11202064419020407e11e362cd843049f80819106408101384ccd8b3610c12bc23e4cb9540d88819106204c440b89020405d0885cf1f81021422214edc23e4cd8b3610c122c22a94685e213ce2139aa12e51020405508854b9f8103342233370334223381015422153e9c2666cb934058880b115422408101e4221e367e0404e13336bc23e4cba52a80b115422408100d843049f8100d84304af08f932e56020644190204080dc23e4cd8b3610c122c22a94685ea13ee213ce2139aa12eaa1287514264aa3422668444d088da111f4223c84481034422346d02f4222ffa1365d03e84bb884e684222874f8f1f40b8881311036220644190205084450ea07109d5084450e4d843028d12dc23e2cdae8447d088f2112040d1088d1b40bd088bfe84d9740fa12ee2139a1088a1d3e3c7d5422202c49508896020644190102e20b3610c122c24a342af08f954e11b2e4d9c28449508880b1154222e8444d088da11102e2204c4122cd937d088f2112040fa1365d03884e684222874f8f3684440b888131048b7e11e36bc2267cb9540d88819106204c440b88da11134222e8442e4e02e8442f02040a1088a1d3e5d0885cf370899f362cd843048b08a8d0a96384cd0ce844bd08972113e4226c844d1088d1b3c8448102026844262cdc0809a1109957e11b2e7fe84d8f40fa136fa11ee2139a1088a1d3e5cbe5422202c455088ba11134223684440b888131048b364e040810284222874f8f40808131048b7e11e36bc2267cb9540d88819106204c440b890202e8442e4e0405d0885cf370899f362cd843048b08a8d0b3c25e96384ce384853c6844cd089020406e11f166e0405e11f2a9c2365c9b3850892a11204081017844cf972b0201b08609161151a152c7099a18102e4222e5f02040161151a16784bd2c7099c7090a78102384cd0c0d9088dbe84b8f4081f425c7a384ce384853f909ef909a3ee213ae2139a1088a1e450994509523
  have hit : verify 39 72057611217797121 72057611217862657 8600966742852319841 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_06s24 {v : Nat → Bool} {b : Nat} (g : Valid 72057611217797121 v b) (f : Fits v 72057611217862657 8600966742852450913) : False := by
  by_cases a : v 17
  · apply Lit3_06s25 g
    change Fits v (72057611217862657 ||| (1 <<< 17)) 8600966742852450913
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 17 = i) ▸ a
  · apply Lit3_06s28 g
    change Fits v 72057611217862657 (8600966742852450913 &&& ((2^64-1) ^^^ (1 <<< 17)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 17 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_06s22 {v : Nat → Bool} {b : Nat} (g : Valid 72057611217797121 v b) (f : Fits v 72057611217862657 8600966742869228129) : False := by
  by_cases a : v 24
  · apply Lit3_06s23 g
    change Fits v (72057611217862657 ||| (1 <<< 24)) 8600966742869228129
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 24 = i) ▸ a
  · apply Lit3_06s24 g
    change Fits v 72057611217862657 (8600966742869228129 &&& ((2^64-1) ^^^ (1 <<< 24)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 24 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_06s29 {v : Nat → Bool} {b : Nat} (g : Valid 72057611217797121 v b) (f : Fits v 72057611217797121 8600966742869162593) : False := by
  let c := 0x1101132022660444c0888811150220a04494089081110ce044bc08970113e0223c0447c0887cf3e5cbe1022214e94d022180441848110b0220b300883048b0928d0a548b60447c088f0113e0225c044bc0893811250224204443015022158101802218722c22a361022210a953af5cf8f1f2c08848110d02218044190150221581021022214e2c22a94c0220c0a344b708f8b4e11136b8111f0223c044f808970112f0224e044940890811108a04480601106402c0882cc0220c12361022210a953af5cf8f1f5408828112042044430204080f0110f3e5cbe1022214e960180441900b0220b300883048b0928d0abc23e553846d38444b9367b0113402234f808970112f0224e044940890811108a044810204080dc23e2cd93230202f08f93561112e56018044190204080dc23e4cd8b300883048b08a8d84088842a54ebd73c0447c088d8111302222044540890204084088853a58101802218722c24a34295224cb022120448060110640802c22a94c0220c0a344b70898b36b8111302222044224e022044230200b0928d44088442af089957e11b2e7fe84b8f6804468fb284cdb64044d808902040809c2226cb938102040561112e94ac08100c0220c1296040561112e2c24a54685f213d68db3022408102040161251a14a918101b847c5a70889b81017847caa708da708897279426ccf202266044810138444dc04e11b4e1112e4d9c0fa12efa11eca1336de427be4268fb884e68022286008861e4081020270889b2e4e040810158444ba52b0204030088304a5810158444b8b092951a17a84fb884f3884e68022286008863284db284cdd32a808970112f0224e044940890811108a0445408888112066044670203708f8b4e133364c8c08101e0221e367e0404e13336bc23e4d58444b9534088601106120442c089020406008861c9f810180221872dc23e4cd8b300883048b08a8d84088842a54ebfe0226c044d0088d1b3c0447c088d8110b022120448060110640802c22a94c0220c0a3448b81981119c0810200b0928d0a55384cc8b70859336b8112022044230200b0928d440884429580c0110c40f4088f580221872bc22a4df846cb9ffa1363d7425efae0225e0449c089281121022211408902040809c2666c99181017847c9ab088972b00c0220c81020406e11f266c5980441824584546c204442152a75f03602236fa11ef213df2134ba12f7dc4272c0110c3c5d0204080d8110d8d16260408102018044183448b36b81115022220442254b9f140882811202204423020407e11e367d1022112e94a8a044806011064081020405c0885cf1f362cc0220c1296018044190204081011022112e7cd8b300883048b092951a153022220444c0899811199522d8111f0223c044f8089b01134022346cf8f1f2c08848112018044190200b08aa5300883028d12dc23e2cdae0447c088f0113e0226c044d0088d1b3e3d01b842d384cd102211367d5022408101384ccda58100c0220c122c24a342c0561054e1334e11b22bc23e54b93e213ce21396008862a84b944081020220442254b9f81020404408844ba52b0204030088304a58100c0220c122c24a54685810206604466548c080f0110f1f8102040300883028d12dc23e2cdae04480f0110f404e1334408844d9f810200b0928d0b01384cd3846c8af08f952e4fa84fb884f3884e5802218aa12eaa1287514264aa3022660444c0888811150220a0449408894d022180441848110b0220b300883048b0928d0a548b60447c088f0112040d0088d1b40bc088bfe84d9740e2139a0088a180221874f8f1f2c08848110d02218044190203004430ea05004450c0110c39300883028d12dc23e2d38444dae0447c088f0112040d0088d1b40bc088bfe84d9740e2139a0088a180221874f8f1f540882811250222580601106402c0882cc0220c122c24a342af08f954e11b4e1112e4d9c204494088281115022220444c088d8111f0223c04481034022346d02f0222ffa1365d03884e68022286008861d3e3c7cb0221204412dc23e2cd9322b81113022360442c0884811048b364df0223c0448103e84d9740a0088a180221874f8f360442c0884811048b7e11e36bc2267d58444b9534088601106120442c088d8111f0222e0442ef0112040fa1365d028022286008861d3e5c0885cf1f80881108c0a0088a18022187503884ea8022286008861cb708f93362cc0220c122c22a342a58e1334338112f0225c044f8089b01134022346cf0111f02240810204081018022187234295224e0408100c0220c0a344b70898b3702022044224e04044088442af089957e11b2e7fe84d8f40fa136fa11ee2139a0088a180221874f972f94088281115022220444c088d8111f0223c0448102e0222e6d028022286008861d3e3c7cb0221204412dc23e2cd9322b81113022360442c0884811048b364e040810180221874f8f40804811048b7e11e36bc2267d58444b9534088601106120442c088d811202e0442f020406008861d3e5c0885cf1f810180221875028022286008861cb708f93362cc0220c122c22a342cf097a58e1338e1214f18113302240809c2226e02708da70889726ce10224a044810202b088972b020180441824584546854b1c26686040b8088b97c08100584546859e12f4b1c2671c2429e0408e1334303602236fa12e3d0207d0971e8e1338e1214fe427be4268fb884eb884e68022286008861e450994509523
  have hit : verify 39 72057611217797121 72057611217797121 8600966742869162593 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_06s21 {v : Nat → Bool} {b : Nat} (g : Valid 72057611217797121 v b) (f : Fits v 72057611217797121 8600966742869228129) : False := by
  by_cases a : v 16
  · apply Lit3_06s22 g
    change Fits v (72057611217797121 ||| (1 <<< 16)) 8600966742869228129
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 16 = i) ▸ a
  · apply Lit3_06s29 g
    change Fits v 72057611217797121 (8600966742869228129 &&& ((2^64-1) ^^^ (1 <<< 16)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 16 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_06s15 {v : Nat → Bool} {b : Nat} (g : Valid 72057611217797121 v b) (f : Fits v 72057611217797121 8600966742869228145) : False := by
  by_cases a : v 4
  · apply Lit3_06s16 g
    change Fits v (72057611217797121 ||| (1 <<< 4)) 8600966742869228145
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 4 = i) ▸ a
  · apply Lit3_06s21 g
    change Fits v 72057611217797121 (8600966742869228145 &&& ((2^64-1) ^^^ (1 <<< 4)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 4 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_06s5 {v : Nat → Bool} {b : Nat} (g : Valid 72057611217797121 v b) (f : Fits v 72057611217797121 8600966742869228401) : False := by
  by_cases a : v 8
  · apply Lit3_06s6 g
    change Fits v (72057611217797121 ||| (1 <<< 8)) 8600966742869228401
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 8 = i) ▸ a
  · apply Lit3_06s15 g
    change Fits v 72057611217797121 (8600966742869228401 &&& ((2^64-1) ^^^ (1 <<< 8)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 8 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_06s3 {v : Nat → Bool} {b : Nat} (g : Valid 72057611217797121 v b) (f : Fits v 72057611217797121 8600966742869228405) : False := by
  by_cases a : v 2
  · apply Lit3_06s4 g
    change Fits v (72057611217797121 ||| (1 <<< 2)) 8600966742869228405
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 2 = i) ▸ a
  · apply Lit3_06s5 g
    change Fits v 72057611217797121 (8600966742869228405 &&& ((2^64-1) ^^^ (1 <<< 2)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 2 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_06 {v : Nat → Bool} {b : Nat} (g : Valid 72057611217797121 v b) (f : Fits v 72057611217797121 8600966747164195701) : False := by
  by_cases a : v 32
  · apply Lit3_06s2 g
    change Fits v (72057611217797121 ||| (1 <<< 32)) 8600966747164195701
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 32 = i) ▸ a
  · apply Lit3_06s3 g
    change Fits v 72057611217797121 (8600966747164195701 &&& ((2^64-1) ^^^ (1 <<< 32)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 32 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
end Cert26.L3
namespace Cert26.L3
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_07s2 {v : Nat → Bool} {b : Nat} (g : Valid 72057611251351552 v b) (f : Fits v 72057611268128768 8600966747197750132) : False := by
  let c := 0x40810338a233265e040802c22a352c0802420c3200b08a8b086a50816040819d5119932f02040161151a9604012106190058454584352840b02040802c21a9420581020401210618102c081020090830c0a120408103386233265d0c0802c21a12584842a54ebe04081020401610d4a102b46d0204080bc22a4cb9ffa1363d7425ef972a8102067044664cbc0810191060d8100d10340802c22a34484186040b02040ce188cc9978108d10340846881a040161151a2420c3028481020672c4664cbc0810339e233265e040819df119932f02040cee88cc997810204081a67119932ed1b40810202f08a932e7fe84d8f3e5cbd3c0802c22a3600b08a8b08684961270a950c5095208102066144664cbc0810200b08a8d1812040161151b0058454584342250b02040cc688cc997810201834418546c0810202f08f932e56018344182c22a352858102066244664cbc08103332233265e04080f9b10f9e7d015362154cd8999b119932e34640802c21a5600b08a8b086a51210c0a10345095450900281020401610d4a102c0810200b086a508160408100584352840b0204081020408102584842a54ebd73e3c7e040802c21a102af08f952e4d9c081020401610d4a102b48103e84b8f6d09a3eca1336d142551424114204ca040810202f08f952e4d9c0810200b086840a96384cd0c0813c25e96384ce384853c509945095450904508123e213ce213ae2128661396611b66111661096211062108
  have hit : verify 39 72057611251351552 72057611268128768 8600966747197750132 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_07s4 {v : Nat → Bool} {b : Nat} (g : Valid 72057611251351552 v b) (f : Fits v 216172799327207424 8600966747180972916) : False := by
  let c := 0x102040ce288cc9978111110444244886881820c810204088888206151b0204080bc23e4cb958102222208182c22a352c4244886881a044444110058494584546890830c0816040819d5119932f02a22208a848950d103041902040815111040c2a3604081017847c9972b020544441030584546a5a848950d10340a88882200b0928b08a8d1210618102c08102e1a2060832040802c22a352c0b86881a040161151a2420c30205810205e3440c106408102f22208183605e3440d0200b08a8d1210618102c0810339e233265e04e3440d0271a2068100584546890830c0a120408128d103041902040ce188cc9978109110442244846881820c430200b08a8d802c22a2c21a12584842a54ebe0408100484186040b02040802420c3020581020683440c106408100584546a581a0d10340802c22a34484186040ad1b4081020090830c08160408100484186040b02040802c21a102958102040802420c3028466bc22a4cb9ffa1363d7425ef972a8102067044664cbc080888220122403440c10640810204081020405e11f26f972f4e5d29580d890191202220818360122403440d02022208802c24a2c22a34484186040b0204085f887cf3e8102040810911040c1a14ac29c4ce188cc9978448908d10342244846881a0408488820ac032108161151a2420c3028481020672c4664cbc0948882251224a3440c10640810339e233265e04e444113891271a2060832040819df119932f02f22208bc48978d103041902040cee88cc997817111045c244b86881820c810207c3440c10640810361a206083204081a67119932f03422208d0489a0d1030418d1b408101e1a206083204080f8d10304190204080a8d103041856040810331a20608319af08a932e7fe84d8f3e5cbd3c0810202f08f932e5604081020408103322233265cf9e7c2060b08a8d81004841860b08a8b08684961270a950c5095208102066144664cbc0202882040a2041902040804051040c2a3440a2408040510415804051040b08a8d181204081017847c9972b020101441030584546c0804051040c161151610d08942c08101f1a21f3cfa02a3442a98d1331a233265c61620c2c43468860d1081a208185468c2c45468902040810211a2214ef8f1f8198d119af08f932e54d1a218344206882060b08a8d4a1604080f8910f9e7d015122154c489989119932f02040ccc88cc997810203e6c43e79f4054d88553362666c4664cb8d810203e4443e79f405488855322266444664cb990868819020408102040ccd88cc9973e79f0d810202f08f932e2c21a56040961214e2c22a2c21a94484302840d14255142400a0408190d103041902040161151a960643440d0200b08a8d1210618102c0810331a2060832040802c22a352c0cc6881a040161151a2420c3020581020263440c106408100584546a58098d10340802c22a34484186040b02040802420c30284810204012106181424081020090830c0a120408100484186050902040802420c3028481020401210618142408102009083051812040810211a20608310c0802c21a12584842a54ebd73e3c7e04080a8d10304190200b086a5802c24a2c21a102af08f952e4d9c081020090830c081604081a0d103041902040161151a960683440d0200b08a8d1210618102b481020408102584842a54ebd740810202f089952e7fe84b8f6d09a3eca1336d142551424114204ca0408100484186040b02040802420c3020581020401210618102c08102040fa1365cf8f1f810200b086840abc23e54b936702040802420c30284810204a3440c10640802c22a3600b08a8b086840a96384cd0c08102040fa1363cf972f810200b086840b3c25e96384ce384853c509945095450904508123e613de213ce213ae21286611b6611166109
  have hit : verify 39 72057611251351552 216172799327207424 8600966747180972916 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_07s6 {v : Nat → Bool} {b : Nat} (g : Valid 72057611251351552 v b) (f : Fits v 72057611251352064 8456851559105117044) : False := by
  let c := 0x1c131382e20be0889c19138122703440dc0b138562408102040fa1365cf8f1f81c67119af08f932e560408102e84bdf2e550204b093a18a12a402c22a9448418284184c2162380a270344e0489c191204081c3f10f9e7d03856215e1389c67119932e4c216206702c4e1589020408103e84d973e3c7e0719c466bc23e4cb9581c43110c08102040fa1363cf972f961214e2c22a94484302840d14255142400b836270644e0489c0d1204081c3f10f9e7d03856215e1389c67119932f142551424008304190204080bc23e4cb9581c0d1030b08a84810200b08a840d14255142400a0408a12a4102284aa2848010b08a8b082253610c0a4c2164c21037a8a275044ea189d4b13a9e2757c4eae88b97a7e8589d2b120745c41703a3220c2610b105cac0e8b882e04012106184c216205845424b093854a85074144e8689d0913a3224081d43110a581d2b10af49c4eb388cc9972610b1033a16274ac48103a7a21e3f03ace2335e11f265cac0ea18886040eae88b97cb090a7161154a24218142068a12005d1b13a32274244e8689020750c44296074ac42bd2713ace233265e284801060832040ea188850408100584542068a12005020450900216115161044a6c218149842c984206c44c488b882e2222446448848910d10340810202f08f932e56040fa12e3c2c22a9448418284184c216220262405c41701112032240244806881a040810207d08f2e5e9d2c081017847c997161252a2420c1420c2610b110931212e20b84889099121122423440d08b121562408103e84b8f1f819c3119af08f932e5448418284184c2162252624a5c4172911253224a244946881820c2610b113931272e20b9c8893991271224e3440c1061308588bc989797105de444bcc8978912f1a20608309842c44081020665c4664cb8b8102040810331a233265c304184c21623e84dbe847972f4f00b1620b8060b106130858880a97105c054c88309842c44080bc23e4e04081f425c78fc0ccb88cd7847c98b81017847c9c08103e84b8f1f81999119af08f93184c21620b958103e84b8f4081f426cba07d09b7d0971e170081a2068103e84b8f090830c2610b102c22a125849c2a5428090a2161441640510c0a20814414288a851204081f425c78fc0cc288cd7847c9972b02042144429e07d09b7d0971e161154a1420c2610b1048d10b1a20b2068860d106130858881034122346d0204081089110a54ebfe84d9740810202a2442a4cb9ffa136fa12e3c61310c2e20b810204081a67119932ed1b4081020408103386233265d0a54ebfe84d9740810202f08a932e7fe84dbe84b8f1308588190207d09b2e81f426df425c7a040fa1365d03e84dbe84b8f4080f2f10f2e8103e84d9740fa136fa12e3c7e0407938879740819bd10f3681f426d9bd10f2e66bc23e4cb95810207d09b2e4302040fa1365cbe584853c08102040812c2429d9932e7fe84dbe84b8f0b08aa51210c0a103450900288d8901b1213624a6c49cd8979b1207d09b7d08f2e5e9d2a14068510d1a21a244081a2848014464480c890991253224e644bcc8903e84dbe847972f4e950a03028860d10345090028020510140810204081f426cb97a74a8440a202410204080a8910a932e7fe84dbe84b8f443448068908d1251a24e344bc68902040cc688cc997fa136fa11e5cbd3a5428204081020699c4664cbb46d020408102040ce188cc99742953affa1365d0204080bc22a4cb9ffa136fa12e3d1424008304190200b08a84810058454240810202f08f932e560423440c2c22a110a0810040a2042b0204080bc23e4cb958103e84b8f0b08a840d142400a040812c24e850408103e84b8f068a120042c22a2c20894d8430293085930840d7d02040802c22a9428481020665c4664cbc02c6881a04081017847c9972b020425c4429c58455285082e0408100584542250b02040ccc88cc9978102040cc688cc9970d0200b08aa5121060a10613085888102040810331a233265c304190200b082253610c0a4c2164c21037a84faa84ba284822840953a8898951312e2625e4c49c989021262218100584542424c442152a75eb95404c48498902040b8988b97a781005845424b093854a86284a90445c4a8b8971712f2e24e5c494b89097110c0810202f08f932e56040f213d682c22a1212e2210a953af5caa02e2425c494b8939712f2e25c5c45cbd3c0810202f08f932e56040f213d682c22a125849c2a54314254805c4444a888971112f2224e44481091110c0802c22a121222210a953af5caa022242444810205c4445cbd3c0802c22a125849c2a5431425482232254644b8c897991273224084c888604081017847c9972b099110854a9d7ae55019121322408102e3222e5e9e04081017847c9972b2c24e152a18a12a4102040810204224442953af5caa040810205c2445cbd3a543142548221a254344b868978d1271a24a34484688852a75eb95403448468928d1271a25e344b8688b97a74a86284a90068102284a90408114254820408102284a901e3f020408a12a40cd7847c9972b020408102584853af5caa04096127431425480584552890830508309842c4121442c2882c80a218144102890204080bc23e4cb95810210a2214e2c22a94284184c2162091a2163441640d10c1a20c2610b1103d1223d81b0911b7909eb430988617105c0810207b9c4664cbbd8102040db388cc9976de427ad09842c40c8103c84f5a4081e427ad20408103c84f5a1e3f02040f213d68cd7847c9972b02040f213d68860408103c84f5a2e5f2c2429c5845528908605081a284aa2848014081020408109b110a54ebd72a81020408171b1172f4e950c5095208100d122040d14255142400a040810204084c88852a75eb95408102040b8c88b97a74a86284a9040306881a284aa28480140102880a040810204224442953af5c2051012a8102040817091172f4e950c509508144048221a254344b868978d1271a24a34484688852a75eb95403448468928d1271a25e344b8688b97a74a86284a9040810207b9c4664cbbd8102040db388cc9976de427ad2284aa28480106083204081017847c9972b020408a12a4018584542408100584542068a12a8a12005020450952081142551424008584545841129b086052610b261081b0206c4c46c7a06c5c46d0204080bc22a4cb9fd8b88d8f0b81036222363d0206c6446c7a04081b0d11b1e0d0200b08aa5121060a106130858881009842c440804c21622040804c21620640802c22a94484302840d14255142400a0408a12005020450900281022848014081022840902181005845424b090854a9d7c0ba12f8a1208a10255f426df423cba0408a1200503636236fa11e5d020450900281b1911b7d08f2e81036122363d03612236fa11e5d0206c3446c7a06c3446df423cba040fa12e3d14255142400830419020450900281f426df423cba040fa11e5c2c22a2c20894d8430293085930840df213df21347dc4274f38ca2719c4e1389c131382e20be0889c19120703440d0200b09295121060a10613085882e4d9f1b44e3488d20705c41702040802420c1420c2610b11b4268fb284cdb706c4e0c89c091381a2060832040ca1336d00584545841129b086052610b261081b02040f213d68da04081017847ca97279426ccf22e26c5c48102040161154a1427909eb46d9971132e24080f1710f1f810200b092840abc23e54b93ca136662e04081e427ad1b40810202f08f952e4f284d99c08103c84f5a3681020405e11f2a5c9e509b338103284d99c08103c84f5a3681020405468854f97279426ccc340810202f08f932e56040961214e2c22a9448418284184c21622040ca136670206509b338103284d99c08103c84f5a3681020405468854f97279426ccc304190200b08a84802c22a2c20894d8430293085930840d81009842c4402610b261081b0201308588804c2164c210360402610b11009842c984206c081017847ca8b8102040121060a10613085888100d8430293085930840d2e4d9c0804c21037e84bbe847b284cdb7909ef909a3e7902040810058455285082e040810048418284184c216220403610c0a4c2164c21037a84fb884f3284db284cdd45095450904508132a0989417105d06c4a0c894091281a24081443110a5810204081443110a54ebd750f44a1f887cf3ea178942b10ad09c4ce888cc9978a132041820ca22894051281a2408102040819d1119932e7cf3e1611508181408102040161042a5c9b381034a22347d94266da284099408140d103028103284cdb450813216115161044a6c218149842c6c08103326233265e0123440d0204080bc23e4cb9581021262214e2c22a94284810202a5c42a152c0810204081020685c468d9f1e3e942954cb89997119932e58910b1a2062c588a971204081020685c468d9f1e3f0332e2335e11f265cac084b888605e5c45f097110a7161154a1420b81020666c4664cbc08103332233265e04081989119932f0203e3443e7a02a3442a98d1331a233265c304190200b08a84802c22a2c20894d84302930858daa12e8a1328a1025502040cc988cc9978048d1034081020408103e84d8f3e5cbd3a5810202f08f932e2c24a54284810203e5c43e79f408102040810204081f426cb97a77c78fa50a5532e2665c4664cb962442c68818b1624a5c49cb8979712e2e24081a1711a368102040ccb88cc9973ff426c79f2e5e9d2aa5c4810204081f426cb9f1e3f0332e2335e11f265c58494a85082e0408199b119932f02040ccc88cc9978102066244664cbc08101f1a21f3cfa02a3442a98d1331a233265c304190200b09295802c24a2c22a10d84302930858d8a1328a12a8a102821214102040ce288cc997810221a206090204080bc23e4cb958110d1030b08a844a1604081985119932f0040a204802051024081017847c9971028810aa50b0204054688542a58102040810204084688853be3c7d2852a98d1331a233265e04080f8910f9e7d015122154c489989119932f0204081020662c4664cb9f3cfa04080fab10f9e7d020408103e84d973e3c7e04081020673c44ebd73e66bc23e4cb95810204081020670c4664cb9f3cf90c08102040fa1363cf972f961214e2c22a942840c0a0408100584542250b02040802c22a1128581020401611508942c081020408102040961210a953af5cf8f1f810200b082250abc23e54b9367020408100584542250ad2040fa12e3db4268fb284cdb4508132a212aa21202610d2610b2210c11c4279c4274a23262664c44c98902040810282622874f8f1f810200b092840abc23e54b93670931252624081020264c4267cb958102826228742c22a102a58e1334302040810282622874f972f810200b08a840b3c25e96384ce384853c65c4ccb889971172e23e5c478b890282e22881f425d4171143a7c78faa5c481297112c0814171143a1612508157847ca9726ce12e24a5c42c588a97120265c42702040814171143a7c7932e2133e5cac0a0b88a204081f425c79f505c450e8584542054b1c2668672e25e5c4b8b890282e22881f423d4171143a7cb97ca5c481020404cb884cf972b020505c450e8584542059e12f4b1c2671c2429c5c0810204054d8854f9726ce04a6c44b1c2668604094d88957c7099c7090a7810204080a9910a9f2e4d9c094c8896384cd0c081299112af8e1338e1214f0204081015122153e5c9b381289112c7099a181025122255f1c2671c2429e31a2663444c6890151a2158102040a0688a1d3e3ca8d10a9f2e4d9c23449468896384cd0c09468896040810281a22874f974a3444abe384ce38485386083204084588853c0810ab110a7810204081c4250e9f1e3f02047090b35e11f265cac081089110a7810211a2216702384ce11a2214e1858454240811c26686047099c7090a716115161044a6c218149842c6f0444e888902047099a181f426df425c7a040fa12e3d1c2671c2429df3ae0c89d19120408e1334303e84dbe84b8f4081f425c7a384ce384853be75c091381a20681020405e11f265cac0811c2429c5845528908305e8489d0d10340810202f08f932e560408e1214e2c22a94484182c081f425c7a047099c7090a78102384cd0c0fa136fa12e3d0207d0971e8e1338e1214e1a040fa12e3d0207d0971e810207d0971e3f02047090b35e11f265cac0811c26686047099c7090a7161154a2420c15f3a0832040810202f08f952e4d9c0810200b08a840a96384cd0c0813c25e96384ce384853f109d11086282610d2610b1102047099a1810204080bc23e54b936702040802c22a102a58e133422e0408e1334302047099a18102047099a10d0200b09295121060a1061308588810204f097a51702040802420c1420c2610b111c2671c2429e0408e1214f02047090a78102384853c0811c26686047099c7090a70c10640802c22a1200b08a8b082253610c0a4c2164c2103604081f425c785c081020090830508309842c440804c21622384ce384853c081020408e1214e1820c81005841129b086052610b261081be427be4268fb884eb884a1e45099450954509045081236611b66111
  have hit : verify 39 72057611251351552 72057611251352064 8456851559105117044 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_07s8 {v : Nat → Bool} {b : Nat} (g : Valid 72057611251351552 v b) (f : Fits v 72057611251482624 8456851559105116532) : False := by
  let c := 0x1c2313842210e1589c2f1387e270f44fb889c6d138d22346dc5d138be2713c4e2589c431204081c0d103041914204810a54ebe05d097c5090450812afa1365cf8f1f2fc0b13836270644e08882060d8102284a90408a12a8a120042c21a96040121061902284aa2848010b0928b08684561170a8c2205784e2719c467c2f1387e270f44fb889c6d138d22346d02040810204b082a75e950a0817425f14240abe84d973e3c7d384ccbf0144e0689c09120719c467020408103e84d973e3c7d384ccb8c81c1b106c0809c2665c5843528908605081a284aa2848012308aa308813e9189d2110874ac4e9789d3f13a7a21e3e5e04081d111040c1b02045090021610d4b0204509002161251610d08ac22e1518440af5144ea089d4313a962753c4eaf89d5d1172f4f02040e88882060d81004841860b08684961270a950a0e8289d0d13a12240eb388ce040e9e8878fa7099971903a3620d8101384ccb8b086a51210c0a1034509002461154611027123120462428c4951893a312f46240fa136fa11e5cbd3c08101122208183604012106182c21a125849c2a5428110a222344444890207d09b2e81f426df425c7864044d8836040fa12e3c2c21a94484302840d142400a242240844850892a11274225e84481020203440c1067d09b7d08f2e5e9d0162206c440c888111040c1b0101a20680811104090830c1610d092c24e152a1408051101a22024481034422346d02040810a1110a54ebfe84d974080ba110b9ffa136fa12e3c310162206c41b02042844429e07d09b7d0971e1610d4a24218142068a1200442256240ac4855892ab1275625eac481f426df423cb97a74a8502a14454688a8912040fa1365d03e84dbe84b8f0c081a28480144bc4817890af1255e24ebc4bd78903e84d9e5e21e5cbd3a5428170a22e3445c4890203cbc43cda07d09b3cbc43cb86040d142400a27e240fc485f892bf1277e25efc4810203e3440c1067d09b2e5e9d2a140f8511f1a23e244810347e2346d02040810bf110a54ebfe84d970c081a284801408102040810205e3440c1062f4e950a08102040806421a206040d142400be84dbe84b8f1f2f020450900281022848014081142400a0408488885040206881a284801081836040812c24e850408103e84b8f068a120042c21a960408100484186214102009086068a120042c24a2c21a115845c2a308815893899c5119c4bc489f8903e84dbe84b8f1f4e1332f027133822338178903f1207d09b7d0971e3e9c2665e14e2670c4670af1217e240fa136fa12e3c7d384ccbc0ce588ce04081f425c78fa709997819cf119c08102e9e22e3c7d384ccbc0cef88ce04081f426c78fa7099978101384ccbfd09b7d08f2e5e9e0404e1332f02027099978101384ccbc0cc888ce04081f425c78fa70999710306c08101384ccb86810202709997102420c305843424b093854a85026144cc288cd70a23e14481f426df425c78fa7099974c68998d119ae3447c68903e84dbe84b8f1f4e1332f03312233810207d0971e3e9c2665e040fa12e3d0207d09b2e81f426df425c799c080f2f10f2e8103e84d9740fa136fa12e3c7d384ccb8c8101384ccbc0ccd88ce04081f425c78fa7099971b02040fa12e3cce04081f425c78fa7099971610d4a24218142068a120048c22a8c2204df4081020090830c0a12040810202044410306854b0101a2068080d10340802c24a344841860508420408102040786881820c3c7cbc0802c21a115845c2a3088158102040802420c30284670204081020090830c0a10f1f4e1332e8c22a8c2204fa84faa84ba284822840953a8918952312e4625e8c49d189021462218100584342428c442152a75eb95408c48518902040b9188b97a781005843424b093854a86284a90221444468902040f213d68320401610d4a24218142068a12a8a1200512112a4225c844bd0893a1125422428444302040408882060d81004841860b0868485088842a54ebd72a810890a11254224e844bd0897211172f4f02040408882060d81004841860b08684961270a950c5095204028880d11012240f5088f606c8446de427ad064040d8836040850888538b086a51210c0a10345095450900221020408102042ac442953af5caa040810205cac45cbd3a5431425482040810207909eb4181034509545090028102040810215e2214a9d7ae55020408102e5e22e5e9d2a18a12a41020408103c84f5a0c081a284aa284801408102040810bf110a54ebd72a81020408173f1172f4e950c509520810204081e427ad06040d14255142400a27a254f44b9e897bd1277a24af4485e88852a75eb9540f4485e892bd1277a25ef44b9e88b97a74a86284a903c14478688f091207af447b0367a236f213d68302068a12a8a1200478f9781022848014081142400a0408a1200502045095208114255142400840c1b020450952081142551424008584352c0802420c320450954509002161251610d08ac22e1518440ac08102040810214e2210a953af5caa04081025849c2a543142548338a267544cee899df1339e240ce188860401610d092c242152a75eb9567044ce18902040cee88b97a781005843424b093854a86284a903381020408102042bc442152a75eb9540810204b093854a86284a90408102040810217e2210a953af5caa04081025849c2a543142548227a254f44b9e897bd1277a24085e88860401610d090bd110854a9d7ae5503d1217a2408102e7a22e5e9e0401610d092c24e152a18a12a4078fa70999781985119c080f0510f1f4e1332f0331a2338101e1a21e3e9c2665e0404e1332f02040f213d68ce0408103c84f5a1e3e9c2665c6408101384ccb8d8101384ccb8b086a51210c0a1034509545090024611546110270206c8c46c7a045095450900281022840956c8c46df423cba06c8446d0202e8442e7f6422363d020408024218142068a12a8a12005020408102584842a54ebe045090450812ad9088dbe8479710810228480140d9588dbe847974081142400a06cbc46cf2f10f2e81b3f11b408114204ab67e2365d0204509002fa136fa12e3c7cbc08102040fa11e5c2060d8103e847970b086a58103e847970b0928b08684561170a8c2205604081b6711b1e6702040fa1363c7d384ccbc0810200908605081a284aa284801408102040961210a953af811424114204abe84dbe847972308aa308813f213df21347dc4274f384627084421c2b1385e270fc4e1e89038ce23381b426994266d9f1e3e5e0401610d4b00584945843422b08b85461102bc271385e270fc4e1e89c651207d0976d09a367c78f97810204012106181426509b2708bb346115461102703d4623d8103284cdb7909eb4f1089ea111ee88448102040121061814265099b6f213d6842040f213d690207909eb48103c84f5a40f5e88f6040ca1336de427ad0f1f2f0200b086a5802c24a2c21a115845c2a308815810207909eb46d02040f213d68da04081e427ad1b64f44d9e8902040802420c30284f213d68d8f1f2f0207909eb4ca1364e117668c22a8c2204e0404611027011844d18440ac0cd08842040561170a8c2205602708ba308aa308813670202308815fa12efa11eca1336de427be4268f9e408102040121061814210810204081020090830c0a10f1f2e8c2204e040561170a8c2268c22057a84fb884f3284db284cdd45095450904508132a118942110850ac4a178943f1287a251144a028940d12812250644a0d88346040c0a06744467034a2234ca1336d14204c9f1e3e5e040a0c88306c08114204c8584352c08114204c8584945843422b08b85461102b4451280a250344a04894191283620d190283620d8101384ccb8b086a51210c0a10302a138942f1287e250f44ca88903e84bb4a22346cf8f1f2f02040802c21a94284ca1364e1176714204c918455184409a2444408884152222e4447c888f11122222101442068840910206050332223381a1111a65099b68a10264f8f1f2f02040802c21a103028103284cdb450813281022840990b0868b08225561170a81110815888884051081a21024420588691106c0cc888ce0408102042444429df1e3e9c2665c5843528508181264445c888f9111e2226444481f425da1111a367c78f9781020401610d08942e509b2708bb38a102648c22a8111081344c88819108446443028860d1030281999119c081a1911a3eca1336d14204c90322102b11910c0a2183440c0a0408102040d0c88d1b3e3c7cbc0ca1364e1176714204c9184550322102711b10d0a21a3440c0b2362666c4670343623481010362102ba1b11a3eca1336d14204ca23621a1443468818140810204081a1b11a367c78f97819426c9c22ece2840992308aa06c4204d1162202c42110b1050a20c2c40c0a0408102040d0588d1b3e3c7cbc0ca1364e1176714204c9016210271231110a2223440c0a0668c467020688c468fb284cdb4508132890888051101a206059211334223381a2111a4081f425c7b4422347d94266da28409910819c5119c081020408a188853be3c7d384ccbc0cc288ce0408102042144429df1e3e9c2665d31a26634466b8d11f1a23c3448108d110c08103e84d972f84688853be3c7d384ccb860502040d1388d1f368102068bc468f9b40810217e2214eda040d1e88d1b40810204b090a75eba07d0976d09a367c78f978102584853e509b2708bb38a102648c2204d2c081020407c6887cf3e0c0a040ca1336d14204c95845d1844d1844058494a851b1091040a20281989119c081a0911a3eca1336c205101328020510140809c22ecc40a202648c22a809108138868990d1331a23381a0d11a408080d10815d0688d1f65099b68102040810341a2346cf8f1f2f03284d93845d9a308aa0344204d940810202e8c42e7cf3e81017422173f0204081021422214a9d7ae79088fa1117422173e79f10810203eac43e79f408102040810af110a54ebd73e810217e2214b02042f44429604081034862214ad1b4081020402e18b42953affa1365cf8f1f2e8c22056040810337e21f3cf99c08102040fa1365cf8f1f4e1332e8c22a8c2204e284c81064458880b10840142880a0404e117662851013240588409c0442880a040ca1336c885101328908880510140cd088ce040d1088d1f65099b640288099108101384ccbc0cc288ce0408102042144429df1e3e9c2665c140810204081b4268d9f1e3e5e06509b2708bb38a102648c2204d2c08114204c95845d1844d1844058494a89083053210d0830440810200b086a50a12040810103220c1a152c0406881a040802420c306c0810a1110a71610d4a1421081020408102040d0688182346cf8f1f2f0200b08684561170a8c22056040810200b086a50a119c0810204081020401610d4a142346cf8f1f4e1332e8c22a8c2204ea84ba88422284ca2840954081020090830c0a1204081017422173e79f40406881a0203440d0200b0928d12106181421081020408103e84d973e3c7cbc0802c21a115845c2a3088158102040802420c3028467020408103e84d973e3c7d384ccba308aa308813a21088a1328a12a8a1028212141c4279c4274a23462668c4670a3125462408102040e213a502060d81004841860b086840a96384cd0c08102040e212874f972f810200b086840b3c25e96384ce384853c6844cd088ce14224a8444058881b1103222044481020405d0885cf9e7dc4274a040c1b0101a206810207109d28102420c30584342054b1c2668674225e844b9089020408100c843420c10a207d08f710943a7cb97ca844810204081c4274a040c1b020090830c1610d0816784bd2c7099c7090a72103356233812ab112c7099a18103884e9447099c7090a7819af119c09578896384cd0c081c4274a2384ce384853c0cdf88ce04afc44b1c26686040e213a511c2671c2429e066f44670257a2258e133430207109d288e1338e1214f02047099a1811c2671c2429e0408e1334302384ce384853c0811c26686047099c7090a78102047099a11b020408e1334218c8434240806421a12384ce3848538c10a20408e1214ff426df425dc4250e9f1e3e5e04084588853c08109b110a781021322214f0204081f425c79f3a8102384853f109d2810306c0811c26686047099c7090a71610d4b020408468885386810207109d28102420c30584945843422b08b85461102b1a71214e24a9c4810204081c4274a040c1b020090830c1610d08152a1810204081c4250e9f2e5f020401610d0816784bd2c7090a78d7890af1255e2408102040e213a502060d81004841860b086840a950c08102040e212874f972f810200b086840b3c25e96384853c6fc485f892bf12040810207109d2810306c0802420c30584342054a8604081020710943a7cb97c08100584342059e12f4b1c2429e37a242f4495e89020408103884e9408183604012106182c21a102a5430205cf445cbe040802c21a102cf097a58e1214f020408100584342054a860409e12f4b1c2429e040810200b086840a950c0813c25e96384853c081020401610d08152a18102784bd2c7090a78102384853c0811c2429e04084588853c08103e84d9721813c25f1c2429d2851b02040802420c152a18100484182c7090a73210d08304288102384853fd09b7d097710943a7c78f978102040fa12e3cf9d408102019086841823884e9447093c7090a708bb346115461102702047099a1811c2671c2429e0668446702040802c21a102a58e133430204f097a58e1338e1214e420408e1214f02047090a78102384853c0811c26686047099c7090a73c7cbc0802c21a9600b0928b08684561170a8c220560408e1214f02047090a78102384853c081020401610d08152a18102784bd2c7090a73c7cbc08e1278e1214e117668c22a8c2204e0408e1214f0207d0971e811c2671c2429c840810207d0971e3e5e0401610d08ac22e1518440ac0810207d0971e3e5e047090a708bb3461154611027e427be4268fb884eb884a1e45099450954509045081236611b
  have hit : verify 39 72057611251351552 72057611251482624 8456851559105116532 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_07s10 {v : Nat → Bool} {b : Nat} (g : Valid 72057611251351552 v b) (f : Fits v 72057611385569280 8456851559104985460) : False := by
  let c := 0x70dc4e0b882f87e270f44fb889c6d138d22346d02040810204b082a75e950a0817425f14240abe84d973e3dc2f13856240810382220818360408a12a402c21a9604012106182c24a2c21a102957e11e2fc051381a2702448102040fa1365cf8f40e158855f8478b8c810058434ac0161151610d4a24218142068a12a8a12004dc2167f84e2719c467c2f13856240810382220818360408a12a402c21a9604012106182c24a2c21a102954e1332fc051381a27024481c67119c0e158855384ccb8c810058434ac0161151610d4a24218142068a12a8a12004dc23edc2164fa6e2745c417d4513a822750c4ea589d4f13abe2757445cbd3c0802c22a3600b08a8b08684961270a950a0e8289d0d13a12240e9e887a074ac42afc23c5c640802c21a5600b08a8b086a51210c0a10345090026e10b3fd4513a822750c4ea589d4f13abe2757445cbd3c0802c22a3600b08a8b08684961270a950a0e8289d0d13a12240eb388ce074ac42a9c2665c640802c21a5600b08a8b086a51210c0a10345090026e11f6e10b271371206e242dc495b893b712f6e240fa13679b887972f4f0200b08a8d802c22a2c21a125849c2a54281b0a2363446c4890203cdc43cda07d09b3cdc43cb8640802c21a5600b08a8b086a51210c0a103450900288b890171212e24a5c49cb89797120408058d1030419f426cf1710f2e5e9e0405cb885cac0805911040c161151b020090830c161151610d092c24e152a14058510b1a21624480f1710f40d0b88d1e2e21e6d0204081097110a54ebfe84d9e2e21e5c3201a5c41b0172e2171610d2b020425c4429c584545843528908605081a2848010b89f8903f1217e240810207d09b2e5e9e0401610d092c24e152a140f8511f1a2408103e84d970c81005843528908605081a28480144bc4817890af120408103e84d972f4f0200b08684961270a950a05c288b8d1204081f426cb8640802c21a94484302840d142400a256240ac4855892ab1275625eac4810202a3440c1067d09b2e5e9d2a140a851151a22a24481034562346d02040810ab110a54ebfe84d970c081a2848014081142400a0408a1200502045090028102122221410081a2068a120042060d810204b093a1410204084688853868a120042c21a960408100484186214102009086068a120042c24a2c21a102952f0204081025849c2a542820408100484302840d142400be84dbe84b9f845cf370859f893899c5119c4bc4895890200b086a5802c24a2c21a102954e1332f027133822338178902b12040161251b0058494584342052a9c2665e14e2670c4670af121562408102122208183604012106182c21a102954e1332f03396233812ab10aa709997819cf119c09d58855384ccbc0cef88ce05eac42a9c2665e0404e1332ff426df423cb97a78102027099972b0204080f1110f2e1030584546c0802420c30584545843424b093854a85026144cc288cd70a22a1448100584342401610d161044a14aa7099974c68998d119ae3445468902040206882060d810211a2214e2c21a942954e1332f0331223380a8910aa7099978101e4e21e5d02066f443cda07d09b66f443cb99c080f2f10f2e8101e5621e6d03e84d9e5621e5c55384ccb8c810203c6c43cb86c0809c2665c58434ac0812c2429c584545843528908605081a2848013708fb7085937d02040802420c3020581020163440c106408100584546a58058d10340802c22a34484186040a2e04081020090830c0814f40810200b086840a55f8478bb70859f8102040802420c302056702040802c21a102954e1332edc23edc2164fa84faa84ba284822840953a89b8953712e6e25edc49db890216e221810058434242dc442152a75eb9540dc485b8902040b9b88b97a781005843424b093854a86284a90361446c68902040f213d68320401610d4a24218142068a12a8a1200511712a2e25c5c4bcb893971252e2425c4430200b08a8d802c22a2c21a1212e2210a953af5caa02e2425c494b8939712f2e25c5c45cbd3c0802c22a3600b08a8b08684961270a950c5095202c28858d10b12240f4b88f606c5c46de427ad0640802c21a5600b08a8b086a51210c0a1034509545090021702040810204085f88842a54ebd72a8102040961270a950c50952089e8953d12e7a25ef449de890217a221810058434242f4442152a75eb9540f4485e8902040b9e88b97a781005843424b093854a86284a901e81020408102042bc442152a75eb9540810204b093854a86284a90408102040810ab110a54ebd72a81020408172b1172f4e950c509520810204081142548040c1b02045095201610d4b020090830c161251610d0814abf08f1780f0510f40810200b082250a55e0a21e2f01e1a21e81020401610d4a14abc3443c5e0407848878bc08103c84f5a1e810207909eb42afc23c5c640802c21a5600b08a8b086a51210c0a1034509545090026e10b3f02040810204085388842a54ebd72a8102040961270a950c509520ce2899d5133ba2677c4ce7890338622181005843424b090854a9d7ae559c11338624081033ba22e5e9e0401610d092c24e152a18a12a40ce0408102040810af110854a9d7ae5502040812c24e152a18a12a41020408102042ac442953af5caa040810205cac45cbd3a543142548204081020450952010306c0811425480584352c0802420c3058494584342052a9c2665e0661446702040802c208942954e1332f0331a23381020401610d4a14aa7099978101384ccbc08103c84f5a33810207909eb42a9c2665c640802c21a5600b08a8b086a51210c0a1034509545090026e11f6e10b2702045095208114255142400a0408a10255b3711b3cdc43cba0545c45502040812c24e152a18a12a41020408024218142068a12a8a12005020408102584842a54ebe045090450812ad8b88d9e2e21e5c2e06cfc46d020450812ad9f88d9740d9788da0408a10255b2f11b2e81b2b11b408114204ab6562365d0204081036222365c2060d8103e84d970b086a58103e84d970b0928b086840a54bc081142400be84dbe84b9f845cf370859f8102045095206702040802c21a102954e1332f020408024218142068a12a8a12005020408102584842a54ebe045090450812afa136fa11e5cdc23edc2164fc84f7c84d1f7109d3ce1b89c17105f1944e3388ce071a44690203f08b9eda1347d94266d9b842cff09c4e1789c2b138ca240802c21a9600b0928b086846c14a9781020401210618102e509b2708bb36e11f6e10b2703d6e23d8103284cdb7909eb4f0b89e9711ee85c481020401210618102e5099b6f213d682e040f213d6903d7a23d8103284cdb7909eb43d0207909eb48103c84f5a40802c21a9600b0928b086840a55f8478bb70859f810207909eb46d02040f213d68da04081e427ad1b40802c21a1207bb447b0200b08684f213d68d82952f0207909eb4ca1364e11766dc23edc2164e0406e10b2701b844db842cfc0ccb882e0407e1173cdc2167e03708fb7085a708b93670203708593fa12efa11eca1336de427be4268f9e40810204012106181028b8102040802c21a102952edc2164e0407e11e2edc226dc2167fa84fb884f3284db284cdd45095450904508132a1b89417105d1144a028940d12812250644a0d8834640802c21a5600b08a8b086a51210c0a10302ca8899d1119c0d2888d20407e1173da5111a3eca1336d14204c9b842cfd1144a028940d12812250644a0d8834640802c21a5600b08a8b086a51210c0a10302a138942f128562654448100584352c0161251610d08d82952f02040802c21a94205ca1364e1176714204c9b847db842c9b64442c8882e222210144206884091201a4441b0203f08f171610d2b0202e4442e7858454584352850818164444cc888ce068444690203f08b9ed0888d1f65099b68a102645911059f888884051081a21024480691106c0809c2665c58434ac081091110a7161151610d4a14206049911172222a444c88890206844468fa00b0868b082256c14a9781020401610d08942e509b2708bb38a10264dc23e591105936cc88617105c46443028860d1030281999119c081a1911a3eca1336d14204c8c2e20b3f11910c0a2183440c0a040810204081a1911a3e6c942952f03284d93845d9c5081326e11f30b882c9b66c434b882e23621a1443468818140ccd88ce040d0d88d1f65099b68a102646971059f88d8868510d1a206050202a6c42a5e06509b2708bb38a10264dc23e697105936c588dab11b5e2172b020363440c0a040ca1336d14204c8584552962c454b88b9710b9588b8858510b1a206050332e233810342e2347d94266da2840990b08aa5170200c2c40c0a040ca1336d14204c9f5623cac4810151a2060502065099b68a10264f8f4081020408138d113be5eb83028103284cdb45081327e11e2e560407e1173d0202e1442e7a02e3442f0204084688853be5c6885cf0605020407e1173cce040da1347d94266da2840990b08aa56e10b3f0200c2c40c0a0404e1176714204c954e266ac4819426d14204c99c0810206d09a3e6cca040810204e3444ebd73e0d1426409384ccb9581022862214f02042144429e04234443020408101e1a21e6cf972f8468885386050204081a2f11a3e6c5e06509b2708bb38a102642c22a95b847db842c9851ad8910b1220b80205101408194266d840a202645891059f8020510140809c22ecc40a20264dc23e5891059388688d8d10b1a20b8198d119c081a0d11a3eca1336c58d1059f810151a2152f03284d93845d9b708f96344164d9408102040810b7110a54ebd73e810212e2214b01e2e21eb8b897971272e24a5c484b88852a75eb9f0b8102040fa1365cf8f4081021562214a55f8478bb70859f810204081020670c442953af5cf99c0810204081021562214a9d7ae7c55384ccbb708fb7085938a132041a0406d7885cac080d8510132161154a58b1152e22e5c42e560161440502065099b62c2880990b08aa5170200a14404ca040810150a20264f8f408114204c9f8478b95810202e1442e781408194266da2840990b08aa56e10b3f0200a14404ca04080a85101326702045081324e1332e5604081085110a7050202708bb38a102642c22a95b847db842c989083053210d0830440810200b086a508160402c688182408100584546a5810048418640161151610d4a1028b810204081020401610d4a102b46cf8f40810200b086840a55f8478bb70859f8102040802c21a942056702040802c21a102954e1332edc23edc2164ea84ba88422284ca2840954081020090830c0816040810204a5c44a9d7ae7d020185c418360163440d0200b08a8d12106181028b8102040fa1365cf8f40810200b086840a55f8478bb70859f8102040802420c302056702040802c21a102954e1332edc23edc2164e88422284ca284aa2840a0848507109e7109d288db899b7119c2dc495b890200b08a8d802c22a2c21a102a58e13343020408103884a1d3e5cbe040802c21a102cf097a58e1338e1214f1971332e23384b89297120405cb885cac0810207109d281030584546c0802420c3058454584342054b1c2668672e25e5c4b8b89020408100c843420c10a203c5c43dc4250e9f2e5f29712040161151b0058454584342059e12f4b1c2671c2429c5c0cdf88ce0408100584342054b1c26686066f446702040802c21a102a58e1334302047099a18102384cd0c0811c266860408102384cd0851b02009083053210d083042881f426df425dc4250e9f1e819af119c0810200b086840a96384cd0c0cd588ce04aac44b1c26686040811c266852c0810207109d281030584946c0802420c3058494584342052afc23c5e0409e12f4b0204f097a58102040806421a106085103e84bb884a1d3e3d0204f097a58103884e94408102040e212874f972f802c21a2c208942957e11e2f1c2671c2429db842cfc69c4853892a712040161151b0058454584342054a8604081020710943a7cb97c08100584342059e12f4b1c2429e35e242bc495789020408103884e9408183604012106182c21a102a543020408103884a1d3e5cbe040802c21a102cf097a58e1214f1ab1215624aac44a860408101e5621e5cf9d408102019086841823884e9447090a781021162214f020426c4429e04084c88853c08102042444429df3a8102384853f109d2810306c08103884e9421813c25f1c2429c584352c0810211a2214e1a04081c4274a04090830c161251610d0814a978102040fa11e5cf9d408102019086841823884e9447093c7090a708bb36e11f6e10b2702047099a1811c2671c2429e0665c46702040802c21a102a58e133430204f097a58e1338e1214e2e040811c26684f40810200b086840a55f8478bc080fc23c5e384ce384853b70859f8102384853c0811c2429e0408e1214f0200b086a5802c24a2c21a102952f023849e384853845d9b708fb7085938102384853c0811c26686047099c7090a717020408100584342052a5e07d0973f08b9e6e10b3f020408100584342052a5e047090a708bb36e11f6e10b27e427be4268fb884eb884a1e4509945095450904508123
  have hit : verify 39 72057611251351552 72057611385569280 8456851559104985460 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_07s11 {v : Nat → Bool} {b : Nat} (g : Valid 72057611251351552 v b) (f : Fits v 72057611251351552 8456851558970767732) : False := by
  let c := 0x70cc4e998913312066242cc4959893b312f662408103366233265e03244410c891191a2060833e84dbe847972f4ec8b119562408103e84b8f1f819b3119af08f932e55936232644648882060b08a8d80c8d1034064888204841860b08a8b08684961270a950a064288c8d1191227ccc4d9989a3311a36b99897b31276624acc485988852a75ff426cb9e6623ecc480cab10ac0cd988cd784549973ff426df425c786322c464d88359562408103e84b8f1f819b3119af08f932e2c21a5604085988853c0fa136fa12e3c2c22a2c21a94484302840d1424009f408103366233265e03244410c891191a2060832040810192220818546c0810202f08f932e56040648882060b08a8d4ac891191a20680c911044016125161151a2420c30205ea13eaa12e8a1208a10254ea266254cc4b99897b31276624acc4859888604081017847c9972b020324441030584546c0802420c305845458434242cc442152a75eb9540cc4859892b31276625ecc4b9988b97a781020405e11f265cac080c911040c161151b020090830c161151610d092c24e152a18a12a40c851191a232244f1989eb311ee8cc4d9988dbc84f5a0c80c9b106c081017847c9971610d2b02042cc4429c584545843528908605081a284aa2848017ccc4d9988d9e6623ecc481020401610d0814ac0cd988cd784549973fb3311b1e64288c8d1204081b3311b1e190200b086a51210c0a103450954509002b99897b31276624081022840902181005843424b090854a9d7c0ba12f8a1208a10255b3311b7d08f2ef213df21347dc4274f3866264cc4d998902040646881820c810200b08a8d4b0191a2068100584546890830c0817c84f5a36cd988ca71195e23ecc47998878fb2ac48100584352c0161251610d08157847ca97279426ccf266266cc46538902040fa12e3c7e040802c21a102af08f952e4d9c0fa12efa11eca1336de427be4268f9e40810191a2060832040802c22a352c0646881a040161151a2420c30205ea13ee213cca136ca13375142551424114204ca86623244464c88c9b11916232ac489988c851191a2060593313366240810204ecc44ef97ae5e11f26ce068cc4690207d0971ed1988d1f65099b68a102645cac4cc464288c8d10302c99899b31194e232bc47d988f3313e6625ccc4bd989006861a1662214ebd73e3c7cb9367034662348103e84b8f68cc468fb284cdb4508132161154a146b22446468902042cc442960408102042cc442953af5cf3311f6621f3cf995e232ac42aca713366233265e284c810664588cab1226623214405020405e11f26ce040d1988d1f65099b664288099172b1331190a2028102040810204081021662214ebd73e3c7cb936702068cc468fb284cdb3214404c858455289083053210d083044080c8d1030480cab10ab29c4cd988cc997810203264418546c0810202f08f932e56032644182c22a352c0646881a040161151a2420c32040859888538b08a8b086a50816a84ba88422284ca284095408101f6621f3cfa032ac42aca713366233265e0408102040810202f08f937cb97a72e94ab26c464c88306b2244646881993224016125161151a2420c30205a21088a1328a12a8a1028212141c4279c4274a2366266cc465388caf11f6623ccc4e19894331192224081025662250a36040121060a6421a106085103e84dbe84bb884a1d3e3c7d95624095988960408103884e9408182c24a3604012106182c24a2c21a102af08f952e4d9c2cc495988c8b11956240653884e0408103884a1d3e3cbc2267cb9564d88c99119222408102040653884cb9f3cfb884e9408182c22a360323440d02040e213a50204841860b08a8b086840a96384cd0cecc4bd98973313866250cc46488902040810207d09b1e2e5428d810048418299086841821440fa136fa11ee212874f972f959890204080bc2267cb958102040e213a502060b08a8d81004841860b08a8b086840b3c25e96384ce384853c6cc4cd988ca7120407998878fc08100584342055e11f2a5c9b3859892b312040161151b0058454584342054b1c26686040b9988b97c08100584342059e12f4b1c2671c2429e0408e1334303666236fa12e3d0207d0971e8e1338e1214fe427be4268fb884eb884a1e4509945095450904508123
  have hit : verify 39 72057611251351552 72057611251351552 8456851558970767732 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_07s9 {v : Nat → Bool} {b : Nat} (g : Valid 72057611251351552 v b) (f : Fits v 72057611251351552 8456851559104985460) : False := by
  by_cases a : v 27
  · apply Lit3_07s10 g
    change Fits v (72057611251351552 ||| (1 <<< 27)) 8456851559104985460
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 27 = i) ▸ a
  · apply Lit3_07s11 g
    change Fits v 72057611251351552 (8456851559104985460 &&& ((2^64-1) ^^^ (1 <<< 27)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 27 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_07s7 {v : Nat → Bool} {b : Nat} (g : Valid 72057611251351552 v b) (f : Fits v 72057611251351552 8456851559105116532) : False := by
  by_cases a : v 17
  · apply Lit3_07s8 g
    change Fits v (72057611251351552 ||| (1 <<< 17)) 8456851559105116532
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 17 = i) ▸ a
  · apply Lit3_07s9 g
    change Fits v 72057611251351552 (8456851559105116532 &&& ((2^64-1) ^^^ (1 <<< 17)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 17 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_07s5 {v : Nat → Bool} {b : Nat} (g : Valid 72057611251351552 v b) (f : Fits v 72057611251351552 8456851559105117044) : False := by
  by_cases a : v 9
  · apply Lit3_07s6 g
    change Fits v (72057611251351552 ||| (1 <<< 9)) 8456851559105117044
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 9 = i) ▸ a
  · apply Lit3_07s7 g
    change Fits v 72057611251351552 (8456851559105117044 &&& ((2^64-1) ^^^ (1 <<< 9)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 9 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_07s3 {v : Nat → Bool} {b : Nat} (g : Valid 72057611251351552 v b) (f : Fits v 72057611251351552 8600966747180972916) : False := by
  by_cases a : v 57
  · apply Lit3_07s4 g
    change Fits v (72057611251351552 ||| (1 <<< 57)) 8600966747180972916
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 57 = i) ▸ a
  · apply Lit3_07s5 g
    change Fits v 72057611251351552 (8600966747180972916 &&& ((2^64-1) ^^^ (1 <<< 57)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 57 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_07 {v : Nat → Bool} {b : Nat} (g : Valid 72057611251351552 v b) (f : Fits v 72057611251351552 8600966747197750132) : False := by
  by_cases a : v 24
  · apply Lit3_07s2 g
    change Fits v (72057611251351552 ||| (1 <<< 24)) 8600966747197750132
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 24 = i) ▸ a
  · apply Lit3_07s3 g
    change Fits v 72057611251351552 (8600966747197750132 &&& ((2^64-1) ^^^ (1 <<< 24)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 24 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
end Cert26.L3
namespace Cert26.L3
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_20s2 {v : Nat → Bool} {b : Nat} (g : Valid 35184376283137 v b) (f : Fits v 35184376283393 4568041642056691573) : False := by
  let c := 0x5a444b68890202d0831e81c4279c4272e9c28b58890202d0831e81c4279c4272e9c1109418810202b082912ab426cb423cb420c52d2a25a5c416442504423028d222506c48100d1a2063d03884f3884e5d3850c1b120403468818f40e213ce213974e0884a0c408101584d48955a1365a11e3468818a1a54434b882c884a0884605102c4a05890200c2c40cda0282c42830b1031e81006162063dc4279c4272e9c28605890200c2c40cda0282c42830b1031e81006162063dc4279c4272e9c11094182858858b105910941108c0a8102040e213974e14408103884e5d382212831a91135a224080b420c7a07109e7109cba70a356224080b420c7a07109e7109cba704425061ac0810207109cba70a204081c4272e9c11094184c889427120404c68818f40e213ce213974e14309c4810131a2063d03884f3884e5d3822128304d584d48c0d4a88d602654426ac26a4552e26a5c46a8971132e21356135222c884a088460540804423029684d96847968419584d558444a150a36040b8888b93c05a1362068818f40817511172780b426cb420c7a040be12e4f01684d968418f4080b420c7b884f3884e5d38510205cc445c9e02d09b2d0831e8102f84b93c05a1365a1063d0202d0831ee213ce213974e0884a0c40804425062040221283101584d5584148955a1365a11e5a106290205c5445c9e02d09b143440c7a02d09b2d08f143440c5205c5c45d020425c4428ee2e22e4f01f2e21f5a1362c68818f408100b162052255684d968478b1a206282c884a08846055b086afb49890205c4c45c9e02d09b123440c7a02d09b2d08f123440c517da5c4817171174081097110a3b8b88b93c07cb887d684d8b1a2063d020402c588148955a1365a11e2c68818a2f170202d0831e80b423cb420c52d84bcd84149842c6910941108c1108509810081a2063d0202d0831e810204080ac20a44ab57503d84d7884e9e38510202d0831e810204080ac20a44ab57503d84d7884e9e38221283102040561056a55684d96847968418a408050d1031e80b423c50d103148103d84f1ac05a1362c68818f405a1365a11e2c68818a0b221282211815020123440c7a02d08f123440c52040f613c6b01684d8b1a2063d01684d968478b1a206282c884a088460884284c080b420c520110941108c0a80442504423044214260405a1062900884a08846054022128221182210a130202d083148044250442302a0110941108c1108509810168418a4022128221181500884a088460884284c0804421425684796845168419b3274ee0402210a1302011085098100884284c05a1145a1066cc9d40e213a2210a221095103884e8884a08842888424c7309db8f613cf6135736c25f6c21af60402068819b405a1362068818f405a1365a11e2068818a4080b420cda02d09b2d0831e80b426cb423cb420c52040eec88edcc080b420c53884e5d71744e6e89ddd11db9810168418f405a11e5a10629c4272e974080b420c53884eb884e6c84b9e3831020143440cda02d09b143440c7a02d09b2d08f143440c520163440d0204081d4276e1d322c68819b407cb887d684d8b1a2063d020402c588148955a1365a11e2c68818a0b2211815020123440cda02d09b123440c7a02d09b2d08f123440c520163440d0204081d4276e1d322c68819b407cb887d684d8b1a2063d020402c588148955a1365a11e2c68818a0b221182210a130202d08314b213cb212ea2138221182210a22109516c27b6c25f6c21ab204022118150201108c0a81017847c9c0221282211814146c080bc23e4e0110941108c0ab610d5f020130858d22128221182210a130201108c0a80442304421426040e613b71ec279ec26ae6d84bed8435ec080442302a01108c110850980442304421444212a2d84f6d84bed843564081015844428d81008846055b086af8044250442304421426040f613c73015844558415adb097db086bd8100884284c02210a22109516c27b6c25f6c21ab17847d7844caad09b2d08f2d08a2d08317810081a2063d0202d0831e810168418f40e213ce213974e144080b420c7a0405a1063d03884f3884e5d38221283102040561116a55684d96847968418a408050d1031e80b423c50d1031481025849d0c05a1362c68818f405a1365a11e2c68818a0b221282211815020123440c7a02d08f123440c52040961274301684d8b1a2063d01684d968478b1a206282c884a088460884284c08044250620110941108c0a804425044230442142604022118150088460884284c080442302a01108c11085098100884a0c4022128221181500884a088460884284932301684d9684796841958444a159613596127961210b0202f08f938044250442302a0110941108c1108509810158445ac056135561110abc23ebc22655684d9684796845168418bdb09edb097db0965b086a502120021100210402102
  have hit : verify 39 35184376283137 35184376283393 4568041642056691573 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_20s4 {v : Nat → Bool} {b : Nat} (g : Valid 35184376283137 v b) (f : Fits v 35321815236609 4568041642056691317) : False := by
  let c := 0x10204080981109912ad6046044472c26a9e046044472c26b2c24e85e0223e0443eb426c3011031e5008902026044264604b090ab088b52ab426cb423c3011031414088a8111102226044264602d08f0c0440cac22250acb09acb093cb090858102040813884c8956b02382223961354f0207e21f5a1365a1063d02040561116a55684d96847968418a402c4815890231204e2132301684796841958444a1596135961270b0204081427109912ad60511c4472c26a9e050fc43eb426cb420c7a04080ac222d4aad09b2d08f2d08314a058942b128462509c4264602d08f2d0832b088942b2c26b2c24e1604081020404c68819b132255ac0810168419b23961354f02040961354e7d684d968418f40810158445a955a1365a11e5a106290200c2c40cda0282c42830b1031e810151a2063d020223440c7a0404c68819b405a1364c68818f132301684796841958444a1596135961270b0202d0831e80b423cb420c5204080ac22250acb09acb09385e213ce2139e211874e144080b420c7a02d08f2d083149613596127961058612382128428160a26c144c82890207214472ee0409612743d4276e1d326cf0511f0a21f5a1363ca05120404c2884c8c096121561116a55684d968478a0a144810130a21323016847958444a159613596127961210ab151362a264544810392a239770204b093a1ea13b70e993678a88f9510fad09b1e50a8902026544264604b090ab088b52ab426cb423c50a16240809951099180b423cac22250acb09acb093cb0908558b89b171322e24081c9711cbb81025849d0f509db874c9b3c5c47cb887d684d8f285c4810132e21323025848558445a955a1365a11e2858b120404cb884c8c05a11e561112856584d65849e584842ac4c4d898991313a262764c4e4988e5dc0812c26a9e04b09acb093a1ea13b70e993678988f9310fad09b1e50988a93111262264c4264604b093cb090ab088b52ab426cb423c5091622a4c4449889931099180b426cb423cac22250acb09acb093cb09085122c540812c26a9e04b09acb093a1812c26b2c24f2c24215684d96847968450284283010900280f8110fc044088457847c9c07c2887e02214422bc23e4e03e5443f0112a2115e11f2701f2e21f80897108af08f935c988f9310fa64c444988457847c989162814080bc23e4e0405e11f270202f08f9381c4273c4230e9c28812c20b0c247042508408409040810008409011812c242ac222d604b090ab09aab088855e11f5e1132ab426cb423cb4228b420c5e040961354f02584d65849d0c07d0887d684d901a2063d015422159613596127961210b0204b09aa7812c26b2c24e8603ec443eb426cb420c7a030ac42b2c26b2c24f2c24216040961354f02584d65849d0c081025849d09f5a1365a1063d020405468818f159613596127961210b0202d0831e812c24f2c24217884f3884e7884a1d3831020222c40a9e04b093a22c40a8603e8c43eb426c88d1031e810131a2066d02584d53162054f02584d65849d31620542f2711f4e21f5a1364c68818f1381025849d0c05a1365468818f4080b420c7a5849e58485ac080b420c7a5849e58485584d42a3089954211823020202c40a8604060588150c0812c20a8607109cf10943a706203e8c43f0204b082a15e11f268423046040421182301584d5584442af08faf089955a1365a11e5a1062f0204b082a15a1365a11e5a1175a1065211542118421112804240042044161226c244c8489d0913b1227224472ee040961354f02584d65849d0f509db874c9b3c2447c4887d684d8f407c4887e02224422bc23e4e0404448845aaf08faf089955a1365a11e2f02040810204080c2710c3974e09912ad60408102046c4430e5d38472c26a9e0408102046c4430e5d38472c26b2c24e85684d9684796845c340812c26a9e04b09acb093a15a1365a11e5a1175211512106290202d09b1e80b426cb423c5e584d65849e58484584544845048418281090010880108104b613db612fb612cb610d
  have hit : verify 39 35184376283137 35321815236609 4568041642056691317 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_20s6 {v : Nat → Bool} {b : Nat} (g : Valid 35184376283137 v b) (f : Fits v 35184376283153 4568041504617737845) : False := by
  let c := 0x5a2443448848910b12214244142c48d58489b0913212274244ec489c8911cbb817091174081089110a3b8488b93f509db874c9b3c2447c4887d684d8f5b086af58489b0913212240ec488ee0406048861e7509db874c9b3c2447c4887d684d8f4081020405a11e6cc9d3b8101684d8f7309db8f613cf6135736c25f6c21af561226c244c8489d0913b1227224472ee040b212e7902c84f2c84b947509db874c9b3c2447c4887d684d8f5b09edb097db086acb44886891091221624428488285891b01f1221f80889108af08f93b610d5f02040805091050b1236040b8488b93db086af5e11f5e1132b0202f08f9381ec279a8911ab981011122116abc23ebc22656d84bed8435ec07c4887e02224422bc23e4e040b212e50bc23ebc22656d84f6d84bed843562d09b2d08f17b4588b0b136162642c4e8589d8b139162397702e1622e81021162214770b11727ea13b70e993678588f8b10fad09b1e5c588f8b10fa62c444588457847c9ad09b2d08f175eb0b136162642c481d8b11dc080c0b10c3cea13b70e993678588f8b10fad09b1e810204080b423cd993a770202d09b1ee613b71ec279a8b11ab980f8b10fc044588457847c9c081cc276e3d84f351623572b426cb423c5ed84bdeac2c4d858990b13a162762c4e4588e5dc0816425cf205909e5909728ea13b70e993678588f8b10fad09b1e5c588f8b10fa62c444588457847c9ad09b2d08f17b613db612f596ab135b6235b51896a7109ab09a9159589b2b1325624081cab11cbb8102e5622e4fd4276e1d326cf2b11f5621f5a1363daad136d626b944eb589deb139d623977035ba22e8103586221477c25c9fa84edc3a64db57a26afc43eb426c79aac8c4d918992312040e5188e5dc08172311727ea13b70e993679188fa310fad09b1e59389b271324e2749c4ed389ca711cbb8172711740810a7110a3b9388b93f509db874c9b3c9c47d3887d684d8f135613522bfd56278ac48101684d8f40a1588a185621874e1e4081020405a11e6cc9d3b8101684d8f7309db8f613c73ea313c4624080b426c7a0508c450c2310c3a70f2040810202d08f3664e9dc080b426c7b984edc7b09e39f5389e2712040c9388c9b407d3887d684d8f4080b426c7a84e2286138861d3879ca713b4e2749c4c9389020264c4122d68479b3274ee040810184e21874c9b407d3887d684d8f7309db8f613c724c8c08102040ea13b70e993681020407d88861d383eb426c7bd84f3d84e558445adb097bd59589b2b1325624081cab11cbb8102c84b947509db874c9b3cac47d5887d684d8f6ab44db589ae513ad6277ac4e7588e5dc0816425cf205909e5909728ea13b70e9936d5e89abf10fad09b1e6ab23136462648c48103946239770205909728ea13b70e993679188fa310fad09b1e59389b271324e2749c4ed389ca711cbb8102c84b9e40b213cb212e51d4276e1d326cf2711f4e21f5a1363c4d584d48db09edb097ac8102d84f57c0b613db612f58bc23ebc226b426cb423cac26aac2225cac08102030b4430e5d38810204081b3110c3a76e5c408103bca23b72e2040810398622146e5dc08143111418ea13b70e993681020407988861cba7102042fc4428e040edf88edcc07d88862050fc450fb110c3974e0fad09b1e810204080fb110c3974e0fc081020406118861cba70457847c9ad09b2d08f17b613db612fb612c36109161151a16040b4988245c081ddb11db9816b110c40b6888a2d6221872e9c408099b109918103b3623b73018362188141b114306c430e5d38810132621323020764c476e60304c431028262286098861cba71020265c42646040ecb88edcc060b88620505c450c1710c3974e204084a88851a25444ca884c8c060a886392a27654476e605054450c1510c40e213ca0a88a182a21872e9c0a16246c0810205ec4430e5d388102e26209170207774476e605cc443102ea2228b988861cba70ba040810276221872e9c408102046c4430e5d38810212620917020770c476e6042c4431028862288588861cba70851df09727b610d5f0204081c4230e9c3c8102040810184e21874e09912bec278d6040e613b71ec279ec26ae6d84bed8435ec08102040b988861cba70ba04081c4230e9c590973c810207108c3a71642796425ca2d84f6d84bed843562d09b2d08f2d08b89082868102040b588861cba710204080c1b10c3974e2040810182621872e9c4081020305c430e5d38810212a221470207654476e6030544310282a22860a8861cba70285891b020408102e6221872e9c2e8102040810216221872e9c21477c25c9ed84357c081ec26af207b09e7b09ab9b612fb610d7b020590973c81642796425ca2d84f6d84bed843562d09b2d08f2d08ba908a890830908294021200211002102
  have hit : verify 39 35184376283137 35184376283153 4568041504617737845 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_20s8 {v : Nat → Bool} {b : Nat} (g : Valid 35184376283137 v b) (f : Fits v 35184376348673 4568041504617737829) : False := by
  let c := 0x16a112d62240b46881a0656c464b420cda05afc43eb426cb420c7a0405a1063dc4279c42736d11143a7062d4625a9c42702d1a2068102040ea13b70e992d08336816bf10fad09b2d0831e461132a8423046f4225c8445d3a112342242844428ee4222e4ef2111f4221f5a1364068818f5ec44b9888ba762246c4485888851dcc445c9de6223ec443eb426cb420c7a0405a1066d02e1a2068195d1192d083365d0202d08336810168419b40846881a0650c464b420cd90a3be12e4f0205cf445c9e05cfc45d02042fc4428ee7e22e4e7d684d968418f40817c25c9e02d09b2d0831ee213ce2139e212874e0c40b9188ba04085188851dc8c45c9e03e8c43eb426c88d1031ebd3897271174e9c48d3890a7110a3b9388b93bc9c47d3887d684d931a2063c4e0405a1066d02e1a2068102040ea13b70e992d083365d0202d08336810168419b40846881a0408103a84edc3a64b420cd90a3be12e4f0205cf445c9e05cfc45d02042fc4428ee7e22e4e7d684d968418f23089954211822bd0362204c440b888151050b1280b1154226a8446a54d84242b06c460988c171182a20a1625816230ac4d5888d4a9b084858100d1a2066d01684d8d1a2063d020123440cda02d09b123440c7a0402c68819b405a1362c68818f40286881a0645446450d1033680f9510fad09b143440c7850b130200c2c40cda02d09b0c2c40c7a0405468819b405a1365468818f40d46881a06b94464b420cda06afc43eb426cb420c79a95361090b020408100a1a2063c2858981020405a1063cd4a9b08485e213ce2139e212874e0c226c444588151262225c444a882859b082894cd8898b102a64c44cb889951050b36105124d53626a6c46aa931352623554b89a9711aaa544d4a88d450b130202d0833680b426cb420c79584d4d84242a30899542118236c25e36040810284222874e1e408080b10295f613c6b01f4221f5a1364068818f4081020404068819b3274ee0404068818f7309db8f613cf6135730181a206810204081e3111e3976e992d0833681018162052be3111e7b09cb579888fb110fad09b2d0831e81ed11144080b420c7b884a1d40d6888a20405a1063dad11143a8142b1144080a8d1031ea1588a1d702c4a0588a2040ea13b6501684d86162063d40b1143a0a55ac080b420c7bd84d7884eb884a1e40f6135e613be213ce213ae212872e0c408088d1033680b426c88d1031e8103984edc7b09e6a8c46ae60263440d0204081d4276e1d324c68819b407d3887d684d931a2063d02040810131a2066cc9d3b810131a2063dcc276e3d84f354e235724e040810285622874e1e4081cc276e3d84f1cfa2c4f05890281622881006162063d40b1143a70f2040810200c2c40cd993a770200c2c40c7b984edc7b09e390b0202d0831ef613cf6139561056a8c22655084608db097db086bd8080d10340810207509db874c901a2066d02040e213974e2c84f2c84b943c8447d0887d684d901a2063cc2d1181a206d988993113a62276c44e5888e5dba64b420cd9e6223ec443eb426cb420c7a040eec88edcc080b420c7b884e5d71744e6e89ddd11db98103a84ed9405a1365a1063dc4272e974080b420c7b884eb884e6c84b9e4080b420c7b884eb884e6c84f2c84b943831020223440cda05909e590972880fa310fad09b223440c7a0263440d0204081d4276e1d324c68819b408103884e5d38b213cb212e50f2711f4e21f5a1364c68818f1381020590973c0d0204081d4276e1d325a1066d02040e213974e2c84f2c84b9440816425ca2040b212e7902c84f2c84b941f5a1365a1063c8c22655084608db09edb097db086ac8102040b6888a1d38310202f08f9342118230205c8445c9e040b9888b93c0817c25c9e07109cf10943a706203e8c43f0205f097275e11f2684230457c0808423046040810281622874e0c4080bc23e4d084608858101084608c0808423046040810282a22874e0c4080bc23e4d0846088a166c20a26d84bc6c081020710943c70620405e11f268423046040e613b71ec279ec26ae6d84bed8435ec0816425ca20309c427020590973c81642796425ca1c1880fa310fc0816425ca17847c9a108c11b613db612fb610d590205b0978d816c25f6c21af605b09edb097db086ac8102d84bc6c0b612fb610d7b02d84f6d84bed84356408103884a1d2f8100d84242db0978d8103884a1cdb097db086bd8102c84b945b09edb097db086ac7062040b610d5f02d84bed843562b09aab082a108c115e11f5e1132ab426cb423cb420c5e040817c25c9d7c0806c20a26d84bc6c081ec26ae6d84bed8435ec0816425ca2d84f6d84bed843562d09b2d08f2d08bad0832908aa108c21088940212002102
  have hit : verify 39 35184376283137 35184376348673 4568041504617737829 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_20s9 {v : Nat → Bool} {b : Nat} (g : Valid 35184376283137 v b) (f : Fits v 35184376283137 4568041504617672293) : False := by
  let c := 0x168112f0225c0445d38112302242044428ee0222e4ef0111f0221f5a1361808818f28044817011174081081110a3b8088b93c04c0884d584d45022052255684d96847860220628bcd022120442c0885011050b122811150226a0446a88111302213561352301684d96847860220656135561112854d84242db0978db60896d11205a3440d032b62325a1066d03884f3884e6d6221874e145b0c4b63896cf113a382128436bd12d7e21f5a1365a1063d6a9120408102d6221874e1440816cf113a3821284302d4e21356135561052255684d96847968418a5f044ba088ba7822470444774111727be889751117513c4a23888eea222e4f0202d083368170d10340cae88c968419b2e810168419b408c6881a0651c464b420cd91df097278102f84b93f109e7109cf108c3a70a215a2423440db431328624081cc311cbb810b110c7509db874c968419b5f1c4ba388ba040810185a21872e9c40810131a2132256040ec688edcc0606886207109e3034430e5d380d02040810366221874edcb881020649c42644ac08102040e53884c89572ee040e213931d4276e1d325a1066d7c25c9d1c10942181e8943d12040b9e88b93c0e21397988861d38510bd1237a240810203cc4430e5d38b9e88b93a3821284303f1287e240b9f88ba046fc44773f1172781c4279c4272fb110c3a70a217e246fc4810203e9c42644ac081dbf11db980fb110c40e213c7d88861cba7173f11727470425084fad09b2d0831e8148942912040b9488b93c0e21396148861d38510a9123522408102030a4430e5d38b9488b93a382128430205d0445c9e040ba888b93c0817c25c9e07109cf108c3a70a20422c40b02e8e22e8101584d42df0972747042508604082128430204080c2710c3a70a204081727117274704250849ab09aab082912ab426cb423cb420c517c06c4a0d890201a3440cda07109cb06c430e9c2884d8919b12736227470425085e3623e6c43eb426c68d1031e50d89035362358099b109ab09a912ab426cb423c68d1031480989413120402468819b40e21396098861d38510931232624e4c44e8e084a10bc4c47c9887d684d891a2063ca131206a4c46b01326213561352255684d96847891a206290171282e2408058d1033681c4272c1710c3a70a212e2465c49cb889d1c10942178b88f9710fad09b163440c7942e240d4b88d60265c426ac26a44aad09b2d08f163440c5202a2505448050d10340c8a88c8a1a2066d03884f3884e582a21874e14425448ca89395113a38212842f1511f2a21f5a1362868818f2854454a89a9511aa25444ca884d584d48955a1365a11e2868818a0a16260162502c4810181621873014162141858819b40e213ce21396058861d385108b1231624e2c44e8e084a10bc2c47c5887d684d94162141858818f408102030ac430e9c28810275622747042508603eac43eb426ca8d1031ed6089ad1120405a1066d03884e756221874e146b0c4d6389acf113a38212843abd1357e21f5a1365a1063cd6040810184621874e1440813a3113a3821284301f4621f5a1364468818f409c4a1389020263440cda07109cb09c430e9c28853891a71274e227470425085e4e23e9c43eb426c98d1031e26ac26a460408212842b426cb423cb420cac26aac22250a9b08485b612f1a82d0a22c144d828990513a0a276144e4288e5dc0b8288ba04084288851dc1445c9fa84edc3a64d9e0a23e1443eb426c7940a240b8288ba04084288851dc1445c9e02614426ac26a285102912ab426cb423c5179a144242885851058914288a851350a23544288985109ab09a9180b426cb423cac26aac22250a9b08485b612f1b6951162a26c544c8a89d1513b2a27254472ee05c5445d02042544428ee2a22e4fd4276e1d326cf1511f2a21f5a1363ca151205c5445d02042544428ee2a22e4f0132a2135613528588148955a1365a11e28bcd2a2144c41250b1152a26a5446a8951132a213561352301684d968479584d558444a1528988242db0978db4b8869710b1622a5c4d4b88d512e2265c426ac26a46040810182e21872e9c2d09b2d08f2b09aab088942a146ac5c4d8b8991713a2e2765c4e4b88e5dc0b8b88ba04084b88851dc5c45c9fa84edc3a64d9e2e23e5c43eb426c7942e240b8b88ba04084b88851dc5c45c9e0265c426ac26a58b102912ab426cb423c52d84357da4c458989b13132262744c4ec989c9311cbbbc9897131174e4c48c989093110a3b8988b93f509db874c9b3c4c47c9887d684d8f284c4bc9897131174e4c48c989093110a3b8988b93a24c44c9884d584d49162052255684d968478a2f810164e2132302076b4476e6030b44310285a2286168861cba710206c9c42646040ef688edd73b44ef689036a2228d988861d3b72e2040c93884c8c0c9888639ca27794476e5c4081d27109918103b4e21323020730c4428f9462729c42645cbb8103884e5440e2139a1888a0c7509db874c9b4080f27109918103b7a23b7301e622188143d1143cc4430e5d38810217e22146fa311f4e2132301f62218e5f89dbf11db98143f1143ec443103884f287e2287d88861cba707d684d8f40810a9110a38103b5223b73018522188142911430a4430e5d3881020406158861cba710206b0c4428e040ef588edcc0d58886206b44451ab110c3974e1ac081020308c430e5d38810214e22147020769c476e60309c4310284e2286138861cba704d584d48955a1365a11e296c25e6c20a3448b1502040b53884c8958103bb623b7302d62218816d11145ac4430e5d388102040bd88861cba7102040b93884c8958103bba23b7302e62218817511145cc4430e5d385d02040813b110c3974e2040810236221872e9c40810214e2132256040ee188edcc085888620510c4510b110c3974e10a3be12e4ebe040810183621872e9c4081020304c430e5d38810132e21323020765c476e60305c4310282e22860b8861cba702c4c081020302c430e5d38810204081ab110c3974e1ac081020406138861cba704d584d4895361090b6c25e35684d968479684502842830109002f4089e01120401808819b40a0088a180221874e1e6a04480281102c04c0884c5022052257d84f1abc0447c0887d684d86022063ca0112040810180221874e1e40561111408815a955a1365a11e1808818a72044ec089d01132022405a11e5a1141808819b3274ee0401808819b405a1361808818f405a1365a11e1808818a7309db8f613cf613573020408103110c3a70f204080ac20a44afb09e3581e5111e40810158414895f2888f1ac081c4230ea040d588861d408101584148988101584148f108c3a2ad607b09af109d7108c3c70a2040810216221874e1e40810158414895f613c6b02040811b110c3a70f204080ac20a44afb09e35f6789e4f1204ec44310207509db29d88861d3879acf1204e2c40b0274e213561052257d84f1aa74704250860408101e6221878e1440813bd113a3821284303f1287e240810203ec4430e8ab581c4274fb110c3c70a217e246fc49df889d1c1094213eb426cb420c7a040810185221878e1440813a9113a382128430202b082918101584148c081020409d88861d27468607108c41090a870f207b09e2b088ab082b52ab426cb423cb420c52040821284301684d968418f405a1365a11e5a10629020410942180b426cb420c7a02d09b2d08f2d083148102084a10c05a1365a1063d01684d96847968418a40c86881a064fc43eb420c7a04080ac20a44aad08f2d083148102084a10ad08f2d08a2d0833664e9dc080b420c7a02d08f2d08314810168418f405a11e5a106290202d0831e80b423cb420c520405a1066d01684d968418f405a1365a11e5a106289d1a1810168418a7109d7108c41090a8e613b71ec279ec26ae502c144d828990512076144770203014430f3a84edc3a64d9e0a23e1443eb426c7940a240810203014430e9c3c80ac222285102b52ab426cb423c5390a276144e82899051202d08f2d08a3664e9dc080b426c7a02d09b2d08f14e613b71ec279ec26ae562a26c544c8a8903b2a23b810182a21879d4276e1d326cf1511f2a21f5a1363ca1512040810182a21874e1e40561112858815a955a1365a11e29c9513b2a274544c8a89016847968451b3274ee0405a1363d01684d968478a7309db8f613cf613572b171362e2645c481d9711dc080c1710c3cea13b70e993678b88f9710fad09b1e50b890204080c1710c3a70f202b088962c40ad4aad09b2d08f14e4b89d9713a2e2645c480b423cb4228d993a770202d09b1e80b426cb423c53984edc7b09e7b09ab958989b13132262744c4ec988ee04081009162052255ac0a0988a182621879d4276e1d326cf1311f2621f5a1363ca1313d262784c4810091620523028262286098861d387903d84f1584449162056a55684d968478a724c4ec989d131322624080993109915a11e5a1146cc9d3b81020406098861d326d01f2621f5a1363d0204024588148955a1365a11e29cc276e3d84f3d84d5c89162a040810388461d387902040561052257d84f1ac081cc276e3d84f3d84d5cad09b2d08f2d08a050850602120056c25f6c21af560220c0440db011320224081c8111cbb8102c84b9e7509db874c86022066d401120401808819b40e21396008861d38b213cb212e50f0111f0221f5a1361808818f280448102c84b9e40b213cb212e51013022135613514088148955a1365a11e1808818a40b44806881b682265044810398223977020590973cea13b70e992d0833681e8903f10fad09b2d0831e81489020590973c80ac26aac20a44aad09b2d08f2d083148568908d1036d0c4ca189020730c472ee040b212e79d4276e1d325a1066d0bd1217e21f5a1365a1063d0a912040b212e7901584d5584148955a1365a11e5a106291ad1231a206da38994712040e6388e5dc0816425cf3a84edc3a64b420cda37a246fc43eb426cb420c7a352240816425cf202b09aab082912ab426cb423cb420c5275a24e3440db4f1329e2753c4ee789ccf11cbb8174f117409d88862c84b9e7509db874c968419b4ef449df887d684d968418f4ea448174f11740810276221874e2c84b9e409d3884d584d5584148955a1365a11e5a106289d1a1810168419b405a1365a1063d01684d96847968418a5909e590975109c41090a840b051360a264144e8289d851390a23977020590973c81642796425ca3a84edc3a64d9e0a23e1443eb426c7940a240816425cf205909e590972880985109ab09a8a1440a44aad09b2d08f1458a89b151322a274544eca89c9511cbb8102c84b9e40b213cb212e51d4276e1d326cf1511f2a21f5a1363ca1512040b212e7902c84f2c84b94404ca884d584d4a162052255684d968478a2c5c4d8b8991713a2e2765c4e4b88e5dc0816425cf205909e5909728ea13b70e993678b88f9710fad09b1e50b89020590973c81642796425ca20265c426ac26a58b102912ab426cb423c5162626c4c4c8989d1313b262724c472ee05c4c45d01826218b212e7901826218b213cb212e51d4276e1d326cf1311f2621f5a1363ca131205c4c45d020406098861d38b212e79020406098861d38b213cb212e50893113262135613524588148955a1365a11e282458a8102040b93884c8955d02040e211874e2c84b9e40810388461d38b213cb212e50b426cb423cb422814214180848015b09edb097db086acb408968512d2a25a5c4b49882458a0502d7e21f816a3108af08f93021024101f0221f80881108af08f9380f8510fc044288457847c9c07ca887e02254422bc23e4e03e5c43f0112e2115e11f26b9311f2621f4c988893108af08f93122c5028102084a10c0810203ec4430e9c28810205cfc45c9d1c1094213f020410942181020406118861d385102040b9188b93a38212842457847c981081205f005022058100a0220a162811028980285102c02c2882c50a2051301f2a21f80895108af08f9334b8858b102c081020407d88861cba707e04081020308c430e5d3822bc23e4cd841448b140a0405e11f2701f1621f8088b108af08f930b0202f08f9381017847c9c07ca887e02254422bc23e4c50b36105120420482d84bc6c080bc23e4e07b09e6a0446ae60405e11f2703d84f350a235730202f08f9381ec279a9511ab981017847c9c0f613cd4b88d5cc07c9887e0224c422bc23e4e040e613b71ec279a9311ab9122c5028102041094213f020408212842457847c9c081cc276e3d84f3d84d5c8108120b612fb610d7b01f0221f80881108af08f9380f8510fc044288457847c9c07ca887e02254422bc23e4e03e5c43f0112e2115e11f26b9311f2621f4c988893108af08f93122c50281017847c9c080bc23e4e0405e11f270277e21f813a3108af08f934e8d0c0b212ea213882121500420482d84f6d84bed8435640810205a4c4122c5028102084a1081081208102e0222e4f0205c1445c9e040b8a88b93c08171711727817131174081093110a3b8988b93891628140810207108c3a70a2040817c25c9d1c1094210210240be040021024102001081208100084090408102084a10a08101584d488109002142c4c05613556111361090b6c25e360408102040f613c722458a050207b09e39021024103d84e55844558415adb097db086bd8102c84b9440816425ca2040b212e5102059097288102c84b9e40b213cb212e502458a05020408102c84b9e27468605109c41090a802102416c27b6c25f6c21ab17847d7844caad09b2d08f2d08a2d08317
  have hit : verify 39 35184376283137 35184376283137 4568041504617672293 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_20s7 {v : Nat → Bool} {b : Nat} (g : Valid 35184376283137 v b) (f : Fits v 35184376283137 4568041504617737829) : False := by
  by_cases a : v 16
  · apply Lit3_20s8 g
    change Fits v (35184376283137 ||| (1 <<< 16)) 4568041504617737829
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 16 = i) ▸ a
  · apply Lit3_20s9 g
    change Fits v 35184376283137 (4568041504617737829 &&& ((2^64-1) ^^^ (1 <<< 16)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 16 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_20s5 {v : Nat → Bool} {b : Nat} (g : Valid 35184376283137 v b) (f : Fits v 35184376283137 4568041504617737845) : False := by
  by_cases a : v 4
  · apply Lit3_20s6 g
    change Fits v (35184376283137 ||| (1 <<< 4)) 4568041504617737845
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 4 = i) ▸ a
  · apply Lit3_20s7 g
    change Fits v 35184376283137 (4568041504617737845 &&& ((2^64-1) ^^^ (1 <<< 4)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 4 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_20s3 {v : Nat → Bool} {b : Nat} (g : Valid 35184376283137 v b) (f : Fits v 35184376283137 4568041642056691317) : False := by
  by_cases a : v 37
  · apply Lit3_20s4 g
    change Fits v (35184376283137 ||| (1 <<< 37)) 4568041642056691317
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 37 = i) ▸ a
  · apply Lit3_20s5 g
    change Fits v 35184376283137 (4568041642056691317 &&& ((2^64-1) ^^^ (1 <<< 37)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 37 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_20 {v : Nat → Bool} {b : Nat} (g : Valid 35184376283137 v b) (f : Fits v 35184376283137 4568041642056691573) : False := by
  by_cases a : v 8
  · apply Lit3_20s2 g
    change Fits v (35184376283137 ||| (1 <<< 8)) 4568041642056691573
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 8 = i) ▸ a
  · apply Lit3_20s3 g
    change Fits v 35184376283137 (4568041642056691573 &&& ((2^64-1) ^^^ (1 <<< 8)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 8 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
end Cert26.L3
namespace Cert26.L3
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_21s2 {v : Nat → Bool} {b : Nat} (g : Valid 4611686018431582209 v b) (f : Fits v 4611686019505324033 9179692476111990645) : False := by
  let c := 0x40810203004430a1cb881013022132228110d022120442c0885011050b1234295810230222343020409e12f4686040d613d2b2c242d538a0443408848110b02214044142c48d810130221323025848558445a8b086950a96040806891068b130181221880c0910c40b0488b181221850e5c4a24484489189111a19448908912040810181221850e5c4f097a3430204081cc276e1cbd810131221323ac27a5658485aa74b0204080c0b10c2872e2040810183621850e5c4081020304c430a1cb8810204060b88614397102042544428e030544310182a218816151163054430a1cb8142c48d810204081cc276e1cbd6b02040810184e21850e5c1356135222c21a56040961354302584d65848538b08a8b086a50a12040810180a21850e5c408098510991142886851090a21614416246852b020461444686040813c25e8d0c081ac27a5658485aa7142886851090a21614416246c08098510991812c242ac222d458434a854b0204080c1510c2872e20404ca884c8942c434a885131048d0a560408ca888d0c08102784bd1a18103584f4acb090b54e50b10d2a2144c412360404ca884c8c096121561116a2c21a542a5810204060b886143971020265c42644b1621a5c41a14ac081197111a1810204f097a3430206b09e95961216a9cb1621a5c41b020265c4264604b090ab088b51610d2a152c081020304c430a1cb88048b102a24c44c9884c89581020404c9884c8950b0204081cc276e1cbd8101584442eb09e956b020409e12f468604080993109912b2c24216040d613d2b2c2432c20ad53a58101336213230183621880c1b10c40b0d88b183621850e5c4a6c484d8919b111a194d8909b12040810183621850e5c4f097a3430204081cc276e1cbd810133621323ac27a5658485aa74b020422c4428e0302c431018162188160b116302c430a1cb8810204061588614397102040d6c88b14388103d862214702040ee188851bb81038846147309db872f5ac081020308c430a1cb8810214e221470184e21880c2710c40b1388b184e21850e5c13561352256040810207309db872f5ac081020408d88861439708e584d50c0813c25e8e584d65848538b08aa50a3448b14042080a040810206b09e956a953c0810204080a88285894a36040810202a20a16246c080ac222d4584352950b02040802c21a94a85810204081ac27a55aa54f020408102c2a20a162528d8102040b0a88285891b0202b088b51610d4a542ac8102040802c21a94a85310207309dbde21187344258e14408102040810951050b12342958102040810232a20a16246852b02040810204e544142c48d0a56040817b110c38730205e9c42646f1625e6c4bc98979712f2a20a16246852abd3a381025849dac096135961270b0c24696084a108108201081208102040b1088b14387302040961216a9e040961216b02584d6584853854b020408102030544142c4951a16040812c242d53c0812c242d604b09acb090a70a960408102584853854b02040812c2429c2a581020408102c2a20a1624a8d0b02040961216a9e040961216b02584d6584853854ab14408102040961214e152bb810206b08aa56bcc276f7884a1cb83102040812c242153a58102040b1388b14387302040810132a20a16246858102584d50c096135961210a9d293810206b09ea56b0200b086a5561350a8c2265508460881090010820108110810204081cc276f5cb83102040810058434a854a2c884605408144258e08846088429440804c21634884a0884608842848109001088010820108108fa13cfa13afa12e7a11f5a1365a1175a1145a106
  have hit : verify 39 4611686018431582209 4611686019505324033 9179692476111990645 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_21s4 {v : Nat → Bool} {b : Nat} (g : Valid 4611686018431582209 v b) (f : Fits v 4629700416941064193 9179692475038248821) : False := by
  let c := 0x40810203004430a1cb881013022132228110d022120442c0885011050b1234295810230222343020409e12f4686040d613d2b2c242d538a0443408848110b02214044142c48d810130221323025848558445a8b086950a96040806891068b130181221880c0910c40b0488b181221850e5c4a24484489189111a19448908912040810181221850e5c4f097a3430204081cc276e1cbd810131221323ac27a5658485aa74b0204080c0b10c2872e2040810183621850e5c4081020304c430a1cb8810204060b88614397102042544428e030544310182a218816151163054430a1cb8142c48d810204081cc276e1cbd6b02040810184e21850e5c1356135222c21a56040961354302584d65848538b08a8b086a50a12040810180a21850e5c408098510991142886851090a21614416246852b020461444686040813c25e8d0c081ac27a5658485aa7142886851090a21614416246c08098510991812c242ac222d458434a854b0204080c1510c2872e20404ca884c8942c434a885131048d0a560408ca888d0c08102784bd1a18103584f4acb090b54e50b10d2a2144c412360404ca884c8c096121561116a2c21a542a5810204060b886143971020265c42644b1621a5c41a14ac081197111a1810204f097a3430206b09e95961216a9cb1621a5c41b020265c4264604b090ab088b51610d2a152c081020304c430a1cb88048b102a24c44c9884c89581020404c9884c8950b0204081cc276e1cbd8101584442eb09e956b020409e12f468604080993109912b2c24216040d613d2b2c2432c20ad53a58101336213230183621880c1b10c40b0d88b183621850e5c4a6c484d8919b111a194d8909b12040810183621850e5c4f097a3430204081cc276e1cbd810133621323ac27a5658485aa74b020422c4428e0302c431018162188160b116302c430a1cb8810204061588614397102040d6c88b14388103d862214702040ee188851bb81038846147309db872f5ac081020308c430a1cb8810214e221470184e21880c2710c40b1388b184e21850e5c13561352256040810207309db872f5ac081020408d88861439708e584d50c0813c25e8e584d65848538b08aa50a3448b14042080a040810206b09e956a953c0810204080a88285894a36040810202a20a16246c080ac222d4584352950b02040802c21a94a85810204081ac27a55aa54f020408102c2a20a162528d8102040b0a88285891b0202b088b51610d4a542ac8102040802c21a94a85310207309dbde21187344258e14408102040810951050b12342958102040810232a20a16246852b02040810204e544142c48d0a56040817b110c38730205e9c42646f1625e6c4bc98979712f2a20a16246852abd3a381025849dac096135961270b0c24696084a108108201081208102040b1088b14387302040961216a9e040961216b02584d6584853854b020408102030544142c4951a16040812c242d53c0812c242d604b09acb090a70a960408102584853854b02040812c2429c2a581020408102c2a20a1624a8d0b02040961216a9e040961216b02584d6584853854ab14408102040961214e152bb810206b08aa56bcc276f7884a1cb83102040812c242153a58102040b1388b14387302040810132a20a16246858102584d50c096135961210a9d293810206b09ea56b0200b086a5561350a8c2265508460881090010820108110810204081cc276f5cb83102040810058434a854a2c884605408144258e08846088429440804c21634884a0884608842848109001088010820108108fa13cfa13afa12eda1325a1175a1145a106
  have hit : verify 39 4611686018431582209 4629700416941064193 9179692475038248821 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_21s6 {v : Nat → Bool} {b : Nat} (g : Valid 4611686018431582209 v b) (f : Fits v 4611686018431582465 9161678076528766837) : False := by
  let c := 0x1f1113e6227dc44f9689f0d1037ca44810158445ac056135561110a5568418a397063e2a27c5c416442302be5a27c3440df2912040561116b01584d5584442955a106284423044214a3e2627c5c417f1b12040812c2429d2c080ac2225058494a852610b1a442504423044214256222103440ca1112040561116b01584d5584442952068818a30b44606881985224080ac222d602b09aab088852ab420c5385a2703440dc2912040561116b01584d5584442955a1062902c5a22c810204f091a54f62d1162fb868960d1165e344810211a221470204234442167848d2a7b0688b1786816291164081027848d2a7b1488b17c081020589c458bc991810358495eab088b58100584352ab09aab088852ab420c51cb830b1510a1a20650a890202b088b580ac26aac22214a943440c5162e2163440ca17120404cb884c8c081ac27a9558445ac0802c21a95584d5584442952c68818a0b221181575112fa224081443110a38102584842cf091a54ebf8ba240b86881a04080ac22214aad0831473c5f1205e3440d02040561110a5568418a398103886221470204b090859e1234b0202d08314810168418a40846881a04080ac22214aad08314428e040961216b02584d6584842cf091a5729d7b88102040802c21a542a50d02040561110a5568418a5d097d109c2c221182210a510091a206810202b082b52a48d1031458b8858d103285c48101584442c056111561056a54b1a206282e01a3440d02040561116a54d1a20629020582c458be040961354302584d6584853a5810202b09a910d01584d558444a0b092950a4c21634884a088460884284ae81e0d103408101584442955a1062903c2e20b22128221181561112c62218b0a896171059108c0a8102040802c21a542a50d02040561110a5568418a1108c1108528590202d083148044250442302a0405a1062900884a088460540ec6881a04080ac22214aad0831481d97105910941108c0a76e604022118150204b09085812c2432c20a9d2c081015844428680ac222ac20a5358494afb09cb5f212c7b020130858d81617105c0810058494a852610b1ab204081009842c6bb730206b09295f61396be4258f4884a088460884284c081c171058a81009842c69108509810392e20b15020130858d2210a13d9113b2a2765c4162a0765c41702040161252a149842c6910850976e60405a10629c42724421444212a20405a10629c427244250442144421263c84f7c84b1c7d0973c80c2d10c40b1688b088461410344606886281a2583445844230a03406148862058a445844230a2040810088461413230206b09ea5561116b0200b086a556135561110a5568418a40286881a04080ac22214a943440c5162e2163440ca1712040561116b01584d5584442952c68818a0b221282211815020123440c520163440d02040561056a54b1a206282e0403468818a408102584853a5810158444a0b092950a4c21634884a088460884284c081c171058a81009842c69108509810392e20b15020130858d2210a130207a5c4162a0402610b1a44214260402210a1302040812c20a9c58a810258415391085094b020402210a121a02b088ab08294d61252ad5eb9810168418a7109c91085110849881c427344258442304421444212a3a84efa84c9c7d09e7d0973a810204080bc23e4dcb83103e2e20b22118150202f08f93221182210a51020130858d22128221182210a130202f08f9381017847c9c080bc23e4e0408163f1162f3f02040b1188b17915e11f26e5c1881017847c9c07cb887e0225c422bc23e4c59108c0a810204081027848d2b94ebdc40ba12fa2138584423044214a204080bc23e4c5c0810204b090a74a149842c6910941108c11085095d0201108c0a810088460540221182210a50b20405e11f2700884a0884605790963d8103c84b1e910941108c110850981020402210a12edcc02210a221095100884a08842888424c7909ef909638fa12e790204022118507e0408044230a08af08f93810202f08f931644250442302a0402610b1a4425044230442142604081020402210a1295abd73008842888424c40221182210a2210951d4277d4264e3e84f3e84b9d408044214a201108c11085098100884284ab09aab08885810158445ac0221182210a5100884a088460884284c0802c21a9601108c110850956135561110aba040561116b0088460884284c0804421425584d5584442c08044212a20110851108498f213df212c71f425cf2040561116b0088460884284c0804421425584d5584442c080442126201108511084a8ea13bea13271f4279f425ce97847d7844caad08a2d0831702120021100210402102
  have hit : verify 39 4611686018431582209 4611686018431582465 9161678076528766837 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_21s8 {v : Nat → Bool} {b : Nat} (g : Valid 4611686018431582209 v b) (f : Fits v 4611686018431582225 9161678076528766581) : False := by
  let c := 0xb0913e1222e2447c4887d31222224422bc23e4d512222244230204081cc276e1cbd8102584853eb09ea54448845aaf08faf089955de0912c1225024450b203e2443f011122115e11f27e4258f6022244230206b092bd4448845aaf08faf0899580f8910fc044488457847c9c080889108b55e11f5e1132be427be4258e3e84b9e2e2447c4887d31222224422bc23e4e022244230206b09ea54448845aaf08faf0899580f8910fc044488457847c9c080889108b55e11f5e1132bd427790911938fa13cfa12e745fe5a22c2c458d88b131162e22c544142c48d59589aad13d5a240ed688ee040616886147309db872f5aac8c4593884d584d488b086955cb0b1163622c4c458b88b151050b1236040a1688a164080ac222d7c84b1e8b08695810204058a88285891b0202b09a911610d2be427be4258e3e84b9e2c2c458d88b131162e22c544142c48d81020408192d1193b72f5ac0593884d584d488b08695810204058a88285891b0202b09a911610d2bd427792d11938fa13cfa12e75f2d12040810207309db872f5ac08d6888e584d50c0811ad111af96135961214eba040f212c7b02584d6584853c0812c2429fc84f7c84b1c7d0973c8102584d50c096135961214f0204b090a7ea13bc9688c9c7d09e7d0973a161151610d4bf0b1171623e2c43e98b111162115e11f26ba040a0588a164080bc23e4fc84b1ec080bc23e4fc84f7c84b1c7d0973c80f8b10fc044588457847c9c080bc23e4fa84ef21623271f4279f425cebe3622e6c47cd887d3362226c422bc23e4d7408141b1142c81017847c9f90963d81017847c9f909ef909638fa12e7901f3621f8089b108af08f9381017847c9f509de46c464e3e84f3e84b9d7c4c45c988f9310fa64c444988457847c9ae8102826228590202f08f93f212c7b0202f08f93f213df212c71f425cf203e4c43f011262115e11f270202f08f93ea13bc8988c9c7d09e7d0973af8b88b9711f2e21f4cb88897108af08f935d020505c450b20405e11f27e4258f60405e11f27e427be4258e3e84b9e407cb887e0225c422bc23e4e0405e11f27d427791711938fa13cfa12e75f151172a23e5443e9951112a2115e11f26bbc2a258544a0a88a16407ca887e02254422bc23e4fc84b1ec07ca887e02254422bc23e4fc84f7c84b1c7d0973c5ca88f9510fa654444a88457847c9c07ca887e02254422bc23e4fa84ef22a23271f4279f425ce850b123607cfc43f03e462115e11f270202f08f9396135961214f0204b09aa1810204081cc276e1cbd6b0237e22396135427e0409613543020408103984edc397ad60468c4472c26a848af08f938102040810236221872e142c4702e84b27848d7cb09acb090a75d0204080bc23e4d42c810258485af90963d81017847c9cb09acb090a781017847c9c096135961214fe427be4258e3e84b9e408102584d509f810204b09aa122bc23e4e0405e11f272c26b2c2429e0405e11f2702584d6584853f509df509938fa13cfa12e742c21a96040fa12e7903e84f3e84b9d2f08faf089ab09aab0888b0928b086952e16040f93884c8fc4c4f8989f1b1068b13f7113e62218fb889f3110c7d444fac88b38846143971f4b13e8627d1c44687e9627d0c4810207c6c41a2c4c0f98886207cc443103eb222ce211850e5c4f097a343f6b13ef6240fbb88ee040e211851cc276e1cbdf9589f2313e4e21323ac27a5658485aa74b02040b8d88345898173110c40eee88ee0408102e4e2132255af309dbd72e2e9625d0c49638902040b8d88345898173110c40ba888a2e6221872e13a343add13dba240eee88ee0409612743cc276e1cbdb958972312e4e21323ac27a55aa5810205e6c41a2c4c0bd8886205f444517b110c3971adf12f9625f0c4be3888d0a5bd5897a312f4e2132255ac0810273620d162604ec443103b9e23b81020409d3884c8956bcc276f5cb881020466c41a2c4c08d888620771c47702040811a7109912ad7984edeb971020429c426461262424c484d8834589e21890b110c730c4ee188efd8626b0c4855890a31214e2132255af309dbd72e10a3810204ac4430e5c40810213620d1626042c4431028862288588861cb8430204081cc276e1cbd810204081da711db9704c8eb09e95961216b3c246953af81020586c41a2c4c0eec88ef8b2258c4430e1cd92c4b21892c7120408161b1068b1303bb223be2c8963110c38729d1a1d6c89ed912040b23888d3c0b23888e5849d0b97b62b12c462589c42647584f4ab54b020509c426468262504c4a0d8834589a25894431258e2408142710991a09894131283620d16253a343ad113da2273444ee888edcbda15894231284e21323ac27a55aa581020706c41a2c4c0810204081c1b1068b129d1a181ef111ec081c2710991d613d2ad52c080c271099160988c131183620d1626562242c448d889020309c426458262304c460d88345894e8d0eac44f5888f58562308c4613884c8eb09e956a94c408102040961354e8d0a581020766c41a2c4c08103b8e2236a9fb862771c481020766c41a2c4cb09aa746852bb810207a6c41a2c4c081020408099b1068b124c89581025849d0eb08aa56bcc276f788461cb8517425eb17408103c3620d1626040f23888d0c081020789c42644ab58102784bd1cb09aa14e960408161b1068b13020591c446860408102c4e2132255ac0813c25e8e584d50a74b020509c426468262504c4a0d8834589a25894431288e2234344b135a2250ac4a1189427109912ad6886240810283620d1626784bd1cb09aa14e9542c8102040813c25e950a34f020408102784bd2a1469e04081d9b1068b13020770c44297b8e2770c481020766c41a2c4cf097a5428d3bb730204081020266c41a2c4932256040961214fac22a97d84e5af90963d8102040812c26a853a55102040812c26a853a5a1888a0c40810204096135429d2bbe2128e211873e427be4258e3e84b9e408103a3620d1626040ea3888d0c08102784bd1a18103584f4acb090b54e96040c93884c8e44c4c898991b1068b1394b132862651c446872962650c481020646c41a2c4cf097a3430207394472f6040c93884c8eb09e95961216a9d2b281020766c41a2c4c081dc7111a1810204f097a3430206b09e95961216a9d2c0810393620d1626040e63888d0c081020729c42644ab58102784bd1cb09aa14e9604081e9b1068b130207b0c44297d8e27b0c4810207a6c41a2c4cf097a5428d3c0810353620d162604080a9b1068b130204044d8834589810214e22146993113262266c41a2c493225604081020466c41a2c4a3430204f097a3961214fac22a95abd73d4264ee040810204b090b54e94c40810206b08aa56af788461cc08102040961216a9d2ace2139e211851d4277d4264e3e84f3e84b9d2d08b8908286810207c6c41a2c4c0f98886207cc443103eb222ce211850e5c7d2c4fa189f47111a1fa589f6b13ef6240fbb88ee040e211851cc276e1cbd6bf4312040810388461439713c25e8e584d50a74b0204081cc276f5cb8810205d1c446d53dd0c4ba38902040b988861cb8961354e8d0a5810205e6c41a2c4c0bd888620777c47702040817c7111a14ad7984edeb9710204081cc276f5cb88102040e613b7ae5c40810213620d1626042c443103b8623b81ac311af309dbd72e10a381020408588861cb8430204081cc276e1cbd961216b3c246953af8102058c4430e1cc08102c8e2236a9ec862591c48102058c4430e1ccb09aa746852c0810283620d162604081447111b54f4431288e240810283620d1626584d53a34296040810204b09aa746852c0810183620d1626040811b1111b54f0b112362240810183620d1626584d53a34294c408102040812c26a9d1a14aee04081025849d0a56bcc276f788461cb8517425eb1740810204b09aa14e960408102584d50a74b02040a0d8834589810288e22343035a22358102784bd1cb09aa14e9542c8102040810204f097a5428d3bb7302040961214e97d84e5af90963d81028622283103884a388461cf909ef909638fa12e7902040812c26a853a581020646c41a2c4c081947111a1810207394472f5ac0813c25e8e584d50a74aca0408102584d50a74b02040812c26a853a58102040813c25e950a34f02040d4d883458981020408119b1068b128d0c0813c25e8e584853a56af5cf50993b810388461cc0e2139e211851d4277d4264e3e84f3e84b9d2d08ba908a890830908294021200211002102
  have hit : verify 39 4611686018431582209 4611686018431582225 9161678076528766581 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_21s10 {v : Nat → Bool} {b : Nat} (g : Valid 4611686018431582209 v b) (f : Fits v 4611686018431647745 9161678076528766565) : False := by
  let c := 0x7cb4459088c2d1385a250b448102040810162a20a1624a8d0b020409612742d6040161151b025849e58485a854b7425eb145cb44b1688b2f5a240810ad110a3810215a2210b3c246953d8b4458bf884a1cb830b231164e2135958902040817425eb1cbd8102584853eb09ea56b0204080b151050b1236040961214e2c21a95584d42a3089954211822b9642230b4430b231164e213810206b092bd6b0200b086a5561350a8c22655084608ac84480b27109c080ac26a151844ca9181c427342d1142108898f213df212c71f425cf1642230b4430b231164e213810206b09ea56b0200b086a5561350a8c22655084608ac84480b27109c080ac26a151844ca9181c4273c42508422263a84ef25a23271f4279f425cebe1a22034460689c0d1281a2408100d1a20d162461620c2c43468848d10b1a214344142c4951a16040810204034688345894e8d0c08118d111a78118d111cb093a16b0151a2158102014344142c48b08a8d810058434acb093cb090b50a96e84bd628b868960d1165e3449c68918d1211a221470204234442d604b09ac234442167848d2a7b0688b17f109439706111a22634426a8d1351a27a344810204084688851a75f02040e613b70a2e84bd6397b0204634446860408c6888d7cb090a7d613d4ad461621a3442468858d10a1a20a16246c08118d111a1810231a2235f2c2429c584352ab09a85461132a8423045720344606886111a22634426a8d120408140d1142c4b03c84b358495eb5810204028688285891b0204b090a71610d4aac26a151844caa108c114068888d1131a2138102040961214e95ac0802c21a95584d42a3089952302040812c2429c2a5e2139a0688a108444c7909ef909638fa12e7880d1181a2184468898d109aa3448102040c8688c9db97b0204b090a7d613d4ad60408100a1a20a16246c0812c2429c584352ab09a85461132a842304501a2223444c6884e04081ac27a95ac0802c21a95584d42a3089952302040812c2429c2a5e2139e21284211131d427790d11938fa13cfa12e741be4227cc44fb889f5113eb222c5103eee23b8102040961054e95af309dbde212872e0c7c8c48102040fac88b143873020408103e2a20a16246858102584d50c096135961210a9d2af08f93421182372112f42240810a1110a381021422210b3c246953afb108942113842240ed088ee0408102584842a56bcc276f5cb8517425eb2e6225ec4481021622214702042c4442167848d2a75f63112862228ba12f59038b222c810204f091a54f74258beea225f4448102886221470204b090859e1234a9d7c081020408101f2a20a16246854a7e04081020404ca88285891a152af08f93ba12f58a2040e613b7b03bb223b8102040961210a95af309dbd590207309dbd8102040e613b7a851c0812c242167848d2a7ba12c5fc4250e5c185d188fa310fc08102040817151050b12342a581020408102f2a20a16246854b02040810288622870e50a38102584842cf091a54ebe0408102040b0a88285891a152c08102040814151050b12342a58102040810382a20a16246854b020408102040eca88285891a152bb8102040961210a95af309dbd72e145d097ac5e11f268423045740f1888620405e11f268423046058c44310202f08f93421182342112862218a118902040812c242153a55e11f26842304542c8103d84e5ac081db111db9810204b082a74bec272d4c407d1887e040f61396abc23e4d084608f90963d81028422287301f4621f8103884a1caf08f932303884e7884a108444c7909ef909638fa12e790324223281020408102584153a56af5ce484464efa62264c4465db11396227ac44d58890204b09085812c2432c20a9d2b57ae7262232766174623e8c43f020408102584842a74aca0408102040961054e95abd73d4264ed7847c9a108c118103884e54407d1887e040e213950bc23e4c8c0e2139e21284211131d4277d4264e3e84f3e84b9d7c844810206b09ea56b0200b086a5561350aba04081ac24af5ac0802c21a95584d42fd0973c810206b09ea56b0200b086a5561350bf4279f425ce985626ac448102040c9888c9d3b7303d84e7c84b1e3d8102362223430207d09d2e961214fac27a95ab02c460d88c131182e230544142c48d8102362223430207d09d2e961214e2c21a95584d42c08103584f52b58100584352ab09a858103884a1cc08103884a1cbd8102584853eb09ea56b02040810207109439142c48d81025848538b086a5561350aba07909ef90967109cf10943c81d4277d4265c4279c4273c4250e9c18810205d097ac5d0207909638fa12e790207509938fa13cfa12e74ac26aac20a84230457847d7844caad083178102040fac88b143873020408103e2a20a16246858102584d50c096135961210a9d2c08102040817151050b12342a581020408102f2a20a16246854b02040810288622870e50a38102584842cf091a54ebe0408102040b0a88285891a152c08102040814151050b12342a58102040810382a20a16246854b020408102040eca88285891a152bb8102040961210a95af309dbd72e145d097ac5d02040810204b090854e9542c8103d84e5af90963d8103884a1cf909ef909638fa12e79020408102584842a74aca0408102040961054e95abd73d4264ee040e213951d4277d4264e3e84f3e84b9d2d08bad0832908aa108c21088940212002102
  have hit : verify 39 4611686018431582209 4611686018431647745 9161678076528766565 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_21s12 {v : Nat → Bool} {b : Nat} (g : Valid 4611686018431582209 v b) (f : Fits v 4611686018439970817 9161678076528701029) : False := by
  let c := 0x7c044f8289f1513e2e27c4c4f8d89f0b13e5e27cfc43ff2713e462115e11f2703e7e21f81f23108af08f9396135961214e9428d122c502fa089f5113eb222c81f3110c4080bc23e4f88461cd10963851f4313e8e27d3c4faf88bd3a381017847c9c096135961270b0c24696084a1081081205c088f8110fa604444088457847c9ae1447c2887d30a22214422bc23e4d72a23e5443e9951112a2115e11f26b9711f2e21f4cb88897108af08f935c988f9310fa64c444988457847c9ae6c47cd887d3362226c422bc23e4d71623e2c43e98b111162115e11f27020408103984edc397ad6046bc4472c26a8657e26afc4f5f8903b7e23b8101f6221851cc276e1cbd6b0bf1237e22396135427e040810207309db872f5ac08d3888e584d50ca8c4d5189ea3120768c477020308c430a3984edc397ad61462468c4472c26a848af08f938102040813b110c3970a165d1c4b238944712046c44310202f08f938d88861cb850b11c080bc23e4ee84b27848d7cb09acb090a74a146891628140bc481f887e04e2408c422bc23e4eea225f44481447111c0812c26a167848d2a75f02e6221881017847c9dcc4430e605ec44310202f08f93bd88861cc0813b110c39811b110c4080bc23e4e362218728e040812c26a14c40812c26a1788461ccf091a54ebdc4081020408101f2a20a16246854a7e0408102040808951050b12342a522bc23e4ee84be884e1628810bf10fc085188457847c9c08df887e0468c422bc23e4ee9e2593c4590204080fb110c38727e040810184621870e48af08f93ba12c5e9d1c08102584d539f810204b09aa722bc23e4e04081020405e11f26285891b2c26b2c24e161848d2c1094210210240bbc02258044a0088a16407c0887e02204422bc23e4fc84b1ef8144b02894051142c80f8510fc044288457847c9f90963df0a896151282a2285901f2a21f80895108af08f93f212c7be1712c2e2505c450b203e5c43f0112e2115e11f27e4258f7c262584c4a0988a16407c9887e0224c422bc23e4fc84b1ef86c4b0d8941b1142c80f9b10fc044d88457847c9f90963df058960b128162285901f1621f8088b108af08f93f212c7b0202f08f9381017847c9c0a1f887e0508c422bc23e4d42c8102040ee388edca34303d84e658485af90963d810207909eac3f02040f213d58457847c9cb09acb090a74a146891628140b2088b20405e11f276411163df28890287e21f81423108af08f937b020408102584d42a74a7e040810204b09a854e948af08f93f213d58a2040b2188b1ec0816471163d8102c9e22c7b02fb222c81017847c9df64458f57a74702040961270ab2040961056be4258f61848d2c109421021024101f0221f80881108af08f9380f8510fc044288457847c9c07ca887e02254422bc23e4e03e5c43f0112e2115e11f2701f2621f80893108af08f9380f9b10fc044d88457847c9c07c5887e0222c422bc23e4e040812c26a84fc08102584d50915e11f270202f08f9396135961214e9428d122c50281017847c9c081020405e11f26bd3a381025849c2c3091a54303884e7884620848540108120f213df212c71f425cf170223e0443e981111022115e11f26b8511f0a21f4c288885108af08f935ca88f9510fa654444a88457847c9ae5c47cb887d32e2225c422bc23e4d72623e4c43e993111262115e11f26b9b11f3621f4cd8889b108af08f935c588f8b10fa62c444588457847c9c0812c26a860408102064fc464edcbd6b0237e22396135427e040961354302040810324623276e5eb5811a3111cb09aa122bc23e4e0408193f1193b3f02040c9188c9d915e11f272c26b2c2429d2851a2458a050207e21f81023108af08f938143f10fc0a1188457847c9d8bc4b1f887ec4e2588c422bc23e4d62881017847c9c080bc23e4e0405e11f2702f7e21f817a3108af08f935e9d1c080bc23e4e04b09acb09385861234b0425084084090407c0887e02204422bc23e4e03e1443f0110a2115e11f2701f2a21f80895108af08f9380f9710fc044b88457847c9c07c9887e0224c422bc23e4e03e6c43f011362115e11f2701f1621f8088b108af08f93810204b09aa13f020409613542457847c9c080bc23e4e584d6584853a50a3448b140a0405e11f270204081017847c9af4e8e040961270b0c246950c0e2118a212c82121500420483a84efa84c9c7d09e7d0973af8089f0513e2a27c5c4f8989f1b106891628140810158445aa881021848d2c109421021024102040810200b0928d122c5028102084a10810812056135561110b011022118103584f52a204422d6022144230206b09ea54428845ac044a8846040d613d4a895108b580897108c081ac27a9512e2116b011262118103584f52a24c422d55362226c4230204081cc276e1cbd8102584853eb09ea544d8845a8d122c502810158445ac08102040561116a9d7b8817425f44270b1440810205d0962f4e8e040561116b0c24696084a1081081208100584352c0802c21a960401610d4b0200b086a5810204b090a74b0205d097ac161251a2458a0502040a213858a20401610d4b04250840840902b09aab088855d0202204422d60404428845ac080895108b5810112e2116b020224c422d60226c4230206b092bd44d8845a8d122c502810207909eac5102043091a5821284204204820408102040161251a2458a0502041094210210240ac26aac2221604081020408089b108b51a2458a0502041090a80210241020010812056135561110be427be4258e3e84b9e4080881108b5810110a2116b0202254422d604044b8845ac080893108b58089b108c081ac27a951362116a3448b140a040810158445aac5102043091a5821284204204820408102040161251a2458a0502041094210210240ac26aac2221604081020408089b108b51a2458a0502041090a80210241020010812056135561110bd4277d4264e3e84f3e84b9d2f08faf089955a1145a106
  have hit : verify 39 4611686018431582209 4611686018439970817 9161678076528701029 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_21s14 {v : Nat → Bool} {b : Nat} (g : Valid 4611686018431582209 v b) (f : Fits v 4899916394583293953 9161678076520312421) : False := by
  let c := 0xb011060220650088a81111022260442646040810320223276e5ec0812c2429f584f52ab088b5810204028088285891b0204b090a71610d4aac26aac22214a8c0440c5205a2403440d02912040813884c8c081ac27a9558445ac0802c24a35584d5584442955a1062942d1281a206a1489020509c42646040d613d4aac222d6040161251aac26aac22214aad08314b168960d10358a44b158962312c4e2132302040819591193b72f6040819591193b4fac27a9558445ac0810206564464ed3a58102058544142c48b0928d56135561110a5568418a2c510ad1211a206854890202b09a9180ac26aac22214aad083148d68918d10346a448101584d48c056135561110a5568418a4eb449c6881a75224080ac26a4602b09aab088852ab420c52f5a25e3440d7a91204081020657c464edcbd6b02f4e213561352302040817951050b1235584d5584442955a10628bd3a3810168418a4080b420c5205e3440d02040bd3884c8955a10628bd3c081020750993b72f60405611129ac27a565849dac08102040819151193b142c48d810158444a0b0869596135961270b0c24696084a10a058288a051150a2221444c2884c8c0810206414464edcbd8102584853eb09ea5561116b020402c2882c48d81025848538b086a556135561110a54a2c54450a88a951112a2265442646040810322a23276e5ec0812c2429f584f52ab088b58100a262091b0204b090a71610d4aac26aac22214a9458b88a171152e2225c44cb884c8c081020645c464edcbd8102584853eb09ea5561116b00d2e20d81025848538b086a556135561110a54a2c4c450988a93111262264c4264491624081193111a18103226232772c2429d2ab088858102040c8988c9db97b0204b090a7d613d4aac222ac20ad4a9458d88a1b115362226c44cd884c8ea6c4f4d89c9b1204084d88851e46c464edcbd810233622343020646c464ee584853eb09ea5561116a54a2c2c459589aad13d5a272b44810215a2214792d1193b72f5aac8c4593884d584d489581020408192d1193b72f5ac08d6888e584d50c08192d1193b96135961214e2c22a9541624aa44d5489ea913952240511884725223276e5eb5854891a9111cb09aa1819291194081ea911eb9c9488c9dcb09acb090a74b02040ca188851b28102040f6188851bd73d4264ed584d55844458494a940a3448b15020408103a2e20b1234295810204b090b54f02040e8b882c48d810158445a8b086950a96040c8b882c4c08192710991c858991b132262645c416246852b020651c44686040813c25e8d0c081ac27a5658485aa7c858991b132262645c416246c08192710991812c242ac222d458434a854aca04081020765c416246852b02040961216a9e04081d97105891b0202b088b51610d2a152c08102040e4b882c48d0a56040812c26a853c0810392e20b1236040561116a2c21a542a58102040813c25e950a34f0204081e97105892a36040f63888d0c0802c22a36584853a50b0206a5c41626040810132e20b124c8c0810204084b888518b1235584442958102584842c096121961054fac22a95abd73d4264ed68450284283010900258088301103280448101302213230206b09ea5561116b0200b086a556135561110a546022062902d1201a206814890202b088b580ac26aac22214aad083148108d103408101584442955a106290231a206810202b088852ab420c5204e3440d02040561110a5568418a5eb44bc6881af5224080ac26a4602b09aab088852ab420c517a7470204080b420c517a78103584f4acb093b5810058434acb09acb09385861234a860405a10629c4273c42314425904242a102c14450289020261442646040d613d4aac222d60401610d4aac26aac22214a9458a88a15120404ca884c8c081ac27a9558445ac0802c21a95584d55844429528b171142e24080997109918103584f52ab088b58100584352ab09aab088852a516262284c481013262132302040961214e95584442c081ac27a955844558415a9528b1b1143622a6c444d8899b1099181020306c430e5ec0812c2429f584f52ab088b52a516162408102030b4430e5eb580b27109ab09a912b0204b09aa1812c26b2c2429c584552a82c481020406148861cbd6b02352223961354302030a4430a2584d6584853a581038846142b09aab0888b092952814689162a040810200b086950a94c40810206b08aa56af788461cc081020401610d2a152ace2139e211850b422814214180848017509df509938fa13cfa12e
  have hit : verify 39 4611686018431582209 4899916394583293953 9161678076520312421 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_21s15 {v : Nat → Bool} {b : Nat} (g : Valid 4611686018431582209 v b) (f : Fits v 4611686018431582209 8873447700368600677) : False := by
  let c := 0x7c044fa089f5113eb222cfb889f3110c7cb44f86881be5224080ac222d602b09aab088852ab420c5388461cd10963851f4313e8e27d3c4faf88bd3a3fa589f4f13ebe22f4f0204081cc276e1cbd810158444a6b09e95961276b0204081f151050b123604056111282c21a56584d65849c2c3091a5821284283e0a27c544f8b89f1313e3627cb44f94890207d0c4428e07cc443103e6221881f591167108c2872e1584d55844458494a940a3448b150207c5c4162607cc443103e6221881f591167108c2872e3e5627c8c4f93884c8fc2c4f8d89f1313e2e20b1234295fa589f4313e8e22343f4b13e86240810207108c2872e2784bd1a18102040e613b70e5ec081f2710991d613d2b2c242d53fc2c4f8d89f1313e2e20b1237e5627c8c4f93884c8c09612796121561116a2c21a542a55a1140a10a0c042400960220c0440ca01115022220444c0884c8ea044f408903b0223b810180221851cc276e1cbd8102302223430204604446be584853eb09ea5561116a28110d022120442c0885011050b12360408c0888d0c081181111af961214e2c21a95584d5584442951808818a40b44806881a052240ac481189027109918102040b2088b17b97b020408e0888d7a7d613d4aac222d604081023822235e9d2c0810202a20a1624584946ab09aab088852ab420c52ea225f444a2789447111d12c4810207744476e5ec080ac22253584f4ab58102040a0a88285891b0202b088941610d2b2c26a167848d2a75fc5d12e62218b968970d1035ca44810158445ac056135561110a5568418a5cc4430e78be25ec44317ad12f1a206bd4890202b088b580ac26aac22214aad08314bd88861cf13c49d8886204e3440d02040561110a5568418a4ec4430e788e246c44311ad1231a2068d4890202b09a9180ac26aac22214aad083148d88861ca3812b110c4080b420c52562218730206ac4430e607ac443103984ef88461cbd81020263440c4c8c05a1065611129ac27a55ac080c0b10c39810183621873020304c430e604060b8861cc060a88620143440cc1510c39142c48d81020263440c4c8c05a10656111282c21a56584d42cf091a54ebdc40810202c9c42644ab5810204080b151050b12946c0810202c544142c48d810158445a8b086a52a160408068d1068b13020408c6888d3a55468888d1131a2132255a8c2c41858868d1091a21634428688285894a3461621a3442468858d10a1a20a16246c08098d10991812c24eac222d4584352950a1a040810142a20a1a2c4c081023522236a9d4162286c450988a171142a20a16246854b02040810133620d16249918103584f52ab088b58100584946ab09aab088852ab420c52e84be884e16288568908d10342a448102040816431162f72f5ac0853884d584d48c08102042544142c48d56135561110a5568418a46b448c6881a3522408102040e613b70e5eb5811a7109ab09a9181020408ca88285891aac26aac22214aad08314ba78964f11640810185a21870e6040593884c8ac2c458d88b131162e22c544142c48d0a560408100a1a20a1a2c4c0ec688ef81a23034430e1caa3444468898d109911858868d1091a21634428688285891a14a86810204050a882868b1303b5223be1488c2910c3873020408103984edc397ad6040810184e21870e49ab09a918102040810203054430e1c8a16246ab09aab088852ab420c52e84b17a7470251a206810204a9c42644aad08314ba78964f11640810203034430e1c868102040810184e21870e49912ab420c52e84b17a781a8d10340f46881a040ec68819dc080c0d10318e613b70e5ec0810131a206264602d0832b08894d613d2b2c24ed600c2c40d00d1a2068048d103402c6881a0285442850d1030a16246c0810131a206264602d0832b088941610d2b2c26b2c24e161848d2c10942140b051140a22a1444428898510991d4289e8512076144770203014430a3984edc397b0204614446860408c2888d7cb090a7d613d4aac222d450a21a14424288585105891b0204614446860408c2888d7cb090a71610d4aac26aac22214a9458a88a151152a2225444ca884c8ea544f4a8903b2a23b810182a21851cc276e1cbd810232a223430204654446be584853eb09ea5561116a50b10d2a2144c412360408ca888d0c081195111af961214e2c21a95584d55844429528b171142e22a5c444b8899710991d4b89e97120765c477020305c430a3984edc397b020465c446860408cb888d7cb090a7d613d4aac222d4b1621a5c41b020465c446860408cb888d7cb090a71610d4aac26aac22214a9458988a13115262224c44c9884c8922c4949890931232622343023262238174259193111af961214e95584442ea4c4f498903b2623b810182621851cc276e1cbd810232622343020464c446be584853eb09ea556111561056a54a2c6c450d88a9b111362266c4264753627a6c4e4d89d9b11dc060d8862040ba12f58c1b10c28e613b70e5eca6c484d8919b111a18119b111c0ba12c8cd888d7cb090a7d613d4aac222d4a9458588b2b1355a27ab44e5689dad11dc06168862040ba12f58c2d10c28e613b70e5eb559188b27109ab09a912b2ad1355a27ab4481dad11dc080c2d10c28e613b70e5eb5856891ad111cb09aa1811ad111c0ba12c8d6888d7cb09acb090a7161154aa0b1255226aa44f5489ca913b5223b80c2910c40817425eb185221851cc276e1cbd6b0a91235222396135433a9123522238102030a4430e5c5d09646a4446be584d6584853a5810205cc4430e5c408102f6221872e2040813b110c3971020408d88861cb88103b8623b73021622188144311442c4430e5c21469d7c08102c6221870e6040a2188851c081021622214662040e613d77c4230e5c28ba12f58ac26aac2222c24a54a051a2458a8102040e613b7ae5c408172710991b858971b12e2625c5c416246852b02040810205cc4430e5c2746860408103984edc397b0205c9c42647584f4ab5b858971b12e2625c5c416246c08172710991812c242ac222d458434a854b02040bd88861cb8810205f1c446852deac4bd1897a7109912ad6f1625e2c4bcd8979312f2e20b12946de2c4bcd8979312f2e20b1236040bd3884c8c096121561116a2c21a94a858102040e613b7ae5c40813a7109919c58939b1272624e5c416246852b0204081cc276f5cb8810234e2132318b123362464c48cb882c48d0a5604084b882c4c085888620770c47703586235e613b7ae5c42ac4851890a7109918458909b121262425c416246852a851c08102042c4430e5c218103584f4acb090b58100584546cb09acb090859e1234a9d7c08102c6221870e6040b13884c8d82c4b0d8961312c2e20b123429581020408102c6221870e53a34302040812c24e85cbd8102c4e21323ac27a55ad82c4b0d8961312c2e20b1236040b13884c8c096121561116a2c21a542a5810282e20b13020509c426468162506c4a0989417105891a14ac08102040a0b882c4a7468604081dd111db97b020509c42647584f4ab5a058941b128262505c416246c08142710991812c242ac222d458434a854b02040810382e20b1234295810206b09e956b02040e0b882c48d810158445a8b086950a9604060b882c4c080c271099160588c1b118262305c416246852b02040810182e20b129d1a181eb111ec080c2710991d613d2ad58162306c460988c17105891b020309c4264604b090ab088b51610d2a1529881020401610d2a152c08102040ecb882c48d0a560408102584d53a34302040ecb882c48d810158445a8b086950a95dc0810200b08a8d4a1604080ac22214ac0812c24217584552b5e613b7bc4230e5c28ba12f58b422814214180848012ef00896011280222859e811390227604476e7502240812c2421604b090cb082a74b0060220680ac222ac20a5358494afb09cb5f212c7be4112c8222cf6089cc113b8223b7302040961054e960405610529ac24a57d84e5ad904458f7ca227b444e6889dd111db9d688902040810282a20a16246858140d1034b082a74b0281a20680ac222ac20a5358494afb09cb57b02040810202c9c42644ab54a9e040810202c544142c4a51b0204080b151050b1236040561116a2c21a94a85810201a3441a2c4c08c6888e51a26a3445468888d1131a2132255aa54e30b1061621a3442468858d10a1a20a162528d1858868d1091a21634428688285891b02026344264604b093ab088b51610d4a54286810204050a882868b1302040810142a20a162468581aa911ac08102028544142c48d961350a9d2c081020409e12f469d2b581020469c4469c9ab09a918100584946ab09aab088852ab420c53c84f5628f218964311640846881a04080ac20ad4aad08314b2188b1ef91c4b2388b20463440d02040561056a5568418a591c458f7c9e2593c4590271a206810202b082b52ab420c52c9e22c7be5f12fb222cbd68978d1035ea448103bbe23b73015844558415a955a106297d91163d5e9d1c080b420c520405a1062902f1a206810205e9c42644aad083145e9e040810158444a2c2b03c84b358455ecb093b581020408102c2a22c7a285891b0202b088941610d2b2c26b2c24e161848d2c10942140b051140a22a1444428898510991810205014450b12c0f212cd61257aac222d604080585105891b0204b090a71610d4aac26aac22214a9458a88a151152a2225444ca884c8c0810282a22858960790966b092bd561116b020144c41236040961214e2c21a95584d55844429528b171142e22a5c444b889971099181020505c450b12c0f212cd61257aac222d601a5c41b0204b090a71610d4aac26aac22214a9458988a13115262224c44c9884c8922c48102326223430207909eac961214e95584442c0810282622858960790966b092bd56111561056a54a2c6c450d88a9b111362266c426475362786c4b0d8941b1142c4b03d84e7c84b358495eab088b52a51616278b44b168942d1142c810164e2132303d84e558445af90963d2b02050b4450b2040961216be4258f6040f213d592c26b2c2429c584552a82c4f1489629128522285902046a44468607b09ccb090b5f212c7b02040ed488edcbd814291147909eac96135961214e9604081020770c4428ddb97b02040a2188851a8f213d58ac26aac2222c24a54a051a2458a810204081e17105891a14ac08102584d50a781020785c416246c080ac222d458434a854b020408102c2e20b1234295810204b09aa14f02040b0b882c48d810158445a8b086950a96040a0b882c4c08142710991a058941b128262505c416246852b020511c44686040810284e2132255ac0813c25e8e584d50a7a058941b128262505c416246c08142710991812c242ac222d458434a854aa1640810204b090a74a160408102584853a50b020408102784bd2a1469e0408103b2e20b12546c081dc7111a18100584546cb090a74a15db9810202b088852b0204b082a7d61154bec272d7c84b1ead08a05085060212004b01106022065008902040812c2429d2b580981109ab09a918100584352ab09aab088852a301103148168900d10340a448101584d48c056135561110a5568418a40846881a04080ac22214aad083148118d103408101584442955a106290271a206810202b088852ab420c52f5a25e3440d7a912040561352301584d5584442955a10628bd3a3810204b09aa70d02040561116a5568418a40802c21a56584d65849c2c3091a543020408100584352950a1a04080ac22214aad08314e2139e211882121508160a2281448102040961214e95ac04c2884d584d48c0802c21a95584d55844429528b151142a240810204b090a74ad602654426ac26a460401610d4aac26aac22214a9458b88a17120408102584853a56b0132e21356135230200b086a556135561110a54a2c4c45098902040812c2429d2b580993109ab09a91810204b090a74aac26aac22214a9458d88a1b1153626a6c4810233622343020306c430e6584853a56a89b11336213561352254a2c2c481aad11ac0593884d584d48958102584d50c096135961214e2c22a95416240d5488d6046a44472c26a860406148861ccb09acb090a74b0207108c395613556111161252a5028d122c54081020401610d2a152a881020401610d2a152d0c445062040810200b086950a95df10947108c395a1140a10a0c042400bc84f7c84b1c7d0973c
  have hit : verify 39 4611686018431582209 4611686018431582209 8873447700368600677 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_21s13 {v : Nat → Bool} {b : Nat} (g : Valid 4611686018431582209 v b) (f : Fits v 4611686018431582209 9161678076520312421) : False := by
  by_cases a : v 58
  · apply Lit3_21s14 g
    change Fits v (4611686018431582209 ||| (1 <<< 58)) 9161678076520312421
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 58 = i) ▸ a
  · apply Lit3_21s15 g
    change Fits v 4611686018431582209 (9161678076520312421 &&& ((2^64-1) ^^^ (1 <<< 58)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 58 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_21s11 {v : Nat → Bool} {b : Nat} (g : Valid 4611686018431582209 v b) (f : Fits v 4611686018431582209 9161678076528701029) : False := by
  by_cases a : v 23
  · apply Lit3_21s12 g
    change Fits v (4611686018431582209 ||| (1 <<< 23)) 9161678076528701029
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 23 = i) ▸ a
  · apply Lit3_21s13 g
    change Fits v 4611686018431582209 (9161678076528701029 &&& ((2^64-1) ^^^ (1 <<< 23)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 23 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_21s9 {v : Nat → Bool} {b : Nat} (g : Valid 4611686018431582209 v b) (f : Fits v 4611686018431582209 9161678076528766565) : False := by
  by_cases a : v 16
  · apply Lit3_21s10 g
    change Fits v (4611686018431582209 ||| (1 <<< 16)) 9161678076528766565
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 16 = i) ▸ a
  · apply Lit3_21s11 g
    change Fits v 4611686018431582209 (9161678076528766565 &&& ((2^64-1) ^^^ (1 <<< 16)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 16 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_21s7 {v : Nat → Bool} {b : Nat} (g : Valid 4611686018431582209 v b) (f : Fits v 4611686018431582209 9161678076528766581) : False := by
  by_cases a : v 4
  · apply Lit3_21s8 g
    change Fits v (4611686018431582209 ||| (1 <<< 4)) 9161678076528766581
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 4 = i) ▸ a
  · apply Lit3_21s9 g
    change Fits v 4611686018431582209 (9161678076528766581 &&& ((2^64-1) ^^^ (1 <<< 4)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 4 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_21s5 {v : Nat → Bool} {b : Nat} (g : Valid 4611686018431582209 v b) (f : Fits v 4611686018431582209 9161678076528766837) : False := by
  by_cases a : v 8
  · apply Lit3_21s6 g
    change Fits v (4611686018431582209 ||| (1 <<< 8)) 9161678076528766837
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 8 = i) ▸ a
  · apply Lit3_21s7 g
    change Fits v 4611686018431582209 (9161678076528766837 &&& ((2^64-1) ^^^ (1 <<< 8)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 8 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_21s3 {v : Nat → Bool} {b : Nat} (g : Valid 4611686018431582209 v b) (f : Fits v 4611686018431582209 9179692475038248821) : False := by
  by_cases a : v 54
  · apply Lit3_21s4 g
    change Fits v (4611686018431582209 ||| (1 <<< 54)) 9179692475038248821
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 54 = i) ▸ a
  · apply Lit3_21s5 g
    change Fits v 4611686018431582209 (9179692475038248821 &&& ((2^64-1) ^^^ (1 <<< 54)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 54 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_21 {v : Nat → Bool} {b : Nat} (g : Valid 4611686018431582209 v b) (f : Fits v 4611686018431582209 9179692476111990645) : False := by
  by_cases a : v 30
  · apply Lit3_21s2 g
    change Fits v (4611686018431582209 ||| (1 <<< 30)) 9179692476111990645
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 30 = i) ▸ a
  · apply Lit3_21s3 g
    change Fits v 4611686018431582209 (9179692476111990645 &&& ((2^64-1) ^^^ (1 <<< 30)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 30 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
end Cert26.L3
namespace Cert26.L3
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_24s2 {v : Nat → Bool} {b : Nat} (g : Valid 17184063489 v b) (f : Fits v 17184063493 4500464437642866549) : False := by
  let c := 0x10204081e4268b1ebc81020405858814689170204080b0b1028d122e0409d6889d757085bb5ead65622c2c458d88b131162e22cac459188b2710991562c48d0baad1345a278b44b168972d1204eb444f02057085bb9d6889d5af5cb1e34810164e2132302040810205709daf562c48d561110bac268f5a958102040eb688e9db97b0204081b0b1028d122e04081036162051a245c0817c24ebab842ddaf57b2b1364626c9c4264761626c6c4d8989b17136ae2408102075b4474e5eb581b27109ab09a917702040817c24eb9eb581b27109ab09a91ae13b5eac5891a14ac08102040d0b882c4951a16040810204081a27109912a1468917020408102040d13884c8950a3448b8102f849d757085bb5eae0408102b842ddaf5702040815c2762d7ab8102040810204081ca7109912a1468916ad7c0810204081d17105892a342ba8102b842d7f709d2b76e5ec081020570978b76ae0408102040810205c9c42644a851a245ab7702040810204e5c41624a8d0a9e040ae10b777c24ead7aef213d58f20408102b842ddaf5702040815c2762d7ab810204081039162051a245ab5f02040e8b882c4ba8102b842d7f709d2b76e5ec08102040815c216ed7ab26460408102040ae13b5eac5891aac22217584f4ae909e3568da0408103c84d163d790204080f0b1028d122e0408101e162051a245c0813bd113aeae10b76bd5bcac478588f1b11e2623c5c479588f2311e4e21322ac5891a1757a268f44f1e8963d12e7a2409de889e040ae10b773bd113ab5eb963c690203c9c426460408102040ae13b5eac5891aac22217584d1eb52b0203e5c41626040810277e2275eb96408103d84e5ab4810204efc44ebd77909a2c7af2b7e23e5c47c988f9b11f162051a245d6fc47cb88f9311f3623e2c40a3448b813bf113c0810207909a3d78b277e2275d5c216ed7ab7d588f8b11f3623e4c47cb88fab11f4623e9c4264558b12342eafc4d1f89e3f12c7e25cfc4bdf893bf113c08102040561110a3448b8101584442d7085bb9df889d5af5cb1e347d588fa311f4e21322f8b11f3623e4c47cb8902040e9f88e9cbb810277e2275d5c276bd58b1235584442eb09a3d6a54fad09b1e8102040e9488e9db97b0204080a0b1028d122e04081014162051a245c0813a9113aeae10b76bd5c08102057085bb5eae0408102b842ddaf5702040815c2762d7ab810204081039162051a245ab5f02040e8b882c4ba8102b842d7f709d2b76e5eb5810204081dc274addb97b02040817c24ead7aef213d59a426af1a40810207b09e397ad60408102057085bb5eac9ab09a9181020408102b84ed7ab16246ab09aab08885521342ab426cb423c520408102b842ddaf570204081e4268b1ebc81020407c58814689170204080f8b1028d122e0409df889d757085bb5eacfc08102057085bb5eae0408103c84d163d79020408088b1028d122e04081011162051a245c0813a3113aeae10b76bd5915e11f270202b0888580ac222ac20ad57847d7844caad09b2d08f2d08a178a1328a12a8a1230a10a0a10602120021100210802104
  have hit : verify 39 17184063489 17184063493 4500464437642866549 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_24s4 {v : Nat → Bool} {b : Nat} (g : Valid 17184063489 v b) (f : Fits v 21479030785 4500464437642866545) : False := by
  let c := 0x102040810275a2275ced5af810202c4c412342c081020408101584442af5cb1e348101584442eb09a3d6a5562e22c4c458b88b151050d135ad1202c5441502040810158445a950a34b84284bb80b15105408102040561116a5428d2e10a135c276bd58b810204081ec26af1eb9770271a227ac6890271a2278102040f21347af164e3444eb9dab5ea8d1061621a3442468824685d4689a0d13c1a258344b868902026344264604024688246ab088855eb963c6902026344264604024688246ab08885d61347ad4a963442468858d10a1a20a1a26b1a216344286882891a21a34418589020263442646040d61347aac222d4a851a50d105097658d10a1a20a2468868d106162408098d109918103584d1eab088b52a146943441426b84ed7ab161a040810205f093ae76ad7c081b2710991d8589b1b136262091a14aec5c4d8989b171362a20a1a276ae240d8a882a040810202b09a912a1469708509770362a20a810204080ac26a44a851a5c21426b84ed7ab17020408102f849d73b56be04081a151050d13020402e10a12ee0402e10a135c276bd58b8102040ae13b5eac5c0810205709daf562e040810204081ca7109912a1468917020408102040e8a88285892a342ba8102b84bc5f709d2b76e5ec08102057097bb562e040810204081727109912a14689170204081020409ca88285892a342a78102b84ec5df093ab5ebbc84f563c8102040ae13b5eac5c0810205709daf562e04081039162051a245c08102040e8a882868b12ea040ae12f17dc274addb97b02040810205709daf562c9918102040805c214ac5891aac22217584f4ae909e3568b420cda040810204ef444eb9dab5f0204078988246858102040810202b088855eb963c690202b08885d61347ad4abc5c478988f1711e2a20a1a26b7a24078a882a040810202b088b52a14697085097701e2a20a810204080ac222d4a851a5c21426b84ed7ab17020408103d84d5e3d72ee04efc44f5bf1204efc44f0204081e4268f5e2c9df889d73b56bdf5623e2c47cd88f931048d0babf1347e278fc4b1f8973f120407d3884c8c080f931048d561110abd72c78d20407d3884c8c080f931048d561110bac268f5a957cb88f9311f2e23e54414344d6fc47cb88f951053e4c47cd88f8b120407d3884c8c081ac268f558445a950a34b84284bb7cb88f951053e4c47cd88f8b120407d3884c8c081ac268f558445a950a34b84284d709daf562cfad09b2d0831e8102040813a9113ae76ad7c0810142a20a1a26040805c21425dc0805c21426b84ed7ab1702040815c276bd58b8102040ae13b5eac5c0810205709daf562e04081039162051a245c08102040e8a882868b12ea040ae12f17dc274addb97ad6040810207709d2b76e5ec0810205f093ab5ebbc84f566909abc690204081ec278e5eb58102040815c276bd58b26ac26a4604081020170852b16246ab09aab08885521342ab426cb423cb420c520408102b84ed7ab1702040810277e2275ced5af810203e54414344c08100b84284bb8100b84284d709daf562cfc0810205709daf562e040810204e8c44eb9dab5f0204044a8828689810201708509770201708509ae13b5eac5915e11f270202b0888580ac222ac20ad57847d7844caad09b2d08f2d08a2d083178a1328a12a8a12382121021100210802104
  have hit : verify 39 17184063489 21479030785 4500464437642866545 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_24s6 {v : Nat → Bool} {b : Nat} (g : Valid 17184063489 v b) (f : Fits v 17185112065 4500464433347899249) : False := by
  let c := 0xa0112202264044e8089d81139022680448102c0222c5c48110902216044280882868b12d60408100a0220a1a2c4f90966909abc7ae6b0224081e8111eb58103c84f566909abc5f0207a0447ad604028088284e909abcae12f17dc272addba65a011350227a044e4089d8113a0223a76e5eb581081110c0810207909eac5cbe1022214fa426af2040ae12f7702b84eeb84bc5c7093c204442ae284c91b48808990113a02276044e4089e8113c02258044b8089781127022275eb963c81ec278ac222ac20ad5eb9ac0890202b09a9180ac26aac222157c0805011050980ac26aac22216b84bc5f709cab76e99408102042044429deb580981109ab09a91810204028088285891aac26aac22216040ae12f7702b84eeb84bc5c7093c204442ae284c91a909a15500890204081020550853a76e5eb58102a84e856909abc8103484d5e5509d550852e8103484d5e5509d55097550852b690205509d0a80ac26aac22216040561110b5427554214ba040561110b542755425d54214ad484d0ac509945091aa8948992913a52276a44e54890185221880a171059108c0a7ae60408044230285c0813a9113aeae10b5fdc272ae04081009842c6bd73020130868bee13956442304421425dba650185221880a171059108c0a81009842c69108c11085098102b842ddc0221182210a131c24f0a9110ab8a13247a451358a27b144e628903a8a23a8102b842d7f514474addb97ad6044c443102040815c276bd58b2211815a426af20408102040ea288e95bb72f5ac0804c21a2f484d5e1108c1108509d3289ae513dca273944ef2890204022118142e040be1275d5c216bd5bb72f5ac0c9888620408102b84ed7ab16442302b484d5e4081020408100984345ab76e5eb58100984345e909abc221182210a13d6913ad627bd44eb988e5eb581d3110c408102040f213d58bd58b2211815a426af204081d7311cbd6b020130868bd213578442304421426040f7b88f5ac080442302b484d5e40e5888620725c416442302bdd22408102c6222c5c62040816171162e164423029ac080442302bc84b3484d5e3d730206909abc80c1710c4081a426af08846050b8102040be1275cf5ac081e427ab3484d5e57085afee139570206909abc81009842c6c081009842c6b581e4259a426af1eb9810204081a426af17851b02b84bc984345f709cab221182210a12edd3281008846054080442302a04022118150201108c0a810088460540e9888620745c4164423029d3b72f5ac081021622214e6204081097110a716442302b484d5e40810204081009842c6ba76e5eb581009842c6e909abc221182210a130206909abc815c25f5c216ee0402610d164423044214263849e384855c50992369022622188102040ae13b5eac59108c0a8111b106ab09aab088858100984345c056135561110a442304421426064c443102040815c276bd58b22118150323620d56135561110b020130868b80ac26aac2221488460884284c0e988862040810202b09a915eac59108c0a81d1b106ab09aab088858100984345c056135561110a442304421426040221181501584d5584442c080442302a02b09aab088858101584442c080ac22216040561110b0202b088858101584442c0813a7109918139b106ab088854ebd72c7903d84f15844558415abd730202b0888580c1710c4080ac222148846050b8101584d48c056135561110b5c216bfb84e55c080ac22216040561110b020408102040561110a9d7ae58f202b088ab082b57ae604080ac222146c0ae12f2610d17dc272ac88460884284bb74ca04080ac26a44c408101584d488b221181502040221181435584d5584442c080ac26a4602b09aab08885221182210a130202b08885815c25f5c216ee0402610d164423044214263849e384855c509923521342b018522188102a84e971108c098100884604d509d550972b8102a84e9740810204081a426af1eb976ea040d21357954274b8c40810204081a426af1eb976ea040d21357954274b8884604c08103484d5e1881009843459108c09aa13aaa12e56d2040aa13a5d02040810202b082b57ae5dba8101584442d509d2e3102040810202b082b57ae5dba8101584442d509d2e221181302040561110a620402610d164423026a84eaa84b95a909a1581542755425d542565421644230442122a284ca2848d5088102040813c5113ae76ad7c08111b10689810201708509770201708509ae13b5eac5c081020408102f849d73d72ed5af810323620d13020408100b84284bd72ee0402e10a135c276bd58b81020408103a9e2277af162e5f03a2a20ae8989d1b106891702040ecd883458981020726c41a2c4c0810206a6c41a2c4b58102040810204e6c41a2c4a75eb967b09abc7ae6040817c24eb97c0805c21426b84bc5f709cab76e99408102040ea188e9db97a86040810204081ec26ae5ebc58b97c7090a78102b84bc5c7093c7090ab8a132470205509d0a815427554214ba05509d55097550852b8a1328a12354a4268a422a2420a04210120408102b84ed7ab1702040815c276bd58b8102040e858814689170204081ec26af1eb98102b84bc5f709cab76e9940811c2429e047093c7090ab8a13247020550852e815425d54214ae284ca2848d52909a2908aa108c210888108401082105a1365a11e5a1175a106
  have hit : verify 39 17184063489 17185112065 4500464433347899249 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_24s8 {v : Nat → Bool} {b : Nat} (g : Valid 17184063489 v b) (f : Fits v 4415230574593 4500464433346850673) : False := by
  let c := 0x54044e8089d811390227a04481601116408030110336b0088b1a407c0887d684d86022063cf350226804480b423c301103366902026044264604080581105891aac22217584d0afb09e357ae5dba280885811090221a04414088a8111102226044264750224081ec278e602d09b0c0440c79ec0816011163c80b423c30110336d613d68ac222d4a851a245d509d0ab8089781127022275f6011204081ec272d5ec08030110336f213d68f2e84bd63c0447c0887d684d86022063d5427554214baa42274844ed089ca113d42240816211163480b426c80d1031e79020404068819b34810204040b882c48d0bac26857d84f1abd72edd2054440b88813110362202c455089aa112040f613c7301684d901a2063cf6040b1088b1e405a11e4068819b6b09eb46a5428d122ea84e8540813a1113af810207909eb4797425eb203e8443eb426c80d1031eaa13aaa10a5d53113a62276c44e5889eb112058c44590202d08336b1888b1a407d8887d684d968418f3cd5889a311202d08f2d0833668c2b118162306c460988c17105891a17584d0afb09e357ae5dba60a88c17118262306c460588c2b13562240816311163c81db111dfb09e3980fb110fad09b2d0831e7ba3113c62258c4458f206909e2d08f2d08336d613d68d4a851a245d509d0ab98897b1127622275f6311204081ec272d5ec080b420cdbc84f5a3cba12f58f3111f6221f5a1365a1063d5427554214b8c548c4e9189da31394624081020223440cd9a35810111a2063dec26af1eb976e912a2225c44498889b111162051a245d509d0a8102e84bd6405a1364468818f5509d550852ea9389d2713b4e2729c4f5389aa71344e2405a11e4c68819b346b020589c458d202d09b263440c7bd84d5e3d72edd265444cb88993113362262c40a3448baa13a150204e9c44ebe04081e427ad1e5d097ac80fa710fad09b263440c7aa84eaa84297138102040810202a3440c79e3d72edd40810153620d122ea84e8540810204081006162063cf1eb976ea04024588245d509d0a8102040810201a3440c79e3d72edd4034b882ea84e85408048d1033680b426c48d1031ea8b89d1713b2e2725c4f4b89020585c458d202d09b163440c79e3d72edd4080b420cda02d09b2d0831eaa13a142c48d0b0205509d0a8102040f613c72edd4081020403468818f0d122ea84e853d8102040aa13a14b1e405a11e5a1066dac27ad158415ac080a8d1031e81006162063d0201a3440c7a0402468818f40817425eb202d09b163440c785891a1604080b420c79ec080b420cdb584f5a2b082b5aa13aaa10a5c8c2265508460890a8489d0913b12272244f448902040b0488b1a3680f8910fad09b1e79020405a11e6cd20404c4884c8eb09a15f613c6af5cbb7450910b12212244344883448baa13a14b09136122408102e84bd63c8103584f4ae909e3568d9e1223e2443eb426c7aa84eaa84297542c4e8589d8b13916240810202d08f3668d60405a1363dec26af1eb976e8a162162c424588245d509d0a8102040d213578d1b407c5887d684d8f5509d550852ea8d89d1b13b362726c481020405a11e6cd1ac080b426c7bd84d5e3d72edd1a54434b882ea84e8540810206909abc68da03e6c43eb426c7aa84eaa842972c4c4d89890204081020144c414e9db97ad60402898829d6909abc68d9e2623e4c43eb426c7a0408103484d5e346d01f2621f5a1363d542745131052ea8b89d1713b2e2725c4f4b89a971342e24044b884568479b346b02040b0b88b1a3680f9710fad09b1ef613578f5cbb74b171362e24081020765c476e5eb58102e84bd66909abc68d9e2e23e5c43eb426c7aa84e97408102058b4458d1ebc8102077b4476e5ec08102040ed18845db97ad6040f212c7ba426af1a368102040b1e88b1a3d7902068fc468d6058fc45902c7e22c8103d84e5ad8fc458d1ebc3eb426c7aa84eaa84b850b1236040810204080b426c79e3d72edd4080a931048baa13a150204081020405a1363cf1eb976ea04044988245d509d0aa9389d2713b4e2729c4f538902040b1388b1a3680fa710fad09b1e78f5cbb749951132e2264c4122ea84e8513230205509d0a8102040f613c72edd40810202d09b1e122ea84e853d8102040b1f88b1e1f3d03484f168479b6b09eb4561116b0202d09b1e8101684d8f408102040ba12f58f1a3680fa710fad09b1e264604080b426c79ec080b423cdb584f5a2b088b5aa13aaa10a5c2c21a542c0810207b09cbc7ad60408103ae623978f5ac081020769c42644ab5810392e20b1302040d2c88d163c8103584d0afb09e357ae5dba8102040f613978f5ac0810207b09cbc7ad60408103d84e5e3d6b0204081d9b11db97af20408099b109912b020766c476e6040d611569ec272f1eb51a245d509d0a81020408103584d0abd6a9d7c08103c84d1ebcba12f595427554214b9684d9684784841430108804810204081ec278d5eb97702702227ae13b5f01f0221f5a1361808818f16044240886811050224080981109918103584f5a2b088b52a14689ae13bae12f170205709daf80b426c80d1031e8102040810206b09eb46a5428d135c2775c25e2e040810207b09e357ae5dc09d8889eb84ed7c07d8887d684d968418f305c460988c1b11816230ac4810202d0831e7b0202d08336d613d68d4a851a26b84eeb84bc598810111a2063d02b84eeb84bc5c0815c276be02d09b263440c7a0408098b1028d135c2775c25e2c9c0815c25e2e040ae12f170201a3440c7a0402468818f40ae13bae12f162468581020570978b7b0202d08336d613d68ac20ad51844caa108c11210204081a4278d5a3680f8910fad09b1e8100d1220d135c2775c25e2e0405a1363d02b84eeb84bc5c0810206909abc68da03e6c43eb426c7a0408103484d5e346d01f2621f5a1363d0202d09b1eae13bae12f16246c0815c25e2e040ae12f170202d09b1e815c2775c25e2c99181020570978b7b0202d08f36d613d68ac222d458434a858102b84ed7c0ae13bae12f16b426cb423c2420a180844025509d55097550852b81020408103d84d5e3d72edd40810200a0440a3448baa13a150202f08f93aa13aaa10a5d02040810207b09abc7ae5dba810201a2441a245d509d0a81017847c9d509d550852e81020408103d84d5e3d72edd408048b1048baa13a150202f08f93aa13aaa10a5d02040810207b09abc7ae5dba80697105d509d0a81017847c9d509d550852e80f9310fc044988457847c9c080bc23e4ea84e8a2620a5d51713a2e2765c4e4b89020685c468d60405e11f27ec26af1eb976ea03e5c43f0112e2115e11f2754274ba0408102058fc458d1ebc3f020408102c4622c68f5e115e11f27542755425c285891a1424080842304604042118230202108c118101084608c0810202108c1168d60404211823ec26af1eb976ea04042118230202108c118101084608c08084230460302c4310202f08f9342118221468917542742a040817425eb0c4080bc23e4d084608d509d550852e0210421020570978b8102b84bc5c0815c25e2e0405e11f270202f08f93815c2775c25e2c48d0a12040421182302b84eeb84bc58108210aa13aaa12eaa10a57020550852e81011122116b02a84eaa84297048102040aa10a5cd4c4056135421182204208420408102040aa12e142c48d2100584340844022b09aab0888581000841084056135561110b542755425d54214ad7847d7844caad09b2d08f2d08317a8889d1113b22272444f48890205844458d202d09b103440c79e40810081a2066cd2040561110bac26857d84f1abd72edd4081391113af810207909eb4797425eb203e4443eb426c40d1031eaa13a5d53113a62276c44e5889eb112058c44590202d08336b1888b1a407d8887d684d968418f3cd5889a311202d08f2d0833669020309c426460306c41aac22217584d0afb09e357ae5dbab98897b1127622275f6311204081ec272d5ec080b420cdbc84f5a3cba12f58f3111f6221f5a1365a1063d54274b8c544c4a8b882ea362542c48102a4e213230206b09eb4561116a542930858de8989d17105f46c4e8589020749c42646040d613d68ac222d4a852610b1bd9313b2e20becd89d8b12040ed3884c8c081ac27ad158445a950a4c216379262725c417c9b13916240810202d0833668d60729c426ac26a44a852610b1b03d2e20b8102040f53884c8950a4c216360402468818f40816171163480b426c58d1031e170201a3440c7a0401858818f4080a8d1031e810111a2063d020589c458d202d09b263440c789912a149842c6bc81009842c6c0804c2163602d08f2d0833669020408098d1031e26460402610b1aac22217584d0afb09e357ae5dba8102e84bd6405a1362468818f4081397113af810207909eb4797425eb203e5c43eb426c58d1031e170205d097ac80b426c68d1031e8102e84bd6405a1361858818f4080a8d1031e810111a2063d0205d097ac80b426c98d1031e264604080b420c79ec080b420cdb584f5a2b088b52a149842c6d509d2e2211813020103440cda05709d9644416be03e4443eb426c40d1031e80c0d103408103484f1ab45a1066d02762227ae13b60b882d7bcc447d8887d684d968418f188102b84ed7c05a1362468818f40815c276be02d09b1a3440c7a040ae13b5f01684d86162063d0202a3440c7a0404468818f40815c276be02d09b263440c78991810202d0831e7b0202d08336d613d68ac222d4a851b0202d0831eae13bae12f2610d164423026a84eaa84b95c08154274ba0408102040f613578f5cbb750202f08f93aa13a5c620408102040f613578f5cbb75020130858daa13a5c442302604080bc23e4cc40804c21a2c884604d509d550972b810205509d2e310205509d2e22118130201108c09aa13aaa12e56bc23ebc22655684d96847968418bc080b420cda02d09b2d0831e80b426cb423cb420c5ea84eaa84baa84aca842c884608842450108801082088a1328a123
  have hit : verify 39 17184063489 4415230574593 4500464433346850673 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_24s10 {v : Nat → Bool} {b : Nat} (g : Valid 17184063489 v b) (f : Fits v 17184063745 4500460035300339569) : False := by
  let c := 0x44444898886222a2445c4ae28912d1221a206da28902040f213d58f2040d613d2ba4278d5a2d0833689e8913f10fad09b2d0831e777c51278a227ba2896451204081cc511cb57b0202d08336f213d68f164f1444eba27a244fc43eb426cb420c7ab84ed7ab16442302a2262446c48858912b122462449c4264758a24081ec278e602d09b2d0831e7b02040810202d0831e5eb963c80b423cb420cdb584f5a2b088b52a146c45c4ae2890221a206810206909e3568b420cda044fc43eb426cb420c79dc09e2889e0408103c84f5a3c593c5113ae8113f10fad09b2d0831eae13b5eac9843459108c1108509c888993110c64544c8b8995713bca273944f72890321a2068193f10fad0831e79034ca2348101584442e99446857d84f1abd72ef25a2643440d93d1327e21f5a1063d5c276bd58b2211815913132362642c4c95899231324e213230204081020405a1063cbd72c78d20405a1063dac268f558445a950a3722e2655c4ef289ce51204080b420c79e4081a6511a15f613c6af5cbb8190d10340c9f887d68418f5709daf564c21a2c88460884284f4444e988863a2a2745c4eab89d2d13a1a206e9e89d3f10fad0831e5eac59108c0ae8989d1b13a16274ac4e9189d27109918102040810202d0831e5eb963c690202d0831ed61347aac222d4a851bd1713aae274b44e86881ba7a274fc43eb420c797ab2610d16442304421427b22276c4431d9513b2e20b2211815c9113962218e4a89c971059108c0af4889eb110c7a544f4b882c88460540206881a03e4443e40d1031e61688c0d1033cc447d8887d68418f188050d103407ca887ca1a2063cb1710b1a20678b88f9710f963440c7859108c0a790356221881a971059108c0ad0889a3110c68544d0b882c8846053481008846054080442302a0309c4310132e20b22118144c8c080442302a0306c43100d2e20b221181435584442eb09a15f613c6af5cd6b44ac6881ab7a256fc43eb420c78b222305c4310204080ac22215a95810205c3445cb1e408068d10685810131a2132300d1a20d561110ad4a868102040561110ad4ac08102e7e22e58f20407cd88342c080fa71099180f9b106ab088856a54fad0831e22118142e04eb444f0204081e427ad1e2c9d6889d75e3449c6889ee1a258344810204080ac22214ab57b0204080ac22214ab5f213d68f164e3444eb83409de889e0408103c84f5a3c593bd113aebdf893bf113dcfc4b1f89020408101584442956af60408101584442956be427ad1e2c9df889d71f5a1063d5c216bfb84e55f64c4ecb882fb362762c48103b4e213230202d0831e561116a542930858de4989c97105f26c4e4589020408102040e67889d7ae58f1a3581ca7109ab09a912a149842c6c0f4b882e0408103d4e21322542930858d810091a2063d00b1a20680f9710f963440c785c08068d1031e81006162063d0202a3440c7a0404468818f404c6881a03e9c43e98d1031e2644a852610b1af20402610b1b0342e20b81a0b102930858d69020408098d1031e26460402610b1aac22217584d0afb09e357ae6b26240246881a03e4c43e48d1031e5f59b1201a3440d01f3621f3468818f2fac5890061620680f8b10f8c2c40c797c0815a710991810168418f2b088b5810151a2063d020223440c7a0263440d01f4e21f4c68818f1323020409c6889d706810204efc44eb8fad0831e561116abca851b02040810061620522d4a86810204080ac20a45a953eb420c7ab84bc984345f709cab221182210a12edd408100d2220d0a5604081027622275cbd5c080c271099160588c1b106852a6204080695106852b0204034b8834295810204081ec278d5eb9770205f093aeae13b5eac59108c0a810204080ac26a44a851b02040ae13b5eac9843459108c1108509da134ca13a5a11e5a1066cca3222424444339112f2225c444b088902040f61396af60402068819b7909eb478b172f84888853bc4447c8887d684d881a2063d1b1121622219d8897b112e62258c44f188902040e9888e9db9810202b088852bec272d5ec0606881a06909aad08336f213d68f162e5f0b1110a779888fb110fad09b2d0831e311951212a2219ca8979512e2a258544810207b09cb57b020143440cdbc84f5a3c58b97c2544429de2a23e5443eb426c50d1031e8cb89097110ce5c4bcb8971712c2e2785c481020745c474edcc0810158444295f61396af60163440d03484d4b1a2066de427ad1e2c5cbe12e2214ef1711f2e21f5a1362c68818f0b22118150212622181020408103c84f5a3c58b97c24c4429e03e4c43eb426c48d1031e8cb89097110ce5c4bcb8971712c2e2408103d84e5abd8100b1a2066de427ad1e2c5cbe12e2214ef1711f2e21f5a1362c68818f0b8109b110c0810204081e427ad1e2c5cbe1362214f01f3621f5a1363468818f4084588860408102040f213d68f162e5f08b110a780f8b10fad09b0c2c40c7a04085588853c05a1365468818f40810a3110a780b426c88d1031e810a7110c0810204081e427ad1e2c5cbe14e2214f01f4e21f5a1364c68818f13230202d0831e8102384853c05a1365a1063cf604081020408e1214ebd72c79016847968419b6b09eb4561116a542930858d221182210a130201644416be02d09b103440c7a0305c417020408103c84f5a3c58b982e20b5f01f6221f5a1365a1063c62b2a25e544b8a89615120408050d1031e7b020143440cdbc84f5a3c58b97c080b420cda02d09b2d0831eae12f16442302a04081d0d11d390d02040d213c6ad168419b408103a7e23a727d684d968418f57097d7085bb81020408103c84f5a3c58b97c08048d1031eae12f7702040810207909eb478b172f8100d1a2063d5c25eee0408102040f213d68f162e5f0200c2c40c7ab84bddc0815c25eee040ae12f770204081020263440c79e2c5cbe0404c68818f57097bb2646040815c25eedec080b420cdb584f5a2b088b52a146c080b420c7ab84eeb84bc9843459108c11085098e1278e12157142648e222244c44311151222e24081017847c9bb81017847c9d709daf562c884605408110b1028d810205709daf564c21a2c88460884284e4444c98886322a2645c4810204081ec26af1eb9770202f08f93ae13b5eac59108c0a81032162051b02040ae13b5eac9843459108c1108509e8889d3110c74544e8b89d5712074fc43f03a462115e11f26bd58b2211815020742c40a3604081017847c9af564c21a2c88460884284c0ed888620765c416442302a072c44310392e20b22118150201108c0a810088460540d1888620685c4164423029a35810202f08f9331020405e11f262c8846057b09abc7ae60405e11f270182e21881017847c99108c0a17020409df889d71f810204e8c44eb88af08f93ae10b5fdc272ae0402610b1b020130858d81020402610b1ad1ac0804c21637d84d5e3d730204081017847c9af0a36057097930868bee13956442304421425dba650202f08f9380fb110fc061188457847c99881017847c9c07cb887e0225c422bc23e4c59108c0a810202f08f9317020405e11f26149842c69108c1108509810088460540ae12fae10b77020130868b221182210a131c24f1c242ae284c91c080ac2221602b088ab082b5810158415a9108c11085098101584442c056111561056b0202b082b5221182210a130202b0888580ac222ac20ad6040561056a442304421426040561056b0202b08885810202b0888579015844558415abd730204022118142e040561056b5c216bfb84e55c0810202b082b57ae60402610d17dc272ac88460884284bb74ca040561110b015844558415ac080ac20ad488460884284c080ac20ad601108c11085098e1278e12157142648d7847d7844caad09b2d08f2d083170211002104
  have hit : verify 39 17184063489 17184063745 4500460035300339569 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_24s12 {v : Nat → Bool} {b : Nat} (g : Valid 17184063489 v b) (f : Fits v 17192452097 4500460035300339313) : False := by
  let c := 0x440448848910b122362444c488b89115105571448113f10fc089188457847c9bb8113f10fc089188457847c9d709daf2e10a562c48d0a12242244c443112312040810204f1444eb9dab5f0204088a8828689810201708509770201708509ae13b5eac5af08f9342118220420843202264244c858991b132262645c4c8a882b2ae277944e72890206994468d60405e11f27ec26af1eb9770327e21f81923108af08f93ae13b5e5c214ac5891a14264844c98886324624081020408103d84d5e3d72ed5af810206454414344c08102040f613578f5cbb8100b84284d709daf562d7847c9a108c110210421d0113a122742c4e8d89d1313a5e274fc43fd2713a462115e11f262c48d0a13a42274c4431d23120408102040f21347af162e5f03a2a20ae8989d1b13a162051a245af08f9342118220420843b02272044f4089a81134022346b01f0221f80881108af08f93f613578f5cd604480f8110fc044088457847c9af8050110540802811028d28088284d70978bee13957d891391227a244d4489a0911a3580f8910fc044488457847c9fb09abc7ae6b122407c4887e02224422bc23e4d7c0284882a01a2441a50910509ae12f17dc272afb162722c4f4589a8b134162346b01f1621f8088b108af08f93f613578f5cd62c480f8b10fc044588457847c9af80f8b10fc044588457847c9d70978bee13957d9b1393627a6c4d4d89a1b11a3580f9b10fc044d88457847c9fb09abc7ae6b3621a5c434a88285c07cd887e0226c422bc23e4eb842d7f709cab5c988f9310fa64c444988457847c9f65c4e4b89e971352e2685c468d603e5c43f0112e2115e11f27ec26af1eb9eca89c9513d2a26a544d0a88d1aae5447ca887d32a22254422bc23e4fd84d5e3d722a0408102e7e22e58f0fc0810205c8c45cb1e115e11f27dc2735c25e5c214ac5891a14276844ed88863b462408102040ee7889d7ae58f17847c9a108c11e5089cb110c728c48102040e4a882868b12bc23e4d084608c0f5888620405e11f26842304606ac44310202f08f934211823a2113462218d11890204081a151050d16257847c9a108c1168d6040d1088d1640d1888d2040813b1113af5da3111a2c3101f4621f8103c84d162f08f934211823ec26af1eb9815b110c4080bc23e4d084608c0813a1113ae813b1113c0810207909eb478b27622275c6203e8c43f0205f093ae5e11f2684230457c0808423046030544310202f08f9342118222a04042118230202108c1180c0b10c4080bc23e4d084608851a5c21426b84bc5f709cab0210420edd325c088f8110fa604444088457847c9ae2447c4887d31222224422bc23e4d71623e2c43e98b111162115e11f26b9b11f3621f4cd8889b108af08f935c988f9310fa64c444988457847c9ae5c47cb887d32e2225c422bc23e4d72a23e5443e9951112a2115e11f26285891a1424085088860408102040f21347af162e5f0a1110a78d8890b1110cec44bd88973112c6224081ab111ab4810356223573e4268f5e2c5cbe1622214e6174623e8c43f020408103c84d163d78860408102040f21347af162e5f1c2429d7847c9a108c11021042102057097bb8102b84bddc0815c25eee040ae12f7702040810207909a3d78b172f81017847c9d7097bb123428481020408103c84d1ebc58b97c0808423046b84bdd81082108102040805c2142468509020170850902104215c2775c25e2e3849e384855c5099238808910910240898886202b09aa108c1102104210204081022622181624690802c21a0422011584d5584442e4044c848812064c443101584d5084608810821081020408193110c0b12348401610d0211008ac26aac22217a022742440903a6221880ac26a8423044084108408102040e9888605891a4200b086810880456135561110b0204080881108b57ae6040ae12f17dc272afb1227224480889108c0d61344448845abd73020404448845aaf81011122116b5c25e2fb84e5584810207709cab6ac2b1204081ac268f5cc0815c25e2fb84e55b5310207709cab5613542118220420842040810201404414ac5891b0181621880c1b10c4060988620402e10a570182a20a815c25e5c214acc0b123484081dc272ac584340844022b09aab0888576e994080881108b580889108c081ac268f51122116a120408103584d1eb53101584d508460881082108102040810182a218142c48d2100584340844022b09aab08885810008410840ae13bae12f17020010880456135561110b1c24f1c242ae284c91af08faf089955a1365a11e5a106
  have hit : verify 39 17184063489 17192452097 4500460035300339313 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_24s14 {v : Nat → Bool} {b : Nat} (g : Valid 17184063489 v b) (f : Fits v 51543801857 4500460035291950705) : False := by
  let c := 0x1181121022219c08978112e02258044f0089e8113902276044e8088e9db9d40890202604426460408100a0220a16246ab088852bec272d5eac044180881a040810204028088285892a342e909a8c0440cdbc84f5a3c58b97c2044429de0223e0443eb426c3011031e8d0890a1110ce844bd08972112c42278844810207484474edcc08102040808151050b1234295f61396af60203440d03484d501a2066de427ad1e2c5cbe1422214ef2111f4221f5a1364068818f46c44858888676225ec44b988963113c6227ac44e5889db113a6223a76e7562230ac460588c1b118262305c460a88285891a14afb09cb57ac2d1181a2068102030ac42a342e909aad08336f213d68f162e5f0b1110a779888fb110fad09b2d0831e311a3121462219d1897a312e462588c4810206a8c46ae5ec08088d10336f213d68f162e5f0a3110a779188fa310fad09b223440c7a34e2429c4433a712f4e25c9c4b1389e271206a9c46b020749c474ef54e23572f60263440d03484d531a2066de427ad1e2c5cbe14e2214ef2711f4e21f5a1364c68818f13810ab110c0810204081e427ad1e2c5cbe1562214f01f5621f5a1365468818f4084588860408102040f213d68f162e5f08b110a780f8b10fad09b0c2c40c7a0426c44302040810207909eb478b172f84d88853c07cd887d684d8d1a2063d0212622181020408103c84f5a3c58b97c24c4429e03e4c43eb426c48d1031e81097110c0810204081e427ad1e2c5cbe12e2214f01f2e21f5a1362c68818f4654484a888672a25e544b8a89615120408103a2a23a76e5ec08050d10336f213d68f162e5f095110a778a88f9510fad09b143440c7850b12342c0811c2429e02d09b2d0831e810207b09e3943020408103d84e5e2c5cbe384853c0810217e2214e7d684d968418f3d810168418f4080b420c7a0405a1063d0202d0831e817c3110c080b420c7a384853af5cb1e40d213c5a11e5a1066dac27ad158415aa30899542118224161226c244d0489189121122219c48978912e122408100d1220d1627c84f562e5f089110a779a8913d12272244ec489d0911d3b72f55122222444c4884c8eb09e95d213c6ad1b3c2447c4887d684d8f2c2c4d8589a0b1351627a2c4e4589d8b13a1623a76e5eb58108b110c0810207909eac5cbe1162214fa426af1a3678588f8b10fad09b1e58d89b1b1343626a6c4f4d89c9b13b362746c474edcbd6b021362218102040f213d58b97c26c4429f484d5e346cf1b11f3621f5a1363cb13136262684c4d4989e93139262764c4e8988e9db97ad60424c4430204081e427ab172f84988853e909abc68d9e2623e4c43eb426c7962e26c5c4d0b89a9713d2e2725c4ecb89d1711d3b72f5ac084b88860408103c84f562e5f097110a7d213578d1b3c5c47cb887d684d8f2c544d8a89a151352a27a544e4a89d9513a2a23a76e5eb58ca89095110ce544bca8971512040e4a88e5df909eac5cbe12a2214fa426af1a3678a88f9510fad09b1e142c48d59589b2b1345624085588860408103c84f562e5f0ab110a778d1b3cac47d5887d684d8f2c8c4d9189a23120428c4430204081e427ab172f85188853bc68d9e4623e8c43eb426c7964e26c9c4d13891a71214e2219d3897a712e4e240809931048bf213d58b97c29c4429de346cf2711f4e21f5a1363c4c8c0db588da06afc43eb426c7a04085688853c0da18886040810207b09cbc58b97c7090a76d02042f44429e042fc443020408103d84e5e2c5cbe17e2214e7d684d8f3d8102040810215a2214ebd72c79020408102042f44429d7ae58f347e278fc4b1f8973f12f7e24080f931048b85f88853af5cb1e1f3d02047090a7d213c5a11e6dac27ad158445a8b086950b02040817c7117ae58f2040811a7109912b02040ea388e9db9810358455a7b09cbc7ad60408109b1068b1303486234b218974312f8622f5cb1e6b0c4855890a31214e2132257d862730c4ee189d4311d3b7302040853884c89581e4259ac22ad3d84e5e3d6a860408174f1172c79020409d3884c89581020753c474edcc081ac22ad3d84e5e3d6b020408103abe23a76e5ebc810205e9c42644ac08103abe23a76e6040d611569ec272f1eb5810205c6c41a2c4c08102e4e213225604081ec272f1a408172710991d61342af5ac08102c3620d16260696446962b12c462589c42644ab581020786c41a2c4c0810343620d162604081a9b1068b130204054d883458981020226c41a2c4c081ca711cbb4c9889931133620d16249912ad5a40810204081d1b1068b12e9db98102040810133620d16249912bec272d7c84d1ebc58b97c7090a75a1365a11e121050c0422012b0225e044b808960113c0224081c8111cb580b426c3011031e7b0204080ac22214ab580b423c30110336f213d68f162e5f00602206810206909e35683011033680f8110fad09b0c0440c7ab84bdd96044280882890221a04414089020260442646040d613d68ac222d4a851a50110509ae13bae12f175a112f4225c844b1089020404068818f3d810101a2066de427ad1e2c5cbe0404068819b405a1364068818f57097bbad8897b112e62258c44f188902072c4472d602d09b2d0831e7b0204081018262091a14ab580b423cb420cdbc84f5a3c58b97c0606881a04081a4278d5a2d0833680fb110fad09b2d0831eae12f76620408102040f213d68f162e5f020223440c7ab84bddd69c4bd38972712c4e240810131a2063cf60404c68819b7909eb478b172f810131a2066d01684d931a2063d5c25eec9c0815c25eee040ae12f7702057097bb8102040810091a2063cf162e5f020123440c7ab84bdd891a16040815c25eedec080b420cdb584f5a2b082b5461132a84230460205441502040810206b09eb46a5428d2e10a12c171182a20a60988c1b11816230ac4810202d0831e7b0202d08336d613d68d4a851a5c21424c40805c2142602654415020262c40a34b842849381020402e10a12342c081ac27ad158415aa30899542118235c2775c25e2c856244bc48970912c122408101684d8f3d810168479b7909eb478b172f8102040d213c6ad1b407c4887d684d8f57097bb80509105403448834a1220a135c2775c25e2e0408102040f213d68f162e5f0202d09b1eae12f7702040810207909eb478b172f8101684d8f57097bbac98979312e262584c4810202d09b1e7b0202d08f36f213d68f162e5f0204081a426af1a3680f9310fad09b1eae12f76246c0815c25eee040ae12f7702040810202d09b1e78b172f8101684d8f57097bb2646040815c25eedec080b423cdb584f5a2b088b51610d2b0202d09b1e806951054080b426c78b842848d81020405a1363c4c8c081ac27ad158445a8b08695ae13bae12f16160408102040f21347af162e5f0207709d39ae12f770201708509ae13bae12f16b426cb423c2420a1808440247093c7090ab8a132
  have hit : verify 39 17184063489 51543801857 4500460035291950705 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_24s15 {v : Nat → Bool} {b : Nat} (g : Valid 17184063489 v b) (f : Fits v 17184063489 4500460000932212337) : False := by
  let c := 0x110112242244c44311231224e2138958910b122362444c488b8911510557144810168419b405a1365a1063cee0409e2889d7405a1365a1063d5c276bcb842958b12342eb1448102040810278a22756bd72c7902040ea288e95bbf613c730227e21f5a1365a1063cf748a279144b22897451204f1444f0205709d8b9e2889d5af5cb1e40d213c5a11e5a1066dac27ad158415aa3089954211822422122442c488d891131222e244544155c51225a26d1448102040ea288e9cbd6b0207909eacd213578d1b44f4489f887d684d8f3b89689b451204081cc511cbd6b0207909eacd213578d1b44f4489f887d684d8f5709daf2e10a562c48d895891231224e21323ac51225a26d1446d13d1227e21f5a1363cf625a244f4489f887cf40810205709daf562f484f168479b6b09eb4561116a2c21a542c0810204081a4511a2c78f5cbb81020449c42644ac081020691446855db9810358455a7b09cbc7ad6f8a24f1444f5c512f8a24f1444f74512c8a2408102040893884c8956ad2040ea288e9cf909a3d78b278a2275ced5af88b891131223620d135c51222e244544151131223620d2e10a12ee22e244544151131223620d2e10a135c276bd58b5a1365a11e121050c0422013202264844c9888632462649c42792b132162646c4c89899171322a20a8102040810168418f3c7ae5dc080b420c7ab84ed7970852b1624685d7289a6513cca265644cae890329e2278102b84ec5df093ab5eb963c690321a2068193f10fad0831ed61347aac20ad51844caa108c11219091325a264f44c9f887cf0581020657445cb1e40810324e213225604081957115bb730206b08ab4f613978f5ae57c4ca7889f2ae277944e7289ee512069944690205f093aed3288d163c81a6511a408192710991d3288d0afb09e357ae5dab5f917132262646c41a272ae277944e7289ee512064544150323620d2e10a12f2064544150323620d2e10a13ec278d5eb9779171322a20ac898991b1069708509ae13b5eac5ad08f09082860211009d0113a42274c4431d2313a4e213e9589d0b13a362744c4e9689d0d10374f44e9f887d68418f0b12342f5ac4eb489e7513ab227574481d0d10340e9f887d68418f2f5cb1e3481d0d10340e9f887d68418f6b09a3d561056a8c2265508460890e8489d2d13a7a274fc43e782c08103aba22e58f204081d27109912b03ae6239810358455a75cc472f1eb5eaf89d4f113f5744eac89e7513ad2275ac4e9589d2313a4e2132255ab481d7311cc08103a4e2132257ae62396be4268f5e2c5cbfa2e27454415d1313a3620d122d684784841430108804ec089c8113d0222c0441808819e0223e0443e3011031e79a811340223454088881113022132228110d022120442c0885011050b1235584442e80446857d84f1abd735811160220c0440cf0111f0221f1808818f2f2c0885011051204434088281115022220444c0884c8c0180881a03e0443e3011031e561116a5428d28088284d70978bee13957da11394227a8445908880d1033c8447d0887d01a2063cf354226884468aa1110162206c4409888171102a20a1624685d1088d0afb09e357ae6b4222c8444068819e4223e8443e80d1031e5e8171102a20a4098881b1101622a8448080d103407d0887d01a2063cd4a851a5c21426b84bc5f709cabed889cb113d62230b446068819e6223ec443eb420c79e6ac44d1888d18562302c460d88c131182e230544142c48d0ba3111a15f613c6af5cd6c4461688c0d1033cc447d8887d68418f2f60b88c15105304c460d88c0b11856230b446068819e6223ec443eb420c79a950a34b84284d70978bee1395663b462728c4f5189aa3134462346b0111a20680fa310fa23440c7bd84d5e3d735a3120223440d01f4621f4468818f2f80895105408088b1028d2e10a135c25e2fb84e55f69c4e5389ea71354e2689c468d564e2263440cf2711f4e21f4c68818f7b09abc7ae6b4e22c9c44c68819e4e23e9c43e98d1031e5e9971132a20a4c98899b113162051a5c21426b84bc5f709cab27dab13b162766c4ec989d9713b2a20a162468581d8d10340edf887d68418f2b082b5e5589ceb139d2279cc4e6c89cdd139be2733c44ebd72c78d1af22c4e4d89c931392e272544142c48d561350beab1202a3440d01f5621f5468818f3cf45890061620680f8b10f8c2c40c79e7a6c48068d103407cd887cd1a2063cf3d26240246881a03e4c43e48d1031e79e97120163440d01f2e21f2c68818f3cf4a88b1510a1a20678a88f9510f943440c79e0a1624685810168418f7b09e6b09a2b082b57ae6040815931048d0b0202d0831e561056b0202a3440c7a0401858818f408068d1031e8048d103407c9887c91a2063c24685810204e3444eb8340810277e2275c7d68418f2b082b55f020170850981006162063d00d2a20a810168418f17085091a160408050d1031e15020403468818f0d2e10a12ac20ad6b84bc5f709cab461132a842304482c24478488f8910f9e58588b1b1162622c5c458a882a0408172d1172c79dc2735c25e5c214ac5891bdad1395a22cac459188b271099181ec279ac268ac222d5eb9ad6890202c9c426460409d6889d72b088b55f0202c9c42646040d613d68ac222d6b84bc5f709cab1610d2af0b11e3623c4c478b88f15105408102e7a22e58f3b84e6b84bcb842958b1237b7a272f4479588f2311e4e2132303d84f3584d158445abd735bd12040793884c8c0813bd113ae561116abe040793884c8c081ac27ad158445ad70978bee139562c21a55f1623e6c47c988f9711f2a20a810347e2346b0204080fa3108bd6ad2c7e25cfc45cb1e7709cd7097970852b16246f6fc4e5f88fab11f4623e9c426460407c988245fb09e6b09a2b088b57ae6b7e23eac47d188fa710991813bf113c0810206b09eb478b277e2275cac222d57beac47d188fa7109918102040b9f88b963c7b02040b9f88b963cd613d68ac222d6b84bc5f709cab1610d2a7cf0581020766c41a2c4c0ef488d3bb2277744eef89dcf113af5cb1e77ac4ef489deb1204081d9b1068b13e4258f5e34ed589da313b4e2132255ac08102040e67889d7bc5cb39462729c426479262724c4e4d88345898103d4e21323e9313d2627a6c41a2c4c08103c3620d1626040d13884c8e84c4d0989a1b1068b12d20408161b1068b1302040b8d8834589810205e6c41a2c4c0813a7109919c9893931273620d16253af5de4268b1e40810353620d1626040d2c88b17684c4d0989a1b1068b12d204080a9b1068b130204044d88345898102c4e22c5c993113262266c41a2c49323ac26857d84f1abd7302040bab88b963c8102040f212c7af1a56ac4ad1895a7109912ad60408102f4e2132255ac08164f1163c8102040b2788b1ebc693ab1274624e9c42644ab54f0204081727109912ad60408102c4e2132255ac0810204080993104932255abd810204080993104932255af909eb478b2f849d72f81020404cb884c8956b02040b8a88b963c8102040f212c7af1a2a54444a88995109912ad454081020264c42644ab5810205c6c45cb1e4081020790963d78d15362226c44cd884c8956a34b84284d70978bee13956b423c2420a180844023b750204081020409c0889d73d72ed5af81013022132228110d0221204412342952c08848110b0221404414344d6044ec089c81120140441502040810158445a950a34a0220a12f5cbb8050110540810204056135225428d28088284d709daf562e04081020262442644ab57b02712227ac489d89139122409c4889e04081ec26af164e2444eb9eb976ad7962442448868910689ac489d8913912240284882a01a2441a509105097ae5dc0284882a01a2441a50910509ae13b5eac5c0810204081027162275cf5cbb56be0122c41302040810351623578f5cbb81027162275d5c276bd58b81020766c476e5ec0806951050b81020408139b113ae7ae5dc034a882ab84ec5af570204081593115bb72f604e4c44f59313b262724c481393113c0810352623578b27262275cf5cbb56be04081d9711db97b02040f0a88f172c81a9511af2544eca88edcbd15020408103d84d5e3d72ee040be1275d5c276bcb842958b12360408102b84ed7ab1702040815c276bd58b81020408102f849d5af5cb1e4081020570978b56efd84f1cbd6b02040815c276bd58b81020408102040813a7113ae58f1eb976ad7c04c988260408102040b9388b963c7ae5dc0813a7113aeae13b5eac59356135222c21a542848102040810204e8444eb9eb976ad7c0810102a20a1a260408102017085097ae5dc0805c21426b84ed7ab170204081020304c412342956af604ec444f5b113b62272c44813b1113c08103d84d5e2c9d8889d73d72ed5af60b88c131182e23054414344d6c44ed889cb11203054415020408103d84f1a950a34b84284bd72ee030544150204081020409d8889d73d6a5428d2e10a135c276bd58b3102040815c276bd58b8102040810204e9c44eb9eb976ad7c0810132a20a1a260408102017085097ae5dc0805c21426b84ed7ab164e0408103d84f1cbd6b020408100b842958b1235584d42a30899542118220420843684d3284e96847968419b32
  have hit : verify 39 17184063489 17184063489 4500460000932212337 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_24s13 {v : Nat → Bool} {b : Nat} (g : Valid 17184063489 v b) (f : Fits v 17184063489 4500460035291950705) : False := by
  by_cases a : v 35
  · apply Lit3_24s14 g
    change Fits v (17184063489 ||| (1 <<< 35)) 4500460035291950705
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 35 = i) ▸ a
  · apply Lit3_24s15 g
    change Fits v 17184063489 (4500460035291950705 &&& ((2^64-1) ^^^ (1 <<< 35)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 35 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_24s11 {v : Nat → Bool} {b : Nat} (g : Valid 17184063489 v b) (f : Fits v 17184063489 4500460035300339313) : False := by
  by_cases a : v 23
  · apply Lit3_24s12 g
    change Fits v (17184063489 ||| (1 <<< 23)) 4500460035300339313
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 23 = i) ▸ a
  · apply Lit3_24s13 g
    change Fits v 17184063489 (4500460035300339313 &&& ((2^64-1) ^^^ (1 <<< 23)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 23 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_24s9 {v : Nat → Bool} {b : Nat} (g : Valid 17184063489 v b) (f : Fits v 17184063489 4500460035300339569) : False := by
  by_cases a : v 8
  · apply Lit3_24s10 g
    change Fits v (17184063489 ||| (1 <<< 8)) 4500460035300339569
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 8 = i) ▸ a
  · apply Lit3_24s11 g
    change Fits v 17184063489 (4500460035300339569 &&& ((2^64-1) ^^^ (1 <<< 8)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 8 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_24s7 {v : Nat → Bool} {b : Nat} (g : Valid 17184063489 v b) (f : Fits v 17184063489 4500464433346850673) : False := by
  by_cases a : v 42
  · apply Lit3_24s8 g
    change Fits v (17184063489 ||| (1 <<< 42)) 4500464433346850673
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 42 = i) ▸ a
  · apply Lit3_24s9 g
    change Fits v 17184063489 (4500464433346850673 &&& ((2^64-1) ^^^ (1 <<< 42)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 42 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_24s5 {v : Nat → Bool} {b : Nat} (g : Valid 17184063489 v b) (f : Fits v 17184063489 4500464433347899249) : False := by
  by_cases a : v 20
  · apply Lit3_24s6 g
    change Fits v (17184063489 ||| (1 <<< 20)) 4500464433347899249
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 20 = i) ▸ a
  · apply Lit3_24s7 g
    change Fits v 17184063489 (4500464433347899249 &&& ((2^64-1) ^^^ (1 <<< 20)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 20 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_24s3 {v : Nat → Bool} {b : Nat} (g : Valid 17184063489 v b) (f : Fits v 17184063489 4500464437642866545) : False := by
  by_cases a : v 32
  · apply Lit3_24s4 g
    change Fits v (17184063489 ||| (1 <<< 32)) 4500464437642866545
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 32 = i) ▸ a
  · apply Lit3_24s5 g
    change Fits v 17184063489 (4500464437642866545 &&& ((2^64-1) ^^^ (1 <<< 32)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 32 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_24 {v : Nat → Bool} {b : Nat} (g : Valid 17184063489 v b) (f : Fits v 17184063489 4500464437642866549) : False := by
  by_cases a : v 2
  · apply Lit3_24s2 g
    change Fits v (17184063489 ||| (1 <<< 2)) 4500464437642866549
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 2 = i) ▸ a
  · apply Lit3_24s3 g
    change Fits v 17184063489 (4500464437642866549 &&& ((2^64-1) ^^^ (1 <<< 2)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 2 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
end Cert26.L3
namespace Cert26.L3
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_25s2 {v : Nat → Bool} {b : Nat} (g : Valid 4611686018431582209 v b) (f : Fits v 4629700416941064193 9112150438890385269) : False := by
  let c := 0x1020408102040a8088a850b12342958102042044429d1c0805c21426057097d70952316ae0408102040815411150a16246852b02040815c254bd3a38102057091aa15020408101584d48950a34b842848b57020408102040aa188a850b1234295810212a20a5502040ae12f542a040810202b09a912a146970850916ae0408102040815471150a16246852b020408102040aa788a850b12342958102040817d51150a1a2c4c0817a710991bc58979b12f2625e5c4bca897d51150a16246852abd3c0815c25eaa057097d70950b8e127568d0a0810201a2441a2c4c081021122214e8e0402e10a1302b84beb84a918b5702040815c2548c5ab8102040ae12a168d5c081020424c4429d1ab8102040aa188851aa1502057095232e10a562c48d810204081020570918b56edcbd6b020408102b84a918b564d584d488b086950a0424012040810201614416246852b02040810204056135225428d122e04084288853c0ae12fa8288a85a35702040805131048d0a560408102a262091a14ac0815c276be05709dd7097a356aa040810204056135225428d1302057097a32e10956542542c50109001082028102040ae12a462d5c081020408102a6222a142c4951a16040810b1110a7470201708509815c25f5c2548c5ab31020408102b84a918b564e040561350a8c22655084608810900108201081108102040810b1110a746acc4080542542c88460540804c21a2c884608842848109001088010820108108fa13cfa13afa12eda134da1325a11e5a1175a1145a106
  have hit : verify 39 4611686018431582209 4629700416941064193 9112150438890385269 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_25s4 {v : Nat → Bool} {b : Nat} (g : Valid 4611686018431582209 v b) (f : Fits v 4611686019505324033 9094136040380903285) : False := by
  let c := 0x408102040a8088a850d16260408102040a8088a850b12342c080981109918102040815011150a16246ab088856a5604028088295408408886040ae12a5f081110a74702040ae12f542a040810202b088b52a1469708509815c2775c25f5c2548c5ab8102040815411150a1a2c4c08102040815411150a1624685810204e21323020408102a8222a142c48d561110ad4ac0810151052a8e0893c11205709dd70952f4e8e02e240544815c25f5c246a85404c480d8900b12040813884c8c08154111523561116a5428d2e10a122d5c08102040aa188a850d16260408102040aa188a850b12342c0810a7109918102040815431150a16246ab088856a56040813c3113bb5f5431212a20a550971212a240ae13bae12f542a1262426c484589020429c42646040aa188a97ab088b52a146970850916ae04081020551c4542868b130204081020551c454285891a160408d3884c8c08102040aa388a850b1235584442b52b020408102a9e22a143458981020408102a9e22a142c48d0b0204e9c4264604081020553c454285891aac22215a958102f2e20b1579312f2625e5c4bca897d51150a1a2c4deac4bc58979b12f2625e5c4bca897d51150a1624685bd5897a312f4e2132378b12f3625e4c4bcb8979512faa22a142c48d561110ad4aaf4f02057097bb815c2775c25eaa05709dd7097d70950b8e127568d0a0810201a2441a2c4c0d0488d15122222444c4884c8956b0201424414aa04224443020570952f84488853a38102057097aa1500d1220d2e10a1302b84eeb84beb84a918b5702040a8588a858a81020422c4429d1c08048b1048a815c25f5c2548c5ab8100d2e20b1502040815c25ea850b81021362214f02b84beb84a85a357020424c4428e04028988295408498886040ae12a5f093110a746ae04084b88851c081095110a381034aa2346b54712a8622146a8540815c254be057097d7095232e10a562c48d8102040ae12a462d5c081020570952316ae040815271150b150204085388853a38100b8424540ae12fae12a462d59323020408102b84a918b56d204081020570918b56edceb09a3d561116a2c21a54281090048100b0a20b130204080585105891a160404c2884c8c08100b0a20b1235584442b52b0204e1444ebcb0a21214434288285120404c2884c8c0815051152f561116a5428d122e042144430205414454be10a2214f02b84eeb84bea0a22a168d5c08102042544429d5a381020144c412342c080995109918100a262091aac22215a958102a162051b02040a8988246858102a4e21323020544c41235584442b52b02040810206b09a156af5cbb810204080ac22215a954f5c276be0408e127435c2775c25e8d5aa8102040561110ad4ac081020122c40a45a9581020404cd884c8956b020422c4428e040810214e221464c8c081ac268f558445a950a344c0815c276be05709dd7097a32e10956542542c501090010820281020408102040a9088a850b12342956b0204085088853a38100b84284c0ae12fae12a462d5c081018562151a16068c4468c2b118162306c460988c171182a254c4454285891a14ab5810182a20a55021622218102b84a97c2c44429d1c08102b84bd50a81020408102a6222a5ed4a851a5c2142605709dd7097d70952316acc4081020570952316ae04081020549c4542868b130204085388853a38100b84284c0ae12fae12a462d59381020408100b842958b12342c081ac268f558415aa30899542118220424004208042044204081021222214e8d5c0810202b088856a560409d8889d7c0858888604060b882d7c2c44429d1ab3102040815c25e8d5aa8102057097a356542542c884605408102040561116a5428d810205709523564c21a2c884608842848109001088010820108108fa13cfa13afa12e7a11f5a1175a1145a106
  have hit : verify 39 4611686018431582209 4611686019505324033 9094136040380903285 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_25s6 {v : Nat → Bool} {b : Nat} (g : Valid 4611686018431582209 v b) (f : Fits v 4611686018432630785 9094136039307161461) : False := by
  let c := 0x7ca44f148962911628044814890a91235224ea44bd488bd3c0815c25eaa057097d70950b8e127568d0a050288a1512a52240815c276be05709dd7097a356aa04080a0b1028d1302057097a32e10956542542c50109002b1488b1ebce948992911976a44e5489ea9135522357ae6040ae12f4702b84beb848c5f709cabc9488c9dd4a44810204080a0b1028d122d0402a10b02120042a040ae12f1702b84beb842d1d50852bea13bc9488c957d09e3ab94896291165ea449d4891a912152240810202854414345890210240851a7810008480140ae13bae123177c24eaec5222c5f5291204081020282c40a3448b4100a842c0848010a8102b84ec5c0ae13bae10b4754214aee84bec5222c55f4279f4274bbed2275a44d3288cbbd2273a44f7488f5cc0815c25e8e057097d70918bee13957a651193bd2a890204081034162051a245a080542160424008540815c25e2e057097d7085a3aa10a57d4277a651192a75a5d134b222cd2f89a4f1348e2690c48102040d0a882868b1204204810a34f0200109002815c2775c2462ef849d5dd0962fd2a890204081034162051a245a080542160424008540815c2762e05709dd7085a3aa10a577425f74258abe84e977dac4eb589ae511977ac4e7588e6040ae12f4702b84beb848c5f3ac472af5ca23277ad512040810206a2c40a3448b4100a842c0848010a8102b84bc5c0ae12fae10b4754214afa84ef5ca23254eb5ba26b64459adf1359e26b1c4d61890204081a951050d162408409021469e040021200502b84eeb848c5df093abba12c5fad512040810206a2c40a3448b4100a842c0848010a8102b84ec5c0ae13bae10b4754214aee84bee84b157d09d2efbd89e8113d8227b0c4f6389ecf13dbe22f4f03dca232815c25f5c216ee3849d5a34283d0a27a544f4b89e9313d3627a2c40a344c0f7288ca057097d7091bb2e109562c50109002f6a89020408103d162051a245a080542160424008540815c25e2e057097d7085a3aa10a57d4277d4264a9d7b744f6c88b3dbe27b3c4f6389ec3120408103d2a20a1a2c48108120428d3c080042400a05709dd70918bbe1275774258bfdaa2408102040f45881468916820150858109002150205709d8b815c2775c2168ea84295dd097dd0962afa13a5df7313ae627394465cd513902272544e4b89c93139362722c40a3448b41020722c40a34a842c0848010a810399e2275f02040e458814689ae12f170200108120ae12fae10b4754214af9ca23254eb9ba27364459cdf1399e2731c4e61890204081c951050d162408409021469e040810008409021470200109002ae123177c24eaee84b17f35448102040e458814689170200108120ae10b46ae04081020722c40a3448b4100a842c084801550958aba12fba12c55f4274bbeee276044ee089dc313b8e2773c481d8b102f64c4ec989d9713b2a20a1a2c4dd0965d0952f4e8d0a0ec289d9513b2e2764c4ecd89d8b1028d122e040ec588146dd097dd09615085aa14042400977c044fa089f43110a0f8289f1512040f8588146d7097aa14042400a040811c24e85040f8a882808480157097d7095238103e8622141020170848a02120055c25f5c2555c2462eeae24081023849d0a0817151050109002470205d0c442820402e10914042400ab848c5d95c4b008964112040b0588146c7093a14160512c2a20a02120048ec02259044b2188850581448160b102970848a02120055c2462d64080042400af849ee84b2b848eb842d7c0800420482e84b2b84beb848eb842ea842952e5702040805011050d1626040810202a20a1a2c4c08102042544143458981020408ca882868b1302040813951050d162605e2c40b79312f2625e5c4bca882868b12bd3a342820402c2882c4c08050b1028d810212e22147020424c4428e04084d88851c044588463162422c4428c28d122c50109002fa12eee12bea132ea12a74edcbd6b02040815c2548c5ab81020402e10a122d5c081020170850916ae0408102040817d51150a1a2c4af4f020570950b8e127568d0a08102040a8288a85a35702040815c25e8d5aa8100b84255950950b14042400be84ebe84bbc84f7c84b3484d5e34f8089f4113e8627d1c4fa789f5f117a78101584d48c056135561110b02b84eeb84beb84a85c7093ab468507c144f8a89f5512040561352301584d5584442c080ac22216b84eeb84bd1ab55f1713e2627c6c480ac26aac222146898101584442c0ae13bae12f465c212aca84a858a0212005e0113c822790c4f2389e4f13cbe22f4f0202b08885815c25f5c2542e3849d5a34283c0a278544f2a890202b08885815c2775c25e8d5aa8102040561110a344c0815c25e8cb84255950950b14042400ac02259044b218964712c9e25f6445e9e040561352301584d5584442c0ae13bae12fae12a171c24ead1a14160512c2a2595448101584d48c056135561110b0202b08885ae13bae12f46ad5585c4b098961b1202b09aab088851a26040561110b02b84eeb84bd197084ab2a12a16280848012cf4089ec113d8624081edf117a78102b84a85c7093ab468507a1448102040ae12f46ad540805c212aca84a858a0212005c81139822730c481039be22f4f020570950b8e127568d0a0e428902040815c25e8d5aa8100b84255950950b14042400bb02277044ee189dc713b9e2777c45e9d1a141d8512040ed3884c8c081020150950b12355844428a02120050204080ac222150a08102057097aa14042400a04002120055c25f5c2548e04002120055c25f5c2555c2462d5bb730204081023849d5a3428204080542542c50109002f613956111561056be4258f5e74044ea089d4312040eaf88bd3c0815c25e2e3849d5a34283a0a2745448102040561110a344c0815c25e8cb842558b14042400b202265044ca1899471329e2657c45e9e0657c45f0202b08885ae12f171c24ead1a1419051322a2645c4c898991b1202b09aab088851a26040ca7889d7c080ac22216b84bd197084ab162808480132810204081ddf117a74685040810204080ac222146891628084801408102040e6f88bd3a342820408102040561110a3448b14042400a040810207b7c45e9d1a14102040810202b088851a2458a0212005020010900256111561056af5cc08102001090024ebe04002120055c25e8e04002120055c25f5c2462fb84e55f50993b8101584d48c056135561110b0204081015844428d122e0408102f2a22f4e8d0c0810205e5c45e9d1a18102040bc988bd3a343020408179b117a7468602b09aab088851a245a0810158444295085810900215020570978b80ac26aac22216040561110b5c25f5c2168ea84295f509df50992afa13c7570112e8225d0c48174f113c0815c2762e3849d5a34282e0a25c5448102040561110a344c0815c2768cb842558b14042400ac02259044b218964712c9e227810204080ac20ad5eb9770202b08885ae13b171c24ead1a14160512c2a2585c4b098961b1202b09aab088851a26040810202b082b57ae5dc080ac22216b84ed197084ab16280848012c810205f1c44685040810204080ac22214689162808480140813c3110a0810204081015844428d122c50109002811c111040810204080ac22214689162808480142044842890951212e2424c484d8901584d55844428d122c5028101584d48c056135561110a04204810a34f02040815c2768d0a0810202b0888514042400a04002120055c2775c2462ef849d5dd0962f8101584d48c056135561110b0204081015844428d122e04081395113a343020409cb889d1a1810204e4c44e8d0c08102736227468602b09aab088851a245a08101584442950858109002150205709d8b80ac26aac22216040561110b5c2775c2168ea84295dd097dd0962afa13cfa13a5ca426857e522284446148862058a4459020150950bb1488b1e9108c0a8162911640804c21a2ec5222c7a442304421425e2844461488620408102b848ddab1702a84aca842d51108c0a8100984345c0c9488cba84a9d9108c1108509fa13c74a11118522188102040ae1235eac5c0aa12b2a10b54442302a0402610d1702c5222cba12a5e442304421427e84f3e84e977da44d0889a3110c408102057091bb562e05509595085aa2211815020130868b81a65119750953b221182210a12eb422268c443102040815c246bd58b815425654216a888460540804c21a2e05d0965d0952f221182210a13f4274bbed626a444d5888620408102b848ddab1702a84aca842d51108c0a8100984345c0d7288cba84a9d9108c110850975a91135622188102040ae1235eac5c0aa12b2a10b54442302a0402610d1702e84b2e84a979108c1108509fa13a5df7b13d2227ac443102040815c246ed58b815425654216a88846054081e8b1028d8102057091aa564c21a2c88460884284baf4889eb110c408102057091af562e05509595085aa2211815020130868b817425974254bc88460884284fd09d2efb989c9113962218810207394464ac5c0aa12b2a10b54442302a040e4588146c08102b848d52b2610d16442304421425d72444e5888620408102b848d7ab1702a84aca842d51108c0a8100984345c0ba12cba12a5e442304421427e84e977ddc4ec889db110c40ecb882e05d09615085aa221181503b2e20b81d8b102930858d221182210a12bbe2227cc443102057091aa815c246542542c8846054081f0b1028d815c2464c21a2c88460884284c0815c2168e01108c1108509810201108c0a1702c2a20aae10b47020130868b221182210a12b205f093dd09657091d7085af81742595c25f5c2475c21754214a972b810088460540221182210a13f425ddc257d4265d4254e9db97ad604022118150088460884284fd09d7d0977909ef90966909abc69f1113e622188100a84a85c056135561110a442302a0402610d1701584d55844429108c1108509816111164080ac20ad6c2222c7be3112c6222c810204080c17105a356edcc056111561056b6311163d310202b088858100a84a85c056135561110ab204081020150950b56edcc056111561056be4258f48846054080ac222160402610d1701584d5584442ac8102040804c21a2d5bb73015844558415af90963d221182210a12f2040561110b03222232ea12a770202b09a9180ac26aac22216040ee13957931119750953b310206454464ee040561110b02040ae12f46ca057097d7091bb562e0750995509595085aa2211815020130868b80ac26aac22216040ee13957d4265d4254ec88460884284fd09e3a8101584442c0b0888b2e84a97c080ac26a4602b09aab088858102f849d5d8c445974254bcc40816151162f8101584442c08102b84ed1ac815c2775c246bd58b81742595425654216a888460540804c21a2e02b09aab088858102f849d5dd0965d0952f221182210a13f4279f4274b9484d0a810900108108810207c6c41a2c4c08102384853a38100b84284c0ae12fae12a462d5c081020570952316ae0408161b1068b13020408e1214e8e0402e10a1302b84beb84a918b56b204081020570952316adac081020570918b56efd84d5cf90963d79020408102b84bd1ab16ca040ee13957d4264ee040aa10a57d4277d4264abe84f1d408102040ae13b46ac5ac8102f849d5dd0962f8102a84295dd097dd0962afa13cfa13a5ca4268a422a2420a042400421004204120408102b84a918b57020408102b84a918b56b2040f613573e4258f5e4081d4264ee07509df50992afa13c750205d0962f817425f74258abe84f3e84e972909a2908aa108c2108881090010840108201081105a1175a106
  have hit : verify 39 4611686018431582209 4611686018432630785 9094136039307161461 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_25s8 {v : Nat → Bool} {b : Nat} (g : Valid 4611686018431582209 v b) (f : Fits v 4611686018431582465 9094136039306112885) : False := by
  let c := 0x1f2d11622230b443102040815c25e8d5aa8102057097a356542542e0402a12a17e426962d1163d2211815020408101584d48950a360408152d11523564c21a2e0402610d17e426962d1163d221182210a12f1622230b4430b151162e240c9688ca057097d7091bb562e064b44655425654216a8884605408102040561116a5428d8102057091aa564c21a2e040ee1395792d119750953b221182210a13f4278e9622230b4430b151162e240b1688b205709dd7091af562e058b44595425654216a8884605408102040561116a5428d8102057091aa564c21a2e040be1275762d1165d0952f221182210a13f4279f4274bbe1a2103446068860a1a2543448102b84ed7c0ae13bae12f46ad5163448102b84ed7c0ae13bae12f46aca84a85c08102057097a356aa040815c25e8d5950950bf2134b0688b1e9108c0a2468868d106162408102c1a22c68d602634426ac26a44a851a58d12040a8688a97c0ae12fa8688a91ab2610d1702040810158445a950a360408150d11523564c21a2fc84d2c1a22c7a442304421425e103446068860a1a216344e868990d11940c8688cab84beb848ddab1703a84ef21a232aa12b2a10b54442302891a21a34418589020263442646040c8688c952b088b52a146963448190d11940ae12fae12354ac984345c08102040d0688d0ab57ae60402610d17dc272af21a232ea12a76442304421427e84f1d103446068860a1a216344b868960d11640b0688b2b84eeb848d7ab1702e84bec1a22caa12b2a10b54442302891a21a34418589020263442646040b0688b152b088b52a146963448160d11640ae13bae12354ac984345c0810211a221469e0402610d177c24eaec1a22cba12a5e442304421427e84f3e84e9706f8889f3110c408102057097a356aa040815c25e8d5950950b22118150207c2c40a36040815c2548d5930868b221182210a130202f08f9381e42696111163d80fb110fc061188457847c9c080bc23e4fc84d2c6222c7a620408102b84bd1ab5502040ae12f46aca84a85c080542542fc84d3c84b1e9108c0a81020405e11f26146c08102b84a91ab2610d17020130868bf2134f212c7a442304421425e4080bc23e4e06444465d4254ee03ec443f018462115e11f270207709cabc9888cba84a9d98810322a232770202f08f938102057097a36502b84beb848ddab1703a84caa84aca842d51108c0a81020405e11f26146c08102b848d52b2610d170207709cabea132ea12a76442304421427e84f1d4080bc23e4e0584445974254be03ec443f018462115e11f270205f093abb1888b2e84a97988102c2a22c5f0202f08f93810205709da35902b84eeb848d7ab1702e84b2a84aca842d51108c0a81020405e11f26146c08102b848d52b2610d170205f093abba12cba12a5e442304421427e84f3e84e9740f988862040561056a442302a040561056a442304421426040561056b0202b0888580ac222ac20ad4c4080ac2221602b088ab082b522118150202b0888580ac222ac20ad488460884284bc810158415ac081d4254ee02b088ab082b53102040815c246ed58b815425654216a88846054081d4254ee02b088ab082b5221182210a13f4278ea040ba12a5f0202b082b5816311165d0952f3102040815c246bd58b815425654216a88846054080ac20ad605d0965d0952f221182210a13f4279f4274b97847d7844caad0831702120021100210402102
  have hit : verify 39 4611686018431582209 4611686018431582465 9094136039306112885 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_25s10 {v : Nat → Bool} {b : Nat} (g : Valid 4611686018431582209 v b) (f : Fits v 4611686018439970817 9094136039306112629) : False := by
  let c := 0x1f0113e8227d0c4fa389f4f13ebe22f4f03e7e21f81f23108af08f93815c2775c25f5c2542e3849d5a34283e1227c2c4f8d89f1313e2e27c544faa88a8540f9f887e07c8c422bc23e4e05709dd7097d7095232e10a562c48d0a0424013e0a27c544faa8903e7e21f81f23108af08f9381017847c9d709dd7097a356abe2e27c4c4f8d89f0b1028d130202f08f93815c2775c25e8cb84255950950b1404240042080be4227cc4431f2312040810207d544542868b13020408e1214e8e0402e10a1302b84beb84a918b56bc23e4d084608810900108201081105c088f8110fa604444088457847c9c0bc481f887e04e2408c422bc23e4e15e242fc43f0a7121462115e11f270237e21f811a3108af08f93813bf10fc09d188457847c9debc4bdf887ef4e25e8c422bc23e4d7a78102057097aa3f02040ae12f54457847c9c0ae13bae12fae12a171c24ead1a140b8911f1221f4c488889108af08f935c588f8b10fa62c444588457847c9ae6c47cd887d3362226c422bc23e4d72623e4c43e993111262115e11f2701f2e21f80897108af08f9380f9510fc044a88457847c9d4bc4a9f887ea4e2548c422bc23e4d50a8102054fc454bcfc08102a4622a5e457847c9c0ae13bae12fae12a465c214ac5891a140848022e1447c2887d30a22214422bc23e4e03e5443f0112a2115e11f2702a7e21f81523108af08f93810205709daf3f02040ae13b5e457847c9c080bc23e4eb84eeb84bd1ab550202f08f9381017847c9c080bc23e4e03e2c43f011162115e11f261468981017847c9c0ae13bae12f465c212aca84a858a02120021040501f0221f80881108af08f938103f10fc081188457847c9c085f887e0428c422bc23e4e0405e11f270202f08f93817bf10fc0bd188457847c9af4f0202f08f93815c25f5c2542e3849d5a3428203e2443f011122115e11f2701f1621f8088b108af08f9380f9b10fc044d88457847c9c07c9887e0224c422bc23e4e0405e11f270202f08f938153f10fc0a9188457847c9aa150202f08f93815c25f5c2548cb842958b12342810900480f8510fc044288457847c9c080bc23e4e0405e11f270202f08f93815c2775c25e8d5aa810204080bc23e4c28d1302057097a32e10956542542c5010900108202f2134f212c7b02c4222c81aa111ad884458d3c62258c4459a3113562235b1888b1a185d188fa310fc08102040ae12a462d5ac8102040815c2548c5ab6be4258d17847c9a108c11810354223573035622358102040ae12316addeac446ae4c407d1887e040f613572bc23e4d084608f909a790963d02120021040210220f3a02275044ea189020757c45e9e040ae12f171c24ead1a141d0913a162746c4e898903a2a20a8102b84bd1970852b16246850212009d0513a2a2408103a162051a26040ae12f465c212ac58a021200210405901132822650c4ca38994f132be22f4f032be22f8100b84284d70978b8e127568d0a0c848990b132362644c4c8b89915105408194f113af81017847c9d7097a32e10a562c48d0a042401320a264544c8b89913132362642c40a344c08194f113af81017847c9d7097a32e109562c501090010820265020408103bbe22f4e8d0a0810204081d951050b123428109004810204081d8b1028d122c5010900108202810204081cdf117a746850408102040e4a88285891a14084802408102040e458814689162808480084101408102040f6f88bd3a34282040810207a544142c48d0a0424012040810207a2c40a3448b1404240042080a040810206b7c45e9d1a14102040810352a20a162468502120090204081035162051a2458a021200210405a01134822690c4d2389a4f134be22f4e8d0a0d0489a0b134362684c4d0b89a151050b123428109004d0289a151342e2684c4d0d89a0b1028d122c501090010820268d5eb981000841014080042080a04002120090008480084101275f02001090048004240042080ab84bd1c08004240120010900108202ae12fae12317dc272afa84c9dc0a9f887e0548c422bc23e4e0408102a2e20b12342810900108104810204081795117a746850408100a262091a14084802408102040bcb88bd3a3428204034b883428109004810204081793117a746850402458814084802407cd887e0226c422bc23e4c5022402c48458918b1271625e2c45e9d1a1410204085f888519f81020428c4428c8af08f93021200814689170202f08f932a10b0212002104042a04081017847c9a75f0204081017847c9851a26b84bc5c08102040ae12f16246850212002102090202f08f9380042400420412b84beb842d1d50852bea13bea1325503a6221881017847c9a108c11c908993110c648c48102040ae12f46ac5af08f934211822ca04042118230202108c118101084608c0808423046068c44310202f08f934211822d1abd7302057097a3815c25f5c2462fb84e55f50993b8101084608c080842304604042118230202108c118101084608c060588620405e11f26842304428d122c540815c25e2e057097d7085a3aa10a57d4277d4264a808480084100840887d09e3ab808974112e86240ba7889e040ae13b171c24ead1a14170912e1625c6c4b898902e2a20a8102b84ed1970852b1624685021200970512e2a2408102e162051a26040ae13b465c212ac58a02120021040560112c822590c4b238964f113c08102040d2c88d1abd72ee0402e10a135c2762e3849d5a34282c122582c4b0d8961312c2e258544150204081034b22346af5cbb81017847c9d709da32e10a562c48d0a0424012c0a258544b0b8961312c362582c40a344c08102040d2c88d1abd72ee0405e11f275c2768cb842558b140424004208096408102f8e2234282040810205e544142c48d0a0424012040810205e2c40a3448b1404240042080a0409e1888504081020409ca88285891a140848024081020409c58814689162808480084101408e088820408102046544142c48d0a042401204081020462c40a3448b1404240042080a1022422448458909b121262425c484a88285891a1424214484a89097121262426c4845881468916280841014081020407ca882868b127e0408102022544143458922bc23e4c0841008409021469e0408102b84ed1a1410204081017847c9891a140848024081017847c98a02120021040502001090048004240042080ab84eeb848c5df093abba12c5f02a7e21f81523108af08f938102040a8b882c48d0a042400420412040810272a22746850408100a262091a1408480240810204e5c44e8d0a08100d2e20d0a0424012040810272622746850402458814084802407cd887e0226c422bc23e4c5022402c48458918b127162274685040810217e221467e040810a3110a322bc23e4c084802051a245c080bc23e4ca842c084800841010a8102040810202f08f9368d5eb9770204081017847c9851a26b84ec5c08102040ae13b16246850212002102090202f08f9380042400420412b84eeb842d1d50852bba12fba12c5502e6221881017847c9a108c11b108963110c588c48102040ae13b46ac5af08f934211822b204042118230202108c118101084608c085888620405e11f2684230450a34f0202108c11815c2775c2462ef849d5dd0962f8101084608c080842304604042118230202108c118101084608c060588620405e11f26842304428d122c540815c2762e05709dd7085a3aa10a577425f74258a808480084100840887d09e7d09d2ef9589f23108c0f84881204081023849d5a342042088204080542542c5010900108202561116b03e6221880ac26a842304408480084100840887c2c4f8d89f1313e2e240faa88aa0010900108802150200108110815c25f5c2548cb842958b123600b0868109001088010810456135561110b0151220481020408e127568d0810822081020150950b140424004208091022222440902312146240817a3117a78102b84a85c7093ab4684084110221448102040ae12f46ad540805c212aca84a858a02120021040447cd626b6445902001082208004240042080bc84b1a4080042080bd84e7c84b3584d1eab088b5810206b09a3d6ac2b12040b1888b1a40b1888b3584d1eb531020790963d561354211822042400420804204420408102047093ab46850406058860084808408100a84a858a0212002110050204081023849d5a342820306c430042404204080542542c50109001088028102040811c24ead1a141018262180212021020408102b84bd1ab5428084800844014080042048200109001081108100084808408102040bea88bd3a34282054c443004240415402a12a0212002110042a0400210241000848008408840ae13bae12fae12a465c214ac5891b020790963d1610d02120021100210208ac26aac22215e40c9588ca040ee1395792b1193be91899231194081ea311eb98102b848c5f709cabc9188c9d9181000841014080042088200109001082026502040d61347ae6040ae12317dc272afa84c9dab088b5810158445ac0810204044d8845a8d122e0010900108202150202b088b5815c25f5c2168ea84295f509df50992a810206484464a9ab0ac481032622327703a84ef26223254d4c4081d4264a9584d5084608810900108201081108190b1194081dc272af21623277020550852bea13bc8588c9540c8d88ca040ee1395791b1193b8102a84295f509de46c464aa0644c4650207709cabc8988c9dc08154214afa84ef22623255020010812080042400420442040021202103a84efa84c95402a12a0212002110042a040815c25e8d940ae12fae1235502b84beb84aab848dd970852b16246c081d4264a85843408480084400840822b09aab08885fa13c7502e4621181000841012b088b5b1589623108c08004208820010900108202561116ab2040561116b0202b088b5810158445ac080ac222d60010820108120428d3c080ac222d605709dd70918bbe1275774258be040561116b0204081011362116a3448b8004240042080854080ac222d605709dd7085a3aa10a577425f74258aa040816211162a6ac2b12040b1888b17c0ba12fb1888b1535310205d0962a561354211822042400420804204420582c4590205f093abb0588b17c08154214aee84bec1622c5502c3622c8102f849d5d86c458be040aa10a577425f61b1162a8161311640817c24eaec2622c5f020550852bba12fb0988b15408004204820010900108110810008480840ba12fba12c5500a84a8084800844010a810205709da35902b84eeb848d540ae13bae12aae1235e5c214ac5891b0205d0962a1610d02120021100210208ac26aac22217e84f3e84e972f08faf089955a106
  have hit : verify 39 4611686018431582209 4611686018439970817 9094136039306112629 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_25s11 {v : Nat → Bool} {b : Nat} (g : Valid 4611686018431582209 v b) (f : Fits v 4611686018431582209 9094136039297724021) : False := by
  let c := 0x7cb445808902d1215a246b449d6897ad117a78102c5a22c6902b84eeb84bd540ae13bae12fae12a171c24ead1a140b091161622c6c458988b171162a254b44542a040a9688a97c0ae12fa9688a91970852b16246acac4d568902040815c2548c5abb1688b1a3559188b27109ab09a911610d2a140848022c14458a8952d12040e5688e5dc09d6889eb84ed7c08162d11634ae13bae12f46ad52c5c458988b1b116162408102c5a22c68d602c9c426ac26a44a851a26040ae13b5f02b84eeb84bd197084ab2a12a1628084800841012c044816890ad1235a24eb44bd688bd3c0815c25eaa057097d70950b8e127568d0a058488b0b1163622c4c48102a5a22a1502054b44548cb842958b1236040593884c8c0f6139561116a2c21a542810900458288b1512a5a240815c276be05709dd7097a356aa0408102040561116a5428d1302057097a32e10956542542c5010900108202f2134b1688b1eac844616886164622c9c426b2b1161622c6c45898902054b44542a040a9688a91970852b16246858102c5a22c6902c5a22cd61347aac20ad51844caa108c1102120021040210220f3a5a264b4465dad1395a27ab44d5689a2d11a2cac459188b2710991810204081000848010a16246c0021200210208ac2221745a2342ad5eb9ad6897ad1275a2275f02001090048004240042080ab84bd1c08004240120010900108202ae12fae12317dc272af25a2327752d1162a22c5c458988b1b1160222c2c4816890ad1235a24eb44bd688bd3a34255040810ad110a316115021200814689170204080ac22215a952a10b0212002104042a0409d6889d7c0810204080ac222d4a851a26b84bc5c0810058434a85021200210209020010812080042400420412b84beb842d1d50852bea13bc9688c952c844616886164622c9c4270204081020170852b1624685810325a23276ac20ad6040aa10a57d427792d1192a461132a842304408480084100840887d09e3ab968962d1165eb449d6891ad1215a240810202c5441434589810204080b151050b12342c080b2710991810204058a88285891aac22215a95021040210240851a78102040ae13b4685040810058434a8502120090162a20a02120021040502001090048004240042080ab84eeb848c5df093abb1688b17d4b4458a88b171162622c6c458088b0b1205a242b448d6893ad113a34255040810ad110a316115021200814689170204080ac22215a952a10b0212002104042a0408102040d1688d0ab57ae5dc0810204080ac222d4a851a26b84ec5c0810058434a85021200210209020010812080042400420412b84eeb842d1d50852bba12fb1688b152c844616886164622c9c42702c5a22c8102f849d5d8b4458be040aa10a577425f62d1162a461132a842304408480084100840887d09e7d09d2ef86883011201a2423448c68938d12f1a22f4f02c1a22c8102040561110a55ad834458d2014344155c2775c25eaa040f61396b02b84eeb84bd57909a5834458f604028688284c0f2134b0688b1ed709dd7097d70950b8e127568d0a040688c0d10c223444c6884d51a20c2c43468848d10b1a214344a8688a85408150d1152f815c25f50d115232e10a562c48d0ba8d120408102b84a918b5760d1163481ec27360d1166b09a3d561056a8c226550846088109010783011201a2423448c68938d12f1a22f4fd0d1321a23281dc27390d11957097d7085bb8190d1195709dd7097d7085d50852a8e127568d0a040688c0d10c223444c6884d51a20c2c43468848d120143441502057091bb286882958b12342c0c8688ca040ee1395790d1193b561056b02040810202b09a851a2458a8102b842d1d50852bea13bc8688c95230899542118220424043e84f1d0c0448068908d1231a24e344810341a2346a48d1091a216344286882868b12a8d1061621a3442468858d10a1a20a16246855468888d1131a2132230b10d1a2123442c68850d1050b1235584442b52b60d1165d0952f4f70d12c1a22c8102040561110ad4ad8344595c2775c216be058344595c2775c25f5c21754214aa3849d5a3428101a2303443088d1131a213b868960d11640810211a221469e040ae123177c24eaec1a22c5f02040810202b09a851a2458a8102b842d1d50852bba12fb0688b15230899542118220424043e84f3e84e974081f171058af8989f1313e3620d1627ed627da4469f2b13e4627c9c42644ab5810207d3c44eed7fd544f8a882957d1c4fa18887e9e240ae13bae12a5f1c2429d1fc5c4f8a8902b84eeb84bd50af8989f1b10697085098100b84284d709dd7097d70952316ae04081e1b1068b13020408e1214e8e0402e10a1302b84beb84a918b57020585c4162ac262584c4b0d88345898102c2a20a5502c862218102b84a97c7090a74702040ae12f542a0586c41a5c2142605709dd7097d70952316ad640810343620d1626040811c2429d1c0805c21426057097d70952316ae04081a9b1068b13020408e1214e8e0402e10a1302b84beb84a918b570204054d88345898102042ac4429d1c0805c21426057097d70952316ae0408089b1068b130204085188853a38100b84284c0ae12fae12a462d5c0809971058a4c9889931133620d16260404ca88295408538886040ae12a5f0a7110a74702040ae12f542a0266c41a5c2142605709dd7097d70952316ac9912ad7c84b1a4081020570952316ae0408102b84a918b5702040ecd88345898102b84a91c0ae12aae12316addb98102040ae12a462d5c081020570952316ae0408102b84a918b57020404cd883458981020429c4429d1c0805c21426057097d70952316ac9912bec272d7c84d3c84b1ebc8102040811c242ad7a747020746c41a26040ea7889d7c0805c21426b84bd1ab170204081927109912ad60650c44394f132be24081020649c42644ab58e12156bd3a3c8b899131323620d13957132be2653c44ebe064544150323620d2e10a135c25e8d58b650204081da7109912ad604081c9b1068b1302040f4d88345898102040d0d88345896902040810133620d1624991d61342ad5eb98102b84bd1c0ae12fae12317dc272afa84c9dc081020549c42644ab581020404ca884c8956b0204080997109912ad604081013262132255ac08099b1099181a1b11a2a6c444d8899b109912ad4689162a040ae12f1702b84beb842d1d50852bea13bea13255f4278ea040810204081034ba2342ad5eb976ad1c08171b1068981020408100b84284b57ae5dc0805c21426b84ed1ab170204081627109912ad60590c44365713bb2273644f6c89034b22348102c4e21323a5911a156af5cbb568ec2e2584c4b0d88344d95c4eec89cd913db2240b0a882a0586c41a5c21425abd72ee0585441502c3620d2e10a135c2768d58b5902040817a7109912ad6040810274e2132255ac081020469c42644ab581020426c41a2c4c0d2188d21562428c4853884c8956a851a78102b84ed1c0ae13bae123177c24eaee84b17c081020549c42644ab581020404ca884c8956b0204080997109912ad604081013262132255ac08099b1099181a1b11a2a6c444d8899b109912ad4689162a040ae13b1702b84eeb842d1d50852bba12fba12c55f4279f4274b848414084800844024081f43110a3f8989f1710589f9589f0b13e3627c4c4f8b882c48d0bf2b13e4627c9c42647e1627c6c4f8989f17105891aac22215a9581f551157d7c4fa7889d7fc5c4f8989f1b13e1627cac4f9189f27109918102b84a9dc0ae13bae12a5eac222d4a851a245fd1c4fa18887e9e240ae13bae12a5f1c2429e0408102040561116a5428d135c2775c25f5c2542d1ab810204081e17105891a14ac081020408101584d48950a3448b8102384853c0ae12fae12a168d5c081617105898102c4e2132360b12c362584c4b0b882c48d0a56040b27889d7d85c4b098961b12c16240d6c88d60589c426ac26a44a851a245c0b218886040ae12a5f1c2429e05709dd7097d70950b46ad6408102040d0b882c4951a16040810204081a27109912a146891702047090a7815c25f5c2542d1ab810352e20b130204081a8b1028d122e0408e1214f02b84beb84a85a357020408152b1150b46ae0408102a4622a168d5c0809971058981020266c41a245c0810a7110a7815c25f5271150b46ac9918102040a8588a85a357020408109b110a746ae04081021262214e8d5c081097110a38102b84a97c0ae12fae12a46ac5891aac22214ab5f212c6902040815c2542d1ab8102040ae12a168d5c08102040ecb882c4951a16040ae12a1702b84aab842d1ab76e60408102b84a85a3570204081020549c4542d1ab26460408102040ae12a46ac5891aac22214afb09cb5f2134f212c7af20408102b84bc5ab47020408102040e93884c8ab16246858103a4e21323020408102057097a3562c48d561110ad4ac08102040c85881558d16260650c443020408e1214ebe0408190b1028d135c25e2d5a3c958990b132362644c4c8b8992b132462649c4264558b12342e4ac4c918992710991c858991b132262645c4810329e2275f0206994468f6b84bd1ab16246ab088856a5594081517105898102040a8b882c48d0b020549c4264604081517105891aac22215a9581020408101584442b52a9d7c0810204080ac222d4a851a26b84bc5c0811c24e86b84beb842d1abea132550204080ac22215a95810204081c97105891a14ac08102040f4b882c4951a1604081a1710589690202b08885d61342ad5eb98102b84bc5c0ae12fae10b47dc272afa84cba84a9dfd09e3a8102040ae13b16ad1c081020408102e4e21322ac5891a16040b93884c8c08102040815c2768d58b1235584442b52b020408102c16205563458981643110c08102040d2c88d1abd72ee0408160b1028d135c2762d5a3b158960b12c362584c4b0b8962b12c462589c4264558b12342d8ac4b118962710991b058961b12c262585c48102040d2c88d1eb9770206964468f6b84ed1ab16246ab088856a5564081517105898102040a8b882c48d0b020549c4264604081517105891aac22215a9581020408103584d0ab57ae5dc0810204080ac222d4a851a26b84ec5c0811c24e86b84eeb842d1abba12c550204080ac22215a958102040561110ad4ac0810202b088856a5604084b882c4c081020425c41624685810214e213230204084b882c48d561110ad4aa1469e040ae13b4702b84eeb848c5df093abba12cba12a5ff4279f4274b828428084800844008410106
  have hit : verify 39 4611686018431582209 4611686018431582209 9094136039297724021 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_25s9 {v : Nat → Bool} {b : Nat} (g : Valid 4611686018431582209 v b) (f : Fits v 4611686018431582209 9094136039306112629) : False := by
  by_cases a : v 23
  · apply Lit3_25s10 g
    change Fits v (4611686018431582209 ||| (1 <<< 23)) 9094136039306112629
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 23 = i) ▸ a
  · apply Lit3_25s11 g
    change Fits v 4611686018431582209 (9094136039306112629 &&& ((2^64-1) ^^^ (1 <<< 23)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 23 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_25s7 {v : Nat → Bool} {b : Nat} (g : Valid 4611686018431582209 v b) (f : Fits v 4611686018431582209 9094136039306112885) : False := by
  by_cases a : v 8
  · apply Lit3_25s8 g
    change Fits v (4611686018431582209 ||| (1 <<< 8)) 9094136039306112885
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 8 = i) ▸ a
  · apply Lit3_25s9 g
    change Fits v 4611686018431582209 (9094136039306112885 &&& ((2^64-1) ^^^ (1 <<< 8)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 8 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_25s5 {v : Nat → Bool} {b : Nat} (g : Valid 4611686018431582209 v b) (f : Fits v 4611686018431582209 9094136039307161461) : False := by
  by_cases a : v 20
  · apply Lit3_25s6 g
    change Fits v (4611686018431582209 ||| (1 <<< 20)) 9094136039307161461
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 20 = i) ▸ a
  · apply Lit3_25s7 g
    change Fits v 4611686018431582209 (9094136039307161461 &&& ((2^64-1) ^^^ (1 <<< 20)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 20 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_25s3 {v : Nat → Bool} {b : Nat} (g : Valid 4611686018431582209 v b) (f : Fits v 4611686018431582209 9094136040380903285) : False := by
  by_cases a : v 30
  · apply Lit3_25s4 g
    change Fits v (4611686018431582209 ||| (1 <<< 30)) 9094136040380903285
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 30 = i) ▸ a
  · apply Lit3_25s5 g
    change Fits v 4611686018431582209 (9094136040380903285 &&& ((2^64-1) ^^^ (1 <<< 30)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 30 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_25 {v : Nat → Bool} {b : Nat} (g : Valid 4611686018431582209 v b) (f : Fits v 4611686018431582209 9112150438890385269) : False := by
  by_cases a : v 54
  · apply Lit3_25s2 g
    change Fits v (4611686018431582209 ||| (1 <<< 54)) 9112150438890385269
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 54 = i) ▸ a
  · apply Lit3_25s3 g
    change Fits v 4611686018431582209 (9112150438890385269 &&& ((2^64-1) ^^^ (1 <<< 54)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 54 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
end Cert26.L3
namespace Cert26.L3
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_30s2 {v : Nat → Bool} {b : Nat} (g : Valid 8796097216513 v b) (f : Fits v 8796097216529 4493181255439825781) : False := by
  let c := 0x158910b1221224434489689120408103d84e5e346d01f1221f5a1363d020404e133224d684d96847893d8102040b212e78d1b407c4887d684d8f408101384cc8935a1365a11e256c27ab168d122d61226c244d048902040f61395af6040aa13a5de427ab1e346cf0911f1221f5a1363c909120408102a84e9731670202308ab14e133224d684d968478957085aaacc8861710c262091702040810205a6445ae5ebc68da03e6443eb426c7a040809c266449ad09b2d08f12ae10b5502040810201b084ad7af1a36815bf10fad09b1e81020270999126b426cb423c48d2e25a5c48102040f613978d1b407cb887d684d8f408101384cc8935a1365a11e24f56c0810204081020630909162e5ebc68da040810202308a9322c4fad09b1e81020270999126b426cb423c48d84b448b8100d84256c0806c212b6040361095b03c262098102040810931109162e44c0f6139361095af5e346d0201b084ad80f93104c08103d84f1cbd361095a7d684d8f40806c212b60408100d84256b1670202308ab14e133224d684d968478957085aa1b0202d09b1e80b426cb423c4a0405a11e256425d6425af20405a1363d01684d96847894080b423c4ac84bac84b5e4081a1311a3680f9310fad09b1e81020270999126b426cb423c4a0405a1363d01684d96847895909759096bc122e0408102040aa188848b172f56c080b423c4ac84b5e75644ead89ef513ae624080b423c4a063099e30909162e5ead8101684d8f405a1365a11e256425af1d4080b423c4ac84f2c84b6a84e9757085aa3210d5832b162162c424588245c08102040f213d58f1a3680f8b10fad09b1e81020270999126b426cb423c4ab842d556ac454b88a931048b810204081e427ab1e346d01f5621f5a1363d020408102a84e9731664d684d968478957085aaad18889711126209170205509d2e80b426c9231091eae10b55020264c4122e0405a1363d5c216ab3ae2665c4cc988245c08102040f213d58f1a36819bf10fad09b1eae10b54ce040ae10b54b426cb423c9c266489c080b4224da02d09b2d0891e810122e2126d01684d922e2123d012262128102040f213d58f1a244c424da03e4c43eb426c9131091e122e04080b4224d9d408102c84b5e2caa13a5d02040aa13a5c7d684d968448f57085aa461136244ad66c4ac9882604080b423c49ec080b423c4ad84f561b084ad34b89697120405a1363d01684d96847893d8101684d8f405a1365a11e256c27ab16c08102040f213d58f1a368102040810217e221664c8b13eb426c7a040809c266449ad09b2d08f123612d122e0405a1363d01684d9684789408102040f213d58f1a3680f9310fad09b1e81020270999126b426cb423c484c080b423c4a0405a1363d01684d96847893d810204080b4224d9a3c7502c84f2a84e975b09eac361095b5c216a85845468908605ec489d0911d408103d84f16bd810211222123cc27ac7a1223a730204084488848b181013844496709893e8488ebb84e59c0e8c88ea040e613d63d1911d398103384c49f464475dc272ce0405a11e250202d09b1e80b426cb423c49d408100d84256bd8103184848f309eb1ee13a7302040c612122c60404e111259c2624fb84ebb84e598d8102c84b5e4080b423c4a05909759096bc7502040b212d78f6040c612123cc27ac7b84e9cc08102c84b5e3181013844496709893ee13aee139666421ab0640e8588ea040e613d63d0b11d398103384c49f42c475dc272ce074ac47502073098bde9588e9cc080b423c4ba5623aee13967020248c424da02d09b248c4247a0405a1363d03b84ebb84e59c05a1365a11e4e133244e040ea188e90c0ee13ac61216703984f7184cf18485ca3089b12256040e8d88e9cc0e8d88ebb84e59c0e8988ea040e613d63d1311d398103384c49f44c475dc272cc4c081dc272ce040810168449b347903b84cf984c5cbd810168478940ee13aee139676c27ab0d842568b08a8d1210c0b5c2555c216ee040810207909eac78d1b407c4887d684d8f408101384cc8935a1365a11e250202d09b1e80b426cb423c4a0405a1363d01684d968478940810204081020424c442458b97af1a3680f9310fad09b1e81020270999126b426cb423c4848d8164f113c080b423c4a0405a1363d01684d968478927790202d08f12be127b213c5c6421ab064080b426c7a02d09b2d08f128101684d8f405a1365a11e25020248c4247a04080b426c799c05a11e4e133244e040be1275d01684d968448f23089b122560405a1363d01684d9684789408102040f213d58f1a3680f9310fad09b1e81020270999126b426cb423c4848b08a8d1210c0b0200908605810202d08f121902040808c226c48951210c0af6040810204080b4224d9a3c22542c0b213c12105196c27ab204036109190058454484302db09edb0960dbe12ebe1275b5c2775c2555c216be040810207909eac78d1b407c4887d684d8f40810202308ab1224d684d9684789408103184e48b1810138444967098938e1278e121670202d09b1e80b426cb423c4a040ce131271c24f1c242ce0408102040361095af5e346d020408e127427d684d8f40810202308ab1224d684d9684789408103184e48b1810138444967098938e1278e12166360405a1363d01684d96847894080b423c4ac84bac84b5e408102c84b5e31810138444967098938e1278e121666421ab064080b426c7a02d09b2d08f128103384c49c7093c7090b38101684d8f405a1365a11e250202d08f128e1278e12167020248c424da02d09b248c4247a0405a1363d023849e384859c05a1365a11e4e133244e040810207b096bc7ae53c0c61398e1276703184e6384ce3849d0a3089b122560405a11e25023849e384859c080b426c7a02d09b2d08f128103384c49c7093c7090b31302047090b38101684789408e1278e12166f60405a11e25023849e384859db09eac361095a2c22a34484302d709dd7097d709557085a381020408102d84f562d1a245c080bc23e56b842d540815c216a97847d784549c0815c216aa02f08faf08a93810201b09689170202f08f95ae10b5502057085aa5e11f5e11526360408102c84b5e09170205509d2eae10b5502057085aa5e11f5e115266421ab06407c5887e040ae10b54bc23e4e040ae10b55020403612d122e040361095b5c216a8fc08100d84b448b8100d84256d7085aa5e11f263602f08faf089ab0888b086951210c0b02077099b980bc23ebc22a4e0405e1152702077099b980bc23ebc22a4c6c081dc266e602f08faf08a933210d58320405e11f2702040361095a7e0404e11166bc23e4c6c05e113561111610d2a2421816b84aab842ddc080bc22a4e0403210d59017847d7845498c81020405e11f26246c0561111610d2a24218160405e1152702d84f6d84b06df0975f093adae13bae12aae10b5f0202f08f9580bc23ebc22a4e0405e115270202f08f9580bc23ebc22a4c6c0816425af202f08faf08a933210d58320405e11f2702040361095a7e0404e11166bc23e4c6c05e113561111610d2a2421816b84eeb84beb84aab842d1ad09b2d08f2d0891781020404611526458c0810202308a9322c60408101184549916302040808c22a4c8b1810207b09e397b020590973cb613d58b4689170204081011845499162ea0408164278b565509d2eae10b550207709d3981dc275dc272ceb84aab842ddc0817c24eba05f0975f093adae13bae12aae10b5f02047093a1811c24f1c242ceb84eeb84beb84aab842d1ad09b2d08f2d08bad08909086090828602120021100210802102
  have hit : verify 39 8796097216513 8796097216529 4493181255439825781 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_30s4 {v : Nat → Bool} {b : Nat} (g : Valid 8796097216513 v b) (f : Fits v 8796097216769 4493181255439825765) : False := by
  let c := 0x159110b2220b81d1111d408102c84f16acaa13a5d01f2221f5a1362068818f408101384cc8935a1365a11e206881891644416aab622305c41753113a6223ab988902040f213d68f2040b613d1b64278b565509d2e79888fb110fad09b2d0831e61289020408154274b98b38101184558a70999126b426cb423cb420c4982e20b5462b322185c417020183440cda02d09b183440c7a02d09b2d08f183440c48c2e20b5559b12dae24080b420c7a02d08f2d083127ab6b16256ac4810202709992270202d0831e461136244a9b0968534b89697120402c68819b405a1362c68818f405a1365a11e2c6881893d5a58b1152e2225c481997119c02c68819384cc9138100b1a2066d0122e2122c68818f23089b12254d84b428b8100d1a2063d0168478d1a206250202d0831e80b423cb420c4a0405a1066d01684d968418f405a1365a11e5a10624f56c08030b1031e80b423c30b10312810151a2063d016847951a20625020223440c7a04080b420c799c05a1064e133244e0405a1066d016844968418f23089b12254d84b42d7085aa1b0202d0831e80b423cb420c4a0405a106256425d6425af2040b212e5b01684d8b1a2063d01684d968478b1a20625020163440c7a02d08f163440c4ac84bac84b5e0b81020408102a8622122c5cbd5b0202d08312b212d79d5913ab627bd44eb9890202d08312818c2678c242458b97ab60405a1063d016847968418959096bc750202d08312b213cb212daa13a5d5c216a8c843561108c0cac98903a2623a8102059096bc5954274ba03e4c43eb426c48d1031e81020270999126b426cb423c48d103125559b12b16256ac4ad189033ae23380b420c9c266489c080b420cda02d0892d0831e461136244a85b6b890202d0831e80b423cb420c49ec080b420c7a02d08f2d08312b613d586c20ab6040aa13a5d01684d8d1a2063d01684d968478d1a206250205509d2e80b426c30b1031e80b426cb423c30b103128102a84e97405a1365468818f405a1365a11e54688189408154274ba0248c42488d1031e810131a2063d0205509d2e80b426cb420c799c05a11e5a1064e133244e04080b420cd9d40810207909eb478b2a84e97405a1365a1125a1063c8c226c48950b0202d0831e80b423cb420c4a0405a1066d01684d968418f405a1365a11e5a10624f6040810168419b3479d5913cea275a4480b4224b420cd9a3c750202d08312b213caa13a5d6c27ab0d84156aa1b02040810118454991621a0408103c84f563c68b420cda040810202308a9322c4fad09b2d0831e81020270999126b426cb423cb420c4ab84a89843459108c1108609ec889db110c764c4810204080b420c488950b0205b09eac361055a34884604f4444e988863a262746c4e8589d2b120405a1063d0168479684189112a16040810202d0833668f1ec080b420c4ad84f561b082ad1a4423025d40e588862040806c25a1469108c098100884604c08101684189188102040810202d083122644a851a4423025e40810202d083125cb204022118136c25837d84f16bd8100884604c08588862040806c25a1469108c0943020405a1062462040806c25a1469108c09c612123cc27ac7b84e9cc0cd88862040806c20ab469108c098102122221230216222181020408102d84f562d1a14ac2c444244c4081093110918102040c612122542c0816c27ab0d841568d2211812c604022118130201108c098100884604c08030b1031e8102040b613d58b4c403612d221181234295230168479684193844496709893ee13aee1396703a3223a8103984f58f464474e6040ce13127d1911d7709cb38100d84b42c0810204080b420cd9a3c7ab60408101684189112a6c25a15d408100d84156bd8103184848f309eb1ee13a73020403612d0ac60404e111259c2624fb84ebb84e598d8102c84b5e4080b420c4a05909759096bc7502040b212d78f6040c612123cc27ac7b84e9cc08102c84b5e3181013844496709893ee13aee139666421ab0884608842465709557085bb81027222275d01684d881a2063d01684d96847881a20625027622278102040f213d68f164ec444eba03ec443eb426cb420c7a040809c266449ad09b2d08f2d08312310204e4c44eba02d09b123440c7a02d09b2d08f123440c4a0409cd889d7405a1363468818f405a1365a11e34688189408138b113ae80b426c30b1031e80b426cb423c30b1031281027562275d01684d951a2063d01684d96847951a206250204e8c44eba0248c42488d1031e810131a2063d0205f093ae80b426cb420c799c05a11e5a1064e133244e04080b420cd93c0810207909eb478b2f849d7405a1365a1125a1063c8c226c48950a34884604c08060d1031e80b423c60d103128100d1a2063d0168478d1a206250200c2c40c7a02d08f0c2c40c4a0405468818f405a11e54688189408088d1031e810202d0831e670168419384cc913810168419b405a1125a1063c8c226c48950a360593c44f0202d08312810168418f405a11e5a106249de4080b420c4af849ec84f1719086ac2211822109190202d0831e80b423cb420c4a0405a1066d01684d968418f405a1365a11e5a10624f60405a106250202d083128101684189405a1125a1066cd1e40b213c2211822109196c27ab20408102040461136244a853100d84148846064036105221182210c136c27b6c25836f84baf849d6d709dd709557085af81023849d0c05a1362068818f405a1365a11e20688189409d8889e040818c272458c7093a180fb110fad09b2d0831e81020404611562449ad09b2d08f2d083123102047093a180b426c48d1031e80b426cb423c48d103128100d1a2063d0168478d1a206250200c2c40c7a02d08f0c2c40c4a0405468818f405a11e54688189408088d1031e810131a2063d0168479684189138102040810168418f3c7ae53c0c61398e127428c226c48950b0202d08312810168418f405a11e5a10624f60405a1063d01684796841895b09eac361055a34884604c0cd88862040806c20ab469108c098103184e48c0810207b09e2d7ae60408102040b613d58b46852b8c27244c40818c272460408103184e48950b0205b09eac361055a34884604b18100884604c080442302604022118130200c2c40c7a0408102d84f562d3100d84b48846048d0a548c05a11e5a1064e111259c2624e3849e384859c08060d1031e80b423c60d103128103384c49c7093c7090b38100d1a206250202d08312810168418f405a11e5a10624f56c08030b10312810151a20625020405a106244e0408e127428c226c48953612d0b020403612d0ac60404e111259c2624e3849e3848598d810168418f405a11e5a106250202d08312b212eb212d7902040b212d78c60404e111259c2624e3849e38485999086ac2211822109195c2775c25f5c2555c2168e0405e11f2b017847d784549c07d8887e04060b882d52f08f95810182e20b54bc23ebc22a4cc4080bc22a4e0405e11f2b017847d7845498d81017847cac05e11f5e115266421ab0884606408101784549aa8101784549c080bc23e5602f08faf08a9354360405e115275c2544c21a2c88460884304c08103b84cdc9f8103b84cdcaf08f958101384459af08faf08a93810202f08a931b0202f08a933210d58442304421232b84aab842ddc080bc23e5602f08faf08a9381017845499108c110848c8101784549c0b613db612c1b7c25d7c24eb6b84eeb84aab842d7c081008846049f8101584442af08f958101384459af08faf08a93810202f08a931b0202f08a933210d58442304421232b84eeb84beb84aab842d1ad09b2d08f2d0892d08317021200211002102
  have hit : verify 39 8796097216513 8796097216769 4493181255439825765 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_30s6 {v : Nat → Bool} {b : Nat} (g : Valid 8796097216513 v b) (f : Fits v 8796097282049 4493181255439825509) : False := by
  let c := 0x15a11102e2204c440d888191205c8445d020203440c7ac84b9e2c1880b115422153610c0b020404068818f3d810101a2063d6c27ab0d8430d841568d122ea422748447572112040b210c7902c84f2c84316acaa13a5cf2111f4221f5a1364068818f57085aaed089d2111d40810a1110b18103d84f16f3098bde9088e9cc0809a1109b180b426c80d1031ee9088ebb84e59d709557085bb813a1113c08102c8431e2c9d0889d7407d0887d684d901a2063d0205b09eac816c27b6c25836f84ba7422275b5c2775c2555c216be04e8444f020408103d84f16bd72c63849d0c07d0887d684d901a2063d0202684426c602d09b203440c7a3849e384859d709dd7097d709557085a3ad08881711026240806c2181601b0861b082ad1a245c080bc23e5602f08faf08a93ae10b550207484474e607484475dc272ceb84aab842ddc080bc22a4e05f0974e8444eb6b84eeb84aab842d7c0809a110995811c24f1c242ceb84eeb84beb84aab842d1ad09b2d08f203440c5eb622305c460988c1b11832258c44b9888ba040f213d6901684d968418f590973c5831816230ac42a6c21816d6224080b420cda02d09b2d0831e7b0202d0833680b426cb420c7ad84f561b0861b082ad1a245d4c44e9888eae62240810201b084851a32040f213d6964218f2040b613d1b6427964218b565509d2e79888fb110fad09b2d0831eae10b55db113a6223ae58898b1121622216302040f213458f2040b612c1bec278b7984c5ef4c4474e60309c42702162221613884d8c07d8887d684d968418f74c4475dc272ceb84aab842dddec449d8889ee62240810201b084851a32040f213d6964218f164ec444eb9e6223ec443eb426cb420c7a04080b420c79ec080b420c7ad84f5640806c21216d84f6d84b06df0974ec444eb6b84eeb84aab842d7c6c449d8889e162262c44e588902040f213458f2040b612c1bec278b5eb9631c24e85e6223ec443eb426cb420c7a0309c4270204081ec278b5eb9613884d8c07d8887d684d968418f47093c7090b3ae13bae12fae12aae10b475b11182e2304c48102040b212e78b064080bc22654d84302c0816c27ab0d8430d841568d122e03ec443f02040806c212b46855e11f2b020408154274b98b35e11f5e115275c216aa074c447502073098bde9888e9cc080bc22a4fa6223aee139675c2555c216ee0405e11f2b017847d784549c0816c25836f84ba7622275b5c2775c2555c216be0408e12743017847d7844cac080bc22a4e3849e384859d709dd7097d709557085a35a1365a11e5a1062e62b46256ac4ac5890201b0848c806c2186c212b46852b5a7133ae23346115268971152e2162c48102040b212e78b0640816c27ab0d843168d0a5532e2665c4668c22a4d12622a4c42458814aa64c4cc988cd184549c0808c22a4e0404611527020404611526ba04046115276425cf160c8103316233270202d0831e461132a6c21816040808c22a4dec0808c22a4ed84f561b0861b082ad1a245c08154274ba02d09b223440c7a040aa13a5d01684d951a2063d0205509d2e80b426c30b1031e81020123440c784c08102a84e972c36109190205b09eac3610c361095a342958102a84e97405a1364c68818f40eb388ea0408164218b565509d2e819bf10fad09b2d0831e668c22a4eb842d5408088d1033680b426c88d1031e810151a2066d01684d951a2063d0200c2c40cda02d09b0c2c40c7a0408048d1031e1302040b212e78b0d8424640816c27ab0d8430d842568d0a560404c68819b405a1364c68818f4080b420c7bb84ebb84e59a308a93ae12aae10b770202d0833680b426cb420c7a0402c68819b405a1362c68818f408048d1033680b426c48d1031e810200c2c40c782c08102c84b9e2c36105190205b09eac3610c361055a3448b810202d083367502040b210c5ab2a84e97408102a84e971f5a1365a1063d5c216aa040ea188e90c0ee13ac61216703984f7184cf18485cd709557085bb461154611363020223440c7a0405468818f408030b1031e81020123440c784c08102c84f172c361091834295810131a2063d0205f093ae80b426cb420c799a308a938102f849d7405a1365a1063c8c22a8c226c6040b613d5901184551844d8c0808c226c6d84f6d84b06df0975f093adae13bae12aae10b5f020223440cda02d09b223440c7a0405468819b405a1365468818f408030b1033680b426c30b1031e81020123440c784c08102c84b9e2c36109190205b09eac3610c361095a34295810131a2066d01684d931a2063d0202d0831e8e1278e121668c22a4e040810207b09e2d7ae53c0c61398e1276703184e6384ce3849d0a308aa3089b1ae13bae12fae12aae10b46ba311f4621f8102b842d540ae12aae10b7702b84eeb84aab842d7c0ae13bae12fae12aae10b47020408100d841568d122e040aa13a5d5c216aa04085f8885cd709557085bb810277e2275b5c2775c2555c216be0408e127435c2775c25f5c2555c2168cfb18102b842ddc0ae12aae10b5f02b84beb84aab842d1af08fab082a3098958102b842d540ae12aae10b4702b84aab848eb842d7af08fa7099a3098a308a935a1365a11e5a1062e8423046040810201b082ad1a245c08154274bab842d54081dc266e6b84aab842ddc0817c24eb6b84eeb84aab842d7c0811c24e86b84eeb84beb84aab842d1ad09b2d08f2d08bad08325089a108c21088920212002102
  have hit : verify 39 8796097216513 8796097282049 4493181255439825509 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_30s8 {v : Nat → Bool} {b : Nat} (g : Valid 8796097216513 v b) (f : Fits v 8796105605121 4493181255439759973) : False := by
  let c := 0x56bc45cb88b9312040361051900d8430d841568d122e02e14405020408154274b98a102102415c216aab7e23e5c47c98901f1620581020590973c586c20a32040b613d586c2186c20ab468916f8111f0a20281f890bf12074fc47502040b210c5ab2a84e9731420420482b842d51f81020400210240c48c08100d842568d561110b02040800420481891810201b0862d1aac222160122c40b020400210240c4916205230201b0862d8100d84316c081020590973c5832040b613d586c218b589180ac2226c25a6c218146891702001081208100084090408102a84e97028103184cd08108120624604002102410201b0848c806c2186c212b46ab08885ae10b54bc23e5604081000840903167020400210240c5384cc8c081020010812062ce0408004204818a70999181020400210240c59c08100084090314e13323020404e1332216040816425cf161b0828c8102d84f561b0861b082ad1a245c0800420482040021024102040aa13a5c0a040c61394204204818b38100084090408102a84e97028103184e508108120629c26646b842d52f08faf08a93810008409040e9788ebb84cdcc07c2880a0408101f4621166c5081081208103984f58f4fc475dc266e4fc08102063090b36246040806c212b46ab088858103984f58f709d77099b95e11f2b020749c474e604002102410204002102408607309ee3090b9624607709ce7098a7088b35e11f5e115275c2555c216ee040021024101f0a20281020409df889d731420420480fc08102001081206246040806c212306ab088855e11f2b020408004204818b3810200108120629c266457847d784549c080bc23e5602f08faf08a938101784549db09edb0960dbe12ebe1275b5c2775c2555c216be0408e1276702384ce3849d0c09df889e04080fa3108b9631c24ece04002102411c2671c24e84fc08102047093b36246040806c212b46ab08885810008409047099c7093a15e11f2b02047093a18100084090408102040f613c5af5ca7811c24f0c24085891811c24f1c2429c222cd7847d784549d709dd7097d709557085a35a1365a11e5a1125a106
  have hit : verify 39 8796097216513 8796105605121 4493181255439759973 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_30s10 {v : Nat → Bool} {b : Nat} (g : Valid 8796097216513 v b) (f : Fits v 8830456954881 4493181255431371365) : False := by
  let c := 0x118112702227840890204081ec278b5eb981011844cae309c91631c24e85e0223e0443eb426c3011031e4808898112040810201204412b46852b02047093a14611562449ad09b2d08f0c0440c4b302262044e408902040f213458f2040b612c1bec278b5eb944088a8110502240804811048c806c218481104ad1a14ae309c91629811110222a0441408902012044123201b0861204412b46852a4602d08f0c0440c9c2224b384c49c7093c7090b38e0893c1113e7044c6089cc113d82240810168419b348102c84b867909a2c79020405a1063cb2040361090b6c25837d84f16bd73023120562402c481013104c08102c84b9e2c36109190205b09eac3610c361095a34295c613922c604e2408c48158900b120404c41302040b212e78b0d8424640816c27ab0d8430d842568d0a548c05a1365a11e5a1064e111259c2624e3849d9c08102040b613d58b46868102040f213d58f1a2d083368102040816c27ab168d3eb426cb420c7a0408102040806c212b46852a449ad09b2d08f2d083128e1338e12786131428160a26c144d0289e051204e1444f02040c611172c63849d0bd81023849d0c0b212eb212d19e427ab1e346cf0511f0a21f5a1363d9851130a222144542882851204024288246403610c242882568d0a548938102040f613c5af5cc08102040242882568d0a57184e48e7089b18e1278e1216702040816c27ab168d8102040d2788d1ebc59020408100d84246112a16040806c21215ec0806c20a32d84f562d1a9e0408102d84f562d1b0204081ec278b5eb981011844cae309c91631c24e860408102040806c212b46852a449c0818c272473844d8c7093c7090b35a1365a11e0d020408102d84f562d1a9e040818c272458c7093b3810206309c91631c2671c24e85684d9684792844c2841890109002ae13bae12fae12aae10b
  have hit : verify 39 8796097216513 8830456954881 4493181255431371365 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_30s11 {v : Nat → Bool} {b : Nat} (g : Valid 8796097216513 v b) (f : Fits v 8796097216513 4493181221071632997) : False := by
  let c := 0x560442c08848110d02218044b00897011174081e427ad202d09b0c0440c7a02d09b2d08f0c0440c4ac84b9e2c18281115022220444c089981119c05a11e1808819384cc913810210222173012022121808819b405a13648088486022063c8c226c48953610c0b681120401808819b405a1361808818f405a1365a11e180881893d81006022066d01684d86022063d01684d968478602206256c27ab0d8430d841568d122ea02274044757011204081009022090a3464081e427ad2c8431e40816c27a36c84f2c84316acaa13a5cf0111f0221f5a1361808818f240444c089981120740447502040b210c5ab2a84e9731670204081009022095a342958102a84e972308ab14e133224d684d968478602206255c216aab822405c48098901b12032259044ba088ba040f213d6901684d968418f405a1365a11e5a106256425cf160c8058902b12046240818c266e602d0892d0833680b426cb4224b420c798c09c4ce088ce02d08f2d0832709992461312644a9b08605b60890202d0833680b426cb420c7a02d09b2d08f2d083127b0202d0833680b426cb420c7a02d09b2d08f2d08312b613d586c2186c20ab46891754113a8223aba08902040806c2121468c8103c84f5a590863c8102d84f46d909e590862d5954274ba07a240fc43eb426cb420c7a04a2409c4ce0898c113982240810348223458f2040b612c1bec278b5eb962ce040810207b09e2d7ae58c0810201b084ad1a15184c4aa70999126b426cb423cb420c4ab842d5570c484b8909312136242644b21897431174081e427ad202d09b2d0831e80b426cb423cb420c4ac84b9e2c1908b121562428c4853899c3119c05a1365a11e5a1064e133244c8953610c0b6c3120405a1066d01684d968418f405a1365a11e5a10624f60405a1066d01684d968418f405a1365a11e5a106256c27ab0d8430d841568d122ea862750c475743120408100d842428d190207909eb4b210c790205b09e8db213cb210c5ab2a84e9742f4485f887d684d968418f42944853899c3119c28c48558908b12040361091900d8430d842568d0a55384cc8935a1365a11e5a106255c216ab1ae2735c4810207909a2c790205b0960df613c5af5ce75c4ad3884f184e59d6f44adf887d684d968418f56944ad38902040816c27ab168dc6139664d684d968479684189625c4e4b8902040f213458f2040b612c1bec278b5eb9ccb88997109e309cb378b88f9710fad09b163440c7922e2265c48102040b613d1ab566309cb326b426cb423c58d10312c4989c9312040810091a2066cb16c081e4268b3d84b5e3d7399311326213c613966f1311f2621f5a1362468818f244c44c98902040806131062d78b3184e59935a1365a11e2468818940818c272ce02d09b1a3440c7a02d09b2d08f1a3440c4a040c61396701684d8c1a2063d01684d968478c1a206250202d0831e80b423cb420c4a040c61396701684d968418f405a1365a11e5a10624ba040c61396701684d968418f405a1365a11e5a106256425cf160c8103184e59c05a1361858818f405a1365a11e18588189408102040f213458f1eb980aa7109e309cb380fab10fad09b2a3440c7a040818c272cc9ad09b2d08f2a3440c48a9b08605810168418f405a11e5a106250204080b420cd9a3c81020405a1066cd1e4081020263440cd9a3c80b423cb420c489b381016841897b09e63099b97b0206309cb380b426cb420c7a02d09b2d08f2d08312b613d586c2186c20ab4689170204081ec278b5eb981527109e309cb3eb189d731204081e4268b1e40816c25837d84f16bd73d6713a4e213c613966ea0408103d84f16bd7302e4e213c61396702040806c2121468c8103184e59d90863c8102d84f46d909e590862d5954274ba074f447502040b210c5ab2a84e9754fc4e9f88eae7e2408164218f205909e590862d5954274b8fad09b2d0831e81d2511d408102c84316acaa13a5d8a71394e240810344e23458f2040b612c1bec278b5eb98102040816c27ab168d7502040b210c5ab2a84e976309cb326b426cb423cb420c4ab842d5568c4ad3884eb562562c48100d84246403610c361095a342a3089958101184549ad09b2d08f2d0831244b88997109aa5c42c58902040816425cf160c8102d84f561b0862d1a151844cac0808c22a4d684d968478b1a20624893113262135498848b102a3089958101184549ad09b2d08f123440c4a0403468818f405a11e34688189408060d1031e80b423c60d1031281016841894080b420c7a02d08f2d083125d0202d0831e80b423cb420c4ac84b9e2c1888b113162405a11e1858818913810168419b405a1125a1063c8c22654d84302c080b420c4a0405a106250202d083128101684189405a1125a1066cd1e3d810168418f405a11e5a106256c27ab0d8430d841568d122e040aa13a5d01684d911a2063d03a4e23a81020590862d5954274ba03e9c43eb426c98d1031e270205509d2e80b426ca8d1031e8102a84e97405a1361858818f40810091a2063c260408154274b961b0848c8102d84f561b0861b084ad1a151844cac08102040361095a342958102a84e972308a935a1365a11e5a106255c216ab184e7184cc8b14282b0a2161442428868510c0a258144b8288ba04081e427ad1b407c2887d684d8f590973c583050a22a144442889851330a23327020408103c84f563c68da03e1443eb426c791844d8912a6c21816d0a240810207b09cbc68da03e1443eb426c79ec081020590973c68da03e1443eb426c7ad84f561b0861b082ad1a245ac144d8289a0513c0a27a144e42890204214442ce063099c214442458b9b42890090a209806051061214412146fb09cad7b50513a0a23a816425b6421954274bbc84f563c68d9e0a23e1443eb426c7ab842d540810202308a9322c60408102040ae188848b172f56c0d2b88d2040acc88316e95c468f5e2c81593104d62c4ad589020675c4664e04036109188c226c48950b6d712040f613c7300d8430d84242bd8100d84242c03610936105196c27ab168d8102040810332e2332644a851b020265c426ce04081020185c418b46852b020425c442cd184549916302040810205c5c45c44a851a3205c5c45d020408102023089b1225428db212e18f2d2e24081020425c442458b9816425c6171063c7b0204081011844d8912a160590971b0828cb613d1ab5640810342623478f60404c9884d9c08048b102958102126221668c22a4c8b1806131065a4c4f4989c931204084988859c0c613384988848b172f56f84c4d0988d2040810212622122c5cc0b212e30988316e84c468f5e2c81020404611526458c0810202308a9322c6040810202308a9322c574081e4268f6c84b9e2c19020408102116221664c8b1810202a9c426cd8c08102040cee88b963c664e040c6121728c226c48953610c0b02040f613c72f6040b212e796c27ab0d8430d841568d122e040810118454991630204081011844d8912a16040806c21215ec0806c20a32d84f562d1b0204081d6911a3d78b2040e93884d9c081d0b102958103184859a308a9322c60744c413d0b13a5624081d67119938100d8424623089b122542f56c48103d84f1cc03610c361090af6040eb488d1e403610936105196c27ab168d7502040808c22a4c8b18102040f613c72f56dc2c4b958902067744664e040361095a8c226c48950a360408100d842428d190207909a3db210c790205b09e8db213cb210c5ab2a84e9757085aa5a1365a11e0d0204081a5711a3d78b204081020403610918c48950b02040361090af604036105196c27ab168d810204081020185c418b46852a458c08102c84b863c81020185c418f1ec0806c20a32d84f46ad59020408048b1029522c6040810204084988848b172f56c0d0988d204030988316e84c468f5e2c8102040b212e78b06408102040c612172c48953610c0b0205b09eac3610c361055a3448b8102040b613d58b46c081020742c40a548b181020408100d842463122542c08100d84242bd8100d841465b09eac5a35d4081020408100d84256b1225428d8102c8431e40b213cb210c5ab2a84e9757085aa5a1365a11e4a1130a10624042400bb0227404475c8113d0224081006022066cd2040b212e19e4268b1e40810060220624b204024088242db0960df613c5af710224204443020230899580b423c3011031284088848f309eb1e8088e9ce6044c4089081110a2044540882811204024088246403610c240882568d0a5610222122c5302222044540882811204024088246403610c240882568d0a548c05a11e18088193844496709893e8088ebb84e59f7044ea088eb98226304481027109c0810201b0848c1a151844cac05a1365a11e5a10624458fb044810202d0833669020590970cf213458f204080b420c49640806c21216d84b06fb09e2de61317bd4111d39ce0898c112046240ac4805890202620981020590973c586c21232040b613d586c2186c212b46852a458c09c48118902b12016240806c2123201b0861b084ad1a14a9180b423cb420c9c2224b384c49f504475dc272ce15a2423440db43134862408103a8623a72f6040b212d19e427ab1e345a1066d9c31214e2428c48558908b12040361091900d8430d842568d0a54893ea188ebb84e59c2f4485f887d684d968418f42944853890a3121562422c48100d84246403610c361095a342952303a8623aee1394e111664d684d968479684189778c4eb188ebb462769c427dab13b16240806c2123201b0861b084ad1a151844cac0808c22a4d684d968479684189748c4e93884fa562742c481d13104c08102c84b9e2c36109190205b09eac3610c361095a342a308995e928902040816c27ab168d4611526b426cb423cb420c49d11810168419b405a1365a1063d01684d9684796841897709d7309ee3088b9810121a2120d016844968419b405a1365a1125a1063ddc2759c2278c2738c222cd8a141d8513a0a23ae428902040f213458f2040b612c1bec278b5ec08428886040461132b08511091e613d63d0511d39cc2889851110a22a1441428902012144123201b0861214412b46852a449c08428886040810201214412b46852b08511091ce11363d0511d7709cb38102040b613d58b46c081020590862d78b2040810201b0848c22542c08103ad223478f604036105196c27ab168d7502040f613c5af6040c612123cc27ac7b84e9cc081020408100d842568d0a548938103184848e7089b1ee13aee13966b426cb423c1a040810205b09eac5a35d408103184848b1ee13a670207309eb1ee13aee13372b426cb423c942261420c480848015709557085bbbc089381113dc0448102040240882428d190207909eb4b210c78b27022275cf0111f0221f5a1361808818f2404481020409c0889d731670202308ab14e133224d684d968478602206257c112782227ba08902040806c2121468c8103c84f5a590863c593c1113ae81e8903f10fad09b2d0831e81289020408102040d2088d163c7ae58b38101184c4aa70999126b426cb423cb420c4af8624f0c44f743120408100d842428d190207909eb4b210c78b27862275d0bd1217e21f5a1365a1063d0a5120670c467020408100d842460d0a55384cc8935a1365a11e5a106250206309cb3810204081e4268b1e3d730274e213c6139669e040c61396702040806c2121468c8103184e59d90863c597c24eba0409de889d7409df889e0408164218f164efc44eb8fad09b2d0831e810274a2275d02040810344e23458f1eb98102f849d76309cb326b426cb423cb420c4a0404468818f40813a7113ae80b426c98d1031e270202a3440c7a0401858818f40810091a2063c260408164278b961b0848c1a151844cac0808c22a4d684d9684796841896309ce309991628502c144d8289a0513c0a27a144e42890204214442ce063099c214442458b97b020409c2889c68c81385113d90862ef213d58f1a3678288f8510fad09b1e81020404611526458c08102040819cf11993225428d810274e21367020408100d842460d0a560409e188859a308a9322c53c0810202308a9322c60408100d842428d190207909a3db210c78b2f849d72d09b2d08f068102040810204036109183429522c53c08102c8431e2cbe1275cb426cb423c942261420c480848015a04481006022063d016847860220624f60401808818f405a11e180881895b09eacb60890202d0831e80b423cb420c49ec080b420c7a02d08f2d08312b613d596c3120405a1063d01684796841893d810168418f405a11e5a106256c27ab20405a106250204080b420c489b381ec2798c266e5ec080b420c7a02d08f2d08312b613d5902040810168419b3478f60405a106256c27ab3184e7184cc8b1428204080b426c79ec080b426c7ad84f5640816c27ab1684d9684783405a1365a11e4a1130a10624042400a040180881894030088309022090b0202d08312806c2186c212160405a1062500d8430d84242c080b420c4a01b0861b084858100d84242e309ce3099916285040804851048580b426cb423c1a02d08f25089850831202120056c27b6c25836f84baf849d6d709dd709557085af
  have hit : verify 39 8796097216513 8796097216513 4493181221071632997 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_30s9 {v : Nat → Bool} {b : Nat} (g : Valid 8796097216513 v b) (f : Fits v 8796097216513 4493181255431371365) : False := by
  by_cases a : v 35
  · apply Lit3_30s10 g
    change Fits v (8796097216513 ||| (1 <<< 35)) 4493181255431371365
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 35 = i) ▸ a
  · apply Lit3_30s11 g
    change Fits v 8796097216513 (4493181255431371365 &&& ((2^64-1) ^^^ (1 <<< 35)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 35 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_30s7 {v : Nat → Bool} {b : Nat} (g : Valid 8796097216513 v b) (f : Fits v 8796097216513 4493181255439759973) : False := by
  by_cases a : v 23
  · apply Lit3_30s8 g
    change Fits v (8796097216513 ||| (1 <<< 23)) 4493181255439759973
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 23 = i) ▸ a
  · apply Lit3_30s9 g
    change Fits v 8796097216513 (4493181255439759973 &&& ((2^64-1) ^^^ (1 <<< 23)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 23 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_30s5 {v : Nat → Bool} {b : Nat} (g : Valid 8796097216513 v b) (f : Fits v 8796097216513 4493181255439825509) : False := by
  by_cases a : v 16
  · apply Lit3_30s6 g
    change Fits v (8796097216513 ||| (1 <<< 16)) 4493181255439825509
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 16 = i) ▸ a
  · apply Lit3_30s7 g
    change Fits v 8796097216513 (4493181255439825509 &&& ((2^64-1) ^^^ (1 <<< 16)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 16 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_30s3 {v : Nat → Bool} {b : Nat} (g : Valid 8796097216513 v b) (f : Fits v 8796097216513 4493181255439825765) : False := by
  by_cases a : v 8
  · apply Lit3_30s4 g
    change Fits v (8796097216513 ||| (1 <<< 8)) 4493181255439825765
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 8 = i) ▸ a
  · apply Lit3_30s5 g
    change Fits v 8796097216513 (4493181255439825765 &&& ((2^64-1) ^^^ (1 <<< 8)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 8 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_30 {v : Nat → Bool} {b : Nat} (g : Valid 8796097216513 v b) (f : Fits v 8796097216513 4493181255439825781) : False := by
  by_cases a : v 4
  · apply Lit3_30s2 g
    change Fits v (8796097216513 ||| (1 <<< 4)) 4493181255439825781
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 4 = i) ▸ a
  · apply Lit3_30s3 g
    change Fits v 8796097216513 (4493181255439825781 &&& ((2^64-1) ^^^ (1 <<< 4)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 4 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
end Cert26.L3
namespace Cert26.L3
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_31s2 {v : Nat → Bool} {b : Nat} (g : Valid 4611686018431582209 v b) (f : Fits v 4611686019505324033 9104858477774191477) : False := by
  let c := 0x40810206709d93668e040818c242e48c080981109a3818c2738c242459b18100b0220b1228111502240810206709da3664e040c6121668c226c48950b02040b612f5832016044166c2182604081011844d8912a6c2186c2121568d810201814418b16c08428886040810204084288853ad7ae5dc0810050a2052a47384ec9b347020408102040816c258f5cad5e9d1a181020408102023089955abd3a3430202308995c612172460408428885cc0ce13b4c2884d1c0808c22a4f184e7184848b3626851090a216144162450a22a144442889851204081e8511eb9770201b08609ce13b46cc9c0818c242e606309ce3090b3461136244a85342886051205b09edb097ac1848510b0a20b3610c122851150a240810206709da3664e040c6121668c226c48953610c361090ab468281020402c40a548c081020402c40a5489381020409c426edcc0808c22a4f184e48b167020405c41626016240ac481020403610c12cc9c0818c272cd1844d8912a16040816c25eb064080b882cd84304c08102023089b12254d8430d84242ad1b0204084c883162d81020408102040f6188f5cbb664c8950b0201b08609806c2186c2121568d8102040361090ab46c0810201b084855a36040810205e9c42644a851b0205b09eac816c27b6c258356af4f02040810205b0960d5af5cbb81020408100d842568d0a548e709d938e127668e04081cc276f5cc0819c2764f184e59c0808c22657184e7184cc8c3091b14204204820408101342213628d9c080aa110a858100d84304c03610c361090ab46c0810183220c58b6040810b1110b96302042c44429e06709db09c426c51b3810182e20b12c0b118562150b02040b612f58320305c4166c21826030ac42a6c2186c2121568d31020408100d842568d0a56040819c2768d9a308a938103184859a308aa3089b142118220424004204420408103184848b363020408102384859a34ebcd122122442c4882c48d5b02040818c242459b18102040c612122cd8c0810207309db172f60408102384859a34f6c27abd6ac81020408103184848b3622c4c0816c27abcd84256990960d1902040819c2268d9b18102040553884d8a36702040819c2768d9938103184859a3089b122560408102040ce11346cd88b130205b0962f361095a2c22a344843028109001088010810481020408102023089b1225428d5b02040818c242459b18102040811c242cd1a75ec1b11816230ac48102040ce13b46cc9c0818c242cd1844d8912a146ad3102040816c27abd6ac8100d84156990960d2211819020408103184848b3622e040361055a4c21634884608843048109001088010820108108fa13cfa13afa12e7a11f5a1365a1175a1125a106
  have hit : verify 39 4611686018431582209 4611686019505324033 9104858477774191477 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_31s4 {v : Nat → Bool} {b : Nat} (g : Valid 4611686018431582209 v b) (f : Fits v 4629700416941064193 9104858476700449653) : False := by
  let c := 0x40810206709d93668e040818c242e48c080981109a3818c2738c242459b18100b0220b1228111502240810206709da3664e040c6121668c226c48950b02040b612f5832016044166c2182604081011844d8912a6c2186c2121568d810201814418b16c08428886040810204084288853ad7ae5dc0810050a2052a47384ec9b347020408102040816c258f5cad5e9d1a181020408102023089955abd3a3430202308995c612172460408428885cc0ce13b4c2884d1c0808c22a4f184e7184848b3626851090a216144162450a22a144442889851204081e8511eb9770201b08609ce13b46cc9c0818c242e606309ce3090b3461136244a85342886051205b09edb097ac1848510b0a20b3610c122851150a240810206709da3664e040c6121668c226c48953610c361090ab468281020402c40a548c081020402c40a5489381020409c426edcc0808c22a4f184e48b167020405c41626016240ac481020403610c12cc9c0818c272cd1844d8912a16040816c25eb064080b882cd84304c08102023089b12254d8430d84242ad1b0204084c883162d81020408102040f6188f5cbb664c8950b0201b08609806c2186c2121568d8102040361090ab46c0810201b084855a36040810205e9c42644a851b0205b09eac816c27b6c258356af4f02040810205b0960d5af5cbb81020408100d842568d0a548e709d938e127668e04081cc276f5cc0819c2764f184e59c0808c22657184e7184cc8c3091b14204204820408101342213628d9c080aa110a858100d84304c03610c361090ab46c0810183220c58b6040810b1110b96302042c44429e06709db09c426c51b3810182e20b12c0b118562150b02040b612f58320305c4166c21826030ac42a6c2186c2121568d31020408100d842568d0a56040819c2768d9a308a938103184859a308aa3089b142118220424004204420408103184848b363020408102384859a34ebcd122122442c4882c48d5b02040818c242459b18102040c612122cd8c0810207309db172f60408102384859a34f6c27abd6ac81020408103184848b3622c4c0816c27abcd84256990960d1902040819c2268d9b18102040553884d8a36702040819c2768d9938103184859a3089b122560408102040ce11346cd88b130205b0962f361095a2c22a344843028109001088010810481020408102023089b1225428d5b02040818c242459b18102040811c242cd1a75ec1b11816230ac48102040ce13b46cc9c0818c242cd1844d8912a146ad3102040816c27abd6ac8100d84156990960d2211819020408103184848b3622e040361055a4c21634884608843048109001088010820108108fa13cfa13afa12eda1345a1175a1125a106
  have hit : verify 39 4611686018431582209 4629700416941064193 9104858476700449653 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_31s6 {v : Nat → Bool} {b : Nat} (g : Valid 4611686018431582209 v b) (f : Fits v 4611686018431582225 9086844078190967669) : False := by
  let c := 0x1f2d1161222c644b1689d2d12a5a22a810205b097bd7302067089a3ee1396752d1153b5ab163622c4c458b882c4c0a9688aa040ee1396752d1153b361095a642583462c2c459588b231164e2408152d115238152d11567091bb664e040c61217303184e7184859a3089b1225563622c4c458b882c4c0a9688aa040ee1396752d1153b361095a2c22a34484302ba58488b191163622c4c458b882c4c08102068b44688d3af81a2d11a5b097bd361095a3607909ee8b44696425a6421ab062c2c459588b231164e24081020790963d72ee040f212c7b9c2768d993810318485cc0c6139c6121668c226c489558d88b131162e20b130205b097ac816c25f6c258f4d842568b08a8d1210c0bf4274f161222c64458d88b131162e20b1302054b4454f6054b44556c27abcd842568d817425f52d1155909699086ac18b0b1165622c8c45938902040810205b0962f5af5cbb8102a5a22a5f9c2768d9938103184859c0ba12ca9688a97a3089b1225563622c4c458b882c4c0816c27ab205b09edb0962f361095a2c22a34484302fd09e7d09d2ef928890911232258944e9289525115408102d84bdeb98103384c51f709cb3a9288a9dad5891b112262245c41626054944550207709cb3a9288a9d9b084ad3212c1a3121622a9444918902040810205494454b57a74686040e613d778c242e6040ce123778c2738c242cd8912a91b112262245c41626054944550207709cb3a9288a9d9b084ad161151a2421815d2424448c8891b112262245c41626040810344a234469d7c0d1288d2d84bde9b084ad1b03c84f744a234b212d3210d583121622a94449189020408102040b613d58b57a74686040e613b7b8c242e6040ce13b478c2738c242cd8912a91b112262245c41626040b612f5902d84bed84b1e9b084ad161151a2421817e84e9e2424448c8891b112262245c41626040a9288a9ec0a9288aad84f579b084ad1b02e84bea4a22ab212d3210d583121622a9444918902063090b9818c2738c242ce040c612167742595251152f6244aa46c448988917105898102d84f5640b613db612c5e6c212b45845468908605fa13cfa13a5df2711312226644b13890204081cc262edcbd810204081020549c454edcb1428d3db09eaf5ab20404cb882c4c0816c27abcd84256990960d1898b1154e215810132e20b13020589c458bcd842568b08a8d1210c0ae9312226644810132e20b130205b097bd361095a360689c4696425a6421ab06262c455388560404cb882c4c0816c258f4d842568b08a8d1210c0bf4274f3e1227c644fac8903e56215810318485ca308ab15ab2040f8b882c4c0808c22ac4d84256990960d19f0b13e4624081f1710589810318485c9b084ad6236040810207d0c4428d3af5a8c2622c21a54484302a224454488560408102040816091160d5abd3a3430207309ebbc6121728c22ac602a6442b02063090b9461156302c56215810318485ca308ab18102d84f57c08102054ac454edcbd8102042ac4428d3db09eaf2b020408102d84f57a74686040e613d778c242e5184558ad590202308ab18101184558c054b8856040c6121728c22ac4589810205b09eaf2b02063090b946115626c212b4c84b068c445890204081020542c454b57a74686040e613d778c242e58c080897105898102c4622c5e6c212b6040c61217302063090b98102040bcb88bd3a3430207309ebbc6121722c4c08102040b612c5e9d1a18103984f5de3090b9361095ac46c0810204081543110a34ebd6aa8102040816c258bd6bd73d4254ed184c458434a890860574889115122158102040810205b086ac5abd3a3430207309dbdc6121728c22ac602a6442b02063090b946115630202308ab18101184558c054b8856040c6121728c22ac458981020408101184558a1469d7c0f2134b612f7a6c212b46c0f213df2134b212d3210d583111624081020408102d84f562d5e9d1a18103984edee3090b963020225c41626040b612c7a6c212b6040c61217302063090b98102040bcb88bd3a3430207309dbdc6121722c4c0816c25eb205b097db0963d361095ac46c081e4268b207909a790963d461311610d2a2421817e84e9e11f8489f1913eb2240819c276c606709de7098a35ab2040361095b03384ef384c51990960d19f0b13e562158103e2e20b1302067098a3361095a2c22a34484302f42448102040ce13146b5640819c2628cc84b068c81d2b10ac0806c212b45845468908605a848951912caa2408102d84f57b18102384853e7098a35ab2040806c212b58c0806c212b7384c51990960d1950b12a562158102a2e20b1302067098a3361095a2c22a34484302aa8100484302f709cf509567098e7091bb750204081e4258f5cbb8103c84b1ee709db18103c84b1ee709de7098a38103384ed8c0ce13bce1314702040819c276c45898102d84bde9b084ad8100d84256e709de7098a31b03c84f7c84d2c84b4c843560c8103384ed8c0ce13bce131470204081e4258f5cbb8103c84b1ee709db18103c84b1ee709de7098a32b02067098a38103384c51c0819c276c606709de7098a31626040b612f5902d84bed84b1e9b084ad161151a2421817e84e9e27088b34c488999120404cb882c4c0816c27abcd842568d815271155909699086ac1898b1154e215810132e20b130205b0962f361095a2c22a34484302c05448856040c6121728c22ac6040be1275b742595091152f8151911540808c22ac6a3222a5f0202308ab18101184558c054b8856040c6121728c22ac45898102040808c22ac5caa7b02e84aad84f579b084ad1b02e84bee84aac84b4c843560c4458902063090b9817425950b1152f63020225c41626040b612c5e6c212b6040c61217302063090b98102040815171152f4e8d0c0815171152fc6121722c4c0816c27ab205b09edb0962f361095ac46c08174254b205d0965d0952f461311610d2a24218148c0819c276c605d0965424454be040a8488a97e709de7098a38102a3222a5f03384ef384c51c0810206709db11626040b613d5e6c212b6040361095b9c2779c2628c6c0ba12fba12ab212d3210d5832040a8588a97c0ce13bce131470206709db1817425952b1152f8102a5622a5f9c2779c2628cac0819c2628e040ce131470206709db1819c2779c2628c5898102d84f5640b613db612c5e6c212b458454689086054e11167f4279f4274b8992f8489f1913eb2240f9f887e0408103184859b122bc23e560404e11166bc23ebc22a4d6ac8103e2e20b130202f08f95361095b02027088b35e11f5e11526642583467c2c4f8d89f1313e2e20b1303e7e21f8101384459af08f93361095a3602f08faf089ab0888b086951210c0bd0912a1222a810207309eb17302067098a3ee139675091153b8102040c612172c48c0819c246ed384459af08faf08a93815191154081dc272cea3222a7702027088b35e11f5e1152702caa22a8103b84e59d954454ee0404e11166bc23ebc22a4e0405e11f2b02a7e21f8102040c613342c48af08f955502040b612f7ae6040ce13147dc272cfa84a9dc08102063090b96246040ce123769c222cd7847d784549ad59020546c454ee040a8988a9dc0a8b88aa040ee139675171153b162604080bc23e5554081dc272cfa84a9d9b084ad8102040361095ac48c0819c246ed384459af08faf08a933212c1a3171623e2c43f02040818c242e589181033848dda7088b35e11f2701f3621f8101384459af08f9380f9310fc0809c222cd7847c9ae5c47cb887e040810318485cb12302067091bb4e11166bc23e4c5898102a5e22a7702a7e22a8103b84e59d4fc454ecfc08102063090b96246040ce123769c222cd7847c99b084ad1b020750953b5e11f5e113561111610d2a2421815d407c4887e0408103184859b122bc23e56040f61395ba0911a790963d8102040c612172c48c0819c2628d384459af08faf08a9381a1911a4081ec25ae74322347b02027088b35e11f5e115270202f08f9581017847cac07cb887e0408103184859b122bc23e5458981020408102384859b4469d7c0f2134b612f7a6c212b60408100d84256b12302067098a34e11166bc23ebc22a4c6c080bc22a4fc84f7c84d2c84b4c843560c5c588f8b10fc08102063090b96246040ce131469c222cd7847c9c07cd887e0404e11166bc23e4e03e4c43f02027088b35e11f26b9711f2e21f8102040c612172c48c0819c2628d384459af08f93162604081020408e12166d11a75f03c84d2d84bd640f2134b612fb612c7a6c212b46c081e4258f57847d7844d5844458434a8908605fa13a7901f1221f8102040c612166c48af08f958102f849d6dd0965424454be0408102a1222a5ec48c0819c2628d384459af08faf08a93815191154080bc23e56a3222a5f02027088b35e11f5e115270202f08f9581017847cac07cb887e0408103184859b122bc23e54589810204081cc276c5caa7b02e84aad84f579b084ad8102040361095ac48c0819c2628d384459af08faf08a931b0202f08a93ba12fba12ab212d3210d583171623e2c43f020408150b1152f6246040ce131469c222cd7847c9c07cd887e0404e11166bc23e4e03e4c43f02027088b35e11f26b9711f2e21f8102040c612172c48c0819c2628d384459af08f931626040810207309db172a9ec0ba12ab613d5902e84aad84f6d84b179b084ad1b0205d0952f5e11f5e113561111610d2a2421817e84f3e84e972d089178102040ce13b26cd1c0810318485c9181033844d1c0c6139c612122cd8c0fac88b3ebe27d3c48102040c613922c50c0819c226c6384859a34ebfe3627c4c4f8b882c48d5b02040818c242cc8b18102040811c242cd1a75fd1b13a262745c416246ad810205f5445e9d1c08102a4e21346ce040c61394303184e7184859916302caa22cbea8954f120408103184e48b14302067089b18e121668d3afa8d8951312a2e20b12356aa8102040ecb882c48d5b02040816c258356bd8103184848f309eb17302067089b1819c2639c2268fb84e59f50953b7502040818c242459b18102040ce13b26cd1c08103184e509181033844d1c0c6139c612122cd8b48102040c612122cd8c081020408e121668d3af81020408103184848b3622c4db0978d5be4268b204081cc276c5cc0816c25e37d84e56f909a790963dfa13a7902040818c242459b18102040ce13b26cd1c0810318485c918102a4e2134703184e7184848b362aa0408103184848b3630204081cc276c5cbd81020408103184848b3622c4db09e8d5b74254b20408102384859a34f0205b09e8dbe1275b7425974254bfe84f3e84e972d08bad08909086090828602120021100210802102
  have hit : verify 39 4611686018431582209 4611686018431582225 9086844078190967669 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_31s8 {v : Nat → Bool} {b : Nat} (g : Valid 4611686018431582209 v b) (f : Fits v 4611686018431582465 9086844078190967653) : False := by
  let c := 0x1f1113e62218f8c89f5913e5a27c3440df2512040808c22ac48c0819c2628d384459935a10624b567c6c4f8589f2b12040809c266489c0818c242cd1844d8912a1607c3440d020404e111664d6841891b082ad3212c1a4423033e2627c5c417f1b13e1627cac48102027099922702063090b3461136244a8581f0d103408101384459935a106246c20ab49842c69108c1108609e8889511115764448102040b0888b06ad7b0206309091e613d62e6040ce1314703384c73848c9f709cb3a8888a9df4c44a9888abb62272c44f58890202d08312816c25f6311160d5af60408102040816311160d5abd3a3430202d08312c612123cc27ac5cc0810216222122c604085888853e7098a3810138444967098e709193ee139675311153b31d1912a3222a810207309eb1730206709193ee139675191153beac89655115408103984f58b981033848c9f709cb3b2a88a9dc0e86881a040809c266449ad08312a968950d103549448102067098a3670202308ab14e133224d6841892a8101684189408102040818c222c50a34ebe073098db097bd7302067098a3819c2639c2464fb84e59f50953b5ab20546c4550207709cb3a8d88a9dc0a8588aa040ee1396750b1153b8152b1154081dc272cea5622a77020548c454ee04081033848dd86670168419384cc913810318485cc0c6139c6121668c226c48950b0202d083128150d103408101384cc8935a10624aa040816c25ef5cc0819c2464fb84e59f50953b361055a6425834884606744c4a8988aa04081cc27ac5cc0819c2464fb84e59d44c454efa2e2545c455d97120408100b1a20624b5ec0818c24247984f58b98103384c51c0ce131ce12327dc272cea2e22a762e0546c4550207709cb3a8d88a9dc0a8588aa040ee1396750b1153b8152b1154081dc272cea5622a77020548c454ee04081033848dd86670168419384cc913810318485cc0c6139c6121668c226c48950b0202d083128150d103408101384cc8935a10624aa040816c258f5cc0819c2464fb84e59f50953b361055a4c2163488460884304ba5888840d10324444810202308ab12302067098a34e111664c81a2062502040e613b62e6040b612f1bec272b7422234f212c7ac2d1181a20661288c27120408102040b612f58b46852b0206309ca1461156246040ce13b6303384ef384c51a7088b326b420c4bd6224081020670919366ee040c612123cc276c5cc081020408e121668d3af8102040808c2624c8950b6c25e37d84e56e8c4469e4258f4c78644d0c88d204081020408e121668d3af5b0207309db1f612d73a1911a3d8068d103408101384459933468818940185881a040809c222cc98c2c40c4a02a3440d02040819c2628d993546881894081a2311a3d8102040ce13b46199c05a1064e133244e040c61217303184e7184859a3089b122542c0d2d88d20697c4690349e2348102384859c0810206309c916286040ce131271c242cda234ebe07b09cf909a5b097bd361055a360405a10625e427be42696425a6421ab088460640246881a040809c222cc9923440c4a040f612d73a1311a790963d58b8858d103245c4810202308ab12302067098a34e111664cb1a20625020408102047090b3469d7ad8103984ed8fb096b9d0b88d3c84b1e8b8068d103408101384459933468818940185881a040809c222cc98c2c40c4a02a3440d02040819c2628d9935468818940816231163d8102040ce13b46199c05a1064e133244e040c61217303184e7184859a3089b122542c08102040811c242cda234ebe07909a5b097ac81e42696c25f6c258f4d84156930858d221182210c13f4274f16222103440c91112040808c22ac48c0819c2628d3844599320688189408102047090b3469e040b613d1b7c24eb6e84b2a2222a5ec2d1181a20661288c27120408102040b613d58b46852b02063090b9461156246040ce13b6303384ef384c51a7088b326b420c4af6224ec448102040c613922c50c0819c2624e384859a34f0204081cc276c5cbd8102040808c226c48950b6c27a36f849d6dd09654c4454bcc5c644a8c88aa0183440d020404e111664cc1a206255191152f8068d103408101384459933468818940185881a040809c222cc98c2c40c4a02a3440d02040819c2628d9935468818940815231152f8102040ce13b46199c05a1064e133244e040c61217303184e7184859a3089b122542c0b6a88aa04081cc276c5cfb5448102040ce12326cddc0818c24247984ed8b954f605f093dd0955b09eaf361055a360405a106257425f742556425a6421ab088460640246881a040809c222cc9923440c4a040246881895d096544c454bd62e2163440c91712040808c22ac48c0819c2628d384459932c688189402c6881a040809c222cc9963440c4ae84b2a2e22a5e2e01a3440d020404e111664cd1a20625006162068102027088b32630b1031280a8d103408102067098a3664d51a20625020548c454be0408103384ed186670168419384cc913810318485cc0c6139c6121668c226c48950b020408103984ed8b954f605d0955b09eac81742556c27b6c258bcd84156930858d221182210c13f4279f4274bbe2227cc4431f1913eb224080bc23e5602f08faf08a935ab20405e11f2b017847d784549990960d2211819f1313e2e20b810202b088950b0202f08a93361055a4c2163488460884304c07c8887e040a8888a9daf08f958101384459af08faf08a9361788fb110fc0a9888aa040ee139675311153b5e11f2b02040818c242e589181033848dda7088b35e11f5e11526620405e11f2b017847d784549c080bc23e5602f08faf08a938102054fc454ecfc081d4254ed7847cac0809c222cd7847d784549ad5902040361055a7e0403612d0abc23e560404e11166bc23ebc22a4cc84b069108c0c81017847cac05e11f5e1152701f2e21f8102a2e22a76bc23e560404e11166bc23ebc22a4c5c080bc22a4e0405e11f27017844d58444a858103a84a9dc05e11f5e115266c20ab49842c69108c11086097501f2221f8103c84b1eaf08f958101384459af08faf08a9361788fb110fc080ac22216068c4469e4258f57847cac08102063090b96246040ce131469c222cd7847d7845499881017847cac05e11f5e1152702040361055a7e0403612d0abc23e560404e11166bc23ebc22a4c6c0f213df2134b212d3210d5844230320405e11f2b017847d784549c07cb887e040f212c7abc23e560404e11166bc23ebc22a4c5c080bc22a4e0405e11f27017844d58444a858102d84bd640b612fb612c7a6c20ab49842c69108c1108609fa13a7901f2221f8102a2222a5ebc23e560404e11166bc23ebc22a4d85e23ec443f0202b0888581742595311152f5e11f2b02040815311152f6246040ce131469c222cd7847d7845499881017847cac05e11f5e1152702040361055a7e0403612d0abc23e560404e11166bc23ebc22a4c6c0ba12fba12ab212d3210d5844230320405e11f2b017847d784549c07cb887e040a8b88a97af08f958101384459af08faf08a93170202f08a9381017847c9c05e113561112a16040b613d5902d84f6d84b179b082ad2610b1a442304421827e84f3e84e972d0892d08317021200211002102
  have hit : verify 39 4611686018431582209 4611686018431582465 9086844078190967653 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_31s10 {v : Nat → Bool} {b : Nat} (g : Valid 4611686018431582209 v b) (f : Fits v 4611686018431647745 9086844078190967397) : False := by
  let c := 0xb211101a206f9089d2112a4222aed0890207309eb180bc23e9a1109957302067098a380bc23ebc22a4fb84e59d484454edd78844d1088d204081cc276c5cc0816c25e37d84e56e884468f60408100d842428d190205b0978db210c5be427ba2111a2cfa13a7972112a4222a81020408e121668d3c0816c27a36f849d6d484454be0408100d842428d190205b09e8db210c5b7425f5211152cfa13cfa13a5c80d1031761688c0d1037cc44e988953111576c448102040b612c1ab5ec081020408102d84b06ad5e9d1a1e613d6302040806c212b46855e11f5e1132ae604085888858c080bc23e57384c51c0ce1235e11f5e11527dc272cea6222a76ebc62268c4469eb1120408101784549b37702063090b3e613b62e60408102047090b3469d7c0806c21216d84bc6fb09cadd1888d1ed8c4460c89020305c416260405e1132a6c2121468c8102040811c242cd1a75f0201b08485b612f1b64218b7c84f746223459f4274f2e62254c44557b11276224081020405e1132ae58a18101784549c7090b3469e0408103984ed8b97b0201b08485b613d1b7c24eb6a6222a5f6311183224080c171058981017844ca9b084851a320408103984ed8b97b0201b08485b613d1b64218b6e84bea6222a59f4279f4274b968418b98f9689d2d12a5a22a8102040816c258356bd730202308a93ee1396752d1153b750345a2348103d84e56e8b4468f6040b210c5be427ba2d11a2cfa13a79f2d12040c61217303184e7184859ba8103184859c0f213dd1688d167d09d3c46115461136302a5a22a8102f849d6d4b4454be040b210c5b7425f52d1152c8102a5a22a5f02e84bea5a22a588c22a8c226c7e84f3e84e977c344e868950d11576344e4689e8d12040461132b02d84bed84b06ad7ae60408102040361095a8c6852b033848d184549f709cb3a8688a9dbaf0689a0d11a4081020404611526cddb98102d84bc6fb09cadd0688d1ec0810201b084851a32040b612f1b64218b7c84f741a23459f4274f3e1a24081020408102d84b06ad5e9d1a18103984f5de3090b981033848dde309ce3090b37502063090b9818c2738c242ce040b210c5be427ba0d11a2cfa13a788c22a8c226c6e1a25434455020408108d110b3469e040b613d1b7c24eb6a1a22a5f02040806c2121468c8102d84f46d90862dba12fa8688a9640a8688aa040be1275b50d1152f8102c84316dd097d434454b1184551844d8fd09e7d09d2e0cba311f4621ff978902063090b9818c2738c242cdd40818c242ce07909ee8bc468b3e84e9e408152f1152f817425f52f1152cfa13cfa13a5df3f120408102040816c258356af4e8d0c081cc27aef18485cc0819c246ef184e7184859ba810318485cc0c6139c612167020590862df213dd1f88d167d09d3c8153f11540817c24eb6a7e22a5f020590862dba12fa9f88a967d09e7d09d2e3ec604081d4254edd4081e4268b3e84e9e408174254b3e84f3e84e972f08fab082a30989581020750953b750207909a2cfa13a790205d0952cfa13cfa13a5cbc23e9c2668c2628c22a4d68418ba108c118102040ce13b62cd1c081f2b10a858100d84304c03610c361090ab46c0810201b084855a360408102047093b362851c08152b10a858100d84304c03610c361090ab46aa810207309eb17302067098a3ee13967d4254edd408102068ac42a146b48103d84e56f909a3d8102c84316f909ef909a2cfa13a79020408152b10a851aaa040be1275b74254be040b210c5b7425f74254b3e84f3e84e972d08bad08325089a108c21088920212002102
  have hit : verify 39 4611686018431582209 4611686018431647745 9086844078190967397 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_31s12 {v : Nat → Bool} {b : Nat} (g : Valid 4611686018431582209 v b) (f : Fits v 4611686018439970817 9086844078190901861) : False := by
  let c := 0x1f2f13e7e21ff9589f231204081cc276f5cc0819c2768f184e59c0800420483184e7184cd0b123f0b12040fac88b0640f8b882cd84304c0800420480d8430d842568d561110abc23e57e4e27c8c4fb18903eee23b810205b0960d5bcc276f5cc0f82880a0430918108120c613942c48c08102040816c258356bd72ee04002102419c276c604002102419c2779c2628d384459af08faf08a93e978952f11576bc48102040b612c1ab5ec080ba3108a1e613d62e60408004204818c0800420483384c51f709cb3a9788a9df4fc4a9f88abb7e272fc4f5f890200108120816c25f6c258356bd80fa3108c0800420481f4621143cc27ac5ce6fc480f851014080fa3108a10210240c603e1440502047093a102102419c2628fb84e59d4fc454ecff4ac4e91890206309cb3818c2738c26685891e85890201b08609806c2186c212b46ab08885a958952312040810205b0960d5af5cc08102040816c258356af4e8f184e59c0800420483184e7184cd0b12350b12040b2a88b0640a8b882cd84304c0800420480d8430d842568d561110aaa04081020010812042c48c08100d842568d561110b0202b088858101584442c080042048205b097db0960d5af604081020010812042342c0c61215610523cc27ac5cc080ac2221604081020010812042342c0c61215610522c60408004204808c08100d842568d561110b9c2628fb84e59f50953b5e11f2a9811130a202813890204081cc27aedcb18102040816c258356af4f0c2628d0810812044088885101408c4851891a31274625e8c48102d84f5640b613db612c1ab57a7468408409040c60888310a20281cd5115408102d84b06adf6a890205b097ac816c25f6c258356aa7b0200109002ea12ae613d76e60408102040b612c1ab57a7470851230a24e144bc2890205b09eac816c27b6c258356af4e8c14081d4276aa1848c0840906309ca162460408004204818c0800420483384c51e75448150510140818c27284084090318150510140811c24e8408409067098a35503b84e7a84ab384c73848dda7088b35e11f5e11526ebc5e268bc46902040e613b62e6040b612f1bec272b745e2347b02040806c20a2468c8102d84bc6d90862df213dd1788d1678fc4d1f88d3d7e240810204002102408d9bb8101f4621143cc276c5cc081020408e133428d3af8100d84144db0978df61395ba3f11a3db1f88f991203e2c40b01f2e20b36105123464081020408e133428d3af8100d84144db0978db210c5be427ba3f11a2c3f02040818c26685891810201b086091aac222174562688c48103184e59c0c6139c613342c48e82c48100084090403612d3610c1235584442b48101584442c08102040561110a8d9bb8101584148f309db173020408102384cd0a34ebe040361090b6c25e37d84e56f909a3d8101584442c08060b1029181020408103184cd0b1222c4c056111361090a3464081020408e133428d3af8100d84242db0978db210c5be427be4268b17847cac0d1388d2040f61395ba2711a3d8102c84316f909ee89c468b20688c4690207b09cadd1188d1ec08164218b7c84f744623459020698c468f607909ee98c468b2040e7488d1640ef488d2040b210c5bde911a2c7703c84d3c84b3984edeb981020408102c843162d5e9d1c21448c28938512f0a240816c21af605b086d90862c5abd3a3050207909a2c8612302102418c272858918102040f21347ae5dc081e4268f7384ed8c08164218b7c84f7c84d164081e4268f607909ef909a2cce13bce131469c222cd7847d784549fd09d3cb978952f115408102047099a1469e040b613d1b7c24eb6a5e22a5f02040806c20a2468c8102d84f46d90862dba12fa9788a965cfc4a9f88aaf7e24efc4810206709db16702001081208e133428d3c0810207309db172f604036105136c27a36f849d6d4fc454bec7e23e64480f8b102c07cb882cd841448d190204081cc276c5cbd8100d84144db09e8db210c5b7425f53f1152c3f02040818c26685891810201b086091aac22216a562548c48103184e59c0c6139c613342c48d42c48100084090403612d3610c1235584442aa8101584442c080ac22216040819c276c59c0800420482384cd0a34f0204081cc276c5cbd8100d84242db09e8dbe1275b74254be040561110b020182c40a460408102040c613342c488b130158444d842428d190204081cc276c5cbd8100d84242db09e8db210c5b7425f74254b17847cac0a9388aa040be1275b5271152f8102c84316dd097d49c454b20548c4550205f093ada9188a97c08164218b6e84bea4622a590205d0952f817425f74254b204081cc276f5540817c24eb6e84a97c08164218b6e84bee84a96398102040a8088a97a7470851230a24e14481742595051152f4e8c1408174254b21848c0840906309ca16246040819c276c5540817c24eb6e84a97c08164218b6e84bee84a96408174254be05d097dd0952cce13bce131469c222cd7847d784549fd09e7d09d2e5a1125a106
  have hit : verify 39 4611686018431582209 4611686018439970817 9086844078190901861 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_31s14 {v : Nat → Bool} {b : Nat} (g : Valid 4611686018431582209 v b) (f : Fits v 4611756387175759873 9086844078182513253) : False := by
  let c := 0x5c044a8088aaf0224e0448c089081120408030110312730200c0440c4b184e48b1430206709db1819c2779c2624e384859a34f68113d0224081020670919366ee040c612123cc276c5cbd8100c0220c1300c0220c361090b6c27a36f849d6d404454bec022180443408848110b0220b12281115022408101384cc9138103184859a3089b12254d842428d1968113d0224081020670919366ee040c612123cc276c5cbd8100b0220b1302040808c226c4895361090b6c27a36c84316dd097d404454b2e82255044557c112782247044810207b0447ae5dc0818c27247384ed8c0809c2224b384ef384c49b3469ed8227b04481020408e0888c9b3770206309991e613b62e5ec0806c2182601b0861b08485b613d1b7c24eb6a8222a5f641120322406c480989017105898058902b12040818c272cd8c0809c26649184c49912a6c2121468cb6089ec11204081033848c9b3770206309991e613b62e5ec081017105898102040461312644a9b08485b613d1b64218b6e84bea8222a5974312a8622abe1893c3113c0810204081013844491366edcbd8100d84242db09e8d9e1889d6d50c454bec86242644810212e20b13020408101384cc9132254d842428d190204081020404e111244d9bb72f6040361090b6c27a36c84316dd097d50c454b2e8e25d3c44f020408102040361090a356bd72ee0404e111259c2764e3849d9d51c4aa7889f3aa277544e6a89ed512daa240806c2182601b0861b084851ab5eb977020408102a1a2061a14a9180b420c9c2224b384ec9c7093b3557c71204081dc711db97b0201b08485b613d1ab604081edf11eb9770202708892ce13b270206709d938103384ec9c0810138444913810121a2120d9c226edcbd8102040361090ae5dc0809c2224b384ec9db09e8d5ace04081020404c6884c8950a3434081020408100d843048d0a548935a106257c25b1c2669ee84a97c0b27889e040ce13b271c24ece04e6444f0206709d938e127670201b08485810272e20b13020408101684189132254d84242a78102040806c21215eb9770202708892ce13b271c24ecc68c81023849d9c0811c24ece0405a1062503b9e227819c2271c24ecddb97b02040361090a9e040ce13b271c24eced84f46d90862dba12fba12a588e04080b420c49cc080b420c4b184e59e35448150d10340a93884d684189398150d10340819c2764d6841896309cb3550206309cb3810202d08312730202d08312c6139669e040818c266e5ec0818c272ced84f46df093adba12a5f0206309cb38103184e59c08100d84242b98100d84242e309cb31a32040818c266e5ec0818c272ced84f46d90862dba12fba12a590202d083128150d10340808c22a4d6841892a810202d083124f0205b09e8dbe1275b74254be0408100d842428d190205b09e8db210c5b7425f74254b3184e7184cc8c3091b1428160a240810206709d93668e040818c242e48c081727109a3818c2738c242459b1817191065c4c4b8b882c4dc2c4b958972312e4e2408102040361095af5cbb8100d84304e709da3664e040c61217303184e7184859a3089b1225428d81020408150b102b32a4c8c0aa188860408102daa22d7ae5dc08102a162052a47384ec9b34702040aa7889d1a181020553c44e8d0c0808c2265718485c918102a862217303384eea4e213470202308a93c6139c612122cd8d46c4a8c8832a262545c41626a16254ac4a9189527133aa277544e6a89ed51201b0861b084ad7ae5dc0806c218b601b0969b08609ce13b46cc9c08102a9e22746860403610c138c242e60403610c138c2738c242cd1844d8912a146aa810204081020403610c12cc9912a146c0810318485c91810318485cc0c6139c612122cd8c081020408102040f6788f5cbb664c8950a36040813c3110b9670204f0c442e606309ccf0c442cc8b181020408100d84304912a146c08102040853884c8950a3604081cc27aedcc0808c22657184e48b1430206709d93819c2779c226c6384859a34f02040818c242459b18102040c612122c59c081020670919366ee040c612123cc276c5cbd8100d84304c03610c361090b6c27a36f849d6dd0952f8102040ce13b26cd1c0810318485c918102c4e2134703184e7184848b36302040819c2764d9a38102063090b92302026644268e06309ce30909166c60408103184848b36302040818c242459b18102040ce13b26cd1c0810318485c91810132e2134703184e7184848b3622c4c08102067089a366c6040810154e213628d9c0810206709da3664e040c6121668c226c4895361090a3464081020630909166c604081033844d8a36702040819c2268d9bb8103184848f309db172f60408102040c612122cd88b1302040808c226c4895361090b6c27a36c84316dd097dd0952c0d02040819c2768d9b18102e2e20b1370b12e5625c8c4810318485cc0c6139c612166c48950a360408102040b6a88b5eb976cd1c08103184848b98102063088b97702047093a1ce13b46cd8c0a8c8832a262545c41626a16254ac4a918902040aa7889d1a18100d84304e3090b98100d84304e309ce3090b36244a851aaa040810318445cb36302040813c31109172c6040810318445cb1430206709db18e121668d3c0810207309db172f6040361090b6c27a36f849d6dd0952f8102040ce13b46cd8c0810206709da366c60408102040ce13b46cd88b13020408103184859b12254d842428d190204081cc276c5cbd8100d84242db09e8db210c5b7425f74254b12844c2841890109002fa13cfa13a
  have hit : verify 39 4611686018431582209 4611756387175759873 9086844078182513253 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_31s16 {v : Nat → Bool} {b : Nat} (g : Valid 4611686018431582209 v b) (f : Fits v 5764607523038429185 9086773709438335589) : False := by
  let c := 0x1e0113402234f4089c8113b0224081021022214e8e0404e111259c2464d9bb8103184859c0c6133c612123cc276c5cda044bc08938112040810200c0440c488b14302067098938e121668d3af8100c0220c1300c0220c361090b6c25e37d84e56e804468f6c022180443408848110b0220b12281115022408101384cc9138103184859a3089b12254d842428d1968112f0224e0448102040c613922c50c0819c2624e384859a34ebe0402c0882c4c08102023089b12254d84242db0978db210c5be427ba0111a2cf2089a4111a7b044e6089dc112040817c1117a7470202708892ce12326cddc081016841893381016841896309991e613b62e6d8225f0449e0891c112040ce13b6303384ef384c49b3469d7c0806c2182601b0861b08485b612f1bec272b74822347b641120322406c480989017105898058902b12040818c272cd8c0809c26649184c49912a6c2121468cb60897c1127822470448103384ed8c0ce13bce13126cd1a75f020405c416260408101184c49912a6c21216d84bc6d90862df213dd2088d16790c4d2188d3d862730c4ee1899c31204081020423440c342952301684193844491366edcc0813c3113af8100d84242db0978df61395ba4311a3db21890991204084b882c4c081020404e133244c895361090a34640813c3113af8100d84242db0978db210c5be427ba4311a2cf2389a4711a4081dc711db98102d84bc6fb09cadd2388d1ef93c4d2788d204e3440d020408102040361095a34295224d684189693c468f6f5a25e3440d7a512f4e25e8c4bd58978b1205e6441902f2e20b3610c1234295224d684189796c4d2d88d20403610c1300d8430d84242c0d0c88320685c4166c21826040810202d083122644a9b0861b0848568360405a10625ec273e42696c21af56af4f034ce23481039ce2395ba6711a3d81de911a408102d84bc6adef488d1ef9cc4e7488d2040486884837b096f909a3d72ee0263440d0111a20680a8d10340185881a040361095b020183441826018344186c212b430d0a548c081e4268f5684193844496709d938e127670205f6445e9e040ce13b271c24ece040bcc88bd3c0819c2764e3849d9c0806c21216040361090b0205e5c41626040810202d083122644a9b084855e9e0408100d84242b9770202708892ce13b271c24ecc68c81023849d9c08103384ec9b3810168418947099a75f02040361090a9e040ce13b271c24eced84bc6d90862df213df2134588e0623440d0314e2135a10625039d2234f3b89de911a3b81ec25be4269cc276f5cc081a2d11a3d81a0d11a408102d84bc6add0688d1e8681da511dc081e4268f7384ec9ad08312c6139670206309cb38103184e59c0810201b0848576e6040361090b8c272cc68c8102040c6139669d7c0818c272ced84bc6d90862df213df21345902023089958098d109c0810201b084ad1a151844ca868102040806c212b46852b0207909a3d4611526b420c4a0408100d842428d190205b0978db210c5be427be4268b3184e7184cc8c3091b1428160a240810206709d93668e040808c226548c0819c2268e06309ce30909166c607864419e1313c2e20b13e0b13c562788c4f138902079cc472ee0403610c139c2768d9938100d84304c0c6139c6121668c226c48950a3604081020682c40acca93230348622181039d22397702040d058814a91ce13b26cd1c08102040d2d88b57a746860689c42703416205461132a46040c61217303384ef3844d1c0808c22a4f184e7184848b363a1b1343220cd0989a1710589d0589a2b134462689c4d3389de9139d22397702047090a7806c25a6c21827384ed1b3270206309ca1806c25a6c218260403610c138c2738c242cd1844d8912a146b481020408100d84304912a146c08103184848b18103384ec9c0ce13bce113628d9c0810204081020403610c128d993225428d810204081da7109912a146c081020408100d843048d0a548938102384853e7089a366ee040c61216703184cf184848f309db17302040819c226c51b38102040c612122c59c0810204f0c442cd8918102040808c226548b14302067098938e121668d3af8100d84304c03610c361090b6c25e37d84e56f909a3d8102040ce13b26cd1c081011844ca918102c4e2134703184e7184848b36302040819c2764d9a38102023089952302026644268e06309ce30909166c60408103184848b36302040818c242459b18102040ce13b26cd1c08103184e5091810132e2134703184e7184848b3622c4c08102067089a366c6040810154e213628d9c0810206709da3664e040c6121668c226c4895361090a3464081020630909166c60408103184848b36302040813c3110b322c60408103184e48b14302067089b18e121668d3af81020408103184848b3622c4c08102023089b12254d84242db0978db210c5be427be4268b0340810206709da366c6040f0b882c4f82c4f1589e23120403610c1303184e7184859b1225428d8102040d2d88b57a74702040d058814a918102063088b97702047093a1ce13b46cd8c0d0c88334262685c41627416268ac4d11890206309ca1806c25a6c218260403610c138c2738c242cd8912a146b481020408102063090b36244a851b020408102384853a366ee040c612123cc276c5cc081020408e121668d3af8100d84242db0978df61395be4268f60408103384ed1b36302040819c2768d9b181020408103384ed1b3622c4c08102040c612166c4895361090a3464081020408e121668d3af8100d84242db0978db210c5be427be4268b12844c2841890109002fa13a
  have hit : verify 39 4611686018431582209 5764607523038429185 9086773709438335589 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_31s17 {v : Nat → Bool} {b : Nat} (g : Valid 4611686018431582209 v b) (f : Fits v 4611686018431582209 7933852204831488613) : False := by
  let c := 0x1f0113e8227d0c4fa389f4f13ebe27cb44f86881be4a27c9c4f9189f2b13e162052a449ad083128100d84304c03610c361090b6c27b6c258356af4ff6713eee27dcc4fbd8903ebe22f81f191065b097ac8100d84242db097db0960d5af5cbbf9389f2313e5627c2c4f9689f0d1030d0a548c0810201b084855a35684193844496709d938e127668fec627cb44f86881be4a27c9c426b420c49cfcb44f86881be4a240810201b084855a37384ec9ad08312c613967f2d13e1a206f928902040806c20a2568d4611526b420c4b184e7184cc8c3091b1428160a2408102040f858815995264604081f4f113bd5ff5913e3220c58b7e8e27d0c443f6713eee27dcc4fbd8903e862218102d84b17c7090a75af5cbbf9389f2313e5627c2c40a548e709d93668fec627d0c4fa389f4f13ebe27d8c48103e3220c5903984eed84b1eb95abd3a343f6313e8627d1c4fa789f5f1207c9c42703e16205461132ab57a7468607c9c42703e16205461132b8c242e48c0fa18886040ce113778c242e60408e127439c2779c2268e040f858814ac0ce12346115278c2738c242459b1f8d89f1313e2e20b13f0b13e5627c8c4f9389f6713eee27dcc4fbd88f5cbb8103eb222c1903e2e20b3610c139c2768d9938102040faf88bd3a3430201b08609c6121730201b08609c6139c6121668c226c48950bf1b13e3224081020630909166c6d84f6d84bd60cf8989f171059b08609f8589f2b13e4627c9c48102040b612c7ae5dc0811c2429f384ed1b32702063090b9818c2738c242cd1844d8912a6c2186c2121568d0d02040f8c883162d81f43110fd3c4faf89020408102384859bb72f607c644196c27ab16af4e8e04081f0b1029523020408102040b612c7ab57a74686040f858814ae30909173f6713eee240c6121c611172ee040810206309c915abd3c0c61118e127439c2768d9b1f8d89f1313e2e20b13f0b13e5627c8c48102040faf88bd3a3430201b08609c6121730201b08609c6139c612166c48950bf1b13e32240b613db612f5833e2627c5c4166c21827e1627cac4f918902063090b9818c2738c242cd8912a6c2186c2121568d4a1130a10624042400ba0225404455d811390227a0448030110340810200a0440a548931808818940806c21216d84bed84b06ad7b881121022460449c089781120403008831640806c21216d84b06ad5e9d1a18030110340808c22a4c602206258c24247984f58b9cc089021022218102040806c212b46852b0811109163021022218102040b612c1ab57c2044429f384c51c0810204018088186852a4600c0440c9c2224b384c73848c9f709cb3a8088a9df5044aa088abb82240b44806881a04a2409c48118902b12016273044f608900d8430d84256bd1a14ac0810201b082895a37984f51845589126b420c49ce7044c6089023120562402c48100d84304c03610c361095a3429522c638224f044be0890205b09eac816c27b6c258356af4f9c2628e04081020403440c3429523016841938444967098e709193ee139675411153bea18954311542b44846881a14a2429c4851890ab121162770c4e6189ec31201b0861b084ad7ae46852a460408100d84242ad1bdc2729c222cc9ad08312aa188a9dc6b448c6881a34a2469c48d1891ab12316240816471160c811971059b086098102a8e22a766c2186c212b46852a449ad083129d68938d1034e9449d3893a31275624e2c48102c9e22c190272e20b3610c13020553c454ecd8430d842568d0a548935a106257ad12f1a206bd2897a712f4625eac4bc58979b12f3225f6445832f2625e5c4166c218246852a449ad083128102040a9688a9db97b0163220cb613d5968d13d1a272344810131a2132350d1153b72f6c1a218344196c27ab0340810205494454edcbd809191065b09eac8102040a9388a9db97b0133220cb613d5902040815231153b72f6022644196c27ab20408102a5622a76e5ec054c8832d84f565a2c4f4589c8b120122c41350b1153b72f6c162182c4196c27ab0295224d684189408100c1a20624320408058d10312166c21826040810202d083122644a9b0861b08485b613db612c1ab57a7eb3899d5115749c4e9189d2b13a16274b44e8688186852a460408100d84242ad1ab420c9c2224aa4e2548c4a958950b12a5a2543440c342952302040a8c883162d8102a562150b0201b08609806c2186c2121568d5a1064e11124a89c08102040361090ab46928102040361090ab46a4344241bb84e7a84ab3844ddc7093b3478ad1311a206c52898a7109ad08312eb989cd51157bd44810168418940b612fb612c1ab7daa240a86881a0549c426b420c4a040361090b6c25f6c258356aa7b020408100d84242ad1a1a040810201b084855a349ad08312ea12ae613d76e7ace26754454b271131a2068102040361090ab46c08102a3220c58b6040a9588542c0806c2182601b0861b084855a3552d0831227020408100d84242ad1a4a0408100d84242ad1a90d10906ea12ace113778c272ce02c9c42702040806c212b4685461132a88d1131a2135468830b120403610c1300d8430d842568d0a8c226543248c45528890b120403610c1300d8430d842568d0a56040810201b082895a35dc0810201b082895a37a84ed52308a935a106258c2738c266461848d8a140b051204081d191062c5b03a86221ea789d5f12040eb988e5ec0e8c8832d84f562d5e9d1c08102040810205b0963d72b57a746860749c42702047093a1ce11346ce0749c42703a16205461132b0202308a93c6139c612166458f46c4e8989d1710589e8589d2b13a462749c4eb3890207564458320745c4166c218251b3270207564458320745c4166c218251844d8912a17a36274644816c27b6c25eb06744c4e8b882cd84304f42c4e9589020408102384853a3664e040c6133428c226c48953610c361090ab46c08102067544665499181020553c44ef57d9544a8c883162daa389543110d53c4bea896d513daa27354472f6caa254644196c27ab16af4e8f1aa2550c4aa38954f12faa263544e6a8902a16205b612c7ae56af4e8d0e7544a93884e0408102040b612c7ae56af4f03184e63849d0d49c4268d9d48c4a93884ea562542c40a8c22656040a858814ac0ce12346115278c2738c242cc8b1a8d8951312a2e20b1350b12a562548c4a93899d512a36254644b2a88b06544c4a8b882cd84304a3664ea36254644b2a88b06544c4a8b882cd84304a3089b122542d46c4a8c8902040818c242cc8b1b613db612f5832a262545c4166c21826a16254ac4a9189527133aa240aa18886040b2a88b17c7090a746cc9c0816551162f818c2738c266851844d8912a6c2186c2121568d5502040ecc883162d81da7109f6ac4ec58814a918103b2e20b13d8b13b5624081dd91160c81d971059b0860922542c08102d84bd60c81d971059b086098102040b612c5e44a9b0861b084855a36040e53884c8c081020729c42644a858100d84304c03610c361090ab46c081ea7109918103d2e20b13e8b13d5627a8c4f53884c8950a360408102040853884c8a1469d7c081013322132232d84bd640806c21216d84bed84b06ad7b02040806c2121568d8102040361090ab46c0810201b084855a36040813ab10a851b02040bd5885428d81020182c40a31640806c21216d84b06ad5e9d1a18102040806c20a2568d2702040806c212b4685461132b8c24247984f58b98102040361090ab46c0810201b084855a360408100d84144ad1b02040806c218246ad81020182c418b16c0806c2182601b0861b084ad1a14a9127020408100d84242ad1a86040810201b084ad1a14ae309091ce11363020408100d84242ad1a860408102d84b06ad5f1c2429f384c73844d1f709cb3ea12a761a0408102040b613d58b57a74702040811c24ecd1a1e9189d2b13a162052a458c081d1710589e8589d2b13a4624081d591160c81d171059b086096244a85810205b097ac1903a2e20b3610c13020408103184cd0b12254d8430d84242ad1b02040a8c883162d81543110d53c4bea890207354472f6054644196c27ab16af4e8e04081020408102d84b1ead5e9d1b967543120408102040b612c7ae56af4f03184e63849d9a34352312a562542c40a548b1a8d8951312a2e20b1350b12a562548c4a8d8951912caa22c1951312a2e20b3610c12c48950b51b12a32240b613db612f5832a262545c4166c21826a16254ac4a91890205954458be06309ce3099a16244a9b0861b084855a355408103b3220c58b604081020408103bbe22f4e8d0b122542c0806c2182601b0861b084855a360408100d84242ad1b0204081ea3108950a36040b612f5902d84bed84b06ad7b020408102040b612c1ab57a74686040810201b084ad1a14ae309091e613d62e60408100d84242ad1b020408100d84242ad1a86040810201b084ad1a14ae30909163020408100d84242ad1a860408102d84b06ad5f1c2429f384c51f709cb3ea12a76942261420c480848013a
  have hit : verify 39 4611686018431582209 4611686018431582209 7933852204831488613 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_31s15 {v : Nat → Bool} {b : Nat} (g : Valid 4611686018431582209 v b) (f : Fits v 4611686018431582209 9086773709438335589) : False := by
  by_cases a : v 60
  · apply Lit3_31s16 g
    change Fits v (4611686018431582209 ||| (1 <<< 60)) 9086773709438335589
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 60 = i) ▸ a
  · apply Lit3_31s17 g
    change Fits v 4611686018431582209 (9086773709438335589 &&& ((2^64-1) ^^^ (1 <<< 60)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 60 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_31s13 {v : Nat → Bool} {b : Nat} (g : Valid 4611686018431582209 v b) (f : Fits v 4611686018431582209 9086844078182513253) : False := by
  by_cases a : v 46
  · apply Lit3_31s14 g
    change Fits v (4611686018431582209 ||| (1 <<< 46)) 9086844078182513253
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 46 = i) ▸ a
  · apply Lit3_31s15 g
    change Fits v 4611686018431582209 (9086844078182513253 &&& ((2^64-1) ^^^ (1 <<< 46)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 46 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_31s11 {v : Nat → Bool} {b : Nat} (g : Valid 4611686018431582209 v b) (f : Fits v 4611686018431582209 9086844078190901861) : False := by
  by_cases a : v 23
  · apply Lit3_31s12 g
    change Fits v (4611686018431582209 ||| (1 <<< 23)) 9086844078190901861
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 23 = i) ▸ a
  · apply Lit3_31s13 g
    change Fits v 4611686018431582209 (9086844078190901861 &&& ((2^64-1) ^^^ (1 <<< 23)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 23 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_31s9 {v : Nat → Bool} {b : Nat} (g : Valid 4611686018431582209 v b) (f : Fits v 4611686018431582209 9086844078190967397) : False := by
  by_cases a : v 16
  · apply Lit3_31s10 g
    change Fits v (4611686018431582209 ||| (1 <<< 16)) 9086844078190967397
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 16 = i) ▸ a
  · apply Lit3_31s11 g
    change Fits v 4611686018431582209 (9086844078190967397 &&& ((2^64-1) ^^^ (1 <<< 16)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 16 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_31s7 {v : Nat → Bool} {b : Nat} (g : Valid 4611686018431582209 v b) (f : Fits v 4611686018431582209 9086844078190967653) : False := by
  by_cases a : v 8
  · apply Lit3_31s8 g
    change Fits v (4611686018431582209 ||| (1 <<< 8)) 9086844078190967653
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 8 = i) ▸ a
  · apply Lit3_31s9 g
    change Fits v 4611686018431582209 (9086844078190967653 &&& ((2^64-1) ^^^ (1 <<< 8)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 8 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_31s5 {v : Nat → Bool} {b : Nat} (g : Valid 4611686018431582209 v b) (f : Fits v 4611686018431582209 9086844078190967669) : False := by
  by_cases a : v 4
  · apply Lit3_31s6 g
    change Fits v (4611686018431582209 ||| (1 <<< 4)) 9086844078190967669
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 4 = i) ▸ a
  · apply Lit3_31s7 g
    change Fits v 4611686018431582209 (9086844078190967669 &&& ((2^64-1) ^^^ (1 <<< 4)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 4 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_31s3 {v : Nat → Bool} {b : Nat} (g : Valid 4611686018431582209 v b) (f : Fits v 4611686018431582209 9104858476700449653) : False := by
  by_cases a : v 54
  · apply Lit3_31s4 g
    change Fits v (4611686018431582209 ||| (1 <<< 54)) 9104858476700449653
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 54 = i) ▸ a
  · apply Lit3_31s5 g
    change Fits v 4611686018431582209 (9104858476700449653 &&& ((2^64-1) ^^^ (1 <<< 54)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 54 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_31 {v : Nat → Bool} {b : Nat} (g : Valid 4611686018431582209 v b) (f : Fits v 4611686018431582209 9104858477774191477) : False := by
  by_cases a : v 30
  · apply Lit3_31s2 g
    change Fits v (4611686018431582209 ||| (1 <<< 30)) 9104858477774191477
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 30 = i) ▸ a
  · apply Lit3_31s3 g
    change Fits v 4611686018431582209 (9104858477774191477 &&& ((2^64-1) ^^^ (1 <<< 30)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 30 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
end Cert26.L3
namespace Cert26.L3
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_32s2 {v : Nat → Bool} {b : Nat} (g : Valid 4611686155866341377 v b) (f : Fits v 4611686155866341633 8998600987154288437) : False := by
  let c := 0x7c444e8889d9111dba8040b102c081ac27adc8162056bf4274bbe2a274544eca88edd402858816040d613d6e50b102b5fa13a5df1713a2e2765c476ea0162c40b0206b09eb72c58815afd09d2ef8f89d1f13b3e23b7500f162058103584f5b9e2c40ad7e84e977cfc4e9f89dbf11dba80f8b102c099f8899f162056bf4274ba040961056b0204b082b581d8b102c080bc22cde58415abb75020405e1372c160405e1166f2c20ad7e84e974081020270891176ea0404e11223f4274b9784dd784589973e3c58a81f0b102c081ac27ade58415ac0e858816040d613d6f2c20ad7b962762c40b03dee23d810202f08b132fac27ade58415abb750289a226ba9894cd11329810258415add09351094acfa13a5c44214a2040ec888edd408c8888fe84e974081d9511dba81195111fd09d2e8103b2e23b750232e223fa13a5d020767c476ea0467c447f4274ba040edf88edd408df888fe84e9740810202f09b9676ea0405e1372df4274ba040fa13a5cbc26ebc22c4cb9f1e2c54081026862265cb288e2591c481f42753471132e588e040fa13a5d442590c246a48842944b09acb082a18040b102c081ac26ef48162056b00a162058103584dde942c40ad60162c40b0206b09bbd2c58815ac03c58816040d61377a78b102b580f8b102c081ac26ef5f162056b020405e1372c160405e1166f2c20ad60404e11222bc26ebc22c4cb9f1e2c540812c20ad60522c40b0206b09bbd961056aa607909ef908e51094ac2210a5101c2221c80e1510e4070b88720387c43901f7221c8101784dcb405e1375e116265cf8f162a040811b910e2c4702884b21848d49108528961359610543f4275f425cf20402058815ac08050b102b58100b162056b0201e2c40ad60407c58815ac08102027089114c4e06d0932f089b72e7c78b15020409858899b858103584f5bcb082b52210a510204081020405e1136e5cf8f162a040861235244214a2584d6584150c080b0b102a1810121620543020262c40a8604044588150c08044214a204b09ab22c40a84c91264a0402210a5102584d6584150ad08917da137da1262df4279f4275f425cda040fa13a5d03da223d8103e84e975b09ea9510207d09d2e8103e84e974081f4274ba040fa13a5d0202f09b9680bc26ebc22c4cb9f1e2c884a054081008842942981e42396c252f7e84ebe84b9e4080442502a06d09bed09316fa13cfa13afa12e6d020408102040fa13a6c5cf8f162a040fa13a6c44214a207d09b7908e590943c81f426d7424d6427964250bad84f6d84a564b09acb090cb082ad8103b2223b7502046444469be84e974081d9511dba810232a2234df4274ba040ecb88edd4081197111a6fa13a5d020767c476ea0408cf888d37d09d2e8103b7e23b7502046fc4469be84e9740810207d09d2e245a040fa13a5cbc22c4e04f091af08b2f089b72e7c78b150204f091b781027848dbc0ee3888e04f0934f091b776ea040a21295902784de7848d37d09d2e2210a510204644446de0408ca888dbc081197111b7810233e2236f01f7221c8101784589c05e1165e1136e5cf8f162a040813c246dd4c0f211ca21295844214a3e84ebe84b9e40810202d089172c8e06d08b4f091a681b422d3c24d3c246dfe84f3e84ebe84b9b4b09acb096cb090cb082a78100884294409613578588150c08101c3e20f162a0407058815a910852881008842944b09ab82c40a84e4080f8b102a18100f1620543020402c588150a88102584150910940a163e040812c20ad5bc0812c20a85784dc9bf087977a11c3f0202c2c40a8604048588150c08098b102a18101116205430201108528812c26ac8b102a13244992810088429440961359610542b42245de847de8470b4081008842941c8101f843cbbd08e1f810168448bbd08fbd08e169613596121961055b020402210a50720407e10f2ef42387e0405a1122ef423ef42385a584d6584b658486584153fd09e7d09d7d09b7d0971e81f0b102c0804c2322e58415ac0e85881604026119172c20ad7b962762c40b0201309499804c2524c2322e58415abb750201308c8b8100984a4cc026129261191616040261293300984a4984645cb082b5fa13a5d0207d09d2e8103b8e23b750201308c8bfa13a5c8e0430919308c93085a99613596105430201308c8b8100984a4cc0261292611916160408101784589976f03c8473584ddecb082b5810201308c8b4700984649842d4cb09acb082a1fa13afa12e7902040261191616040d613d6f2c20ad60402610b532c26b2c20a86040810201308599224c940812c20a8568448bed09bed09316fa13cfa13afa12e6d02040804c2322ddba8102d84f567d09d2e8102d84f567d09d7d0973c810368498b7d09e7d09d7d097368103e84b9b5b09edb0961308c93085a99613596121961055b0201308c8b8100984645c0804c252660130949308c8b76ea040804c2322d6409e1379e1234df4274ba040261293300984a4984645fd09d7d0973c81027848d3409e1269e1236ff4279f4275f425cda584d6584b658486584153c080f0b102a18101c162056b02584d5c162054272040804c2322c7c080bc26e4df843cbbd08e1f8102040804c21664893250204b082a15a1122ef423ef42385a0407a11c2d00984649842d4cb09acb090cb082ad8101e8470fc07a11f7a11c2d2c26b2c25b2c2432c20a9fe84f3e84ebe84dbe84b8f11094110850902120021100210402102
  have hit : verify 39 4611686155866341377 4611686155866341633 8998600987154288437 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_32s4 {v : Nat → Bool} {b : Nat} (g : Valid 4611686155866341377 v b) (f : Fits v 4611686155866406913 8998600987154288181) : False := by
  let c := 0x1f2113a4227684476ea0202c40b0204c8444cb10162056bf4274ba04684447020530940986123532c26a80b102a1fb089d6113bc223b7584b130162058184d1134081020402611916254a8ba126592c20ad7e84e97610c4c23888e0408102e849972c510201308c8ba6128130c246a6584d6584150b081f0b102c0809422c4e58415ac0e8588160404a116272c20ad7b962762c40b0204080bc23edcb96810202f08fb72e9422c4e58415abb750202508b1381020405e1373e5cb408101784dcf974a116261604081017847db972d020405e11f6e5d284589cb082b5fa13a5d0207d09d2e8103b8e23b750202508b13fa13a5c8e0408102e849972c510201308c8ba6128130c246a6584d6584150a10981281f0b102c0808c2324e58415ac0e85881604046119272c20ad7b962762c40b02040804c2522c499810202f08b372e8c2324e58415abb750202308c938102040261291624cc081016162163e5d184649858102040261291624cc0810178459b9746119272c20ad7e84e974081f4274ba040ee388edd40808c2324fe84e97238102040ba1265cb1440804c21666984a04c3091a99613596105428426084224460202c40b0206b09bbd4058815ac0810c246a6584d50162054384b1301620581020405e1133e5dbc0c1c8873584ddecb082b581847111c0814c250261848d4cb09acb082a1610202508b1381020405e1373e5cb408101784dcf974a11626160408101284589976f03c8473584ddecb082b5810202508b1347020530940986123532c26b2c20a85084c0940808c2324e0408100984a458933020405858858f974611926160408101184649976f03c8473584ddecb082b5810202308c9347020530940986123532c26b2c20a85084c1084488fd09d7d0973c8080b102c081ac27add0162056b02043091a99613540588150e12c4c05881607b8447b036845b584f5bcb082b581847111c0814c250261848d4cb09acb082a161020242c40ad604b09aa42c40a860404c58815ac0961354c588150c0997889a04cfc44d0263e2268100b84284c098a882a04096105425c2142530b1e7e06f09aed0932f08fb72e4e06d09bed0932d08ba50899642130250202308c938102040261291624cc081017847cb17461192616040808c2324dec0da116d613d6f2c20ad6040808c2324d1c0814c250261848d4cb09acb082a1421304211223f4279f4275f425cda04080e2110e3c7b020508445026d84f54e16c4f708903e84bb07221c78f6061444510201308c8ba6128136c27aa5840809422c4e0404a1162703e84bbc8471e3d810202508b13510201308c8ba6128136c27aa5084c0940808c2324e040461192703e84bbc8471e3d810202308c93510201308599a6128136c27aa5084c1084488c08102d84f54b081012844cb21098128102d84f54a10982108911fa13cfa13afa12e6d0207764476ea0404211223f4274dbea2275444ee888edd4080842604a0210982108911fa13a6ca207d09d7d09b7908e590943c81f4275f426d7424d6427964250bad84f6d84a564b09acb090cb082ad8103b4223b7502046844469be84e977d844eb089de111dba810204081009846458952a16409e1379e1234df4274b9840809422c4e0404a116270204080bc23edcb96810202f08fb72e9422c4ddba810204081009846458952a16409e1379e1234df4274b9084c0940808c2324e040461192702040804c2522c499810202f08b372e8c2324ddba810204081009842cc8952a16409e1379e1234df4274b9084c1084488c080e2110e2c81027848dbc0f213dc1c887163081020405e11f6e5cb4081017847db974a11626842604a0408100984a458933020405e1166e5d184649a10982108911fa13afa12e790204042111245b68e2408101084c089780842608422248b238101084488ed08b4f091a681bc22fb422d3c24d3c246dfe84f3e84ebe84b9b4b09acb096cb090cb082a781010162056b02584d5016205430203f087977108871e8458fc0c0588160407a11c2d2c20ad604086123532c26b2c20a860408100b842848b1f0204b082a17e10f2ef4238f422c7d840712887204048588150b8944387e0404c58815ac0961354c588150c071788720407858815aeee44812c242e0b102b538de03f087bd08e2f09b9f2e4e03d08fbd08e2d08ba50899642130250204046119261604046119272c20ad604086123532c26b2c20a860408100b842848b1f0202308c937e10f2ef4238f422c7d084c1084488c080f422c7e040b612c5301e8471e8458fb081020405e1373e5c9c05a1174a1132c842604a040b612c5301e8471e8458fa109821089119613596121961055b0203d08b1f8101e8470b407a11c7a1163ec20408101784dcf9727016845d2844cb21098128101184649c07a11c7a1163e842608422446584d6584b658486584153fd09e7d09d7d09b7d0971e021200210402102
  have hit : verify 39 4611686155866341377 4611686155866406913 8998600987154288181 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_32s6 {v : Nat → Bool} {b : Nat} (g : Valid 4611686155866341377 v b) (f : Fits v 4611686156940083201 8998600987154222645) : False := by
  let c := 0xf0111c0221c7c08878112014044150200a0440a84a0220a122c7c081005022056ade04014088150af09b937e10f2ee0110e1f580889011130222204464089020408612342a60401408815a930948b1264893250200a0440ad604b09a8a0440a8568448bbd08fb80443859e1223824438f8910f12240284882a040961354250910509163e040812c242d5bc0812c26a85784dc9bf087977048870fac24448488989111122322448102043091a1530204b090b5261291624c91264a04080bc226ddac0810c246a6584d50ad089177a11f7048870b40810201309499162604080e3310c9127020408102058e4458a0991526604081639116285302040809c2245c99126129322c49c81020402e10a122c7c080bc26e4df843cbbd08e1f810204081020130948b1264893250202f09b935a1122ef423ef42385a584d65848428480285102c080e0510e161428815ac0810c246a6584d450a2054302040810050a205422458f810050a20542fc21e5dc0a21c7a1163f00a162058101c2a21c2c50b102b581021848d4cb09a942c40a8601e5441f020142c40a84f2a20f2ee1510e3d08b1f8058b102c080e1710e162c58815ac080e1710e16961352c588150c03c5881604070f8870b1e2c40ad604070f8870b4b09a9e2c40a860409610542fc22ef4238f422c7c7c080f42385a040261293301e847dc1621c2c16040261293301e847de8470b4b082b58102040810202f08f96465c99133021848c984654cb09acb082a12e10f122c53c94471288720404858815ac09613548588150b8944387e0404c58815ac0961354c588150c08088b102b5812c26a88b102a181019162056b02584d5916205430204026129161604026129172c20ad60402610b532c26b2c20a844992301c5e21c8101e162056bbb91204b090b82c40ad4e3780fc21ef4238bc26e7d38444b938102584150bd08fbd08e2d08ba5089960a10a24042080a038044390203f087977008870fc080b42245de847dc0221c2cf0911c1221c8102040284882848b1f0202f09b937e10f2ee0910e1f81020408102013085a91264893250205b096295a1122ef423ee0910e16090205b0962980e0510e3d08b1f8102d84b14c070a8871e8458fc080e1710e168101c3e21c2d01e8471e8458f8f810204081017847cb172644cc0a612826119525c21e2458a8101c4a21c3f0204081009842d48932460405e1373e9c2225c9c07a11c5a1174a1132c14214480841014b09acb090cb082ad80e0110e4080fc21e5dc0221c3f0202d089177a11f7008870b3c24470488720408100a1220a122c7c080bc226ddf843cbb8244387e0408102040804c2522c499224c94080bc226dd68448bbd08fb8244385824080e0510e1680e0510e3d08b1f8101c2a21c2d01c2a21c7a1163f020385c4385a04070f8870b407a11c7a1163e3e040261293301e847de8470b1708789162a0407128870fc08102040261291624c918101784dcfa7088972701e84716845d2844cb050851202104052c26b2c25b2c2432c20a9e060f44610203c2c40ad6084c1440e44c1c88c20382c40b02051096297058815ac1098283902041098288102084c14408102084c140a8102084c141708509163e040812c20ad5bc08104260a1784dc9bf087977a11c3f02041098288102084c14408104260a204082130510204109828810204109828530204b082b5261291624c91264a040812c20ad5840812c20ad6084c142d089177a11f7a11c2d020410982881839118408144258a6084c141c81020402e10a122c7c080bc26e4df843cbbd08e1f81020408102013085a912648932502041098285a1122ef423ef42385a584d6584156c08104260a2060e446102051096298213050720408100b842848b1f0202f089b77e10f2ef42387e0408102040804c2522c499224c94080bc226dd68448bbd08fbd08e16961359612d961054f02584d6584b65849e58416184a61848e084c2084a10810820108120fa13cfa13afa136fa12e
  have hit : verify 39 4611686155866341377 4611686156940083201 8998600987154222645 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_32s8 {v : Nat → Bool} {b : Nat} (g : Valid 4611686155866341377 v b) (f : Fits v 4611686160161308673 8998600986080480821) : False := by
  let c := 0x7d044ea089dc111dba9608900b102c0f6088f604080bc22c4cbeb09eb78058815afd09d2efb089d6113bc223b7584b13016205d7089ee111eef84481017847cb405e11f5e116265f584f5bcb082b5fa13a5cc3e9627c2c40b03eb222c810201308c8b1344258a658415af52c4e8588160756445902040261191626884b14cb082b5ee589d8b102f7444eec88b3ba624081020404e1122e4c8998100b842879308c8b1344258a658415abb757511289a226ba9894cd1134081020404e1122e4c899810258415a9308c8b98989333126462408132d10b12810258415aa7089172644cc098588160402e10a1f2c20ad4984645a612a6040810202708911265c2c081ac27ade58415add09351094acfa13a5d04260a25822402c40b0204080bc22c4cbb78103910e6b09bbd8058815ae12c4c0588175c226f84481017847cb405e11f5e116265dbc0c2c88b307221cd61377b2c20ad5840a058816040d61377b2c20ad60522c40b0206b09bbd961056b020122c40ad60406458815ac08088b102b581020405858815a96250204b082b54e1122e4c89981020142c4143c2c081ac26ef658415a9308c8b12a6040961056be427be423944252b2084c147d09d7d0973c8100b102c081ac27ade0162056b84b1301620581ee111ec0c26889b584f5bcb082b56102051096298160b11640810098464589a212c5216040f668899ec0da126d613d6f2c20ad6084c14408104260a2040821305102041098288102084c14408104260a20408104260a14c0805c2143c984a45893244992810202f08f93610202f08f938213050b42245f684df68498b7d09e7d09d7d097368102d7221c7903bb623bfa13c7502d9a226fa13cfa13a5df7b13dea27bdc476ebdba27b3444df4274ba0408213051f4275f425de4238f1ed30448102040809c2245c99133020170850f2611916270a62604c4c198982312040c16885894080bc22c7d38448b932266060544150204080bc22c4cb9f2e10a1e4c2322c4b08103e84f1d40fa13cfa13a5d4c21304260a2d84f54c0810368499bbd8102084c145b09ea9810168448bed09bed09316fa13cfa13afa12e6d641130b223081020408101384488932eedd4081b424c5be84e9b410982881f4275f426de423964250f207d09d7d09b5d0935909e590942eb613db6129592c26b2c20ab7e82275044ee088edd40b2088b204f09bc7044469be84e977d844eb089de111dbac2e8985911640ba12c9e1379e1234df4274b9840fac88b2040804c2322c4d10962981d5911640810098464589a212c53dd113bb222cee98902040810138448b9322660402e10a1e4c2322c4d10962976ea040810098464589530204f091b7a21295902e84b2784de7848d37d09d2e82130510207221c813411134704446de0611c44783910e408101784589979e1269e1236ec20409e1236f0204f091b78102040809c2245c99133020170850f2611916254c0f213df211ca21295904260a3e84ebe84b9e40810168448b96da389020408102040261291624c91264a0408213050b42245cb238102084c146d08b4f091a681bc22fb422d3c24d3c246dfe84f3e84ebe84b9b4b09acb096cb082a78103e84e9740fa13afa12e7903e84f3e84ebe84b9b4b09acb096cb093cb082c3094c3091c109841094210210402102
  have hit : verify 39 4611686155866341377 4611686160161308673 8998600986080480821 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_32s9 {v : Nat → Bool} {b : Nat} (g : Valid 4611686155866341377 v b) (f : Fits v 4611686155866341377 8998600981785513525) : False := by
  let c := 0x1f0113a0227604476ea50220a0440b70112602226b00894011290224081020404e1122e4c8998100a0220a1e4c2322c4a9513011132c1408815afd09d2e84089181111d2044a00896011207d09d4c0444cb96288102040809c2245c991330207d09d2e26119174c250261848d4cb09a8a0440a8651227c244e8489d8911dbab848930911358244a048948910912232244444890202c2442c4a0405848859ba7089172644cc0284882a04081017844db973e5091050f2611916254a8984889967d09d2e6b08912312223a448940912c12240810202708911265fe84ea6122265cb14122446448888912040584885894081f4274b938448b932266040ec488edd40805091050ffa13a5c4c2322e984a04c3091a996135430207c544142e0408102040f96885891322a4cc0f8a882a07cfc43e5c2143c5898103ede2373ff2d13e4a2122df2713e4a2405e1375e11f2c4be4627ccc4810207d64458a14c0805c2143c984a4589329c224449978103a2a20a17020408102074b442c4899152660745441503a7e21f2e10a1e2c4c081d6f11b9fe9689d2510916e9389d251202f09baf08f9625d2313a662408103ab222c50a60402e10a1e4c2522c4994e112224cbc08103b662192647b2e276544142fb262764c4ed989da313b4e276944ed6885891322a4cf65c4eca882bb3e276fc43e5c2143c589ed789daf13bde2373fdad13b4a2122dda713b4a240810201308ca91625784dd7847cb12ed189db313b262774c4ee889dd9116285303b2a20a810178458f970850f261291624ca708911265ddba81020402e10a1e2c4c08172510916810202f08f962502040804c2522c4994e112224cbc0813151050b8102040810265a216244c8a9330262a20a8133f10f970850f1626040de688dcfccb449928848b4c9c49928901784dd7847cb129918933312040a2688a14c0805c2143c984a4589329c224449974d02040805c2143c5898102c4a2122d020405e11f2c4a0408100984a4589329c2244499781020408102050b442c4899132245c08142510916810202f08f9625020408100b842878b1265384488932f02052544142e040a528848b4081017847cb12814b310ca708911265e0408101126211244cbc081020405e11f2c4899781020248c42458bc0810163e20f2c4a0405e1163e9c2245c9913302040810112a211244cb8a81020405e116265cf970850f2611916254a8ba12659f4274ba584d658484284f8289d0513b0a23b752851050a205813051134081020402611916254a8982889960a1440ad7e84e97421448c2888e040810260a2265cb144081f4274ba984a04c3091a99613514288150fc544e8a89d9511dba94a8850b102c098a889a0408102040810202c5442cdcb9322644a9513151132c2858815afd09d2e84a89195111c081d9511dba8102984a04fd09d2e86123532c26a50b102a1f8b89d1713b2e23b7500b16205810262e2265858b102b5fa13a5d020765c476ea0408612353f4274ba584d4b1620543f1f13a3e2767c476ea01e2c40b0204c7c44cb0f162056bf4274ba040ecf88edd40810c246a7e84e974b09a9e2c40a87e7e274fc4edf88edd407c5881604099f889963e2c40ad7e84e974081dbf11dba81021848d4fd09d2e961357c588150c0f8588160405e1136f2c20ad60742c40b0202f089b7961056bdcb13b1620581ef711ec05e1165e1136f2c20ad5dba8101784589c08130b1132c80bc26eb0b10b130b020405e11626f602f08b2f089b7961056bf4274ba0405e116270202f08b1381021848d4c05e1375e11626edd40810c246a602f09baf08b13fa13a5d2c26b2c20a84b9f1f03e162058100984a4ccb082b581d0b102c0804c2526658415af72c4ec5881604081dd9116285302040810178459b972644984a4ccb082b576ea0402612933020408130b1132c50a6040810204c2c44cb0b93224c252642c0810205d0932c50a6040810202f08b372e4c89309499961056bf4274ba0464c44702366223811a3111c08d3888e040fa13a5d020771c476ea0409a3889967d09d2e465c9913302984a21848c984654cb09acb082a12e10f122c57c944e9289da511dba8090b102c0813251132c4858815afd09d2e811a5111c0814c250261848d4cb09aa42c40a87e5a274b44ed688edd405858816040996889962c2c40ad7e84e97408d6888e040a6128130c246a6584d56162054303e1620581017847dbcb082b581d0b102c080bc23ede58415af72c4ec58816040810207bdc47a2458f3f03584f57847dbcb082b576ea0405e1373f037162378102040804c2526448b1ebc26e7c2c081020408100984a4cbd122c79f81ac27abc23ede58415afd09d2e8103e84e974081dc711dba8101784dcffd09d2e4702040817424cb96288103e84e97530940986123532c26b2c20a84b968103b4e23b75020262c40ad7e84e9740810c246a6584d531620543020768c476ea0404458815afd09d2e81021848d4cb09aa22c40a86040ed988edd4080c8b102b5fa13a5d0207d09d2e9613564588150c0812c20ad6040961056b03b162058100984a45cb082b576ea040804c2522c2c0804c2522e58415afd09d2e81020408df888cf8f17021848c9842d4cb09acb082a112648c0812c20ad6040961056b03b1620581017847dbcb082b576ea04080bc26e7c2c080bc23ede58415afd09d2e810207d09d2e47020530940986123532c26b2c20a8538444ba508b130a10a24042080a50220a0440ba811370224080bc23e5a02f08faf08b132ede0790963804439ac26ef45022056b08112302223810203804438b1440804c2322e984a04c3091a99613514088150ca244d4489b89120408102014244142458f3f012122125e11f2d0202424424457847d784589976f02040805091050f1627c84b1c1221cd61377ad61122462444748912812240f213d70488716288102040809c2245c9913302014244143c984645d30940986123532c26a860408101384488932f02040805c2143c5898103d4a2122d020405e11f2c4a0408100984a4589329c224449977b02040805c2143c5898101c4a2122d020405e11f2c4a0408100984a4589329c22444997f213d3902040809c2244499781020404e112224cbc0810202708911265e0408102027089172644cc0805c2143c9846458952a3c84f7c847164b09acb09085092851050a205810204058288589976f01c0a21cd61377a285102b581185111c0814c250261848d4cb09a8a1440a8652a2142c40b0204080b1510b132ede03854439ac26ef4a162056b0232a2238102984a04c3091a99613528588150c02c58816040d61377a58b102b581021848d4cb09a962c40a8601e2c40b0206b09bbd3c58815ac0810c246a6584d4f162054301f162058103584ddebe2c40ad604086123532c26af8b102a18101784589c080e0b10e2c80bc26eb0b10b130b0207908e3d80bc22cbc226de58415ac0810c246a602f09baf08b139613596105425cf8f8100984a4cc081020382c438b1429810204080e0b10e2c2e4c893094990b0204080bc22c4cbb781e4239ac26ef658415ac08102040810237221c588cb9322660430919308ca99613596105425c21e2458a8090b102c081ac26ef52162056b02043091a99613548588150c05858816040d61377ab0b102b581021848d4cb09aac2c40a860405e1373f037162378102040804c2526448b1ebc26e7c2c0810204081e4238f448b1e7e06b09eaf08fb7961056b020405e1373e8e040a6128130c246a6584d6584150972d020262c40ad604b09aa62c40a860404458815ac09613544588150c080c8b102b5812c26ac8b102a181020130948b0b0206b09bbd961056b02013085a996135961054224c91810202f09b9f0b0202f08fb7961056b02043091a99613596105429c2225d28458985085120210405f4275f425cf250220a0440b03d0223d813011136b09eb71408815ac08c0888e040a6128130c246a6584d450220542b011120222604444088c8112040810c246854c0805011050f261291624c91264a0405e11f2702584d450220542b42245f684de6022262d2891351227a2447b037845e612226d613d6ed6112246244470205824458a204026119174c250261848d4cb09aa1584889091131222224464489020408612342a604028488287930948b1264893250207a2447ad604086123532c26a8568448bed09bcc2444c5a0408100b842878b1302040999886489381020408102c9a22c504c8a9330262a20a8102040809c224449973e5c2143c5894d02040805c2143c5898102040805c2142458f3f02027089115e11f265f68499bc081020408100984a4589324499281017847c9ad08917da137da1262d2c26b2c2421424a144142881607a1447b036845b584f5b8a1440ad604614447020530940986123532c26a285102a194a8850b102c0f4a88f606d08b6b09eb72858815ac08ca888e040a6128130c246a6584d4a162054300b162058103584f5b962c40ad604098b8898b4b09a962c40a8601e2c40b0206b09eb73c58815ac08131f11316961353c588150c07c58816040d613d6ef8b102b581021848d4cb09abe2c40a8604cbc44d0264e226813231136ccc49998898c91270204b082a1da1265e1132d03784d768499784597844db973e3e0409a58898b40804c2526606d09bcc2c44c582c0810368498b3d81b422dac27ade58415ac0810204081017847cb232e4c899810c2464c232a6584d65841509708789162a0242c40b0206b09eb74858815ac0810c246a6584d521620543020262c40ad604b09aa62c40a860404458815ac09613544588150c080c8b102b5812c26ac8b102a181020130948b0b0206b09eb7961056b02013085a996135961054224c918132f1134099f889a04c7c44d0262e2268102584150c0804c232a604b09acb082a14c2458f3f03784d7684997847dba708897270204b082a1da137da1265a1174a1132c14214480841017d09e7d09d7d09736b4089e811207d09d7d0973804438f1ed2044a0088a20408102027089172644cc0805011050f261191740111409b613d5368913d12240810202708911265fe84ebe84b9c1221c78f691225024450489119122222448101612216250202c2442c7d38448b932266014244150204080bc22c4cb9f284882879308c8ba0488a04db09ea90968513d0a240fa12e7028871e3d8140511440804c2322e80a228136c27aa6d2a27a54481f425ce1510e3c7b0282a2288102040810162a2163e5c9913341511409b613d530205b09ea981f4275f425cf2040b613d5303e84ebe84b9e40816c27aa607d09d7d0973c8102d84f54c05e1375e116270205b094bdfa13afa12e785cf8f81020384c438f1ec08101c6621c78f604080e2310e3c7b020407138871e3d8103e84e974081f4274ba07d0977908e3c7a5c9913302d84f6984a09846549708789162a04080e2510e3c7b020509445026d84f54c08101c5a21c78f6040a1688a04db09ea98101784dcfc080bc26e7e07d0977908e3c7b020405e1373ea204026119174c25026d84f54972d0205b09ea98102d84f54c081f425cf204081020407dc8871e3d3e3c5c0a61282610b5224c91810207908e3c7b0205309409b613d529c2225d284589850851202104050205b09ea981b426f3011131681e8911ec08140911409b613d530202d08917da1379848898b048102d84f54c0816c27aa6040810202f089962e7c7c0804c232a4b843c48b15020404e1112e4e02d08ba5089960a10a24042080be84f3e84ebe84b9b7d644eac89dd911dba81609102408014214480841017d09d36fa889d5113ba223b754011281220481020402e10f122c5408094226582842890108202fa13a6ca20400210405f4275f426de423964250f20400210405f4275f426d7424d6427964250bad84f6d84a564b09acb090cb082adf8089d0113b0223b7570112c02250044a408902040810138448b932266040280882879308c8b12a542c81742593c26f181111a6fa13a5df0913a1227624476eae12258244a048948910912232244444890202c2442c4a0405848859ba7089172644cc0284882a04081017844db973e5091050f2611916254a85902040805091050f1626e84b2784de3122234df4274b827c144e8289d8511dba810204081009846458952a16409e1378c2888d37d09d2ef8a89d1513b2a23b75020408102040810202c5442cdcb9322644a950b204f09bc6544469be84e974081d9711dba810232e2234df4274ba040ecf88edd408119f111a6fa13a5d02076fc476ea0408df888d37d09d2e81020405e11626edd40813c2469be84e97409e1235e1165e1136e5cf8f8100984a4cc0804c2526604081dd9116285302040810178459b972644984a4cbb7502040804c232a542c813c26f3c2469be84e971708789162a040ed288edd40811a5111a6fa13a5d02076b4476ea0408d6888d37d09d2e8103e84e974081f4274ba040fa13a5d0207d09d2e81020402612932edd40813c2469be84e9709163cfc09e1269e1235e11f6e5cb4081f4274ba040fa13a5d0207d09d2e81020402612916edd40813c2469be84e970932460408102040fa13a5c2458f3f027848d7847dba7088974a11626142144808410140700887204c0444d181111b78102040804c2322c4a951e427ae0110e2c81e8911eb824439020405e116265e6122268c4888dbd8244a0489489120408102027089172644cc0805091050f2611916254a8f213d7048871604810230a2236f03c84f5c0a21c590204654446de07909eb854438b204070b887164080e1f10e2c8101f7221c590202f08b1380bc22cbc226dcb9f1f0204081e4238b1429810204080bc22cdcb93224c25264b843c48b150203894438b204071688716408102040804c2526448b1e7e04f091af08fb72e5a04081020130948b12648c080bc23edd38444ba508b130a10a24042080be84ebe84b9e6d3c4813891024080142144808410116da389181123122048102040805c21e24b8b15012844c28428901082022c8e0408102014244143c58909020050890a0210405b422d3c2469a0400210405bc22fb422d3c24d3c246dfe84f3e84ebe84b9b4b09acb096cb090cb082a7
  have hit : verify 39 4611686155866341377 4611686155866341377 8998600981785513525 c = 1 := by unfold c; decide +kernel
  exact Nat.zero_ne_one ((impossible g _ _ _ _ f).symm.trans hit)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_32s7 {v : Nat → Bool} {b : Nat} (g : Valid 4611686155866341377 v b) (f : Fits v 4611686155866341377 8998600986080480821) : False := by
  by_cases a : v 32
  · apply Lit3_32s8 g
    change Fits v (4611686155866341377 ||| (1 <<< 32)) 8998600986080480821
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 32 = i) ▸ a
  · apply Lit3_32s9 g
    change Fits v 4611686155866341377 (8998600986080480821 &&& ((2^64-1) ^^^ (1 <<< 32)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 32 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_32s5 {v : Nat → Bool} {b : Nat} (g : Valid 4611686155866341377 v b) (f : Fits v 4611686155866341377 8998600987154222645) : False := by
  by_cases a : v 30
  · apply Lit3_32s6 g
    change Fits v (4611686155866341377 ||| (1 <<< 30)) 8998600987154222645
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 30 = i) ▸ a
  · apply Lit3_32s7 g
    change Fits v 4611686155866341377 (8998600987154222645 &&& ((2^64-1) ^^^ (1 <<< 30)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 30 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_32s3 {v : Nat → Bool} {b : Nat} (g : Valid 4611686155866341377 v b) (f : Fits v 4611686155866341377 8998600987154288181) : False := by
  by_cases a : v 16
  · apply Lit3_32s4 g
    change Fits v (4611686155866341377 ||| (1 <<< 16)) 8998600987154288181
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 16 = i) ▸ a
  · apply Lit3_32s5 g
    change Fits v 4611686155866341377 (8998600987154288181 &&& ((2^64-1) ^^^ (1 <<< 16)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 16 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 80000000 in
theorem Lit3_32 {v : Nat → Bool} {b : Nat} (g : Valid 4611686155866341377 v b) (f : Fits v 4611686155866341377 8998600987154288437) : False := by
  by_cases a : v 8
  · apply Lit3_32s2 g
    change Fits v (4611686155866341377 ||| (1 <<< 8)) 8998600987154288437
    refine ⟨?_,f.2⟩
    intro i hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hi
    rcases Bool.or_eq_true_iff.mp hi with e|e
    · exact f.1 i e
    · exact (of_decide_eq_true e : 8 = i) ▸ a
  · apply Lit3_32s3 g
    change Fits v 4611686155866341377 (8998600987154288437 &&& ((2^64-1) ^^^ (1 <<< 8)))
    refine ⟨f.1,?_⟩
    intro i hi
    have ne : 8 ≠ i := fun e => a (e.symm ▸ hi)
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow]
    simp [ne,g.bd i hi,f.2 i hi]
end Cert26.L3
open Q6TwoAxis.Pair26 Cert26.L3
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro z inj link b lo hi y hy ey meet ex
  obtain ⟨h,u,f,bound,j,l,e⟩ := ex
  refine scene ?_ b (by omega) z ⟨inj,link⟩ y hy ey meet hi ⟨h,u,f,⟨bound,j,l⟩,e⟩
  intro p hp
  simp only [targets,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun g f => Lit3_04 g f
  · exact fun g f => Lit3_05 g f
  · exact fun g f => Lit3_06 g f
  · exact fun g f => Lit3_07 g f
  · exact fun g f => Lit3_20 g f
  · exact fun g f => Lit3_21 g f
  · exact fun g f => Lit3_24 g f
  · exact fun g f => Lit3_25 g f
  · exact fun g f => Lit3_30 g f
  · exact fun g f => Lit3_31 g f
  · exact fun g f => Lit3_32 g f
