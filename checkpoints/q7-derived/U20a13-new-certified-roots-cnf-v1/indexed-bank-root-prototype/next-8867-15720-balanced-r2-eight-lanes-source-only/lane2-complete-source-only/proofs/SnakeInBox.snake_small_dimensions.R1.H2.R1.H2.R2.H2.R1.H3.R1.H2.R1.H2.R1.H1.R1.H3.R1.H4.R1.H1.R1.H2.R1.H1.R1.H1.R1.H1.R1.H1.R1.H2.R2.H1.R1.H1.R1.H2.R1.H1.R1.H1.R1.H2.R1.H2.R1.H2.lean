import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace Q7Rup
def Sat (f : Nat → Bool) (m : Nat) : Prop := ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
def Bad (f : Nat → Bool) (m : Nat) := ∀ i, m.testBit i = true → f (i/2) ≠ (i%2 == 0)
def outside (m a : Nat) : Nat := m ^^^ (m &&& a)
def other (k : Nat) : Nat := if k%2=0 then k+1 else k-1
def augment (a k : Nat) := a ||| 2^(other k)
theorem bad_of_not_sat {f : Nat → Bool} {m : Nat} (h : ¬ Sat f m) : Bad f m := by
  intro i hi he
  exact h ⟨i,hi,he⟩
theorem bad_extend {f : Nat → Bool} {a : Nat} (h : Bad f a) {k : Nat}
    (trueLit : f (k/2) = (k%2 == 0)) : Bad f (augment a k) := by
  intro i hi he
  simp only [augment,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true] at hi
  rcases hi with hOld|hNew
  · exact h i hOld he
  · have hh := of_decide_eq_true hNew
    subst i
    unfold other at he
    split at he
    · have eq : (k+1)/2 = k/2 := by omega
      have mod : (k+1)%2 = 1 := by omega
      rw [eq,mod] at he
      simp_all
    · have eq : (k-1)/2 = k/2 := by omega
      have mod : (k-1)%2 = 0 := by omega
      rw [eq,mod] at he
      simp_all
theorem outside_bit {m a i : Nat} (hm : m.testBit i = true) (ha : a.testBit i = false) :
    (outside m a).testBit i = true := by
  simp [outside,Nat.testBit_xor,Nat.testBit_and,hm,ha]
theorem conflict {f : Nat → Bool} {m a : Nat} (hs : Sat f m) (hb : Bad f a)
    (eq : outside m a = 0) : False := by
  obtain ⟨i,hi,he⟩ := hs
  cases b : a.testBit i
  · have t := outside_bit hi b
    simp [eq] at t
  · exact hb i b he
theorem unit {f : Nat → Bool} {m a k : Nat} (hs : Sat f m) (hb : Bad f a)
    (eq : outside m a = 2^k) : f (k/2) = (k%2 == 0) := by
  obtain ⟨i,hi,he⟩ := hs
  cases b : a.testBit i
  · have z := outside_bit hi b
    rw [eq,Nat.testBit_two_pow] at z
    have h := of_decide_eq_true z
    subst i; exact he
  · exact False.elim (hb i b he)
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def put : Nat → Store → Nat → Nat → Store
 | 0,_,_,x => .tip x
 | n+1,.tip v,i,x => if i%2 = 0 then .fork (put n (.tip v) (i/2) x) (.tip v) else .fork (.tip v) (put n (.tip v) (i/2) x)
 | n+1,.fork a b,i,x => if i%2 = 0 then .fork (put n a (i/2) x) b else .fork a (put n b (i/2) x)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
theorem insert {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i : Nat) {x : Nat} (a : Sat f x) :
    Good f (put n s i x) := by
  induction n generalizing s i with
  | zero => intro; exact a
  | succ n ih =>
    cases s with
    | tip v =>
      have t := ih h (i/2)
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact t (k/2) | exact h 0
    | fork l r =>
      have L : Good f l := by
        intro j
        simpa [get] using h (2*j)
      have R : Good f r := by
        intro j
        have e := h (2*j+1)
        simpa [get,show (2*j+1)%2=1 by omega, show (2*j+1)/2=j by omega] using e
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact ih L (i/2) (k/2) | exact ih R (i/2) (k/2) | exact L (k/2) | exact R (k/2)

def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (2^(v%8192)) ||| readBits n (v/8192)
def val (w : Nat) := readBits 8192 w
def rup : Nat → Store → Nat → Nat → Bool
 | 0,_,_,_ => false
 | n+1,s,a,code =>
   let m := get s (code%32768)
   let d := outside m a
   if d=0 then true
   else let k := d.log2
        d == 2^k && rup n s (augment a k) (code/32768)
theorem rup_bad {f : Nat → Bool} (n : Nat) (s : Store) (h : Good f s)
    (a code : Nat) (bad : Bad f a) (ok : rup n s a code = true) : False := by
  induction n generalizing a code with
  | zero => simp [rup] at ok
  | succ n ih =>
    simp only [rup] at ok
    split at ok
    · rename_i z
      exact conflict (h _) bad z
    rename_i nz
    obtain ⟨eq,rest⟩ := Bool.and_eq_true_iff.mp ok
    have t := unit (h (code%32768)) bad (beq_iff_eq.mp eq)
    exact ih _ _ (bad_extend bad t) rest
theorem rup_sound {f : Nat → Bool} (n : Nat) (s : Store) (h : Good f s)
    (a code : Nat) (ok : rup n s a code = true) : Sat f a := by
  apply Classical.byContradiction
  intro no
  exact rup_bad n s h a code (bad_of_not_sat no) ok

structure Step where
  word : Nat
  count : Nat
  code : Nat

def build : Store → Nat → List Nat → Store
 | s,_,[] => s
 | s,i,w::ws => build (put 15 s i (val w)) (i+1) ws
theorem build_good {f : Nat → Bool} (s : Store) (h : Good f s) (i : Nat) (ws : List Nat)
    (hs : ∀ w ∈ ws, Sat f (val w)) : Good f (build s i ws) := by
  induction ws generalizing s i with
  | nil => exact h
  | cons x xs ih =>
    apply ih
    · exact insert 15 h i (hs x (by simp))
    · intro w hw; exact hs w (by simp [hw])
def initial (ws : List Nat) := build (.tip (val (ws.headD 0))) 0 ws
set_option maxRecDepth 8192 in
theorem initial_good {f : Nat → Bool} (ws : List Nat) (hne : ws ≠ [])
    (h : ∀ w ∈ ws, Sat f (val w)) : Good f (initial ws) := by
  apply build_good
  · intro i
    cases ws with
    | nil => contradiction
    | cons x xs => exact h x (by simp)
  · exact h

def run : Store → Nat → List Step → Option Store
 | s,_,[] => some s
 | s,i,t::ts =>
   if rup t.count s (val t.word) t.code then
     run (put 15 s i (val t.word)) (i+1) ts
   else none
theorem run_good {f : Nat → Bool} (s : Store) (h : Good f s) (i : Nat) (ts : List Step)
    (out : Store) (e : run s i ts = some out) : Good f out := by
  induction ts generalizing s i with
  | nil => simp [run] at e; subst out; exact h
  | cons t ts ih =>
    simp only [run] at e
    split at e
    · rename_i ok
      exact ih _ (insert 15 h i (rup_sound t.count s h (val t.word) t.code ok)) _ e
    · simp at e
def fits (s : Store) (os : List (Nat × Nat)) : Bool :=
  os.all fun x => get s x.1 == val x.2
def check (ws : List Nat) (ts : List Step) (os : List (Nat × Nat)) : Bool :=
  if ws.isEmpty then false
  else match run (initial ws) ws.length ts with
       | none => false
       | some s => fits s os
theorem check_sound {f : Nat → Bool} (ws : List Nat) (ts : List Step) (os : List (Nat × Nat))
    (h : ∀ w ∈ ws, Sat f (val w)) (ok : check ws ts os = true) :
    ∀ o ∈ os, Sat f (val o.2) := by
  unfold check at ok
  split at ok
  · simp at ok
  rename_i hn
  have hne : ws ≠ [] := fun e => by subst ws; simp at hn
  split at ok
  · simp at ok
  rename_i out e
  have g := run_good _ (initial_good ws hne h) ws.length ts out e
  intro o ho
  have z := List.all_eq_true.mp ok o ho
  rw [←beq_iff_eq.mp z]
  exact g o.1
theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i,a,_⟩ := h
  simp at a
def gather (ss : List (List Nat)) (is : List (Nat × Nat)) : List Nat :=
  is.map fun p => (ss[p.1]?.getD [])[p.2]?.getD 0
def indexOK (ss : List (List Nat)) (is : List (Nat × Nat)) : Bool :=
  is.all fun p => decide (p.1 < ss.length) && decide (p.2 < (ss[p.1]?.getD []).length)
theorem gather_sound {f : Nat → Bool} (ss : List (List Nat)) (is : List (Nat × Nat))
    (good : ∀ s ∈ ss, ∀ w ∈ s, Sat f (val w)) (ok : indexOK ss is = true) :
    ∀ w ∈ gather ss is, Sat f (val w) := by
  intro w hw
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok p hp)
  have a := of_decide_eq_true ha
  rw [List.getElem?_eq_getElem a,Option.getD_some] at hb ⊢
  have b := of_decide_eq_true hb
  rw [List.getElem?_eq_getElem b,Option.getD_some]
  exact good _ (List.getElem_mem a) _ (List.getElem_mem b)
end Q7Rup

namespace U25NextBalanced
open Q7Rup
def ws : List Nat := [0x9002800c004, 0xcbb0248114004, 0x6520114004, 0x6f5c08802400a0030010005, 0xdeb819409202900a0030010005, 0x11401a005, 0x13401a005, 0x6402a005, 0xd402a005, 0x9382300580148080032005, 0x6f5c19805c02d814009e04d01e008003e005, 0x1a80a404a005, 0x3280a404a005, 0x37ae04d02480d4052005, 0x2a813408a005, 0x32813408a005, 0xa603300e206c02e0134092005, 0x148044012007, 0x27804401e007, 0x5c01e007, 0x4400a00200088038018008, 0x4400a00300100044018008, 0x46007002000c8058028008, 0xcdc04601300380100058028008, 0x4600b00380100064028008, 0x9401a00700300148098048008, 0x12805401a00ce03701a80a4048008, 0x5200e20670278124088008, 0x5200d0058028012408c008, 0x1d600b, 0x6f5c0b803c010006802800c, 0xdeb8aa80b803b010007c02800c, 0x6f5c0d803c01800b404800c, 0x13402200d, 0x2a00d, 0x4200d, 0xba00d, 0x5380dc05e028013c08c00e, 0x5380dc05e028013c09400e, 0x27807c02200f, 0x2780bc03e00f, 0x32f19490490240024010, 0x19760490240024010, 0xcbb0240114010, 0x84032011, 0x104042011, 0x1880b4052011, 0x1880bc052011, 0x3880c4052011, 0xcbb6524124012, 0x6c93592013, 0x9a01d007803801a80c8048014, 0x42015, 0x1b807c032017, 0x1640ae017, 0xcdd65dc130018, 0x66e0130018, 0x104042019, 0x1330990042019, 0x12700e4052019, 0x2c8154092019, 0x3c8164092019, 0x16c03e01b, 0xec06601b, 0x16c07601b, 0x13601b, 0xcdd65dc13c01e, 0x66e013c01e, 0x49e01e, 0x2080fc07601f, 0x2f816c09e01f, 0xa0020008203e01e00e0060020, 0xeb04f0260120021, 0x6f5c0e806c0340194088024, 0x5480c4052025, 0x5481a4052025, 0x3380dc052027, 0x1bc0ce027, 0x4b2028, 0x388104062029, 0x1c80dc06a029, 0xd9183c01d606e0360140082029, 0x36a5b2307581c40d2029, 0x1b2307581e40d2029, 0x7482c4152029, 0x960152029, 0x35959e707580e805c02c, 0x342d9e705702b005c02c, 0x1a1405702b005c02c, 0xf406a02d, 0x3881b40ca02d, 0x19e7075810407a02e, 0x3881bc09e02f, 0x5f02e00fc04001f40e206502e0140078030, 0x5c00e206e03601a00a0030, 0x5c010007103601a00a0030, 0x5c010007103701a00a0030, 0x964072031, 0x4081c40de031, 0x162031, 0x1ec076033, 0xcf383ac168034, 0x4ca034, 0xbc02000fe07903a01a006e035, 0xbe03f010007d03881940b8035, 0x3e81d40ca035, 0x3e81e40ea035, 0x6eac3f80eb07081e40ea035, 0xcf383ac16c036, 0xd21685416c036, 0x4ce036, 0x5e010007903b01d00d0038, 0x19e612702a0130039, 0x172039, 0x3595a4106002e808003a, 0xd37690417403a, 0xd65690c17403a, 0x7a03b, 0x375629103f81f40e803b, 0x3f81f40f603b, 0xbe03f00fa07a03a01b00b803c, 0x2000f907883ac1820bc05c02a4140040, 0xe004001f20c105a82c0140040, 0xe004001820bc05c02c0140040, 0x12c87002000f906082c0140040, 0xe004001820be05e02e0140040, 0x35959e70758300158040, 0xd3703ac180040, 0x4e2040, 0x4081e40e2041, 0x4081f40e2041, 0x4081fc0e2041, 0x35921fc07582040e2041, 0x2c812408e045, 0x348164092045, 0x1b40ca045, 0x18a045, 0x5380dc05e028013c094046, 0x33813c092047, 0x34de0eb07083440e0048, 0xd6569bc190048, 0x2d813c09a04b, 0x1740b604b, 0xe603b01b80cd065031011804c, 0x7301d80d0066832818804c, 0xd656a7419804c, 0x1560aa8520270133096049c04c, 0xeb068817409e04d, 0x1f40ba04d, 0x37560fc04001e80e804d, 0xd656a7419c04e, 0x3881bc0ce04f, 0x3f81c40de04f, 0x1a2051, 0xd6481680ac054, 0x1ae057, 0x6eac1f808003e81e80e805c, 0x6eaf53a0eb07083601a20cf06082800da060, 0x8843c010007c83c81c20d806682d414009f04a024811a060, 0xf004001c20de06e0360140060, 0xa401c2061, 0x36a5b2307303900cc064, 0x3e81c40da065, 0x3f81e40ee067, 0x1d2069, 0x4081f40e206d, 0x6c8c3e01000758340160070, 0xd9183c01d6070, 0x4081fc0f2071, 0x1e2071, 0x1b2307a82d40f8078, 0xd9183e01d6078, 0x6b241f0078, 0x6eac1e20eb070834016007c, 0x7f02000fd075838418207c, 0x6eac1f807c, 0xab01fa07d, 0xdd587f82000f907582f816e07e, 0x6eac3fc100075837817c07e, 0x6eac1fc07e, 0x202081, 0x6520114086, 0x648264112087, 0x4f826412e087, 0x6601b00a004c8258128088, 0x1d608b, 0x8841b80bc050026812808c, 0x22106602b012008d, 0x12a08d, 0x6c93592093, 0x2d4132095, 0x35416a095, 0x384142099, 0x708364192099, 0x2900f004001fe0e106e036014009f, 0x6082fc16e09f, 0x7f830417e09f, 0x7f83841be09f, 0x3841820a1, 0x4b20a8, 0x7883041620a9, 0x6082e416a0a9, 0x1d60ad, 0x1d60af, 0x7c01e20eb07083401820b0, 0x7c01e20ee07603a01a00b0, 0x4ca0b4, 0x6082e416e0b5, 0x30417a0b5, 0x7f830417e0b7, 0x7e02000f907a03a01b00b8, 0x1d60bb, 0x1560aa81fa0bd, 0x8083c41c20c1, 0x8083f41c20c1, 0x70834419a0c9, 0x70834419e0c9, 0x7883841a20c9, 0x1d60cb, 0x70834419e0cd, 0x7883841a20cd, 0x3841ba0cd, 0x7883841a20cf, 0x8083c41c20d1, 0xd6483681ac0d4, 0x7f83841be0d7, 0x7f83841be0db, 0x3f41c20dd, 0x8083e41e20e1, 0x8083f41e20e1, 0x8083fc1e20e1, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x69bb3ce0eb, 0x33d20eb, 0x364a0eb, 0x36fe0eb, 0x5560fa, 0x55a0fc, 0x37ae111, 0x37ae119, 0x37ae129, 0x37ae135, 0x37ae141, 0x37ae149, 0x37ae14d, 0x37ae14f, 0x37ae171, 0x37ae179, 0x37ae17d, 0x44a199, 0x4381c1, 0x4401c1, 0x4581c1, 0x4621c1, 0x4421cd, 0x45a1e1, 0x4401f1, 0x4481f1, 0x4601f1, 0x44a1f9, 0x4381fd, 0x4421fd, 0x4481fd, 0x4581fd, 0x4601fd, 0x43a1ff, 0x15509c04c824e, 0x4b224f, 0x4ce259, 0x522259, 0x55a259, 0x3371977, 0x3375979, 0x33cd9b9, 0x33d19bb, 0x3481a15, 0x3485a17, 0x3591a9d, 0x3645ac9, 0x3649acb, 0x3755b23, 0x36fdb53, 0x37adbab, 0x155093838010006082c0132040, 0xd6481f40ba056, 0x353ba6fcbb03ac1c20d102400a404001f, 0x1b23cf384041f20eb07081c40a0029, 0x353b9e712c84041d60e106881f40ce005, 0x6a774de0eb070834419807103280a4018005, 0x1a9d12c83ac1c20d106602800e20680338124018005, 0x22005002080a4022005, 0x353a25907583841a20700340040018005, 0xd6483841ba0d6, 0x220050018004401c008, 0x1a9d12c83ac1c2099, 0x37561fc08003ac1c207c, 0x1a9d12c83ac1c20d9, 0x1a9d12c83ac1c2091, 0xcdd02601240900148048012005, 0xb801fc0fa07103701a00a004d, 0x15509380fa03d, 0x1b2308003fc1d60e106c02f016a0a904a01f00f0029, 0x1a9d12c83ac1c20d0, 0x1ac9cbb03ac13009002800c0052020, 0x353a2590758384180020, 0x19b804c0240114021]
def ts : List Step := [⟨0x1a9d12c83ac1c20c0,19,0xa801b802d007201f808b0136026a032805c811c022e03b801900bd023403bc095812e⟩, ⟨0xd4ee9bc4b20eb07081c006a005,13,0x91001a037004580a7023803bc08f811d023604680270133⟩, ⟨0xdd5e79c2000eb07083041780b804f81c40dc068033814008003801800a4048008,15,0x40803e810d018604b003600a500980178030001901ea03ec08f80c6⟩, ⟨0x6a744b20eb0708130042010,80,0x13c02f0047810402060404080007c00c604e409180ab007a0070045009701420010046009601ae036c06e809101ce03a007580e901b4047007c00a0022404b404c8133018c012001d81100072032406380d0019c04dc0440003001600d008f811d004604bc029013800cc00e801b802a022200080148032022a045c07700bd01de03b408b0136025c04ac05c811e01e0013808d811a⟩, ⟨0x6eac2000eb07083041780b8058027c0e206e034014009a040,14,0x5900c4018a02cc098012c021c042807f810000f603ec08f80c6⟩, ⟨0xd4ee79c4b210107583840ce005,8,0x15e049006b011d023604680998137⟩, ⟨0x353a2590758384042010,59,0x18c09d81390278025c04b00d801420230007800d0274014809c000301a0032400580ce00cc04bc01c803a0076000801b80290054039c074011c023c03c008a811701dc00c805e80ef023e047408d811a018e04400270111013204cc09b8023006801200768116026c04b809580b9⟩, ⟨0x6c8f3ce10007583841820bc05c027c0e206e028011408003501800a4048008,22,0x61806c00fa01400810139021a02840960087014a017803000e701d003ec08f811d018c014808f00f0⟩, ⟨0x6a744b20eb07081bc0ce021,39,0x23009300d801b6025804b811c0266031809b802300a404e0033010f010000b407880ec0220000401b802c027a045c07700bd01de03b408b0136025c04ac05c811e01e0013808d811a⟩, ⟨0x353a25907583840ca021,37,0x8c01ae0010092811c023e047408d8133004600d0097804e006404e0033010f010000b407880ec0220000401b802c027a045c07700bd023403bc0768116026c04b809580b9⟩, ⟨0x1a9d12c83ac1c2021,51,0x4f809f813c01420500018000301a0032409c000b025e03380330001021e00dc040002c005a04f40768116026c012001a00230172039c07400f101d8045c077011e01e000c805e80ef023e047408d811a018e0440027012b025c02640998137⟩, ⟨0x353ba6f12c84001d60e1062027c0e206e02000c4028008,58,0x4f00ab017800f4047808c0030041008180d701ba00dc0808100012200a803d813b0060018403180eb01d2036808e011701dc00c805e80ef01e8047c08e80a0022404ac096812e013204cc063014100a40478078004e0236046806480c701a00338087808001e203b00880137⟩, ⟨0x353ba6f12c84001d60e104f81c40dc0450200090028008,25,0x116022804f809a014202360468027012b025c0264099814100cc032406380d0019c043c04000f101d8044009b8088⟩, ⟨0xd4ee9bf370259075838413c048,6,0x910043022801380998141⟩, ⟨0x1ac9cbb03ac1300900388140052020,4,0x6004d001580b9⟩, ⟨0x6a774de259075838413c06e02b013c09003500f8050018005,43,0x15c0140059004c0118005008d0232026803a001f022c0510049800e0122035c04600ca0196034c07880ec023803e804c81330282000c005811f023a046c097812e0256013805e8032023403bc08b80ee⟩, ⟨0x1a9dd37e5dc4b20eb07082780dc04f01a8050018005,46,0x2c8056003c007c047002801120094023003e0134021401e0146008403c4076011c01f402640998116022800d800b0018028203d001d80370220000c005811f023a046c097812e0256013805e8032023403bc08b80ee⟩, ⟨0x1a9dd3789642000eb07081c40dc04f0200050018005,27,0x50c0a3800300160198087808001e203b008f811d023604400a28141013204cc097812e0256013805e8032023403bc08b80ee⟩, ⟨0xd4ee9bc4b210007583840e206e0278050018005,48,0x26402fc03280e0028e038807080c2013e041006a00e3016604300578083010802080408060009e052007880ec01f6047c08e80c702260280089012d018c04dc029011e01e0046c08b0114028a050404c8133025c04ac027011a⟩, ⟨0xd6484001d60c105b82040e2041,11,0x2c4068810e0166042405580830108020408e811b⟩, ⟨0xd4e89641d60e104001c40ce030,23,0x25804b809d00c0017c08e00ef01f6047c08e80a0022404b404c8133018c04dc029011e01e0013808d811a⟩, ⟨0x1a9d12c84001d60e1038819c082017,34,0x2100c2006a0410071806c01660430057814a01060210041014b009e047408d8112025a031809b8037022e03b808b0114028a050404c8133025c04ac027011a⟩, ⟨0x1a9dd3789641d60e1038819c060005,57,0x8c01ae006c0488005000c052404b009d00bc013400c811c01ea03e007d80a0022404b4063013700a40478078000b00cc043c040014c0278045808a0016025e02f401900ef01e8047c08e811b000e00ec01b814502820264099812e023404ac08b80ee01e203b0088004e⟩, ⟨0x353ba6f12c83ac1c2071037019c09e005,31,0x23006b801b012200140030149023803e008f811d023604bc05e803201de001c01b811701dc04f008b0114028a050404c8133025c04ac027011a⟩, ⟨0x1a9dd3789641d60e106781c40b8005,19,0x230008009101b0027406d811c01de03e408f811d023604680500112025a04cc0630137⟩, ⟨0xd4ee9bc4b20eb07081c40ce005,51,0x53804b8096029e0484096010a020001ec031814d0238031801b00180192031c06800ce021e02000a6013c022c045000b012f017a00c807780f4023e047408d8007007600dc0a28141013204cc097011a0256045c077004e01e203b00880137⟩, ⟨0x353a25908003ac1c207d03881b809e005,39,0x1a40330049021e0014040014900a203c4076011f023a04400548052000e00dc08b80ee00180288050815001da045808a014502820264099812e02560138073811b0234047807800e8⟩, ⟨0x1bd7cf383f01d607d03881bc0d006502e00f00700350170090028005,15,0x8002b000500c8012403c003300c401a4034011c01de03d807e80a2⟩, ⟨0x37ae0fc03e81c40ca05c0280104078029,5,0x5d0104013c07d80fd⟩, ⟨0xd4e89641d60e103e81c409e005,52,0x2a401700a880b400d00198087808002a6048409880b001e203b007e811300a400d800b0018000e04bc05e803201de03d008f811d007600dc08b80ee02200030050815001da045808a014502820264099812e0256039c08d811a023c03c0074004e⟩, ⟨0x197714807802000ff07583841b80d806082fc032017,10,0x1a806c00840344061011701dc031808b0114⟩, ⟨0x1b23cbb8a4049c0eb07083601820bc05482040f807102000a4032017,27,0x34805500ab015002cc0aa805400fa01ec06480ce021e020007880ec018c038c084010b02080430081010d015c0358057811d⟩, ⟨0xd64e5dc52024e07583841b00c105e02a410207c03880a4032017,21,0x42006a030803600b30294020c0ab011701dc031808b011401c6041008600ae01ac02bc08e811b⟩, ⟨0xdd5e5dc5201e008003ac1c20dc06c028010007103401940a004f02080e0052020,22,0x228042008e030802b005b0166017004c005a00c0017c027811c01de045c07700f701f6047c08b0114⟩, ⟨0x6a744b20eb07081c409e005,65,0x98016601800aa806300fa01ec06480ce021e02000ac015702040410086810c015c035806a00e3015e055007880ec01f6031c0898112025a031809b8052002c04bc05e803201de03d008f811d000e00ec01b811701dc0440050815001da045808a014502820264099812e02560138073811b0234047807800e8⟩, ⟨0x353a25907583840e2005,26,0x120125029e036c04b01590142054007380e8023803bc08f00f0023603b408b0114028a050404c8133025c04ac027011a⟩, ⟨0x1a9d12c83ac1c2071,35,0x58009802202540054018001100520000001015a007600dc0a280b9003a045408b80ee006402f407780f301e8047c08e811b02340440027012b025c02640998141⟩, ⟨0x1ac907582400a004f02680a4040004,19,0x500108012002200a400000020172007408a811701dc00c805e80ef01e6047c08e811b⟩, ⟨0x1a9d12c83ac1c2010,40,0x11602180768003000e002408b004b006e0450094002a01e8047c08e80c7022004bc09580bd0064045c077000602b8025806f0141013204b8027009101b8029c0ad811b023404cc08e00ef⟩, ⟨0xd4e89641d60e1,67,0xcc01f806b02140078056010000ea01e403d807301a003240040138023003380330058021e00b8017804a00c2020000a812702ba0018097815c0126025804880c801bc037006f80a702b605040630137013204cc097012b009c044006380ca0196034c07880ec0238045c0770032017a03bc07980f6023e047408d811a⟩, ⟨0x679849c11805402600ae0290100050010005,6,0x1b0009002e00e00380116⟩, ⟨0xd4ee9041e20eb070834416009002000a40400110078030010005,50,0x5d80ba020002f8090015f0252026c04d00400082007803a80d0018c01cc03f80ed001c0230001800d0010002c0670066021e01100138093012c024406c80de01b8037c06500d301e203b008e00ef01e8047c08e811b023401540af0080⟩, ⟨0x24e07883ac1c20d006082c0132040,7,0x40808381200198035407880ec⟩, ⟨0x6601c20c904c8258128087,4,0x17002d806080c0⟩, ⟨0x353a1cc075834018804c,6,0x48009101d2036808e00ef⟩, ⟨0x1a9dd37e6e03e20eb070834018809904a01f40760350148080018005,27,0x2dc0b100430118007c006809402c603f80818106020a03c4076011c023e047408d8008016a00c408a0032017a046807780b9⟩, ⟨0x6a7748224e07583841a00c405802640e00400148080018005,44,0x12401b804a807600ce01a803b80ac01e402cc05200e401ca039805a00cd014c059008b007200fe01f80b080be0194034c07480ea023803bc07e011f02bc02b4053811d0236046803300ce021e03c40760080⟩, ⟨0xd64e90449c1f007583841a00b005402600e00400148080010005,31,0x270090806a00ee057c05600b300e401f807200e501cc02d006600a60194034c08e00ef01e8047c05680a7023a046c0040066021e03c40760080⟩, ⟨0xd6489382020f1075838415009803e819c080029,24,0xde01a802980a300e002b0059807e01c8039806a80b40194047007780fc023e047408d8066021e03c40760080⟩, ⟨0x3593a4112703ac1800a804c0150080029010006c010005,19,0x268020015f00e401f806500d3023803bc07a011f023a046c0040066021e03c40760080⟩, ⟨0x353ba1512703ac1c20d005801c00800290100030010005,57,0x74007e01b4019801a00d4014c0678071015801ec03d00d0018c05a00b380a1003c0038007809402c604080818107020a05980b280880006002000580ce00cc04c408780d301ce03a007880ec023803bc08f00f001ea03d808f805502bc020008c00ad014e047408d811a⟩]
def os : List (Nat × Nat) := [(311,0x1a9d12c83ac1c20c0), (312,0xd4ee9bc4b20eb07081c006a005), (313,0xdd5e79c2000eb07083041780b804f81c40dc068033814008003801800a4048008), (314,0x6a744b20eb0708130042010), (315,0x6eac2000eb07083041780b8058027c0e206e034014009a040), (316,0xd4ee79c4b210107583840ce005), (317,0x353a2590758384042010), (318,0x6c8f3ce10007583841820bc05c027c0e206e028011408003501800a4048008), (319,0x6a744b20eb07081bc0ce021), (320,0x353a25907583840ca021), (321,0x1a9d12c83ac1c2021), (322,0x353ba6f12c84001d60e1062027c0e206e02000c4028008), (323,0x353ba6f12c84001d60e104f81c40dc0450200090028008), (324,0xd4ee9bf370259075838413c048), (325,0x1ac9cbb03ac1300900388140052020), (326,0x6a774de259075838413c06e02b013c09003500f8050018005), (327,0x1a9dd37e5dc4b20eb07082780dc04f01a8050018005), (328,0x1a9dd3789642000eb07081c40dc04f0200050018005), (329,0xd4ee9bc4b210007583840e206e0278050018005), (330,0xd6484001d60c105b82040e2041), (331,0xd4e89641d60e104001c40ce030), (332,0x1a9d12c84001d60e1038819c082017), (333,0x1a9dd3789641d60e1038819c060005), (334,0x353ba6f12c83ac1c2071037019c09e005), (335,0x1a9dd3789641d60e106781c40b8005), (336,0xd4ee9bc4b20eb07081c40ce005), (337,0x353a25908003ac1c207d03881b809e005), (338,0x1bd7cf383f01d607d03881bc0d006502e00f00700350170090028005), (339,0x37ae0fc03e81c40ca05c0280104078029), (340,0xd4e89641d60e103e81c409e005), (341,0x197714807802000ff07583841b80d806082fc032017), (342,0x1b23cbb8a4049c0eb07083601820bc05482040f807102000a4032017), (343,0xd64e5dc52024e07583841b00c105e02a410207c03880a4032017), (344,0xdd5e5dc5201e008003ac1c20dc06c028010007103401940a004f02080e0052020), (345,0x6a744b20eb07081c409e005), (346,0x353a25907583840e2005), (347,0x1a9d12c83ac1c2071), (348,0x1ac907582400a004f02680a4040004), (349,0x1a9d12c83ac1c2010), (350,0xd4e89641d60e1), (351,0x679849c11805402600ae0290100050010005), (352,0xd4ee9041e20eb070834416009002000a40400110078030010005), (353,0x24e07883ac1c20d006082c0132040), (354,0x6601c20c904c8258128087), (355,0x353a1cc075834018804c), (356,0x1a9dd37e6e03e20eb070834018809904a01f40760350148080018005), (357,0x6a7748224e07583841a00c405802640e00400148080018005), (358,0xd64e90449c1f007583841a00b005402600e00400148080010005), (359,0xd6489382020f1075838415009803e819c080029), (360,0x3593a4112703ac1800a804c0150080029010006c010005), (361,0x353ba1512703ac1c20d005801c00800290100030010005)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 311 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<5 then (if page<2 then (if page<1 then 0x1e98f407623ad1d20e787363921c80d8868c3201840be85dc2c215f8af85782b51588a7453828613a09c84de254122890c48222b10d085c4121a30cf065431c1830bb05c82d015f09f84f82660f907a83d01b60ce06682f01620aa05401ec0f403b01c00ac054003 else 0x3e79f30f927c63e19f04f7e76b3aa1d4ce947493a41d00e7c73d3921bbcdd66e735f1af0d706b33481a30d086623299944c6c62b31518a4c3860a2f91798bba5c02df16dcb625af2cf9674b1e57d2bc95b0a4a51327693a09ba4cc23010f485640b204901c7c23d6) else (if page<3 then 0x6b5357da8aca264cb2218fac185eeaea970cb785af2d516a0b485992c91628aee5762ba958cac155daae5538a765342955486a39507a7d139a9a44b7a4fd27290f48623fd1bc8d9464a3191868be45422010f284d423a0bd052828413205901a7e73f29f90fc67d6 else (if page<4 then 0x8f246922f916e8adc4a6245114880c39e1a90ba856c26212907983b41ca0e306e836c1b20d705d82ac10207f03e816c09601cff67f73f69fa2fcd7e53f05f4afa17cfbd7debaf49799bc51e10ef2776bbb1d88ec075e3a95ce2e6e7333859c12dfe6fd37c9b76da6 else 0x5116889440a1f50d68473fe9f34f8277b3929c84dfa6fb33699acc9e64331a987cc065f92bf95bcace5612ab9554a9a53f29e94bca5652929393c49da4eb26c93549724b725a92c495e4ad24c91ec8ea473224901c7a63d11e5))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 4792 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 4792 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 4792 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 4792 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 32, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4792 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 288) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4792 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942) (seedRef (i)-0) := by
  by_cases hh128 : i<128
  · by_cases hh64 : i<64
    · have h := origin0Pg0 ⟨i-0,by omega⟩
      rw [show 0+(i-0)=i by omega] at h
      exact h
    · have h := origin0Pg64 ⟨i-64,by omega⟩
      rw [show 64+(i-64)=i by omega] at h
      exact h
  · by_cases hh192 : i<192
    · have h := origin0Pg128 ⟨i-128,by omega⟩
      rw [show 128+(i-128)=i by omega] at h
      exact h
    · by_cases hh256 : i<256
      · have h := origin0Pg192 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
      · have h := origin0Pg256 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4792) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg288 : ∀ k : Fin 1, 4792 ≤ seedRef (288+k.val) ∧ seedRef (288+k.val) < 4852 ∧ seedMask (288+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (288+k.val)-4792) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 288 ≤ i) (hi : i < 289) : 4792 ≤ seedRef (i) ∧ seedRef (i) < 4852 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (i)-4792) := by
  have h := origin1Pg288 ⟨i-288,by omega⟩
  rw [show 288+(i-288)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 4792 ≤ i) (hi : i < 4852) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1) (i-4792) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 4792+(i-4792)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt1 (i-4792) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg289 : ∀ k : Fin 6, 4852 ≤ seedRef (289+k.val) ∧ seedRef (289+k.val) < 4916 ∧ seedMask (289+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (289+k.val)-4852) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 289 ≤ i) (hi : i < 295) : 4852 ≤ seedRef (i) ∧ seedRef (i) < 4916 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (i)-4852) := by
  have h := origin2Pg289 ⟨i-289,by omega⟩
  rw [show 289+(i-289)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4852 ≤ i) (hi : i < 4916) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (i-4852) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 4852+(i-4852)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt2 (i-4852) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg295 : ∀ k : Fin 2, 4916 ≤ seedRef (295+k.val) ∧ seedRef (295+k.val) < 4976 ∧ seedMask (295+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (295+k.val)-4916) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 295 ≤ i) (hi : i < 297) : 4916 ≤ seedRef (i) ∧ seedRef (i) < 4976 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (i)-4916) := by
  have h := origin3Pg295 ⟨i-295,by omega⟩
  rw [show 295+(i-295)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4916 ≤ i) (hi : i < 4976) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3) (i-4916) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 4916+(i-4916)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt3 (i-4916) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg297 : ∀ k : Fin 4, 4976 ≤ seedRef (297+k.val) ∧ seedRef (297+k.val) < 5030 ∧ seedMask (297+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (297+k.val)-4976) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 297 ≤ i) (hi : i < 301) : 4976 ≤ seedRef (i) ∧ seedRef (i) < 5030 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (i)-4976) := by
  have h := origin4Pg297 ⟨i-297,by omega⟩
  rw [show 297+(i-297)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4976 ≤ i) (hi : i < 5030) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4) (i-4976) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 4976+(i-4976)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt4 (i-4976) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg301 : ∀ k : Fin 1, 5030 ≤ seedRef (301+k.val) ∧ seedRef (301+k.val) < 5081 ∧ seedMask (301+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (301+k.val)-5030) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 301 ≤ i) (hi : i < 302) : 5030 ≤ seedRef (i) ∧ seedRef (i) < 5081 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (i)-5030) := by
  have h := origin5Pg301 ⟨i-301,by omega⟩
  rw [show 301+(i-301)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 5030 ≤ i) (hi : i < 5081) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh5) (i-5030) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  simpa only [show 5030+(i-5030)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt5 (i-5030) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg302 : ∀ k : Fin 3, 5081 ≤ seedRef (302+k.val) ∧ seedRef (302+k.val) < 5141 ∧ seedMask (302+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (302+k.val)-5081) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 302 ≤ i) (hi : i < 305) : 5081 ≤ seedRef (i) ∧ seedRef (i) < 5141 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (i)-5081) := by
  have h := origin6Pg302 ⟨i-302,by omega⟩
  rw [show 302+(i-302)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 5081 ≤ i) (hi : i < 5141) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh6) (i-5081) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  simpa only [show 5081+(i-5081)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt6 (i-5081) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg305 : ∀ k : Fin 6, 5141 ≤ seedRef (305+k.val) ∧ seedRef (305+k.val) < 5190 ∧ seedMask (305+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh7) (seedRef (305+k.val)-5141) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 305 ≤ i) (hi : i < 311) : 5141 ≤ seedRef (i) ∧ seedRef (i) < 5190 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh7) (seedRef (i)-5141) := by
  have h := origin7Pg305 ⟨i-305,by omega⟩
  rw [show 305+(i-305)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 5141 ≤ i) (hi : i < 5190) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh7) (i-5141) := by
  simpa only [show 5141+(i-5141)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt7 (i-5141) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5190, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State7) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs297 : i < 297
  · by_cases hs289 : i < 289
    · by_cases hs288 : i < 288
      · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin0Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin1Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin1Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs295 : i < 295
      · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin2Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin3Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs302 : i < 302
    · by_cases hs301 : i < 301
      · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin4Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin5Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin5Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs305 : i < 305
      · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin6Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin7Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin7Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 51 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 51, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<51) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<51) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State8]
  by_cases h : i<5190
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5190 < 51 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5190) hj
    change Sat f (wantedMask (i-5190))
    rw [q]
    exact outGood f good _ hj
