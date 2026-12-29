import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x6f5c08802400a0030010005, 0x6d4b5920e607201a00b40580280124010005, 0x148044012005, 0x2480a4012005, 0x6c8f59229013809383f8101075838418208003e81e40d004c010007c018005, 0x4400a00410148080022005, 0x3647a9d075830013209404802040f204101e0080028005, 0xd402a005, 0x1a80a404a005, 0x3280a404a005, 0x37ae04d02480d4052005, 0xa401a00b00500268124052005, 0x6c8c1d608003f81e40e807102680e006a005, 0x26812408a005, 0x32813408a005, 0x197604b8228112005, 0x4400600200088038018008, 0x4400a00200088038018008, 0x5200d00500248118088008, 0x5480c4052009, 0x5480e4052009, 0x112009, 0x43206a01d00b805800a, 0x14a02d013809600a, 0x1d600b, 0x6f5c0d803c01800b404800c, 0xa603300b8050026812808800c, 0xa603300d805c026812808800c, 0x27807c02200f, 0x28813c02200f, 0x11e00f, 0x65e03300d805a82a41400990490228024010, 0x32f19490490240024010, 0x19760490240024010, 0xcbb0240114010, 0x104042011, 0x2080c4052011, 0x3880c4052011, 0x388144092011, 0x38814409e011, 0x1ac9d4e83ac1c20d806482e014009904381c40a2011, 0x122011, 0x66e813c0920480104042012, 0x6c93592013, 0x9a01d007803801a80c8048014, 0xcdd65dc13c01e, 0x66e013c01e, 0x2ac14809382800fe04001fc0fa07902080c004001f, 0xa0030010004101e00e0060020, 0x155050018004101f00e0060020, 0x6c8f3ce0eb07082e016a09904402000fa07903881a00c004001c00d4060021, 0x1b2307c03ac13c021, 0x4b2028, 0x364617007e03c01d60800280134060029, 0x388104062029, 0x2080e406a029, 0xbc02000fe0790338160070029, 0xb802000e206e0340134082029, 0x348194092029, 0x34819c092029, 0x36a5b2307581c40d2029, 0x1b2307581e40d2029, 0x13806601520a004c825810e029, 0x5882a4112029, 0x5c82c4152029, 0x3f81c40de02f, 0xa0030010004101f00f0070030, 0x5c010007103601a00a0030, 0x5c010007103701a00a0030, 0x1b2307582000fe07d03881a00a0030, 0x5c010007103701b00d0030, 0x162031, 0x166033, 0x4ca034, 0xbc02000fe07903a01a006e035, 0x5e00fa0790340160082035, 0x3c81d40ca035, 0x3e81e40ea035, 0x6eac3f80eb07081e40ea035, 0xcf383ac16c036, 0x5e010007903b01a00b0038, 0x5e010007903b01d00d0038, 0x3f81f40f603b, 0xbe03f010007d03d01c409a03c, 0xbe03f010007d03a01b00b803c, 0xaa82f810107f838410007d03c81b00b803c, 0xdd585f01f808003d01d00b803c, 0x1f408203d, 0x15509c008203d, 0x4081fc08203f, 0x3f81dc0de03f, 0x3f81ec0ee03f, 0x2000f106082d41520a004c825810e040, 0x2000f907883ac1820bc05c02a4140040, 0x35959e70758300158040, 0xd3703ac180040, 0x4e2040, 0x4081f40e2041, 0x4081fc0e2041, 0x4081f40f2041, 0xd6487f01f00eb0708304102041, 0x1b40ca045, 0x18a045, 0x1640ae047, 0x34de0eb07083440e0048, 0xd6569bc190048, 0x38814409a049, 0x38814409e049, 0x2d813c09a04b, 0xd4e84001d60e106c02440c004c, 0x6a742000eb06802440f804c, 0x3b01c20dc06683281820a9050024812204c, 0x6a743980eb06e034012204c, 0x6a743980eb070834012204c, 0xe603b01b80d0066832818804c, 0x7301d80d0066832818804c, 0xd656a7419804c, 0x38814409e04d, 0xeb068817409e04d, 0xd6569b41be0db06401c40a204d, 0x1f40ba04d, 0x3e81c40da04d, 0x96419a04d, 0xd656a7419c04e, 0x3881bc0a204f, 0x3f817c0b604f, 0x3881bc0ce04f, 0x3f81c40de04f, 0x1a2051, 0xd6481680ac054, 0x3e81e40ea055, 0x17c0b2057, 0x1dc0b2057, 0x1b2059, 0x3f81f40f605b, 0x1b605b, 0x17e07f01fc0fa07603a81b80da05e, 0x35920eb06882440e0060, 0x1babd6484001fe0eb06802640f8060, 0x1bab07f83ac1c20d806802800f8060, 0x1bab08003ac1c20d806802800f8060, 0x6b242000dc06c03401700a004c825010e060, 0xf003841bc0dc06c0340140060, 0xf004001c20dc06c0340140060, 0xd6487802000dc06c0340140060, 0xf004001c20de06c0340140060, 0x1ac90f004001fe0e106c0340140060, 0xf004001c20de06e0340140060, 0xa401c2061, 0x36a5b2307303900cc064, 0x3e81c40da065, 0x3f81c40de067, 0x3f81e40ee067, 0x1d2069, 0x1d606b, 0xd9184001d60d0058024810c070, 0xd9183c01d6070, 0x1e2071, 0x1ee077, 0xd9183e01d6078, 0x6b241f0078, 0xfe04001fa0fa076037017807c, 0xdd587f01f40ec070836c18207c, 0x6eaf5921fc08003ac1ac07c, 0x6eac3f810007d03b01b807c, 0x6eac1f807c, 0xab01fa07d, 0x6eac1fc07e, 0x9641fe07f, 0x202081, 0x10e8248114086, 0x1108248114086, 0x6520114086, 0x38c0e606b032018e086, 0x548264112087, 0x31c11e087, 0x12708801e00eb06c034019a0c00500264122087, 0x7381d60d00678324122087, 0x27012706601b00a90500264128087, 0x6601b00b80500264128087, 0x4f826412e087, 0x13809643300d80548280132087, 0x7381d60e1068033c13e087, 0x5b82a414e087, 0x67832418e087, 0x39c0eb06f034019e087, 0x6401a00b00500244118088, 0x3200d0058024411c088, 0x6601b00b80500264128088, 0x6601f20e105c0264128088, 0x6601b00b50548280132088, 0x6601ba0d806082a4132088, 0x548264122089, 0x6482a4132089, 0xcbb652412408a, 0x1d608b, 0x12a08d, 0x1ba08d, 0x7381dc0d0067832818c08e, 0x7381dc0de068033c19408e, 0x6c8c1f00eb0600278132090, 0x11484001f20f10758340180090, 0x3300d805a82a4132091, 0x7882c4152091, 0x8841e40e106f835013e092, 0x6c93592093, 0x6601b00b8050026412c094, 0x2d4132095, 0x354132095, 0x1ba095, 0x13306d81ec0b805b82c814c096, 0x384142099, 0x6082e4152099, 0x7c82e4152099, 0x27012702e4152099, 0x708364192099, 0x7083641aa099, 0x7083641ae099, 0x1ac907083681b2099, 0x7c83841b2099, 0x70837c1b609f, 0x4b20a8, 0x7883a41620a9, 0x1ac907803ac1c20df06d83201820a9, 0x7c83c41d20a9, 0x1d60ad, 0x7c02000f107703b01a00b0, 0x7c02000f107703b01d00b0, 0x4ca0b4, 0x30417a0b5, 0x1560aa81fa0bd, 0x4e20c0, 0x8083c41c20c1, 0x8083e41c20c1, 0x8083f41c20c1, 0x8083fc1c20c1, 0x6a83341920c5, 0x7883841a20c9, 0x1d60cb, 0x7883841a20cd, 0x3841ba0cd, 0x7883841a20cf, 0x1ac9070837c1a80cf, 0x70837c1ae0cf, 0x70837c1b60cf, 0x7c02000f107703b01d00d0, 0x3841ba0d5, 0x8083841ba0d9, 0x3841ba0db, 0x3f41c20dd, 0x8083fc1c20df, 0x8083e41e20e1, 0x8083f41e20e1, 0x8083fc1e20e1, 0x8083f41f20e1, 0x8083fc1f20e1, 0x8083fc1fa0e1, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x69bb3ce0eb, 0x33d20eb, 0x34d80eb, 0x364a0eb, 0x36fe0eb, 0x5560fa, 0x37ae111, 0x37ae135, 0x37ae141, 0x37ae149, 0x43014b, 0x37ae14d, 0x37ae171, 0x37ae179, 0x37ae17d, 0x37ae17f, 0x440191, 0x452191, 0x438199, 0x440199, 0x44a199, 0x450199, 0x43a1b7, 0x4421c5, 0x4401c7, 0x4521c9, 0x4381cd, 0x4421cd, 0x4481cd, 0x43a1cf, 0x4401cf, 0x4481cf, 0x4521cf, 0x4381e1, 0x4401e1, 0x4481e1, 0x4501e1, 0x45a1e1, 0x4401f1, 0x4481f1, 0x4581f1, 0x4381fd, 0x4421fd, 0x4581fd, 0x15509c04c824e, 0x4b224f, 0x4ce259, 0x522259, 0x55a259, 0x3371977, 0x3375979, 0x33cd9b9, 0x33d19bb, 0x3591a9d, 0x3645ac9, 0x3649acb, 0x3755b23, 0x36fdb53, 0x37adbab, 0x2aa12701e4072029, 0x6c8f5920eb070836413208003e81e40d0038, 0x6b243901c407203841ba0d80680324110087, 0x1ac90e706601d60e106f83601a00cf0500264110087, 0x35939e607c03ac1c209e04c824010e080, 0x6b2444a10007583841a00c90608264110087, 0xd6487381d60e106a034019e087, 0xd6481f40ba056, 0xe403601a00c90630310152087, 0x8841d60d4068033419004c, 0x6a772ee25907583841a20550278124020005, 0x1ac907583841b00cf066828013208c044021c0c004c, 0x35922590cc03841b40d805c0280132087, 0x353a0eb0708218098010, 0x6b2439a10107583841b80d904c81e40d0038, 0x6a744b20eb070826401a005, 0xd4e89642020eb0708344132005, 0x6b2b53a25906602000e20680328140018005, 0x1a9d12c83ac1c20d104c81c40d0005]
def ts : List Step := [⟨0xd9189642000f10758320140099048021c0a004f0268100018005,32,0x380044001002e0066008802e80b40270039402e013a00be041c034800a01c8012406b013300c0030c0860106027c04280868141027e037409a0034⟩, ⟨0x22005002080a4022005,2,0x28023⟩, ⟨0x353a25907583841a20700340040018005,35,0x204036006700340530009000d0016000c0340107027404e0010802b019a04400890141027e00d00400089012804d803b007b01e201d0077809c027a04f009f010a⟩, ⟨0xd4e89641d60e106882640d0005,40,0x20e04e803481380014030802480ac02660554030015602ae01ec03a00f101da03bc044809c02a8030c0860106027c0334085010d028204fc09e813c026800d004a013601a605440400152⟩, ⟨0x1ac912c84001f20f107583a01c20c804c82400a004f0268100018005,24,0x7e038c05e80cf025a046807200ab0266055403000c3020604100860106027a033408501340068034c06a80dd⟩, ⟨0x6a744b20eb0708344132005,41,0x95007400ec0340107027404e0010815602b201ec03a00f101da03bc04f8089013800f401e009902b005480400101020404f80a0010b00560334085010d028204fc09e813c0068025009b0151⟩, ⟨0x1ac912c83c41d60e1068026410e069,22,0x688090016604b008d812f025c03d407d80d501b6027c01e80990206041009e80dd0068025009b00d3⟩, ⟨0x359225908003e41e20eb0708340132087,17,0xd1012002cc096011b025e04b807a80e001aa036c081810401ba025009b00d3⟩, ⟨0x1ac90f884001d60e106e03401320790340180082038,13,0x630286023c0520103020c04fc09e80d3026204b4096012f⟩, ⟨0xd6489643e210007583841a009904381e40d0041,19,0x39c05f80b201b403e0068815d023604b804a013601a602b806e8142026800d00860106⟩, ⟨0x359225908003c41d60e1068026410e041,10,0x6f00f501c40578050015c0206041006e815b⟩, ⟨0x6a744b20eb04001c40a004f0268104018005,18,0x3f00950072054c0808102027c04280898141027e01e801e0140021600d009e813c⟩, ⟨0x1ac908003ac1a009904081c40c0041,6,0x53808a00c4018409f813d⟩, ⟨0x6b244b210007583841a0099043814009e041,24,0x1140258053809500fe01f8021804402c200d801e009c02be040408101400216044c0a0813f027a00d004a0136⟩, ⟨0x1b2308083ac1c2071028013c082029,19,0x2940800096014e025403f807e0086011001b003c020204080a0010b0226050409f80a9⟩, ⟨0x6b244b20eb0708340132090028013c082005,60,0x1a402dc027809e023a01200250051023200b00268007001000f802481420168016006b0133014e029405000c801ce03f407e00fb01d0056c04e01630152058809d01380158008401001560186043008301390276042001580cd021404340870114028204fc09e80dd026800d009a80d3⟩, ⟨0x1ac912c84041e20eb0708104018005,45,0x130084000002d806500a8015804a814901300210028804d0096001c0040049007a050802c0133014e029405000e701fa03f007d80e80202040808601060280042c0878114022a050409f813d01ba04d001a00a9⟩, ⟨0xd648aa84b208003f81f40f206e03681a00ce04f,17,0x8100fa020c044008200a200e004c0142022804580a0813f027a04d001a00a8⟩, ⟨0xd6489641d60e106803341920c004c824010e0800260104078030,37,0xcc01d800a80470073006004a809100370236046802480b50266039c082810301dc0430083013b021000ac066810a021e050409f813d01ba04d001a0094026c034c07800d7⟩, ⟨0x1ac912c84041d60e10680334192099048021c0fa071037013c098041,24,0x2cc029c05000eb01d2059c04a8057012c0404081010c020c011801b003c0280042c01a00a90226050409f813d⟩, ⟨0x353a25908083ac1c2099048013c082005,34,0x2c016701ce03a8052816800d2041c09d0138029e008403a007c004e00d8035807501380594054810c020c04f801580cd021404fc09e803402a205900ad013c⟩, ⟨0x359225908003ac1c20d004c82400f8041,30,0x6400dc01be024c0af812c015404c809800db01ae036805080e601f2023005280c30206043008300cd021404fc09e80dd026e025009b00d3⟩, ⟨0x88014409e0410148044018005,5,0x10003a008c0120002⟩, ⟨0x1a9d12c83ac1c2099048013c082005,46,0xa3812a02ce018404800f001ae01d0034803600d601d4083809c0274057c057013801580084010016b00ae05a80b48164018604f809c813b021000ac066810a021a050409f813d0278037401a0094026c034c0a8815a⟩, ⟨0xd6484001d60e1068033c1920c104c822010e060,8,0x1ec023c0a4012a024c051c06b80d3⟩, ⟨0x359210007583841b00d00678334170099044021c0c004c,5,0xc4011a053406980f0⟩, ⟨0x1a9dd3789642000eb070834019e0c104c821c0e2051,17,0x1250296052006c016e00e801a8034816d01a804f8085013c012804d805700dd⟩, ⟨0x1a9d12c84001d60e1068033c1320900288104060010,43,0x46c01f0126016802d80150030006e012409980e702de058404e005702be05a80860106021e050409f813d01ba04d001a0094026c034c0560020027204ec08400c3020e04e809c00210056033409e010a⟩, ⟨0x1ac912c83ac1c20d006783001320900438200082030,27,0x46c01f0126016802d80150030006e012402c013301ce0430083013b021000ac066810a021e050409f813d01ba04d001a00d3⟩, ⟨0x35922590e783841b00d00678304132087,14,0x7a008e017e0538095811b024e049804a013601a602b806a00dd⟩, ⟨0x6a744b20eb070826412005102080c0020005,47,0xbc015002d016c05c80a18142014e029405000eb01d403a40b8803c0138059405481700158008401000c3021804180a0010b027204ec084002b019a043c0a0813f027a04f009b8134026c00d00a8815a00f605b009f010a⟩, ⟨0x1ac912c87381d60e1068033c182099048023810e0510208044018005,26,0x348026020e02700a300e902ca02a404680b801b003d806800c6029002d808200ee027c042809e8094026c034c06a00dd⟩, ⟨0xd6489641d60e1068033c182099048023810e0510208044018005,19,0x50c01e81420140028803200db01b404c40b9012502e8040c0860106027e04f409a0034⟩, ⟨0x6b244b20eb070834019e0c104c824011c0510208044018005,24,0x178030406800ad01b403c807980f4018c031c092811f023402ac0ba80d40186040808200ee019a042806e80d3⟩, ⟨0x353a25907583841320900288104060005,46,0x49012b01b60324053809f013801640030161015200c401800cf006e001c072004900b004cc0738176003c0040011800202e60430083010d021e050409f813d027804d001a0094026c034c0a8815a00f605b009f010a⟩, ⟨0x1ac912c83ac1c20d004c821c102041,7,0x2700af8161015204f404a0136⟩, ⟨0x353a25908003ac1c20990480104060005,53,0x8700020368042816e00e800f00018035013801a4053015f02da05a808081020280042c0898137012804d80570107027404e001080d402e205e0056002002ac05dc01a010d028204fc09e802b027204ec08400cd018601ec0b6013e0214056809e00dd⟩, ⟨0x1a9d12c83ac1c20990480104060005,35,0x11401e00a7014a027007580ea02ca05e40b88178015800800ab01770186050008581390276042001580cd021a050409f813d027800d00a8815a00f605b009f010a⟩, ⟨0xd4e89641d60e104c8240082005,20,0x2be02b00b280200138009001b017a018604e409d8108027a00ac066813c021400d00a8815a⟩, ⟨0x359225907583841a009902080c4018005,10,0x4d815f02ca027001b0047027a03340850034⟩, ⟨0x359225908003ac1c20d004c82440e0041,8,0x136057c065809c027a033408500dd⟩, ⟨0x35922590fe07802000eb07083701a009904001c409a030,23,0xd403b80a601ae036804980a40120040c0830109027c04280898141027e04f409b8034012804d8069809d⟩, ⟨0xd4e89642000eb070834013209104302000e2030,24,0x178010006d00ba01f00314068817e026004a408d0117029e02a805580c3019a04f0085003401a600a406000dd⟩, ⟨0x1ac90f004001c20d8068033c140060,4,0x1e403d8048808f⟩, ⟨0xd4e89642000eb07083601a009904882000e2030,29,0x1450172046c092012a0250060003d8075006a0298046006d027c04280898141027e04f409e01370068025009b00d30180037404e817f⟩, ⟨0x353a25908003ac1c20d004c8244082030,36,0x29001ec092007f0260029c01c80a3011401b80a181420140036c06c80d8030205fc0b0803c02fa0430083013e021405000858113028204fc09e813c026800d004a0136⟩, ⟨0x6a744b20eb07083641a009904881c4082030,34,0x21005800b4029c0738039020003a803800a502a001400a18142014003dc06d80850218041808781130228050409f81340152060801e0140021600d009e813c⟩, ⟨0x1ac912c84041d60e106c034014007c03881bc09a005,27,0x300260049012a04cc0a1009701ce028005380ea01fc022c0528101020404300830140021604fc09e81340068025009b00a9⟩, ⟨0x6c8c1d60cc03f81f40f6071037813809a03c01800a4018005,23,0x44400b8016003600640070009012a0218029009700820404081009a003005000858112028204fc03c0079⟩, ⟨0x1ac912c84041d60e106c034014004d02080c0018005,30,0x50005501fe029c0c28075006a014c03c807800ae02980c2003900f404300830113022a050409f8137015200f004e01650280042c01a013d⟩, ⟨0x6a744b20eb0708264082005,27,0x2c0091006f01e001c40a78074030c060c04e0165030405f0014817b020603b809f013d019a04f008500dd0268034c0a8815a⟩, ⟨0x353a0eb07083601a00b5054826412204c,4,0x244046803880ca⟩, ⟨0x138096439a0d8050026412408a,6,0x5a811b0154048c09080dd⟩, ⟨0x6a744b210107583841b00990388130060005,70,0x2002d0064033005280a001d803a8074806900bc041c047013a025404c409c011b0234008405e00140006000800a800000cc01c80c400f000e80384082810301dc04f809d81080056050409f8094026c05440ad00d601ba00200038049019e0390099810c020c04d0054818900c0061c06980cd0214030c01e0140021600d009e813c⟩, ⟨0x6b244b21fc08083ac1c20c1038813406a005,14,0x27000c0284029c05000eb01d20430083013f027a04d001a00a9⟩, ⟨0x359225908083ac1c20d806802800fe0710280134060005,12,0x30801140220113028204fc054803c0280042c01a013d⟩, ⟨0x6a744b219908083ac1c20d804c81c4060005,54,0x58802100f600a003a818c014e03e80470138028804e8034805e00be062c057012a02400490055811e0262046c08e0119023403840618101027c00ac066810a012804d8069815a01ac0374005018a0068050409f813d027801240998060030e04300830134⟩, ⟨0x353a25908083ac1c20d804c81c4060005,31,0x41c09d00690270030400780be019c0634005018a018604f80850141027e04f409e003401a6035806e8049019e03900998060030e04300830134⟩, ⟨0x6b244b21fc0e406402020eb07083601a00c4058022010e0710268100020005,27,0x2ec01080af0270052809d006900bc017c0c5800a01c204f801580cd0214050409f813d01ba00d0024813300c004300830134⟩, ⟨0x1a9d12c84041d60e106c02640e2005,47,0x1cc03a018f015c048008c00ab0262047008d0066003e00000128013008e063808180ee027c04e409d81080056050409f813d01ba05440ad00e4001000d00038049026604300830134031201800c380d3019a04f008500c3⟩]
def os : List (Nat × Nat) := [(341,0xd9189642000f10758320140099048021c0a004f0268100018005), (342,0x22005002080a4022005), (343,0x353a25907583841a20700340040018005), (344,0xd4e89641d60e106882640d0005), (345,0x1ac912c84001f20f107583a01c20c804c82400a004f0268100018005), (346,0x6a744b20eb0708344132005), (347,0x1ac912c83c41d60e1068026410e069), (348,0x359225908003e41e20eb0708340132087), (349,0x1ac90f884001d60e106e03401320790340180082038), (350,0xd6489643e210007583841a009904381e40d0041), (351,0x359225908003c41d60e1068026410e041), (352,0x6a744b20eb04001c40a004f0268104018005), (353,0x1ac908003ac1a009904081c40c0041), (354,0x6b244b210007583841a0099043814009e041), (355,0x1b2308083ac1c2071028013c082029), (356,0x6b244b20eb0708340132090028013c082005), (357,0x1ac912c84041e20eb0708104018005), (358,0xd648aa84b208003f81f40f206e03681a00ce04f), (359,0xd6489641d60e106803341920c004c824010e0800260104078030), (360,0x1ac912c84041d60e10680334192099048021c0fa071037013c098041), (361,0x353a25908083ac1c2099048013c082005), (362,0x359225908003ac1c20d004c82400f8041), (363,0x88014409e0410148044018005), (364,0x1a9d12c83ac1c2099048013c082005), (365,0xd6484001d60e1068033c1920c104c822010e060), (366,0x359210007583841b00d00678334170099044021c0c004c), (367,0x1a9dd3789642000eb070834019e0c104c821c0e2051), (368,0x1a9d12c84001d60e1068033c1320900288104060010), (369,0x1ac912c83ac1c20d006783001320900438200082030), (370,0x35922590e783841b00d00678304132087), (371,0x6a744b20eb070826412005102080c0020005), (372,0x1ac912c87381d60e1068033c182099048023810e0510208044018005), (373,0xd6489641d60e1068033c182099048023810e0510208044018005), (374,0x6b244b20eb070834019e0c104c824011c0510208044018005), (375,0x353a25907583841320900288104060005), (376,0x1ac912c83ac1c20d004c821c102041), (377,0x353a25908003ac1c20990480104060005), (378,0x1a9d12c83ac1c20990480104060005), (379,0xd4e89641d60e104c8240082005), (380,0x359225907583841a009902080c4018005), (381,0x359225908003ac1c20d004c82440e0041), (382,0x35922590fe07802000eb07083701a009904001c409a030), (383,0xd4e89642000eb070834013209104302000e2030), (384,0x1ac90f004001c20d8068033c140060), (385,0xd4e89642000eb07083601a009904882000e2030), (386,0x353a25908003ac1c20d004c8244082030), (387,0x6a744b20eb07083641a009904881c4082030), (388,0x1ac912c84041d60e106c034014007c03881bc09a005), (389,0x6c8c1d60cc03f81f40f6071037813809a03c01800a4018005), (390,0x1ac912c84041d60e106c034014004d02080c0018005), (391,0x6a744b20eb0708264082005), (392,0x353a0eb07083601a00b5054826412204c), (393,0x138096439a0d8050026412408a), (394,0x6a744b210107583841b00990388130060005), (395,0x6b244b21fc08083ac1c20c1038813406a005), (396,0x359225908083ac1c20d806802800fe0710280134060005), (397,0x6a744b219908083ac1c20d804c81c4060005), (398,0x353a25908083ac1c20d804c81c4060005), (399,0x6b244b21fc0e406402020eb07083601a00c4058022010e0710268100020005), (400,0x1a9d12c84041d60e106c02640e2005)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 341 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x2d21684b3e59d2c89640b1a5852bf95e4ae656c26912a08ca462206102480e30817d0b705b62d816b0b3c5842c115e0ac453a29c14d8a644f027411888bc4562090fe87e43c81d70ea866c2be15e08303d41e20ed06f036c19c0cd0550290122073033817c0b2038 else (if page<2 then 0x487a43121290447fa3c91b88d946923251908c345f22f516e8b6459227113087942a214909a84741d20a104c7f03f41f94fc87d63e79f30f7e7b63d19e78f2e77c3bc9dc4edc76c3b21d50e487203739af8d786b73549a40d1866432998bcc5862b3151860c205ae else 0x614309d836c196073025804bfc5f9afc57d8bdd5ebaf557a4bc95e12ea5732b865c0ae016f0b705af2d21664b2d594ac8d640aee5762ba158cabb559aa4d4eca685322955486a39506a82d412a08503a8193d89dc4eda7613a09bc4cfa6613109654b1a56d27e939)) else (if page<4 then 0x822410e08103f81f40d605b02280b4001fcefdf7eebf71fb4fd17e6bf05f4af717b03d7debcf5d7ae3d25de4eec7643b1dd4ae8b73fb9bdccce076e3370db82dbf6ddb6adb54da96d335ddaded616afb521a8ad2b68834099e4ce7661b2f5962ca263eb199894c3a else (if page<5 then 0x9584aae5552a694bca5652929393c49da4eb26c935496a4af25691e48ea473224911c88a443220905c82a413208902480e4051f98f8c7ae3a51a58d2468e3451998cbc60e2f916e8adc48a235114880c39e15b09483cc1da0e7072838c1ba0db06c835c1760ab045 else 0x133398ecc6e62530b984cc2260f30297fcbf65f92fa97bcbda5d52e49644af656f2b3))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4792 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 2, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4792 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 322) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4792 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942) (seedRef (i)-0) := by
  by_cases hh192 : i<192
  · by_cases hh64 : i<64
    · have h := origin0Pg0 ⟨i-0,by omega⟩
      rw [show 0+(i-0)=i by omega] at h
      exact h
    · by_cases hh128 : i<128
      · have h := origin0Pg64 ⟨i-64,by omega⟩
        rw [show 64+(i-64)=i by omega] at h
        exact h
      · have h := origin0Pg128 ⟨i-128,by omega⟩
        rw [show 128+(i-128)=i by omega] at h
        exact h
  · by_cases hh256 : i<256
    · have h := origin0Pg192 ⟨i-192,by omega⟩
      rw [show 192+(i-192)=i by omega] at h
      exact h
    · by_cases hh320 : i<320
      · have h := origin0Pg256 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
      · have h := origin0Pg320 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4792) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.u13Bank9942) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg322 : ∀ k : Fin 4, 4792 ≤ seedRef (322+k.val) ∧ seedRef (322+k.val) < 4852 ∧ seedMask (322+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (322+k.val)-4792) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 322 ≤ i) (hi : i < 326) : 4792 ≤ seedRef (i) ∧ seedRef (i) < 4852 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (i)-4792) := by
  have h := origin1Pg322 ⟨i-322,by omega⟩
  rw [show 322+(i-322)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 4792 ≤ i) (hi : i < 4852) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1) (i-4792) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 4792+(i-4792)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt1 (i-4792) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg326 : ∀ k : Fin 15, 4852 ≤ seedRef (326+k.val) ∧ seedRef (326+k.val) < 4916 ∧ seedMask (326+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (326+k.val)-4852) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 326 ≤ i) (hi : i < 341) : 4852 ≤ seedRef (i) ∧ seedRef (i) < 4916 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (i)-4852) := by
  have h := origin2Pg326 ⟨i-326,by omega⟩
  rw [show 326+(i-326)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4852 ≤ i) (hi : i < 4916) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (i-4852) := by
  simpa only [show 4852+(i-4852)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt2 (i-4852) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<4916, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State2) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs322 : i < 322
  · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
    have v := h (seedRef i) (by omega)
    rw [origin0Lift (seedRef i) lo hi, ← eq] at v
    unfold seedMask at v
    rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
    exact v
  · by_cases hs326 : i < 326
    · obtain ⟨lo,hi,eq⟩ := origin1Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin1Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin2Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 60 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 60, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<60) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<60) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State3]
  by_cases h : i<4916
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-4916 < 60 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-4916) hj
    change Sat f (wantedMask (i-4916))
    rw [q]
    exact outGood f good _ hj
