import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x10e004, 0x6f5c16a05802200d404001900a0030010005, 0x82408802400a0030010005, 0x84408802400a0030010005, 0x6f5c08802400a0030010005, 0x6b204121cc07583400ca03500a0030010005, 0x36460eb05400d406002900c8030010005, 0x6c8b4dc111075838415009803c01a00820300100030010005, 0x2220eb05401a00cc03801800a4010005, 0xc8044012005, 0x4401a005, 0x6a744420eb070834001a005, 0x11104001c40ca0500180064022005, 0x19b808c02600f205701a8080022005, 0x3593a6e13804041d60e104c02400f207103400c0022005, 0x26005, 0x6a734db9b808c03e41c20d901c0080028005, 0x6402a005, 0xd402a005, 0x9382300580148080032005, 0x2220f807582a00d00300148098032005, 0x9402a00d003501800a4032005, 0x1a80a404a005, 0x10a05f02980eb04001f40e205002680f0060005, 0x66e023009e04c01e4092005, 0x4400600200088038018008, 0x30010005002080f00700300100044018008, 0x4400a00300100044018008, 0x4600b002000c8058028008, 0x4600f202000c8058028008, 0x6c8b58e11802d015009202000f8064028008, 0x10007d03c81a00b00350100064028008, 0x36fa0f807901c80b00350100064028008, 0x8c01e40b00350100064028008, 0x4600b00380100064028008, 0x8c01e40c20410100064028008, 0x46006e035010007c032008, 0x11906002000d404101b80c003200a, 0x1d600b, 0x8540b803c010006802800c, 0xdeb81f40b6035010007c02800c, 0xdeb81f40b603c010007c02800c, 0x6f5c0f605b01e008002800c, 0x11e00f, 0x19760490240024010, 0xcbb0240114010, 0x2aa0a003000fe04101a80a4040011, 0x288134092011, 0x308144092011, 0x388144092011, 0x30814409a011, 0x38814409a011, 0x3881840a2011, 0x65d82e014806082c415209204001c40d006702c0140092012, 0x2b807c032017, 0x12e017, 0xcdd65dc130018, 0x66e0130018, 0x2080e406a019, 0x3c8104072019, 0x2c815c092019, 0x308164092019, 0x3c81640aa019, 0x3645ac703c81680b2019, 0x3c81840b2019, 0xd64e79c2020eb070830416a0b103c81c40d0019, 0x16c03e01b, 0x6781bc0be04f825811c01e, 0x66e013c01e, 0x3f810407e01f, 0x14006002000f204101e00d4060020, 0x155050018004101f00e0060020, 0x19b804c0240114021, 0xeb04f0260120021, 0xeb0600260120021, 0x14a025, 0x3380dc052027, 0x6798150028, 0x4b2028, 0x7482c4152029, 0x3f010007d03a01c40d806802e0140078030, 0x5c010007103701a00a0030, 0xd9183ac0fe07d03881a00a0030, 0x162031, 0xda03d01780b805a8290128034, 0xda03e41aa0bc05c02d4148034, 0x6d01fa0d505c02d4148034, 0xd3703ac168034, 0x4ca034, 0xbc02000fe07903a01a006e035, 0x1f407a035, 0x1babd656a741c20dd04001d00e2035, 0x3e81e40ea035, 0x6eac3f80eb07081e40ea035, 0x1a6e0db03d81d60be05c029812c036, 0x4ce036, 0x19e612702a0130039, 0xbe03f010007d03a01c409a03c, 0xbe03f010007d03d01d00b803c, 0xdd585f01f808003d01d00b803c, 0x15509c008203d, 0x15509380fa03d, 0x35959e70758300158040, 0xd3703ac180040, 0x4e2040, 0x4081fc0fa041, 0x7f01e00eb07082040fe041, 0x12c07f01fc0f00758384102041, 0x6082e4162041, 0x6082f4162041, 0x6082fc162041, 0x18a045, 0x3539a6d0e403a01b00d0067822010e048, 0xd4e69b4190048, 0xd6569bc190048, 0x3481640a2049, 0x1e00eb04801840a2049, 0x21407581c40d2049, 0x192049, 0xe603b01b80d0066832811804c, 0x7301d80d0066832818804c, 0x22107a03b01b00d5068033418804c, 0x353a1cc075834018804c, 0xd6407301d60dc06a834019204c, 0xd646a6c19804c, 0xd656a7419804c, 0x1560aa8520270133096049c04c, 0x3e81c40da04d, 0x9c419a04d, 0xd6481680ac054, 0x1aa055, 0xd6481f40ba056, 0x1b2059, 0x1f40ba05b, 0x3f81f40f605b, 0x8843c01c807903841b00d006783341920c60500248110060, 0xf003841bc0dc06c0340140060, 0xf004001c20dc06c0340140060, 0x8802000f807883ac1c20dc06a8340182060, 0x3645ac706d0364192060, 0x522060, 0x4081fc0e2061, 0x7382020eb070833c10e061, 0x70837c1b2061, 0x36a1b2107303900cc064, 0x3f81c40de067, 0x36a5b2307581e40e2069, 0x1d2069, 0x1baa07c03c01d6069, 0x1b7cda683c00e006a, 0x1d606b, 0xd9183c01d6070, 0xdbe6d3c1e0070, 0x4081fc0fa071, 0x3755b7b07c03c80f0072, 0x1b7d07c03c80f0072, 0xdd46dec1e4072, 0xdd56df41e4072, 0x1d6073, 0xd9183e01d6078, 0x6b241f0078, 0x1f2079, 0x6f583f8100075838418207c, 0x6eaf5921fc08003ac1ac07c, 0x37561fc08003ac1c207c, 0xdeb6ea41f807c, 0x6eac1f807c, 0xdeb6ea41fc07e, 0x6eac1fc07e, 0x202081, 0x6482a4112087, 0x7381dc0d00678328112087, 0x67827c11e087, 0x29c11e087, 0xdeb6a7028011808003c41d60e807083401800b50588260120087, 0x126087, 0x7381dc0d0067832812e087, 0x7381d60e1068033c13e087, 0x67832418e087, 0x39c0eb06f034019e087, 0x7e039010007c83601aa0d006482e0152088, 0x1d608b, 0x4420df06e02f01740a004f025012408c, 0x8841b80bc050026812808c, 0x22106602b012008d, 0x13608d, 0x14208d, 0x7381dc0d0067832818c08e, 0x6c01800b105702b0150090, 0x6c01e00b105702b0150090, 0x6c01e00c005882b8158090, 0x7f42000eb0680300162090, 0x4420da05d0278136092, 0x8841e40e106f835019e092, 0x8841e80dc06c0354188094, 0x35416a095, 0x35418a095, 0x3d41aa095, 0x6f81fc0c005f82e815c09e, 0x49e09e, 0x70837c19e09f, 0x3841820a1, 0xd203ac1500a5, 0x7482c41520a5, 0x7482c41520a7, 0x7a01f00e907303901900a8, 0x4b20a8, 0x6082e41620a9, 0x7482e41620a9, 0x7883041620a9, 0x7883a41620a9, 0x7c83a41920a9, 0x1d60ad, 0x1d60af, 0x80830417e0b1, 0x8083c41820b1, 0x9c42020b1, 0x4ca0b4, 0x30417a0b5, 0x7c83d41aa0b5, 0x7e02000f907a03a01b00b8, 0x1d60bb, 0x4e20c0, 0x8083e41c20c1, 0x8083f41c20c1, 0x8083fc1c20c1, 0xe203d41900c5, 0x6a83341920c5, 0x3641aa0c5, 0x3e80fc07c03d41c80c5, 0x7083641ae0c9, 0x7c83841b20c9, 0x7c83c41d20c9, 0x1d60cb, 0x3841ba0cd, 0x1ac9070837c1a80cf, 0x70837c1ae0cf, 0x70837c1b60cf, 0x7f83841be0cf, 0x7c02000f107703b01d00d0, 0x7c83841b20d5, 0x3841ba0d5, 0x3ec0fe07c03dc1cc0d6, 0xd4e89641d60e1, 0x8083e41e20e1, 0x8083f41e20e1, 0x1d60e5, 0x1d60e7, 0x1da0eb, 0x1de0eb, 0x1e60eb, 0x1f60eb, 0x69bb3ce0eb, 0x33d20eb, 0x34d80eb, 0x6df36460eb, 0x364a0eb, 0x369c0eb, 0x36fe0eb, 0x5560fa, 0x55a0fc, 0x410111, 0x418111, 0x42a111, 0x37ae111, 0x41a119, 0x420119, 0x42a119, 0x37ae119, 0x410129, 0x41a129, 0x37ae129, 0x418141, 0x428141, 0x37ae141, 0x41a149, 0x41214d, 0x428171, 0x37ae179, 0x41217d, 0x42817d, 0x37ae17d, 0x46219f, 0x4421a5, 0x4381b1, 0x4401b1, 0x4481b1, 0x4581b1, 0x4621b1, 0x4421b5, 0x43a1b7, 0x4401b7, 0x43a1bf, 0x4421c5, 0x4401c9, 0x44a1c9, 0x4421cd, 0x4401cf, 0x4481cf, 0x4521cf, 0x45a1cf, 0x4601cf, 0x4401e1, 0x4481e1, 0x4501e1, 0x45a1e1, 0x4401e9, 0x4401f1, 0x4481f1, 0x4581f1, 0x4601f1, 0x4421f5, 0x43a1f7, 0x4401f7, 0x4401f9, 0x4581f9, 0x4421fd, 0x15509c04c824e, 0x1560aa84e0264, 0x3371977, 0x33cd9b9, 0x33d19bb, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3641ac7, 0x3645ac9, 0x3649acb, 0x3699b21, 0x3755b23, 0x36f5b4f, 0x36f9b51, 0x36fdb53, 0x37adbab, 0xda8679841212807582a006a03000c8030010005, 0x55426408083841820b1, 0x3ac1c20d006702c4120087, 0x7c02000f107583401620a9, 0x22107583841b80d606a033c134092, 0x3645ac7070837c1a80cf, 0x3ac1c20d00588264120087, 0x1a9c08083ac1c20d006002c4120087, 0x2800eb060027813008003f8104060020, 0x1b2312c07382020eb070834019e0c004c024010e030]
def ts : List Step := [⟨0x8083ac1c20d006002c4120087,58,0x1500630102020c01f000d004000240160039027e0500033004600b401740090058027c029808200a001ea03d005f0120001604f0096812902b00464089010c029c03fc0a5014701e605140ab00a901a8035407d009e020603ec0a40100015e003c000005302a203780250155⟩, ⟨0xd64078039810007583841b80d80680144092011,10,0x3b80ba00f80224017803001f003a40a100fe⟩, ⟨0xd6407381e20eb07083601a00c005882a4120087,49,0xae0222042408381060210006c0ad007001e204c409380c1025004d409a013302a4034807d00fe00a601280ac800900720554005002c027e050007e0143028a003c0578000016602ac07480f901b204f406380b102a2040c07d80de⟩, ⟨0x1a9c0fe07d839c1c80db03c01d60e106c034019e0c906002f81620a90438080032008,36,0x48009402f006b01e40138069804f01a00330038007601ee025801300fe00a6019c05800ab01d203e407600ee016601100a000fc0286016009e80c70162040c07d80de⟩, ⟨0x6b2039c0eb07083601a00c005882a4120087,62,0x53810800d4006c00d015a00e2057006300f10262049c09c012402440304094011f023c047008e80be02b6035006a80dd01fc02700a58101013c03e8029804a017e05640320009001400b009f800f015e000007700b30074016009e80c70162054408180fb01bc019c01c814001f8050c0a28155⟩, ⟨0x11907f03ac18004101c00c004001f,13,0x47008a0444053810b0218040c07d809c0296040404f00fa⟩, ⟨0x12907f03ac18004101a80a4040011,12,0x5c0440053810e021e040c07d809c0296040404f00fa⟩, ⟨0x1ac80e703ac1c20d006002c4120087,65,0x1a02b401ac03800ef012600540af80f1026c04c409380c10250048008f811e023a013405e00ce02ba0210011015e0074016009e8044018e03b805580b10166035006a80fa01f003e407480fe00a6054402500bf02b2019003380de020603ec008800900720554005002c027e050007e0143028a003c0578000⟩, ⟨0x73c2000eb0680300162090,9,0x152017c02f009a8120025804b406a00d5⟩, ⟨0x2800eb060027813007f03e8104060020,2,0xab8069⟩, ⟨0x3ac1c20d006002c4120087,58,0x1e0072003802c801b00bb010200ac0148019001400240160044007204fc0a0006600ce0588089010c0210016800900a80146053802c014a027a02080a380c701d603b80760160016202cc0b080bf02b2012806f00d401f203a408180fb02900400057800f0000014c0a88155⟩, ⟨0x6f5849c0fe07e03e01e00eb04000d404001f00c8050018008,26,0x8c0062004e02180428042007e007c02e0065013402500a500a5014e053808180fb0138052c080809e01f405100a100fe⟩, ⟨0xd4e07381fc0fc07c03c01d60d00678278130090043820006a030,38,0x4a809b0062006003880b2017600ac00d8019021804200b2000a001200b00220039027e050007e014301f403e40748096013c05240a30144028403f8057800f002400000638049⟩, ⟨0x13807382020fe07e03e01e00eb070834019e098048021c06a030,29,0x7e00be018402c805c00ca046408b0092014c02a00a70097029402800a380f3028a0594063808c0162023808180fb029a04080548104⟩, ⟨0x6b235361e007083781b00d005001c40a2011,5,0xea00f802200198034⟩, ⟨0x1bd707e03e01e00eb03800d404001f00c8050018008,16,0x5000fc05300200136027404a809701f4025804f0149028c05100a100fe⟩, ⟨0x1ac813807301fc0fc07c03c01d60d004f020006a0300100064022005,33,0x4002c01bc027007800fc01f00460033006805a002f80240036043008401640088031c07c00e9020603ec0a100fe020800480a000fc02860514004800a⟩, ⟨0x6f5b5901e007e03e01e00eb07083781a00a004000d406002000c8050022008,28,0xf801fc0750050010a02200b3803f0080021004c001f00b8016804d0094013a0528052814e0138052c080809e01f405100a100fe⟩, ⟨0x1bd70cf03f01f00f0075837817c09f04701c006a02000c8050018008,15,0xdc00e8043013605a004a80fa012c02780a481460288050807f010c⟩, ⟨0x35902700f0073033c0fe07e03e01e00eb070834019e0be05a8280130090043820006a030,33,0x100de021003c007c02ce00cc0b5801b021005a806400ac02d20028004802c0072012009f814001f8050c0a280b501f003a40a100fe015e003c0090000⟩, ⟨0x3592270110878039010107583841a00cf054828013009004381e40e205102600d4060011,32,0x2a6039805c808701c601dc05500b200f401f402d8072028600c401a000e01f403e00748148020002bc00000a90250017409e014a012405340810147⟩, ⟨0x4041d60e106802c4120087,56,0x82050001c013f005a05b4030805a0232014805300a8029c024802e8097029402800a3816c017a04c0090011a024e04a009e012b025a04a8094816601b201600a800d701ac038407000df01b002a406a00d5016a040c07d814101fa0534081005302a205540648163⟩, ⟨0xd4e08841e80eb06f83701b00d505e02a014009e04a024010e05101a80c0040019,30,0x3980150026043408500710004000c071806f0170030805b00d401ba03f8063801100120028016013f0280003c0578016009a03f00a18000⟩, ⟨0x6d433cc11107582a006a03000c8030010005,4,0x21c053c0830105⟩, ⟨0x353810007583841be0d806a834019a0c805e02a014009e04a024010e05101a80c0040019,22,0x71007802de04a0092812e011203e007480f1006000bc03880fe005804fc0a000fc0286003c00000af⟩, ⟨0x35901ce08804001e20eb070834019e0c105a82a012008701a80c0040019,41,0x12800f0022807200f002e201f0017803000e202c805d802b0032006c07c00f901d2032405880f101b4030c0aa000600120134005002c027e050007e0143028a003c0578000016605100a100fe⟩, ⟨0x33cc11107582a006a03000c8030010005,7,0x2740a6014e02e0042007d009e⟩, ⟨0xd4e04001d60e106f83601aa0d006683201780a8050027812008701a80c0040019,24,0xf204b806200c5011205c407c00f1006000bc03880fe003605cc004800a005804fc0a000fc0286003c0578000⟩, ⟨0x35901ce07883ac1c20d0058824010e035,56,0x25001e004500e401e005d003e002f006001b40388068016404f405d80d9005605c800c801b02e603c40aa000601f003e4074810301f605100a100fe00a603240b700b3018e01240588151001200e40aa800a005804fc0a0000f015e000002680d102c603f00a18145⟩, ⟨0x11083e41d60e106f833c1780b805a82a0124034,6,0x2a80ca0182048408d80fa⟩, ⟨0x359010007c83c41d60e106f83601a00cf05e02e01500a00490144068011,18,0x75007c011200bc018007101d003bc099812e02ec03e007c814201fc015c0a18145⟩, ⟨0x11083e01d60e106f834019e0bc05c02d41500a004f0248120034,28,0xf0020005c00e500a802dc061805601e2032806000c1026e04a0090811b01a8037407b00fa01f003a4076813d00b0040c07d80c7⟩, ⟨0x1a6e0e704001f00f107583841a00cf05f02f01700a8050024010e03801a00c0040019,39,0x130004001400bc0064056802b017602c8066809301e403bc09c81330264048c0bc00f601ee03e005800f901d202c407600ee01660024005002c027e050000780af0000013407e0057⟩, ⟨0x34dc111075838415009803c01a00820300100030010005,4,0x294001c0a70108⟩, ⟨0x1ac80e703c41d60e106802c4120087,55,0x5380a5010c02a800400780177003605e804980ef026605d8050817900d801b803400da027a015c02c017500c0034407c00f9020603ec0a2014201fc014c064816302dc02cc063804901620544008800900720554005002c027e050007e0143028a003c0578000⟩, ⟨0xfe04001e00eb07081500a204901a808003e01900a0044018008,17,0x1e00500430052014e013a025404b803101f4025804f0149028c05100a100fe⟩, ⟨0x1ac811084001f20f007583841be0d8068033c1520a0044021c0a2035010007c032011,22,0x978089024e00c8038007b01a601c40be00f101040304094013c01f403f80578145002200240050000⟩, ⟨0x6b235361e008003841b00d005001c40a2011,5,0xea011201f001a0033⟩, ⟨0x1ac808003e41e00eb070837c1b00d006782e01520a0048022010e05101a808003e019,24,0xe801c404480b401e2055004b817e027404b8093017d0288050807f002c027e050007e0143028a003c00000af⟩, ⟨0xdeb6b2044221410484001d60e106a834018207f038814006a03000a0030010005,29,0x7500e2014403d8091002e024004c805a000a0288094013c01ec03dc0a30144028403f80a28114022e04540a6009d029c03e804f00f1⟩, ⟨0xd6407381f20eb07083601a00b1054824010e035,69,0x35012000f403a800c00e2023405a0089027404b8093018001e202600a60154013a052808a8113014e05380838106020a042000d817f01ec03dc04e014b0202027807d01460288050807f0053019205b805580e901f203b80598049008802c40a88011001200e40aa800a005804fc0a000fc0286051400780af000005ec0678163⟩, ⟨0xd64088439c10007803ac1c20d0067821c0a20350180080032011,39,0x538084009d003202540158033017601ec059007102f803c404100c1025004f007d00f901d2025804f0149028c05100a100fe015e02cc022014001f8050c0a280b1002200240050000⟩, ⟨0x35901ce08003e01e00eb07083601a00cf050021c0a20350180080032011,23,0x22402000f10040026c0aa0095012e05f8097018201f4025804f0149028c05100a100fe016600440048000⟩, ⟨0x6b2039c0eb07083601a00b1054824010e035,53,0x89025c01000c000f1004202600aa009a013a052808480a7029c041c08301050210006c0c181810138052c080809e01f405100a100fe00a603240b1816e01dc02cc02480b102a20044004803902aa0028016013f028003f00a18145001e02bc000017b⟩, ⟨0x35380f907803ac1c20df06c833c0a2011,9,0x970062055003880f001ce05100a100fe⟩, ⟨0x35380f007583841be0d9067814406a02000c8050022008,16,0xe200c4045809801fe00800c280fa020202780a2014201fc03b4042008f⟩, ⟨0x6a701e00eb070837c1b20cf01a80c004001900a0044018008,19,0x3c004d015400420528084814e020c042000d8186010803e804f014b020205100a100fe⟩, ⟨0x1ac80e703ac1c20d0058824010e035,30,0xc1001b023a05cc05e8184030e035006a805302dc02cc02480b102a20044004803902aa0028016013f028003f00a18145001e02bc000017b⟩, ⟨0x1ac811084001f20eb070837c1b00d006782f01700b1054828013c0920480144068011,24,0x2b401c409880e3027602e006e00c2016c032c06d80c301e2015406081280242035006e80fa01fc015c0a18145⟩, ⟨0x359010007c83c01d60e106f83601a00cf05e02e01620a905002781240900440144068011,16,0xe801c404480b401e2055004b817e027404b809301890288050807f0145⟩, ⟨0x1ac811087381e00eb070834019e0bc05c028012008702880d0028008,53,0x14e013a001004a804b0062015003880e200de01ec03c0080017002dc06180f10180030409401250242035006e80fa01f003a404b009e029205180a2014201fc03b4059800a005804fc0a000fc001e02bc00000570286051409e8058020603ec06380b1⟩, ⟨0x35901e008003c01d60e106f83601a00cf05e02e01620a90500278124090044014406802000c8050022008,26,0x11810c01120538078809b013a055004a809702fc062807d0096013c05240a30144028403f8034013d00b0040c07d80c7⟩, ⟨0x1b2307c03ac0b00410100064028008,6,0x11010c0076053804f814a⟩, ⟨0x35380f007583841be0d906782781300510208080022005,28,0x21800600a7009b013a02540188071011606340c2808f010803e804b009e029205180a2014201fc03b400880090072050007e0143⟩, ⟨0x1ac80e703ac1c20d0058824010e051,42,0xc600bd031c04b808e818b01a80354064816e016602ac07480f900920044004803902aa00b009f814001f8003c057800002f6036802b8143028a01b0034013d00b0062008180fb018e02c40a88163⟩]
def os : List (Nat × Nat) := [(345,0x8083ac1c20d006002c4120087), (346,0xd64078039810007583841b80d80680144092011), (347,0xd6407381e20eb07083601a00c005882a4120087), (348,0x1a9c0fe07d839c1c80db03c01d60e106c034019e0c906002f81620a90438080032008), (349,0x6b2039c0eb07083601a00c005882a4120087), (350,0x11907f03ac18004101c00c004001f), (351,0x12907f03ac18004101a80a4040011), (352,0x1ac80e703ac1c20d006002c4120087), (353,0x73c2000eb0680300162090), (354,0x2800eb060027813007f03e8104060020), (355,0x3ac1c20d006002c4120087), (356,0x6f5849c0fe07e03e01e00eb04000d404001f00c8050018008), (357,0xd4e07381fc0fc07c03c01d60d00678278130090043820006a030), (358,0x13807382020fe07e03e01e00eb070834019e098048021c06a030), (359,0x6b235361e007083781b00d005001c40a2011), (360,0x1bd707e03e01e00eb03800d404001f00c8050018008), (361,0x1ac813807301fc0fc07c03c01d60d004f020006a0300100064022005), (362,0x6f5b5901e007e03e01e00eb07083781a00a004000d406002000c8050022008), (363,0x1bd70cf03f01f00f0075837817c09f04701c006a02000c8050018008), (364,0x35902700f0073033c0fe07e03e01e00eb070834019e0be05a8280130090043820006a030), (365,0x3592270110878039010107583841a00cf054828013009004381e40e205102600d4060011), (366,0x4041d60e106802c4120087), (367,0xd4e08841e80eb06f83701b00d505e02a014009e04a024010e05101a80c0040019), (368,0x6d433cc11107582a006a03000c8030010005), (369,0x353810007583841be0d806a834019a0c805e02a014009e04a024010e05101a80c0040019), (370,0x35901ce08804001e20eb070834019e0c105a82a012008701a80c0040019), (371,0x33cc11107582a006a03000c8030010005), (372,0xd4e04001d60e106f83601aa0d006683201780a8050027812008701a80c0040019), (373,0x35901ce07883ac1c20d0058824010e035), (374,0x11083e41d60e106f833c1780b805a82a0124034), (375,0x359010007c83c41d60e106f83601a00cf05e02e01500a00490144068011), (376,0x11083e01d60e106f834019e0bc05c02d41500a004f0248120034), (377,0x1a6e0e704001f00f107583841a00cf05f02f01700a8050024010e03801a00c0040019), (378,0x34dc111075838415009803c01a00820300100030010005), (379,0x1ac80e703c41d60e106802c4120087), (380,0xfe04001e00eb07081500a204901a808003e01900a0044018008), (381,0x1ac811084001f20f007583841be0d8068033c1520a0044021c0a2035010007c032011), (382,0x6b235361e008003841b00d005001c40a2011), (383,0x1ac808003e41e00eb070837c1b00d006782e01520a0048022010e05101a808003e019), (384,0xdeb6b2044221410484001d60e106a834018207f038814006a03000a0030010005), (385,0xd6407381f20eb07083601a00b1054824010e035), (386,0xd64088439c10007803ac1c20d0067821c0a20350180080032011), (387,0x35901ce08003e01e00eb07083601a00cf050021c0a20350180080032011), (388,0x6b2039c0eb07083601a00b1054824010e035), (389,0x35380f907803ac1c20df06c833c0a2011), (390,0x35380f007583841be0d9067814406a02000c8050022008), (391,0x6a701e00eb070837c1b20cf01a80c004001900a0044018008), (392,0x1ac80e703ac1c20d0058824010e035), (393,0x1ac811084001f20eb070837c1b00d006782f01700b1054828013c0920480144068011), (394,0x359010007c83c01d60e106f83601a00cf05e02e01620a905002781240900440144068011), (395,0x1ac811087381e00eb070834019e0bc05c028012008702880d0028008), (396,0x35901e008003c01d60e106f83601a00cf05e02e01620a90500278124090044014406802000c8050022008), (397,0x1b2307c03ac0b00410100064028008), (398,0x35380f007583841be0d906782781300510208080022005), (399,0x1ac80e703ac1c20d0058824010e051)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 345 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x1f50f987c43e01ee8f6477c3bc1c80dc061a2ff17d0be45ec2f51798b745aa2c015e090c47e23a11b88b04161ad0d286903461a20d0866432a1940c406142fa119082839c19c0cc065030c1820ba05a82c815c0a2048822c0de063025812408203801a80cc05a028 else (if page<2 then 0x49ea499246922490a46d23491948423351908b3458a2a114e8a4441a1650b0857428212508e830414a098fba7d33e49f20f767963a11cd0e2070e3869be0dbc6d83689b28d926c534f99d4ce66622f916a0b4e54e29d9414a0850124c924c8c043b219100c7dc3eb else 0x6bab5c9aded6e6a0b4a1a4ed1d685b4259fecaa641b1f18dcc60625b0d5862c3060f30717cabca5e4ae7973ab9b5ca2e416b8b575aaacf966ab34599acc965ab245912be55caadc56dab55592aa754caa39506a8053b29d54d8a6b52827e53e89e94dfa6f5340956)) else (if page<4 then 0x882440a20310087ec3f21f70fa876439219d0cd8664256119089839c1b60d7069834417609b04081c40d601b00a7fe3fe9fd6fea7f4bf99f7af9e7c13df1eecf657ac3d5de8af2e7873be1deeef677abbbddd4ed475c3ad1d3ce8b73c39c1be8df26f8375db6cdaf else (if page<5 then 0x9914c2a5f32e696ecb6a5a92d39674b325972c99644ada5672b2958cac253929b94d4a66531292943ca1a4f526d93149864b9254929c9464a124f91f48f241720990347f63d11ac8cfc64231d18c8b1c57e2bd1498a3c51a28b13c89d44e226f127891c42220d105 else 0x13ef9f74fb67d33e59ec4eb273f37a9af4d1a6853419a04cfe67b33a99cccde66b334999ccc664d324))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 4935 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 4935 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 4935 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 4935 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4935 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 15, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4935 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 335) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4935 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4935) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u13Bank10797) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg335 : ∀ k : Fin 2, 4935 ≤ seedRef (335+k.val) ∧ seedRef (335+k.val) < 4988 ∧ seedMask (335+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (335+k.val)-4935) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 335 ≤ i) (hi : i < 337) : 4935 ≤ seedRef (i) ∧ seedRef (i) < 4988 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (i)-4935) := by
  have h := origin1Pg335 ⟨i-335,by omega⟩
  rw [show 335+(i-335)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 4935 ≤ i) (hi : i < 4988) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (i-4935) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 4935+(i-4935)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt1 (i-4935) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg337 : ∀ k : Fin 2, 4988 ≤ seedRef (337+k.val) ∧ seedRef (337+k.val) < 5050 ∧ seedMask (337+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (337+k.val)-4988) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 337 ≤ i) (hi : i < 339) : 4988 ≤ seedRef (i) ∧ seedRef (i) < 5050 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-4988) := by
  have h := origin2Pg337 ⟨i-337,by omega⟩
  rw [show 337+(i-337)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4988 ≤ i) (hi : i < 5050) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (i-4988) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 4988+(i-4988)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt2 (i-4988) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg339 : ∀ k : Fin 6, 5050 ≤ seedRef (339+k.val) ∧ seedRef (339+k.val) < 5104 ∧ seedMask (339+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (339+k.val)-5050) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 339 ≤ i) (hi : i < 345) : 5050 ≤ seedRef (i) ∧ seedRef (i) < 5104 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (i)-5050) := by
  have h := origin3Pg339 ⟨i-339,by omega⟩
  rw [show 339+(i-339)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 5050 ≤ i) (hi : i < 5104) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (i-5050) := by
  simpa only [show 5050+(i-5050)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt3 (i-5050) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5104, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State3) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs337 : i < 337
  · by_cases hs335 : i < 335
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
  · by_cases hs339 : i < 339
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 55 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 55, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<55) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<55) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State4]
  by_cases h : i<5104
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5104 < 55 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5104) hj
    change Sat f (wantedMask (i-5104))
    rw [q]
    exact outGood f good _ hj
