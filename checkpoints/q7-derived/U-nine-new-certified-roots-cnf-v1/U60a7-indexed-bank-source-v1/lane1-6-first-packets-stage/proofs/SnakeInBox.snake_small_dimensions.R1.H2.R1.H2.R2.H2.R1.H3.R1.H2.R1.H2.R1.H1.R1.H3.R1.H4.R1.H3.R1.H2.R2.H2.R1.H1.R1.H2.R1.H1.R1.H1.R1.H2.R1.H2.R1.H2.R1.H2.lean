import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x10e004, 0xe005, 0xdebe79b37409802c01400700300100064010005, 0xdeb813c09a030010007c010005, 0x6f5f3cc0c003881840820380168080010005, 0x6f5c0aa04d01a8090010005, 0x1bd7d7a6a6c1a80cc01a8090010005, 0x6f5c49005502680d4010005, 0x16005, 0x6f5c0880350148064018005, 0x11401a005, 0x13401a005, 0x26005, 0x37ae04d0248090028005, 0xe806402a005, 0x1a806402a005, 0x2a806402a005, 0x9402a005, 0x11402a005, 0x6f5f5399ba15003c01c00c806002600e2066032018408203a0148080032005, 0x4d016807301a80a4032005, 0x1bd704c01c40c204901c00a4032005, 0xd4d69002680b403980a4032005, 0x6f5f5ea0f00308124032005, 0x35e9ac70aa03581a807402e0148032005, 0x6f5c0c204d01a80b403a005, 0x2a807302a813403a005, 0x198c08c026006e035014808003e005, 0x35e9ac7cc604601f20e106c80e0040005, 0x46005, 0x1a80a404a005, 0x2a001c80a404a005, 0x11404a005, 0x9401a007003501800a404c005, 0x94019c09203701a80c0052005, 0x1b0a0a403841a206702480e8052005, 0x5200ce04f0268124052005, 0x66302300980308154070005, 0x1bd7d4d69004901c008002e015a0a905002640c004d0248100074005, 0x2a813408a005, 0x35e80d4064013408a005, 0x35e80d4066032008a005, 0x290068026812408c005, 0x29006802b8134092005, 0x29006702c0134092005, 0x29006802c0134092005, 0x1ac8d4d85201c20d1034019c092005, 0xd850330098005, 0xd7a6a6c2980d406601b00c2005, 0x111031814c096047022010e006, 0x114835c19e0a604b022010e006, 0x118835c18c0b7054823810e006, 0xdeb8a800e20610100038018008, 0x6f5c0a002f010007c018008, 0x6f5c0c204f0178080018008, 0x37afac8d4d823c10e0710180080018008, 0xdebe84811e0870280080018008, 0x8c016007002000c8058028008, 0x11806b825c10e0380100064028008, 0xcc6046013005801c0080028008, 0x1bd7d09097035c0f005502a411c08704001c40d0050016809c040008, 0x9401a00700300148098048008, 0x97049012807001e40ce0300148098048008, 0x9401c40ce03801b80a4048008, 0x5200e206802c0124088008, 0x5200d006102c012408c008, 0xdeb83c01000710338160092008, 0x290110048014009, 0x6f5c0c205c01e007402800c, 0x6f5c0fa06101a807403200c, 0xd0904b015806c01800a804800c, 0xa603300d806102a813408800c, 0x35360cc035814008800c, 0xa603300d805c028013409400c, 0x1ac8d4d853019806c02e014009400c, 0x5580ec05802b814803e00f, 0xcf3050018008002080e005a00f, 0x3780fc05e00f, 0x37813c09600f, 0x11e00f, 0x2a807302c0154088014, 0x12a015, 0x12e017, 0x1a9c0600260080018, 0x1a9c0640260090018, 0x35e9ac7cf308b417008804381840b2018, 0x198070835c1700a004c822010e018, 0xd806302dc1520a004c823810e018, 0xd406601d00d805c02c01520a4050026410e018, 0xd806b833c1700a6050026410e018, 0x11883601700b5050026410e018, 0x10007c83a01ca0d505c026410e018, 0x67983300d806a82e010e018, 0xcc03601700a004c8250110018, 0x6a68130018, 0xcdd0384142018, 0x6798142018, 0x492018, 0x184042019, 0x1c80d4052019, 0x1c80dc052019, 0x2080e4052019, 0x3c80e4052019, 0xbc02000f20760340160052019, 0x50018008002080dc05e019, 0x36ce17804001e40de06d0340184070019, 0x308164092019, 0x3081640aa019, 0x3081640ae019, 0x3c81840b2019, 0x5e010007903b01d00d0019, 0x920132019, 0x679803c01c, 0x679813801c, 0x30817409a01d, 0x5801c0080030817809a01d, 0x13a01d, 0xcf3028813c01e, 0x50018008002080f8070020, 0xb00380100079030815409a020, 0x36ce16007903800e407103081700b0020, 0x67980c2021, 0x3841440a103c80e4052022, 0xb803c010007203881a80d00640278134074022, 0x3f01f00e406a0330190074022, 0xcf36634144022, 0xcf466ec144022, 0x5481a4052025, 0x19c08e027, 0x14e027, 0x5c02a410e028, 0xdb38a802e00f004001c80e2068033814005a029, 0x15005c0100071033814005e029, 0x5480e4062029, 0x1c4062029, 0x3c80e406a029, 0x3c80e406e029, 0x3c8104072029, 0x25c03c8180072029, 0x25c07001e4072029, 0x3881a4092029, 0x2e00f003881ac092029, 0x35ea2a00b803c0100071034019009a029, 0x1af515005c010007c03881900a0029, 0x15005c010007f038819c0a0029, 0x1bd7d7a8a801f00f007002000e206803381900c2029, 0x6bd75362a00b803c019c0cc04001c40c8029, 0x3881a40ce029, 0x1b0b07c01c40d2029, 0x54829c14a029, 0x960152029, 0xd602b, 0x27807c02000f406802c, 0xc805882a407402c, 0xd603b01600ad055029011802c, 0x1ac0d502f01600ae056829011802c, 0x684815802c, 0x6a6815802c, 0x4ba02c, 0x6bd42e00f0032018409a02d, 0x5c01e008003881a009a02d, 0x3881b409a02d, 0x5c01e008003881b809a02d, 0x684815c02e, 0x3f81c40de02f, 0x5c01e007103581a00a0030, 0x2e807c03a81900a8034, 0xda03d01700b50590290128034, 0xda030416a0b205682a4128034, 0xda03d01780b805a82c8148034, 0x68f8168034, 0xd4d6900168034, 0x99016a035, 0x68f816c036, 0xd4d690016c036, 0x25c1240380072037, 0xdeb83c01900b8038019c074038, 0x1b670bc02000f206f03681a00b0038, 0x2f008003c81cc0d0038, 0x5e010007903b01d00d0038, 0x1a3e0d403a01600a9052021c082039, 0x9640d2039, 0xcdd832009003a, 0x1a9cd1f832009003a, 0xd85033809c03a, 0x43007e03e01c80d403a, 0x6a6b47e03a, 0x6a7348203a, 0x17a03d, 0x1a9c0640300090040, 0x10007c83d01d00d506082f0132040, 0x4900e507002a414a040, 0x6a68180040, 0x4081c40c2041, 0x18a045, 0x18e047, 0x35e80f906c82640a8048, 0x6a68190048, 0x2c4152049, 0xd604b, 0xd646a6c19804c, 0x6a7419804c, 0x3081740aa04d, 0x5c01e008003e81c40d004d, 0x35e9a9b070837c0ac04e, 0x4600f0073034019e0cc06302b811c04e, 0xe703781a00cf065031811c04e, 0x10e83781a00cf066031811c04e, 0xd646a6c39c0ee06f032818c04e, 0xd646a6c19c04e, 0x35ea0f004001c40d004f, 0x5c01e008003881b00d0050, 0x5c01e008003881b80d0050, 0x36ce0f004001b80d0050, 0xf004001c40d6050, 0x1b0b07802000d6050, 0x2e00ef07682000e2050, 0x1c40c2051, 0xe6053, 0x1af406b03500ac054, 0xd7a6b1c1a8054, 0xd7a6b1c1ac056, 0x6c281ac056, 0x3c81840b2057, 0x1ae057, 0x5e010007903b01d00d0058, 0x4081840ba059, 0x7081840ba059, 0x7082040c2059, 0x1b2059, 0x1be05f, 0x3e01e00e003c01c00c8060, 0x1b0b07803800e0060, 0xf004001c20de06c0340140060, 0xd9c6c2c1c0060, 0x1b6715005c01e407203881b00d0061, 0x36ce0f204081c80e2061, 0x4081f40e2061, 0x4081fc0e2061, 0x1b9307c02040e2061, 0xd7a83c0102061, 0xdebe6e84620e0068028011c061, 0x9241c2061, 0x9941c2061, 0x1b66d8581a80cc064, 0x1b0b07c01e00cc064, 0x6c2c2020f907903840cc064, 0x6bd40cc064, 0x2c40e0064, 0x36160f803f01f00f0064, 0x1ca065, 0x1b66d9b83940d4066, 0xd6067, 0x1dc0de067, 0x366e0f807801e00e0067, 0xe6067, 0x4081c40da069, 0xdb36ce41d406a, 0xda06b, 0x1f40ea06d, 0x1da06d, 0x6e4f58e0f207482a40f0070, 0x358e0f807903c00f0070, 0x1b0b0808384182070, 0x36ca10107c83c81c2070, 0x1b0b07f03f01e0070, 0x6d9c1e0070, 0x6e481e0070, 0x1b6707e03c80f8072, 0xea073, 0xee073, 0x1b6708083c8182078, 0x6d9c1f0078, 0x1f2079, 0x202081, 0x2a4112087, 0x33c11e087, 0x6b826412e087, 0x6b82dc12e087, 0x6a6c1e00e5064028413e087, 0x146087, 0x6a01d00b805782a4148087, 0x5782a414e087, 0x5b82a414e087, 0x31c14e087, 0xd403a01ca0b805b82b4152087, 0x37ae1a907802e0152087, 0x6b833c18e087, 0xcc03e41aa0b5050026412c088, 0xd403a01700b00548298148088, 0x1a208d, 0x6a82d413a095, 0x22107a03701b00d506202d0138098, 0xd4d66e8142099, 0x6798142099, 0x7e02000f90728354152099, 0x7083641aa099, 0x7c83841b2099, 0x6082f415a09d, 0x67981820a1, 0x7282b41520a5, 0x7282d41520a5, 0x150039416a0a5, 0x7e02000f9072836016a0a9, 0x7c83a41ca0a9, 0x6a81580ab, 0x6a815c0ab, 0x4ba0ac, 0x1820b1, 0x1a20b1, 0x6c816c0b3, 0xfc04001fe0f907403601ae0b8, 0xfc03f41f20e807283841b00b8, 0x7e02000f907a03a01b00b8, 0x1b6708083c81c20c1, 0x8a41e00e006883381980c8, 0x7281980cb, 0x3841a20cf, 0x70837c1ae0cf, 0x7e83841ba0d5, 0x7c83d41ca0d5, 0x1ce0e5, 0x1d60e5, 0x1e60e5, 0x37ae119, 0x37ae129, 0x37ae12d, 0x37ae135, 0x43213d, 0x37ae141, 0x37ae149, 0x37ae14d, 0x37ae155, 0x37ae157, 0x37ae161, 0x37ae171, 0x37ae179, 0x438199, 0x440199, 0x444199, 0x450199, 0x45a199, 0x462199, 0x4421ab, 0x4461ab, 0x4581ab, 0x4421ad, 0x4581ad, 0x4461af, 0x4421b3, 0x4421b5, 0x4461c1, 0x4421cb, 0x4521cf, 0x4461e1, 0x4401f9, 0x4501f9, 0x4581f9, 0x4601f9, 0x9744b2249, 0x542259, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x36cdaf5, 0x366db0b, 0x36c9b0b, 0x3725b0b, 0x1bd707801c40ce04d01c00b4052005, 0x6f5f6cfa9cd1f0a801e40e106402e015a08804381e409004401c80a403000c, 0x19e60b0038010006102c014009a00f, 0x6f5f727b67d7a67981e40e006c82640e2061026812001e005, 0x1bd707803901980c805c02a410e03a, 0x6b241c20d006783301700a004c822010e0560270130090018, 0x37afb0b07c03c00e20660320124052019, 0x6f5f6cfa9bd0903c01c20d705682a412c08e04382000f207103501a00cc06402680e807000f, 0xcf304001b00c105c02d415a0a9050021c080018, 0x1af4d4d85202000e106c033018c0a004701a00ce06002b0138092005, 0x37ae0f006603201700a904381c40c003a, 0xd4d690347c1a807403941700b0054821c072019, 0x37ae0f006603201700a9043818009803a, 0x37ae0f006603201700a904381980c003a, 0x37afb93d4e06a01ca0c805c02a410e07002680e8072019, 0x1bd7d7a68f83500e507083301900b8054821c0f20700300120072018]
def ts : List Step := [⟨0x37ae0f006603201700a9043818009003a,43,0x598097805a0154001802d812902100414083018400c003a00b9816902de05ac0b68054016e0314021801d001000300a1801f02d002580000082030602c00c1018102dc05c00b8810a021605fc0bc811e⟩, ⟨0x1b38d4d03e01e00e006c031815208703801900c004e01d00e4052018,21,0x57015a045004400b801ce03a805d012500bc01f80b5016c017605b80b801710214046000e8000⟩, ⟨0x6c283c014808003841b00a003381800ac04e02480e8052005,5,0xe9027c008c06f00b8⟩, ⟨0x37afa9a124078038010007c03c01c20b80548280132070033818009a04901d00e4052005,19,0x980998089011403f80b90187017605b80b801710214009001580b5012c0394016014a⟩, ⟨0x1b0a0e705201c20ca063021c0ce0560270124074029,7,0x33809f01140046037805c0000⟩, ⟨0x37afb38d4d03e01e00cc05c02a410e07003381900c004d02480e8072018,46,0x4480c001fc041c0b901890310061809e016202be05840b0015302a8054802e812500bc044c03f016a02d802ec0b7017002e2042808c001d00c2009001580e500580144006801f02d0030c01500b5012c0208000014a⟩, ⟨0x37afb3807c03c81e00cc05c02a410e07003381900c004d02480e8072018,36,0xac014c0a88107019e05f8066002e011201e80740114020c03740b780d102da062808c0113003a05b80b801710214009001580e50058030c01500b5012c0208000014a⟩, ⟨0x3671a9ad2006a02500e8070036018c0b805802a412808703381800ac04e02480e8072018,33,0xa8026602ac06000af004402d009b00ae012a015c02c811401bc02e007500850104018405d015d02bc054802e8113024a017803f016a02d8046000e8000⟩, ⟨0xdebea681e00e506602e0152087038019c0c004d02480e8072018,62,0x280db015404dc097805b021004240b981380312063009e016602c205800ab015402a40174092805e0174044c02180080018051408f00f800fc05a80b600bb02dc05c00b88118003a009001580e500580144006801f02d0030c01500b5012c0208000014a0260062c08080fc028404280a180fa⟩, ⟨0x1bd707803301900b8054821c0c003a,46,0xbf005f021003a00b9811402de03440b6818d0316030c072802b005400900160185030602d408080b001f806080c0807e02d405b005d816e02e005c4085810a02fe046000e8000012c02080a5011e01f405080a18179⟩, ⟨0x37afb0b07c03c01ca0710330184052019,16,0xd203ec03300d401a6029407a80ef0128053c0a800fa010c03640b90174⟩, ⟨0xd4e68f83500e807283201700a90438120072019,14,0x908134023604b805e80ad015401940320063022605a004b0082⟩, ⟨0x37afb67d7a679b37410007c83a01ca0e006401c40c2057026812007003000c803c010005,30,0x5f0140017800600220072001c01c002580da021c043405e80ec018200080bb806c01c005300a6814e02860364031016d018a05b80b8000b⟩, ⟨0xd1f04a02000f9072835c1aa0cf054828013208703400e0060029,13,0xaa004204800408155006405940b20127022600040000115⟩, ⟨0x37afb67d7a6b1c1e40e006a03301900710308134032005,10,0x3c00500194004003580dc005205300a70062⟩, ⟨0x1bd7d1f0a803680f407283541700b2030813406800c,12,0x8801c8038812300a202f005380a9025c02a80b4816b⟩, ⟨0x1bd7d1f08c44521b40d903d01ca0d706a833c1700a9047021c0d006102680e0060019,23,0xc8040803a0042003c0ca01360066047c089800100860074004000c02d002580410145028801880058000⟩, ⟨0x1bd7db3ebd347d9ba08003e41e00e507003601980c805c02a410e0710340184090019,43,0x45c03a80f1000604ec068819502bc05740b3016402c604e406e81910230021801a0168012c00e000580620086020800e8008001803640b4816b032004c00b7011e0280064c064017002da03140a18000⟩, ⟨0x37afa3ecdd03c01ca0e006c03301900b8054821c0e20680330184090019,45,0xa3023201340960076013802f406a00a0021e04480cb00fb014a05240a78143010c03640b9016b0068002c064006202d00258021801d001000300000111032004c00c7816f02da0314041016e02e003dc07d011e⟩, ⟨0x1bd7d7a684b31810007c83c01d00e506603200e206b03081200700300120080010005,30,0x9500be00e200ec05e80e200e4050000900c1008c0128018004801ae025c0638102028805180a580d902de05b40b7000b019005c00628169⟩, ⟨0x1bd7d1f08c44521b40d906b03540f407803941c00d706a83441980c805c02a410e0610280134070019,37,0xbc01360270022001900e401c001a80a3012a0468019003a001e065009b0033023e04ec09a8122022600040b40096028800e000580620086020800e8008001800000b4816b⟩, ⟨0x6f5c5400f0070032014207103301900c204801d00a4032005,12,0x17a004c095812600c402d80b4816b016e05b80b800f7⟩, ⟨0x6f5f47d9ba08003c01ca0e006c03301900b8054828010e0710330184090019,50,0xcc80f102bc05740ad015702cc05900b1813901ba05000c8819301f606600a1808602e400d00b400960070002c06400620086002000600d900fa05a40b58118003a00000c80130031e05bc0b680c502dc05c007b80fa023c01fc0cb8082⟩, ⟨0x37afa3e08083c01ca0c805c02a410e0710330184090019,38,0x3400a3015a046408e812c0138001005e810f01f603580890043003a002000600000292050c06c806202e405a40b58111032004c00c7816f02da0314041016e02e003dc07d011e⟩, ⟨0x1bd707803801980c805c02a410e0710330120074019,45,0x102008e009c07a00c402f00008072819b0334052c0a1808601b202d80ba0034001603200310168012c010c00e8008001800000b4816b032004c00c7816f02da0314041011e033802dc0b7017001ee03e80c70179⟩, ⟨0x37afb67d1f663054022107a03941c20d806a82e016c06102680a4032005,26,0x9f81240218011403a001400e00308056001b0012065009b00ad0288051c0a18062001605a40b580f300de03c80ae815e⟩, ⟨0xdeb83c01980c805c02a410e0710330120074019,68,0x92013805100a101a202700190116023a046c0cf016402c603ec09c80d601ba050007180e400d80370001002500de03c800e019d03380640098018f00fa05a401a016b001602dc064016e02e003dc08c01130002010c00e8008001800000b400960288052c0a7811e01f405e4043008201b201880c700b602e405bc0b680c5⟩, ⟨0x1bd707803801980c805c02a410e071033813009003a,27,0x4640960130014602700488084010603c00b8816b02e002dc06400c902d002580a7811e01f405e406c818e018a03fc0498082⟩, ⟨0xdebec2c5400f807801c40ce0640308134052019,13,0x6d00ce03e407e80cb01a80240077814f02a003640ba0093⟩, ⟨0x68f835017007803a01ca0c805c02a410e0610268120072019,11,0x27c04e0170023a05b8056819000c8020807d016b⟩, ⟨0x1bd7d1f03c01980c805c02a410e0710268120074019,55,0x2600a4004400e402e403800c101dc03b40088021006a021001f8081014602b40908119023a04b004e009902ea06880b4816b0226010c00e8008001805140a7811e010c036403100fc01fe024c0058000026006840cf816f02da03140c700fa02d002580410179⟩, ⟨0xdeb83c01980c805c02a410e0710268120074019,15,0x238078017002dc02dc0d18168012c053c07d0179031c024c0cf8082⟩, ⟨0x6f5c1e00cc06402e01520870388120074019,37,0x13002200464037012c014603f4081809c010803540758083011e03c00b8816b02e002dc06400c90348024c07f819f018a05a004b0082029e054008f00fa028605e406c818e⟩, ⟨0x6f5f617a9ad2068f81e00e505c02a410e0710330184092019,57,0x3c01d804c400b009d02b80560096812c006204840b38052010201bc01c803d002a060009800fb02f6044c00081450288051c08f00fa0286021806c80c6011a053c0618041002400800b9004f00680028020006a029402300310168012c010c041001d00100030000016b⟩, ⟨0x37ae0f006603201700a904381c4074019,35,0x600098003d01de020002101a6017405d005d80c8004000bc064817000800104016801700d4023006301a500860074004000c000005140a5011e02f206380430082⟩, ⟨0x37afb67d4de8481e40f007002e015209904382000f207103401980c80610268120074018,47,0x4680518032014803440aa011500f801ec02e00dd0164037006f808b00ee05dc0bc0113000205380a8017402de05b40b800f7006801e40b4800b02d00258021801d0010003000000a5010c020806a00d901960278050014f⟩, ⟨0xdebed9f5e9a3e07903841900b805682a410e0790268120072018,21,0x17d027404a005500bd0050021c0448176022605a004b008200a805b80b8000b000001800b4816b⟩, ⟨0xdeb83e01e00cc06402e0152087038819809003a,50,0xbe011501ba037c05881a90350027007d80d401a6028005280f501de02500a78150028603640b9017402de05b402a01a7006805a004b003700f205a40b580b702dc0638021801d001000300430082001603200b800f701f405e40628000⟩, ⟨0x68f84901a807403941c00b8054821c07202c,6,0x56811d015e027004f016b⟩, ⟨0x1bd7d7a6a6f47c0f907803941c00cc05c02a41320870388184072018,17,0x5b022400c005000a1035602d400000960104052c0a7811e00c203200b80130⟩, ⟨0x37afaf4d4de8481e00e807003601980c805c02a413208704001c40d003a,49,0xcd0244034404d00360238055809900a30242016008c815b02b204b002a8104013802640bb80d30140044c0a7014f023c05040bc80d902da01800d3803402d0025801b807902d20638021801d001000300430082001603200b80000⟩, ⟨0x1bd707803801980c805c02a410e071034019809003a,52,0x6a01c0051801a0232037005f805b01d8030408901ad02f003ec052814c029e04780a1808601b201840b9017402de05b402a01a7006801e40b4816b016e05b80c7000b019005c007b80fa018a05a004b004301040074004000c000004c00d50179⟩, ⟨0x6f5f6cfaf4cf303e41d00e5066032017008704001c40c204801c00b403000f,16,0x9802f4087805b0060028400001490296050c06400c500a805b80b80111⟩, ⟨0x1bd707803801980c805c02a410e080038819809003a,73,0xd801a00268073012200e6033409e007001a205840b00035006c04700ab015402a404c8051812100b00464096009c013206bc0ad815900aa039407d817701ac044c0a7014f023c050406c817202de05b4030003402d0025801b807902d205ac021801d001000300430082001603200000130035806a802a00b702dc05c007b80fa018a069c0c70179⟩, ⟨0xdeb83c01c00cc06402e0152087038819809003a,19,0xc002d8100022406c00d7000002960638062805402dc05c007b80fa034e04c00d50179⟩, ⟨0x6f5c1e00cc06402e0152087038819809003a,35,0x598097805a0154001c06e005b025203d80d88130035401800b4816b00a802dc064016e02e003dc0218082003a0020006000001f4050c0bc8061034e05bc0b680c5⟩, ⟨0x6f5c1e00cc06402e0152087038813009003a,47,0x37c0708110026004640bd012c027a028c07e81030138024804200d501d6020c04780d201e005c40b5805f02e0015005b81a0019003240898168012c053c0a8011e01f4050c0bc80d9031c069c05b00c501fe024c0d90082⟩, ⟨0x6f5c4b82480ba038010007c03c81d80d0067032018409a0300148098040005,13,0xa601660078045803e00ee010c00e8008001805140a70150⟩]
def os : List (Nat × Nat) := [(389,0x37ae0f006603201700a9043818009003a), (390,0x1b38d4d03e01e00e006c031815208703801900c004e01d00e4052018), (391,0x6c283c014808003841b00a003381800ac04e02480e8052005), (392,0x37afa9a124078038010007c03c01c20b80548280132070033818009a04901d00e4052005), (393,0x1b0a0e705201c20ca063021c0ce0560270124074029), (394,0x37afb38d4d03e01e00cc05c02a410e07003381900c004d02480e8072018), (395,0x37afb3807c03c81e00cc05c02a410e07003381900c004d02480e8072018), (396,0x3671a9ad2006a02500e8070036018c0b805802a412808703381800ac04e02480e8072018), (397,0xdebea681e00e506602e0152087038019c0c004d02480e8072018), (398,0x1bd707803301900b8054821c0c003a), (399,0x37afb0b07c03c01ca0710330184052019), (400,0xd4e68f83500e807283201700a90438120072019), (401,0x37afb67d7a679b37410007c83a01ca0e006401c40c2057026812007003000c803c010005), (402,0xd1f04a02000f9072835c1aa0cf054828013208703400e0060029), (403,0x37afb67d7a6b1c1e40e006a03301900710308134032005), (404,0x1bd7d1f0a803680f407283541700b2030813406800c), (405,0x1bd7d1f08c44521b40d903d01ca0d706a833c1700a9047021c0d006102680e0060019), (406,0x1bd7db3ebd347d9ba08003e41e00e507003601980c805c02a410e0710340184090019), (407,0x37afa3ecdd03c01ca0e006c03301900b8054821c0e20680330184090019), (408,0x1bd7d7a684b31810007c83c01d00e506603200e206b03081200700300120080010005), (409,0x1bd7d1f08c44521b40d906b03540f407803941c00d706a83441980c805c02a410e0610280134070019), (410,0x6f5c5400f0070032014207103301900c204801d00a4032005), (411,0x6f5f47d9ba08003c01ca0e006c03301900b8054828010e0710330184090019), (412,0x37afa3e08083c01ca0c805c02a410e0710330184090019), (413,0x1bd707803801980c805c02a410e0710330120074019), (414,0x37afb67d1f663054022107a03941c20d806a82e016c06102680a4032005), (415,0xdeb83c01980c805c02a410e0710330120074019), (416,0x1bd707803801980c805c02a410e071033813009003a), (417,0xdebec2c5400f807801c40ce0640308134052019), (418,0x68f835017007803a01ca0c805c02a410e0610268120072019), (419,0x1bd7d1f03c01980c805c02a410e0710268120074019), (420,0xdeb83c01980c805c02a410e0710268120074019), (421,0x6f5c1e00cc06402e01520870388120074019), (422,0x6f5f617a9ad2068f81e00e505c02a410e0710330184092019), (423,0x37ae0f006603201700a904381c4074019), (424,0x37afb67d4de8481e40f007002e015209904382000f207103401980c80610268120074018), (425,0xdebed9f5e9a3e07903841900b805682a410e0790268120072018), (426,0xdeb83e01e00cc06402e0152087038819809003a), (427,0x68f84901a807403941c00b8054821c07202c), (428,0x1bd7d7a6a6f47c0f907803941c00cc05c02a41320870388184072018), (429,0x37afaf4d4de8481e00e807003601980c805c02a413208704001c40d003a), (430,0x1bd707803801980c805c02a410e071034019809003a), (431,0x6f5f6cfaf4cf303e41d00e5066032017008704001c40c204801c00b403000f), (432,0x1bd707803801980c805c02a410e080038819809003a), (433,0xdeb83c01c00cc06402e0152087038819809003a), (434,0x6f5c1e00cc06402e0152087038819809003a), (435,0x6f5c1e00cc06402e0152087038813009003a), (436,0x6f5c4b82480ba038010007c03c81d80d0067032018409a0300148098040005)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 389 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x16d0b545a62c31528a7451e28614089f04da26810187f43ee1cf0e3070c35e1ae0d686a434e1a20d0061c3081610ac854026412d092048c234116089044021a10708203c81c60e206382d41660ad05582a813e09a049024010607303601980ca05e02e813405e02b else (if page<2 then 0x4231ff0ff67e73f29f48f9078e3be9d7ce166fd3789bbcd8e6b73559a64d1268133f99acc7661f30c1814c045fd2fd17acb5a5ab2d51688b025762b89594ac45612ac1548a8053429793dc97848222090e084e42620a0ed47643af1d60e4470e3841940c8c618308 else 0x6c23589a64d1b64db2658fcc5a628b14185ac1d605b029800be15e7af11786bb55c32e156fcb505a62cc1602ae5567a9694aea54528286142aa144fd27dd3c29de4eb272537e9af4d1a6753349924c7261d30697c4a7a525288931494a48523c91b4892321132894)) else (if page<5 then (if page<4 then 0x8cdc66232d1938bfc5f62bd15d8acc54e29d14489ec4ea25312588a444221d10c88343f21bb09383e41c20bf050826412e08703e81b40ce06301d80b4009fbafce7e4bf21f88fc27e03e69f10f857bcbdd5ee6f4b796bc89e22f1074f3a49ca6e4671e3889b4cd94 else 0xc18e04701d7f2be9de26ead750ba75c4ae1970bb6ddb52da56c9b5359a2cb5657afdd6d6b35596abdd5a2acf54ea7b522a8114019e64ee276f3b59d74eb67533a89d0ce1a7033759a8cbe25bb2da967ca9654929f93e49ee4ef26e927c7e23ef1e08eec71a3871a8) else (if page<6 then 0xe44f2138a3c39e07efdf7d1b6cdb5ecbf653ab1d586abf55baaad54eaa354faa4d51ea8b543a8bd42e9f34f7a7ad3c693f44fa19d01679f3c39dccec67573a59d0ce7e6ef3759b9cdc66df36d9a3cc7e5db2bb956ca264df249917c8263c31c78d0c39e1bf0d7832 else 0x1c95e4a724b919c8b))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6839 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1.u60Bank64269) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1.u60Bank64269]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6839 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1.u60Bank64269) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1.u60Bank64269]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6839 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1.u60Bank64269) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1.u60Bank64269]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6839 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1.u60Bank64269) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1.u60Bank64269]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6839 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1.u60Bank64269) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1.u60Bank64269]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 53, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6839 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1.u60Bank64269) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1.u60Bank64269]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 373) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6839 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1.u60Bank64269) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6839) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1.u60Bank64269) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg373 : ∀ k : Fin 1, 6889 ≤ seedRef (373+k.val) ∧ seedRef (373+k.val) < 6957 ∧ seedMask (373+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (373+k.val)-6889) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 373 ≤ i) (hi : i < 374) : 6889 ≤ seedRef (i) ∧ seedRef (i) < 6957 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (i)-6889) := by
  have h := origin2Pg373 ⟨i-373,by omega⟩
  rw [show 373+(i-373)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 6889 ≤ i) (hi : i < 6957) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh2) (i-6889) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 6889+(i-6889)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt2 (i-6889) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg374 : ∀ k : Fin 1, 6957 ≤ seedRef (374+k.val) ∧ seedRef (374+k.val) < 7007 ∧ seedMask (374+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (374+k.val)-6957) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 374 ≤ i) (hi : i < 375) : 6957 ≤ seedRef (i) ∧ seedRef (i) < 7007 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (i)-6957) := by
  have h := origin3Pg374 ⟨i-374,by omega⟩
  rw [show 374+(i-374)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 6957 ≤ i) (hi : i < 7007) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh3) (i-6957) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 6957+(i-6957)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt3 (i-6957) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg375 : ∀ k : Fin 2, 7007 ≤ seedRef (375+k.val) ∧ seedRef (375+k.val) < 7060 ∧ seedMask (375+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (375+k.val)-7007) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 375 ≤ i) (hi : i < 377) : 7007 ≤ seedRef (i) ∧ seedRef (i) < 7060 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh4) (seedRef (i)-7007) := by
  have h := origin4Pg375 ⟨i-375,by omega⟩
  rw [show 375+(i-375)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 7007 ≤ i) (hi : i < 7060) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh4) (i-7007) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 7007+(i-7007)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt4 (i-7007) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg377 : ∀ k : Fin 2, 7110 ≤ seedRef (377+k.val) ∧ seedRef (377+k.val) < 7169 ∧ seedMask (377+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (377+k.val)-7110) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 377 ≤ i) (hi : i < 379) : 7110 ≤ seedRef (i) ∧ seedRef (i) < 7169 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh6) (seedRef (i)-7110) := by
  have h := origin6Pg377 ⟨i-377,by omega⟩
  rw [show 377+(i-377)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 7110 ≤ i) (hi : i < 7169) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh6) (i-7110) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  simpa only [show 7110+(i-7110)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt6 (i-7110) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg379 : ∀ k : Fin 1, 7169 ≤ seedRef (379+k.val) ∧ seedRef (379+k.val) < 7221 ∧ seedMask (379+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh7) (seedRef (379+k.val)-7169) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 379 ≤ i) (hi : i < 380) : 7169 ≤ seedRef (i) ∧ seedRef (i) < 7221 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh7) (seedRef (i)-7169) := by
  have h := origin7Pg379 ⟨i-379,by omega⟩
  rw [show 379+(i-379)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 7169 ≤ i) (hi : i < 7221) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh7) (i-7169) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  simpa only [show 7169+(i-7169)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt7 (i-7169) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg380 : ∀ k : Fin 2, 7221 ≤ seedRef (380+k.val) ∧ seedRef (380+k.val) < 7271 ∧ seedMask (380+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (380+k.val)-7221) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 380 ≤ i) (hi : i < 382) : 7221 ≤ seedRef (i) ∧ seedRef (i) < 7271 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (i)-7221) := by
  have h := origin8Pg380 ⟨i-380,by omega⟩
  rw [show 380+(i-380)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 7221 ≤ i) (hi : i < 7271) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh8) (i-7221) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  simpa only [show 7221+(i-7221)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt8 (i-7221) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg382 : ∀ k : Fin 7, 7271 ≤ seedRef (382+k.val) ∧ seedRef (382+k.val) < 7318 ∧ seedMask (382+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh9) (seedRef (382+k.val)-7271) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 382 ≤ i) (hi : i < 389) : 7271 ≤ seedRef (i) ∧ seedRef (i) < 7318 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh9) (seedRef (i)-7271) := by
  have h := origin9Pg382 ⟨i-382,by omega⟩
  rw [show 382+(i-382)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 7271 ≤ i) (hi : i < 7318) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State9) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh9) (i-7271) := by
  simpa only [show 7271+(i-7271)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25FreshAt9 (i-7271) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7318, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State9) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs377 : i < 377
  · by_cases hs374 : i < 374
    · by_cases hs373 : i < 373
      · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin0Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin2Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs375 : i < 375
      · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin3Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin4Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs380 : i < 380
    · by_cases hs379 : i < 379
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
    · by_cases hs382 : i < 382
      · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin8Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin9Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin9Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 48 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh10) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 48, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<48) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<48) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1.u25State10]
  by_cases h : i<7318
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7318 < 48 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7318) hj
    change Sat f (wantedMask (i-7318))
    rw [q]
    exact outGood f good _ hj
