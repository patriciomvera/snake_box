import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
def ws : List Nat := [0x10e004, 0xe005, 0xdeb89200ca05500a0030010005, 0xdeb89200ca05501a8030010005, 0xdeb8a8013007103080fc07002000f8064010005, 0xdebe79b37409802c01400700300100064010005, 0x1bd7cf366e84b80e004c01600a00300100064010005, 0x1b0ad4d69003f011808003f41f20e807383601700380100064010005, 0xd4d66eb31811804c01600ae03a01c0064010005, 0x6bd35359bacc604601ac0d404c01840b003a01c0064010005, 0x6f5c0aa0440120074010005, 0x6f5f3cc0c003881840820380168080010005, 0x6f5c09e04d0178080010005, 0x1bd7d7a6a6c1a80cc01a8090010005, 0x6f5c0aa04401a80b4010005, 0x16005, 0x13401a005, 0x26005, 0x37ae04401680a4028005, 0xe806402a005, 0x2a806402a005, 0xdebe79b3740a904c01a40b00500148080032005, 0x37afaf406a03380ca0610288090032005, 0x37ae06502680d4032005, 0x6f5c0c204f01680a403e005, 0x46005, 0x3280a404a005, 0x6f5f61425907803300e206503080e8052005, 0x1ac8d4d853019807d0328184088005, 0x32813408a005, 0x32815408a005, 0x1b0a0688130090005, 0xd850330098005, 0x35342a009602b00d6005, 0xbc02000fc07903a01a008203601700a404e006, 0x21d07703a01ce0e0068033c14c09e044021c09c006, 0x10e831814c096047022010e006, 0x118831814c096047022010e006, 0x1d00d806483181880a604b023810e006, 0x3a01ce0d806803241880a604b023810e006, 0x118835c18c0b7054823810e006, 0x8c026007002000c8058028008, 0x8c02600b002000c8058028008, 0x1bd7d85684811e08702680e8040008, 0x9401a00700300148098048008, 0x290110048014009, 0x6f5c0b803c010007402800c, 0xa603300fa065030813408800c, 0xa200d, 0xf403a015, 0x12a015, 0x12e017, 0x1a9c0600260080018, 0x6630130018, 0x6798130018, 0x6a68130018, 0x1c80d4052019, 0x1c80dc052019, 0x2080e4052019, 0x3c80e4052019, 0xbc02000f20760340160052019, 0x66e82300980308154070019, 0x25c1240380072019, 0xdebec2f58fa3ecdd03f41e00e707002e015a0a904381fc0e00610280134090019, 0x3081640aa019, 0x3c81840b2019, 0x1b0a0e403a01a00c904381840b2019, 0x1a9acdd00e803c01c, 0xcdd663403c01c, 0xcdd663413801c, 0x16007002000c2058028013404001d, 0x3534248070030007a01d, 0x30817409a01d, 0xcf3028813c01e, 0xcdd663413c01e, 0x50018008002080dc05201f, 0x2080fc05e01f, 0x3f810407e01f, 0x30817c09e01f, 0x30817c0ae01f, 0xdebe8482000c105c029814a0a0047021c0c204f02000b4052020, 0x37afa9b15003c011e08703080b4052020, 0x50018008002080f8070020, 0xb00380100079030815409a020, 0xb0038010006102c015c09e020, 0xb003800fe079030815c0a0020, 0xb0038010006102f01600a0020, 0x1a9acdd0184074021, 0x19e805102600c2021, 0x40a07203501980c8022, 0xcf36634144022, 0xcf466ec144022, 0x14a025, 0x5c02a410e028, 0x1c4062029, 0xbc02000f206802c015406a029, 0x3c80e406e029, 0x3c8104072029, 0x500180079030810407c029, 0x5c01e0080038819409a029, 0x15005c010007f038819c0a0029, 0x1a9ad090a802e00b103881940c2029, 0x3c81a40ca029, 0x3c81c40d2029, 0x960152029, 0xd0909202000e807003041520a6050022008002c, 0xd0a679c15802c, 0xd0a679c16202c, 0x684816202c, 0x4ba02c, 0xd646a6c2980cc03281840aa02d, 0xd0a679c15c02e, 0x6a6815c02e, 0x6202f, 0x82031, 0x69034262480e004001c00c105c0280080034, 0xd20684c168034, 0xd4d6900168034, 0x4ca034, 0xd20684c16c036, 0xd4d690016c036, 0x50018007f0308104070037, 0x5001800710308104078038, 0x5e010007903a01a00b0038, 0x2f008003c81cc0d0038, 0xd4d07002000bc05c028008003a, 0x1a9cd1f830008003a, 0x3591a3f068813009003a, 0x6f5f615a9a078023c10e071032818409803a, 0xd85033809c03a, 0x6f5f5340f006682e01520a6050023811a08703881940c203a, 0x6f5c1e00c805c02a410e03a, 0x6a6b47e03a, 0x6a7348203a, 0x60820408203d, 0x1a12066823408203d, 0x2000e806082d415a0a90530280110040, 0xe004001820b505682a4140040, 0x7002000c105e02e0140040, 0x7002000c105f02e0140040, 0x1c907e83e41d00d806082e0140040, 0x1fa0f907a03a01b00d106082b4152040, 0x4900fd070030417a040, 0x6a68180040, 0x26412e09201c0040, 0x1b9307582040c2041, 0xf807802040c2041, 0x7083040c2041, 0x1b0b0780380102041, 0x18a045, 0x192049, 0x1ac8067033009c04c, 0xd646a6c19804c, 0x6b1819804c, 0x1840a204d, 0x5c01e008003e81c40d004d, 0x1bc007c03a81cc0e403c01c40da04d, 0x96419a04d, 0xd646a6c19c04e, 0x1840a204f, 0x1b0b07803800a204f, 0x5c01e008003881b00d0050, 0x5c01e008003881b80d0050, 0xf004001c40d6050, 0x1c40c2051, 0x35e9ac706c83240ac054, 0x1b0a06c83240ac054, 0xd7a6b1c1a8054, 0x6c281a8054, 0x2a012e05e01c008003c81940b0055, 0x3e81840ba055, 0x1aa055, 0xd7a6b1c1ac056, 0x3f81e40ee057, 0x5801c008003081780b8058, 0x1b2059, 0x1ba05d, 0xdebe7a01f20e707003601a00c9050023810e061, 0x1bd7cf407241c00d0051028011c061, 0x1b6407501a80cc064, 0x1f00f003c01c00cc064, 0x46010007c83c01c80d806a83181700a904381c00cc064, 0x1e00e607201c00cc064, 0x1fc0fc07801c00cc064, 0x1b0b07801c00cc064, 0x2020e106081e00cc064, 0x2c40e0064, 0x37240f207503981c8064, 0xd9c6c2c1c8064, 0x6cd81c8064, 0xce065, 0xd6065, 0xe6065, 0x3e81e40ea065, 0x366e0f807301e00d4066, 0x1ac707803900e0067, 0xe6067, 0x1ce067, 0xf007303900e006b, 0x6d941f00f207801e00e4070, 0x6d941e40f003f01f00e4070, 0x6d941f80f207801f00e4070, 0x6cdc1f00f207803a80f0070, 0x36ca0f807903c00f0070, 0x36161c807803601a00cd06482a410e070, 0x1b0b0748324152070, 0x1b0b07803981c8070, 0xdb283c01d6070, 0xd8583cc1e0070, 0x1b0b07f03f01e0070, 0xd9cec2c1e0070, 0x6d9c1e0070, 0x6e481e0070, 0x6d9b616073, 0xf807581f80f8078, 0x1b9307c01f80f8078, 0x6f041fc07e, 0x202081, 0x11183841a00b00470230110087, 0x2a4112087, 0x116087, 0x27c11e087, 0x29c11e087, 0x2bc11e087, 0x33c11e087, 0x126087, 0x1140278138087, 0x1140304142087, 0x1a9ccc68304142087, 0x146087, 0x5782a414e087, 0x5b82a414e087, 0x7382a414e087, 0x37ae1a907802e0152087, 0x118039c1c80d00660324152087, 0x43a0ff07c83b81d00e705f02e016e087, 0x73832418e087, 0x11103c81d40e806c0334192087, 0x8881d00e706a8340192087, 0x7201d00d806b8340192087, 0x8881d00e706c0340192087, 0x7201f20e706c0340192087, 0x6a6b376087, 0x1b80d005e02c014009d04a0238118088, 0x8a41a00b00500238118088, 0x114834019a0ad054828011c088, 0x10007403841bc0d50668324140088, 0xd403a01700b00548298148088, 0x10007e83e41d00d50668324170088, 0x7201d00d80680324188088, 0x7201d00d8068032418c088, 0x22304f027012408a, 0x8a01b80bc050027412808c, 0x23106602b013808d, 0x2f413a08d, 0x33413a08d, 0x5e82b414a08d, 0xea03701b00d50690334192094, 0x7501fa0f906a8334192094, 0x19bacc6828412e095, 0x28413a095, 0x28413e097, 0x37c13e097, 0x7b835c1a6097, 0x492098, 0x24807e838017a09d, 0x6e835419a09d, 0x1620a1, 0xcdd66341820a1, 0x6a681820a1, 0x1a20a1, 0x6a681c20a1, 0x4420f207503981c80a2, 0x5a82b41520a5, 0x23007f83e41d00e706c03181700a6, 0x8741ec0ee074039c18c0a6, 0x2c415a0a9, 0x10007c83d01b00d006483181700a9, 0x7201d00cd06483181880a9, 0x7201d00e106c032418c0a9, 0xe403e41d00d506803341920a9, 0x3900e706c033c1920a9, 0x74839c1920a9, 0x7c83a41920a9, 0x4ba0ac, 0x77839c19e0af, 0x1820b1, 0x4ca0b4, 0x7c83dc1ce0b7, 0xfc04001fe0f9074039c1b00b8, 0x7e01fe0f907783a01b00b8, 0x7e02000f907a03a01b00b8, 0x7e01fa0f907b03a01b00b8, 0x7e02000f907b03a01b00b8, 0x3fc1de0bf, 0x4041fe0bf, 0x26412e09201c00c0, 0x6a83341920c5, 0x6c83541920c5, 0x34419a0c9, 0x34419e0c9, 0x3841a20c9, 0x7c83641aa0c9, 0x7c83641ae0c9, 0x7481ac0d3, 0x7e83e41ea0d5, 0x3f010007c83cc1d00d8, 0x1d60e7, 0x1e60e7, 0x7f83e41ee0e7, 0x4041fe0ef, 0x1fe0f3, 0x37ae119, 0x37ae129, 0x37ae12d, 0x37ae141, 0x408145, 0x37ae14d, 0x37ae161, 0x37ae171, 0x37ae179, 0x4461c1, 0x4501c1, 0x4621c1, 0x4381c9, 0x4401c9, 0x4521c9, 0x4601c9, 0x4421d3, 0x4421d5, 0x4381f9, 0x4441f9, 0x4501f9, 0x542259, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x36cdaf5, 0x366db0b, 0x36c9b0b, 0x1bd7d8567982880e106c03341920b0050022010e06402a0130052019, 0x7803981c808103c81c80e0061, 0x1bd7d8503a01c00d8064828011c088043818409c03a, 0x37afb0a12406a02000e807383801980c905c02c01520a0043818408003a, 0x1b0b07802040f2061, 0x361408f04381c40de03a, 0xdebea6b4819ba054829c10e067030813c074008, 0x6f5c1e00b8054826410e03a, 0xdebec2b534231111839c1c20d006603181600a904c021c0e203a01c00c0048008, 0x7803a41920a903c01c80e006a, 0xd85679b37598c08c036419209803c80a4032005, 0x3a01c20d806a83341920b0054823010e04c, 0xdeb83c01c80b8054821c0c003a, 0x37af9ba07002600ca06102a80a4032005, 0x6f5f42424808003a01c00c1054828011e0870280100052020, 0x37af9e808003e41d00e707203801b00d006603241700a904c023810e061, 0x1bd707803901c00b8054821c0e203a, 0x1bd7d4d03c01ce0e406602e015208f04381c00cc03a, 0x6f5f535a40d0906a01d00cc05c02a414c087032818409a019, 0x6c035419a0c9047822010e04c, 0x1bd7d4d09201c00a9052818409e04d014808003e005, 0xdebec2b5340f907403981c80e006c032411c088043818409c03a, 0xdb2ea682300f9078039c1c00d906482a41300870380184074029, 0x1f00f007303900f0070, 0x37afa9a07803901c00b8054821c10003a, 0x6f5f5360f007383801b00b8054821c1000700328184074019, 0x1bd7d7a6a6f4299e7cc683c01c00d8064823c1100870400184040008, 0x1bd7d0a679f31a2480d403a01c00b8054821c10007f030813c09a020, 0x1bd7d4d83e41e00e707003601aa0cc05c02a410e08003801940c203a]
def ts : List Step := [⟨0xdebea6c1f20f007383801b00d505c02a410e08003801940c203a,55,0x3ac09b0127024201dc068804b0204012801a0103020a05300a480e3004c05180a20145016204a4066012b02ea000409d805b019a05500a900e801d805380b98035006c05c802c014f01ca05800a8808502a605540ab00d3010600b402e8019001e004400000db⟩, ⟨0x6f5f5e9a9bd20679c3500e806a03301700a9053021c0ca061,21,0x11101ee01a8035807400dc003406d802d0032003c008813d02aa054400d000000ba05380538152⟩, ⟨0x6f5f5360f9078039c1c00d805c02a410e08003801940c203a,53,0xd102440490089812000ee012c01a014c01c605180a200b1019804ac0bb8044001400780538176027603a402d80cd02a8054807400ec003405380b98035006c05c802c014f01ca05800a8808502a605540ab00d3010600b402e8019001e004400000db⟩, ⟨0x6f5c1e00e407003601980b8054821c10003a,65,0x7900c000d003b80e3005002c80a300ea023204b004f00ac02e80154064002f003a02680080098000204ec09e813e01d2042006680d501d805380b98035006c05c802c014f01ca05800a8808502a605540ab00d3010600b402e8019001e004400000db019605e005c00c3019c0594068015802a805480b88169⟩, ⟨0x37ae0f007203801b00b8054821c10003a,65,0xc101900088026004d0058012c031006100e4012801a010501c60090059014602880330095817900cc032c0bc0173006a00d80b900db000200b40078011027204ec0a0005b003201600a78151010a054c0aa815602ca03940b0015801a0035406980e801d80338041801a01700550061815202e205a4000005d⟩, ⟨0x6f5f58f9ba07803801b20c904c02000e006503080a4032005,20,0x1900304056807b007800ec03300cb025c02940538166028005580ac00d001aa055006980af⟩, ⟨0x26412403801b80d006682f01520a004e825011c088,7,0x4a008e011e01ea03cc07e00ff⟩, ⟨0x6f5f5360f907803801b20b8054829810e08003801940c203a,67,0x470088812801ee0390085817c021201d003b00320192000c00100aa016000c00570056009e03800228044013c002802a012b003c02b00bb80a7025e04b806d802d001e004409f00e9021001600ac00cd01a003540aa001a015e00d40a7003602f6054802d814f02a202140a9815502ac034c0728019010601740000160⟩, ⟨0x1ac8d4de6eb31a160078038011e08704001840b0020,9,0x56009c0280025009e01ba03800aa0152⟩, ⟨0x1af4d63e6eb31a160070036419208003c818409a020,8,0x9e01100528056008c014c04d00af⟩, ⟨0xdebebd3537a14074039c1c00d906a83401920a904c023810e08003c8184052018,39,0x1bc026011d00c4008c0250034020a038c012009e016405180a20054022c029409500ab01b6000409d815301d003b00578036013005fc01a815200b0016c0a780e50032000009f0155⟩, ⟨0x1bd707803901c00b8054821c10003a,56,0x1ee044408a00740238017c05480a7030001fc0bf817e00cc032c0be8150029c00d401b017b015e05e807400b801a003340670158018605500a9017101b60534034005d027c050007480960106016c00c800000b0053c0a8808502a605540ab00d302d205940728160⟩, ⟨0x6f5f615a9a078039c1c80d806a82e015208f04381c00cc03a,24,0x2d800ac0b500db005a017400c800f002200000418058029e0544042815302aa0558069816501ca05800a80084⟩, ⟨0x6f5f615a9ad2068483500e806602e01520a604381940c2019,3,0x5ac0100000⟩, ⟨0x1bd7d856a681e00e707203801b00b8054821c0ca03a,58,0x838130024a040404901040214023c07d80e3029805200a48105016405180a2802701f404a4076812b03060608076011a01d004d009980dc01c2036c00080e9010603640c08150010802f80540166006e016c0a78151010a054c0aa815601a605a4072801902ca058002e8000⟩, ⟨0x37afb0ad4d69003500e806c03541920b8054823c10e06503080e8040019,13,0x16c030600ac06f00db005a017400c800f002200000a80084⟩, ⟨0xdebec2b535a40d0906a01d00cc05c02a410e065030813c040019,11,0x1c0073000c03060080016805d0032003c0088000⟩, ⟨0xdebec2b5340f007203801b00b8054821c0ca03a,47,0x244088008f0264038c0a600b2028c051408c012b030c05b80c2816202e005680c200a801b603a404180d400b003640c08150010802fc0600166006e016c0a78151010a054c0aa815601a605a4072801902ca058002e8000⟩, ⟨0xdebea681e00e407003601700a9047821c0ca03a,37,0x16c002c02740b3816a01c0036c034010800b0053c0a8808502a605540ab00d302ca039406c803702c0054004200be0034000002e80ce019a020c0b4810d011e02500c38181⟩, ⟨0x6f5f5340f007203801b00b8054821c0ca03a,44,0x12e05ac096012b00a002c40c4006901ee043408f008f01d0031c0ae809401a003340670158030e030006d805d01d2020c0840058029e0544042815302aa0558069816902ca039406c8181006e05800a80084⟩, ⟨0x1bd7d856a681e00e707203801b00b8054823c10e03a,38,0x3006d00800060038809f0150012403800810304037406f80e0005a0174007801100b600640000058029e0544042815302aa0558069816902ca039401b8160029c054004200c5⟩, ⟨0x6f5f615a9a07c83c01ce0e407003601aa0cc05c02a410e03a,49,0x130052010c01d016d02b8056c019810e004a05a005a8001005a017400780110270042002d801900b0053c0a8808502a605540ab00d302ca039406c8181006e058006280ec01ee03a008d0083017406240b480e901b606280100000⟩, ⟨0x1bd7d856a684901a8080039c1c00cc06482e01600a9043818408003a,4,0x21a0570047811a⟩, ⟨0x1bd7d856a681e00e707203801b00cc05c02a410e03a,30,0x54018b007a024801d018c00ba04e007480830210059402d814f02a202140a9815502ac034c0728019000003640c0803702c002e80c48169⟩, ⟨0xdebec2b5340f007383901c00d805c02a410e03a,42,0x5b8121000e024801d008f01c60530059014601f404ac0c6818a01d8046806280db005a017400c800f0022000009c008300b0053c0a8808502a605540ab00d302d2059407280d9030200dc0b00189⟩, ⟨0xdebec2b535a4012406a01f20e807303901c00d806482e01600a904382040ce06102680e8040019,29,0x6900a002180868047005c004c024004302da03dc0af816e0056004006d802d00ba003c008805b029e05440728019000003640a80084⟩, ⟨0xdebec2b5359ba0700360192098047822010e06102600e8052020,26,0x3006d00800060038809f01500124038008102d8037406f80e001ca00b400c800f0022000001b814e02a0021004c8154⟩, ⟨0xdebee4f5359e80e483e41d00e607203801b00d0047021c102061,11,0x244088008f0264038c0a600b2028c051407280d9⟩, ⟨0x6f5f615a9a07803901c00d805c02a410e03a,58,0x9006d002800f805400950012046007c80ef008406440c8001f0132063c0b1017002b4031005b00c6031c055006d802d00ba003c008813801d20258041810801a8016c02c014f02a202140a9815502ac034c0b28181006e058002d014e02a002100728019000002e80c48169⟩, ⟨0x37afa9a07803901c00d805c02a410e03a,5,0xbc01a406480c48169⟩, ⟨0x6f5f615a9ad2003c01ce0e006c82e015208704081940c203a,41,0x89021a047003a808f028200f801c009201dc0020097012b014c02a00c18166005a01740078011027003a4084005b029e054406c803702c001680a701500108039400c8000015e03a008d0083⟩, ⟨0x37afb0ad4d03c01ce0e006c82e015208704081c00c203a,47,0x44403a8021007002cc004816f025e04b807b80b40174065008d00e80266031406d802d001e00440a68068027403a4057816300b405380a80084006e016c0a78151010a054c0aa815601a6039400c8160010604e002e8000⟩, ⟨0x35e9a9a08c04001f20e006c83241520980438184074029,35,0x22008680e70238023c03c0075007c00e801c8038001204bc097011b01b600b400780110210016c0a78151010a054c0aa803700b405380a8008401ca006400000af⟩, ⟨0x37afb0ad4d03c01c80e005c02a410e03a,29,0x170032a058c02d814f02a202140a98155006e01680a701500108039400c8000032c064c06c818102ac034c0b4816502c0020c09c005d⟩, ⟨0x1bd7d4d03c01c80e005c02a410e03a,19,0x33c065015d01a005600ab8197032c064c02e8138010605800b2815601a605a406c8181⟩, ⟨0x37afa9b08003e41e00e707003601980b8054821c0e00650308100074019,41,0x7e011a00fc08a811c0262024006400c900ec007000b801d0134026009e80960210056006680d001aa05500760083014e059802d814f02a202140a9815501ca00640b0005d000005480ab00d3⟩, ⟨0x1bd7d4d84001f20f007383801b00b8054821c0e00650308100074019,28,0x2420530068814601f003300958199014e059806d805d02c0016c0a78151010a054c0aa815601a6039400c8000019a05500a90083⟩, ⟨0x12404001fa0f907403801b00d506082e0140040,6,0xa0814b0114048c0470131⟩, ⟨0x8003fc1f20e8073836018c0c105c0298140040,8,0x11604980a181130294044809a8121⟩, ⟨0xdebea6c2000f9078039c1c00d805c02a410e070032818408003a,32,0x25605dc078819b011803440ce010c006800d401b019a01d204200b0005b029e0544042815302aa055806980e500320000066815402a403a00760083⟩, ⟨0x1a14cf389202000e807003041520a6050022008002c,5,0x11f01100240035006d⟩, ⟨0xdeb83c01c80e005c02a410e03a,64,0x28401cc07a000e00a2067807f812b008a043008f0177029c002801a0035006c00780b300a7025c067400d00c701d002e00ae809401aa034006680ce02b0030c0aa0152033003640c0805800b6053c0a8808502a605540ab00d302d2039406d802d0032003c0088000029a01a002e80e9010604200b00165⟩, ⟨0x1bd7d85088c1e00e405c02a414c08704001c40ca03a,21,0xda0104020000d806500c6000006d814d00d0017409f8165025a020c087819f02a002100a90154⟩, ⟨0x37afa9acdd0a801c209804001c40c204101d00a402c005,16,0x860010018802900a401e801d0093005a00640078011027004ec01b8057⟩, ⟨0x23106602f414a08d,3,0x3f407f0100⟩, ⟨0xdebec284622230d403a01ce0e1068033018c0b8054826010e08003881900c203a,37,0xb9007601f40b081a200b8036807b811e011e068401980250056008006d8001005a0064007801100000534034003700ae03c80878150010805480aa005e00ba03140740141⟩, ⟨0xdebec2b4240e8070836019a0c9054826010e0710308104052020,23,0x2a00b2006c007a021c005807a0074024c0168019001e00440000138027603c801b815202a8053804e8068⟩, ⟨0x80039c1c20d806a83341920b0054828010e04c,17,0xe2020c009c07f80f602d804a40b200db0002000009680e8028c045c076011a⟩, ⟨0x6f5f61421d07803181520a604c021c1000710308154074029,26,0x12015e0066028801500150028010006d8001005a00640078011000004e009f803700ae03c80a70150010805480aa00a4⟩, ⟨0xdebec281e00e707203601700a904382000e203a,47,0x1f001d8067017201640d2813c015005640d3011e011e069004e81a30340051c0a2011701e003b008d00e8018a036c00c800000d001740a000e9025a020c01b816000ae03c8087819f029c0540042015202a8028c0520165⟩, ⟨0xa802e00f8073039010007c03c01c40da06a032014009a029,9,0x13701b002ec04e00d701ac019006100bd⟩, ⟨0x6f5f3cd9ba04c01e40e20610148080032005,9,0x5007601040168019001e004402f00a4⟩, ⟨0xdebec284b20f807803981c80cc04001e00e206803080e8052005,9,0x1a80136008000d814d0146028409f80a4⟩]
def os : List (Nat × Nat) := [(374,0xdebea6c1f20f007383801b00d505c02a410e08003801940c203a), (375,0x6f5f5e9a9bd20679c3500e806a03301700a9053021c0ca061), (376,0x6f5f5360f9078039c1c00d805c02a410e08003801940c203a), (377,0x6f5c1e00e407003601980b8054821c10003a), (378,0x37ae0f007203801b00b8054821c10003a), (379,0x6f5f58f9ba07803801b20c904c02000e006503080a4032005), (380,0x26412403801b80d006682f01520a004e825011c088), (381,0x6f5f5360f907803801b20b8054829810e08003801940c203a), (382,0x1ac8d4de6eb31a160078038011e08704001840b0020), (383,0x1af4d63e6eb31a160070036419208003c818409a020), (384,0xdebebd3537a14074039c1c00d906a83401920a904c023810e08003c8184052018), (385,0x1bd707803901c00b8054821c10003a), (386,0x6f5f615a9a078039c1c80d806a82e015208f04381c00cc03a), (387,0x6f5f615a9ad2068483500e806602e01520a604381940c2019), (388,0x1bd7d856a681e00e707203801b00b8054821c0ca03a), (389,0x37afb0ad4d69003500e806c03541920b8054823c10e06503080e8040019), (390,0xdebec2b535a40d0906a01d00cc05c02a410e065030813c040019), (391,0xdebec2b5340f007203801b00b8054821c0ca03a), (392,0xdebea681e00e407003601700a9047821c0ca03a), (393,0x6f5f5340f007203801b00b8054821c0ca03a), (394,0x1bd7d856a681e00e707203801b00b8054823c10e03a), (395,0x6f5f615a9a07c83c01ce0e407003601aa0cc05c02a410e03a), (396,0x1bd7d856a684901a8080039c1c00cc06482e01600a9043818408003a), (397,0x1bd7d856a681e00e707203801b00cc05c02a410e03a), (398,0xdebec2b5340f007383901c00d805c02a410e03a), (399,0xdebec2b535a4012406a01f20e807303901c00d806482e01600a904382040ce06102680e8040019), (400,0xdebec2b5359ba0700360192098047822010e06102600e8052020), (401,0xdebee4f5359e80e483e41d00e607203801b00d0047021c102061), (402,0x6f5f615a9a07803901c00d805c02a410e03a), (403,0x37afa9a07803901c00d805c02a410e03a), (404,0x6f5f615a9ad2003c01ce0e006c82e015208704081940c203a), (405,0x37afb0ad4d03c01ce0e006c82e015208704081c00c203a), (406,0x35e9a9a08c04001f20e006c83241520980438184074029), (407,0x37afb0ad4d03c01c80e005c02a410e03a), (408,0x1bd7d4d03c01c80e005c02a410e03a), (409,0x37afa9b08003e41e00e707003601980b8054821c0e00650308100074019), (410,0x1bd7d4d84001f20f007383801b00b8054821c0e00650308100074019), (411,0x12404001fa0f907403801b00d506082e0140040), (412,0x8003fc1f20e8073836018c0c105c0298140040), (413,0xdebea6c2000f9078039c1c00d805c02a410e070032818408003a), (414,0x1a14cf389202000e807003041520a6050022008002c), (415,0xdeb83c01c80e005c02a410e03a), (416,0x1bd7d85088c1e00e405c02a414c08704001c40ca03a), (417,0x37afa9acdd0a801c209804001c40c204101d00a402c005), (418,0x23106602f414a08d), (419,0xdebec284622230d403a01ce0e1068033018c0b8054826010e08003881900c203a), (420,0xdebec2b4240e8070836019a0c9054826010e0710308104052020), (421,0x80039c1c20d806a83341920b0054828010e04c), (422,0x6f5f61421d07803181520a604c021c1000710308154074029), (423,0xdebec281e00e707203601700a904382000e203a), (424,0xa802e00f8073039010007c03c01c40da06a032014009a029), (425,0x6f5f3cd9ba04c01e40e20610148080032005), (426,0xdebec284b20f807803981c80cc04001e00e206803080e8052005)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 374 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x32f9920c5c60a2f897acbd05e52c71634b18516270929890c3c01cb8d886162b315589c44e01e30f087803b41d50e8871c3641a80c8061c30c1800a2842c1fc0f607103241800a7052827812c08f03901a80ca06002f81740ae056028813409804a01e80f005e02b else (if page<2 then 0x632317d8bcc27610b0197c4be05eeae89742b9e5a22c895d8ae957329d945ca2d51628a13f29dd4dfa6cd35c9a34cb25b5296933496a48d19685e3fd9fe8fe27c53d39e24f0677f3be9d74e6a7333931c90e3a7153891c14e086e83711b14d7c6ae3531a18d0a67b else 0x8e046ee3731b88da46be3371988cbc6523231908c745ca2e309b84841c20dd06382fc16a0a9051827c11a08900c7fb3fc1fdcfbf7ddbeddedef5f7ae3d35e80f3e7683aedc96e016ef3761baedbf6df36e9b5eda86d33691b2cd7f69eb4f1988cc265db2398f6c74)) else (if page<4 then 0xa69534699f4baa53d2168ff476a35d1a68b344ca23510e87743aa1c50de86d430a13d08283d416a09d04a81940ba0550027b73d99eacf4e7a13b99dace766a734b98c4c5a6172d696acb4a5a32d0966cb2a4f9259928c93e48f245921c87e3e51f08f747463911c7 else (if page<5 then 0xcfa676f35398acc4e557291935c8b642f1cb8e4c6fe29713588bc256123089841c2060330117e7bf1df86f7b7bcbdddee2f6d7a4bc05dc2ec7740b95dca2e49720b8f5c6ee216ffb6e5b6ad75677b36598acc165eb29d882c3f5bead65676b3555aaa5550aa834d8 else 0x3c67e32f18f8c3c57e2af13f887c39e14f06782fc15e01eee7707b79d8eebaf5b39ffcdae4aeedf715b7ddbb6dc367bb12d88ec3f619b0bd856c2760db05d826c0f5dfaded6eeb6f52ba8fd3de9e74efa76d34e99f4cda08))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6937 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6937 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6937 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6937 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6937 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 25, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6937 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 345) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6937 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6937) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg345 : ∀ k : Fin 1, 6937 ≤ seedRef (345+k.val) ∧ seedRef (345+k.val) < 6994 ∧ seedMask (345+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (345+k.val)-6937) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 345 ≤ i) (hi : i < 346) : 6937 ≤ seedRef (i) ∧ seedRef (i) < 6994 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (i)-6937) := by
  have h := origin1Pg345 ⟨i-345,by omega⟩
  rw [show 345+(i-345)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 6937 ≤ i) (hi : i < 6994) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh1) (i-6937) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 6937+(i-6937)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25FreshAt1 (i-6937) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg346 : ∀ k : Fin 4, 6994 ≤ seedRef (346+k.val) ∧ seedRef (346+k.val) < 7057 ∧ seedMask (346+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (346+k.val)-6994) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 346 ≤ i) (hi : i < 350) : 6994 ≤ seedRef (i) ∧ seedRef (i) < 7057 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (i)-6994) := by
  have h := origin2Pg346 ⟨i-346,by omega⟩
  rw [show 346+(i-346)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 6994 ≤ i) (hi : i < 7057) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh2) (i-6994) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 6994+(i-6994)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25FreshAt2 (i-6994) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg350 : ∀ k : Fin 1, 7057 ≤ seedRef (350+k.val) ∧ seedRef (350+k.val) < 7104 ∧ seedMask (350+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (350+k.val)-7057) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 350 ≤ i) (hi : i < 351) : 7057 ≤ seedRef (i) ∧ seedRef (i) < 7104 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (i)-7057) := by
  have h := origin3Pg350 ⟨i-350,by omega⟩
  rw [show 350+(i-350)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 7057 ≤ i) (hi : i < 7104) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh3) (i-7057) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 7057+(i-7057)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25FreshAt3 (i-7057) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg351 : ∀ k : Fin 1, 7307 ≤ seedRef (351+k.val) ∧ seedRef (351+k.val) < 7361 ∧ seedMask (351+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (351+k.val)-7307) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 351 ≤ i) (hi : i < 352) : 7307 ≤ seedRef (i) ∧ seedRef (i) < 7361 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh8) (seedRef (i)-7307) := by
  have h := origin8Pg351 ⟨i-351,by omega⟩
  rw [show 351+(i-351)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 7307 ≤ i) (hi : i < 7361) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh8) (i-7307) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  simpa only [show 7307+(i-7307)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25FreshAt8 (i-7307) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg352 : ∀ k : Fin 1, 7361 ≤ seedRef (352+k.val) ∧ seedRef (352+k.val) < 7408 ∧ seedMask (352+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh9) (seedRef (352+k.val)-7361) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 352 ≤ i) (hi : i < 353) : 7361 ≤ seedRef (i) ∧ seedRef (i) < 7408 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh9) (seedRef (i)-7361) := by
  have h := origin9Pg352 ⟨i-352,by omega⟩
  rw [show 352+(i-352)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 7361 ≤ i) (hi : i < 7408) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh9) (i-7361) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  simpa only [show 7361+(i-7361)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25FreshAt9 (i-7361) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg353 : ∀ k : Fin 1, 7408 ≤ seedRef (353+k.val) ∧ seedRef (353+k.val) < 7461 ∧ seedMask (353+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh10) (seedRef (353+k.val)-7408) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 353 ≤ i) (hi : i < 354) : 7408 ≤ seedRef (i) ∧ seedRef (i) < 7461 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh10) (seedRef (i)-7408) := by
  have h := origin10Pg353 ⟨i-353,by omega⟩
  rw [show 353+(i-353)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 7408 ≤ i) (hi : i < 7461) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh10) (i-7408) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  simpa only [show 7408+(i-7408)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25FreshAt10 (i-7408) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg354 : ∀ k : Fin 3, 7515 ≤ seedRef (354+k.val) ∧ seedRef (354+k.val) < 7578 ∧ seedMask (354+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh12) (seedRef (354+k.val)-7515) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 354 ≤ i) (hi : i < 357) : 7515 ≤ seedRef (i) ∧ seedRef (i) < 7578 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh12) (seedRef (i)-7515) := by
  have h := origin12Pg354 ⟨i-354,by omega⟩
  rw [show 354+(i-354)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 7515 ≤ i) (hi : i < 7578) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh12) (i-7515) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  simpa only [show 7515+(i-7515)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25FreshAt12 (i-7515) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Pg357 : ∀ k : Fin 2, 7578 ≤ seedRef (357+k.val) ∧ seedRef (357+k.val) < 7631 ∧ seedMask (357+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh13) (seedRef (357+k.val)-7578) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh13]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Eq (i : Nat) (hl : 357 ≤ i) (hi : i < 359) : 7578 ≤ seedRef (i) ∧ seedRef (i) < 7631 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh13) (seedRef (i)-7578) := by
  have h := origin13Pg357 ⟨i-357,by omega⟩
  rw [show 357+(i-357)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Lift (i : Nat) (hl : 7578 ≤ i) (hi : i < 7631) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh13) (i-7578) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  simpa only [show 7578+(i-7578)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25FreshAt13 (i-7578) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Pg359 : ∀ k : Fin 2, 7631 ≤ seedRef (359+k.val) ∧ seedRef (359+k.val) < 7684 ∧ seedMask (359+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh14) (seedRef (359+k.val)-7631) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh14]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Eq (i : Nat) (hl : 359 ≤ i) (hi : i < 361) : 7631 ≤ seedRef (i) ∧ seedRef (i) < 7684 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh14) (seedRef (i)-7631) := by
  have h := origin14Pg359 ⟨i-359,by omega⟩
  rw [show 359+(i-359)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Lift (i : Nat) (hl : 7631 ≤ i) (hi : i < 7684) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh14) (i-7631) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited15 i (by omega)]
  simpa only [show 7631+(i-7631)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25FreshAt14 (i-7631) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Pg361 : ∀ k : Fin 13, 7684 ≤ seedRef (361+k.val) ∧ seedRef (361+k.val) < 7732 ∧ seedMask (361+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh15) (seedRef (361+k.val)-7684) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh15]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Eq (i : Nat) (hl : 361 ≤ i) (hi : i < 374) : 7684 ≤ seedRef (i) ∧ seedRef (i) < 7732 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh15) (seedRef (i)-7684) := by
  have h := origin15Pg361 ⟨i-361,by omega⟩
  rw [show 361+(i-361)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Lift (i : Nat) (hl : 7684 ≤ i) (hi : i < 7732) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25State15) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh15) (i-7684) := by
  simpa only [show 7684+(i-7684)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25FreshAt15 (i-7684) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7732, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25State15) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs352 : i < 352
  · by_cases hs346 : i < 346
    · by_cases hs345 : i < 345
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
    · by_cases hs350 : i < 350
      · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin2Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs351 : i < 351
        · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin3Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
        · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin8Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
  · by_cases hs357 : i < 357
    · by_cases hs353 : i < 353
      · obtain ⟨lo,hi,eq⟩ := origin9Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin9Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs354 : i < 354
        · obtain ⟨lo,hi,eq⟩ := origin10Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin10Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
        · obtain ⟨lo,hi,eq⟩ := origin12Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin12Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
    · by_cases hs359 : i < 359
      · obtain ⟨lo,hi,eq⟩ := origin13Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin13Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs361 : i < 361
        · obtain ⟨lo,hi,eq⟩ := origin14Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin14Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
        · obtain ⟨lo,hi,eq⟩ := origin15Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin15Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 53 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh16) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 53, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh16]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<53) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<53) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25State16]
  by_cases h : i<7732
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7732 < 53 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7732) hj
    change Sat f (wantedMask (i-7732))
    rw [q]
    exact outGood f good _ hj
