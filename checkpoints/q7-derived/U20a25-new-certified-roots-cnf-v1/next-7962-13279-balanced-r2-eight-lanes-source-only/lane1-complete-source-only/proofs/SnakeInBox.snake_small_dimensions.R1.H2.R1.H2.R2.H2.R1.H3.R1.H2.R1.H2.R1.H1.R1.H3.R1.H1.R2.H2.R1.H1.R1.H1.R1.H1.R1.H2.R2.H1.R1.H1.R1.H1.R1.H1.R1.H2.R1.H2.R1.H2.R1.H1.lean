import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x10e004, 0x4640e406a03401680b00500248048010005, 0x4640f807001e00c005a02000e8050010005, 0x2320a803a01c80d404401e00e80700300148074010005, 0xcd1046013005801c0080010005, 0x19a2088027012006102480c0010005, 0x1a9a0a403200d006102a8140010005, 0x34012005, 0xc8044012005, 0x248044012005, 0x54012005, 0x148064012005, 0x248064012005, 0x94012005, 0xe804401a005, 0x4640e406a03401840b40580248048022005, 0x2300580208064022005, 0x23805c0208074022005, 0x19a208c0260070037010007c022005, 0x19d008c03841820a101c00dc022005, 0x26005, 0xcd1026007c03b01c00dc04001f00e8058028005, 0x8e018409a03c0100074028005, 0x10a01e40ca03c01c00c8028005, 0x6402a005, 0x1a6c094010407403701780a4032005, 0x25006701800a4032005, 0xcd104601300580248104040005, 0xa404a005, 0x1a6c08c03001740980480160074005, 0x32812408a005, 0x8801c40920410100044018008, 0xcbb04401200500180080018008, 0x46007002000c8058028008, 0x4600b002000c8058028008, 0x4600c20490208064028008, 0xcd1046013005801c0080028008, 0x4a00d004101800a4048008, 0x5200d00580280124088008, 0x5200d0058028012408c008, 0x42806a01d00b805800a, 0x34d800b, 0x4700b803c010007402800c, 0x8240d803c01800b404800c, 0x19a20608284038010, 0x19d0060828403c010, 0x65d8120010, 0x1a6c02080e8062011, 0x388104062011, 0x1a400540104062011, 0x308144092011, 0x122011, 0x43008003c81d00b405802a00e006e012, 0x40a07202d01580a8012, 0x11902d80f807802000f807402c014, 0x8340e803c01c00c8048014, 0x72015, 0xea015, 0x1b807c032017, 0x17c0ae017, 0x12e017, 0x6688130018, 0xe4052019, 0xe406e019, 0x104072019, 0x1e4072019, 0x3c81840b2019, 0x1af407981840b2019, 0x1af407981e40b2019, 0x49601a, 0x2f80fc03e01b, 0xce8092c03c01c, 0x668813801c, 0x10407a01d, 0x3081740aa01d, 0x674013c01e, 0x2080fc05e01f, 0x2080fc06e01f, 0xa0030008203e01e00e0060020, 0x50018008002080f8060020, 0xb0038010006102e01600a0020, 0xb0038010006102f01600a0020, 0x142021, 0xea025, 0xd3602c4122028, 0x69b0150028, 0x1a6c02080e8062029, 0x152029, 0x67f015802c, 0x5e02d, 0x34800a9053821c06c02e, 0xd36010407a02e, 0x12505801c006102d81600a0031, 0x20505900e806c033, 0x5b81dc06e033, 0x68f816c036, 0x4ce036, 0x104072037, 0x5e0100079034019c0b0037, 0x5e010007903b01600aa038, 0x5e010007903a019c0b0038, 0x5e010007903b01d00b0038, 0x7a039, 0x1e4082039, 0x172039, 0x1a6c06002e808003a, 0xd3668fc17403a, 0x674049603b, 0xea03d, 0xd360284132040, 0x494040, 0x5e00f207403881a00b0041, 0x36a1b21d7a05e01e608003c81a00b0041, 0x4081c40c2041, 0x4081e40c2041, 0x4081f40c2041, 0x4081e40e2041, 0x4081fc0e2041, 0x6f5b753b2107e03e0102041, 0x6082c4142041, 0x6082e4142041, 0x6082f4142041, 0x6082fc142041, 0x808304142041, 0x92c182041, 0x28806402a0130090045, 0x1a40ca045, 0x33815c092047, 0x6a68190048, 0x3881840a2049, 0x192049, 0x2d807c03801b40c804c, 0x6b1819804c, 0x27e133092c1f404c, 0x4fe04e, 0x30817c0ae04f, 0x4081840ba051, 0xd7a03cc0ac054, 0x1af407981e40c2059, 0x1b2059, 0xd916bd41b405a, 0x674049605b, 0x1ba05d, 0xd9103cc1c0060, 0x998494060, 0x708364142061, 0x92c1c2061, 0x36a1b2107303900cc064, 0x1b40d2065, 0x3c81c40d2065, 0x1d40d2065, 0x1e40ea065, 0x3c81c40d2067, 0x1dc0d2067, 0x1d2069, 0xdbf6c841d40e906482a40e006a, 0x36fdb4f07803a80e006a, 0xdbe6d3c1d406a, 0xdbf6d441d406a, 0x34d806b, 0x1e2071, 0x6ea3642072, 0x6eab646072, 0x1e6073, 0x1f40f2075, 0xdd56df41f0078, 0xdeb6ea41f807c, 0xdeb6ea41fc07e, 0x202081, 0x69b0124086, 0x548244112087, 0x25c112087, 0x6482a4112087, 0x26610e83a81cc0e405b82a412c087, 0x6a01d00b805802a4148087, 0x5782a414e087, 0x5b82a414e087, 0x4941a807b03a016e0a9053026412c088, 0x6a01d00b805802a4148088, 0x3500e805802a414c088, 0x6c8284132089, 0x11883a01920b0054829812408a, 0x8741e20ea05d02c415208a, 0x4420ea05d02b815808a, 0x34d808b, 0x3400e00600284130090, 0xce80284132091, 0x19d01258304142091, 0x19d0cd10384142091, 0x2210ff07782000ff07d03801b40d606a02f813c092, 0x1e6093, 0x8a01e80bc05c02c8148094, 0x6c8284132095, 0xdb03d817c0b805b82c814c096, 0x6c8284132097, 0x7601c00d906b0350190098, 0x7601f00e006c83581a8098, 0x60828413a099, 0x60828413e099, 0x6c82e4142099, 0xce80384142099, 0x708364192099, 0x7c8364192099, 0x49609a, 0x5e828413a09b, 0x6e828413a09b, 0x70830414209d, 0x7083741b20a1, 0x2b41520a5, 0x7882c415a0a9, 0x69b01720a9, 0x7c83a41920a9, 0x7c83c41d20a9, 0x3f417a0ad, 0x1e60b3, 0x4ce0b6, 0x7e02000fd07c83d81d00b7, 0x7e02000f907b03d01920b8, 0x7e01f20f607a03a01b00b8, 0x7e02000f907b03d01b00b8, 0x7e02000f907b03d01d00b8, 0x67404960bb, 0x7f01fa0fa07a03b01b80bc, 0x7f02000fd07d03d01b80bc, 0x4940c0, 0x7601f00e006c83581a80c8, 0x7c83841b20c9, 0x7c83a41b20c9, 0x7e83c41da0cd, 0x1e60d5, 0x1e60d7, 0x1e60db, 0x9984940e0, 0x1e60e5, 0x1e60e7, 0x1e60eb, 0x8083f41e20ed, 0x1ea0f3, 0x1ee0f3, 0x1f60f3, 0x6c8b58e0f3, 0x6d3b6420f3, 0x41810f, 0x408111, 0x410111, 0x418111, 0x422111, 0x42a111, 0x37ae111, 0x408119, 0x410119, 0x41a119, 0x420119, 0x42a119, 0x37ae119, 0x41211d, 0x37ae11d, 0x422129, 0x428129, 0x408141, 0x410141, 0x418141, 0x428141, 0x432141, 0x37ae141, 0x41a145, 0x41a149, 0x37ae149, 0x418161, 0x420161, 0x37ae161, 0x41216d, 0x41a179, 0x428179, 0x430179, 0x4401a1, 0x4381a9, 0x4521a9, 0x4621a9, 0x43a1b7, 0x4401b7, 0x44a1b7, 0x4581b7, 0x4621b7, 0x4381d9, 0x4401d9, 0x45a1d9, 0x4601d9, 0x43a1df, 0x45a1df, 0x4381f9, 0x4401f9, 0x44a1f9, 0x4601f9, 0x4381fd, 0x4421fd, 0x4481fd, 0x4601fd, 0x43a1ff, 0x4481ff, 0x3345977, 0x33a19a3, 0x34d99d1, 0x347d9fd, 0x34d9a41, 0x358da9b, 0x3755b7f, 0x1a6c08c03cc15204101c0080032016, 0x1b607b03041700b7059029813e087, 0x36400f3, 0xa001f40c204101b80c004001f, 0x47007602000f8074022005, 0xd3602e816c036, 0x1a6c08003e41e60c905d029812c036, 0x69b02320f307802a0082008, 0x36a1a6c13384641e604101800a4032011, 0xd3603cc1b00a104c81e0090011, 0xdd569b01e60d805081e0090011, 0x1b5009403cc0f20300148064010005, 0x33a024a0a002841320800308104070030, 0x6eab4d80f305081e4052011, 0xd36092c28008002080e0060020, 0x82408802400e8044010005, 0x6eab4d824b079828413207903280c0022008, 0x69b04940f306c02a4142099, 0x1a6c10481b008203a01800b804800c, 0x7f02000fd079828413a09b, 0x1976125850022010e04801040700300100074010005, 0xda86bd040a17807982000f2075030816003e019, 0x4700fa061010007402800c, 0x36a1a6c08c83cc12008003c816008203e01e00dc032016, 0x36a1a6c07981e40c20500248080032008, 0x69b041811006082840a004101d0044010005, 0xdeb69b04942210ff0778280110079828412006102480ec070030, 0x36a1a6c12503cc1b00a104c82400c2049, 0x1b5009403cc09203801800a4048008, 0x36a1a6c12583cc1200500248104052020, 0x674049620c04801a80c20490180080014005, 0x1a6c125844012006102480c0040005, 0x19a208882600e405a0248104040005, 0xdd569b01e60a10480180092041, 0x6f5b755a6c0798360142090, 0x19d012583841820a1, 0xdd569b02300f306c83241820ba01d0080032008, 0xd3668f84620e806482c0152092, 0x6f5b755a6c0798284120040, 0x13309281b20a1]
def ts : List Step := [⟨0x1b50d3606d81e60d9060829814209003c81c40d0041,32,0xde01b0088814a01fa00f40268012018400f002580c1026803b806b0000015202f8029002e025804b4097008b00f401e003000d702b401f00338074⟩, ⟨0x1b500bc03cc0f20710340160082037,8,0x126025c031006f01d203a809a8074⟩, ⟨0x6eab4d80f307483641920c105081c4082011,34,0x9f808f007a004c008010701fa0448088815c00e8019c05280e3013404b4097009d01e204d400000a9017c0288051809e0264027c075808b00c0056803e0030⟩, ⟨0x37adbaad3603cc1920c105082400f2071,31,0x24c04a809802b6045c08a00b3016002b002a814001d203a809a80a9017c0278099009f01d601dc06b815a00f805740ac8155005c04b0096812e⟩, ⟨0x1bd6dd569b01e60c90608284120071,37,0xb5016004e80080008024a00f406c80ca014a05780ae80a001da03b805c009d013e03ac0788135000002a405f002e025804b4097008b00f601e003b80d702b401f00ac8155⟩, ⟨0xd3608c41d00c905b82c0152092,4,0x16a02c005c00a9⟩, ⟨0xda869b04ce10007c83cc1b20c905c02c0082011,20,0x27600c402a81600020049401e80d901c6032807680ee026004b40970000015202f804580d7⟩, ⟨0xdeb6eab4d80f30648304142090,66,0xa5004900ec012006f80ce019e031001e8012009a030801e004b018204d008b81140252047c0598160013602c00560055028002940b0815f01ca039807680ee01de035805080a3013a03c409a8000015202f804f0132013e03ac029002e025804b4097008b00f601e803c807800ee035c030806002b401f00aa8159⟩, ⟨0x1baad3609281f00f307403641900a905081840a0008,33,0xb10168030808b003d023e052c07080a501ca0398077012d025c02740788135013c04c804f80eb00a4020009880f00144028c04880b0015202f806b815a⟩, ⟨0xdd569b049410007983a01b20c805f02e01600a905081840a0008,16,0x15602cc06081160236049406e0163016003b407700d6015202f806b815a⟩, ⟨0xda869b01e60c1054028412006102c0124082038,20,0x18a001400d80f701fa04080a7801c006201540980052001200b8096012d025c000005480be⟩, ⟨0x6f5b6fda6c07983a41b20c806082a41420990308124082011,52,0x20c03dc09f801f006001d404e00a701a802f4070812b0242047800701190234046002400c1018a031806100eb01ca039c07300ee01de035807880a1026a028c04f812d025c014803d807a00f0018403000090000024405800a9017c035c0ad007c⟩, ⟨0x6f5b755a6c0798304142090,56,0x29a0530095012000b8043008300f6023a047000780fb01fa03f0061801b02cc02680b20165006402440aa000901000588030806002b401f003b807800f401ec07280e60028000005480be013c04c804f80eb026203c005100a300a400b8096012d025c022c0aa8159⟩, ⟨0xdeb6eab4d80f30640284120068,44,0x12601fc00f0035004c001801380f3021400c80a9015102a8002404000e901d404d40148014000002a405f009e0264027c075813101e00288051805201160554046802f00d603800b38159005c04b0096812e⟩, ⟨0x6f5b755a6c07983a4142090,37,0x110020a01c00a08074013601540338140014a038c0b4009a013a03c409a809e0264027c075805201160554046008d0144028c073802f00d603800b38159005c04b0096812e⟩, ⟨0x1bd6dd569b041a0f30648284120068,32,0xe001c8052808f0194032000e811001f602740788135000002a405f009e0264027c075808b02aa056403580dd011802340700167025c028805180e7⟩, ⟨0x1bd6dd569b04180f80798324142090,52,0x16c05600930129028c01200a38008007a032404e008f00ec01d003900a8028201540338140014a028405c009d013e03ac0788135000002a405f01320144028c0290155019600bc0ac802e025804b4035006b01ba03800b3812e02d2041407a80f2⟩, ⟨0xdeb6eab4d820c0798324142090,39,0x2980a30073015001200a08147024e01000040113007a02e404780ca01c405ac07900f5020a028409a8000015202f805100a300a40554065802f00d603800b38159005c04b0096812e⟩, ⟨0x1a6cd1f07f41e60f107403241740a9,7,0x2d80ac0126025203ac05f00b8⟩, ⟨0x41214403201840a804801e009004001d00a0044010005,4,0xfa050800b00ff⟩, ⟨0xdeb6eab4d824b10485e02880f3074032414209904001e40d205801c00c0022008,48,0x1d803780a300cd019801200b7016d014c0270052005300d800e4031809800c80264049814301d203a807680ef01e2028409a812d000002a405f009e0264027c0758052019601a803580dd0104023c064012e0144028c02a8140⟩, ⟨0x6f5b6fda6cd1f05e01e60e806482e81520a104e826c100079034819c0b0038,19,0x3b006f014602da029804e00a40130019007580ed01de03c405081350146027c06600cd⟩, ⟨0xdeb6dfb4d82090bc03cc1d00c905d02e01520a104e826c12808003c81a40b004101d00c004800c,28,0x22a02b805f80d101a0016002c81450138025004a809302e0033007480ea01da03580788135015202f804f009f01d604bc0350067⟩, ⟨0x10c083440a0b204001e40e805a02c015007803a01c0090028012,3,0x17401a0037⟩, ⟨0x6f5b755a6c0798324142090,86,0x6a805801bc00ac072016d0106027004c0093012e05c80530084009402380a48016002201240240171001a001c005016f021e03fc08381040206050402a8067028001c8052808f0180032806400c7003a05a8084811001f605b007480ea01da03bc06b00a1013a03c409a8014000002a405f009e0264027c07580f00144028c029008b02aa032c046802f02b200b8096012d025e01a803580dd01c0059c0970169⟩, ⟨0x69b040a1600a004701e60e006002000c20580280104060020,26,0x438086006a02140250016008e0180023006100cc00e00280051009e050405180ef0028000005480be008a0234070012e⟩, ⟨0x37adbaad3603cc142090,67,0x2dc05780d0016602c805b01160246048809280dc013802940388072015005d002a80b4018e043408300ff02a0054c07b00f701e803cc019009102a40550040017302d200bc06e806b011a03800b381590116055407680ee017002740788135000002a405f009e0264027c075813101e002880518052005c04b0096812e⟩, ⟨0x3755a6c12583cc14209004081840b0041,30,0x650080027802940a9003d00e400bc008009d013e03ac0788135000002a405f013101e002880518052005c04b009680f801fc05d4035812e⟩, ⟨0x1baad36092c1e60a104802040c2058,49,0xdb0186048808e0139015a02c002f806000aa029401f803e008201a001e00040044002000c003d00da05d807280e601d203a807680ee013a027c07580f1026a000005480be00a400b8096012d01fc05d4035006b01ba04b80540092⟩, ⟨0xdd569b04960f30508240102061,25,0x2f00da054801e813d008602280458177000002a405f0052005c04b009680f802ea01ac046008d025c028805180e7⟩, ⟨0x6eab4d824b0798284120060,26,0x9e808b02a8011000e8069007a0558064008f000002a405f002e025804b407f017500d60374046008d025c028805180e7⟩, ⟨0x6eab4d824b0798284120059,25,0x2f00da054801e813d008602280458000015202f8029002e025804b407c017500d60230046812e0144028c0738179⟩, ⟨0x6eab4d824b0798284120041,35,0x328052813d0100019c0a9003d028200bc008009d013e03ac0788135000002a405f013101e002880518052005c04b009680f801fc04200ba806b025c05e00bc817a⟩, ⟨0x1baad3607602300f307003641820ba04c00e8040008,7,0x30c0ab80e501cc00f4096812e⟩, ⟨0x3755a6c12583cc142090,65,0x8900760018028809a0064020806d013d02f8048808e00ad00be018002a80a5007e00f80208068007800900110008003000f4034806d02f605e80bc009202f201a804600dd00d6023407380e901d403b4077009d013e03ac0788135000002a405f013101e002880518052005c04b0096812e01fc042c0870175⟩, ⟨0xdd569b01e60d805082400c2019,17,0x13d0084008c00800080030000005480be005c04b0096812e01fc05d4037017d⟩, ⟨0x6eab4d80f306c0284120061,16,0x280015409e8144029c00f40bf009e0264027c075802e025804b4097017d⟩, ⟨0x3755a6c0798284120061,48,0x10000240650020014a0220039013f005e004409b800e0090012c06280c600c200f4030001002b4022c0bf809d013e03ac0788135000002a405f013101e002880518052005c04b0096812e01f003f8080010802ea01b8070017d⟩, ⟨0x1baad3603cc142090,20,0x2601840300090011e0600070006e02fa03f80ba802e000002a405f012c025a04b805100a3⟩, ⟨0x69b02300f30208080032016,9,0xb00aa00840998018000002a405f0040⟩, ⟨0x3755a6c12503cc142009,69,0xa502b8034c04d809a016a04a406f80a6011c02c00400149005401540060007001603b407780a1017002740788135013c04c804f80eb026203c003d807900ee035c07f00ff01f4044407e8043011800d80c10049009a01b8029003a00c003a000c0000015202f8016002d01c000cc073808f01780288051803d01740604096812e⟩, ⟨0x10007c83cc1920b805802a414c08a,7,0x49405a80d901a602f807680ee⟩, ⟨0x10007c83cc1d00b805802a414c088,6,0x8b01250166037007680ee⟩, ⟨0x6eab4d811908003e41e60b805802a414c08803081680b0008,22,0x40809c0002035004d01850100061007580f1026a02e004f8014000002a405f0132026203c005100a3⟩, ⟨0x36a1af410a08141e60b703c818408203c01b807c032005,14,0xb809300bc0190032814800e403a40750135003001000888043⟩, ⟨0x3755a6c12503cc1520a1,48,0x30c02a8058007b00f001dc0218183014a061c0460036009a006007380fd01f2060801d0052009200b006b806001d000b4070003300dc023c05e00a2014600f405d0181025a04b804f0132000002a405f009d013e03ac0788135⟩, ⟨0x1baad3609281e60a1,43,0x809b00280140015800c813a00aa06200c18106020203f407e0182002a013401d004900c000b4016004001d00380037009f00520148019808f017802880518018007a02e80c0812d025c000005480be⟩, ⟨0x2320a803a01c80d404402080e80700300148074010005,2,0x18049⟩, ⟨0x3755a6c08c83cc1500a1,64,0x9c016c0268019027003600920128028c011c024018a014c01f804b00730150024c04d00a502820068012813e00ac002c00e005501d203a807700a1013a03c409a8000015202f804f0132013e03ac029008f0178028805180cb008001a405d80dd00d6062401e80ba030204b409700fe020203f008300fd⟩, ⟨0x1baad3604641e60a101e00c003e008,44,0x30c0168052804c009a01c8054004e028204c004e809f01d603c409a80520086023004680e7011e02f005100a3008001a405d80dd00d6062401e80ba025a04b808300fd01a402a805480be00a8015c0c58181⟩]
def os : List (Nat × Nat) := [(347,0x1b50d3606d81e60d9060829814209003c81c40d0041), (348,0x1b500bc03cc0f20710340160082037), (349,0x6eab4d80f307483641920c105081c4082011), (350,0x37adbaad3603cc1920c105082400f2071), (351,0x1bd6dd569b01e60c90608284120071), (352,0xd3608c41d00c905b82c0152092), (353,0xda869b04ce10007c83cc1b20c905c02c0082011), (354,0xdeb6eab4d80f30648304142090), (355,0x1baad3609281f00f307403641900a905081840a0008), (356,0xdd569b049410007983a01b20c805f02e01600a905081840a0008), (357,0xda869b01e60c1054028412006102c0124082038), (358,0x6f5b6fda6c07983a41b20c806082a41420990308124082011), (359,0x6f5b755a6c0798304142090), (360,0xdeb6eab4d80f30640284120068), (361,0x6f5b755a6c07983a4142090), (362,0x1bd6dd569b041a0f30648284120068), (363,0x1bd6dd569b04180f80798324142090), (364,0xdeb6eab4d820c0798324142090), (365,0x1a6cd1f07f41e60f107403241740a9), (366,0x41214403201840a804801e009004001d00a0044010005), (367,0xdeb6eab4d824b10485e02880f3074032414209904001e40d205801c00c0022008), (368,0x6f5b6fda6cd1f05e01e60e806482e81520a104e826c100079034819c0b0038), (369,0xdeb6dfb4d82090bc03cc1d00c905d02e01520a104e826c12808003c81a40b004101d00c004800c), (370,0x10c083440a0b204001e40e805a02c015007803a01c0090028012), (371,0x6f5b755a6c0798324142090), (372,0x69b040a1600a004701e60e006002000c20580280104060020), (373,0x37adbaad3603cc142090), (374,0x3755a6c12583cc14209004081840b0041), (375,0x1baad36092c1e60a104802040c2058), (376,0xdd569b04960f30508240102061), (377,0x6eab4d824b0798284120060), (378,0x6eab4d824b0798284120059), (379,0x6eab4d824b0798284120041), (380,0x1baad3607602300f307003641820ba04c00e8040008), (381,0x3755a6c12583cc142090), (382,0xdd569b01e60d805082400c2019), (383,0x6eab4d80f306c0284120061), (384,0x3755a6c0798284120061), (385,0x1baad3603cc142090), (386,0x69b02300f30208080032016), (387,0x3755a6c12503cc142009), (388,0x10007c83cc1920b805802a414c08a), (389,0x10007c83cc1d00b805802a414c088), (390,0x6eab4d811908003e41e60b805802a414c08803081680b0008), (391,0x36a1af410a08141e60b703c818408203c01b807c032005), (392,0x3755a6c12503cc1520a1), (393,0x1baad3609281e60a1), (394,0x2320a803a01c80d404402080e80700300148074010005), (395,0x3755a6c08c83cc1500a1), (396,0x1baad3604641e60a101e00c003e008)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 347 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x1db8ed073837e1bd8d8467a33918d0c185e62ed1738b745ac2d51698aa452429010788183f21e20d386983281860c185d42e816a0b383cc1d60d706a031c1880a80528280134098049021810608003a01900aa05402981480a204f027013409404602200ec074022 else (if page<2 then 0x3b81d94ea274739e9cf0e7673a39c9cdce647303951ca4e5072138f9c60e086d83659ad0d526a634e9a6cd2c69034519a4cac65332918acc4460d2e79728b5a5aa2c915e8ad856328013809724b825312808fe47c23b11588a044521490207de3d91ec0f587743b9 else 0x60db03d7dabd15e7af1575cb445962ca5646b0c5762ba55caab2558aab9534a6d534a995454a1250728293d09d84e527113869b74d0a63931a9844c0a5ed2c69624a6a515288943498a48d22c90c48223651908b7455a28d0aa83740ca048fc07df3e51eccf3078f)) else (if page<4 then 0x7d0be65f2ef967cabe51f26f8c7c53e25f10f877c33e09edcf6b7b43d9deccf5a7a8bd05e6cf1c7833bc9dcaeb27443a1dceae35709b845c1cdfb6fd37d9be6df06efb765b16d736b23571a90d1167d32d5930c9764931f58f8c7563931bd8d8c6b634314988ac31 else (if page<5 then 0x9ad4d626ad34c97f4be250f1d18e6c6ee3371988c545a22a314b8a4451a28113e898c4be25d12b89544a624511f88f44761ef0f387643ae1d10e785842be15b0ac855c29214509f84a410a08303f812c0760350197f63fa1fbafda7ecbf61facfd57ea3ef9f7afa6 else 0x4ea274f3a69cf4e6e7353999cb4e2e7153899c44e1e7073829becdea6ed3719b64dae6d13649b1cd866c135c))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 4458 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 4458 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 4458 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 4458 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 51, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4458 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 307) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4458 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4458) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg307 : ∀ k : Fin 3, 4458 ≤ seedRef (307+k.val) ∧ seedRef (307+k.val) < 4515 ∧ seedMask (307+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (307+k.val)-4458) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 307 ≤ i) (hi : i < 310) : 4458 ≤ seedRef (i) ∧ seedRef (i) < 4515 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (i)-4458) := by
  have h := origin1Pg307 ⟨i-307,by omega⟩
  rw [show 307+(i-307)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 4458 ≤ i) (hi : i < 4515) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (i-4458) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 4458+(i-4458)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt1 (i-4458) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg310 : ∀ k : Fin 3, 4515 ≤ seedRef (310+k.val) ∧ seedRef (310+k.val) < 4582 ∧ seedMask (310+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (310+k.val)-4515) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 310 ≤ i) (hi : i < 313) : 4515 ≤ seedRef (i) ∧ seedRef (i) < 4582 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (i)-4515) := by
  have h := origin2Pg310 ⟨i-310,by omega⟩
  rw [show 310+(i-310)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4515 ≤ i) (hi : i < 4582) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (i-4515) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 4515+(i-4515)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt2 (i-4515) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg313 : ∀ k : Fin 1, 4738 ≤ seedRef (313+k.val) ∧ seedRef (313+k.val) < 4809 ∧ seedMask (313+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh6) (seedRef (313+k.val)-4738) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 313 ≤ i) (hi : i < 314) : 4738 ≤ seedRef (i) ∧ seedRef (i) < 4809 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh6) (seedRef (i)-4738) := by
  have h := origin6Pg313 ⟨i-313,by omega⟩
  rw [show 313+(i-313)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 4738 ≤ i) (hi : i < 4809) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh6) (i-4738) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  simpa only [show 4738+(i-4738)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt6 (i-4738) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg314 : ∀ k : Fin 2, 4809 ≤ seedRef (314+k.val) ∧ seedRef (314+k.val) < 4868 ∧ seedMask (314+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh7) (seedRef (314+k.val)-4809) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 314 ≤ i) (hi : i < 316) : 4809 ≤ seedRef (i) ∧ seedRef (i) < 4868 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh7) (seedRef (i)-4809) := by
  have h := origin7Pg314 ⟨i-314,by omega⟩
  rw [show 314+(i-314)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 4809 ≤ i) (hi : i < 4868) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh7) (i-4809) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited8 i (by omega)]
  simpa only [show 4809+(i-4809)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt7 (i-4809) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg316 : ∀ k : Fin 12, 4918 ≤ seedRef (316+k.val) ∧ seedRef (316+k.val) < 4976 ∧ seedMask (316+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9) (seedRef (316+k.val)-4918) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 316 ≤ i) (hi : i < 328) : 4918 ≤ seedRef (i) ∧ seedRef (i) < 4976 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9) (seedRef (i)-4918) := by
  have h := origin9Pg316 ⟨i-316,by omega⟩
  rw [show 316+(i-316)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 4918 ≤ i) (hi : i < 4976) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh9) (i-4918) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited10 i (by omega)]
  simpa only [show 4918+(i-4918)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt9 (i-4918) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg328 : ∀ k : Fin 19, 4976 ≤ seedRef (328+k.val) ∧ seedRef (328+k.val) < 5033 ∧ seedMask (328+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh10) (seedRef (328+k.val)-4976) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 328 ≤ i) (hi : i < 347) : 4976 ≤ seedRef (i) ∧ seedRef (i) < 5033 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh10) (seedRef (i)-4976) := by
  have h := origin10Pg328 ⟨i-328,by omega⟩
  rw [show 328+(i-328)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 4976 ≤ i) (hi : i < 5033) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State10) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh10) (i-4976) := by
  simpa only [show 4976+(i-4976)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt10 (i-4976) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5033, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State10) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs313 : i < 313
  · by_cases hs307 : i < 307
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs310 : i < 310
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
  · by_cases hs316 : i < 316
    · by_cases hs314 : i < 314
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
    · by_cases hs328 : i < 328
      · obtain ⟨lo,hi,eq⟩ := origin9Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin9Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin10Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin10Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 50 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh11) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 50, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<50) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<50) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State11]
  by_cases h : i<5033
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5033 < 50 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5033) hj
    change Sat f (wantedMask (i-5033))
    rw [q]
    exact outGood f good _ hj
