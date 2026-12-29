import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x8a009002800c004, 0x21804c016004001a004, 0x19a208c0260070037010007c022005, 0xcd1026007c03b01c00dc04001f00e8058028005, 0xa404a005, 0xc8044012007, 0x1b807c02e007, 0x334411804c024c0b003801b8080014008, 0x4400a0030010004401c008, 0x8c010407001d00c8058028008, 0x19a208c0260070037010007c028008, 0x6f5f4d80b7040010406e0300148090040008, 0x4a00700300148098048008, 0x94019c08203801800a4048008, 0x4a00ee06701c00a4048008, 0x9403a812606801b80c0052008, 0x930148064014009, 0x9302480a4014009, 0x148064022009, 0x112009, 0x2500ea04981c40d004901b80c005200a, 0xd3702a005000b, 0x34d800b, 0x23802000e806802800c, 0x34d8140040010406e030010007c02200f, 0x19a20608284038010, 0x67402800c105082000c204101c00dc060010, 0xcbb6524120010, 0x65d8120010, 0x2080c4052011, 0x388104062011, 0x1a400540104062011, 0x3881840a2011, 0x126013, 0x4700b80410100074034014, 0x74032015, 0x7a015, 0x9b01d807c03801b80c804c016, 0x4d80ec03b01c00dc04c016, 0x1b807c032017, 0x6688130018, 0x104072019, 0x308164092019, 0x3c81840b2019, 0x1d807c03a01b, 0xcd106701780a004d025011801c, 0x668813801c, 0x6f5f645a6c04c024c0c205801c00dc04001d, 0xa002000c204101f00e006001d, 0x30817409a01d, 0xa001f40c204101b80c004001f, 0x30810404201f, 0xdeb83800f405b02080f807601f, 0xdd585f81fc079035818407c01f, 0x37560fe035818408201f, 0x30817c09e01f, 0x30817c0b601f, 0x3f81840be01f, 0x12505001c008001d80e0060020, 0xa0020008203e01e00e0060020, 0xa001f40c204101f00e0060020, 0xb0038010006102f01600a0020, 0xb0038010006102f01700b0020, 0x6eaf3a02670db06782c00f9053028012608003081700b0020, 0x4a00d006701b80c0052024, 0x66025, 0x7a025, 0x14a025, 0x8500ec06e034019c08c026, 0x3380dc052027, 0x14e027, 0x34dc0a801d00b8058028, 0x69081e20c105880b8058028, 0x34019d105602a0058028, 0xd3702a00d6028, 0x1a6c0e004001820be05e0280122028, 0x69b0150028, 0x2080c405a029, 0x2080c405e029, 0x34dc09002080e8062029, 0x1a6c02080e8062029, 0x388104062029, 0x34819c092029, 0x152029, 0x1a6ece880e805c02c, 0xd3600e805c02c, 0x10407a02d, 0xd36010407a02e, 0x3f81bc0ce02f, 0x15e02f, 0x33a024a0a002841320800308104070030, 0x608204082031, 0x162031, 0xdb03d817c0b805b82c812c036, 0x4ce036, 0x104072037, 0xbf02000fe071033817807c037, 0xbf02000fe07a038819c07c037, 0x5f82dc14e037, 0x7b82dc14e037, 0x7b82fc16e037, 0x99816e037, 0x6eaf6460fc07502000f20720320160082038, 0x1b50d9185e00f207603a01c4082038, 0x5e010007903b01d00b0038, 0x1e4082039, 0xbf02000fe07d03b017807c03b, 0x3f81ec0b603b, 0xd2002b815803b, 0x17603b, 0x60820408203d, 0xea03d, 0x5f810007f03b01b80bc03e, 0x2fc08003f81cc0bc03e, 0x5f810007f03d01d80bc03e, 0x494040, 0x37560fc039818409a041, 0x4081c40c2041, 0x4081e40c2041, 0x4081f40c2041, 0x4081fc0c2041, 0x37520fe07e02040c2041, 0x6082c4142041, 0x6082f4142041, 0x6082fc142041, 0x33813c092047, 0x6a68190048, 0x1ac60e607281d80dc06d031011804c, 0xd646a6c19c04e, 0x6b1819c04e, 0x3f81bc0ce04f, 0x1a2051, 0x2f008003c81d80d0058, 0x1b2059, 0xdeb83a412605a, 0xe605b, 0x1ba05d, 0x708344142061, 0x708374142061, 0x99c1c2061, 0x6d4b6460ea03901a80cc064, 0x20503901a80cc064, 0xda76c840cc064, 0x1ca065, 0x1bc0d2067, 0x3f81e40ee067, 0x1b50d9181e40e2069, 0x1d2069, 0x36460f007501c80e006a, 0x36f9b4d07803a80e006a, 0xdbe6d3c1d406a, 0xdbf6d441d406a, 0x69bb3a206b, 0x34d806b, 0x1de06f, 0xdbe6c841e0070, 0xdbf6c8c1e0070, 0xdd56df41e4072, 0x6dfc1e4072, 0x6ea3642072, 0xd926b1c126073, 0x1f40f2075, 0x1ee077, 0x9281f607b, 0x6eac1f807c, 0xdeb6ea41fc07e, 0x6eac1fc07e, 0x202081, 0x6520114086, 0x34c0e605702a014e086, 0x126087, 0x3300b80500264126088, 0x6601b00b804c8258128088, 0x6a01d00b80548298148088, 0x58824411a089, 0x8901d40c105d02c415208a, 0x43a0ea05d02b815808a, 0x12608b, 0x18c052827012008d, 0x8741dc0be05802bc14c08e, 0x6782bc12208f, 0x8801900a80500264126090, 0x608284132091, 0x708304142091, 0x788304162091, 0x788344192091, 0x12a093, 0x12e093, 0x3300d805c0280132093, 0x136093, 0x8003fc1f20f407302f81780b70540290140093, 0x10007a02f81780b80580290140093, 0x2290db03d81d40b805b82b014c093, 0x6d81fe0f905c02dc14c093, 0x166093, 0x11084001fa0e506e02f0170093, 0x4420e907282f0170093, 0x1aa093, 0x1ae093, 0x1b6093, 0x6b241d4093, 0x1e6093, 0x6c8b58e093, 0x3640093, 0x6701b80bc0500274134094, 0x8701e80bc05c02c8148094, 0x8841e80bc05c02c8148094, 0x8941e80bc05c02c8148094, 0x8a01e80bc05c02c8148094, 0x8c41e80bc05c02c8148094, 0xdb03d817c0b805b82c814c096, 0x7c8364192099, 0x8741f40be05e02ec16409a, 0x8c41f40be05e02ec16409a, 0x49609a, 0x70830414209d, 0xe004001820be05e02e01600a0, 0x13309281b20a1, 0x6a01d00b805802a414c0a4, 0x8c02000f407883b01d00e506c83241600a4, 0x8a41e80ec07403941880a4, 0x3941520a5, 0x39415a0a5, 0x39418a0a5, 0x3a41ca0a5, 0x3b41ca0a5, 0x2c415e0a7, 0x3bc15e0a7, 0x7883041620a9, 0x7c83a41ca0a9, 0x6082fc16e0af, 0x6dfb6461f008003fc1fa0f107503a01a00b0, 0x7c02000f107603a01a00b0, 0x7c02000f107703a01a00b0, 0x7c02000f107703b01d00b0, 0x3041720b7, 0x7f830417e0b7, 0x7f83e41ee0b7, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03d01b00b8, 0x7e02000f907b03d01d00b8, 0x9283f81fa08003f81fa0f907603041780ba, 0x7f02000fd07a03b01b80bc, 0x4940c0, 0x8083c41c20c1, 0x8083e41c20c1, 0x8083f41c20c1, 0x8083fc1c20c1, 0x1c406a03301900c5, 0x6e834419a0c5, 0x7c83a41ca0c9, 0x7883bc1a20cf, 0x3ec0fe07c03dc1cc0d6, 0x9984940e0, 0x1ce0e5, 0x3b41d20e5, 0x7c83c41d20e5, 0x1d60e5, 0x7e83c41da0e5, 0x3e41ea0e5, 0x6eab6460ea, 0xdebeeaf6a60ea, 0x41210d, 0x37ae111, 0x408119, 0x410119, 0x37ae119, 0x41211d, 0x408129, 0x41a129, 0x37ae129, 0x40a137, 0x37ae137, 0x408141, 0x418141, 0x37ae141, 0x42a161, 0x37ae161, 0x37ae179, 0x40a17f, 0x42817f, 0x37ae17f, 0x46218d, 0x440199, 0x45a199, 0x462199, 0x44819d, 0x44019f, 0x4621a7, 0x4401a9, 0x4401b7, 0x4621b7, 0x4381c1, 0x4401c1, 0x4501c1, 0x4521c5, 0x43a1cb, 0x4421cd, 0x4381f1, 0x4401f1, 0x4521f1, 0x4601f1, 0x4401f7, 0x4381f9, 0x4401f9, 0x4501f9, 0x4581f9, 0x4601f9, 0x43a1fb, 0x4421fd, 0x4601fd, 0x3345977, 0x33a19a3, 0x34d99d1, 0x3485a01, 0x34d9a41, 0x34dda43, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3699b21, 0x364bb23, 0x36fdb53, 0x37adbab, 0x1bab12507e01f20f407402dc0fc03c01c00dc060020, 0x7282dc12603f, 0x2000ce04101f00f00700300148090040008, 0x7e02000f907403941b00b8, 0x4001f20e506c02dc152093, 0xfc84001ca0b70580294140093, 0x232072035019008203801800a4048008, 0x6c881ca0b7049818406c01f, 0x1b2307c03c81d4078, 0x80039416e09303080d803e018, 0x22008003981780b7054029c140093, 0x2f008003c81cc0b0038, 0x80039416e0a0049818406c01f, 0x10007c839416e093039018406c01f]
def ts : List Step := [⟨0x8003e41ca0b7049818406c01f,40,0xfe01d006f80e10164030c094812801a20468098012f0266052004300a0010e054808180c7017403080758142028804100a6010100f601cc06c80b701ae03cc045015101fa017806b00bd⟩, ⟨0x4001ca0b7049818406c01f,64,0x27004dc04c001b012e0078049009c01ce00ec049806f010801a007e00a200ba04b809581220186019804f0150005601d80a68153011402dc044807b00f401f00a88029029c031805d80c2019202a005880aa01d603cc04780fe027c05000640146006601cc07e805e01ac02f40898116028804100a60101⟩, ⟨0x1ca0b7049818406c01f,36,0xce024404b808c0128027803880a1007201a405200a6006a053407b00f401ee03d405381540232045808281440208053007e805e019201cc07980d6017a04040478146⟩, ⟨0x375610007c83941780b7054028012607e01e00dc060020,25,0xa901c403000900123029404c4099814501bc038005f00aa01d6040407f005f00e6040c07600f301ac02f407680a6⟩, ⟨0x6eac2000f907282f016e0a004982040c201f,20,0x260051406700e501ba055802d806e00f002e806100eb01e600cc02f815500e6035805e8103⟩, ⟨0x6a682000f907403941700a004c824c052009,10,0xa4013201a6047003f00ab0022004c00b013d⟩, ⟨0x1bd7d3604001fa0f907403941780b7052828012608001b80a4040008,25,0xf1026a04d0092812401b003b407300f000d801b40a5005000b8002c06f00e1008601cc07580f301ac02f4081813b⟩, ⟨0x6eaf53410007e83e41d00e505e02dc140099049818405201f,38,0x168030015c017006c00b500c8034c07800ab0178047809801250236033c067015902b002e806100eb01e60518019805f02aa01cc06b00bd020604e009c813d022605100ab8053⟩, ⟨0x3757a9a08003f41f20e807282f016e0a0049818405201f,27,0x4c00a400ce010a056400380100050056805d00c201d603cc019805f02aa01cc06b00bd0206005809c0139027a04280a20157⟩, ⟨0x37560f907b82dc10007d03080f807601f,7,0x1a801c80a601da028808c8144⟩, ⟨0x1babd4d04001f20e807282f016e0a0049818405201f,25,0xd1029404cc078015c00a0017001900a402b602e806100eb01e60518019807301ac02f40aa8103027a044c0a20157⟩, ⟨0xdd5ea682000f907282f016e0a0049818405201f,31,0x1ac01a0050014c003c0608011029e048803f00c4010c03e8049815d00a601cc07580f301ac02f408080fe028c022c0328155002c04f40870144⟩, ⟨0x6eaf53410007c83941780b7050024c0c201f,43,0xb806600300110017001f80d800c60190078011e02600494091011f010a033c067014901ca0374026015e02ae045408981440174030807580f3028c00cc02f807301ac02f40328155020604e009c813d⟩, ⟨0x2000f907b03a01ca0b70540294140093,18,0x5480e201800480091814a026204cc07800aa01d603cc06b00bd020203f808180de⟩, ⟨0x353410007c83a01ca0b8050024c052009,7,0xa00ac0010002c04e009c813d⟩, ⟨0x6ea42000f9074039416e0a5050024c0fc03801800a404c008,7,0x29408700ed001805800218053⟩, ⟨0xdd4ea682000f907883941780b7050024c0fc06701b80c0052020,35,0x34c05a80070170042805f80a500c8021406080f001dc053c0980122019c05880b0804500a602e806100eb01e603f802f807301ac02f40818016027004e409e8100⟩, ⟨0x1ba9dbe6a682000f907282f016e0a004982040c201f,31,0x3680310121017e033807200dd0098058c080009b00b601e003a80ba018403ac079803300e6035805e81550206023804b0101013204f4065808f⟩, ⟨0x1ba9d3604001f20e807282dc14a0a004982000ce06101800a403e008,21,0x70022e01600860057007200300a38162028c00cc02f807301ac02f40228155008602880b00053⟩, ⟨0x6ea76f9ac608003e41d00e505e02dc14a0a0049818405201f,59,0x450022003d00a401f401b807e010202e404180fb013403a00750085025803b8093009b0036052806c0051003e01700b280640144058007080a8016202a8019807301160194081813b026e04e009c816400a601140aa808e012c040404c813d0196023c0b0813f01d603cc06b00bd⟩, ⟨0x6f5f4d80b7040010407c03701800a4040008,5,0x420076002c089805f⟩, ⟨0x36f9a9a11003e41d40d9058828013209304001fc0ce05e01f00dc052008,19,0x45c030010c012a003c05c0052016a01f80698141019603cc06b00bd013204f4029805c⟩, ⟨0x1ac608003e41d00e505e02dc140093039018405201f,57,0x250082043c0a58108004e001c0140168007202940b3805c017e01900510085018203c0077014f02600488067016602c202e806100eb01e603f80a3003300be01cc06b00bd0206005809c013902c8027c029804502aa023804b009d02be03240808099027a04fc065808f⟩, ⟨0xd6304001f20e505e02dc140093039018405201f,44,0xc000e408b80a50218059c060801400a200440a78122012a01f8062010001f4024c0b48053028203ac07980fe028c00cc03980d6017a055400b008e012c040404c813d011e059004e815f019204fc04f80cb⟩, ⟨0x6f5f4d8080028010406e030010007c022008,4,0x3000200898107⟩, ⟨0x6b182000f907282f016e0a004981c80c201f,66,0x8a0118007a018401c80a502d6028c01000d4012a004c00e00af01c80170056804b017e018c076806401e004c00928121010a033406780ce0292039406e804c02d405900470096013a057c05880ba018403240a080eb01e604040478146006601cc06b00bd011601940aa8103013e032c04c8137027004e409e813f⟩, ⟨0x3757a9a07c83d01d00b704981f807803701800a4048020,29,0xd3015801f801400110020004c00600460182048c08e8133021c05140530144017402ec07580f300be01cc06b00bd002c04e009c813d⟩, ⟨0x1a9a08003e41d00e505c024c052009,16,0x23a04cc056014801a601f801400110020004c05d00bb002c04e009c813d⟩, ⟨0x1a9a08003e41d00e505b82c014a09303f01c80e003c01b80c0052020,39,0x38c05480ea018204b00900123026204cc07800ed014a0438006808e0136025804e816d01c2010c05500c90202023c07f005f00e6040c04f80cb013204f4029816e01d603cc06b00bd⟩, ⟨0x1ac608003e41d00e505e02dc126081039018405201f,44,0x1f003e406d80dc01d003c8081009b00f20274076814501e003b809b0127026004ac06880d0019c05bc02d806e00f001d406280ba01840324075803300be0554081809f019604fc03d016c01e601cc06b00bd⟩, ⟨0xce8092814208003901a80ce06403080f806e030014809003e008,12,0xb40448005010d004800340a581470066017c0398138⟩, ⟨0x1ac608003e41d00e505e02dc12607203080c005201f,47,0x28801280f0021e001809801110000033801d80040082010c0210171008a023804b009d0288059c01080b10174030806480cb0202023c0a3003300be055403981030272026400b013d02d805b809f80eb01e6035805e8170⟩, ⟨0xd6304001f20e807282f016e093039018405201f,41,0x10062005c01101060216042400180090046009c01400b60058006c00c8050009a007c0b9016e015002c405500eb01e60518019805f02aa01cc06b00bd027604dc09c0139027a04fc0b60053⟩, ⟨0x3c01d409304081c80d406803080dc052008,14,0xa2010e013a003c04a805b00ea03240a080cb00e603cc06b00bd⟩, ⟨0xce803a814209304001c80d4068032018407c03701800a403e008,13,0x42007605c4089008d021a0430007803300be01cc06b00bd⟩, ⟨0x6c882000f907282f016e093039018405201f,46,0x17802a028800a004e80b6012a006c00c8051003e05d40ba001100fc040007d009302e6014c06480a8016202a80a080cb01e6040404781460066017c0aa807301ac02f409d8099002c04dc09c0139027a04fc0b600ca⟩, ⟨0x364410007c83941780b704981c80c201f,24,0xc603c006d01300242033807280dd009805d803d016c027a04fc06500ba018401cc07580f301ac02f40aa8103⟩, ⟨0xda96c8c1f20f707502dc100072032018408203e01b80c005201f,18,0x48004000e000e404600a6006c03b4051010e0232010801d805f022605100820033⟩, ⟨0x2000f907b03a01ca0bc05b82a0140093,11,0x338098016001e002e806100eb01e6035805e8103⟩, ⟨0x8003e41d00e505e02dc140093039018405201f,37,0x12c01d40498070809a0138036005f80700072014402e00a602f003b403200a202f2055c03980eb01e6035805e808f028c05540818143013c032408c8144020805dc0808053⟩, ⟨0x36fdb2308003e41d00e505f02dc1600a804982040c201f,35,0x38c05480ea01a404b00900123026204cc0768102028a0290053009c00b601b803b807800ea02a805d80c201d603cc07f003300be055403980d6017a040c0820101⟩, ⟨0x1b2308003e41d00e505b828412607203080c005201f,52,0x50004802d001a0270015002c800c015201180690120024604cc0780056008405e001d003b015402ec06100eb011e03f809f014001900518019805f011601940aa8103028604380898144020804040bd807a00f803cc03980d6017a014c04f00c9⟩, ⟨0x1b23d4d04001f20e807282e014209303900dc05c02c014809003e010,32,0x50009c05b0026003600380228137011804e002a8099027205b809e80a8016202a8079808f00be01cc06b00bd02860278064810e022005100820101⟩, ⟨0x10007c83d81e80f107603a01cc0be05b82c0150093,17,0xe3015203a8069012c0240048c098813301e002a805d80c201d603cc06b00bd⟩, ⟨0x8003e41d00e505e02dc14a093039018405201f,66,0x27806a0168029005980f1016004d409a00d5025604a8096808001d4028c041009a00e401c001c808c014c00d803180ed014405f80be80de01c2010c05880c201d6023c07f013e028003200a301550206050c08c8144020804040bd807a00f803cc029801d009a013804e005102f805e803980d6017a05dc04f00c9⟩, ⟨0x4001f20e807282f016e093039018405201f,45,0xe90106026801e80700072029807680a2010a03c00770130025603380bf809c00a205f00bd807a00f805e805d00c201d603cc0a3003300e6035805e808b00ca0554081809e0192045408c8144020805dc0808053⟩, ⟨0x2000f907282f016e093039018405201f,45,0x3e0110021407900ef014805e001e013600a201d401c013001a2027004300c401fe038008001800174030807580f3011e0518019805f00e6035805e808b00ca05540818143013c03240898115028804100bb8101⟩, ⟨0x2000f907403941780b7052828012607203080e805801f,26,0x2c00700072029804600ed0144011c025016001ba023c09f0140019005180a1809e019204640a2018102ae04100bb8101⟩, ⟨0x8003e41d00e505e02dc140093039018406001f,50,0x24009c00b0018003800390118029801b00bf01da019005100f0026003380c10056007400ec0ab80ba018403ac079808f027804f80a000c8028c00cc02f807301ac02f4045806502aa040c0a1809e0192044c08c8144020805dc0808181⟩, ⟨0x6dfb64610007c83a01ca0be05e02dc160093040818406001f,20,0x19c04c006e814502f601b803c00ba018403ac079803300be055403980d6017a040c0820101⟩, ⟨0x2801180728294142093040018406e03001600a003e014,26,0x500140008014005a003404e000a804901ba037801080b101e604e809e013e02800320080803300be01cc06b00bd⟩]
def os : List (Nat × Nat) := [(339,0x8003e41ca0b7049818406c01f), (340,0x4001ca0b7049818406c01f), (341,0x1ca0b7049818406c01f), (342,0x375610007c83941780b7054028012607e01e00dc060020), (343,0x6eac2000f907282f016e0a004982040c201f), (344,0x6a682000f907403941700a004c824c052009), (345,0x1bd7d3604001fa0f907403941780b7052828012608001b80a4040008), (346,0x6eaf53410007e83e41d00e505e02dc140099049818405201f), (347,0x3757a9a08003f41f20e807282f016e0a0049818405201f), (348,0x37560f907b82dc10007d03080f807601f), (349,0x1babd4d04001f20e807282f016e0a0049818405201f), (350,0xdd5ea682000f907282f016e0a0049818405201f), (351,0x6eaf53410007c83941780b7050024c0c201f), (352,0x2000f907b03a01ca0b70540294140093), (353,0x353410007c83a01ca0b8050024c052009), (354,0x6ea42000f9074039416e0a5050024c0fc03801800a404c008), (355,0xdd4ea682000f907883941780b7050024c0fc06701b80c0052020), (356,0x1ba9dbe6a682000f907282f016e0a004982040c201f), (357,0x1ba9d3604001f20e807282dc14a0a004982000ce06101800a403e008), (358,0x6ea76f9ac608003e41d00e505e02dc14a0a0049818405201f), (359,0x6f5f4d80b7040010407c03701800a4040008), (360,0x36f9a9a11003e41d40d9058828013209304001fc0ce05e01f00dc052008), (361,0x1ac608003e41d00e505e02dc140093039018405201f), (362,0xd6304001f20e505e02dc140093039018405201f), (363,0x6f5f4d8080028010406e030010007c022008), (364,0x6b182000f907282f016e0a004981c80c201f), (365,0x3757a9a07c83d01d00b704981f807803701800a4048020), (366,0x1a9a08003e41d00e505c024c052009), (367,0x1a9a08003e41d00e505b82c014a09303f01c80e003c01b80c0052020), (368,0x1ac608003e41d00e505e02dc126081039018405201f), (369,0xce8092814208003901a80ce06403080f806e030014809003e008), (370,0x1ac608003e41d00e505e02dc12607203080c005201f), (371,0xd6304001f20e807282f016e093039018405201f), (372,0x3c01d409304081c80d406803080dc052008), (373,0xce803a814209304001c80d4068032018407c03701800a403e008), (374,0x6c882000f907282f016e093039018405201f), (375,0x364410007c83941780b704981c80c201f), (376,0xda96c8c1f20f707502dc100072032018408203e01b80c005201f), (377,0x2000f907b03a01ca0bc05b82a0140093), (378,0x8003e41d00e505e02dc140093039018405201f), (379,0x36fdb2308003e41d00e505f02dc1600a804982040c201f), (380,0x1b2308003e41d00e505b828412607203080c005201f), (381,0x1b23d4d04001f20e807282e014209303900dc05c02c014809003e010), (382,0x10007c83d81e80f107603a01cc0be05b82c0150093), (383,0x8003e41d00e505e02dc14a093039018405201f), (384,0x4001f20e807282f016e093039018405201f), (385,0x2000f907282f016e093039018405201f), (386,0x2000f907403941780b7052828012607203080e805801f), (387,0x8003e41d00e505e02dc140093039018406001f), (388,0x6dfb64610007c83a01ca0be05e02dc160093040818406001f), (389,0x2801180728294142093040018406e03001600a003e014)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 339 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x27f93f89f64de26d13649924c726193009784b925912bc91048123e11d48de42b2028fd07d23cb1c80dfc6f63671ae0ce065c3121818c085e42d21688b1057028411408784242020fd075c39c1cb0dd86dc35e1ac0d5068031c1850bb057827c0e9054024c026003 else (if page<2 then 0x42da054fde7be3de9eecf5a7ac3d59ea8f5279e3cd1d44ea074e3a31d0ce667313931c88e0e6fe3771bacdcc6e53701b7cd746b935b1accd4c66d3309904c786393101818bc25e02ee1734b845c02df16d4b665b22d31670b005792ba95c8ab254f2a31500a7c527 else 0x660b30196ecb165732b192ac8e63fb1c98aec41619b01d7c6bd65e9ae8970eb7b5bbaca5588ab0552aa89542a9e546a9d54d8a5a52aa9494a2a4051fa8ed45ea2d50e286d422a0e504a8113f09ef4ee27093669b24d8268d3429604a324f126491f46822a5132897)) else (if page<4 then 0x8054025fecfc37c9bd95e5af1f7893c45e20f0f7863ba5daeed0767bb31d8cebe75bba5dd24e91747b9e5c7ce25705381dbe4df16f7b7a1bc8dd76e8b741b98db66c23579aacd516a4343d9ccce4671b3899c2ce066e33659aecd666ab3519a6ccd666332d98ccc5 else (if page<5 then 0x91648aa451227913489644321b90cc82640b1fe8fec7f23f71f98fc47ce3e31ef8f6c7b23631aa8cdc6563271928c5c61e2f71798b4c5922b715a8abc512265130896447a1f10f685ac2c615f0a8851426e12f09583e41d20df06e833c15e051027808c03a01b00b else 0x4c2a60d30597f4bb25992bf954ca8253527d93bc95e4a724492048e647122d))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 4677 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 4677 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 4677 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 4677 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4677 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 5, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4677 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 325) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4677 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4677) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.u25Bank9286) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg325 : ∀ k : Fin 3, 4677 ≤ seedRef (325+k.val) ∧ seedRef (325+k.val) < 4730 ∧ seedMask (325+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (325+k.val)-4677) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 325 ≤ i) (hi : i < 328) : 4677 ≤ seedRef (i) ∧ seedRef (i) < 4730 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (i)-4677) := by
  have h := origin1Pg325 ⟨i-325,by omega⟩
  rw [show 325+(i-325)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 4677 ≤ i) (hi : i < 4730) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (i-4677) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 4677+(i-4677)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt1 (i-4677) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg328 : ∀ k : Fin 4, 4730 ≤ seedRef (328+k.val) ∧ seedRef (328+k.val) < 4781 ∧ seedMask (328+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (328+k.val)-4730) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 328 ≤ i) (hi : i < 332) : 4730 ≤ seedRef (i) ∧ seedRef (i) < 4781 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-4730) := by
  have h := origin2Pg328 ⟨i-328,by omega⟩
  rw [show 328+(i-328)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4730 ≤ i) (hi : i < 4781) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (i-4730) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 4730+(i-4730)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt2 (i-4730) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg332 : ∀ k : Fin 2, 4781 ≤ seedRef (332+k.val) ∧ seedRef (332+k.val) < 4824 ∧ seedMask (332+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (332+k.val)-4781) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 332 ≤ i) (hi : i < 334) : 4781 ≤ seedRef (i) ∧ seedRef (i) < 4824 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (i)-4781) := by
  have h := origin3Pg332 ⟨i-332,by omega⟩
  rw [show 332+(i-332)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 4781 ≤ i) (hi : i < 4824) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (i-4781) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited4 i (by omega)]
  simpa only [show 4781+(i-4781)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt3 (i-4781) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg334 : ∀ k : Fin 5, 4824 ≤ seedRef (334+k.val) ∧ seedRef (334+k.val) < 4875 ∧ seedMask (334+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (334+k.val)-4824) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 334 ≤ i) (hi : i < 339) : 4824 ≤ seedRef (i) ∧ seedRef (i) < 4875 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4) (seedRef (i)-4824) := by
  have h := origin4Pg334 ⟨i-334,by omega⟩
  rw [show 334+(i-334)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4824 ≤ i) (hi : i < 4875) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4) (i-4824) := by
  simpa only [show 4824+(i-4824)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt4 (i-4824) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<4875, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State4) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs328 : i < 328
  · by_cases hs325 : i < 325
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
  · by_cases hs332 : i < 332
    · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin2Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs334 : i < 334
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 51 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh5) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 51, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh5]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State5]
  by_cases h : i<4875
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-4875 < 51 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-4875) hj
    change Sat f (wantedMask (i-4875))
    rw [q]
    exact outGood f good _ hj
