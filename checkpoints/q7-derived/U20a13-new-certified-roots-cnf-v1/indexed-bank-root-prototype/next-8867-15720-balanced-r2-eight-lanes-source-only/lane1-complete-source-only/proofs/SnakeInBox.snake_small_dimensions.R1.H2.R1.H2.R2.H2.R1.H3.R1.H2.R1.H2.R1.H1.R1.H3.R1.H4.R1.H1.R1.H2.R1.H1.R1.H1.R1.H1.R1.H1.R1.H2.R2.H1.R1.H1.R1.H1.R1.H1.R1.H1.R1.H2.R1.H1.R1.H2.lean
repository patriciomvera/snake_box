import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
def ws : List Nat := [0xcbb0248114004, 0x6520114004, 0xe005, 0x81008802400a0030010005, 0x82408802400a0030010005, 0x83408802400a0030010005, 0x12805401a006a0300148064010005, 0xc8044012005, 0x148064012005, 0x248064012005, 0x16005, 0x8801400820290100044018005, 0x4401a005, 0xb401a005, 0x13401a005, 0x21c051017007801e005, 0x19b80508078020005, 0x6402a005, 0xd402a005, 0xcdc04600ae0410148080032005, 0x1a80a404a005, 0x1a80b404a005, 0x3280d404a005, 0x26807302080d4052005, 0x24c06601700a004e006, 0x10e831814c096047022010e006, 0x116831814c096047022010e006, 0x4400600200088038018008, 0x4400a00200088038018008, 0x30010005002080f00700300100044018008, 0x46007002000c8058028008, 0xcdc04601300380100058028008, 0x4600b00380100064028008, 0x8c015c09203801b8064028008, 0x46006e035010007c032008, 0x9401a00700300148098048008, 0x9402a00700300148098048008, 0x9402a00d00380148098048008, 0x9402a00d003801800a4048008, 0x148064022009, 0x2c806402e009, 0x2c8124032009, 0x112009, 0x8140d404101d00c402200a, 0x8140d404101d00c405200a, 0x8140d404101f80dc05800a, 0xbc04e00f, 0x11e00f, 0xcbb0240114010, 0x2080c4052011, 0x2080c405a011, 0x2080c405e011, 0x122011, 0x13201d00d0066012, 0x40a07202d01580a8012, 0x8240fe07d03d81580a8012, 0xcbb6524124012, 0x32ec013, 0x4600b0038010006402c014, 0x9a01d007803801a80c8048014, 0x9a02d00e803c01c00d4048014, 0x9a02d00e803c01c00d4064014, 0x8600e805c02c0154088014, 0xd4032015, 0x7a015, 0x9b02d80ec03e01c00dc04c016, 0x9b02d80ec03e01c00dc064016, 0x1b807c032017, 0x2b80dc032017, 0x1b80cc04e017, 0x1640ae017, 0x12e017, 0x104042019, 0x1c80d4052019, 0x2080e406a019, 0x2080e406e019, 0x308164092019, 0x132019, 0x5780c005f02d015809c01e, 0xcf02f814009f04d025811c01e, 0xcf037817c0a004f826811c01e, 0x66e013c01e, 0x49e01e, 0x2080fc06e01f, 0x3f81840be01f, 0xa0030010004101e00e005e020, 0xa0030010004101e00e0060020, 0xa0030010004101f00e0060020, 0x1bab07f03000c204101e00e006e020, 0xa0030010004101f00f0070020, 0x184082021, 0x5a80d4066025, 0x9b02d80ec03e01c00dc064026, 0x1b80bc052027, 0xc405e027, 0x8941e40ea07402e016a0b0054822010e028, 0x9944520f207503a01700b0054822010e028, 0x7883401920b5054829814009f0490244110028, 0x1a807c83c416a0b00548298110028, 0xd403a01700b00548298110028, 0x13286a01d00b00548298110028, 0x3e41e20cb05a82a4122028, 0x6798150028, 0x4b2028, 0x2080c405a029, 0x2080c405e029, 0x960152029, 0xd0a02ec05c02c, 0x684815802c, 0x10407a02d, 0x3e81b40ca02d, 0x684815c02e, 0x2080fc06e02f, 0x7602f, 0x15e02f, 0x162031, 0x1d80dc06a033, 0xe6033, 0xda03d01780b805a82c8128034, 0x69b0168034, 0x4ca034, 0x10407a035, 0x1f407a035, 0x3e81d40ca035, 0xd20684c16c036, 0x68f816c036, 0x2080fc076037, 0x3f810407e037, 0xd3668fc17403a, 0x7a03b, 0x3f810407e03b, 0xaac0fe03b, 0x342403b, 0x5f01f808003e81ac0b803c, 0xbe03f010007d03a01b00b803c, 0xbe03f010007d03d01d00b803c, 0xbe03f010007d03d01d00d803c, 0x1f408203d, 0x15509c008203d, 0x17a03d, 0xbf03f810007f03d01d809e03e, 0xbf03f810007f03d01d80bc03e, 0x17e03f, 0xd370300116040, 0xd3703ac180040, 0x69b0180040, 0x1a40ca045, 0x1b40ca045, 0x1d40ca045, 0x18a045, 0xd4e69b4190048, 0x6a68190048, 0xdbd6a70190048, 0x6b1819804c, 0x1560aa8520270133096049c04c, 0x3e81b40ca04d, 0xd646a6c19c04e, 0x3f81840be04f, 0x1a2051, 0x1f40ba055, 0x6bc81ac056, 0xe6057, 0xd916bd41b405a, 0xe605b, 0x3f81f40f605b, 0x1f40c205d, 0xd910380126060, 0xd916b1c1c0060, 0xd906c241c0060, 0x20503901a80cc064, 0x36a1b2107303900cc064, 0xda76c840cc064, 0xda76c841c8064, 0x1b40d2065, 0x1d40d2065, 0x1d40da065, 0xe6065, 0xe6067, 0x1ce067, 0x3721b0907903a80e406a, 0xdbe6d3c1d406a, 0xdbf6d441d406a, 0x1ba8d916b1c1e406a, 0x6deb64206a, 0x6ea01e406b, 0x34d806b, 0x1da06d, 0x1bd6dd56dec2020f207881f00f0072, 0xdd46dec1e4072, 0xdd56df41e4072, 0xea073, 0xf6073, 0x6c88126073, 0x6c801ac073, 0x6c8b58e073, 0x6d4358e073, 0x1ee077, 0x1f2079, 0x55607a, 0x7d836c17607b, 0x37adb9107f03f00fc07c, 0x1ba907f03f00fc07c, 0xdeb6ea41f807c, 0x6eac1f807c, 0xdeb6ea41fc07e, 0x6eac1fc07e, 0x202081, 0x1108248114086, 0x1128248114086, 0x1188248114086, 0x6520114086, 0x32c0d605b026012e086, 0x369db210e403a01b00d00668324110087, 0x548244112087, 0x648244112087, 0x6482a4112087, 0x6401a00b00500244118087, 0x4f824411e087, 0x6401a00b00500244118088, 0x3200d0058024411c088, 0x6a41a00b004f8248122088, 0x6401a00cd0580280122088, 0x12c06a01d00b805802a414c088, 0x7201d00d8068032418c088, 0x6482a4122089, 0xcbb652412408a, 0x4420ea05d02b815808a, 0x11e08b, 0x34d808b, 0x2b412208d, 0x33412208d, 0x8801dc0be05802bc14c08e, 0x8901dc0be05802bc14c08e, 0x8a41dc0be05802bc14c08e, 0x8b01dc0be05802bc14c08e, 0x57827c12208f, 0x28413e091, 0x7882c4152091, 0x7882c415a091, 0x7882c415e091, 0x788344192091, 0x78834419a091, 0x12a093, 0x12e093, 0x136093, 0x166093, 0x1aa093, 0x1b6093, 0xdd56d3c1d4093, 0x6c8b58e093, 0x3640093, 0x8b41e80dc06c0354188094, 0x8a01f40be05e02ec16409a, 0x2ec13e09b, 0x49e09e, 0x1ba0a1, 0x3dc1ce0a7, 0x4b20a8, 0x7882c415a0a9, 0x7c82e416a0a9, 0x7c83c41d20a9, 0x684815c0ac, 0x3d80fc07683901980ac, 0x15e0ad, 0x7c01e20ee07603a01a00b0, 0x8083c41a20b1, 0x4ca0b4, 0x2f41760b5, 0x4ce0b6, 0x7c83dc1ce0b7, 0x8083e41ee0b9, 0x3f40fe07e03ec1b40ba, 0x34240bb, 0x4e20c0, 0x8083e41e20c1, 0x7201d00d8068032418c0c4, 0x6a83341920c5, 0x3dc1ce0c7, 0x1560aa8520270133096049c0cc, 0x3741aa0cd, 0x7883b41ca0cd, 0x7781fc0e006f83681ac0ce, 0x7c83dc1ce0d7, 0x8083e41ee0d9, 0x5541fa07f03f01f60da, 0x5220e0, 0x8083e41e20e1, 0x22507903a81cc0e4, 0x22907903a81cc0e4, 0xda76c841cc0e4, 0xdbd6c841d40e4, 0x1ce0e5, 0x7c83c41d20e7, 0x3dc1de0e7, 0x7f83e41ee0e7, 0x6eab6a20e7, 0x8083f41f20f1, 0x8083fc1f20f1, 0xdd56df758e0f2, 0x1ee0f3, 0x8083e41ee0f5, 0x5560fa, 0x1bd6dd48aac1fc0fc, 0xdd58aac1fc0fc, 0x55a0fc, 0xab0520266132096049c0fe, 0x40a10f, 0x422111, 0x408119, 0x41a119, 0x42a119, 0x40a127, 0x41a129, 0x40a133, 0x412135, 0x40a137, 0x37ae137, 0x408141, 0x410141, 0x418141, 0x420141, 0x428141, 0x432141, 0x37ae141, 0x40a15f, 0x42a161, 0x41217d, 0x37ae17d, 0x40a17f, 0x448191, 0x462191, 0x450197, 0x45019f, 0x4581a9, 0x4621a9, 0x4621b5, 0x4381c9, 0x4401c9, 0x44a1c9, 0x45a1c9, 0x4601c9, 0x4481cd, 0x4501df, 0x4421ed, 0x4481f1, 0x4581f1, 0x4481fb, 0x4601fb, 0x13809984c824e, 0x9c04c8259, 0x556259, 0x1560aa84e0264, 0x3371977, 0x33cd9b9, 0x34d99e7, 0x347da13, 0x3481a15, 0x34d9a41, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3641ac7, 0x3645ac9, 0x3611af3, 0x3755b23, 0x3751b7d, 0x3755b7f, 0x37adbab, 0x5042020fc07883a81c80e004981e00d8035, 0x1f20f106582d4152091, 0x4480fe07b83c41d80e806802a4122087, 0x34d80eb, 0x5041f80f204001ac0b803c, 0x3e00f107583a01a00b0, 0x3f81ee0f1074033c1940b805a82a4122087, 0x34da141054824411206101c0080032014, 0x5042020f907b83c41b00cc05a82a4122035, 0x1b2207003601a00c005a8244118021, 0xd6305042020f907b83c41b00b5054824410e035, 0x8142c00fe07002000fe07d03b01c80c2041010007c032012, 0x35e80d606a01840b2019, 0x1ac610488142c011807f03f01e20e8070033415209a04b024410007f03e81d80e406102080d4040019, 0x5042020fe07e03dc1e20e8070036019a0ca06002e016a0a904881e006a018, 0xd916b1c39817c0b003f01c00dc068033419408c04001fc0fa05e01e00d4040019, 0xcf385041fc0fc07903a01c00d806803341940c005c02d41600a9048820006a019, 0x44a0f707503a01700b505802a4110028, 0x44a14108083e41ee0f106c02d415209103e8184082035]
def ts : List Step := [⟨0x11285042020f907b83c41b00b505482440f8035,18,0x5d80b7018003e806800e402cc05ec0b400b6017003280628128025605b40b80143⟩, ⟨0x11285042020f907b83c41b00b505482440c2035,53,0x4c0040012404b000800be035006a80b40000034009500f902d405a00b300900122023c0ba8183014a04d409f816702d205ac0bd00e602da05c00a1803f02c005840c0817f018a03c40bc812b025004a408f0112019c05c808180ed0208054803d0184⟩, ⟨0x89428210107c83dc1e20d805a82a4122035,12,0x1c803400b3017b02d0029c0530185023c05b40b80143⟩, ⟨0x5042020f907b83c41b00b505482440c0035,29,0xe401a405980bd81680070029c053016d02e0050c01c816002c206040bf80c501e205e409581280252047808900ce02e4040c0768104⟩, ⟨0x6b1828210107c83dc1e20d805a82a4122035,47,0x5f806600bb017802dc06000fa01e603d007080d2012202e4072016602f605a0062013d027c04d409f8145028205e8073016d02e0050c0b00161030205fc06280f102f204ac0940129023c04480670172020603b40820187⟩, ⟨0xc805041a00c005802a412208b03080d4040019,13,0x1780094036c04780e401c6059c0b4816b02da05c00a1803f⟩, ⟨0x28210107c83dc1e20d805a82a4122035,54,0xc00054019801e805e00bb024403fc08c001001b005cc00080d2031200e006100f902d406200c3817602b005540a48186007205800b0818102fe05e807880e602f205b40a2814602e0050409f0143018a041001a00ed020605c80670112023c04a4094012b⟩, ⟨0x35900ce04f01fc0c205f,7,0x5880b0816600a2027002a009d⟩, ⟨0x6df364217c07e03a81c808003e81b00b8035,6,0x5600b400f60214043007a⟩, ⟨0xd3668fc1fc0fc079039018009304001c80c203f01c00dc06a02e,23,0x1b80c6006b015802940a3808001f002f406480cc00fc016003f816402ca01e402d00910178048807d0174⟩, ⟨0x1a6cd0983f81f80f907b83901800b504982000e406101f80e006a02e,25,0xfc02160200041011c019a04bc07c015a0242048008f810d00f806340b18165012205d0095808e01ee03d007a80fa⟩, ⟨0x1baa07503981c8093,3,0x48407c00fa⟩, ⟨0x69b028210107c83dc1e20b501a8064012005,10,0xc5003000cc001c004011b01c805800b08162⟩, ⟨0x3755b21d3603c81cc0e4,10,0x5500b1016002f405a0121016a05bc0ba00b9⟩, ⟨0x8b41e80d806a8334192094,3,0x3ec08a0117⟩, ⟨0x34d822d08803c41d00d8064831814c0960490220040008,18,0xe000c006003c004f002f01be0068001000001a400e001c816002c205880720153⟩, ⟨0x1a6c11685041e20e806c032418c0a604901980b204101a8080032017,33,0x920152001001300170062005000600660060035c06b01930050011c05c80d2007000e4009000001c805800b08162009404f409d013e027004fc0998140⟩, ⟨0x34d81c807883a01b00c90630064012005,9,0xf00060037c003802a01c805800b08162⟩, ⟨0x69b016c036,6,0x400084022001f403e0165⟩, ⟨0x11906002000d404101b80c003200a,9,0x2d00da015c02b0048009604d00a08136⟩, ⟨0x69b02320f107403601920c606002e014c08001d00dc03200a,20,0x2a6053406f80de01c003c00330067006000b00158073032e04d007200b902c005840b10091⟩, ⟨0x69b01e20e806c032418c0b80530064012005,14,0x31814e01da05500180066032a001c004002a01c805800b08162⟩, ⟨0x7241f80f107703a01c80d00580280122088,11,0x41807280dd021003680ab8151029405500ac8153⟩, ⟨0x34d822107882e8162091,5,0xe201dc03bc0720174⟩, ⟨0xd36684839210107e03c41dc0e807203801920c0053028013e09103c00e006a020,24,0x1d603a8047006f00b201540b880d101ac02e80cd0108033605640a9815402a203900ba00ce022001e404880f0⟩, ⟨0x30010006a022010407803a01c00a404802000a0030010005,6,0x2b002c027e000c002800a⟩, ⟨0x1a6cd0909982020fe07e03c81e20ee07403901c00d806483181800a603c00e004001e00a0040010005,46,0x9701430178015405f806f018c041c04d006c001c00340ce812201f4005007080660202034804a80e001ac044c06f819c01e0004001800e4017205d00b000ce023a04c0042005102c2058803c807802b801480888091⟩, ⟨0x34d9a120a084041f80f107403901c00d806483181800b805b02980f00760330064022005,59,0x40803180d7029c033c033015402a205c401181130126024804a80050152016c03a810500b801c0039002e001e027800d801d026604e001581320276050009f813d01c802e40b10174021401e403c015c00a4010c00f0199002206600050084019c012c024019602180444048800c⟩, ⟨0x34d9a1208083f81f80f707883b81d00e407003601920c606002e016c0a603c0198032005,28,0xd8041c019006f00ac01540cf819e00f201e00ae0052008600780cc81980022002809580c4021803380888048009606580488084⟩, ⟨0xd3668484cc14008083f01e20ee07403901c00d806483181800a603c00f006e019,29,0xdf0338038007600f000cc00c003c006800640570036005100a4041c029806f00ac016402a80e402c005840b100ce022201200258091⟩, ⟨0x34d827007f03f01e80ba05c024c08203d,12,0x29e056c03b010f00ee04b403c808a011603dc07900f5⟩, ⟨0x1a6cd0904041f20f7078839c192019,81,0x27004000c00be818a0144019c08080a40134021c04d807b02e200fc085007800a4057c0be00a5025c033005d80bc0158029806000f802da051409a814602e0050409f813e027a050c0d081a2024403e807b00f700000680062812b018803900ba003902c005840b100b202460490080012502340454093010c019c0438096011b0222047408f0130025001200258196021a02440890110⟩, ⟨0x34d814108083f81f80f207883901c00c804981e007803801b80d4040019,39,0xd8022003e007402900260087014a033004b8093015e02ec05e0168015804880b880a6018003e407c00fa02e800e40b0016102c4033809e8142028c04f809a813f02da05c00a1803f⟩, ⟨0x1a6c0a084041f20f707881b40ca03c01b80d4032005,30,0x128066031400c00060045000800780c8003b0078024c05680af01c805800b08162023601200258091022404e809f0135027004fc01f8016⟩, ⟨0xdbd6c275380e006401a80b2019,4,0x9802a004c00b7⟩, ⟨0x1a6c0a084041f20f7078839c19007403900f006a019,53,0x9f006e021804400cc017602f00d3016c01400118010001e032000f001c811a019c04e80a3013e026a04fc0b4816b02da05c00a1803f002c069405480b2017204f400001a400960120048811202500478093012302560314072016002c205880cb010d⟩, ⟨0xdbd05041c00d606401a80700370100064028005,14,0xb601a6014000800108009013004d409f816902d605b40b80143⟩, ⟨0xd3605042020f907b83c41ce0c803900f006a019,30,0x3d80bb034e02a4059013d02e0050c0d40000034804a0093012302560314072016002c2058801f804b00900244089011e032c043408d00b9⟩, ⟨0x69b028210107c83dc1e20e706400f006a019,62,0x27008c011a0130066002d004400800b70097002a064005a0168007600f405580c1018601d405f80be0160028c05081a9001400000d2003f018a04ac06200e4017205d00b0016102c402c8091811a024c033808f01280090012c0cb010d012204480a40144027a04e809f0135027e049c0b80143⟩, ⟨0x2ac14809c040a0fe05b01d808203a01b80d0032012,12,0x84010c02980520262057401a80780218012c09d8139⟩, ⟨0x1a6cd0905042020f907b83c41ce019,21,0x1aa00f206ac09e80c4007205800b08162024c065808681110122044808e811e026004a004201a3⟩, ⟨0x34d9a120a003dc1dc0e806b03001700b60530200078019,42,0x2780f401a6033c06a81820298052c07380e801d203ac076006600600428034003202b801b00288052020e01cc029808e00de015802c805501c805d00b0016102c40430088804d0090012c0cb0091⟩, ⟨0xd3668482020f907b83c41ce019,66,0x5d813c01300104004805e003e015c021805302d201bc029016b020e04d009880bf02da000003601ab00f0057806300cb034401b403c808a011201000d681ac0346021008800c502560310072003902c005840b101240200049408d012602180338087012c0222047408f013002500134024004b032c04340488112⟩, ⟨0x3c41920b5054829814009f0490244110028,2,0x780061⟩, ⟨0x69b347e2900a004041fc0fc07b83c41800b605301e0068019,61,0x1af01f4026005b80bb027803b0014802a008200c0033003a003e01780198069026801ac0d5808002d201b40448081008005ac02b805902da02fc0218053025e031802900fe02be04c40ae807700f004ac06200e4017205900b2803902c005840b1010c019c0444098004d0090012c0cb0091⟩, ⟨0xd360ab04e026607f03dc1e20e807003581940be05d82e01600a6049024405001e,33,0xc7018c04b408c811600a003c40ab014c01b8018003200d502ee03640690038025603900ba003902c0047407e810a02b80148033806601d801440b08162⟩, ⟨0xd3605002020f907b83c41ce019,54,0xc700a6018006c4032806600600428034003202da057003580cd00a40200039807f00a601f8047005600b2015403c81b0018a03900b2016502c005840b101230248040008d0126021803380870111023a047809801280090012c0cb010d012204480b181ae⟩, ⟨0x34d827013305042020fe07e03dc1e20e807203801ac09303c0104070019,59,0x80013817d006002880bf00670202029004c809a010e026c03d8171007e01e0029015f02f80294044812e019802ec05e00ac0244029806000f901f003e807b00f301e803dc09580c401c805d001c816002c20588067011d0260012009e8146027c04d409f8145028205b40b80143⟩, ⟨0x1a6c08083e41ee0f107382a4052019,56,0x4600b80078092003600140058031001802a4018001700280628021810a00f000780ae800800d402e4059011b009004c809e813a027c04d409c013f026605000088000036606c80258196012204440890128023c043008681260234049009180c501c805800b08162⟩, ⟨0x1a6c08083e41ee0f107382a4032011,59,0x640a8002f01be006c084807300c405340ca00d7035401e4085007802b80148021804700400078003800c0164040008a811b009004d409f813302800008008800001a400e00d981b2009606580488111022404a008f010c021a049808d01240246031401c816002c2058807201b4⟩, ⟨0x1a6c08083e41ee0f107382a403c019,40,0x35401e4078007801b80570028805201bc03b406a8030036a034801c01b30364012c0cb009102220448094011e02180434093011a0246031401c816002c205880720067036804000870124⟩, ⟨0xd3604041f20f7078839c152019,51,0x6a803c81ab00e2066400c001f0082010c02981b60368031001c80b202000454087011b023a04c00268048027604dc09e8135027e00080088000036606c80258196012204440890128023c043008681260234049009180c501c805800b08162⟩, ⟨0x128054010407003701780a4048008,3,0x9002e8069⟩, ⟨0x10284d02500a8035019408203801b80d40520260120050014008,7,0x1d001d802c015c00900128079⟩, ⟨0x69b02020f907b83c41ce019,67,0x20c04d002c001c00180640004015c01ec04a003b008a06e405980a9002e005003c807802b801480b6004301400078009800800cc04040db8011001400000d98138026a04e809f813e027a050c0d9004b0090031409580e4017205d00b0016102c402c80918124023404980860196021a04440488112023a04780980128⟩]
def os : List (Nat × Nat) := [(388,0x11285042020f907b83c41b00b505482440f8035), (389,0x11285042020f907b83c41b00b505482440c2035), (390,0x89428210107c83dc1e20d805a82a4122035), (391,0x5042020f907b83c41b00b505482440c0035), (392,0x6b1828210107c83dc1e20d805a82a4122035), (393,0xc805041a00c005802a412208b03080d4040019), (394,0x28210107c83dc1e20d805a82a4122035), (395,0x35900ce04f01fc0c205f), (396,0x6df364217c07e03a81c808003e81b00b8035), (397,0xd3668fc1fc0fc079039018009304001c80c203f01c00dc06a02e), (398,0x1a6cd0983f81f80f907b83901800b504982000e406101f80e006a02e), (399,0x1baa07503981c8093), (400,0x69b028210107c83dc1e20b501a8064012005), (401,0x3755b21d3603c81cc0e4), (402,0x8b41e80d806a8334192094), (403,0x34d822d08803c41d00d8064831814c0960490220040008), (404,0x1a6c11685041e20e806c032418c0a604901980b204101a8080032017), (405,0x34d81c807883a01b00c90630064012005), (406,0x69b016c036), (407,0x11906002000d404101b80c003200a), (408,0x69b02320f107403601920c606002e014c08001d00dc03200a), (409,0x69b01e20e806c032418c0b80530064012005), (410,0x7241f80f107703a01c80d00580280122088), (411,0x34d822107882e8162091), (412,0xd36684839210107e03c41dc0e807203801920c0053028013e09103c00e006a020), (413,0x30010006a022010407803a01c00a404802000a0030010005), (414,0x1a6cd0909982020fe07e03c81e20ee07403901c00d806483181800a603c00e004001e00a0040010005), (415,0x34d9a120a084041f80f107403901c00d806483181800b805b02980f00760330064022005), (416,0x34d9a1208083f81f80f707883b81d00e407003601920c606002e016c0a603c0198032005), (417,0xd3668484cc14008083f01e20ee07403901c00d806483181800a603c00f006e019), (418,0x34d827007f03f01e80ba05c024c08203d), (419,0x1a6cd0904041f20f7078839c192019), (420,0x34d814108083f81f80f207883901c00c804981e007803801b80d4040019), (421,0x1a6c0a084041f20f707881b40ca03c01b80d4032005), (422,0xdbd6c275380e006401a80b2019), (423,0x1a6c0a084041f20f7078839c19007403900f006a019), (424,0xdbd05041c00d606401a80700370100064028005), (425,0xd3605042020f907b83c41ce0c803900f006a019), (426,0x69b028210107c83dc1e20e706400f006a019), (427,0x2ac14809c040a0fe05b01d808203a01b80d0032012), (428,0x1a6cd0905042020f907b83c41ce019), (429,0x34d9a120a003dc1dc0e806b03001700b60530200078019), (430,0xd3668482020f907b83c41ce019), (431,0x3c41920b5054829814009f0490244110028), (432,0x69b347e2900a004041fc0fc07b83c41800b605301e0068019), (433,0xd360ab04e026607f03dc1e20e807003581940be05d82e01600a6049024405001e), (434,0xd3605002020f907b83c41ce019), (435,0x34d827013305042020fe07e03dc1e20e807203801ac09303c0104070019), (436,0x1a6c08083e41ee0f107382a4052019), (437,0x1a6c08083e41ee0f107382a4032011), (438,0x1a6c08083e41ee0f107382a403c019), (439,0xd3604041f20f7078839c152019), (440,0x128054010407003701780a4048008), (441,0x10284d02500a8035019408203801b80d40520260120050014008), (442,0x69b02020f907b83c41ce019)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 388 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x15e0ad855a2ac1538a7c5362901478a2450a28113789b44d625f12488ec3621a80cf066c3001780b5054029c14c0a5852428814109a04c024a12109003a81cc0df054828c14009e043820810007003601980c8062030017c0aa054028011406002f01700a8052028 else (if page<2 then 0x31f18ecc6462f30297e4bee5e12ef9744b745ad2d515ccac45602ac9514a7c53429014449a44d026713349904c526192fc9664ab25411f88ea46b22e90b47e43f01f48fa07ca3cd1d88e7c73c3981c98df86a43491a10d006723351820c005e62e81720b645ae2ca else 0x4e3a7153869c24dfa68932a9924c3a6193089834bfa59d2ca9554aa254529e94a4a1a50527491c48c240d17a8ad4562289106877436213d0568203ff1fa8fd07823c09dfceb875b3ad1d64e187063791b98da46c83621ae8d706b23581ab0d5269f34c1a30d16688)) else (if page<5 then (if page<4 then 0x66eb2cd938c8e60eb04d820c0c605302180ec05601b0097dcbea5f1af857bcbd45ccae35718b8b5c52dd96e8b585a5ad0d682b195852c115dcaeb5752b9553ca9a54a2a3d51ca8b53e29d14e6a70537a99d49aa4c511a889406a024fba7c53d69e04e727353929c8 else 0x7d7beb9f5afa07cd3e51f1af827bd3da9ed0f667ae3d4de98f4a7a4bd21e8cf4079dbce1e6cf3578abc51e24f0e7823c0de04eff77f3bd1de6ed676abb1dd1ee8c7443a09ca6e2a7103869c2adf46f13785b92dbe6d736a5b22d826aa3545a92d48698b49da4ad1b) else (if page<6 then 0x95b4ad25652b19584aae55329f94b4a4e52328a941c9e24d516b8b545a62c915f8ae456a2b11578ab45522a51508a7c52e28f145896c4a624b11a883c4121dd0ec86fc33e16d0ad85642aa1530a8841c1c60e105d828c13609502f81740a5fe4fe87d9bec9f62fb0 else 0x95f4aee5732b7))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 4460 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 4460 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 4460 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 4460 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4460 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 49, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4460 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 369) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4460 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4460) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.u13Bank8867) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg369 : ∀ k : Fin 2, 4675 ≤ seedRef (369+k.val) ∧ seedRef (369+k.val) < 4736 ∧ seedMask (369+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (369+k.val)-4675) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 369 ≤ i) (hi : i < 371) : 4675 ≤ seedRef (i) ∧ seedRef (i) < 4736 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (i)-4675) := by
  have h := origin4Pg369 ⟨i-369,by omega⟩
  rw [show 369+(i-369)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4675 ≤ i) (hi : i < 4736) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) (i-4675) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 4675+(i-4675)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt4 (i-4675) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg371 : ∀ k : Fin 17, 4736 ≤ seedRef (371+k.val) ∧ seedRef (371+k.val) < 4799 ∧ seedMask (371+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (371+k.val)-4736) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 371 ≤ i) (hi : i < 388) : 4736 ≤ seedRef (i) ∧ seedRef (i) < 4799 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (i)-4736) := by
  have h := origin5Pg371 ⟨i-371,by omega⟩
  rw [show 371+(i-371)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 4736 ≤ i) (hi : i < 4799) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State5) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (i-4736) := by
  simpa only [show 4736+(i-4736)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt5 (i-4736) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<4799, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State5) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs369 : i < 369
  · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
    have v := h (seedRef i) (by omega)
    rw [origin0Lift (seedRef i) lo hi, ← eq] at v
    unfold seedMask at v
    rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
    exact v
  · by_cases hs371 : i < 371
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 55 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh6) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 55, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh6]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State6]
  by_cases h : i<4799
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-4799 < 55 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-4799) hj
    change Sat f (wantedMask (i-4799))
    rw [q]
    exact outGood f good _ hj
