import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x6f5c08802400a0030010006, 0xdeb815409202400c8030010006, 0x1bd7d63679846010007e83c41aa0bc05a82b409202400c8030010006, 0x6f5c0d20650148050018006, 0x9401a006, 0xb401a006, 0x11401a006, 0x13401a006, 0xe806402a006, 0x1a806402a006, 0x1b0a08c036419209901c007c032006, 0x1a9a09a02d00e803c01c00b4032006, 0x6f5c1c00ac054028810007d03081740b005001800b4040006, 0x1680a404a006, 0x1a80a404a006, 0x3280a404a006, 0x11404a006, 0x96025003801680a404c006, 0xf807303041780b805b829814009f044021c080006, 0x2a812408a006, 0x29006802c0134092006, 0x1b6603501980c8007, 0x10e007, 0x6f5c0a00300100038018008, 0xdeb84040e20610100038018008, 0x6f5c1c008003081600a0030010007c018008, 0x6f5c0c204f0178080018008, 0x6f5c0e204f0178080018008, 0xdebe84811e0870280080018008, 0x6f5f3cc0e004001840b005002680c0018008, 0x6f5f3cc0c005682000a004101c00b4040008, 0x52009, 0x4b015806c01680a804800c, 0x11a00d, 0xfc03e00f, 0x13c03e00f, 0x1780ac04e00f, 0x1f80bc04e00f, 0x1b0a07f83c41de00f, 0x46013007903080a4032014, 0xd4d04d016807402080b4052014, 0x4c80e4032015, 0x6a682800c004001f403a019, 0xdebec281920c704380f803e019, 0x2300d904b80e0040019, 0x9402a00f204901800a4048019, 0x1a9a094030417e0a804f821c048019, 0x4a015006801a80b4052019, 0x1c80d4052019, 0x94030415008603400d4052019, 0x1c80dc052019, 0x4a015006803380dc052019, 0x3c80e4052019, 0x5e0100079034015c06e019, 0xcf30104072019, 0x25c0700164072019, 0x308164092019, 0xb0038010007f030815c0a0019, 0xb0038010007903081700a0019, 0x3535a120a002c4100019, 0x6a6803c01c, 0x679813801c, 0x2080f405a01d, 0x17407a01d, 0x1f80f806701f80d805c01e, 0xcf3028813c01e, 0x30817c09e01f, 0x1bd705682a00d005001c00b4052020, 0x6a682800c004000f0070020, 0x50018008002080f8070020, 0xb0038010006102e01600a0020, 0xb0038010006102f01600a0020, 0xb0038010006102f01700a0020, 0x6a680c2021, 0x4a015006801800a404c024, 0x33cc12805401a0070024, 0x3280b4052025, 0x1a9a04c821c05a025, 0x14a025, 0x4a015006801c00c0052026, 0x35340c105f819c052027, 0x14e027, 0x6798170028, 0x35341c009404001820b8054021c058029, 0x9402a00d003801800bc05a029, 0x4a015006502480e005a029, 0x960062029, 0x6f5f5340c0040010406a029, 0xa802500a803400f4070029, 0x6f5f3cc0a80338124070029, 0x29007102c0124088029, 0x14809402a00d006702c0140092029, 0x34819c092029, 0x3881a40ca029, 0x3881a40ce029, 0x12805382940d0029, 0x36160fe07e01c40d2029, 0x28c0d2029, 0x15602b, 0x3b01a00bc05802b41480a0047023011002c, 0xd4d09904420fc07303901780b805a829014402c, 0xd4d09904420fe07e03981780b805a829014402c, 0x14602c, 0x6a6815802c, 0x6a684620e6072030416a02c, 0x4ba02c, 0x67982500a8051019c07002d, 0x67982500a8051819c07002d, 0xd85e7981cc0e402080fc07a02d, 0x35359e607882e016e0ad051826406802e, 0x35341ae07582f810e02e, 0x684835c0be055029811c02e, 0x6b81dc0be057829811c02e, 0x684815c02e, 0x37279e60a003f81f80c0040010407002f, 0xa8415e02f, 0x6a681fa0f905c028c080034, 0x353425d11088743e010007883a01a00bc05c02880e0034, 0x4420f805e02e016a0b0056828c130034, 0x1a3e0da02f01700b20520274132034, 0x6a6b3cc25808003041700b7056828c132034, 0x6a68168034, 0x4ca034, 0x6a6816c036, 0xd85e7981cc0e402080fc07a037, 0x6f5f3cc0a80388160092038, 0x6c2b3cc11807c83640a8038, 0x33cc12805b02a0146038, 0x17a03d, 0x1fc0be03f, 0x17e03f, 0x1b930e003c41820bc05c02800f0040, 0x19e608003e01b00c105c02dc16a0a6050026410e040, 0x33cc1c008003041700b705a8280132040, 0x4602210f803e41e20e806c03401820b805a8288140040, 0xe004001f20c105a82b4140040, 0x7001820be05e02e0140040, 0x6a6838010005e02e0140040, 0x7002000c105f02e0140040, 0x1fe0f906082dc146040, 0x6a68180040, 0x4081c40c2041, 0x4081f40c2041, 0x4081fc0c2041, 0x4302040c2041, 0x7982040c2041, 0x960182041, 0x3e41e6041, 0x29006802c0140092044, 0x18a045, 0xd6307201d00d8044021c09c048, 0x6a68190048, 0x1840a2049, 0x192049, 0x358c0e806c03241600a004e821c09c04c, 0xa804c825812402b809c04c, 0x11683b01c80d006683201600ad050022010e04c, 0x8a41d80dc067033418804c, 0x6b1819804c, 0x1840a204d, 0x6b1839c0ee065032410e04e, 0x6c2819c04e, 0x1840a204f, 0x1b0acf305801b20c904c82000c2050, 0x1c40c2051, 0x1ac806603200c2051, 0x1b0a07c83240c2051, 0xa84102051, 0x1a2051, 0x6c281a8054, 0x6c281ac056, 0x1b2059, 0x1ba05d, 0x36159e6047821c0c205f, 0x1be05f, 0x3534060, 0xdeb87241c00d0051028011c061, 0x6f5c4620e0068028011c061, 0x1b0a07c8324150061, 0xd8503e4192061, 0x1f00e607201e00cc064, 0x1fc0fc07c01e00cc064, 0x1b0b07c01e00cc064, 0xeb03f01f00cc064, 0x361610107883040cc064, 0x1b0b07303900cc064, 0x1d40d2065, 0x1ca065, 0x7882040e2069, 0xa84102069, 0x1d2069, 0xf007303900e006b, 0x7882040e206d, 0x9602000f1074034019a0c1047022010e070, 0x67984ba1c108003c41d00d0060822010e070, 0x4421f00db04001f80f106803041700b7053028812c070, 0x3e010007883ac1a0070, 0x7c02000f107703b01d0070, 0x6d9c1e0070, 0x542070, 0x1b0b07c0380102071, 0x8083c41a2071, 0x8083c41d2071, 0x8083c41da071, 0x8083c41de071, 0xa801e2071, 0x1ea075, 0x1bc007e03e00f8078, 0x3cc10c078, 0x1b9308083c4182078, 0x1b0b07c03981c8078, 0x1f2079, 0x1b0b07303900fc07c, 0x6f041fc07e, 0x202081, 0x9e04e0248114086, 0x6a68144086, 0x6a681ca086, 0x3724086, 0x8a41d80d005e02c015a0a40500230110087, 0x87418c0a604b0238110087, 0x88818c0a604b0238110087, 0x25c112087, 0x264112087, 0x324112087, 0x970112087, 0x74036019e0c90580280118087, 0x27c11e087, 0x8841d80bc056829011e087, 0x33c11e087, 0x5b826412e087, 0x5b827c12e087, 0x29c12e087, 0x146087, 0x96045010006082f8170087, 0x67832418e087, 0x6b832418e087, 0x6b833c18e087, 0x8701a00b00500238118088, 0x8a41e20cd056828011c088, 0xcc03601700a004c8258128088, 0xe403541a00cd0648318132088, 0x7201d00d80680324188088, 0x11803a01c80d0066032418c088, 0x7201d00d8068032418c088, 0x353408b, 0x11483b01780b005702b414808c, 0x2b413a08d, 0x33415a08d, 0x3b80e006e835015a08d, 0x8741bc0be050027c12c08e, 0x88c1bc0be050027c12c08e, 0x8a01bc0c105b827c12c08e, 0x9242000de06082dc13e08e, 0x3534093, 0x15009903e81b407e03e01a80bc05c02d4164094, 0x5a8274132095, 0x6d81ec0be05c02dc164096, 0x492098, 0x36c0c105b828c13e099, 0x6a68142099, 0x4421f808003e41d00d805b82d4146099, 0x7c8364192099, 0x679813c09c, 0x6082f415a09d, 0x6082f416a09d, 0x6082fc16e09f, 0x6a681820a1, 0x2a011603c81e20e807303901a00a2, 0x3f81f80f207503981c80a2, 0x4420f207503981c80a2, 0x4600f207503981c80a2, 0x22107e83981c80a2, 0x22107f83981c80a2, 0x1660a3, 0x1ca0a3, 0x1d60a3, 0x1a407202b01500a5, 0x7282d415a0a5, 0x36c0f305f02e016e0a6, 0xd902fc1660a7, 0x7a01f00e907303901900a8, 0x4b20a8, 0x4ba0ac, 0x6082f416a0ad, 0x11083b01d00e506a831016a0ad, 0x11083b01d00e506a832416a0ad, 0x7883b41ca0ad, 0x6082fc16e0af, 0x7c02000f107583a01a00b0, 0xf804001e20ee07603a01a00b0, 0x23008003f81f80f207883a01a00b0, 0x1820b1, 0x1e60b3, 0xfc04001f20e806c03541700b5, 0x11804001fa0f107283701780b5, 0x7e02000f907a03a01b00b8, 0x7e02000f907b03d01d00b8, 0x8083e41e20c1, 0x8083f41e20c1, 0x8083fc1e20c1, 0x3c41a20c9, 0xdc903e41c00c9, 0x7883a41ca0c9, 0x7c83c41d20c9, 0x1d60cb, 0x3c41a20cd, 0xcf309701e20d1, 0x3fc1de0df, 0x6bd41cc0e4, 0x1d60e5, 0x1e60e5, 0x11803f81f80e5, 0xa841de0e9, 0x8083e41e20e9, 0x22807f03f01e40ea, 0x23007f03f01e40ea, 0x1da0eb, 0x1de0eb, 0x5420f0, 0x8083f41f20f1, 0x8083fc1f20f1, 0x1ea0f3, 0x1ee0f3, 0x37ae119, 0x37ae129, 0x37ae12d, 0x37ae135, 0x37ae141, 0x37ae149, 0x37ae14d, 0x37ae161, 0x37ae179, 0x462199, 0x4421a5, 0x4401af, 0x4521af, 0x4501b3, 0x4421b5, 0x4501b5, 0x43a1b7, 0x4381c1, 0x4401c1, 0x4461c1, 0x4501c1, 0x4621c1, 0x4521c9, 0x4601c9, 0x4521cf, 0x4421dd, 0x4521e9, 0x4521f1, 0x4601f1, 0x4601f5, 0x4401f9, 0x4601f9, 0x9704b0248, 0xa804b8258, 0x542265, 0x34259e7, 0x347da13, 0x3535a3f, 0x3615ac7, 0x35e9ac9, 0x35340e1, 0xdebea684440a804c821c0e205802480c005a029, 0xdebea681f80d9064826410007802800c0018008, 0x1bd7d4d030417e0b70510140018008, 0xdebea684b02480400104070029, 0xdebea681f20f0073039015006903300e005a029, 0x6f5f534248054028c070029, 0x3e01cc0e403881a40cc029, 0x3e01e00e607201a40cc029, 0x1f00e607202040c2041, 0x1b0b08083f81f00e607203040d2029, 0x23008083c41ca0c1, 0xdebea684ba0800280104070008, 0xd4d0398170018, 0xdebea681780b8051021c10004901c80c003200c, 0x6f5f5340f007302e0150039, 0x33cc25d0e084001f20f1064830410e070, 0x38210007c83c41cc0e405c01a4092029, 0x4420f906082e016e0b5056828c080034, 0xd4d08a44441b60da04a01d40e607203401700ad04381a007202d, 0xdebea681cc0e405c02a0102039, 0x37afa9a07c83c41ca0b80540204072019, 0x353422911085301f00f1072832416a0b0056828011c081]
def ts : List Step := [⟨0xdebea6845222107c03c41ca0c105b82d415a0a804081c40b0029,42,0x380073027203d808e805101f002a4025016f013c004c0080006012a05a800a005a019a032005e016c003e05140a480560234044c00b01500130025c0c100e4023e036408b011c021604900a500af⟩, ⟨0x1bd7cf308c03e010007c03c41ca0bc05a82b40f0070034812405202400c803c018006,13,0x2027002a40b50026016c031402e00be0176047c000801f⟩, ⟨0x37afa9a07c03c41ca0b805b82d415a0a804081e0080019,57,0xde018603bc0990002013c02a40b50051016c012800a005b0308005c0008005001a01a40b280c7030600e004c0097030405500af80e402b205540ac01560112045808e011f009202bc00f81450292052802b011a00a4059c0b401690248042c04600d60176044c00b00d9⟩, ⟨0x6f5f5340e605c02a0102039,47,0x1bc012006202a0014401000ea009403000b7801c002e029c05e80c7000a00340b28067023606140c0801601b2044c0c000d6009202bc00f8145028c015808d0034011800d803d803200f200c00bc805202ce05a00b4817b⟩, ⟨0x23008003f81f80f907883241700b0,7,0x4a40a18142024604c00968163⟩, ⟨0x6f5f5340f907883981c80b80568200072030,33,0x94013000180be817a0070025c0c3801601b00440088817e02b20558043811c015e052403d803200f200c00290124021604a8046003602f2059c0b40169⟩, ⟨0x4602210f803e41e20d006483041700b705a8280132040,6,0x828086020c04c00950163⟩, ⟨0xdebea681f20e607202e0150039,43,0x4f004580740228034006c016d012e06240af815702b205600ab0085018e040801b813302ca0590033811b031004a80b60056023400d003d803200f200c0029010b011800d80bc816702d005a40bd8186⟩, ⟨0x1f00e607201c40d2029,2,0xb9805e⟩, ⟨0x6f5f58da9a0e083981c80d006482e015a0a203881a007202d,32,0x3602800370131027c05bc0bf80050092007c0a2808c006c01ec019017900a4059c0b4016902ae05480ab015002b805600aa0155014802bc00b00d8⟩, ⟨0x6f5f53425808003e01cc0e406803241700ad05102000e2039,35,0x28c042010200be059003280690318044008880d8028a052c03d803200f405a8069003402ac0224085811c011800d803c803002f20290057818b00a4059c0b40169⟩, ⟨0x6a684b022108003e01820b805b82b4146034,8,0xec01e00b3816802d2049008e0079⟩, ⟨0x1bd7d4d09602000f807883981c80c905c02b4100039,33,0xbe02fe01d403481650188031c0c680d8031c05500af815202ae05540ac01560112051403d803202160470046003600f200c00bc805202ce05a00b4812d⟩, ⟨0x37afb0ad4d09601d00e607203401920c105f82dc16a0870400140032008,21,0xa3020403d00ad8164005601a00348041000a04280b7808202ce05a00b480af029603a400b00e0⟩, ⟨0x1bd7d4d09601f00f107303901700ad04001c4090039,54,0x4b0042014601040238102002400dc0b2005f00d20568032818c02b005580440190031603280520049015e05b000f8145029601ec019007a021605a8069011c00f200c0096812c025603a400b00e001b403440c7803400a4023001b017902ce05a00b48097⟩, ⟨0x37afb0ad4d0a804c825807e03e01e20c906082fc1700b705a82b410e019,46,0x8c00ff01b8054c0a880f102c2040007300ee01de02c0058810201ca00ac07b809b0142027802081070144027c085012002de0208057816c003e01480b3816802d20490085816a023804b407480e0000a01a40b28016⟩, ⟨0x36c0f305f02e016e087,5,0xe80202045c0928143⟩, ⟨0xdebea684b00f807883981c80b80568200090039,47,0x68050006e026204f8086819302a805700a8015502b002200c9000500d205940638191002c03a406d00d1025604b00c78097009202bc00f807b006401e8085816a01a400d008e008c006c01e4018017900a4059c0b40169⟩, ⟨0x1bd7d4d04001cc0e405c02b4150039,50,0x6080e10266016804f0069000c001c00280ad02f4005808c80d802bc06380ac01560112052402b007b0064042c0b500d200680470046003600f200c0029016702d005a404c8047007005e4024814b013006500c5018602f60468057816c⟩, ⟨0xdebea681cc0e405c02b4150039,32,0x18e059402d0069000c00140bd001601d2036806881950070065008e00af0292015808d0034011800d803c803002f201480b3816802d205ec0c3018a⟩, ⟨0x353412808003e01b00b805b82d415009904381a008002d,12,0xa20128042004d00ac0468029016702d005a4085808c⟩, ⟨0x35341b60da03041700b7052026410c034,10,0x3b810901ae040c08900d801ea03f80b48079⟩, ⟨0xdebea682000e607202e0150039,48,0x2dc025c0028110032e05b400b00e9033004540aa0152029c055c0aa8156010a007c0a28056006801ec01900790060042c0460036030c019c01b816c02f204080b200a4015e062c06381650236065808d018a00a4059c0b40169⟩, ⟨0x6f5f5340e607202e0150039,71,0x2a807680dd0072027407e00fb01aa025404f004100a2033c000001d003205bc025000c000a013407300e1015a005807480da01960344095812c033202b00570046008e062c0520029018e040801b816502c8019c08d819602d403480c50049015e05b000f81450296015808d003400f600c8029010b011800d80bc816702d005a40bd8186⟩, ⟨0xdebea6846022911088742000f107283241820b705a82b40a0008,30,0x9a013801f4039c093810702de03e407b802101b6048808f00e0025e04b40b3816802d205b0092010b02260574072011f01b2047008b015f⟩, ⟨0xdebea682000f107282e015a08003880e4060019,30,0x3017a00b400e004b819b014802bc00f814900f600c8089801601b205580ac015502b20224085811c011800d803c803000a4059c0b40169⟩, ⟨0x6f5f53425808003c41ca0b80568200072019,29,0x75025e04b404b817a000a01a40b280c70338057c0aa815802ac022402b010b0226005806c811c011800d803c803000a4059c0b40169⟩, ⟨0x37afa9a12c03c41ca0b80568200072019,29,0xf7020e03d80850120011004ec0ac812b025805dc0ce81160238047c03d803200f200c002901240216023001b016702d005a409b0137⟩, ⟨0x37afa9a07302e0150039,41,0xfd02ee010405700b10032011c00e00a4018e001401b813302ca0590033811b033c005806c8113033406180bd810b00f602300190036009202bc0b6001f02f2052c02b011a00a4059c0b40169⟩, ⟨0x37afa9a08003981c80b805682a0102041,46,0x4802800f20338093012802c402a403f010e017c000405b8043000a003402a8059013001a404b81650166031c06a001601d20234047008f012205d40480049015e007c029016702d005a40bc81450288051c08d019f⟩, ⟨0x46010007903c41d00e607203401600a2,3,0x4840878160⟩, ⟨0xdebea682000f907903c41cc0e406803241700b50580288132096,17,0x1070200038c07800b1029a0684083013002ce05a00b480af02d8041006f80d8⟩, ⟨0x6f5f5340a80388124070019,6,0x3e803802ce05a00b480af⟩, ⟨0x37afa9a08003e41e20e607203401920b805a82c01500a204c810407e03d,11,0x1ec073007c034402c8049816702d005a405780d8⟩, ⟨0x37afa9a08003981c80c005c02b4150071,53,0x400066020405a0048007400fc015003c004a008800b8004001e013c025818b0348025c0d18133002c04fc06c016500cc05e000f00a402d8007c0a2814b00ac00ec0bc8044008a052002480af020405c008d019f00f2015c0d0008c00a4059c0b40169⟩, ⟨0x1bd7d4d04001cc0e406002e015a0a8,42,0x500160134025c0b5003c007a03600510098013e01b001f0061017c05e0034805802ca031c0d2810402040114022003b02e006800460049015e007c029016702d005a40bc81450288052008d019f⟩, ⟨0x1bd7d4d03c01cc0e40540288070029,15,0x5c40ba004b001a01a80348165027e059c0b40169028a046800b00d8⟩, ⟨0x1a9a09a04001f20f107303901920c105c02b415008703801a40cc038,23,0x2c04000ba010e020c05c817c025c02c80b3816802d202bc0b601790216024800b00d300d20594063811a⟩, ⟨0x6a6838012808003041700ad054021c048019,11,0x41c084002e011202280b3816802d2042c049011a⟩, ⟨0x33cc25d0e084001e20e8064830410e070,3,0x308070012d⟩, ⟨0xdebec2f5340e607202b41500a203880e005a029,11,0x17405c804300d4059c0b401690092051405200af⟩, ⟨0x6f5f53410007c83981c80b805682a0144071,22,0xc38110022205640ab0053035602c804b81a3015e05e40a28124034c03600d3819f00a4059c0b40169⟩, ⟨0x37afa9a08003e41cc0e405c02b41500a2,24,0x12e05f40d401a900960034035006902ca031c0d60179028a051c08d01a6002c03600d3819f00a4059c0b40169⟩, ⟨0x37afa9a08003981c80b805682a0144071,27,0x19008e011000f20558007004e00a605980258043019a062c0520049015e05140d3001601b0069c0cf805202ce05a00b481ad⟩, ⟨0x1bd7d4d04001cc0e405c02b41500a2,28,0x16801540168097035402f80d4804b001a01a80348165018e06b80d681a7002c03600bc814500ac0468029016702d005a40cf81a6⟩, ⟨0xdebea682000e607202e015a0a8,17,0x78020400c403f817200c203a40d781a600a4059c0b4016902f2051408d019f⟩, ⟨0x37afa9a07c83981c80b805682a0144071,42,0x32014f009c01b8025807200c004b80590097003c068c052016c003e05e40a280d800f401e402b8080008802080228148009202bc06b010d012602300950141028006c00d3819f00a4059c0b40169⟩, ⟨0x1bd7d4d03e41cc0e405c02b41500a2,44,0x138043005280a6013e02a0036017800d2059406381b1027a037c082010d0204024c0b80045008802300a08140027404a802480af003e04680b58135007603580d80179029003600d3819f00a4059c0b40169⟩, ⟨0x1a9a13205001dc0e607203001700b5052028811c08001c00b004e00f,16,0xc804400a7807000e200940410080008a0110046016802d201240578051⟩, ⟨0x1bd7d4d03981c80b805682a0144071,67,0xd405500b5017001ec076005002de03cc04400f802ac018c032811c025604b004901b301620410081001c003001e40b20004001e0038027006901c00598027804b0086025c06600ca019603340c581a30192029002480af02d8007c0a2814c00ac046801d80d6036005e40a401a7033e01480b3816802d2005806c01b2⟩, ⟨0x37afa9a12c03a01cc0e406002b410e08001c00b4052019,28,0x1c4002807b81040142025c01e003d0204028804c006c007c05c000f0045008802300b38049015e007c0a2003b02d005a40a40016⟩, ⟨0x1bd7d636a683900e8064821c100050018007c018008,10,0x4b00ab004600640b6009901c0005c02480af⟩, ⟨0x6f5f615a9a07f03f01f00d0064828814008003481980a0030014809003200c,26,0x51802701e402d404a80030000002001e01b6016000700b3816802d20124057816c003e05100a58016017c05a807000d8⟩, ⟨0x1bd7d856a681fc0fc07c03c41920ad05302881400800348198070030014809003200c,24,0x1b800b007700eb01c4039407c00a1013c028804f81b701c004b402480af028800ec0b401690290036005f016a⟩, ⟨0xdebea681cc0e405c02b41500a2,36,0x16801540168097037005d8095812c021606d405f005100960044002800d00d401a40b280c7036806c800b01a701b005e40a28056023401480b3816802d2067c06b01b0⟩, ⟨0x6f5f5340e607202e015a0a8,29,0x15017e0318036804c001a0290081002f00a8012c021807f02e401ac0308066037201240578179028a015808d005202ce05a00b4819f⟩, ⟨0x73039019207103481980c2029,4,0x17202cc02e818b⟩]
def os : List (Nat × Nat) := [(387,0xdebea6845222107c03c41ca0c105b82d415a0a804081c40b0029), (388,0x1bd7cf308c03e010007c03c41ca0bc05a82b40f0070034812405202400c803c018006), (389,0x37afa9a07c03c41ca0b805b82d415a0a804081e0080019), (390,0x6f5f5340e605c02a0102039), (391,0x23008003f81f80f907883241700b0), (392,0x6f5f5340f907883981c80b80568200072030), (393,0x4602210f803e41e20d006483041700b705a8280132040), (394,0xdebea681f20e607202e0150039), (395,0x1f00e607201c40d2029), (396,0x6f5f58da9a0e083981c80d006482e015a0a203881a007202d), (397,0x6f5f53425808003e01cc0e406803241700ad05102000e2039), (398,0x6a684b022108003e01820b805b82b4146034), (399,0x1bd7d4d09602000f807883981c80c905c02b4100039), (400,0x37afb0ad4d09601d00e607203401920c105f82dc16a0870400140032008), (401,0x1bd7d4d09601f00f107303901700ad04001c4090039), (402,0x37afb0ad4d0a804c825807e03e01e20c906082fc1700b705a82b410e019), (403,0x36c0f305f02e016e087), (404,0xdebea684b00f807883981c80b80568200090039), (405,0x1bd7d4d04001cc0e405c02b4150039), (406,0xdebea681cc0e405c02b4150039), (407,0x353412808003e01b00b805b82d415009904381a008002d), (408,0x35341b60da03041700b7052026410c034), (409,0xdebea682000e607202e0150039), (410,0x6f5f5340e607202e0150039), (411,0xdebea6846022911088742000f107283241820b705a82b40a0008), (412,0xdebea682000f107282e015a08003880e4060019), (413,0x6f5f53425808003c41ca0b80568200072019), (414,0x37afa9a12c03c41ca0b80568200072019), (415,0x37afa9a07302e0150039), (416,0x37afa9a08003981c80b805682a0102041), (417,0x46010007903c41d00e607203401600a2), (418,0xdebea682000f907903c41cc0e406803241700b50580288132096), (419,0x6f5f5340a80388124070019), (420,0x37afa9a08003e41e20e607203401920b805a82c01500a204c810407e03d), (421,0x37afa9a08003981c80c005c02b4150071), (422,0x1bd7d4d04001cc0e406002e015a0a8), (423,0x1bd7d4d03c01cc0e40540288070029), (424,0x1a9a09a04001f20f107303901920c105c02b415008703801a40cc038), (425,0x6a6838012808003041700ad054021c048019), (426,0x33cc25d0e084001e20e8064830410e070), (427,0xdebec2f5340e607202b41500a203880e005a029), (428,0x6f5f53410007c83981c80b805682a0144071), (429,0x37afa9a08003e41cc0e405c02b41500a2), (430,0x37afa9a08003981c80b805682a0144071), (431,0x1bd7d4d04001cc0e405c02b41500a2), (432,0xdebea682000e607202e015a0a8), (433,0x37afa9a07c83981c80b805682a0144071), (434,0x1bd7d4d03e41cc0e405c02b41500a2), (435,0x1a9a13205001dc0e607203001700b5052028811c08001c00b004e00f), (436,0x1bd7d4d03981c80b805682a0144071), (437,0x37afa9a12c03a01cc0e406002b410e08001c00b4052019), (438,0x1bd7d636a683900e8064821c100050018007c018008), (439,0x6f5f615a9a07f03f01f00d0064828814008003481980a0030014809003200c), (440,0x1bd7d856a681fc0fc07c03c41920ad05302881400800348198070030014809003200c), (441,0xdebea681cc0e405c02b41500a2), (442,0x6f5f5340e607202e015a0a8), (443,0x73039019207103481980c2029)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 387 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x273936c9a24c4252121c90c47c23391908a0428211908484041e20d90588223f91f20f6856a29112f891843c21c10b08503d41ad0b8057028814209d84e425611908c04302140db06703241600ad052828414009904601e80cc065028013c09c04d020805802800c else (if page<2 then 0x4e2268133697a4b8a4e126e92449124791ea8e945ba289132888440a1dd0aa80e4032014fc27e03ee9f54fa67d23e19ea8f087793b89dacecc74539b1cb8e066fa3749b68d466943499a40cc464d31698a0c3a60e2fe1710b6e58f2c6962caca56329c947ca044fc else 0x770bb45d9eec974a3a1dcd0e66730b97dcbce5d71e38ddc66e326fc35d5ae2d6e6b234dda42cfd67c33a59d0ce46613291946c7d62030e1864bf55e6af2d784b7e5b42d49666b0e5812bfd58aabf55eaaf156eaa854a2a2150ea8053aa99d4b2a4751ea82d40e9fd)) else (if page<5 then (if page<4 then 0x8fb47ba3971c68e046fe3631b08d0c6523111658b1c58229114089fc4a6229112888c4321cb0b485942be14309a84cc1f60e7072837c1ba0ab053828413208d03d813407a02f005800bfc5fd6fe17ef3f5df88fc37e13f01f7afb07d2be8df36f947963c41e1ceee else 0xab7557eabd55daadd546aa153da9c54d6a5d51ca7d53829b74d2a66532e985480a3fd1fa89b447a0a50368073fc9fc4fda7eb3e99ee4f4a7993c89e24e026f73729af4d3a687327992cc7e61d30d9864c2260d305978cb465712b6952ca724e526f933c98a471210) else (if page<6 then 0xd02e8033fd9fccfd67d33c3953ca4645f1ed890c47e23b115862be75e32e9f743b925c8ee4171fb8f5c66e2d711b865c22e036fcb7d5baedb16c4b5adaced476a1b505a7ed3d68db455a22d0967fb3ed98acc364eb13d7f6be35deae156ceb51595abad5d2ae3570 else 0x682f415a08))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 5934 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 5934 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 5934 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 5934 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5934 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 44, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5934 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 364) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5934 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5934) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1.u60Bank90321) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg364 : ∀ k : Fin 2, 5934 ≤ seedRef (364+k.val) ∧ seedRef (364+k.val) < 5983 ∧ seedMask (364+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (364+k.val)-5934) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 364 ≤ i) (hi : i < 366) : 5934 ≤ seedRef (i) ∧ seedRef (i) < 5983 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (i)-5934) := by
  have h := origin1Pg364 ⟨i-364,by omega⟩
  rw [show 364+(i-364)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 5934 ≤ i) (hi : i < 5983) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (i-5934) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 5934+(i-5934)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt1 (i-5934) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg366 : ∀ k : Fin 1, 5983 ≤ seedRef (366+k.val) ∧ seedRef (366+k.val) < 6036 ∧ seedMask (366+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (366+k.val)-5983) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 366 ≤ i) (hi : i < 367) : 5983 ≤ seedRef (i) ∧ seedRef (i) < 6036 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2) (seedRef (i)-5983) := by
  have h := origin2Pg366 ⟨i-366,by omega⟩
  rw [show 366+(i-366)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 5983 ≤ i) (hi : i < 6036) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh2) (i-5983) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 5983+(i-5983)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt2 (i-5983) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg367 : ∀ k : Fin 1, 6088 ≤ seedRef (367+k.val) ∧ seedRef (367+k.val) < 6147 ∧ seedMask (367+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (367+k.val)-6088) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 367 ≤ i) (hi : i < 368) : 6088 ≤ seedRef (i) ∧ seedRef (i) < 6147 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (i)-6088) := by
  have h := origin4Pg367 ⟨i-367,by omega⟩
  rw [show 367+(i-367)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 6088 ≤ i) (hi : i < 6147) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) (i-6088) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 6088+(i-6088)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt4 (i-6088) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg368 : ∀ k : Fin 1, 6198 ≤ seedRef (368+k.val) ∧ seedRef (368+k.val) < 6255 ∧ seedMask (368+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (368+k.val)-6198) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 368 ≤ i) (hi : i < 369) : 6198 ≤ seedRef (i) ∧ seedRef (i) < 6255 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (i)-6198) := by
  have h := origin6Pg368 ⟨i-368,by omega⟩
  rw [show 368+(i-368)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 6198 ≤ i) (hi : i < 6255) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) (i-6198) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  simpa only [show 6198+(i-6198)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt6 (i-6198) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg369 : ∀ k : Fin 4, 6255 ≤ seedRef (369+k.val) ∧ seedRef (369+k.val) < 6326 ∧ seedMask (369+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7) (seedRef (369+k.val)-6255) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 369 ≤ i) (hi : i < 373) : 6255 ≤ seedRef (i) ∧ seedRef (i) < 6326 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7) (seedRef (i)-6255) := by
  have h := origin7Pg369 ⟨i-369,by omega⟩
  rw [show 369+(i-369)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 6255 ≤ i) (hi : i < 6326) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7) (i-6255) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  simpa only [show 6255+(i-6255)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt7 (i-6255) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Pg373 : ∀ k : Fin 2, 6386 ≤ seedRef (373+k.val) ∧ seedRef (373+k.val) < 6445 ∧ seedMask (373+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh9) (seedRef (373+k.val)-6386) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh9]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Eq (i : Nat) (hl : 373 ≤ i) (hi : i < 375) : 6386 ≤ seedRef (i) ∧ seedRef (i) < 6445 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh9) (seedRef (i)-6386) := by
  have h := origin9Pg373 ⟨i-373,by omega⟩
  rw [show 373+(i-373)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin9Lift (i : Nat) (hl : 6386 ≤ i) (hi : i < 6445) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh9) (i-6386) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  simpa only [show 6386+(i-6386)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt9 (i-6386) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Pg375 : ∀ k : Fin 2, 6445 ≤ seedRef (375+k.val) ∧ seedRef (375+k.val) < 6494 ∧ seedMask (375+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh10) (seedRef (375+k.val)-6445) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh10]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Eq (i : Nat) (hl : 375 ≤ i) (hi : i < 377) : 6445 ≤ seedRef (i) ∧ seedRef (i) < 6494 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh10) (seedRef (i)-6445) := by
  have h := origin10Pg375 ⟨i-375,by omega⟩
  rw [show 375+(i-375)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin10Lift (i : Nat) (hl : 6445 ≤ i) (hi : i < 6494) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh10) (i-6445) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  simpa only [show 6445+(i-6445)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt10 (i-6445) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Pg377 : ∀ k : Fin 10, 6610 ≤ seedRef (377+k.val) ∧ seedRef (377+k.val) < 6668 ∧ seedMask (377+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh13) (seedRef (377+k.val)-6610) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh13]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Eq (i : Nat) (hl : 377 ≤ i) (hi : i < 387) : 6610 ≤ seedRef (i) ∧ seedRef (i) < 6668 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh13) (seedRef (i)-6610) := by
  have h := origin13Pg377 ⟨i-377,by omega⟩
  rw [show 377+(i-377)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin13Lift (i : Nat) (hl : 6610 ≤ i) (hi : i < 6668) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State13) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh13) (i-6610) := by
  simpa only [show 6610+(i-6610)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt13 (i-6610) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<6668, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State13) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs368 : i < 368
  · by_cases hs366 : i < 366
    · by_cases hs364 : i < 364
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
    · by_cases hs367 : i < 367
      · obtain ⟨lo,hi,eq⟩ := origin2Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin2Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin4Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs373 : i < 373
    · by_cases hs369 : i < 369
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
    · by_cases hs375 : i < 375
      · obtain ⟨lo,hi,eq⟩ := origin9Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin9Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs377 : i < 377
        · obtain ⟨lo,hi,eq⟩ := origin10Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin10Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
        · obtain ⟨lo,hi,eq⟩ := origin13Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin13Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 57 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh14) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 57, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh14]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<57) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<57) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State14]
  by_cases h : i<6668
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-6668 < 57 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-6668) hj
    change Sat f (wantedMask (i-6668))
    rw [q]
    exact outGood f good _ hj
