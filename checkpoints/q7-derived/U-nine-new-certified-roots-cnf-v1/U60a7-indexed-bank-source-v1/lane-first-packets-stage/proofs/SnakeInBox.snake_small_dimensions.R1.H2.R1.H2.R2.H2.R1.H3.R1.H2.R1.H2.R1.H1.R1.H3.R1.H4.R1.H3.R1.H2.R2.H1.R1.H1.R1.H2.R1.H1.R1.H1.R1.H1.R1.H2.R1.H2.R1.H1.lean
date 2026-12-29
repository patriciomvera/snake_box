import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x8c026007002000c8058028008, 0xa2009, 0xdeb817006a02d010007402800c, 0xa200d, 0x1a8074032015, 0x12a015, 0x1b807c032017, 0x12e017, 0xcdd026010c018, 0x342d98e0618288130018, 0x3c80e406a019, 0x3c8164092019, 0x3c81640ae019, 0x3c81840b2019, 0xd3766f331a0a201d008803c01c, 0xcdd021803c01c, 0xcdd663413801c, 0x13a01d, 0xa2021, 0x69bb31a0a805100e8050022, 0x33d19b90540288050022, 0xd3766341740a20508100074022, 0xcf466ec144022, 0xd0b66f4144022, 0x186023, 0x648224076028, 0x7242000f107403401700b005482200e0028, 0xd0b66ec150028, 0x4b2028, 0x17009403c015007f03c81c40ce029, 0x960152029, 0x4ba02c, 0x372ba6f12403c00fe07903a01940b002d, 0xd20684c168034, 0x4ca034, 0x7a82d412a035, 0xd20684c16c036, 0x172039, 0x34dda3f0e004001780ba05c027408003a, 0x34dda3f06002e808003a, 0x1a9ad1f830008003a, 0x1a6f07803680e003a, 0xd37690417403a, 0xd38690c17403a, 0x66e810c03b, 0x17603b, 0x372a03b, 0x1e108003f81e20ec068033c1820bc05002780e0040, 0x7002000c105e02dc140040, 0x7002000c105e02e0140040, 0x7002000c105f02f0140040, 0xdcae904180040, 0x3729a6d06d03200b4048, 0x69bc190048, 0x6a68190048, 0x14409a049, 0x14409e049, 0x1840a2049, 0x1c40a2049, 0xa804c825812402b80a2049, 0x8003fc1e20ec068033c19a0c305801c009c04c, 0x3729a6d06d03300b404c, 0x8003b01c20dc06c034019a0c405002300c004c, 0x2000f1077034019a0c305802b40e004c, 0x372a0f407603701b00d506803341880a2046022810c04c, 0x1a6f11083b01b80d0062024810c04c, 0x3701b00d506803341920c4061826011004c, 0x2a013f09904b0248118834019e0cd054828011004c, 0xe603701a00cd065031011804c, 0x8003f41e80f207603701aa0d0066831013a04c, 0xe603c41a00cd065031015a04c, 0xa804fc26412c092015c04c, 0xd646a6c3980ec06e032818804c, 0xdcae9bc19804c, 0xd646a6c19804c, 0x6b1819804c, 0x14409e04d, 0x6681740a204d, 0x1840a204d, 0x1c40a204d, 0xdb369b41d40da06701a80b404e, 0x36159bccc683380b404e, 0xe703781a00cf065031811c04e, 0xe703fc1a00cf065031811c04e, 0xd6307381bc0d0065031811c04e, 0x7381e20d0067830c15e04e, 0xe703b81bc0d0067832818c04e, 0xd6569bc19c04e, 0xd646a6c19c04e, 0x6b1819c04e, 0x4fe04e, 0x1840a204f, 0x1c40a204f, 0xff06c030c0c0051, 0x1c40c2051, 0x34820f0064030c174051, 0x7f8360186051, 0xd630330190051, 0x1a2051, 0x3729a6d06d03500b4054, 0x1b95d37e8fc1a8054, 0xd7b69bc1a8054, 0xd7a6b1c1a8054, 0x6b701a8054, 0x3c81d40ca055, 0xd7a6b741ac056, 0x1b2059, 0xd6e83a81cc0e407003680c005a, 0xd856b741b405a, 0x6bdc1b405a, 0x28810c05b, 0x1ba05d, 0x6d981d40e607203800d4060, 0xf004001fa0e106c034013a060, 0xf004001c20dc06c0340140060, 0x11004001c20dc06c0324186060, 0xdca0380186060, 0x1a9ad2083801b4060, 0x9601c2061, 0x1b95d85830c0cc064, 0xf007303900e006b, 0x372a06b, 0xdcae9bc162070, 0x6d9c162070, 0xdca03c0186070, 0x7c02000f107703a01a0070, 0x1b0b07803981c8070, 0x6d9c1e0070, 0x542070, 0x1f2079, 0x6f041fc07e, 0x11083d01b80d806a8288114086, 0x66e8176086, 0x3370086, 0x186087, 0x8801a00b00500238118088, 0x8c41a00b00500238118088, 0x3900e80680324186088, 0x7201b00d00648318188088, 0x324152089, 0x18608b, 0x8841b80bc050027412808c, 0x8c41b80bc050027412808c, 0x2b413a08d, 0x33415a08d, 0x33c13e08f, 0x33c15e08f, 0x186093, 0x3a80fd06c0354186094, 0x7501b80d806a8348188094, 0x19405a0270130095, 0x6a82d413a095, 0x7a835416a095, 0x7a83641aa095, 0x7581bc0d806b834818c096, 0x492098, 0xcdd663413c09c, 0x13e09d, 0x38414209d, 0x6082f415a09d, 0x7e82f415a09d, 0x17609d, 0x6e835419a09d, 0x7083741aa09d, 0x37c0fe05f82d815c09e, 0x70837c19e09f, 0x70837c1ae09f, 0xcdd66341c20a1, 0x1860a3, 0x7a01f00f007483981c80a8, 0x4b20a8, 0x9601620a9, 0x6082e416a0a9, 0x7883a41920a9, 0x4ba0ac, 0x3c41620ad, 0x7301e20dc06803341860ad, 0x7883b419a0ad, 0x7e83b419a0ad, 0x7e83c41da0ad, 0xa804fc26412c09201980ae, 0x3dc0fe07803bc1cc0ae, 0x7883bc19e0af, 0x3e80fc07c03d41c80b4, 0x4ca0b4, 0x7e83d41aa0b5, 0x8741fc0fc07903a81b40ba, 0x8841fc0fc07903a81b40ba, 0x372a0bb, 0x3f41ea0bd, 0xdca84041c20c1, 0xdca84041e20c1, 0x18a0c3, 0x18e0c3, 0x7501e80e106e03541920c3, 0x1c807403601920c3, 0x1960c3, 0x1a60c3, 0x1b60c3, 0x1ca0c3, 0x1ce0c3, 0x1d60c3, 0xdca6c2c1e40c3, 0x1e60c3, 0x33180c3, 0x33cc0c3, 0x34d80c3, 0x35ea0c3, 0x7083641aa0c9, 0x7083741aa0cd, 0x7e83741aa0cd, 0x7e83841ba0cd, 0x7f83c41de0cf, 0x7e83841ba0d5, 0x8083841be0d9, 0x8083f41e20e1, 0xdca84041e20e1, 0x1b66d8583a81cc0e4, 0x4041fa0ed, 0x5420f0, 0x4041fa0f5, 0x6e541fc0fc, 0x37ae119, 0x37ae129, 0x37ae171, 0x442195, 0x43a1bf, 0x4401c1, 0x4621c1, 0x4381c9, 0x4401c9, 0x4441c9, 0x4381cd, 0x4421cd, 0x4521cd, 0x4601cd, 0x43a1cf, 0x4401cf, 0x4601cf, 0x4421d5, 0x4501d5, 0x43a1d7, 0x4381e1, 0x4461e1, 0x4501e1, 0x4601e1, 0x4401e9, 0x4401ef, 0x4461f1, 0x4501f5, 0x9704b0248, 0x6a6b37998f, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x3485a17, 0x34dda43, 0x3535a6f, 0x36cda6f, 0x3729a6f, 0x37ada6f, 0x3539a71, 0x358da9b, 0x3591a9d, 0x35b9ac7, 0x35e9ac9, 0x35edacb, 0x3781b95, 0x37adbc1, 0x8003fc1c20dc068033c19a0c3050018009c04c, 0x1b9407f830c0f2051, 0x3fc1c20c303c81c40c0051, 0x1a9b07f03401860ad04e018009c04c, 0x10007883b01a00c906182c0152070, 0x6a6c1fc0c305682700a2049, 0x78834019a0c906182b415204c, 0x1fa0f107083401920c305802b4152070, 0x3729a4112c03241860ad05482700f2070030014405a019, 0xd4d88802000ff06183041780ad05001c00a2040, 0xdcae6e84ba25804301e4082019, 0x7e83c41c00c906182c015a0a9038014408003a, 0x1a4008c030c1720a904c01600a201f, 0x372a0f107003241860b805682a40f20700288100074028, 0xcdd046013008603c81600a2035, 0x1a6f0700320186051, 0x18609803c81540a2028, 0xdca09201900c304e01e40a2028, 0x1b95d3707001e20c305a82600f2028, 0x1b95d378330190051, 0x265078832018609c04c01e40a2028, 0x1ac806603200c2051, 0x1b95d3703c41c20d506182d413e09803c81800a2028]
def ts : List Step := [⟨0xdcae9b81e20cc064030c13e09803c814405001d,61,0xf101e4026803900a600de001c034800200000030035000400140470010812400d6048c033010900c2000c000801200c4031c06080c501900324063006e0214033c00f811e01bc04340860015019802fc01381180010005807e80ff005402a000c00fa01360070043002e01fc03f006680bc⟩, ⟨0xdebe6e82000ec07083341860a004c02300f206002880d405a01d,14,0x1f004d00de000803500040238000c0090062018003780040086⟩, ⟨0xdcae9b81e20e1064030c13e09803c814405001d,45,0x37006c011808380e900cc038c09201200042049803b006201800310067801f023c04340860015019802fc01381180010005807e80ff005402a000c0086005c03f807e00cd017802400588125015c03e800e009b⟩, ⟨0x358c26412c09202000f10668320186051,14,0x5b003b00b200fc0400038006e00e801b010700c402bc05700fa⟩, ⟨0x1a6e078832018609c04c01e40a2028,50,0x2380b60100016002d0036007e017802d8039009c01ac0848128024e049405f8027023002700080008002c03f407f802a00c4031c06400c900300318066006e010c02a008500cf01fc03f0066802e0178047c05780ae01f4007004d8122⟩, ⟨0x78832018609c04c01e40a2028,26,0x1e0057016203600898038006e00e8090811d006a040809480af00c4042c036806e010c02a006300ae01f4007008f809b⟩, ⟨0x34de0f006d03200a203a,3,0xe80148035⟩, ⟨0x33780f0066830c13e08c03501500a2049,30,0x74804401da034402a006702120294048806c00e0014403f007f007000dc01c803a00c4031c06000c10188032006480c6019801b804300a8⟩, ⟨0x6a6c1e00c305682700f2051,18,0x88006b0222013c02e005e00fc01b0084810700c4031c06400c9018c01b804300a8⟩, ⟨0x32018609c04c01e40a2028,40,0x2580240025810900d801f801b803a006c04b404e001601fa03fc02f812a002e04000158079017800b808f80c70190006006300cc00dc021805401060210042806780ae01f4007004d811e⟩, ⟨0x34dda40078030c13a09803c8144092028,56,0x1c803ac01300440234028c025809f01bc019c08480be004e043403600700230043003c007e00fe01f00058037007200e803100c70180031006400c9018c01b807f00fc019a0478050808f015c03e800e009b002802140160008001e005807e80ff015000600430011⟩, ⟨0x3c01900c304c01e40a2028,61,0x99011c00f802280eb0164011006e80a3022002f8025006b009e017803f009f00d800540138066021204600838034006c04bc09580080058005807e80ff00be018806380c00188032006480cb0030031806600ce00dc0218054010a019e03f807e00cd023c0284047812e015c03e800e009b⟩, ⟨0x1b95d4d84001e20d506182f015a0a004e81e40e2051,30,0x47009901d600f802280dd008c02c40518110009401ac027805e00c4031c06000c40190032406580c600dc0218054010a019e023c0848107⟩, ⟨0xd4de90023010007883541860c1056828013a098028813008001f,31,0x30025004800140188030011c0390075804601440128000801200c4030006200fc019a0428067808f0010005807e80ff01500060043009f⟩, ⟨0x35361cd08003c41860c105e02b414009e038014409c040,15,0x290019003000aa045c07200e201d803a407580e800c4016008500cf⟩, ⟨0xd20684c46211808003701820bc050027413008c028810003e019,11,0x30025004800140188030011c03900008012⟩, ⟨0x32018609803c8144090028,71,0x470011006a016801c802a80f501dc04d00580133014601ac02c005a009c01300990080026202fc04f8015004e04600040016001c03f400b80de01fe04000868066021200a8080802e0218041c01a8034006c018806380c80192006006300cc019c01b804300a80214033c07f00fc019a0478008809d0142023c09700ae01f4007004d8130⟩, ⟨0x372ba6e06e03541900c304c01e40a2028,48,0x11a038c04b8026004202fc04f811a02380054013800b0230002000b00fd01fe00380150013010c033007f00fc019a004404780ae01f4007004d8130026a0378086810c002e0400015802e020c042008500cf014204b800c00a8⟩, ⟨0x1b9506e03541900c304c01e40a2028,37,0x99011c011405000dd01d600f808700460162036004f00570242047409b006201800310065810b00da01b804300a8018c023c09700ae01f4007004d8130007200dc01c0135⟩, ⟨0xdca83541900c304c01e40a2028,16,0x21201ac03080a3014404dc06380c8019203180370086015004b801c8135⟩, ⟨0x6e541900c304c01e40a2028,47,0x4700058022002c002409400fd01f6036007f804b020e01ac015006600ce019409c001702000378015810d005c043006380c801920060036806e010c02a0063010602100428067809b00380478050812e026000e401b8135⟩, ⟨0x1900c304c01e40a2028,42,0x4c808e00e2011406b80a001e802e807500eb01d0011805880a3013c00f403a0063021e04e401b8039026a04c004780a1025c018806000c40192032c06300ce00dc021805400ae01f4007004d811e⟩, ⟨0x1f00f107083541a00cd064830c15a060,16,0x16e026006b8095018401cc07c80f001d203a805800c70180031406800d1⟩, ⟨0x1a6e064830c112028,6,0x98019011602a000c00cc⟩, ⟨0xdca03e01c20d506683241860ad04c02200c0051,8,0x9e01f0021013b01a2018806000d0⟩, ⟨0x8841b80d806a830c16a035,9,0x23012a020c04300c0011802a006280ef⟩, ⟨0x6e501c20c304c01e40a2028,62,0x7f80fd022c00580098084005a02ec06a80a3027c02e001100b400aa016402d007c01000130027803d027a03b007280e60114034003b00620180030406480cc0102007c05700fa0038026c0878063019c047800480fb020e042403600ca019601b804300c6002e00600800101015004f0082013a⟩, ⟨0x37280c304c01e40a2028,26,0x1600130036045003e003d00bc013803a013f0200040408200620030031806600ce00dc021805400ae01f4007004d813a⟩, ⟨0x1a6e066830c1300790308144098028,62,0x6900bb0088014c04380ee01d60248021804700ce00880360050023801f803f805a001a017802d80c70180030406200c80192032c06300ce00dc047803c80de021a0430048013c0156036c08a0013027402b803100150230002000b00fd01fe00a807d009b0038021801700cc0150006005e0140⟩, ⟨0x1b95cdd03741aa0d006783341860b0050023011004e,11,0x3b802980880122037404e00d20144030406200cc⟩, ⟨0x1a6e070033418609803c8144098028,55,0x8808e004300d403ac02100440284016402d005c00fe019c084807000d6050400a81180010005807e80db01fe0450055802a002604f003100c70180031006400c900300318066006e010c02a008f013a005c02f003c80de021a04300a00090015c03e800e009b⟩, ⟨0x70033418609803c8144098028,52,0x440470023800d00aa0020076001b01d00450023007f0100015c02d005e00b601ac0848107020604080a18062018e030006200c80192042c036806e010c02a006300ae01f4007004d813a01bc04340860100005600b808301080214033c05e0140⟩, ⟨0x38019a0c304c01e40a2028,51,0x4600140016017e03f408900ff0012004c03a80fb020402c4083807b00fe0424038006b009c013c0a20062018e032006480c6019801b804300fe01f8033405700fa0038026c09d0079002e0400015802e020c042008500cf0178050000c00a8⟩, ⟨0x372bac607003301920c306082c015a0a904401c00a2040,21,0x7d01f0035007380dd011202fc08c80ad00fe01c002c804e0098012c03100c7019003240170079⟩, ⟨0xd37038018609803c81c00a2028,44,0x4202b008e011b001a01f8035806c0212051806380c80192031803700ae01bc04340860145027804e805580130198009c08c0008002c03f407f802a0150006007d009b0038021801700fe01f8033405e0140⟩, ⟨0xe0066030c0e2051,12,0x212012c035804f00bc031c06400c9018c01b804300a8⟩, ⟨0x1c00c304c01e40a2028,17,0x6b0212013808380490204051c0a40145018e032006480c600dc02180540140⟩, ⟨0x69bc1980c304c01e40a2028,64,0x13a00bc04b0072006603fc04a00bd0172029c08c000801fa038407780830036005003980d50166045406c00dd00ae01e8014805d0098013c068004900c8018804600180198021407f00fc019a042c036806e010c02a006300ae01f4026c08f013a020000ac01701060210042806780bc028001d80a4801c⟩, ⟨0xd3703c418609803c81c00a2028,41,0x11c004201a805600600034022406e80ad022a018805700de021a043009e013a0156004c06600be004e0460004001601fa03fc01500a8003003e804d801c010c00b807f00fc019a02f00a00149⟩, ⟨0x372a10007083541920c305002200c0051,11,0x1c806a80f301ce0374045005d01a0018806000c1⟩, ⟨0x1980c304c01e40a2028,43,0x52c03f804f01b2012c036006600ce053005f0027014e0460004001601fa03fc015013c0294031c06400c90030031806600cf00dc021805400fe01f8033407d009b023c04e801700bc028001d80a4801c⟩, ⟨0x69b818609803c81c00a2028,36,0xfc052c06380c800d8019c0a600be004e046000400fa013603f807e00cd014e005807e80ff005400b805e0018019804f003b001c0292050009d011e00dc021805400c6⟩, ⟨0x34dc0c304c01e40a2028,58,0x11011c008601a8075803e008802c806980db01ba045002c805a0220013c02e014e00cc053005f0027014e0460004001601fa03fc01500130278018804300c00150031000c00cc019e03f807e00cd023c04e801700bc01bc0434086014000ec0524048014d015c03e800e009b⟩, ⟨0xc304c01e40a2028,38,0x6e003e008002c804f004f01ba04b4014805d01a204ec06800640204053c048014d00ec052401701400274047805700fa0038018804300c0011802a006300fe01f80334040809b⟩, ⟨0x1a6f12c09203d01c8078032418607f03c81c40aa029,25,0x2000d001a803b80c3003a02a400f801e01f4031c06400810208037c070010500d80424083810200dc021805400c6⟩, ⟨0x34de24808083f81e00e106803241860790388138098029,42,0x5a809200ac014806b008a011602a80a88065018403c007b80f601da039807500410090036806e00c00126030406200c80214033c0810057021601b4037008601500318041010c01a603740248104⟩]
def os : List (Nat × Nat) := [(293,0xdcae9b81e20cc064030c13e09803c814405001d), (294,0xdebe6e82000ec07083341860a004c02300f206002880d405a01d), (295,0xdcae9b81e20e1064030c13e09803c814405001d), (296,0x358c26412c09202000f10668320186051), (297,0x1a6e078832018609c04c01e40a2028), (298,0x78832018609c04c01e40a2028), (299,0x34de0f006d03200a203a), (300,0x33780f0066830c13e08c03501500a2049), (301,0x6a6c1e00c305682700f2051), (302,0x32018609c04c01e40a2028), (303,0x34dda40078030c13a09803c8144092028), (304,0x3c01900c304c01e40a2028), (305,0x1b95d4d84001e20d506182f015a0a004e81e40e2051), (306,0xd4de90023010007883541860c1056828013a098028813008001f), (307,0x35361cd08003c41860c105e02b414009e038014409c040), (308,0xd20684c46211808003701820bc050027413008c028810003e019), (309,0x32018609803c8144090028), (310,0x372ba6e06e03541900c304c01e40a2028), (311,0x1b9506e03541900c304c01e40a2028), (312,0xdca83541900c304c01e40a2028), (313,0x6e541900c304c01e40a2028), (314,0x1900c304c01e40a2028), (315,0x1f00f107083541a00cd064830c15a060), (316,0x1a6e064830c112028), (317,0xdca03e01c20d506683241860ad04c02200c0051), (318,0x8841b80d806a830c16a035), (319,0x6e501c20c304c01e40a2028), (320,0x37280c304c01e40a2028), (321,0x1a6e066830c1300790308144098028), (322,0x1b95cdd03741aa0d006783341860b0050023011004e), (323,0x1a6e070033418609803c8144098028), (324,0x70033418609803c8144098028), (325,0x38019a0c304c01e40a2028), (326,0x372bac607003301920c306082c015a0a904401c00a2040), (327,0xd37038018609803c81c00a2028), (328,0xe0066030c0e2051), (329,0x1c00c304c01e40a2028), (330,0x69bc1980c304c01e40a2028), (331,0xd3703c418609803c81c00a2028), (332,0x372a10007083541920c305002200c0051), (333,0x1980c304c01e40a2028), (334,0x69b818609803c81c00a2028), (335,0x34dc0c304c01e40a2028), (336,0xc304c01e40a2028), (337,0x1a6f12c09203d01c8078032418607f03c81c40aa029), (338,0x34de24808083f81e00e106803241860790388138098029)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 293 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<5 then (if page<2 then (if page<1 then 0x552aa71536a9452f29714b6a5952c295d4aca4d4de26c935a9a74cc25a929693c47e23ed1f28d846a234519a88643b21650ac77239e1c04dd4694347199ccb45bb2d616acb185792b995789a04aa24b92488f047523491348443ec1df8e7470e35b1680a1c4a41e5 else 0x6dfb6e9b70dad6d2368dad2d5f67ab375974cb665ab2a5932c85636b105830c155faafb9794bbb5d92ec175ebae5d52e5972ab945c9adf96f8b4a5a42d15688b425a0acf9678b3659a2cc961cb0b574aba15ceae55712b815beadb56a2b39592abb559aac9556aa9) else (if page<3 then 0x8fec7e23c11d48e046fe31717c8bdc57e2af1528a8452e29514689e44ee24d10d885441a20b0a384641be0db056828c13a097048823c1120810347ff3f05f68fac7d03e49f00f7f7b8bd59e9cf2d790bc49e1cf08775bb3dd9cea67513a41c98e427163851c10dc0 else (if page<4 then 0xaa0d502a7f53ea9d543e9f54f3a7653829bd4dca6dd3669834bea5e52d29614afa5752b29554a9a4fd27a93b490a4652168674169b44d5668133e9994cbe6032fd97dcb525832a594aca5252727390f487643921b90bc85a42b214909c84a41b20c904c82240b204 else 0x15fbafd57e6bf15f6afad7cebc55d3ae8573eb9d5cdadfd6eeb755b2ad656a6b3d579ab7d5b6ac3560aa95546aa154faa75536a9954aaa4551ea8d542))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 5474 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 5474 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 5474 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 5474 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 14, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5474 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 270) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5474 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5474) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1.u60Bank14471) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg270 : ∀ k : Fin 3, 5474 ≤ seedRef (270+k.val) ∧ seedRef (270+k.val) < 5525 ∧ seedMask (270+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (270+k.val)-5474) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 270 ≤ i) (hi : i < 273) : 5474 ≤ seedRef (i) ∧ seedRef (i) < 5525 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (i)-5474) := by
  have h := origin1Pg270 ⟨i-270,by omega⟩
  rw [show 270+(i-270)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 5474 ≤ i) (hi : i < 5525) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh1) (i-5474) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 5474+(i-5474)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt1 (i-5474) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg273 : ∀ k : Fin 7, 5525 ≤ seedRef (273+k.val) ∧ seedRef (273+k.val) < 5571 ∧ seedMask (273+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (273+k.val)-5525) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 273 ≤ i) (hi : i < 280) : 5525 ≤ seedRef (i) ∧ seedRef (i) < 5571 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (i)-5525) := by
  have h := origin2Pg273 ⟨i-273,by omega⟩
  rw [show 273+(i-273)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 5525 ≤ i) (hi : i < 5571) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh2) (i-5525) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  simpa only [show 5525+(i-5525)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt2 (i-5525) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg280 : ∀ k : Fin 13, 5571 ≤ seedRef (280+k.val) ∧ seedRef (280+k.val) < 5628 ∧ seedMask (280+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (280+k.val)-5571) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 280 ≤ i) (hi : i < 293) : 5571 ≤ seedRef (i) ∧ seedRef (i) < 5628 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (i)-5571) := by
  have h := origin3Pg280 ⟨i-280,by omega⟩
  rw [show 280+(i-280)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 5571 ≤ i) (hi : i < 5628) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh3) (i-5571) := by
  simpa only [show 5571+(i-5571)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25FreshAt3 (i-5571) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5628, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State3) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs273 : i < 273
  · by_cases hs270 : i < 270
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
  · by_cases hs280 : i < 280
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
theorem osLen : os.length = 46 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 46, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<46) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<46) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H2_R1.u25State4]
  by_cases h : i<5628
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5628 < 46 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5628) hj
    change Sat f (wantedMask (i-5628))
    rw [q]
    exact outGood f good _ hj
