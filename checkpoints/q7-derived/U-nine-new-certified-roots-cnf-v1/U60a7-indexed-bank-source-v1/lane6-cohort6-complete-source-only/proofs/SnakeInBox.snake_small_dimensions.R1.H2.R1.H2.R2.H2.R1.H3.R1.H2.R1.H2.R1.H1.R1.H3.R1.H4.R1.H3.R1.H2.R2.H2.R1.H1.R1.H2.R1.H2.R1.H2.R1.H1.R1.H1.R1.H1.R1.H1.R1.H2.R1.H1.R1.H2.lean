import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
def ws : List Nat := [0xe005, 0x6f5c08802400a0030010005, 0x6f5c0880350168050010005, 0x33cc11804c01e40b00350100064010005, 0x6f5c0aa0440120074010005, 0x6f5c09e04d0178080010005, 0x19e608c02600b003801a8080010005, 0x6f5c0aa0490120064018005, 0x5401a005, 0x11401a005, 0x13401a005, 0x6630230098030016001a005, 0x37ae04d0248090028005, 0x37ae04401680a4028005, 0xe806402a005, 0x1a806402a005, 0x2a806402a005, 0x1a807402a005, 0x11402a005, 0xdeb83a01b00cd05481c4030005, 0x6f5c09a04901a8090032005, 0x1bd704001e40ce05801680a4032005, 0x5200ca06102480a4032005, 0x6f5c49004d02480d403a005, 0x35e9ac7cc604601f20e106c80e0040005, 0x198c12e04601c009802c0100040005, 0x46005, 0x12400d404a005, 0x4a00d003801680a404c005, 0x6c2c2900ea07303900b00500248110052005, 0xd8583981c806102b8124052005, 0x37ae05502480d405a005, 0xdeb81a00ce05802a812406a005, 0x26812408a005, 0x2a812408a005, 0x2a813408a005, 0x35e9a9b06a033008a005, 0x290068026812408c005, 0x29006802c0134092005, 0x1b0b0a403f81f807902c0134092005, 0x5200d006502c0140092005, 0x2900670308154092005, 0x118835c18c0b7054823810e006, 0x6c033c1920c4053025810e006, 0x22907403601920c6053025810e006, 0xdeb8a800e20610100038018008, 0xdebe84811e0870280080018008, 0x8c02600b002000c8058028008, 0x8c02600b005700f8064028008, 0x198c08c02600b00370100064028008, 0x12404600ae0380100064028008, 0xd1f04601f20b9054807c028008, 0xcc6046013005701c0080028008, 0xcc6046013005801c0080028008, 0x198c12e046013006002c0080028008, 0x19ba0a401a00b0050024805c02a008, 0x8c02600b0038010006402c008, 0x679823009803c8154070008, 0x5200d00580280124088008, 0x5200d0058028012408c008, 0x5200d006102c012408c008, 0x290110048014009, 0x198e0248048014009, 0x337400b, 0x4b815c07f03380dc05e00e, 0x7c02e00f, 0x11e00f, 0x3374013, 0x46013007903080a4032014, 0x46013006102480e0032014, 0x13405a01e40ca03c01c00d405a014, 0x2c80e4032015, 0x3a80d4066015, 0x66014009904b021c0b2015, 0x12a015, 0x1b807c032017, 0x2b807c032017, 0x12e017, 0x1a9c0600260080018, 0x67983300d806a82e010e018, 0xcc036014009904b0250110018, 0x492018, 0xcdd046013005802a80e0040019, 0x19ba12e046013006002c0154040019, 0x1a9c06000e8042019, 0x1c80d4052019, 0x1c80dc052019, 0x3c80e4052019, 0x66e82300980308154070019, 0x3c8164072019, 0xd7a031c1800870308164080019, 0x2c8154092019, 0x2c815c092019, 0x308164092019, 0x3c8164092019, 0x3081640aa019, 0x3c81640ae019, 0x3c81840b2019, 0x35e9ac706b03500b2019, 0x679803c01c, 0x679813801c, 0x1e80d405a01d, 0x3081740aa01d, 0xcf3028813c01e, 0x3f80fc06e01f, 0xb00380100079030815409a020, 0xb0038010006102c015c09e020, 0xb003800fe06102e01600a0020, 0x67980c2021, 0xcf36634144022, 0x964072025, 0x4d80ec03e01c00dc064026, 0x19c08e027, 0x4620e8068031c15a0a9050021c05a028, 0x5c02a410e028, 0x4b2028, 0x331825c04c0180072029, 0x5481a4072029, 0xc90588180080029, 0x290067030815c092029, 0x34819c092029, 0x36cdb0b03501a4092029, 0x3c81a4092029, 0x960152029, 0x684815802c, 0x4ba02c, 0xdeb81e40d0065026811006a02d, 0x6c2c1fc0fc07801a00c202d, 0x34241ae07582a410e02e, 0x684815c02e, 0xf306c035419a0b805a82b4128034, 0x68f8168034, 0x4ca034, 0xbc02000f20760388194070035, 0xbc01fc0f206803381840b0035, 0x12e05e00fe07903381840b0035, 0x3c81d40ca035, 0x68f816c036, 0xbc01fc0f2074038819c070037, 0x3f81e40ee037, 0x5e010007903a019c08e038, 0x5e010007903b01940b0038, 0x5e00fe07903a01a00b0038, 0x5e010007903b01a00b0038, 0x5e010007903b01d00d0038, 0x9640d2039, 0x172039, 0x1a9cd1f830008003a, 0x6f5c1e00b8054826410e03a, 0x6f5c1e00c805c02a410e03a, 0xdeb83c01c80d805c02a410e03a, 0x6a7348203a, 0xfe03b, 0x6b2018e0c00438138090040, 0x1a9c0640300090040, 0x4900e505482940c0040, 0x66ec180040, 0x6a68180040, 0x26412e09201c0040, 0x18a045, 0x33813c092047, 0x18e047, 0x14409e049, 0x1840a2049, 0x1c40a2049, 0x3c81640aa049, 0x3c81640ae049, 0x3c81840b2049, 0x3c81a40b2049, 0x4c825c06001e40b2049, 0x3c81a40ca049, 0x3c81a40ce049, 0x6e4c1f00f007303900d2049, 0x2c4152049, 0x192049, 0x2000f107403341920c4056821c0e004c, 0xa804c8258124023c10e04c, 0x22107603841be0dc06b833410e04c, 0x1d80e806c033819a0c9062023011004c, 0xf106e03341880ad050023811004c, 0x22107f03f01e40d0066832011804c, 0x11083b01b80d0067033411804c, 0xd646a6c19804c, 0xb803c010007f038819c0a004d, 0x1c40a204d, 0xf107583a019e0c605802380e004e, 0xe703781a00cf065031811c04e, 0xd646a6c19c04e, 0x5c01e008003881b80d0050, 0x35e9ac706c83240ac054, 0xd7a6b1c1a8054, 0x1aa055, 0xd7a6b1c1ac056, 0x3f81840be057, 0x3f81e40ee057, 0x5801c008003081780b8058, 0x1b2059, 0x1ba05d, 0x1b0b07e03800f8060, 0x3a01cc0e407083701b00c9058028013c08e046022010e060, 0x4001c20dc06c0340160099047023010e060, 0x2000e106c033416009d04c823810e060, 0x22d08003841b80d80680248114060, 0x4460e106c03581a00ce050027411a060, 0xf003841bc0d50668280132060, 0x4c824805e82d413a060, 0x2000f907403841aa0cd05c02d4140060, 0x33cc1e008003841b00d706a8340140060, 0xf003841bc0dc06c0340140060, 0xf004001c20dc06c0340140060, 0x4900e506002a414a060, 0x25c12403e4172060, 0x26412e0920180060, 0x1b0b07f03f01c0060, 0x1b0b08083e41e2060, 0x4081fc0e2061, 0x37260fe07e02040f2061, 0x36160fe07e03c0102061, 0x1bd7cf407241c00d0051028011c061, 0xdebe6e84620e0068028011c061, 0x1b0b07f03f00cc064, 0x1ca065, 0x12e01e40d2067, 0x3f81c40de067, 0x1ce067, 0xfe06b, 0x4ba22308003c41d00e10500238110070, 0x1b0b0748324152070, 0x22c08003f81f80f20788340160070, 0x2000f907a03c41d80e806c0340170070, 0x2000f907b03d01e20ee07403601a0070, 0x3e00f107583a01a0070, 0x7c02000f107603a01a0070, 0xd483f81f80f207883a01a0070, 0x1b0b07f03f01e0070, 0x542070, 0x37260fe07e03e0102071, 0xa801e2071, 0x1b6707e03c80f8072, 0xfe073, 0x1b0b0748324152078, 0x1b0b07883a4152078, 0x1b9308083c41c2078, 0x1b9307f03f01f0078, 0xfe07d, 0x1fe07f, 0x202081, 0x2a4112087, 0x8b44460fe07783981a00b00548280118087, 0x25c11e087, 0x27c11e087, 0x2bc11e087, 0x31c11e087, 0x33c11e087, 0xf306b83541900c6053026412c087, 0x6b826412e087, 0xeb03d81b00d7069032413e087, 0x146087, 0x4440e806c03401920b805802a4148087, 0x5b82a414e087, 0xd403a01ca0b805b82b4152087, 0x37ae1a907802e0152087, 0x7201e20d806b8324152087, 0x7201d00cd0648318188087, 0x67832418e087, 0x6b832418e087, 0x6b833c18e087, 0x11103c81d40e806c0334192087, 0x8881d00e706c0340192087, 0x3ac0f306f03601ae087, 0x1b80d005e02c014009d04a0238118088, 0x8801a00b00500238118088, 0x88c1a00b00500238118088, 0x114834019a0ad054828011c088, 0xcc03601700a004c8258128088, 0x19806b83541700b5050026412c088, 0xd403a01700b00548298148088, 0x2000f907403601aa0b505682a414c088, 0x7c83941b00cd06482d415a088, 0x10007c83c41aa0c906202e016a088, 0x1f80e404001f20e50708324170088, 0x7201d00d80680324188088, 0x22207403601a00c9063028812408a, 0x33cc08b, 0x88c1b80bc050027412808c, 0x8c41b80bc050027412808c, 0x11e08d, 0x27412a08d, 0x2b413a08d, 0x33413a08d, 0x3d80fc076839013a08d, 0x33415a08d, 0x33cc093, 0x4420f306c0354190094, 0x3a80f306e03601aa094, 0x6a8274132095, 0x36c0f305c02dc14c096, 0x7581ec0d806b834818c096, 0xeb07481ec0f206f035c18c096, 0x492098, 0x6798142099, 0x5c82d4152099, 0x5c82dc152099, 0x7c82e4152099, 0x6c8354192099, 0x6c835c192099, 0x708364192099, 0x7c8364192099, 0x6c835c1aa099, 0x7083641aa099, 0x679813c09c, 0x13e09d, 0x7083741aa09d, 0x3bc0fe070037c1ac09e, 0x70837c1ae09f, 0x67981c20a1, 0x3f81f80f207503981c80a2, 0x6a01e20c905c02a414c0a4, 0x5a82b41520a5, 0x7482e41520a7, 0x3c41620a9, 0x5c82dc16a0a9, 0xfc03e41e80f107083601700a9, 0x3900f106c032418c0a9, 0x7483941920a9, 0x7883a41920a9, 0x4ba0ac, 0x7883b419a0ad, 0x1e108003f81f80f207883a01a00b0, 0x3e80fc07c03d41c80b4, 0x4ca0b4, 0x7c83d41aa0b5, 0x3ec0fe07c03dc1cc0b6, 0x7c83cc1d00d806803241700b7, 0x3f00f907983c41b00b8, 0x8002020fe07e03e01c00c0, 0x9703900e806c03401920c4, 0x7501e80dc06c03541a40c4, 0x6a83341920c5, 0x7683341960c5, 0x3c41a20c9, 0x7083641aa0c9, 0x7c83641aa0c9, 0x7c83641ae0c9, 0x7c83841b20c9, 0x3841a20cd, 0x3c41a20cd, 0x7083741aa0cd, 0x5401f007883ac1d00d0, 0x3c41c20d1, 0x1e60d3, 0x7c83641ae0d5, 0x3f010007c83cc1d00d8, 0x8083841be0dd, 0x8083e41e20e1, 0x1d60e5, 0x1e60e5, 0x11083f81f80e5, 0x11803f81f80e5, 0x1e60e7, 0x11083f81f80e7, 0x11183f81f80e7, 0x22107f03f01e40ea, 0x22307f03f01e40ea, 0x23007f03f01e40ea, 0x1da0eb, 0x1e60eb, 0x1ea0f3, 0x1ee0f3, 0x6bd41fc0fc, 0xdeb6c2c1fc0fc, 0x37ae119, 0x37ae129, 0x37ae12f, 0x37ae135, 0x37ae137, 0x37ae149, 0x37ae161, 0x37ae171, 0x37ae179, 0x440199, 0x45a199, 0x462199, 0x43a1af, 0x4501b7, 0x4381c9, 0x4401c9, 0x4441c9, 0x4521c9, 0x45a1c9, 0x4601cf, 0x4421d3, 0x4421d5, 0x43a1d7, 0x4601df, 0x4381e1, 0x4401e1, 0x4461e1, 0x4501e1, 0x45a1e1, 0x4601e1, 0x4421ed, 0x4381f1, 0x4461f1, 0x4581f1, 0x4601f1, 0x4421f5, 0x43a1f7, 0x4401f9, 0x4441f9, 0x4501f9, 0x4581f9, 0x4601f9, 0x460201, 0x542259, 0x337598f, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x3725b0b, 0xfc06001fc080004, 0x6c2c1f808003f81e407003701a80b4052005, 0xfc06002180fe040, 0xfc06c03241800b805482640fe040, 0x35e9ac7cf308843ac0f3070836019009904381e40b2049, 0x6a6f47d9ba07e03cc1b00c806002e015209904381fc092005, 0xd4de8483320fc07903601900c005c02a413208703f8124010005, 0x3537a3ecdd03f01c20c806002e015209904381fc092005, 0x3537a3ecdd03f01900c005c02a413208703f8134092005, 0x3537a3ecdd03f01900c005c02a413208703f8194092005]
def ts : List Step := [⟨0x7e03201800b805482640fe040,62,0x3e00b300380314038009f01f40154035803b007404d8041805d024e044c0278112035e06b807f8134017c0300014807700f003700d900b60362028c03600d5036002680ba017802f203dc01e8072003406a4021803f013804b00d001a2012606940d38171012802600b901a60348027407a81ab⟩, ⟨0x3f01800b805482640fe040,65,0xe802a6053c05d0139020e06740ca818a030c04dc06d00db00c803f403300990176030c05b006a018201a406c006c018003cc05f00d5026204cc0980132018806b00a28154015c06cc0768094025806840d18097013806800d10093013006940d38171035005e40b901a60348027407a8101033c01ec03901ab⟩, ⟨0xfc06c83241800b805481fc0c205802b8154098040,50,0x5780d901ae03d80a300c3013e0064033000402b0018c07800f30060015c037001000b006a00b9817902e406980d2006d020206800d10093007a00680d48043007e027003d80720356015002701b40130069406080b6034e05c407a809d⟩, ⟨0x7e03641aa0c906002600fe06102c015c080029,33,0xdc011a0054061005701b001f4079801902ac05540d4017302f605c80d301a4013a01b408081ab03400688049801a035201500270098034a069c0b880f5⟩, ⟨0x3f01b20c906002e015207f03081600ae040,29,0x10046002803701b50020016005f01b602e605c80d301a4013a00f400d01a9008600fc04e007b00e406ac02701b4034a069c0b880f5⟩, ⟨0x1f80d906483001700a903f81840b0040,22,0x79805702ae016006000bd036e02700d4017302e406980d2009d00e406ac02701b4034a069c0b880f5⟩, ⟨0xfc06c83241800b805481fc0b0040,33,0x57007202f8079815502b003180dc00f4034006880498098035005cc0b901a60348027401e8072035600680d48043007e027002701b4034a069c0b880f5⟩, ⟨0x1a9bd1f66e81f80d806482e015209804381fc0c005802a8080032005,47,0x51c05900960056040c08b01230046009004f804d011203c00798083028c0004017805600ae015403700530020014805f809802e200000d400f7007a010c01f807b00e4002c0b98172034c069007a806d020206800d1001a⟩, ⟨0x1b0bd1f66301fc0fc07083601aa0c905c02c01520980438180072019,19,0x4140b10114022a04f80818146011203c0079808300e8015802b8055035005c807b8072⟩, ⟨0xfc06483001700a903f81800b0040,57,0x96020c05980c180c0023a047002600cd024004e00a3006300c80350007004a0106021001a8038000c06ec05f01ba027601d806300f402e605c80d301a4013a01b408081a00344024c01e8072035600680d48043007e02700958054009c06d004c01a5034e05c407a81b9⟩, ⟨0x1ac7d1f03f81f80d806482e015209804381840b00380100064010005,43,0x4f009400e702ca06000b48193030400b008d010602a8040c08480e301d40224060002d009601300208063001c00200268035007005c40000124023605cc0b901a600da04040d001a20034067803d8072⟩, ⟨0x372798c15004601fc0fc07a03c41d00d806482e016e0b5054829813007802c0100040005,15,0x5b40b500e5033003c80a10019028c04f809e80e9029a055007680f3⟩, ⟨0x1b0bd0903f01e00e806c02e016e0a904381fc0d0061,8,0xf80410082807f012c02600b900f5⟩, ⟨0x7e03241800b805481fc0b0040,62,0xc2815001c8027c079000d003201f00a3013e002004f405f00e9029605340df015401da05000df8103011203c0079808300ac015c02a8091037a06f00dc81a802e605c80d301a4013a01b408081a00344024c01e801a0352010c01f809c033c01ec03901ab00a801380da0098034a069c0b880f5⟩, ⟨0xd63e84b3180fe07e03c41920b805b82d41520a604c02200b204001c80a4032005,30,0x8b80be013e03c802f800d013c01d003e0146027c04f4074814d02a803b40b88172033c01ec09580c4008e021002a80f3035003c002c81a6⟩, ⟨0x7e03241800b805481fc080039,40,0x22801d804d81bf020a02580e08103011203c0041805600b201540488172034c069004e806d020206800d10093013000680d480f700f601c80d5812b009c06d00d281a702e203d406201c0⟩, ⟨0x1a9b07e03c01b00c905c02a410e07f,31,0x31808c00ec01ae03d805b80b8016c042c0cc018202d603700b2814402c8058c06e80ea012c03d004c01a702e206a00bd0172034c069007a80f7⟩, ⟨0x4900fe07e03a01ca0d806803241800b805802a410e060,5,0x10202d603480b20163⟩, ⟨0x1fc0fc07903a81d00e406c0340192087,4,0x21804f00b58101⟩, ⟨0xdebebd34242a007883ac1920c0054821c0b20400100064010005,27,0x2d8002815200c4026408c8106010004680c2817f032606500c9015c034e069004e81240236068008080f7015c03100aa0145⟩, ⟨0xd6388881fc0fc07983c41920b8054821c0b2019,11,0x18007980c0029c04180cc818302e206a00d300c4⟩, ⟨0x6bd358f9e611187202300f107083601920a904c021c0c00380100064010005,17,0x64001c032c0880034021003f00600143020c01b4080801a01ee05000aa013b⟩, ⟨0x358f9e607e03c41d40c906002e015209804381fc0c005901c0064010005,50,0x8f8126018e03e409b01610252033c080010d0212030005f0060007203cc0a7019a031206200c20181030407200c681c702bc05c00b381c5038804ec06300f4035005cc0b901a601ee04ac02a0098034a069c0b880f5018805000aa0145⟩, ⟨0x3f01920c005c02a40fe040,46,0xa7019a02d6061008d014301e6016803081c9038c05140aa01c3038403100e001a802e406980d2009d0248046c0d001a20126040401e801a0352010c01f809c033c01ec03901ab00a801380da0098034a069c0b880f5⟩, ⟨0x358f9e607e03c41700a903f8164092019,24,0x29c066c0a4018f019e0574079013b017c030007880f3018c016c02e005e00ba031007a017101ea06a00d30140⟩, ⟨0x1b0bcf303f81f80f907983c41d00e106c03401700a904c021c0c00580100064010005,31,0x3801b006401c4048808f019101f006640cd819801cc03940a700d602e605c80368101003403dc0a000ed033c01ec039016402ce05bc0b8013b⟩, ⟨0x6a6f47d9bacc603f81f80f306c030017009803c81800b00490148080032005,27,0x51804100d4009402f80418084006a014805b000300ae009c0d38171034006880b9817802e406980d2003d0034010c01f812b⟩, ⟨0x3537a3ecdd03f01e60f106c03401800b8054826010e07f0300124032005,25,0x1cc01e203cc0e680c601e806a00d3006d020200f4039001a008600fc02a0098034a069c0b880f5039606800d101a4⟩, ⟨0x358fa3e07f03f01e60f106c02e015209804381840b00490100064010005,35,0x670015014e01420224079803c0062011001700780024002406000dc003a007800b00a302e200000d4017302f005c80d3006d020206800d1001a00e405900b3816e⟩, ⟨0xd4de8fb3740fc07983c41b00c005c02a413008703f8124032005,21,0x15d039c03180e780f4034c00f4039001a008600fc02a0098034a069c0b880f5039606800d101a4⟩, ⟨0x6f5f37425904c01600aa0490100064018005,4,0xdc001c0290173⟩, ⟨0x3617a3e07f03f01e20e106a83341700a903000e4052019,11,0x33807900f101e6020c02b8055035004ec0d001a2⟩, ⟨0xd4de8fb3740fc07882e015209804381fc0d00600248080032005,48,0x1fa043805d8121019a02880320037001c01280418084006a00e000301d202b602f80e8813b0016031807a017300da040407b803d0034010c01f807b00e404ac0a0015a016c00980bc0172034c072c0d001a20348069c0b880f5⟩, ⟨0x6a6f47d9ba07e03c81e20b8054826010e07f0248080032005,49,0x16c005402e404480f1017603000188044005c028003b80120012028406e003a0078005805181d300f203b807a00ef01c2069c0b8800002e605e00b901a601ea01b4080803d0034010c01f814001da067803d8072039606800d101a4⟩, ⟨0x358e0fe07e03a81cc0e406c82600c205802480a4032005,16,0x2be03cc05f004400440048060001d003c028c0b881a802e605e00b901a6⟩, ⟨0x1f80c005c02a40fe040,41,0xf3003001e803a81d3018c07540e8016e02ce05900ea01cb013402540e50054009c06d003900f4013806a00b98172034c069004e806d020206ac0d001a2012602600d281a702e203d400d01a9⟩, ⟨0x68fb31811805c82a41300580100064010005,12,0x9602240318141001c020c01a8038000c06800d10092⟩, ⟨0x3c210007f03f01f20f107403601a00b0,4,0x2c005200cd818f⟩, ⟨0x7e03c41800a904c01fc092040,45,0x1d8019e057409d80c601ac017407880be018003cc02d805c00bc03100eb8054009c03d00d4017302e406980d2009d00da04040d581a00344024c04c01a5034e05c407a801a0352075801f019f008600fc04e00ad⟩, ⟨0x6b1f3cc10007f03f01e20e8070832016009904381e40b2049,15,0x6b40c4814803160630067812c0188029c05f00a5018002980b8815d⟩, ⟨0x1af4d63e7983c20fe07c03a01cc0e1068032016c0ad054826410e07902c812405a028,24,0x26c04e8093812a00a005300d6807102fc065c0c481870320062c0c600f70258031002f00be014a03fc06000a6⟩, ⟨0x37af9e612401fc0ec075034019c09a04901c00dc06a005,11,0x1a0037807000c601200128017001805dc0bc001b⟩, ⟨0x1a9bcf309901f80f807883a01900b605682a413208703f816409203801b80d405a005,45,0xb1021e02c007580cc0246051c0ad8013016c07700ed80e001b801cc04401aa012003d80ed01a702f605c807b80ad0258022c06200a800a2017805f00a5018002980b8815d018c029c07980f5035003d00d301a4⟩, ⟨0x353622107f03f01e20e106b83541900ad053026410e04c,12,0x1fc042805a00b50246051c0ad80b6034e05c40ae80ff⟩, ⟨0x6f5f3cc24811603f01e40f106802c00fe079034019c09a04901c00dc06a005,10,0x7200f6011402300ee00f502f6022c0128178⟩, ⟨0xd4de7984420fc07883201600ad053026410e07f03c816409203801b80d405a005,30,0x6e007e03be05f409280490094003001081de02e404b006200a8017c029400d805100bc057406300a701e8069807f80c0014c05c407a81a4⟩, ⟨0xd4de7981f80f106403001720a904c821c0fe05902480dc06a005,44,0x19804e805b01360018049c0248050031805f00f0013f03ba03fc00d814600fa030005f00c600a202a405300a5014e017806200f4034e05c40b900f7012402b4096012e01e604bc07a81a8034c06900a5012d⟩, ⟨0x6a6f4240fc047821c0fe07902c012406e005,18,0x1400aa0144037005d8040010203f407d8042034e05c40ba817802e406980d200f5⟩, ⟨0x6b1f42422007e034019a0b4058026411c08803f81e40ec05802480e006a005,30,0x68815b026a03d8063008f010e037806e0046017c0194008801f00c801f00a301210246043c0c600f402e205d80bd8172034c03d409601a0⟩, ⟨0x1ac7d0907501f80f807a03c419a0b004c823810e07f03b019c0b004901c00d4010005,34,0x4f8151000401f00af00110246039003200c8019403240ad813501d803d806300be011e021801000ab01e805c4092011b034005ec0b900f301ea06a00d3015a⟩, ⟨0x3f01e20c806002a40fe040,50,0x470088015403700f2014902ca06580c401e303c4056805b002703c2022c041808901e604b4097012f03b206a40d001a2012602600d4017802f605c80d301a4013a03dc0d5809203ac00f80cf8043007e0270056809a034a069c0b880f5⟩, ⟨0x361622107e03e01e007f02480e006e035,17,0xdc01be021405e008b01d802b007981a802f405ec0b900a401d405940b400f5⟩, ⟨0x22107e03201800a903f810006e035,58,0xc7011101a003e80a3015b027604e805f015900ce034c06300c000b6031005b0033008a00c80eb8014001e015000d804e025604bc0f300f402e605c80d301a4013a01b408081a00344024c04c001a035203dc0d5809203ac00f804d01a5034e05c407a819f008600fc04e01e5⟩]
def os : List (Nat × Nat) := [(435,0x7e03201800b805482640fe040), (436,0x3f01800b805482640fe040), (437,0xfc06c83241800b805481fc0c205802b8154098040), (438,0x7e03641aa0c906002600fe06102c015c080029), (439,0x3f01b20c906002e015207f03081600ae040), (440,0x1f80d906483001700a903f81840b0040), (441,0xfc06c83241800b805481fc0b0040), (442,0x1a9bd1f66e81f80d806482e015209804381fc0c005802a8080032005), (443,0x1b0bd1f66301fc0fc07083601aa0c905c02c01520980438180072019), (444,0xfc06483001700a903f81800b0040), (445,0x1ac7d1f03f81f80d806482e015209804381840b00380100064010005), (446,0x372798c15004601fc0fc07a03c41d00d806482e016e0b5054829813007802c0100040005), (447,0x1b0bd0903f01e00e806c02e016e0a904381fc0d0061), (448,0x7e03241800b805481fc0b0040), (449,0xd63e84b3180fe07e03c41920b805b82d41520a604c02200b204001c80a4032005), (450,0x7e03241800b805481fc080039), (451,0x1a9b07e03c01b00c905c02a410e07f), (452,0x4900fe07e03a01ca0d806803241800b805802a410e060), (453,0x1fc0fc07903a81d00e406c0340192087), (454,0xdebebd34242a007883ac1920c0054821c0b20400100064010005), (455,0xd6388881fc0fc07983c41920b8054821c0b2019), (456,0x6bd358f9e611187202300f107083601920a904c021c0c00380100064010005), (457,0x358f9e607e03c41d40c906002e015209804381fc0c005901c0064010005), (458,0x3f01920c005c02a40fe040), (459,0x358f9e607e03c41700a903f8164092019), (460,0x1b0bcf303f81f80f907983c41d00e106c03401700a904c021c0c00580100064010005), (461,0x6a6f47d9bacc603f81f80f306c030017009803c81800b00490148080032005), (462,0x3537a3ecdd03f01e60f106c03401800b8054826010e07f0300124032005), (463,0x358fa3e07f03f01e60f106c02e015209804381840b00490100064010005), (464,0xd4de8fb3740fc07983c41b00c005c02a413008703f8124032005), (465,0x6f5f37425904c01600aa0490100064018005), (466,0x3617a3e07f03f01e20e106a83341700a903000e4052019), (467,0xd4de8fb3740fc07882e015209804381fc0d00600248080032005), (468,0x6a6f47d9ba07e03c81e20b8054826010e07f0248080032005), (469,0x358e0fe07e03a81cc0e406c82600c205802480a4032005), (470,0x1f80c005c02a40fe040), (471,0x68fb31811805c82a41300580100064010005), (472,0x3c210007f03f01f20f107403601a00b0), (473,0x7e03c41800a904c01fc092040), (474,0x6b1f3cc10007f03f01e20e8070832016009904381e40b2049), (475,0x1af4d63e7983c20fe07c03a01cc0e1068032016c0ad054826410e07902c812405a028), (476,0x37af9e612401fc0ec075034019c09a04901c00dc06a005), (477,0x1a9bcf309901f80f807883a01900b605682a413208703f816409203801b80d405a005), (478,0x353622107f03f01e20e106b83541900ad053026410e04c), (479,0x6f5f3cc24811603f01e40f106802c00fe079034019c09a04901c00dc06a005), (480,0xd4de7984420fc07883201600ad053026410e07f03c816409203801b80d405a005), (481,0xd4de7981f80f106403001720a904c821c0fe05902480dc06a005), (482,0x6a6f4240fc047821c0fe07902c012406e005), (483,0x6b1f42422007e034019a0b4058026411c08803f81e40ec05802480e006a005), (484,0x1ac7d0907501f80f807a03c419a0b004c823810e07f03b019c0b004901c00d4010005), (485,0x3f01e20c806002a40fe040), (486,0x361622107e03e01e007f02480e006e035), (487,0x22107e03201800a903f810006e035)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 435 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x17c0ad056228914409fc4e4227112088c44021f10f085842821010608003cc18a0c4861c28614009e84f026c13509704ac25411408284041f80d306702fc17a0bc05c0288132092047823411208604282100fe07c03a01cc0e406e032012809204702180f0062029 else (if page<2 then 0x4d9a5d52c495e48aa33d1988ca46122d1136898420204cfd87e03da1e80e9271a36e9b58da8678331993cc5c62130917c4bd45e42f09748ba05cf2e71714b585a42b895acad05522a59518a4a4f727792808e645822b90e086842220a0fe07b43d81e88f1472637d else 0x7c43dd9ed6f1476cbb15d48e727373989c88e3e713b88dc40e1d708b7a1bccde06e9b73db8adc16de36e1b6cdad6d636a1b18d786b933a59d0ce564731ed8f0c1f5f0af657b0bd75c0adc96d6b4e5a32d1167eb3558e2c3560cae4570ab815a4aca5642a6d4309f1)) else (if page<5 then (if page<4 then 0x98d4c4661d30c9854c1a60b2f59754a024f327292fc95a49f24e916c89a44920d900c7ea3db1ea8f3c77e3931c18d0c60e2a111f88bc4561f90d5850427e13508f83fc1b60cf05a82bc14208d04482040aa045018809c04a00d005800bff1f8afba7ccbe5df26f8c else 0xb0cd7aabab5aaacf55daac5558aa1d4e2a5d52da9654aea55529a89543ea1d502a7a530e97d4b6a44d1fa8f3465a0ad02a80f4059ff4ff67df3ec9f44f827653ac9d3ce9a74539d9c94e4271137b9bd4dda6e336a9b34d866bf35e9ae4d526a134f9a34d0667f33c) else (if page<6 then 0xcb9e55b2ab952c9f64ab2238d2c53627f12587ec35e15b0ab84ac24e0db069833c1860bf03d81dc0de04b02380fc05dfdefcf7dbbe3df0ef717b2bcede6ef35782bc0ddfeefd77cba3dd02e6d734b8edbced996c9b605ac6d6169db3fd9becb5657b27d90ec6b633 else 0x6e7f73db9cdc86e2f705b80dbaedd36e7a42d1de8eb473a38d1ae8d3467a32d15e88b433a13d096847421a0fd04680f403a00cff67f33e39e9cf4679f3cd9e5cf2678f39d9c9ce1e70735d9adcd666af355988))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6728 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6728 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6728 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6728 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6728 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6728 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg384 : ∀ k : Fin 41, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 6728 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 425) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6728 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (i)-0) := by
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
  · by_cases hh320 : i<320
    · by_cases hh256 : i<256
      · have h := origin0Pg192 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
      · have h := origin0Pg256 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
    · by_cases hh384 : i<384
      · have h := origin0Pg320 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
      · have h := origin0Pg384 ⟨i-384,by omega⟩
        rw [show 384+(i-384)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6728) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg425 : ∀ k : Fin 10, 7012 ≤ seedRef (425+k.val) ∧ seedRef (425+k.val) < 7072 ∧ seedMask (425+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh6) (seedRef (425+k.val)-7012) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 425 ≤ i) (hi : i < 435) : 7012 ≤ seedRef (i) ∧ seedRef (i) < 7072 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh6) (seedRef (i)-7012) := by
  have h := origin6Pg425 ⟨i-425,by omega⟩
  rw [show 425+(i-425)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 7012 ≤ i) (hi : i < 7072) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh6) (i-7012) := by
  simpa only [show 7012+(i-7012)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt6 (i-7012) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7072, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State6) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs425 : i < 425
  · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
    have v := h (seedRef i) (by omega)
    rw [origin0Lift (seedRef i) lo hi, ← eq] at v
    unfold seedMask at v
    rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
    exact v
  · obtain ⟨lo,hi,eq⟩ := origin6Eq i (by omega) (by omega)
    have v := h (seedRef i) (by omega)
    rw [origin6Lift (seedRef i) lo hi, ← eq] at v
    unfold seedMask at v
    rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
    exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 53 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh7) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 53, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh7]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State7]
  by_cases h : i<7072
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7072 < 53 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7072) hj
    change Sat f (wantedMask (i-7072))
    rw [q]
    exact outGood f good _ hj
