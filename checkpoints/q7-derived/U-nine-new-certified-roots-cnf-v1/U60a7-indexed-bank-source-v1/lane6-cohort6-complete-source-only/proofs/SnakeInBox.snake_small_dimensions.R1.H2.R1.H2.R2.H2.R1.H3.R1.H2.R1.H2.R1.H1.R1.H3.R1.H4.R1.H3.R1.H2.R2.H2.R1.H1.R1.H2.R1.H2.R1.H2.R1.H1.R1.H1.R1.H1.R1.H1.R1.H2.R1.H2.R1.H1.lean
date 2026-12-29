import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0xe005, 0x6f5c08802400a0030010005, 0xdeb892008803500a0030010005, 0xdeb89200ca05501a8030010005, 0x6f5c0880350168050010005, 0x19e608c02600700350100058010005, 0x6f5c09e04d0178080010005, 0x1bd7d7a6a6c1a80cc01a8090010005, 0x6f5c0aa04401a80b4010005, 0x54012005, 0xd8583f81f80ea07302a00700290120050018005, 0x37ae24803481240700350100064018005, 0xdebe6e80aa0440120064018005, 0x6f5c0880350148064018005, 0x7401a005, 0xb401a005, 0x6f5c0a002d014808001c005, 0xdeb82a00ca03801680a4028005, 0x37ae04401680a4028005, 0xe806402a005, 0x1a806402a005, 0x2a806402a005, 0x1a807402a005, 0x2a80d402a005, 0xdeb83a01b00cd05481c4030005, 0x6f5c09a04901a8090032005, 0x37afaf4d6383941920c501680a4032005, 0xf004001e40e206502480c0032005, 0x46005, 0x4a015006701c00a4048005, 0x1680a404a005, 0x1a80a404a005, 0x2a003480a404a005, 0x1a80b404a005, 0x12400d404a005, 0xa804b012803380e0052005, 0x66302300980308154070005, 0x6f5f3cc0a804c0154088005, 0x2a813408a005, 0x35e9a9b06a033008a005, 0x1ac8d4d85201c20d1034019c092005, 0x28c066027012008e006, 0x10e831814c096047022010e006, 0x1d00d806483181880a604b023810e006, 0xdeb84040e20610100038018008, 0xdeb813c09a030010007c018008, 0xdebe84811e0870280080018008, 0x8c02600ae0380100064028008, 0x347c11805b02d00b00570100064028008, 0xd1f04601f20b9054807c028008, 0x9402a00d00300148098048008, 0x4a015006801c00a4048008, 0xd1f04a01f20b904c80bc048008, 0x679823009803c8154070008, 0x290110048014009, 0x198e0248048014009, 0x1e009, 0x66e8032009, 0x42009, 0x66e8052009, 0xa2009, 0xdeb82a40c2009, 0x337400b, 0x4200d, 0x11a00d, 0x6f5c0bc03e010007c02c00e, 0xa703380dc05e028013c08c00e, 0x13c03e00f, 0x11e00f, 0x3374013, 0x6f5c0b8035016808003a014, 0x9a02d007803801a80c8048014, 0x9a02d00e803c01c00d4048014, 0x13405a01e40ca03c01c00d405a014, 0x12a015, 0x6f5c0ae04f01f008003e016, 0x4d80ec03e01c00dc04c016, 0x4d80fe06701c00dc05e016, 0x5580ec05e02c015c08c016, 0x5580ec05e02c015c0a4016, 0x4c8164032017, 0x2b80dc03e017, 0x12e017, 0xcf306601b00b805a821c044018, 0x1a3e0cc036017008804380e4052018, 0x1a9c0600260080018, 0x45a0d806802c014009904a023010e018, 0x3a01b00d006482e01600a004c823010e018, 0x1b00c605c029814009904b023810e018, 0x7403601920b804c823c10e018, 0x11883601700b5050026410e018, 0xcc036014009904b0250110018, 0x3e41e60e806a82e0132018, 0x6798142018, 0x492018, 0x1a9c06000e8042019, 0x1c80d4052019, 0x1c80dc052019, 0x3c80e4052019, 0xdeb82000f20710338124070019, 0x308164092019, 0x3c8164092019, 0xb0038010007f030815c0a0019, 0x3c81640ae019, 0x348017805b02d010007903b01a00b0019, 0x3c81840b2019, 0xd7a6b1c3900d8068033c19a0c904401e40b2019, 0x679803c01c, 0x679813801c, 0x1e80d405a01d, 0xcf3028813c01e, 0x4d80ec03801b809804201f, 0x3f80fc06e01f, 0x3f817c0ae01f, 0x1cc0e40700300074021, 0x67980c2021, 0xcf36634144022, 0x684825c0ae03f813c06e026, 0x6f5c0ec06e034019c08c026, 0x3380bc052027, 0x1f80dc066027, 0x19c08e027, 0x1a40ce027, 0x14e027, 0x4620e8068031c15a0a9050021c05a028, 0x6798150028, 0x4b2028, 0xb803c00e206502780bc05a029, 0x960062029, 0x1c80dc06a029, 0x3c80e406a029, 0x3c81a40ca029, 0x3c81a40ce029, 0x36160fe07e01c40d2029, 0x4ba02c, 0x5c01e007f038819409202d, 0x5c010007103701a009a02d, 0x3881b409a02d, 0xa804c8258124033809802e, 0x8b01d60c0057827810e02e, 0x34241ae07582a410e02e, 0x6b81dc0af055029811c02e, 0x684815c02e, 0xa804c8258124033819802e, 0xb803c0100071034019409a030, 0xa800e2031, 0x6d943680fe06a82e016a0b205682640f0034, 0x68f8168034, 0xbc02000f20760308154070035, 0xbc02000f20760388194070035, 0x3c81d40aa035, 0x68f816c036, 0x3f81e40ee037, 0x5e010007903b01940b0038, 0x1b670bc02000f206f03681a00b0038, 0x5e010007903b01a00b0038, 0x5e010007903b01d00b0038, 0x5e010007903b01d00d0038, 0x172039, 0x1a9cd1f830008003a, 0x6a7348203a, 0xfe03b, 0x6f5c10007f03b01b80bc03e, 0x6b2018e0c00438138090040, 0x1a9c0640300090040, 0x66ec180040, 0x6a68180040, 0x1a40ca045, 0x18a045, 0x18e047, 0x1c40a2049, 0x6e4c1f00f007303900d2049, 0x1ac707c03c00d2049, 0x2c4152049, 0x192049, 0x3920e106c035c1aa0d006683100c004c, 0x2000f107403341920c4056821c0e004c, 0x6c035419a0c9047822010e04c, 0xd646a6c19804c, 0x1c40a204d, 0x35e9a9b070837c0ac04e, 0xeb074036019e0c9063023811004e, 0x7381dc0d7067832413e04e, 0xa804c8258124033015c04e, 0xd646a6c19c04e, 0x3f817c0ae04f, 0x5c01e008003881a00ce04f, 0x3f81bc0ce04f, 0x3f81c40de04f, 0x12405c010007103701b00d0050, 0x5c01e007f03881b00d0050, 0x5c01e008003881b80d0050, 0x1c40c2051, 0x2020f907983c40c2051, 0x1ac8d4d87201d00d806a832410e051, 0x1a2051, 0x22107a03c81b80d806b0354188052, 0x5480a8053, 0x1a6053, 0x1af4d6387201d00d0064821c0ac054, 0xd7a6b1c1a8054, 0xd7a6b1c1ac056, 0x3c81840b2057, 0x67982020f907883640c2057, 0x1ae057, 0x3c81d40d2059, 0x4081e40ea059, 0x35e9ac706b03500f2059, 0x1b2059, 0x1ba05d, 0x1b0b07e03800f8060, 0x25c12402e4132060, 0x4460e106c03581aa0d0067028013a060, 0xf003841bc0dc06c0340140060, 0x25c12403e4172060, 0x1b0b07f03f01c0060, 0x1b0b08083e41e2060, 0xa802e007903881b80d0061, 0x4081fc0f2061, 0x37260fe07e02040f2061, 0xdebe6e84620e0068028011c061, 0x1b0b07f03f00cc064, 0x1b93db36c2c1c807c03881bc0d4064, 0x2c40e0064, 0x1ca065, 0x12e01e40d2067, 0x3f81c40de067, 0x1d2069, 0xfe06b, 0x1e20eb07403601920b0050023010e070, 0x4ba22308003c41d00d00500238110070, 0x4ba22308003c41d00e10500238110070, 0x25807c83cc1e20e10668324160070, 0x3e00f107583a01a0070, 0x7c02000f107703a01a0070, 0x1b0b07f03f01e0070, 0x542070, 0x37260fe07e03e0102071, 0xa801e2071, 0x1b6707e03c80f8072, 0xfe073, 0x1ea075, 0x1b9307f03f01f0078, 0xfe07d, 0x1fe07f, 0x202081, 0x2a4112087, 0x324112087, 0x74036019e0c90580280118087, 0x11183841a00cd05682a411c087, 0x25c11e087, 0x27c11e087, 0x37c0fe06002fc11e087, 0x31c11e087, 0xa804c8258124033011e087, 0x33c11e087, 0x3dc0fe077839811e087, 0x5b826412e087, 0x6b82dc12e087, 0x31c12e087, 0x43a0c6053027c132087, 0x4620de05f027c132087, 0x3cc1d00d70680324132087, 0x146087, 0x5782a414e087, 0x6f81fc0c005f82a414e087, 0x7382a414e087, 0x7201e20d806b8324152087, 0x67832418e087, 0x6b832418e087, 0x3900d706a8334192087, 0x3ac0f306f03601ae087, 0x8801a00b00500238118088, 0x8c41a00b00500238118088, 0x25812408c41a00a9050027411c088, 0x11483c419a0b0056828011c088, 0xcc03e41aa0b5050026412c088, 0x7201b00d00648318188088, 0x7201d00d80680324188088, 0x7a03841aa0d2066832418c088, 0x7201d00d8068032418c088, 0x22207403601a00c9063028812408a, 0x33cc08b, 0x2b413a08d, 0x3a80f306c035413a08d, 0x3901c407403901b00d4068032415a08d, 0x33415a08d, 0x33cc093, 0x7501e80d806a8348188094, 0x3a80f306e03601aa094, 0x6a8274132095, 0x6d817c0b805b82c814c096, 0x36c0f305c02dc14c096, 0x7581ec0d806b834818c096, 0x492098, 0x6798142099, 0x5c82d4152099, 0x5c82dc152099, 0x7c82e4152099, 0x7c82e416a099, 0x7201f20e80680324188099, 0x6c8354192099, 0x708364192099, 0x7c8364192099, 0x679813c09c, 0x37414209d, 0x5f82dc15e09f, 0x6f835c19e09f, 0x70837c1ae09f, 0x67981c20a1, 0x4b20a8, 0x3c41620a9, 0x7c82e416a0a9, 0x7c82e416e0a9, 0x3900f106c032418c0a9, 0x7883a41920a9, 0x7c83a41920a9, 0x1d60ab, 0x4ba0ac, 0x3c41620ad, 0x3dc0fe07803bc1cc0ae, 0x7c02000f107583a01a00b0, 0xf804001e20ee07603a01a00b0, 0x6c81680b3, 0x6c816c0b3, 0x3e80fc07c03d41c80b4, 0x4ca0b4, 0x7c83cc1d00d806803241700b7, 0x3f00f907983c41b00b8, 0x7e02000f907b03d01d00b8, 0x3900e806c032418c0c4, 0x7501e80dc06c03541a40c4, 0x8841e80dc06c03581aa0c4, 0x6a83341920c5, 0x3841a20c9, 0x3c41a20c9, 0x7c83641aa0c9, 0x7c83641ae0c9, 0x7c83841b20c9, 0x7c83c41d20c9, 0x7083741aa0cd, 0x7481ac0d3, 0x1e60d3, 0x3f010007c83cc1d00d8, 0x8083841be0dd, 0x8083e41e20e1, 0x11083f81f80e5, 0x1e60e7, 0x11083f81f80e7, 0x22107f03f01e40ea, 0x22c07f03f01e40ea, 0x1da0eb, 0x1de0eb, 0x5420f0, 0x1ea0f3, 0x1ee0f3, 0x6bd41fc0fc, 0xdeb6c2c1fc0fc, 0x37ae119, 0x37ae129, 0x37ae12f, 0x37ae135, 0x37ae137, 0x422147, 0x37ae149, 0x37ae14f, 0x420153, 0x37ae157, 0x37ae161, 0x37ae171, 0x37ae179, 0x438199, 0x440199, 0x444199, 0x450199, 0x45a199, 0x43a1af, 0x4461af, 0x4521af, 0x4421b3, 0x4421b5, 0x43a1b7, 0x43a1bf, 0x4421c5, 0x4381c9, 0x4401c9, 0x4441c9, 0x4521c9, 0x45a1c9, 0x4601c9, 0x43a1cf, 0x4421d3, 0x4421d5, 0x43a1d7, 0x4461e1, 0x43a1ef, 0x4401f1, 0x4461f1, 0x4521f1, 0x4581f1, 0x4601f1, 0x4421f5, 0x4401f9, 0x4501f9, 0x9704b0248, 0xa844b8248, 0xa804b8258, 0x542259, 0x337598f, 0x34259e7, 0x347da13, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x36c9b0b, 0x3725b0b, 0x6e4f6160fe07e03e00e2069, 0xfc06001fc080004, 0x6c2c1f808003f81e407003701a80b4052005, 0xfc06002180fe040, 0x7f03f01e20e806c035c192099049022810e070, 0xe483a01b00d006482e01600a004c822010e018, 0x1b93d1f03f81f80f307403601a00c905c00e4052019, 0x1fc0fc07903a81d00e406c0340192087, 0xdebebd34242a007883ac1920c0054821c0b20400100064010005, 0x1f80c005c02a40fe040, 0x68fb31811805c82a41300580100064010005, 0x3f01e20c806002a40fe040, 0x22107e03201800a903f810006e035]
def ts : List Step := [⟨0x11083f01900c005481fc080037,30,0x32809b0130015407680ab01e404a009c0093035a027c05081a002e4059404f01aa014806700cf016401d606b00ce819b014c05680ae00f4⟩, ⟨0x8841f80c806002a40fe040,40,0x1340378032801b017e02f802a80ed015603c80948139012e06b80ae015a01e6039004f80a1034406800b8817202ca02780d5009102c202a807581ac033a066c05300a4033806780b200f4⟩, ⟨0x1fc0fc07803001720b70548124080005,20,0x1ba018c00d805501da03c80948139033806780b201a002ca027804880eb033a066c0530161⟩, ⟨0x3f01900c005482600fe040,61,0x11e0164044001400dd003200b800580870042003c049813e010c04d409c00d601a403c803200650356017c02a812601e606800b3016c02e2059403a01070332066804f80a10038068807b01a4013c06a801b8198008a00f805280ad015403ac0d6019d03360298052019c033c059007a01af⟩, ⟨0x1f80c806002a40fe040,34,0x6e80e2012a02fc04c009301da02b00790128025406c404b81b0015403ac0d600a4013e02840ce019e02c806880d0017102e405940ce819b014c03d004f01aa⟩, ⟨0x3f01e00c005482640fe040,57,0xc4015e06040630156022a045c0a681540164034805980c30146036405f80c80174038804b00f101a0037404e809b012a0260049809701da06840790128025204a8079809f014206700cf0164034005c40b9016501ec069004f01aa015c06c80b080eb033a066c05300f4⟩, ⟨0xd7a6a6c2e00f0070835419208804001fc0f2071034019c0b2019,16,0x15e01a80a680b2016602e005f80ba01c4067806800690192019c0cd814e⟩, ⟨0x35379e607e03e01e00c904c022010e07f02c80e0032008,31,0x2bc087014d0164024006e81b4029c032406900c800ce01a401a80ed034203c8079819e02c806800b3017102ca0244075819d033603d00b080d0⟩, ⟨0x1f80f006002a40fe040,64,0x16c02e00a0007503160618084010a00f60600015814a0150000407d800e021a01b803580c900a400c401780050028008804b8093027804e409c01b501a006ac01c805f00aa04980d980a5000005980b40165033a066c0530074020e06640cd009f014206700cf016401e800700d100f6034802780d501b2⟩, ⟨0x6a6f47c0fc07c83c41920b9054826010e07f0100064010005,47,0x43c0d40133016a02e003a810800f600a80c4815a0300060407d810b021a01b80648052006200bc0028014012e024c09c8138033c0590000016801ec02780a7813b01a006ac03a01070332066800e016602ca06740cd80f4⟩, ⟨0x35361d607f03f01d00e407083601a00c9044021c0ac04e,11,0x6a008780b501fe02d005c019e021a03240b2019b⟩, ⟨0x1a9bd0908843c01d60d703f81f80e106f03601ae0d506802a410e0600278080010005,14,0x300b2011805500ae80d5021e06780b20165033a066c09a8199⟩, ⟨0x1bd7d7a68484902310d703c41d60d506483001520a004e821c0b204f0200080032005,14,0x5880b2022400180cb808c0352067805300f6029e00e405280d0⟩, ⟨0x1f80c005482600fe040,67,0x3e80888125023805580b181a8037404c009a01b9037006280bc018902b406200868135030406140c001810192034806380c800ce01a401a80f2036e03400d5803900be015409300f3014a06800b30165033a066c0530074020e06640cd009f014206700cf016401e800700d100f6034802780d50137029e04ec0db01b2⟩, ⟨0x3617a1207e03e01e20d806b832416c0b4054826410e07f01c00dc06a019,34,0x2680dd00a0023004a806802f205740c080ed03420464083010b034a0434050019c033c0590050811f023406640b5017202ca041c0a7813b013003c807a01a0⟩, ⟨0x358fa3ecdd03f01f00f106c03241800b605a02a413208703f80e0032005,20,0x60019c06481bc002800e402f80a1033806780b2019a02cc059407900f40340067404b8093⟩, ⟨0xd8583f81f80f803b01c40b0038,7,0x26c07681a102e4059407901a0⟩, ⟨0x1b0b12407241f80f107403981a00b9050026411008704081fc0f2070,13,0xe70200034c06900ea01b403d407980f4031606000c68182⟩, ⟨0x6b1f3cc1d407f03f01e80d8069026410007903b01600700350100050010005,20,0xd8011809100d10240052c0540004010c0320070809601ba027004c809b02c805c80b2819d⟩, ⟨0xd63e79849022107e03e01e20e806c03581920b905a026411008703f81d80b00350100050010005,24,0x802a0043011601a606fc06d01c0028a05540ae015a0322061c0c40165029e049c07901a0037c02780ce80f4⟩, ⟨0xd63e7984900fc07883601ac0c905c82a413208703f81d80b00350100050010005,19,0x1000010110015003f408b013a030207040b2819d01e803d809b814f027604a80938128⟩, ⟨0x6b1f3cc24807e03c41b00c905c82a413208703f81600ae03701a8080010005,29,0x16b005205b803c80c5009c0130025804f00a201c4038006b002c005c0e1000002d405bc0b2809e015c0260079012a01e806800ce80cc⟩, ⟨0x35e9ac7cf305581d00e106c03401920b0056828010e07f03b01800b005701b80d402a005,17,0x1190152035002700f800a201c408d806b00d8032000b0017023e046808380cc⟩, ⟨0x6b1f3cc24807e03c41b00c906002e415209904381fc0b005701b80d4010005,68,0x20a04240ac010401cc01b807f014c00de045c064007a00f801f804b00dd0346027004c809b037e05140aa817e02b805680c88187030406140c00181022c02a000081c4027c021806980d200e600fc0e180f302c805a80b7817202ca041c07b0137029e04ec09381460250008806600ec037c026007901a0025402780ce80f4⟩, ⟨0x34242a0132096049012e07883841b00c906302b415209f04c821c0fe037,16,0x16e01d4084007b020803e40c001190274047c08d0199020e053c09d80fb⟩, ⟨0xfc06c030015207f02c015c08001e,62,0x2100bb0172043005180a9038c0374024806d00dc01ac0b4016902da041c057014601d806f804c00f2034000e001e000900fc00ec06900f3010c04f8069803d038a024c04b8199033405940ce805e037a04a0094812a036c06c804f01aa0348066c05301a2013e02840ce019e02c803d005281bb⟩, ⟨0x7e03601800a903f81600ae040,35,0x104028807100e0071c01d0038038a06640cd0165033a025c049805e037a04a0094812a037606d80d9009e035406900cd80a60344027c050819c033c059007a00a5⟩, ⟨0x1d00e106c03581aa0d006482c015a0a004e826412408a044021c0c0018,9,0x10300b604640ba80d401f0046c0910107⟩, ⟨0x6f5f5900c7060021c10007f03b01a00ce057024010006e033,7,0x1e003b00a2017602e405180a9⟩, ⟨0x3f01b00c005481fc0ae040,77,0xbd01c4022405980b201d803e40e30119039401f80d180dd019c03340248047009001b400b00fb00d804c00e4813e010c034c06900ca019e072006600f3023e04680b4016902e2059408380f6015c04dc0a7813b024e06640cd01460130025c07901a0033a008802f01bd025204a80db01b2013c06900cd80a6014a06880498128037606a804f80a1033806780b200f4⟩, ⟨0x1f80d806002a40fe040,57,0x88010c03780ad00b2032a03bc0c08095003003b40d080ee020c042c0d280c9039601780de80f301e0039005281a2023e04680cc819a02e205c80b281a4013c053c09d81b60364024c0940098012e04a404f80a1033806780b200f2025406ec0d500f4034006740cd80a6⟩, ⟨0xfc06002a40fe040,30,0x4a00db0190035c096812e03980260049809701e404a0094812a037606c804f01aa013e02840ce019e02c806800b90165033a066c05300f4⟩, ⟨0x1b0b07f03f015007901a80a4010005,8,0x1060374019801d0104059c0b2801f⟩, ⟨0x3f01920c005a01fc080038,71,0x1c8074015b005a023c045015e017000d0072805601f0015c08d806b00d8054002e805500bc005802500c8001a04fc0088008001e04f8043014f032c03ac07600a701c0021407180dd006600740b381650348020009b0146003e03c80e70093006c0070022803e014a01f40cc819a013e02840ce019e02c807340d100f4034006740cd80a6⟩, ⟨0x1b0b11087c01fc0fc07c83541920b804c81a4052018,7,0x3a40a7815d01d6017004280e3⟩, ⟨0xd646a6c45217007c83c41d60c9056828011c08803f81a009e02d,13,0x88017803d405900e90284044c09f8153029e06380af8160⟩, ⟨0x3f01920c005a01fc0ca040,74,0x46808e00fe03ac0e880a300b004f40b000fc02ba048c092007b00640740064000302ce05c40b28080015c007c02e8101012e020409f000f010c065002f013602f406380bb017e02fa05cc0a1817b02e80150097805501e4073801b001c008a00f805281a2034006740cd80a6013c03dc0d20060039e024c03e81cd0332066804f80a1033806780b200f4⟩, ⟨0x68484582210db03f81f80c005c02dc164096043819c052027,8,0x11604c80ae808e0246049003b807b⟩, ⟨0x1f80c906002d00fe040,63,0x44c00380df01d601640e8008501c600c80e980dd03a4050c0be818e02f605dc0b9817602e8015009f0101025e065004b805d00aa01780408060013c073c07901ce003e024c0d0016702ca06740cd80a6010004d801b007d039a06640cd009f014206700cf016401e800700d10045007c029407b81a4⟩, ⟨0x8841fc0fc07c83c41d00c905c02dc16a0ad050026410e070,16,0x22804740bb8184031e0394074815d028e040407b814f027e05fc0ad012f⟩, ⟨0x6e4f6cba3e12c08842500fe07e03c41920b805a826410e070034819c052005,27,0x4740490057034c02040308144012e075409780f20046021007b80e3029e04fc09f019601d8049c0cc819a02f605f00bf815a⟩, ⟨0x1af4d6387101d00e406c03501a00c905c02c015a0a004c821c02a005,6,0x8e8057034c005406400f7⟩, ⟨0x358fa3e12c08841fc0fc06482e016a09904381a4052005,38,0xc801d000b4003404901d702880754097801201e4029c04180dd03ac05680bf817c02f605900cf81a002ce0594071814f001e021809f813e032c03b00758085033a049c0cc819a⟩, ⟨0x6b1f3cc1f80e406601fc0fc07c83c41d40e806482e016a09904380b4052005,11,0x6a000d0053029004b00978164003805940ce814f⟩, ⟨0x36160fe07e01e40d2029,3,0x3740420083⟩, ⟨0xd63e8f84b00fe07e032416a09904381a4052005,21,0x1d901d206480c6018102e8076009581990334038c0a780eb010c0658076008501e407680d0019d⟩, ⟨0xd4de79b3740fe07e03e41d00d906482b410e0700120064018005,17,0xb0004c009c05400cb0018032406b80c802a205480a8016402ca03ac0ce819b⟩, ⟨0xdebebd33cc1c807403601a00c906002a013008702000b4040005,20,0x20010c061006b0190004c01280120150028c08b01180336029803e80ae01ee01540ce019e⟩, ⟨0x1f80c906001fc0d2040,70,0x98806c024203700640013009400b8012000a018203600ac809e02ae05200ae80e9032606340ae0188030606080c2818103ba077002f805503b603c80ed000f027c02180a78020032c03ac076008501c606800b30165033a066c0530074020e069009b003600fa07340cc819a013e02840ce019e02c803d000e01a2008a00f805281d4⟩, ⟨0x347c0fe07e03c41920c0054026010e07002000e4040005,33,0xe9031a05740c10181034e07740ee00a502ca04f8007801e010c06500930136013c053c0a980f200c401540ce019e02c801f40cc819a034006740cd80a6⟩, ⟨0x37afaf4d6388742020f9078832416e0a604381fc0e202000c8030010006,14,0x150102021a03240330044018000b006c015901ea06740b800f7⟩, ⟨0x358e1c907e03e41e20c905c02dc1600a604381fc0e202000c8030010006,18,0xa4816302c405740a081e0032606340c18182030006040b20165033a03d00a78153⟩]
def os : List (Nat × Nat) := [(430,0x11083f01900c005481fc080037), (431,0x8841f80c806002a40fe040), (432,0x1fc0fc07803001720b70548124080005), (433,0x3f01900c005482600fe040), (434,0x1f80c806002a40fe040), (435,0x3f01e00c005482640fe040), (436,0xd7a6a6c2e00f0070835419208804001fc0f2071034019c0b2019), (437,0x35379e607e03e01e00c904c022010e07f02c80e0032008), (438,0x1f80f006002a40fe040), (439,0x6a6f47c0fc07c83c41920b9054826010e07f0100064010005), (440,0x35361d607f03f01d00e407083601a00c9044021c0ac04e), (441,0x1a9bd0908843c01d60d703f81f80e106f03601ae0d506802a410e0600278080010005), (442,0x1bd7d7a68484902310d703c41d60d506483001520a004e821c0b204f0200080032005), (443,0x1f80c005482600fe040), (444,0x3617a1207e03e01e20d806b832416c0b4054826410e07f01c00dc06a019), (445,0x358fa3ecdd03f01f00f106c03241800b605a02a413208703f80e0032005), (446,0xd8583f81f80f803b01c40b0038), (447,0x1b0b12407241f80f107403981a00b9050026411008704081fc0f2070), (448,0x6b1f3cc1d407f03f01e80d8069026410007903b01600700350100050010005), (449,0xd63e79849022107e03e01e20e806c03581920b905a026411008703f81d80b00350100050010005), (450,0xd63e7984900fc07883601ac0c905c82a413208703f81d80b00350100050010005), (451,0x6b1f3cc24807e03c41b00c905c82a413208703f81600ae03701a8080010005), (452,0x35e9ac7cf305581d00e106c03401920b0056828010e07f03b01800b005701b80d402a005), (453,0x6b1f3cc24807e03c41b00c906002e415209904381fc0b005701b80d4010005), (454,0x34242a0132096049012e07883841b00c906302b415209f04c821c0fe037), (455,0xfc06c030015207f02c015c08001e), (456,0x7e03601800a903f81600ae040), (457,0x1d00e106c03581aa0d006482c015a0a004e826412408a044021c0c0018), (458,0x6f5f5900c7060021c10007f03b01a00ce057024010006e033), (459,0x3f01b00c005481fc0ae040), (460,0x1f80d806002a40fe040), (461,0xfc06002a40fe040), (462,0x1b0b07f03f015007901a80a4010005), (463,0x3f01920c005a01fc080038), (464,0x1b0b11087c01fc0fc07c83541920b804c81a4052018), (465,0xd646a6c45217007c83c41d60c9056828011c08803f81a009e02d), (466,0x3f01920c005a01fc0ca040), (467,0x68484582210db03f81f80c005c02dc164096043819c052027), (468,0x1f80c906002d00fe040), (469,0x8841fc0fc07c83c41d00c905c02dc16a0ad050026410e070), (470,0x6e4f6cba3e12c08842500fe07e03c41920b805a826410e070034819c052005), (471,0x1af4d6387101d00e406c03501a00c905c02c015a0a004c821c02a005), (472,0x358fa3e12c08841fc0fc06482e016a09904381a4052005), (473,0x6b1f3cc1f80e406601fc0fc07c83c41d40e806482e016a09904380b4052005), (474,0x36160fe07e01e40d2029), (475,0xd63e8f84b00fe07e032416a09904381a4052005), (476,0xd4de79b3740fe07e03e41d00d906482b410e0700120064018005), (477,0xdebebd33cc1c807403601a00c906002a013008702000b4040005), (478,0x1f80c906001fc0d2040), (479,0x347c0fe07e03c41920c0054026010e07002000e4040005), (480,0x37afaf4d6388742020f9078832416e0a604381fc0e202000c8030010006), (481,0x358e1c907e03e41e20c905c02dc1600a604381fc0e202000c8030010006)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 430 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x1a48be059a2cb1620af45782b715a0ac44e425a12b094043c21910a88003da1e50c205ec2e814e09a84b825011907a83381960ca06303141800bf053026c12408f046022410c08504201fc0fa07703881bc0ce06303101700aa052026812408203c01b00c8062029 else (if page<2 then 0x42121010767ec3f29f84fc07db3e09efcf6c74938d1bf4d0a678334998cc5c62130917b0bd45e72f21778ba45d02d115c4ad65682a91494a4652027b93749a24cb264932094048523f91cc8be45d229114089044221d10e07f03ef1f40f787a23c51cc8e1c6d2361 else 0x78a3c45e1eef17753ba1dc8ed976a3b49d76e9c7393989c2ee11705b7a1bccde16f036b5b18d726b733a19cac7b63c31a983ebe15c0adc969cb485a32d0567eb1c5832b795a4ad056429f94aea4250d28613f89f14f6a76534299d4ca25891fa8f1476a1bd0d8869)) else (if page<5 then (if page<4 then 0x9874c3661930b9834c166092f69764baa501279939497e47922d913489241b2018fd47b23cf1b68c1c60a2ff15089dc45e22b0fc86dc35e1ab0a0847c2320ef06d833c15e08902080e3ff1f8afba7dc3ed9f64f987ca3e45f18f767afbd59ea2f507a7bd29e6ef2f else 0xb3859becd765bb2d593ec7f638b19d8b6b3d576ab9d5a6a8d538a9654aea53526a8d544aa1f50ea8153d297d4b6a5852268fd46fa32d056829408a02cfa27c13b89db4eca75d3939c74e0a6fd37a9b8cd966bf35e9aa4d2668f34599fccb26453219904c7e63330f) else (if page<6 then 0xccfe64b30b980cbd65db2eb973caae5532a7952ca8e4fb255911c7c63a31cb8d2c64e29b13f892c3f61af0ad855c256127087835c1a60cb05f81dc0de046fef7e7beddf0ef8379dbc55e0af0377fbbe5deee81737b9b5ccedeb6f3b665ac6d616a8b52da72d3768c else 0x37a9bd2de26f0f767bb2dbe6ddf6edb75dba6dcf54da42d20e8ef475a39d1c68d3465a2bd116883437a1ad08e83f407a01d0067ff3fd9fdcfb679b39d9c9ce1e6f335f9aecd6e6b33579aa))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg384 : ∀ k : Fin 33, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 6728 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 417) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6728 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6728) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.u60Bank71179) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg417 : ∀ k : Fin 1, 6781 ≤ seedRef (417+k.val) ∧ seedRef (417+k.val) < 6832 ∧ seedMask (417+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (417+k.val)-6781) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 417 ≤ i) (hi : i < 418) : 6781 ≤ seedRef (i) ∧ seedRef (i) < 6832 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (i)-6781) := by
  have h := origin2Pg417 ⟨i-417,by omega⟩
  rw [show 417+(i-417)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 6781 ≤ i) (hi : i < 6832) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh2) (i-6781) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 6781+(i-6781)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt2 (i-6781) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg418 : ∀ k : Fin 6, 7012 ≤ seedRef (418+k.val) ∧ seedRef (418+k.val) < 7072 ∧ seedMask (418+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh6) (seedRef (418+k.val)-7012) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 418 ≤ i) (hi : i < 424) : 7012 ≤ seedRef (i) ∧ seedRef (i) < 7072 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh6) (seedRef (i)-7012) := by
  have h := origin6Pg418 ⟨i-418,by omega⟩
  rw [show 418+(i-418)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 7012 ≤ i) (hi : i < 7072) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh6) (i-7012) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Inherited7 i (by omega)]
  simpa only [show 7012+(i-7012)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt6 (i-7012) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg424 : ∀ k : Fin 6, 7072 ≤ seedRef (424+k.val) ∧ seedRef (424+k.val) < 7125 ∧ seedMask (424+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh7) (seedRef (424+k.val)-7072) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 424 ≤ i) (hi : i < 430) : 7072 ≤ seedRef (i) ∧ seedRef (i) < 7125 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh7) (seedRef (i)-7072) := by
  have h := origin7Pg424 ⟨i-424,by omega⟩
  rw [show 424+(i-424)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 7072 ≤ i) (hi : i < 7125) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State7) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh7) (i-7072) := by
  simpa only [show 7072+(i-7072)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25FreshAt7 (i-7072) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7125, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State7) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs418 : i < 418
  · by_cases hs417 : i < 417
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
  · by_cases hs424 : i < 424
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 52 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh8) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 52, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<52) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<52) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.u25State8]
  by_cases h : i<7125
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7125 < 52 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7125) hj
    change Sat f (wantedMask (i-7125))
    rw [q]
    exact outGood f good _ hj
