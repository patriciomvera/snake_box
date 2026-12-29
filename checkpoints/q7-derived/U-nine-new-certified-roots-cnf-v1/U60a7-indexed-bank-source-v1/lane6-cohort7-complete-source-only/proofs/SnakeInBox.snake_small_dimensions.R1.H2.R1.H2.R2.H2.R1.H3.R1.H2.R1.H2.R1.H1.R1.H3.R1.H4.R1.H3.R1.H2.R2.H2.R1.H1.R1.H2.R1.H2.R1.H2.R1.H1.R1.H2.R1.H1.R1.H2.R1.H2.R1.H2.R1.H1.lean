import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x22009002800c004, 0x6e02200c805c014004, 0x10e004, 0x6f5c5400650248050018005, 0x7401a005, 0xb401a005, 0x5200ca06102480a4032005, 0x96025006803280dc052005, 0x96025806903280ec052005, 0x5200d0065028012408c005, 0xd850330098005, 0xf806402e007, 0x2b807c02e007, 0x37ae07f02b810403e007, 0x1b80a404e007, 0x8c026007002000c8058028008, 0x19ba08c02600aa038010006402c008, 0x9402a00700300148098048008, 0x9402a00d00300148098048008, 0x4a015006801b80a4048008, 0x4a015006801c00a4048008, 0x1a009, 0xa4032009, 0x4f027010e03a00f007002400a, 0x331c14807501a00c205502480ec02400a, 0x14803401940c2057024811c02400a, 0x1a00b, 0x7600b, 0x331800b, 0x9601b007803001680a804800c, 0x1e00d, 0x7402a00d, 0xb403a00d, 0xcdd00b403c00d, 0x4200d, 0x5680b404a00d, 0x13405a00d, 0x6200d, 0xa200d, 0x11a00d, 0x6f5c0bc03e010007c02c00e, 0x33d198e04c0218030012, 0x76013, 0x3318013, 0x3614013, 0xcdd046013008601c008002c014, 0x99428008002080a4040015, 0x12a015, 0x12e017, 0x13008a0430078038018, 0xcdd026010c018, 0xcc03601700a004c8250110018, 0xcf306601b00b805b82d4110018, 0xcc03601700a004c8258128018, 0x1b506e03601780b804e8264128018, 0x6798130018, 0x6a68130018, 0x492018, 0x1a9c06000e8042019, 0x2080e4052019, 0x34260b605a00e4052019, 0x96028004101f00f0052019, 0x6e4c2f017007c02a40f20710328184052019, 0x2c8154092019, 0x3c8164092019, 0x3c81640aa019, 0x3081640ae019, 0x3c81640ae019, 0x3c81840b2019, 0x35e9ac706b03500b2019, 0x920132019, 0xcdd021803c01c, 0x198d04f027003c01c, 0xcdd663403c01c, 0xcdd663413801c, 0x10404201d, 0x2080f406a01d, 0x7601d, 0x4900c0030010407a01d, 0x10404201f, 0x50018008002080dc05201f, 0x50018008003f810406a01f, 0x7601f, 0x3f810407e01f, 0x13e01f, 0xa0030010007d02080d4052020, 0x50018008002080f0070020, 0x50018008002080f8070020, 0x50018008002080f8078020, 0x25c124050018008003e8180082020, 0xd4d05001720a904c8218100020, 0x184082021, 0x4c0218082021, 0x1900c00430120080022, 0x6e4c1f00c004301e0080022, 0xcdd8300080022, 0xcf466ec144022, 0x76023, 0x146023, 0x35ea023, 0x3280b4052025, 0x14e027, 0xd4d02a0146028, 0x4b2028, 0x2080e406a029, 0xbc02000f207603a01a006a029, 0x2080e406e029, 0x3c8104072029, 0x348194092029, 0x15005c010007f038819c0a0029, 0xd858a802e00a303881b00c2029, 0x3881a40ce029, 0x1e00c805181c40d2029, 0x7482a4112029, 0x7482e4152029, 0x7602b, 0x1a1415002c405c02c, 0x4001fa0f907403601700ad054828c11002c, 0xd0a679c3580bc055029011802c, 0x12c06b01fa0bc05802b414602c, 0xcdd096014602c, 0x6b01d80bc05682a814802c, 0xd0a679c15802c, 0xd0a679c16202c, 0x4ba02c, 0xb803c0100071027813405e02d, 0x2080f406a02d, 0x3e810407a02d, 0x36819409a02d, 0x3e81b409a02d, 0x6c2c1fc0fc07801a00c202d, 0x3881b40ca02d, 0x3e81c40da02d, 0xa804c8258124033809802e, 0x7883b01d00cf057828c0e002e, 0x68533ce1ae078833c14602e, 0x6a6815c02e, 0x4c825812403841a202e, 0xa804c825812403c41a202e, 0x3f810407e02f, 0xdebe6e813008602c0140070030, 0x2580b803c010007103401940a0030, 0xa800e2031, 0x690342624805e82740c0034, 0xd0986d01700ad0518274132034, 0x1b405c02d41640ad0520274132034, 0x1b406a82e016a0b2056829013a034, 0x11083f81f20b805a82b4146034, 0xd0988841fc0f905c02b4146034, 0xd0986d01fa0f905e02e0146034, 0x1a40d0986d01aa0bc05c02c8148034, 0xd20684c168034, 0xd4d6900168034, 0x4ca034, 0xcf3050018008003f8104070035, 0x3539a3fcdd050018008604001fc070035, 0x12e0104072035, 0x3e810407a035, 0x5e82d412a035, 0x99016a035, 0xd20684c16c036, 0xd4d690016c036, 0xd85e7981cc0e402080fc07a037, 0x1a14cf386b81540a6047010407e037, 0x50018008002080f8078038, 0x40810407e039, 0x4b80e00600164082039, 0x9240b2039, 0x9640d2039, 0x172039, 0x1a9cd1f832009003a, 0x7482e015209904301c40d003a, 0x6f5c1e00c805c02a410e03a, 0x6a6b37603a, 0x6a6b47e03a, 0x7a03b, 0x7e03b, 0x198d0e004001820b8056828008003b, 0x60028c08003b, 0x64021809003b, 0xd603b, 0xfa03b, 0xfe03b, 0x51827813803b, 0xcdd84001fa0c105c02b414603b, 0x7c836419203b, 0x8083e41e203b, 0x331e03b, 0x33cc03b, 0x361603b, 0x36ce03b, 0x6f5c10007d03a01b00b803c, 0x9940ea03d, 0x17a03d, 0x17e03f, 0x6bd41e20e906001840b2040, 0x10007603041780b8056828c118040, 0x2480e004001c00c105c0274132040, 0x1fe0f906082dc146040, 0x6a68180040, 0x35340f004302040c2041, 0xdb3eb235360e106881fc0d0041, 0x4081f40e2041, 0x4081fc0e2041, 0x1b0b05182040e2041, 0x1b9307c02040e2041, 0x1bd6dc982040e2041, 0x67981fe0f8078028c102041, 0x6c2f47e0e905482180f0048, 0x6a68190048, 0x1840a2049, 0x3081640aa049, 0x3081640ae049, 0x3920e106c035c1aa0d006683100c004c, 0x3591a9b15009904b024806701c40de04c, 0xe603b01b80d0066832811804c, 0x7301e20dc066831015a04c, 0xd646a6c19804c, 0x6b1819804c, 0x3537a3f068828c0c004e, 0x5c01e008003881b00d0050, 0x5c01e008003881b80d0050, 0x36ce0f004001b80d0050, 0x7081840b2051, 0x1c40c2051, 0x1a2051, 0xd7a6b1c1a8054, 0x6c281a8054, 0xd7a6b1c1ac056, 0x6c281ac056, 0x3c81840b2057, 0x3c81dc0b2057, 0x600218100058, 0x35e9ac706b03500c2059, 0x1b2059, 0x1ba05d, 0x1be05f, 0x7303901c007e03e01c80d4060, 0xdb367a01d40e407002180d4060, 0x6d981d40e607203800d4060, 0x70028c0d6060, 0x70028c0e6060, 0x8b42000ff07083601a00a004e0248114060, 0x22d08003841b80d80680248114060, 0x4001f20f407403841b80d806802e0140060, 0x4001f20f607403841b80d806802e0140060, 0x4500fd07c83a01c20d806802e0140060, 0xf003f41f20e106c0334140060, 0xf004001c20dc06c0340140060, 0xf004001c20de06c0340140060, 0xf004001c20de06e0340140060, 0x1b6711684001c20d806a8340146060, 0xd858380146060, 0x25c12402e416e060, 0x25c12403e4172060, 0x26412e0920180060, 0xd7a83c0102061, 0xd85828c0cc064, 0x6bd40cc064, 0xd9c83980d4066, 0x3f81c40de067, 0x36160fe07e01e40e2069, 0x1b0b12e028c0f2069, 0x1d2069, 0x1b66cf402180e606a, 0x1b6407503981c806a, 0x78028c0e006b, 0x36ce06b, 0x1de06f, 0x3781b6507903c00e4070, 0x6c2c1d20e607202a40f0070, 0x6b1c1e40f007482a40f0070, 0x1bd607903c010c070, 0x7c02000f1077033415a070, 0x12c07c02000f10740334160070, 0x7c02000f10770334192070, 0x1ad07c83c81e20ec07503a01a0070, 0x7c02000f107703b01a0070, 0x1b0b07803981c8070, 0x1b0b07f03f01e0070, 0xd9cec2c1e0070, 0x6d9c1e0070, 0x542070, 0x7883b41d2071, 0x1ea075, 0x1ee077, 0x1b9307c01f80f8078, 0xdc983cc10c078, 0x1b0b07c03981c8078, 0x6d9c4c825c12404041e4078, 0x6d9c1f0078, 0x1f2079, 0xd85828c0fc07c, 0x1b0b07303900fc07c, 0xdc983cc0fc07c, 0x6f041fc07e, 0x1fe07f, 0x14409e04e0248114086, 0x32c0d604f026012e086, 0x6a68144086, 0x1b0a08002e0152086, 0xd4d02e0152086, 0xd8502e0152086, 0x1a9a11083f81f8086, 0x3724086, 0x146087, 0x6a6b376087, 0x6a01f20f105c02a4146088, 0xd403a01700b00548298148088, 0x4460dc05e0274128089, 0x2a4132089, 0x324132089, 0x221070833416a0ad04f026412408a, 0x22104f027012408a, 0x22304f027012408a, 0x22d070828412408a, 0x14608b, 0x8841b80bc050027412808c, 0x4b010007603041700b5056828c14008c, 0x6b01d80bc05802b414608c, 0xd603b01780b005682a814808c, 0x11e08d, 0x33415a08d, 0x146093, 0x5a8274132095, 0x6a8274132095, 0x6a82d413a095, 0x6d817c0b805b82c814c096, 0x6d81ec0b805b82c814c096, 0x6b82dc132097, 0x6b82dc13e097, 0x7b835c16e097, 0x492098, 0x28413a099, 0x6d81fe0b805b828c13e099, 0xdb02f81700b7059029813e099, 0x384142099, 0x36c0f906b82dc146099, 0x5c82dc152099, 0x7c82e4152099, 0x7201d00d50668324152099, 0x7c82e416e099, 0x7c83641aa099, 0x7c83841b2099, 0x114028c13c09c, 0x6d01fa0d505c02d414609d, 0x5e82d415a09d, 0x70837419a09d, 0x7e837419a09d, 0x7e83741aa09d, 0x7e83841ba09d, 0x8c02000ff077035c16e09f, 0x37c17e09f, 0x12e87802000e106e03601a00a0, 0x6a681c20a1, 0x4420f207503981c80a2, 0x14a0a3, 0x14e0a3, 0x7e83e41c20c905a82c01520a3, 0x1560a3, 0x43a0fe06082f415a0a3, 0x1660a3, 0x6d81fe0f905f02e016e0a3, 0x36c0ff07c830416e0a3, 0x1b0bcdd83841a20a3, 0x1ca0a3, 0x1ce0a3, 0x1d60a3, 0x1e60a3, 0x33180a3, 0x6f5b47e0a3, 0x34820a3, 0x35ea0a3, 0x6d9b6160a3, 0x6d81ec0be05c02dc1640a6, 0x4b20a8, 0x5c82dc16a0a9, 0x6082e416a0a9, 0x7c82e416e0a9, 0xd7a83a41920a9, 0x7c83a41ce0a9, 0x7c83c41d20a9, 0x4ba0ac, 0x3c41620ad, 0x7e82f416a0ad, 0x7883b419a0ad, 0x7f82fc16e0af, 0x7883bc19e0af, 0x7f83c41de0af, 0x4ca0b4, 0x7c82e416e0b5, 0x1b670fc03e41e40e8070836016e0b5, 0x7e83e41ea0b5, 0x7c83dc1ae0b7, 0x7f83e41ee0b7, 0x7e02000f907b03d01b00b8, 0x8c02000fd07a03b01b80bc, 0x3fc1be0bf, 0x1c407203501900c5, 0x6a83341920c5, 0x34419a0c9, 0x3841a20c9, 0x7c83841b20c9, 0x7c83c41d20c9, 0x72819c0cb, 0x3841a20cd, 0x3c41a20cd, 0x3841a20cf, 0x3c41c20d1, 0x70837c1b20d7, 0x1b6708083c81e20e1, 0x1b6708083e41e40e1, 0xdeb6c2c1cc0e4, 0x7c83c41d20e7, 0x22107f03f01e40ea, 0x22307f03f01e40ea, 0x23007f03f01e40ea, 0x5420f0, 0xdb383f81f80f2, 0x1fa0f3, 0x1fe0f3, 0x1fe0fd, 0x37ae119, 0x37ae129, 0x37ae12d, 0x37ae141, 0x37ae149, 0x37ae171, 0x37ae179, 0x43a197, 0x438199, 0x440199, 0x45a199, 0x4381a9, 0x4401a9, 0x4441a9, 0x4521a9, 0x4581a9, 0x4621a9, 0x4381ad, 0x4421ad, 0x4521ad, 0x4581ad, 0x4621ad, 0x43a1af, 0x4621af, 0x4421b5, 0x4441b5, 0x4501b5, 0x4581b5, 0x43a1b7, 0x4401b7, 0x4441b7, 0x4581b7, 0x4381c1, 0x4401c1, 0x4621c1, 0x45a1c5, 0x43a1cb, 0x45a1cd, 0x4401e1, 0x45a1e1, 0x4381f1, 0x4401f1, 0x4581f1, 0x4601f1, 0x4381f9, 0x4401f9, 0x4501f9, 0x4581f9, 0x4601f9, 0x9704b0248, 0xa844b8248, 0x4ca249, 0xa804b8258, 0x353598f, 0x33cd9bb, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x3535a41, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x3615af5, 0x3671af5, 0x36cdaf5, 0x3781af5, 0x3725b0b, 0x37adbc1, 0x14006000ec052019, 0x12c07002000c105c02dc15a03b, 0x28413203b, 0x37ac03b, 0x2e016e0af051827c13202e, 0xe203b, 0x15803b, 0x10107303900f003b, 0x1e003b, 0x1680a803280ec070029, 0x1c203b, 0x17203b, 0x16203b, 0x76028, 0x76031, 0x76009, 0x7c839c1a003b, 0x328134076005, 0x7602c, 0x33d203b, 0xc803b, 0xec05e007, 0x1ca03b, 0x6e4c1f003b, 0x13003b, 0x1d603b, 0x27813803b, 0x372403b, 0x15203b]
def ts : List Step := [⟨0x3a0076005,53,0x206029c024004a0068016407b40b181c8038406f80e881ce039e04480fe00a1032c0050003800a001007f405d0064024c080c0f081e202ee06a00d381e403ba082010382050408080810001fe03f607e40fc01f703e807c80f881ef017a02f005b00b5⟩, ⟨0x3a4076005,62,0xb18169029007080d701af006a06240a480e5003200bc0018009000c00140ab00e30030034805080d101de01940098012032606740838064024c07b810181e103c404680d501a703c8082010382050408080810001fe03f607e80fc81f703ec07d00f881ef017a02ec05f00b4016c006c01500b5⟩, ⟨0x337403b,6,0x10502090004011c029004d⟩, ⟨0x9a03b,12,0x3a00900400064035008000ff01fa03f207bc03980af⟩, ⟨0x76019,43,0xf00b581f5025e07080e301c7027c02c405c003d03d806040a100ba01b405c4099006003dc080c0f10177035207900ee820c041608201038204040007fc0fc81f703e807c80f780bd0178018405800af⟩, ⟨0xf203b,3,0x48c1018207⟩, ⟨0x7602f,7,0x82810480000402018400d802a⟩, ⟨0x14403b,4,0xc0082c0ff8061⟩, ⟨0xd203b,55,0xcc04f00b9026e061404c8085027e02cc0d801d0010c0450089006c020e06580c08142011007cc06d016e0264018009301ee0406078801c817702340790107820e041a08301058208040e08141020202040007fc0fc81f803ee07d00f901f1017a018405b00b5⟩, ⟨0x76035,45,0x168038c031806280c4018e01a005b81f0014206040a10014002602200f980da00c8080c0f1017302dc00e40d381e404220840107820e041a083010402070408080810001fe03f607e40fb81f603e807c80f780bd⟩, ⟨0x3b,33,0x11503a206f40c1808703020214045008803e603680f001e2013205cc0b7003902ee04680f202120420083c107020d0418082010101f403e407c405e80bc⟩, ⟨0xf307802180c202d,11,0x208082811703c80788095811f034605c00d20130⟩, ⟨0x6bd41d20c003f81840b2040,34,0x558032007c02b0091017b02f801c80bb8067011a0408081810401bc0380047010002300684061805f035806ac08581eb03d4018c0f381e803d207980838213⟩, ⟨0x3c01580a8,4,0x2fc07680bb81a1⟩, ⟨0x13c09c049022803c01c,7,0x4a400b801c005605c40240213⟩, ⟨0x347e0f005181b00c2029,11,0x1b808b01a102da05b80d5817203c807880570213⟩, ⟨0xb803c0100071036019c0a0029,2,0x6e006f⟩, ⟨0x8003f41e20ec06682f01700b505782b414609d0460204098041,28,0x22603340c1818e0310065006c018c01ae05700ac816d026004c40e501b7039607240dd01d1037607000dc814002fe059c0b20196⟩, ⟨0x8003c41d80cd05e02e016e0b505782b414609d0460204098041,19,0x334088816a030806080d0021a02de05c00980131038406dc0e881bb028005fc0b38164⟩, ⟨0x1b0b078028c102041,4,0x19804580b6816e⟩, ⟨0x12e84001f20f007083701a00b805b82d41460a003881a40c0029,12,0x33c06280c401cc01ea03d00b0819200e0041c0b78170⟩, ⟨0xcf3097425010007c83c01c20d006682f01700b705a82b41500a305002740e206002080a4048008,12,0x6c055c0488144006e00ec0340014043a056c0b20169⟩, ⟨0xe005181f80f8060,5,0xed01e003c40b6816e⟩, ⟨0x25d08003c019a0bc05c02dc16a0ad051827410207102080a4048008,20,0x2c408780ca821f034e032c06680ca019c04c009600c8026207740ef80ae03c4079010e0213⟩, ⟨0x1e00df06c828c102070020807c01a007,40,0x2ae023006780a5024e00a0006800c01ca06640760025003c009801100ad03ba077c057011001dc03200f101e404380434084011903bc07800b9813102e00424085016f02da05b80750213⟩, ⟨0x4001e00dc06c833416a0ad05182040e0041014807c01a007,34,0x1d808c005204e00e600fa044203a801280260278050c01601db015a0150088017002c40654077010a023205bc0b681de03c005cc06401e203c808700988213⟩, ⟨0x9742000f006682d415a0a304e82040e0041014807c01a007,41,0x100076002c0718029028c04e009e81cc02c208880ad819502c403b80d30119021404400138015004405b409e014302de05c00ef01e002e600b00ed80ad019007880f2021c026201500ad0213⟩, ⟨0x10007802e016a0ad051820408200d,37,0x11001c01a805081a704400338111815a01b40000025002100460090002802000f00768056806602ee0788096002c03c80870012801a002a0684031017102e604c00988213⟩, ⟨0x1a9a0a002d41520a3040010405201f,7,0x140050817902f004b40988173⟩, ⟨0x4b2170078028c10007102800e405a029,12,0xda049008080840106037009700a8015206840988177⟩, ⟨0x353425c0a003001720a905182000b204101c00a404001f,21,0x11e02f401100508055013403fc0280130029800e002d013103ba077c0570185013008940b98213⟩, ⟨0x19ba08c028c13003801b807803200d,10,0x168001003e0010024813100c405c400d0022⟩, ⟨0x1800b9054828c1320590260100052019,25,0xd502a8063c0c800e401c403f002e804300820110020005e00e4054c0310130026203a80f201e201b207940ba00c7⟩, ⟨0x1ac70d403e41700b0054828c132078,11,0x2ac0878107026604d0098816402ca05c009b0213⟩, ⟨0xd8588b44460f906c0334146060,15,0x3c80cf815b01ee03cc09d8195033603f009e014302de05c00ba81cd⟩, ⟨0xd8586a414604101f80f406e02c,16,0x28201d805180a202da05900b2816702dc07800b981b8036406f00d880c1⟩, ⟨0x1b0bd0986a41f20c0051827c13208002080e0058020,16,0x2aa053c050022c0184015802b816502d205cc0d4819c02da05b80e101b1⟩, ⟨0x358fa130d4830016e0a3040010407202c,58,0x9c815f0124025007100e4021801e806980d401ba00d0068017d021c01c40c38121024001ac01d80df015005dc03380ff03ae025c04c80a701380298054813c028605900b4817002e807800b98175035606700f2016d02dc01f00ef81be036406c00da81d6036c03a80740131⟩, ⟨0xd63e84c3520f906002dc14609f040018408202c,39,0xc40260042012a03900d1014a02d4051c0bd017703ae05301168054027805940b4817002e805d403e01be036407080d880e80262030802b80c100ac016c11701a9033807900b6816e⟩, ⟨0x6b1c3520f905f02f01700b705182780c2059,30,0x9a8033029a05740a28042025403a407201a2031205a80bb0147026205940b4817002e805d40f201b3035a07080d881b0036a03a80ac01b4⟩, ⟨0x6b1f4261a907c830016e0a3040018408202c,21,0x1d702ee05300bd0155046008bc03e00e80262030802b80c100ac016c11701a9033807900b6816e⟩, ⟨0x3617a1306002e416e0a9051820008203f01e80a4040018,15,0x14c01881240098015404b815202f004c409e0173035206700b6816e⟩, ⟨0x358fa130d4830016e0a3040018408202c,32,0x29605d80a3823202ee019c0eb80e40072039802201220462030802b005700b605940b4817402ea06a40ce01e402da05b803e01c2036203a0098822e⟩, ⟨0x6b1c4ca1b606002e016e0a304001e40d006002080f4052018,26,0xa4803101c8052002880e7023a0490034809d0180013809e016502d205d00d481ac033807900b6816e01d004c401c8099⟩, ⟨0x358e25c12c86a41800b805b828c1000790300104070018,35,0x5100198158026c053c061005c0148015811a018501fe00e40b28169035206700b6816e036807080d881b001d403a0098813b01f804f00a181b5020c07900338177⟩, ⟨0x6b1c36c0c005c02dc14608003c8104070019,21,0x14b02ec051c06100e400ae010c01d016502d2078c0f28174035206700f2016d02dc03a00988213⟩, ⟨0xd6389703520c005c02dc14608003c8180082038,6,0xeb8235007208d80e101b1⟩, ⟨0xd63e8fc4b81a906002dc14608003c8180082038,27,0x6840cd01da01f606440bb80e2015405480208040029800e407e823702e0078c0f2817402ea06d407500e8026203f00f20213⟩, ⟨0x342614007c83001720b705182000c0041,12,0xf801f802b00fe012e01700a6018602aa02a40988173⟩, ⟨0x358fa3f12403e41800b805b828c130080030010407002c,56,0x1f607140710147007e00c0055000f002c05980b600740062068804d808b00a604a0092004e018400b802c805600ae017009e016502d207800b981e303ca05d00d301a9033805b40b700ea01d004c40cd80fc02e005d40f201d800ce05dc0eb8099030a03fc03e0213⟩, ⟨0x6c2c1d20b8054828c132078,7,0x2ac087010702da04c40b70213⟩, ⟨0x1ac7d1f89201800b805b828c100078030010407002c,31,0x1ec01a0134036006d00ea81d4030e08ec09b0046047406140bb80ff03ae05900b2817003c005cc0ba80ea01d004c407e012002dc05b40f2007c⟩, ⟨0x358fa1313203e41d00e105e02e016e0b505182640b2019,17,0x4502a202580e101be03a4074c0c3809f02c805a40b8017402e605d40f200ea⟩, ⟨0xd63e84c4c80e106002e016e0a9051826410007802080e0058019,32,0xea01e80d1009a0250049004e8097047a08ec09b01e002e603a80740131033604800b801750182015801d01e303ca05d00d4819c03c805b40b70213⟩, ⟨0xd63e84c4c825807c83a01700b705182640c005902080f4058019,23,0x6e407b0077034404a0092009d012e08f40b8017501d40540060816c01f8079003d007b03b801e00f00173⟩, ⟨0x6b1f4260c005b828c100078030010407002c,49,0xfb01c406e801f80790154046c0c9823f00f405b00ee01a1023401e00ed0177047c030402b003a03b2053001c823c02c8059c0f0017303c607940ba01df01d403a0098819b01f805c00ba8239024006a40ce01e402da05b803e0213⟩, ⟨0x358fa1306002dc14608003c018008202c,8,0x1fe0264053809c048001f00740131⟩, ⟨0x34260f906c02e016e0ad05182640d006002080f406802d,33,0x160029e04e80af00f901f006fc0e601c3012a02500d100c90250049003f80c10278050c0b2816903ca05d00cd817002ea054007e01e403c402b80ef8213⟩, ⟨0x1a1307e83e41b00d005e02e016e0ad05182640c0034,27,0x5800a7813a02bc03e407981cc038606fc0e08094012a069409e014302ca05a40cd817002ea054007e01e403c402b80ef8213⟩, ⟨0x6d828010007f83e41c20d006002e016e0b5056828c1320800300104078034,20,0x12206f810b81cc0096013c07c8058031a03080a7016a0278050c0b2016901d403a00988150⟩, ⟨0x34260f906803001780b7056828c1320800300104078034,28,0x12003c80df01c5038609100d102430278050c07500e80262066c0b80175047206a40b9009702e6054007e01e403c402b80ef8213⟩, ⟨0x347e26412c09201a20a304001a00c002d,22,0x6b007d01bc04580d081970330036c04480e102da05b80f28174035605c80ba80fc03c807880570213⟩, ⟨0x342626412c09201800b705182641000780340180082034,35,0x7140790244034406000478245048c090809e014301d403a00988241033605c00ba8239024005b80b681a902e405f807f809702e6054007e01e403c402b80ef8213⟩, ⟨0x1a130fc83e41700b7056828c132034,12,0x272053804801c2012606f80e901d30278050c04b8173⟩, ⟨0xd0989904900c005b828c13208003c0180082034,27,0x5dc123823b020e061c124017002ea03a8074013101f808e4090016e02da07900f100ae035205c80ef817e01fe025c0b98213⟩, ⟨0x347e1f807f83e41a00c005c02dc146080030010405a020,38,0x5f808101d60364079822b038807140bb00c200b0047003f818b024a0628094016d0278050c0b2816902dc07940ba01a902e403a80740131033603f00b8017503c807880570213⟩]
def os : List (Nat × Nat) := [(521,0x3a0076005), (522,0x3a4076005), (523,0x337403b), (524,0x9a03b), (525,0x76019), (526,0xf203b), (527,0x7602f), (528,0x14403b), (529,0xd203b), (530,0x76035), (531,0x3b), (532,0xf307802180c202d), (533,0x6bd41d20c003f81840b2040), (534,0x3c01580a8), (535,0x13c09c049022803c01c), (536,0x347e0f005181b00c2029), (537,0xb803c0100071036019c0a0029), (538,0x8003f41e20ec06682f01700b505782b414609d0460204098041), (539,0x8003c41d80cd05e02e016e0b505782b414609d0460204098041), (540,0x1b0b078028c102041), (541,0x12e84001f20f007083701a00b805b82d41460a003881a40c0029), (542,0xcf3097425010007c83c01c20d006682f01700b705a82b41500a305002740e206002080a4048008), (543,0xe005181f80f8060), (544,0x25d08003c019a0bc05c02dc16a0ad051827410207102080a4048008), (545,0x1e00df06c828c102070020807c01a007), (546,0x4001e00dc06c833416a0ad05182040e0041014807c01a007), (547,0x9742000f006682d415a0a304e82040e0041014807c01a007), (548,0x10007802e016a0ad051820408200d), (549,0x1a9a0a002d41520a3040010405201f), (550,0x4b2170078028c10007102800e405a029), (551,0x353425c0a003001720a905182000b204101c00a404001f), (552,0x19ba08c028c13003801b807803200d), (553,0x1800b9054828c1320590260100052019), (554,0x1ac70d403e41700b0054828c132078), (555,0xd8588b44460f906c0334146060), (556,0xd8586a414604101f80f406e02c), (557,0x1b0bd0986a41f20c0051827c13208002080e0058020), (558,0x358fa130d4830016e0a3040010407202c), (559,0xd63e84c3520f906002dc14609f040018408202c), (560,0x6b1c3520f905f02f01700b705182780c2059), (561,0x6b1f4261a907c830016e0a3040018408202c), (562,0x3617a1306002e416e0a9051820008203f01e80a4040018), (563,0x358fa130d4830016e0a3040018408202c), (564,0x6b1c4ca1b606002e016e0a304001e40d006002080f4052018), (565,0x358e25c12c86a41800b805b828c1000790300104070018), (566,0x6b1c36c0c005c02dc14608003c8104070019), (567,0xd6389703520c005c02dc14608003c8180082038), (568,0xd63e8fc4b81a906002dc14608003c8180082038), (569,0x342614007c83001720b705182000c0041), (570,0x358fa3f12403e41800b805b828c130080030010407002c), (571,0x6c2c1d20b8054828c132078), (572,0x1ac7d1f89201800b805b828c100078030010407002c), (573,0x358fa1313203e41d00e105e02e016e0b505182640b2019), (574,0xd63e84c4c80e106002e016e0a9051826410007802080e0058019), (575,0xd63e84c4c825807c83a01700b705182640c005902080f4058019), (576,0x6b1f4260c005b828c100078030010407002c), (577,0x358fa1306002dc14608003c018008202c), (578,0x34260f906c02e016e0ad05182640d006002080f406802d), (579,0x1a1307e83e41b00d005e02e016e0ad05182640c0034), (580,0x6d828010007f83e41c20d006002e016e0b5056828c1320800300104078034), (581,0x34260f906803001780b7056828c1320800300104078034), (582,0x347e26412c09201a20a304001a00c002d), (583,0x342626412c09201800b705182641000780340180082034), (584,0x1a130fc83e41700b7056828c132034), (585,0xd0989904900c005b828c13208003c0180082034), (586,0x347e1f807f83e41a00c005c02dc146080030010405a020)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 521 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<9 then (if page<4 then (if page<2 then (if page<1 then 0x2ba94aca4851e28c93f49a64c726312f897a4b925491bc86042d1f98f6c71e38e1c60e247063281900c7862a3121868c2060e3031810c005ae2b51590ab85502a514d89ec4f221e10e886042c1f20ec861c30617c0bc049c22c0e607002600de06d030008401a001 else 0x483a3c91ce8e247023711a48d1466a30d17a8a8450a25111887b43921b50c884d40da0050007f83e59ee8efc72537f9be0dde6ea36d9b68db26a53519a2ccd466632b994cc6662b30e186cc2e6113061780bbc5d82e59704b685b12d796acb2a58f2c49620b0e579) else (if page<3 then 0x5d3ae8173cb9d5ce2e5d71eb845bfade96f2b6d5aa2d4169eb4a5a4ad1968ab4058fac0d5d0ae156eab2d594a9f5452a214faa7a53729914a4a4f525a91d484a4151f28e946ca32517a8b144aa234f9273d3809b64cea6553289924c5a57d2a8935499a4c1240919 else 0x7cb3e4df24f8a7c43e1df0af837bebdd5ee4f717a93d3de74f307973cb1e52f10785bc01decee876cbb61daaed375fbaf5d32e7873a397dcbae5b6f4b6bdb5ad996c5b569aacd05681b3e99e4ceb639319d8ccc5e62eb1718b0c4e61b30957fcbfa5e9af2976abb3)) else (if page<6 then (if page<5 then 0x9934c9663f3199894c3a61b30b97ecbf25eb2d19684aaa4eb203900c7b63d91eb8f2474e3871b28d8c69634519f8cec66a32d1908c1c5ee2ef1748ab44ea271134899c4b625311f88743d61cd0b785742b61570a5849c21a0ff07a83c41d20db05381f404a012fd7 else 0xad1d68ab2d594ac855cead7569ab0d4e6a07502a80d4029ff4fea7e53ee9f54f9a7b53d69e94f0a7653a29cf4e6a6ed34a96d4a5a50d23691948aa44d2028ff468a32d18a8a1446a22d10a877432a1650aa851427a09501a8033e49f1cf1a7793bb9c64d22661327) else (if page<7 then 0xc59e2cb1558a5c52628f1458a0c4fe26312f896c4ae253127887c42620f0fb870c2e6012fe37bdbd85e76f1577ebbeddeaeeb765bb15d86e8d737b975ca2e0b6eab6ddb36d996c1b5e5ad2d5b6a9b3a59cac9763db145832c0f5f9af4579ebcb5cbae3d70eb655a7 else (if page<8 then 0xe52f28f941c9ee4ef273937c9ae3cf1d38d7c48e0d6fe77f1beedbe69674999edcbce5d32e3970cb7e5bb2db96ccb5e5ab2d1967cb365972c995fcaf654b2a194dca66517289943ca0e503267932c97e4bb235917c76638b1a98cfc65e32b1778b9c5c62df16b8b4 else 0x1cb5e5772b7959cabe5572a7951ca7)))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 6522 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 6522 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 6522 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 6522 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 6522 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6522 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg384 : ∀ k : Fin 64, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 6522 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg448 : ∀ k : Fin 44, 0 ≤ seedRef (448+k.val) ∧ seedRef (448+k.val) < 6522 ∧ seedMask (448+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (448+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 492) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6522 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (seedRef (i)-0) := by
  by_cases hh256 : i<256
  · by_cases hh128 : i<128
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
      · have h := origin0Pg192 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
  · by_cases hh384 : i<384
    · by_cases hh320 : i<320
      · have h := origin0Pg256 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
      · have h := origin0Pg320 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
    · by_cases hh448 : i<448
      · have h := origin0Pg384 ⟨i-384,by omega⟩
        rw [show 384+(i-384)=i by omega] at h
        exact h
      · have h := origin0Pg448 ⟨i-448,by omega⟩
        rw [show 448+(i-448)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6522) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State18) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.u60Bank72234) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg492 : ∀ k : Fin 1, 6609 ≤ seedRef (492+k.val) ∧ seedRef (492+k.val) < 6669 ∧ seedMask (492+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (492+k.val)-6609) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 492 ≤ i) (hi : i < 493) : 6609 ≤ seedRef (i) ∧ seedRef (i) < 6669 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh3) (seedRef (i)-6609) := by
  have h := origin3Pg492 ⟨i-492,by omega⟩
  rw [show 492+(i-492)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 6609 ≤ i) (hi : i < 6669) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State18) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh3) (i-6609) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited4 i (by omega)]
  simpa only [show 6609+(i-6609)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt3 (i-6609) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg493 : ∀ k : Fin 2, 6722 ≤ seedRef (493+k.val) ∧ seedRef (493+k.val) < 6777 ∧ seedMask (493+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (493+k.val)-6722) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 493 ≤ i) (hi : i < 495) : 6722 ≤ seedRef (i) ∧ seedRef (i) < 6777 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh5) (seedRef (i)-6722) := by
  have h := origin5Pg493 ⟨i-493,by omega⟩
  rw [show 493+(i-493)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 6722 ≤ i) (hi : i < 6777) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State18) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh5) (i-6722) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited12 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited6 i (by omega)]
  simpa only [show 6722+(i-6722)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt5 (i-6722) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Pg495 : ∀ k : Fin 1, 7035 ≤ seedRef (495+k.val) ∧ seedRef (495+k.val) < 7084 ∧ seedMask (495+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh12) (seedRef (495+k.val)-7035) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Eq (i : Nat) (hl : 495 ≤ i) (hi : i < 496) : 7035 ≤ seedRef (i) ∧ seedRef (i) < 7084 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh12) (seedRef (i)-7035) := by
  have h := origin12Pg495 ⟨i-495,by omega⟩
  rw [show 495+(i-495)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin12Lift (i : Nat) (hl : 7035 ≤ i) (hi : i < 7084) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State18) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh12) (i-7035) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited15 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited14 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited13 i (by omega)]
  simpa only [show 7035+(i-7035)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt12 (i-7035) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Pg496 : ∀ k : Fin 3, 7130 ≤ seedRef (496+k.val) ∧ seedRef (496+k.val) < 7175 ∧ seedMask (496+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh14) (seedRef (496+k.val)-7130) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh14]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Eq (i : Nat) (hl : 496 ≤ i) (hi : i < 499) : 7130 ≤ seedRef (i) ∧ seedRef (i) < 7175 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh14) (seedRef (i)-7130) := by
  have h := origin14Pg496 ⟨i-496,by omega⟩
  rw [show 496+(i-496)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin14Lift (i : Nat) (hl : 7130 ≤ i) (hi : i < 7175) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State18) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh14) (i-7130) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited16 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited15 i (by omega)]
  simpa only [show 7130+(i-7130)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt14 (i-7130) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Pg499 : ∀ k : Fin 1, 7175 ≤ seedRef (499+k.val) ∧ seedRef (499+k.val) < 7219 ∧ seedMask (499+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh15) (seedRef (499+k.val)-7175) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh15]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Eq (i : Nat) (hl : 499 ≤ i) (hi : i < 500) : 7175 ≤ seedRef (i) ∧ seedRef (i) < 7219 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh15) (seedRef (i)-7175) := by
  have h := origin15Pg499 ⟨i-499,by omega⟩
  rw [show 499+(i-499)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin15Lift (i : Nat) (hl : 7175 ≤ i) (hi : i < 7219) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State18) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh15) (i-7175) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited17 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited16 i (by omega)]
  simpa only [show 7175+(i-7175)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt15 (i-7175) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Pg500 : ∀ k : Fin 1, 7219 ≤ seedRef (500+k.val) ∧ seedRef (500+k.val) < 7255 ∧ seedMask (500+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh16) (seedRef (500+k.val)-7219) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh16]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Eq (i : Nat) (hl : 500 ≤ i) (hi : i < 501) : 7219 ≤ seedRef (i) ∧ seedRef (i) < 7255 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh16) (seedRef (i)-7219) := by
  have h := origin16Pg500 ⟨i-500,by omega⟩
  rw [show 500+(i-500)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin16Lift (i : Nat) (hl : 7219 ≤ i) (hi : i < 7255) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State18) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh16) (i-7219) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited18 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited17 i (by omega)]
  simpa only [show 7219+(i-7219)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt16 (i-7219) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin17Pg501 : ∀ k : Fin 3, 7255 ≤ seedRef (501+k.val) ∧ seedRef (501+k.val) < 7299 ∧ seedMask (501+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh17) (seedRef (501+k.val)-7255) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh17]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin17Eq (i : Nat) (hl : 501 ≤ i) (hi : i < 504) : 7255 ≤ seedRef (i) ∧ seedRef (i) < 7299 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh17) (seedRef (i)-7255) := by
  have h := origin17Pg501 ⟨i-501,by omega⟩
  rw [show 501+(i-501)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin17Lift (i : Nat) (hl : 7255 ≤ i) (hi : i < 7299) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State18) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh17) (i-7255) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Inherited18 i (by omega)]
  simpa only [show 7255+(i-7255)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt17 (i-7255) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin18Pg504 : ∀ k : Fin 17, 7299 ≤ seedRef (504+k.val) ∧ seedRef (504+k.val) < 7350 ∧ seedMask (504+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh18) (seedRef (504+k.val)-7299) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh18]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin18Eq (i : Nat) (hl : 504 ≤ i) (hi : i < 521) : 7299 ≤ seedRef (i) ∧ seedRef (i) < 7350 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh18) (seedRef (i)-7299) := by
  have h := origin18Pg504 ⟨i-504,by omega⟩
  rw [show 504+(i-504)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin18Lift (i : Nat) (hl : 7299 ≤ i) (hi : i < 7350) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State18) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh18) (i-7299) := by
  simpa only [show 7299+(i-7299)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25FreshAt18 (i-7299) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7350, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State18) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs496 : i < 496
  · by_cases hs493 : i < 493
    · by_cases hs492 : i < 492
      · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin0Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin3Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin3Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
    · by_cases hs495 : i < 495
      · obtain ⟨lo,hi,eq⟩ := origin5Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin5Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin12Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin12Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs500 : i < 500
    · by_cases hs499 : i < 499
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
    · by_cases hs501 : i < 501
      · obtain ⟨lo,hi,eq⟩ := origin16Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin16Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · by_cases hs504 : i < 504
        · obtain ⟨lo,hi,eq⟩ := origin17Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin17Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
        · obtain ⟨lo,hi,eq⟩ := origin18Eq i (by omega) (by omega)
          have v := h (seedRef i) (by omega)
          rw [origin18Lift (seedRef i) lo hi, ← eq] at v
          unfold seedMask at v
          rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
          exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 66 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh19) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 64, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh19]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg64 : ∀ k : Fin 2, wantedMask (64+k.val)=outMask (64+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25Fresh19]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<66) : wantedMask (i)=outMask (i) := by
  by_cases hh64 : i<64
  · have h := outPg0 ⟨i-0,by omega⟩
    rw [show 0+(i-0)=i by omega] at h
    exact h
  · have h := outPg64 ⟨i-64,by omega⟩
    rw [show 64+(i-64)=i by omega] at h
    exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<66) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.u25State19]
  by_cases h : i<7350
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7350 < 66 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7350) hj
    change Sat f (wantedMask (i-7350))
    rw [q]
    exact outGood f good _ hj
