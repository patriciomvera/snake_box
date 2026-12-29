import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x10e004, 0xe005, 0x6f5c08802400a0030010005, 0x6f5c0aa0440120074010005, 0x16005, 0xdebe7981b00d006682e016008e04401940aa0290120060018005, 0xb401a005, 0x13401a005, 0x26005, 0x37ae06502680a4028005, 0xe806402a005, 0x2a806402a005, 0x2a807402a005, 0x2a80d402a005, 0xdeb83a01b00cd05481c4030005, 0xd8566e82300d906a03240740380100070032005, 0x1b0a08c036419209901c007c032005, 0x46005, 0x1680a404a005, 0x3280a404a005, 0xdebec2c4b20f0073039019806102680e8052005, 0x6f5f61425907803300e206503080e8052005, 0x6f5f4240cc05601940c20500268110052005, 0x32813408a005, 0x32815408a005, 0xd850330098005, 0x6c2b3cc0ad04681840ba005, 0x35342a009602b00d6005, 0x34018c0b0053028012c08e046022010e006, 0x118831814c096047022010e006, 0x22907403601920c6053025810e006, 0xdeb8a800e20610100038018008, 0x6f5f61421d07f03c01cc0ce05502a410e06101d0080018008, 0x8c016007002000c8058028008, 0x118030815c0700370100064028008, 0x1bd7d85684811e08702680e8040008, 0x1bd7d63684843a0f207483301920a90438134040008, 0x290110048014009, 0x43203a00f007002400a, 0x37afb0ad2003a01ce0d806683241700a9050026410e06101d009003000c, 0xa603300fa065030813408800c, 0xa200d, 0x11a00d, 0x6f5c0bc03e010007c02c00e, 0xa200f, 0x11e00f, 0x2a807302e01600aa014, 0x4c806402e015, 0x2e81540a6015, 0x12a015, 0x5580e606102c015c03e016, 0x5580ec05e02c015c0a4016, 0x12e017, 0xdebeb1b5359e60d403c81d40e806c03541920b805682a413208702680c0040018, 0x6f5f6140f007403981c80d806803281700a904c821c0cc06402680e8040018, 0xcf306601b00b805a821c044018, 0x1a3e0cc036017008804380e4052018, 0xa802500e106b8324170099047021c052018, 0x37afb0ad2003c81d00d806683241700ac05482801320870328184074018, 0x37afb0b07803a41b00d006603241700a9050026412c08e04381c4098018, 0x3181700a6050026412c094047022010e018, 0x1b00d006302e01600ad0530280132094047022010e018, 0xcf308881c80e106603241700a004c822010e018, 0x3a01b00d006482e01600a004c823010e018, 0x11183a01ce0e106603241700a904c823410e018, 0x1b00c605c029814009904b023810e018, 0x70836019a0b805682a414009c04c823810e018, 0x7383901980c905c02a414009904a023c10e018, 0x7403601920b804c823c10e018, 0x22311086601b00b804e026410e018, 0x54012807283601a00c905c02c01520a4050026410e018, 0x1d00d8064831816e0a9050026410e018, 0x11883601700b5050026410e018, 0x4440e806c03401920b8050026410e018, 0x45a0e806c03401920b8050026410e018, 0xcf303d01c20d806b035419a0c405c026410e018, 0x3920d706a82e01400990490228110018, 0x3601a00b805802801320940470230110018, 0xcc03841b00b804c8250110018, 0x492018, 0x184042019, 0x3c80e4052019, 0xbc02000f2068032818406a019, 0x12e05e01000790328154070019, 0x1bd7cdd07203500e807383401920b805802a4140096047021c0aa019, 0x3c81840b2019, 0x920132019, 0x1a9acdd00e803c01c, 0x2b807c02e815009801c, 0x679813801c, 0x18404201d, 0x5801c006102b815409e01d, 0x3081740aa01d, 0x3e81840ba01d, 0xcf3028813c01e, 0x18404201f, 0x30817c0ae01f, 0xdeb838010007903781b40d406803301900c205802800e8044020, 0x1bd7d8506a01f00f00740380152099047821c0c205802b80e8052020, 0x37afb0a07803a01ca0e106c03401980b8054828010e0790388198074020, 0xb003800fe079030815c0a0020, 0xb002000c205e02e01600a0020, 0xb003800c205e02e01600a0020, 0xb0038010006102e01600a0020, 0xb0038010006102f01600a0020, 0x1a9acdd0184074021, 0x4b817803f81e40be05802a00e0068022, 0x1b670b803c00f207203881a80d00640278134074022, 0xb803c010007203881a80d00640278134074022, 0x3f01f00e406a0330190074022, 0x42207203501980c8022, 0x43007203501980c8022, 0xcf466ec144022, 0x6f5c0e806c0340194088024, 0x14a025, 0x5c02a410e028, 0x6f5c0fa079032811005a029, 0x1c4062029, 0x3c80e406a029, 0xbc02000f206802c015406a029, 0x3c80e406e029, 0x3c8104072029, 0x25c07001e4072029, 0x37afa9b12c87381e00e1066032810e0710328184074029, 0x36161700780398152080038819409e029, 0xb802a410007d03881940a0029, 0xd7a6b1f47c17804c825c10e08003c81940b0029, 0x5c015207903881b00c2029, 0x3c81a40ca029, 0x3c81c40d2029, 0x54829c14a029, 0x7482a414a029, 0x7482a414e029, 0x7482c4152029, 0x960152029, 0x3ac1a00cd05802b414009d047022009802c, 0x6a6815802c, 0x4ba02c, 0xa0030010006102080e006a02d, 0x3881b40ca02d, 0x3e81c40da02d, 0x3591a14047821c09c02e, 0x3424199077034019a0a9050023810e02e, 0x6a6815c02e, 0x3881bc09e02f, 0x3f81c40de02f, 0x347c1a807403941700b0054821c06c034, 0x6a683680f305e02e0148034, 0xd4d6900168034, 0xd4d690016c036, 0x3c81dc0ae037, 0x5e0100079032816008a038, 0x1bd7db383c00f207103401600a0038, 0x12e05e010007903281600aa038, 0x5e010007903b01940b0038, 0x5e010007903a01a00b0038, 0x5e010007903b01a00b0038, 0x2f008003c81cc0b0038, 0x347e0f006001c008003a, 0xd4d07002000bc05c028008003a, 0x1a4107482a409003a, 0x6f5f615a9a078023c10e071032818409803a, 0x3591a3f07c033009803a, 0xd85033809c03a, 0x36141c8074039419208804381840a203a, 0x6f5f5340f006682e01520a6050023811a08703881940c203a, 0x6f5f617a9a07803a01c20cc05c02a413208703881940c203a, 0xdebec2b4800f807803a01ce0e006682e015209904381940c203a, 0x347e0f007301c00ca03a, 0x1bd707802e015209904381e00cc03a, 0x42007e03e01c80d403a, 0x6f5c1e00c805c02a410e03a, 0x1b66d85e9041d403a, 0x6a6b47e03a, 0x6a7348203a, 0x1fc0ee03f, 0x12404001c00d0066830417009d04c8238110040, 0x8003781820b704f826411c040, 0x6a68180040, 0xf807802040c2041, 0x18a045, 0x192049, 0xd6307201ca0c9054821c09c04c, 0x6b23534170078033011e08704001c40ca04c, 0xd646a6c19804c, 0x6b1819804c, 0x1840a204d, 0x3081740aa04d, 0x96419a04d, 0x1ce077034019e0ca064823810e04e, 0x6b1839c0ee065032410e04e, 0xd646a6c19c04e, 0x6b1819c04e, 0x1840a204f, 0xcf305801c0080030815c0aa050, 0x36159e60b003801b20c904c82000c2050, 0x2e00f003c81c40d6050, 0x1b0b07802000d6050, 0x353a25c12405c01980a904001c40da050, 0x4081840ba051, 0x1c40c2051, 0x5480a8053, 0x1af406b03500ac054, 0xd7a6b1c1a8054, 0x6c281a8054, 0x2a012e05e01c008003c81940b0055, 0x3c81840b2055, 0x3e81840ba055, 0x3c81d40ca055, 0xd7a6b1c1ac056, 0x6c281ac056, 0x3c81840b2057, 0x3f81840be057, 0x3f81e40ee057, 0x5801c008003081780b8058, 0x2f008003c81cc0d0058, 0x5e010007903b01d00d0058, 0x4081e40c2059, 0x1b2059, 0x1be05f, 0xa802e007903881b80d0061, 0x4081e40e2061, 0x4081f40f2061, 0x4081fc0f2061, 0xd7a83c0102061, 0x1bd7cf407241c00d0051028011c061, 0x9241c2061, 0x9741c2061, 0x1b66d8581a80cc064, 0x1e00e607201c00cc064, 0x1b0b07801c00cc064, 0x6bd40cc064, 0x2c40e0064, 0xd9c6c2c1c8064, 0x1d40da065, 0xe6065, 0x3e81e40ea065, 0x1b0b07301f80f8065, 0x1ca065, 0x1b66d9b83940d4066, 0xd9c83980d4066, 0x1b0b07803980e0066, 0x6d9b6162a012e01e40d4069, 0x1d2069, 0xf007303900e006b, 0xd8583c00e006b, 0x1da06d, 0x358c1ce0d703281920aa054821c0e206f, 0x1fc0ee06f, 0x1de06f, 0x6d941e40f003f01f00e4070, 0x36161c807803601a00cd06482a410e070, 0x1b0b0748324152070, 0xdb283c01d6070, 0xd8583cc1e0070, 0x6d9c1e0070, 0x6e481e0070, 0x1e6073, 0x6d9b616073, 0x1f2079, 0xdc983ac0fc07c, 0xdc983cc0fc07c, 0x202081, 0x11183841a00b00470230110087, 0x67981d00d806a83241700a004c823c110087, 0xe807203601a00cc06482e014e0a004c8250110087, 0x76034019a0bc05802b815a0a70520280110087, 0x2a4112087, 0x116087, 0x114838419a0ad054828011c087, 0x11183841a00cd05682a411c087, 0x6a01d00e506c03341920b805802a411e087, 0x2bc11e087, 0x33c11e087, 0x126087, 0x4f826412e087, 0x5b826412e087, 0x6b826412e087, 0x31c12e087, 0x43a0c6053027c132087, 0x1b20c60530284132087, 0x146087, 0x5b82a414e087, 0x7382a414e087, 0xd403a01700b505782b4152087, 0x37ae1a907802e0152087, 0x118039c1c80d00660324152087, 0x67832418e087, 0x73832418e087, 0x11103c81d40e806c0334192087, 0x7201d00d806b8340192087, 0x8881d00e706c0340192087, 0x6a6b376087, 0x8c41a00cd060827411c088, 0x114834019a0ad054828011c088, 0xcc03601700a004c8258128088, 0xd403a01700b00548298148088, 0x7201d00d00648318188088, 0x7201d00d8068032418c088, 0x7201d00e506c0334192088, 0x21d04f027012408a, 0x22304f027012408a, 0x27412a08d, 0x22306602b013808d, 0x2f413a08d, 0x5682ac14a08d, 0x33415a08d, 0x6a8274132095, 0x2f413a095, 0x36c0f305c02dc14c096, 0x28413a099, 0x28413e099, 0x384142099, 0xd4d66e8142099, 0x6a01d00b505682a414c099, 0x7201d00d50668324152099, 0x6c8354192099, 0x6c835c192099, 0x708364192099, 0x679813c09c, 0x5e82d415a09d, 0x1a20a1, 0x4420f207503981c80a2, 0x4440f207503981c80a2, 0x4580f207503981c80a2, 0x22107f83981c80a2, 0x5a82b41520a5, 0x7282b41520a5, 0x39418a0a5, 0x2c415a0a9, 0x7201d00d806803241880a9, 0x3900e5066832418c0a9, 0x7483941920a9, 0x74839c1920a9, 0xd7a83a41920a9, 0x6a81580ab, 0x4ba0ac, 0x1820b1, 0x6a83341920c5, 0x34419a0c9, 0x3841a20c9, 0x7281980cb, 0x1ce0e5, 0x36ce0eb, 0x1ea0f3, 0x37ae119, 0x37ae129, 0x37ae12d, 0x37ae141, 0x37ae14d, 0x430153, 0x37ae155, 0x37ae157, 0x43015d, 0x37ae161, 0x37ae171, 0x37ae179, 0x438199, 0x440199, 0x444199, 0x450199, 0x462199, 0x4581ab, 0x4581af, 0x4501b5, 0x4581b7, 0x4461c1, 0x4581c1, 0x4381c9, 0x4401c9, 0x4601c9, 0x4461cb, 0x4461cf, 0x9744b2249, 0x542259, 0x34259e7, 0x34299e9, 0x347da13, 0x3481a15, 0x3535a41, 0x358da9b, 0x3591a9d, 0x3615ac7, 0x35e9ac9, 0x36cdaf5, 0x366db0b, 0x36c9b0b, 0x35419e0cd06482c014c0a004c8238110087, 0x37afb0acf3038419a0c905c02c013208f044021c0f20680328130048018, 0x33cc0f007303901c20d506683241700b0053028013208e044021c098018, 0xd403a01ca0e106683241700b00548298132087, 0x1bd707802e015209904381980c003a, 0x37ae2a007001e40e206d03501a00cc06101d0088040019, 0x7803981c808103c81c80e0061, 0xd8505801c00cd06482c0140099047822010e0800308130074020, 0xd85072019a0c904381e40c2059, 0x37ae0f007483801700a904c821c0cc03a, 0x1bd7d8503a01c00d8064828011c088043818409c03a, 0x6f5f6140f007003301700a904c821c0cc03a, 0x1af4d63839c1700a6050026411c08703c81840b2018, 0x1b0b07802040f2061, 0x6f5c1e00e006602e0152099043819809803a, 0xdebea681e00e006602e01520a004c821c0cc03a, 0x6f5f616259078038019809903c81980c204d01d00a4032005, 0xdeb89201e00e006602a410007903881a80cc06102680e8052005]
def ts : List Step := [⟨0x6f5c1e00e006602e01520a004c821c0cc03a,56,0x2bc032405d80260066035802f805a01aa035003200d1022a00d00c7803c008605f00c9010b000800200b00162030003bc0c0811b024003c40558031001203e8014001702ba001c07300fe0304040807f8194009e064c04300c5017406440c80187015201cc000018e⟩, ⟨0x37ae0f007003301700a904c821c0cc03a,27,0x4b40918137026c050408c01950240046c0788194009e064c06280ba032206400c7010c022400000430073015602a40c3818c⟩, ⟨0xdeb83c01c00a903c81c40cc06101d00a4044019,9,0x1880188032003f808102ec02180b18050⟩, ⟨0x37af9e8cf303a01c00d506683241700a9050026410e061,7,0x384084013b027804640858153⟩, ⟨0xdebec281e00e005c02a41320870400198074019,51,0x30c09580a401ca0150070818a006803a001080cd001603300cc017702f005e409c817a015a04900bd817c02fc04640858025000800200bb015902c4059008e818c0178054c0cb00ab00a0014402a817500ac02180cb8187015201cc0088000⟩, ⟨0x6f5c1e00e005c02a41320870400198074019,49,0x2602c200ac02c002f00140008014802c01ac01a0057806a01f403b004d809a00a6025c0290013030403c807a80e601fc066407f8197013a05d402a805600a20140012801100080020000017602c405900548187017806580430073⟩, ⟨0x37afb0acf303a01c00cd06482a41320800388184030005,4,0x18603200070162⟩, ⟨0x1bd7d4d67983500e8070034019a0b8054826410e08003c81940b0055,31,0x42809d00f6028004700a3014901280164038815000ee000c00c00d0019a0200009810b004a00440020008000005d8043007302c805ec09c8124⟩, ⟨0xdebec281e00e005c02a413208704001980a203a,75,0x2bc019806d003600c80158030019e04e801a00d6012800f0030000d0062015c001000300e402d009400d20252046c09e811f01ca063405180a4018200a4016002500220010004017602b60580070818a01d0067006700cc033002a408e819b02ee05e4056819a0318000003480bc010c01cc0b1010b030e04640bc017a02f6054c0cb00ab027204900be017e⟩, ⟨0x6f5f6140f007002e015209904382000cc03a,39,0x34809100c201860674070818a01d006700cd80ce019806600bb817802f205e809c8069015a04900bd817c02fc0464000010b02c404740548187031802f0043007302a60658055819a⟩, ⟨0x17807002000f207103681940b0029,6,0x3d00890136022c0750081⟩, ⟨0x6f5c1e00e8070033415208003c81c40cc06101d00a4030005,21,0x2600be01680378061033e035c06d00c40190003806e007f01020010004001102ec02180b18164⟩, ⟨0x6f5f3d00e807003601a00c906302e0140099044021c0c2018,4,0x1c204a80220119⟩, ⟨0x6f5f5e9a9ad2006a01d00e0066832418c0b8054829814009904382000f20650308144074018,39,0x27004b0078012a045001e0031000402d009480e10222030006500cb033805dc0bc80ad023200940088004001005900098000010001cc06d013c027a06840bc017a02a6042c01480c1⟩, ⟨0x1bd7db2eb1c5400f207803801ac0d404001e40e40700328160052005,14,0x7d00d500e80360044801801a0033406880cb02c8060007f8080⟩, ⟨0x6f5c1e00e005c02a414009904382000cc03a,52,0xba015c07d006000c803280ce017700ce01a00bc81a200d202b40be01a3027a04f006d01a1021605d80430162023a054c07f00e60300040808d812001e202ac038017802f402b007e8182033c03fc0d0019a032c06300c380a900e604640088000⟩, ⟨0x37ae0f007002e015209904382000cc03a,24,0x24204b408c0137026c0690090011b01fa03f807881a0030406780cd010c0224000003980ab0152061c0c60196⟩, ⟨0x37ae0f007002e015209904381980ca03a,16,0x312029c07580ee020606300cb00dd032002a4057017d02fe03800d28187⟩, ⟨0xdebec281e00e807003341700b0054828012c08704081f80f807003301900c205802a8144074019,28,0xa803d00a580e100da047c088802e0146031c06081190022057c08e8153015604900be017e02f005e8057017d02fe03800058000⟩, ⟨0x74039c1b00d006482f41700a9050026412c087,15,0x4d00960117024e05c00b4012a003c048008d810c0224042c0008000⟩, ⟨0x6f5c1e00e006c02e015209904b021c0cc03a,41,0xe10256043c07281a8013e05b80908119021604740c60153032c02ac08301050208037c06f010001ba04e40920151016405f00bf01900166040c054817802f402b80be817f01c006940c381a6⟩, ⟨0x37ae0f007002e01520990438198074019,61,0xb101b60254033002200c4017002f00d2001e004009e81a9034e00d0010800b00a20464012807300220010004000002b2058808e810601ba037c06f00d900d2054405900b3020603300cc017702f202b40bc017a015c05f40bf80e0027204900be017e032c06300558190034a061c05481a6⟩, ⟨0x37ae0f007003601700a904c821c0cc03a,23,0x4580d481a1021606300a98196015604e4092017c02fc0640054817802f402b80be817f01c006940c381aa⟩, ⟨0x1bd707803801700a904c821c0cc03a,71,0x4c800e001b023601b4072811f005c02d8051800c00b8016c0898059027e02c0070806201a404f40d5804f03540698066019802ee05e00a8817902f402c809c8069015a0490057017c02fa05f80bf819001b2037805980df01ba038008301a502a602f00cb018c0232042c0008011000005d8043007302b6057c0b1011d0156040c0548187⟩, ⟨0xdebec2b37425907803901c20cc06482e013208804382000f20710340184074029,37,0x6c017c035c0aa80d302e605d0069003e007205dc0168179003e01a4056800702f8005400c817e004a00440020008000005680b2013800ac038806200c801f203700bb0163⟩, ⟨0xdeb83c01d20cc05c02a413208704001c40cc03a,45,0xd300fc034401d8039016e028805c00b901d200500d680f0018803200858176010c01cc0ad016302c8040c0548154027c04e002b00e20358061c079814d029805fc0a7007002f005e805000b5015604640088000⟩, ⟨0x6f5c1e00e906602e015209904382000cc03a,60,0x1a80194069810500340348012004d0072059400b002302ee01380348179005000c405d000702f802a000b8009003205f807280fc020006b8038017802f402800a6014d010a0464085802500220010004000002ec0218039815a02ba058805a80a902a804f8055813800ac03880d60187⟩, ⟨0xdebec281e00cc05c02a413208704001c40cc03a,30,0x34806302f806b40bf010b010c055009f00ab027006bc040807002f005e805700c600fe02a403980e301c406b00b180c8030e04640088000⟩, ⟨0xdebed9f5340f007403301700a904c821c0e20660320164074020,48,0x20200d4035814f017c03dc05c80ca01a2033806980110000047401c804402b405a80b5804a02e805540b9804900ac03880aa013e015604e00d600750188032007c80dc010202a40bb008600e6058c0c380e702ee05e40568157⟩, ⟨0x37afb0bd4d69001e00e806602e015209904381c40cc03a,46,0xa10120012404d408a0047023405440b30095016400e003c007600f202600d8815701c8029803480ad021604740b6804a027001580710154027c06b0055808100e603100b180c8030e02a4038017802f404640088000⟩, ⟨0x6f5c1e00cc05c02a413208704001c40cc03a,46,0x5e80bf00d8035c06980b801a205fc073807b02f806c80d800ae01f2031806200c801b801fc04080110000058c0b200a901c600e4022015a02ec0218039817402aa05cc02481af00ac03880c38154027c02ac09c01ac⟩, ⟨0x1bd7d8503c01d00cc05c02a41320870330194074020,44,0x400514098811f008005940b30128007a01340270109029200c400b0017001203b808c810b004a01cc008800400100474022004900ac03880aa013e015604e00d6000701740064000018702f202b40be017e⟩, ⟨0x6f5f6140f006602e015209904382000cc03a,47,0x5a40270172025c05280978148028e011801b0040007e03a00da006902f800640bf010b02ec0218039815a02aa05cc02481af00ac03880c38154027c02ac09c01ac00e005e00bd00ae02fa05fc0c000ff036604640088000⟩, ⟨0x37ae0f006602e015209904382000cc03a,36,0xfc063c05100b9001200c4027016900820478090011b02ac039807881b502fe060007f81b3008806bc000010b00e6059008180a902a804f8055813800ac03880d60187⟩, ⟨0x7803a41920a904081e40cc061,6,0x7580e5031205300a680dd⟩, ⟨0x1bd707803301700a904c821c0cc03a,41,0x147025e01180980144013e01000b7803f009201280db8151016405f00bf0104020a04000c800de0166037c06e8106036c04640bb008600e6056808180a902a804f8055813800ac03880d60187⟩, ⟨0x1bd7d8503c01d20b8054826410e08003881980ca03a,46,0x498077019c050c0b6008702680134066010e021a01080528185011002840458119021605900aa013e0270015807101ac017806e004300f301080214041814d029802ac03f80a9030e01cc0b1817702f202b40be017e⟩, ⟨0xd8503341920b8050026411008703c81840b2018,8,0x980330069018b019c034c0860112⟩, ⟨0x361408f04381c40de03a,7,0x24004780a3022004440be017e⟩, ⟨0xdebec281e00e905c02a413208704001c40cc03a,53,0x8c015402200488126011c05a001b809400ee03300c281bb00dc035c0dd01b902ee05e4056817c02fc042c008800002c8055009f013800ac03880d600bc03700210042814d0298028005a80ab00fe031006400f901b802a40798176010c01cc0b18187⟩, ⟨0x6f5c1e00e905c02a413208704001c40cc03a,47,0x60c06000ca01a200e406700d3011a036004880f801da03a803e007d01d206f007800c40190037003f810b02ec02180ad016302c802a409c005601c406b00c381b801e602100428073029a05300bf814e02f4028005a80ab⟩, ⟨0x37ae0f007482e015209904382000cc03a,39,0x41c0b3802a0070001404c80cc030a06100bb81790150004c0dd00e501f806f40a6014d010a02100798000021605900548154027c02ac09c00e300ac03880d60187017806e00430073⟩, ⟨0x67981e80e106b035419a0c905c026410e018,3,0x12c0a9013e⟩, ⟨0xdebec2b4800e807083341920b8054826410e08003c81940c203a,35,0x2c80a88079000a026406601bf02b000e80b200e3007205680bb00860374042c003001201100438024813802a8011002b00e2027c01cc000017702f202b40be017e⟩, ⟨0x37afb0a07802e015209904382000cc03a,38,0x410046030c039407401c0004e0048003008802f805f80bb008600e6056808e80a9021c012409c0154008802b80be817f030003fc00701be000006e009f00ab00ac03880d60187⟩, ⟨0xd4d690033014006c03001700b4056022010e08003080e8052018,6,0x4500380164025004400ad⟩, ⟨0x1bd707802e015209904382000cc03a,50,0x3c809e013201f8065818f02f807080928133008a013800e804802d2048008d817202e2039807880fb038202b80be817f030003fc087000e009201100df010b00020000039815c02c802a40aa013e015604e0071805601c406b00c381b8⟩]
def os : List (Nat × Nat) := [(405,0x6f5c1e00e006602e01520a004c821c0cc03a), (406,0x37ae0f007003301700a904c821c0cc03a), (407,0xdeb83c01c00a903c81c40cc06101d00a4044019), (408,0x37af9e8cf303a01c00d506683241700a9050026410e061), (409,0xdebec281e00e005c02a41320870400198074019), (410,0x6f5c1e00e005c02a41320870400198074019), (411,0x37afb0acf303a01c00cd06482a41320800388184030005), (412,0x1bd7d4d67983500e8070034019a0b8054826410e08003c81940b0055), (413,0xdebec281e00e005c02a413208704001980a203a), (414,0x6f5f6140f007002e015209904382000cc03a), (415,0x17807002000f207103681940b0029), (416,0x6f5c1e00e8070033415208003c81c40cc06101d00a4030005), (417,0x6f5f3d00e807003601a00c906302e0140099044021c0c2018), (418,0x6f5f5e9a9ad2006a01d00e0066832418c0b8054829814009904382000f20650308144074018), (419,0x1bd7db2eb1c5400f207803801ac0d404001e40e40700328160052005), (420,0x6f5c1e00e005c02a414009904382000cc03a), (421,0x37ae0f007002e015209904382000cc03a), (422,0x37ae0f007002e015209904381980ca03a), (423,0xdebec281e00e807003341700b0054828012c08704081f80f807003301900c205802a8144074019), (424,0x74039c1b00d006482f41700a9050026412c087), (425,0x6f5c1e00e006c02e015209904b021c0cc03a), (426,0x37ae0f007002e01520990438198074019), (427,0x37ae0f007003601700a904c821c0cc03a), (428,0x1bd707803801700a904c821c0cc03a), (429,0xdebec2b37425907803901c20cc06482e013208804382000f20710340184074029), (430,0xdeb83c01d20cc05c02a413208704001c40cc03a), (431,0x6f5c1e00e906602e015209904382000cc03a), (432,0xdebec281e00cc05c02a413208704001c40cc03a), (433,0xdebed9f5340f007403301700a904c821c0e20660320164074020), (434,0x37afb0bd4d69001e00e806602e015209904381c40cc03a), (435,0x6f5c1e00cc05c02a413208704001c40cc03a), (436,0x1bd7d8503c01d00cc05c02a41320870330194074020), (437,0x6f5f6140f006602e015209904382000cc03a), (438,0x37ae0f006602e015209904382000cc03a), (439,0x7803a41920a904081e40cc061), (440,0x1bd707803301700a904c821c0cc03a), (441,0x1bd7d8503c01d20b8054826410e08003881980ca03a), (442,0xd8503341920b8050026411008703c81840b2018), (443,0x361408f04381c40de03a), (444,0xdebec281e00e905c02a413208704001c40cc03a), (445,0x6f5c1e00e905c02a413208704001c40cc03a), (446,0x37ae0f007482e015209904382000cc03a), (447,0x67981e80e106b035419a0c905c026410e018), (448,0xdebec2b4800e807083341920b8054826410e08003c81940c203a), (449,0x37afb0a07802e015209904382000cc03a), (450,0xd4d690033014006c03001700b4056022010e08003080e8052018), (451,0x1bd707802e015209904382000cc03a)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 405 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x29d94e0a6653229014189f44f8279139c9cc4e125f92a494c49e23a11bc8544271e50f087803971b40cec6162ad15589e04de26212287983b41d40d906bc3501870c3053428a141085841c1fc0bd05a82cc15c0ac053829414009604782300f407202e80dc05e02b else (if page<2 then 0x4d7a6a13429994ada55d296933496a4ad246910465a17906e7fb3fb1fd0fce7e53f21f6cf4e7893c39e14f087833b61ce8e567263879c10de26ee3761b28d806bb3531a90d0a67d317988cbe25d22cc95b8aca5642ab9544aa054f2a71528a8e5442a114fca7c53d else 0x7dbbe3df12f6f7a8bd35e80f3e772bb29d76e4b6ec36f9b06d7c6aab311984cbd65db295934c97648323d91cc7d63db1d98e8c6c62f3155846c22610b06d82cc15607afc97c0ba15ce2cdd5fcaf9574aad9556a8454128f145ca2b501a7753b49d84eaa74d37e9b3)) else (if page<5 then (if page<4 then 0x96acb4259b27c92cc91648323e91ec8da44321f906c7ea3b11d58e9473e3991c88e3c7163711af8d5c66232918f8c346122e516c8b0c5822a914f8504242101074839c1c20dd06a83441960c705c82d415e0a9051827c12205d00c804bfedfeeff57f23f81f76fb9 else 0xb0257debed5f5aef575ab975c9ae056feaff55caa8d37e9af4d1a66532694f4a5a44d2168f946ba30d1668ab443a1d50e286d430a17508283d41ba0b504e8193f09f64fae7cb3e49f14f6e7b33d59ea4f3a79b3b99daceb67513a79cecd4e67f33e99c4c2e60d2d6) else (if page<6 then 0xd866c2f615b09d83ec1b60bb04d81ebbf5d3a8ad3f69ef4efa76d34699b4a9a4dd2168db441a1ed0ee873437a08cfa676f39d9c2cdde6d3353989caae52326b913c8263430af844c206022ee1740b9bdcb2e51727b8edc72dff6cfb5ddaeacfb67ab3c59decc5618 else 0x1b90dc7ee3b717b8adc2edff6edb75db9edcb6e1b6bdb1ed83685b24d8f6c4b623b0f))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 6937 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg384 : ∀ k : Fin 3, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 6937 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 387) : 0 ≤ seedRef (i) ∧ seedRef (i) < 6937 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 6937) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.u60Bank66489) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg387 : ∀ k : Fin 3, 6937 ≤ seedRef (387+k.val) ∧ seedRef (387+k.val) < 6994 ∧ seedMask (387+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (387+k.val)-6937) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 387 ≤ i) (hi : i < 390) : 6937 ≤ seedRef (i) ∧ seedRef (i) < 6994 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh1) (seedRef (i)-6937) := by
  have h := origin1Pg387 ⟨i-387,by omega⟩
  rw [show 387+(i-387)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 6937 ≤ i) (hi : i < 6994) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh1) (i-6937) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 6937+(i-6937)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25FreshAt1 (i-6937) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg390 : ∀ k : Fin 15, 6994 ≤ seedRef (390+k.val) ∧ seedRef (390+k.val) < 7057 ∧ seedMask (390+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (390+k.val)-6994) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 390 ≤ i) (hi : i < 405) : 6994 ≤ seedRef (i) ∧ seedRef (i) < 7057 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh2) (seedRef (i)-6994) := by
  have h := origin2Pg390 ⟨i-390,by omega⟩
  rw [show 390+(i-390)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 6994 ≤ i) (hi : i < 7057) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25State2) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh2) (i-6994) := by
  simpa only [show 6994+(i-6994)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25FreshAt2 (i-6994) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<7057, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25State2) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs387 : i < 387
  · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
    have v := h (seedRef i) (by omega)
    rw [origin0Lift (seedRef i) lo hi, ← eq] at v
    unfold seedMask at v
    rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
    exact v
  · by_cases hs390 : i < 390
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 47 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh3) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 47, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<47) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<47) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.u25State3]
  by_cases h : i<7057
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-7057 < 47 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-7057) hj
    change Sat f (wantedMask (i-7057))
    rw [q]
    exact outGood f good _ hj
