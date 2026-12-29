import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
def ws : List Nat := [0x10e004, 0xe005, 0x6f5c08802400a0030010005, 0xcd1046013005801c0080010005, 0x34012005, 0x148044012005, 0x148064012005, 0xe804401a005, 0x16804401a005, 0x1ac6070836018209904b004401a005, 0x16807401a005, 0x26807401a005, 0x4400a0030010004401c005, 0x23004100c8058022005, 0x9402dc06e030014805c022005, 0x1bd7d36099c1500410100064022005, 0x23805c0208074022005, 0x4a00700300148098022005, 0x4a00ce03701800a4022005, 0x25006802080a4022005, 0x19d008c03841820a101c00dc022005, 0x1bd713380e00600290100064028005, 0x8e018409a03c0100074028005, 0x6402a005, 0x7402a005, 0x19a404e026002a005, 0x4a006e03001780a4032005, 0xa404a005, 0x24c06601b00b804e006, 0x114831814c096047022010e006, 0xcbb04401200500180080018008, 0x46007002000c8058028008, 0x4600b00380100064028008, 0x12808c030416e0a8034010406e0290120064028008, 0x19a208c0260070037010007c028008, 0x6f5f4d80b7040010406e0300148090040008, 0x4a00700300148098048008, 0x4a00d00380148098048008, 0x4a00d003801800a4048008, 0x4a00d004101800a4048008, 0x4d82500b603380f807003701900a4048008, 0x4a00ee06701c00a4048008, 0x112009, 0x4700b803c010007402800c, 0x1bab08e030417a061010007402800c, 0xdd5e6881820bd030808002800c, 0x11a00d, 0x11e00f, 0x19d0060828403c010, 0x65d8120010, 0x208084032011, 0x308104042011, 0x1a400540104062011, 0x122011, 0x4700b80410100074034014, 0x1bd702d80f807803b019008003a014, 0x8240e803c01c00c8048014, 0x6f5c0e803c01c00c8048014, 0x12a015, 0x4d80ec03b01c00dc04c016, 0x1b807c032017, 0x99c07e017, 0x12e017, 0x19a20cc03601700a004e824410e018, 0x6688130018, 0x20808403e019, 0xce80184042019, 0x3a81c00d80438180082019, 0x1af407981840b2019, 0x132019, 0x1d807c03a01b, 0x37579a212504001e60e105e02e814009e04c82280f801c, 0x668813801c, 0x20808403e01d, 0xa002000c204101f00e006001d, 0x10407a01d, 0xdd587f02000f305e01840ba01d, 0x674013c01e, 0x2080fc06e01f, 0x2080fc07601f, 0x14003f81c408203c01c00dc052020, 0xa0020008203e01e00e0060020, 0xa001f40c204101f00e0060020, 0x33a011e048823c10e06102d80f8076020, 0x608104062021, 0x60810407a021, 0x60810407e021, 0x67401a00b805802641220880438184082021, 0x608204082021, 0x142021, 0x3380dc052027, 0xfc05e027, 0x99c066027, 0x1a40ce027, 0x69b0150028, 0x1a6c02080e8062029, 0x388104062029, 0xe406e029, 0x104072029, 0x6d4b6460e607201c40d2029, 0xd3600e805c02c, 0x67f015802c, 0x7602d, 0xd36010407a02e, 0x7602f, 0x15e02f, 0x1babcd1030417a06102080f8070030, 0x60810407a031, 0x60810407e031, 0x1a4005401c4082031, 0x162031, 0xec06e033, 0xdb03d81700b7059029812c036, 0xd2067f416c036, 0x4ce036, 0xfc076037, 0x99816e037, 0x10407a03b, 0x3f810407e03b, 0x1a4006082c412203b, 0x1a40078830416203b, 0x17603b, 0x60810407e03d, 0x1f408203d, 0x60820408203d, 0x60820408203f, 0x17e03f, 0x494040, 0x4081c40c2041, 0x4081f40c2041, 0x4081fc0c2041, 0x4081fc0fa041, 0x6082f4142041, 0x808304142041, 0x6082f4162041, 0x6082fc162041, 0x808304162041, 0x6082fc17a041, 0x80830417a041, 0x80830417e041, 0x1d40ca045, 0x3c01c80e006a03481980c8048, 0x6a68190048, 0xd646a6c19804c, 0x6b1819804c, 0x7082040c2051, 0x7082040c2059, 0xd916bd41b405a, 0x7082040c205d, 0x1ba05d, 0xf004001c20de06c0340140060, 0xd9103cc1c0060, 0x998494060, 0x7083741a2061, 0x36a1b2107303900cc064, 0x1d40d2065, 0x1f40ea065, 0x1d2069, 0xd9083e01e00ea03c01c80e006a, 0x36460f007501c80e006a, 0x36fdb4f07803a80e006a, 0x36460f807501e00e406a, 0xdbf6d441d406a, 0x6d4c1d406a, 0x34d806b, 0x1e2071, 0x6ea3642072, 0x1e6073, 0x36fe10007983841700a004c825010e078, 0xdd56c841f0078, 0x6dfc1f0078, 0x1ba907f03f00fc07c, 0xdd587f02000f307082f013a07c, 0xdd587f02000f307882f015a07c, 0x6eac3f8100079833417807c, 0x6eac3f8100079837017807c, 0xdeb6ea41f807c, 0x6eac1f807c, 0x6eac1fc07e, 0x202081, 0x69b0124086, 0xbc05b828013a09a04c8230110087, 0xd8063029814009f04c8238110087, 0x12504001820ba05b82c014009f04e0244110087, 0x10e86403180ea06082f41600a004e0244110087, 0x3f20f107403601920b004e8244110087, 0x3d81cc0e106b03041700b705902c014c0a004f8244110087, 0x4001ec0d006082f81780b805b82c81600a60500244110087, 0x45a0f107403601920b00500244110087, 0xc8038419e0b00500244110087, 0xd3609283320bd0500244110087, 0x66016e0a004c8250110087, 0x4c8244112087, 0x648244112087, 0x25c112087, 0x648264112087, 0x6401a00b00500244118087, 0x4f824411e087, 0x57824411e087, 0x67824411e087, 0x25c11e087, 0x22d07883a01b00c90580280122087, 0x6601b00b80500264128087, 0x4f826412e087, 0x5b826412e087, 0x31c12e087, 0x6601b00c905b8280132087, 0x8003fc1e60e106082dc13e087, 0x7201d00d80680324188087, 0x6401a00b00500244118088, 0x6401a00b0050024411c088, 0x6601b00b804c8258128088, 0x10007c83cc1b00b8050026412c088, 0x3300d8050026412c088, 0x4620ea05d02b815808a, 0x8901d40c105f82dc15808a, 0x43a0ea06082f415c08a, 0x34d808b, 0x56827412208d, 0x6682b412208d, 0x18c06602b013808d, 0xce80284132091, 0x19d0cd10384142091, 0x6082c415a091, 0x6082c415e091, 0x788304162091, 0x688334192091, 0x708344192091, 0x788344192091, 0x7883841a2091, 0x1e6093, 0x6601b00b8050026412c094, 0x8841e80bc05c02c8148094, 0x8c41e80bc05c02c8148094, 0x4580f305e02e0148094, 0x23106a0270130095, 0x274132095, 0x17a095, 0xdb03d817c0b805b82c814c096, 0x60828413e099, 0x708304142099, 0x304172099, 0x30417a09d, 0x7781fc0df06d035819c09e, 0x1a6c06082fc15809f, 0x6082fc16e09f, 0x7f83841be09f, 0x4001f20f607a03601820be05e02e01600a0, 0xe004001820be05e02e01600a0, 0x22107202b01500a5, 0x23107202b01500a5, 0x3b415a0a5, 0x7a01e00e907303901900a8, 0x7883b419a0ad, 0x7f830417e0af, 0x7f83c41de0af, 0x7c02000f107603a01a00b0, 0x7c02000f107703a01a00b0, 0x1e60b3, 0x4ce0b6, 0x3041720b7, 0x6082fc1760b7, 0x7f830417e0b7, 0x7e01fa0f907b03601820b8, 0x7e01f20f607a03a01b00b8, 0x7e02000f907b03d01b00b8, 0x3e41820b9, 0x30417a0bb, 0x3f41820bd, 0x10007f83e81f20f607403781b00be, 0x4940c0, 0x8083e41c20c1, 0x8083e41e20c1, 0x1c407203501980c5, 0x7483441920c7, 0x26607d03c41a20c9, 0x7c83c41d20c9, 0x7e83c41da0cd, 0x1e60d5, 0x1e60d7, 0x1e60db, 0x9984940e0, 0x1e60e5, 0x1e60e7, 0xdbf6c8c1e60ea, 0x6eab6460ea, 0x34d80eb, 0x1ea0f3, 0x1ee0f3, 0x1f60f3, 0x6c8b58e0f3, 0x6c935920f3, 0x6d3b6420f3, 0x37ae111, 0x410119, 0x41a119, 0x420119, 0x42a119, 0x37ae119, 0x37ae11d, 0x37ae11f, 0x40a127, 0x41a129, 0x422129, 0x428129, 0x37ae129, 0x37ae137, 0x408141, 0x410141, 0x418141, 0x37ae141, 0x46218d, 0x438191, 0x440191, 0x448191, 0x452191, 0x462191, 0x438199, 0x440199, 0x44a199, 0x450199, 0x45a199, 0x462199, 0x43a19b, 0x43a1b7, 0x4401b7, 0x4501b7, 0x4581b7, 0x4621b7, 0x4621c1, 0x4421c5, 0x4521c9, 0x43a1df, 0x4481e1, 0x4521e9, 0x4521f1, 0x4381f9, 0x4401f9, 0x44a1f9, 0x4501f9, 0x4581f9, 0x4601f9, 0x4421fd, 0x3345977, 0x33a19a3, 0x33759a5, 0x33a19bb, 0x34d99d1, 0x34d9a41, 0x358da9b, 0x364bb23, 0x3755b7f, 0x37adbab, 0x1b607b03041700b7059029813e087, 0x49419a06d02e813c09b, 0x36400f3, 0xdd5e9b046010007983801b00bc05c01e00ba01d, 0x37561fc08003cc1780610208074022005, 0x1a400db03cc17c0b805702b014c036, 0xd3602e816c036, 0x1ac7d3607e01e60d806082e00f0060, 0x668823003700f8064022005, 0x69b01e60d805482980f0048, 0x34d821c07983c01b00c805c02a00f0048, 0x1b5007981c40d2029, 0x1a6c07983601920ba0530280132036, 0x6c8f4d810106081e00e4070, 0x1a6c07c03cc0f007101c00c0052008, 0xd3609984960f306c02980f0048, 0x69b02020f307083040f0070, 0x1babda86b1b4d810007983c41c20d806803241820910308104060029, 0x1bd7d3601a40ca03a018009c0480200088030010005, 0x69b049410007c83cc1b00d00648280132091, 0x2210c803901a00a80528280122088, 0x1c80e206401c80d806a03401920b00500274122087, 0x34d824a07c83cc1e00e106c0324150091, 0x1ac6d3609981e60d805301e009003a, 0x69b036c0f305c029807e03b, 0x34d80f307083601820a603c01c40c204101d80c0052011]
def ts : List Step := [⟨0x69b04cc0f9079836014c08003c0120076011,52,0x80032800b803a007001bc00a001c0136023402e80110026049c097012d026a04d0099805102f205200a1015502120428052015802b6029c08f81200002006c00000b401cc01880340075006605c40bd003402b8026003f805e02d404640870170⟩, ⟨0x34d8266079836014c08003c0120076011,31,0x33c0590167009a01d8039804f00a204d80b000a902f6056c05a00e602c6018803c8075006605c40bd003402b8026003f805e02d404640870170⟩, ⟨0x1babd6369b049410007983841b00c905d029812007c03081700b005001f00e0060008,27,0x33405b00470012030c078002f0020000c006001e025604a8092806a02c0036400000b401cc0438019803102ae05600ad807f⟩, ⟨0x1ac6d3609981e60d805302400f0048,67,0x3fc05580d6022a03f40888101020003400a7814b0294054c0a881550226045003c010902140280054815f02fa025004880920104020403e817c02e205e801a00050062057008f00d90148055c0ac015b022c046808f81200242000005a00e6024802980b180a7021c026008c806200fe05c002f016a011c057403c8178⟩, ⟨0x69b049410007c83cc1c20d806482c0150091,15,0x2f008a015402ee0424085011f0240043806f015802b6030405a00e6⟩, ⟨0x358da6c12503cc1c20d806482c015009104081e00c2030,16,0x2e4028804f00a9015405fc04000b3023c0290053816300bc01fc08700e3⟩, ⟨0x1a6c0a003cc1b00d0064830414c0a004c824410006102080ec070030,13,0x5100e6015c0b680f102b601e403a80c10168039803b815c⟩, ⟨0x1ac6d3603e01e60e106c03241820a604882000f006102080ec060029,24,0x2e402780b8816f000c01000c0813602c0028805480aa023c02900538000016803980b1806201bc05600ad80e3⟩, ⟨0x34d824a07c83cc1c20d806482c0150091,3,0x5fc087810e⟩, ⟨0xd3606d81e60ba05c029812c036,4,0xe0059c0900102⟩, ⟨0xdd5ed433442660fe04001e60e1060816c07c03c01d80e006e0290120080028008,16,0x15803c804e0048013400dc014003900de01d008d011b02c604c40990160⟩, ⟨0x1babda86c8b4d826608003cc1c20d0060829812208803080f807803b01c00a4040019,31,0x4100c20167030a05580a20139027003480298093008800f8010001f002e001808c001b000002d0073007901bc05600ad807702b804a80960160⟩, ⟨0x1babd36092833210007983601a00c905c02c01500a00488184078020,26,0x15804c0074012001700ea02ec03440ba814b027605580a500be0282050009f015802b6045808d00c1016803980958160⟩, ⟨0x1b22d3609984940f306c03241500a604881e0076031,48,0x9800d80ab00460272013406900ed0074032c06400480194035401f818701e201000c3017100c001b002a009800c4017803a807f01bc05600ad80c10168039807180a20154029008f012b02c002a40c1807702b8043808c8163⟩, ⟨0xd9169b04cc0f306c02980f0048,18,0xc101800310060c03b817e02f002380ae812202b801780b5007f021c026008c8170⟩, ⟨0x674033014006c02e014009104382000c204101f00f0070030,6,0x1f8048008401280288158⟩, ⟨0x1b23d3604001f20f306c03041740b005002440c204101f00f0070030,30,0x7f00d6016402b404f8082010202000c500f700d40364052015802b6029c05a00e6026c058008e811e028405540ab01510212047c090010a⟩, ⟨0x37561fc0c604001e60f107082f011a07c,4,0x1b802b405600ae⟩, ⟨0x1a6c11888902300f3068030417e0bc05c02b01500a004880ec070020,28,0x440300015003a01a4013403880e9018c035c07a006501f4035808f00d902b0056c08d011f020402d0073013c00cc01e403b815c⟩, ⟨0x6b235379a208e02b412208d03080f0040005,6,0xb00180090023c06d00db⟩, ⟨0x1b23d3609281f20f30708360150091030812007c03b,51,0x63407b802d002e010006000d2018c03580c7002e0188039404f806000a8062c047018300ee03780ae00d9014805600ad80a7000002d0073006200bc048c0af012a0256058008e811e02a404f00aa8109023e0480087810a021c01e403a807f⟩, ⟨0xd91e9b04940f907983841b00a8053018409003b,34,0x2400ac02ca01480350033006800c40c7817902b8055c0ac015b000002d0073006200fe017809b0160023a04780a4015502ac0544084811f0240043c085010e⟩, ⟨0x1b23d3607f01e60e106081e00c204802080e8052011,36,0xa402b0079005b00900190003800802e6023402e80630022004c019800502b0056c051811a0236006c00000b401cc018808780a10148029c098813602c0047408f005f⟩, ⟨0xdd5eb234d824a07c83cc1c20d805e02440c204801f00e0060020,37,0x174000602380020092011e00ac02500160030012c0240099012a02b005780ae00a4000005a00e600fe04a8095813602c005580a88109023e0480087810a021c03780ac015b⟩, ⟨0x3647a6c12503e41e60e106c02f01500a60488184090020,47,0x43407b004d01640138028016601f805dc04f80e001be038407b807a00fc06480ae00a4014e046808d812100c4048c0af013602c0047408f014802aa05380a98109023e0480087810a021c017c0c8005e00fe03780ac015b⟩, ⟨0x33a01980a003601820b8050024410e06102080e0060021,4,0x314015802a8058⟩, ⟨0x69b04cc0f306c02980f0048,54,0x500640058006403480480150036007900ed0326065006f00310322017c0c80156028405440a80155026c04ac084810f02140580050811c023a062403101190130043803f8170023c0364052015902b4055c0ac015b014e047c09000000168039802f016a⟩, ⟨0x1f907b03a81820be05e82dc1640b00530280122087,10,0x6100ee017004dc0a4013c02a0055408200f2⟩, ⟨0x6eaf4d824a05e82dc0c203701800a4040005,15,0x8c0020081005a006c03f8018009003c80ac015b02c002c4086010e⟩, ⟨0x1a6c12503cc1b00bd05302440f0048,49,0x3c003e00180248040009a02fc05f00b701820238095015d02c0048805480a10212065800c004802160210043008901e40228076811e014805600ad80a7023e04800810000016803980b1806100e401780b5007f020804380818195⟩, ⟨0xdd5eb1b4d810007983601920c105f02f016e0b0053028012207801e008003a014,18,0x5802b0120059007180e2029202ec07c012002040000082012b02c0030405a00e6⟩, ⟨0xd3609282000f807983601920bc05b82c01500a605002440f00370100074028008,44,0x1e6025805e8097029a04ec0a60187027e050009e80e4019c02780110050009a02c807a8106033205600ad8118022e018402f0104021c048805080a4014e0478095013602c002a40b180c101680398025807f⟩, ⟨0x34d80f8079830416209103c00e0052008,8,0x13c05bc070806e023c02900538163⟩, ⟨0x19d008c04001ec0f407203601a00c906082f016e0b205802a014c0a004e824410e03801b8080028008,14,0xba813b01d0050009f00ec019c008802680f50176056008200c1⟩, ⟨0x1a6c07c03cc1500780388104070008,4,0x2de01b40ae005e⟩, ⟨0x37afa6c13389280f007203801200600290120080028008,16,0x72026c03e005c011a01740118024004e0290081806100e401fc0870131⟩, ⟨0x37af9a212503601a00c905b82c01500a0048821c0ea06501b80a4028008,16,0x27e04e806700c4008000b801080020136023000d800000fe04380950131⟩, ⟨0x69b04940f807983601920bc05b82a014c0a004881e00ea03b01b8080028008,46,0x24019c0334022c07701470192027401f002500760168014809a033e05600ad811a0236047c09001020036000005a00e602080288055012a026204c80b000a903360438072009e033a01fc030805e023c02900538163⟩, ⟨0xd3609281f00f306c02981220780240080028008,37,0x2201ba00c00d0003900de017c035819e033a05600ad801b000002d0073010300c201c80ca805e02d401fc0870035033004a80b000a902c602380ae812201420290053811e⟩, ⟨0x69b049419908003f81f00f306c03241700b0054028013c09103c00f006e020,32,0x1e6025804b80c7030e0348072009e00a0046008b806100bc01fc05080a4014e047809b0160018202d0073014c027a04ec0a0014d027e02c80548163⟩, ⟨0x69b04940f807983601920bc05b82a014c09904881e006e020,33,0xda016a012002581a202c4035c08301050116021c07701610286051009f813d0198033806e811e01b205600ad81180240040803f8104021c030405a00e6⟩, ⟨0x34d824a07c03cc1b00a604881e0090020,23,0x68400b80060080068c0ac015b000002d0073005e02d401c80818195033002380ae812201420290053811e⟩, ⟨0x34d824a07c03cc1b00b7053024411007801c00a4042019,20,0x1740134021819b00820108003011e02b6045c08d81200204000005a00e600fe04100870059⟩, ⟨0x1a6c12503e01e60d805302440f0048,46,0x6d00b50090058802480d7020a013407701610286051009f813d0198033802001a500b20690060808e02ba0488050811e01b202900ac015b014e0460090010201680398030807200bc05a803f8104021c040c0ca8198⟩, ⟨0x9281f20f306c032416e0a60500264110087,12,0x1dc022c0a200d4027a03300670120020401fc082010e⟩, ⟨0x1a6c12503e41e60e106c0324150091,4,0x1c205dc0c1810e⟩, ⟨0xd36099c4940f907983601620a604880a4040019,40,0x25204c00110026009a05b00b080a0014405200af815502c0042400a808801c201b808f00a402b0056c08f8120020404900b1801b00c201c803f8104021c040c0228006002e000005a00e6⟩, ⟨0x69b02320f307802a0082008,20,0x4e05b003680a00144057c0978160025004a80ae011e014804900b1801b00bc000005a00e6⟩, ⟨0x67402300f907b03d01b00c906082dc1640b0053024410e03801b8080032008,23,0x42008900d202a0007409d8144028c0584062803e0060013400f802202b0000408200350182011400b8000⟩, ⟨0xd36099c4940f907983601920bc0540298122019,40,0x1f603e408000e9029e03ac0a9815102aa02e408480e4022804400d501ab035201080218006008a04780ad81160234047c090010200000184039005e00fe04100870103018202d007301a8⟩, ⟨0x69b04ce24a07c83cc1b00c905e02a014c091,10,0xd380dd008006b0060815802b602d00730103⟩, ⟨0x33a024a07c83cc1b00b70530264122087,14,0x770144011604f406a00d5019803740600120020401fc082010e⟩, ⟨0xd3609281e60d805302440f0048,42,0x110041009a05840a40155021002740108017000c01000d701310254058008e812202ba02380d681a6033004780ac015b023e0480081001b000002d0073006100e401780b5007f020804380818195⟩, ⟨0x36a1a6c13384641e604101800a4032011,22,0x4d803800ce026802e001a00240044009812f0250049808d011b02c6006c0308072002e000005a00e6⟩, ⟨0x69b04ce0f306c03041500a603c0104032011,43,0x1ec02880b00166041c0848150028804d40b0812e009a003801e8169001a06c005100a902be05800078032023c02900ac015b023e04800810000016803980530163014e0184039005e0208040c01a015c⟩, ⟨0xd3609281e60d8053027c0f0048,43,0x4740b2816e02d0048802400a502ba03b0076816b011c039c0670150028205580a20147028a0584077811e014e048008100000208033002001b1006206bc0ab810e00fe05a80ac015b016803980818195⟩, ⟨0xdd506dc1e60ea06c030416e09904381e0090041,16,0x19c0238042815d02120488054811d023e04800b181040282051c0a80144⟩, ⟨0x1a6c12506dc1e60d805301e0090020,47,0x30c069808e007405740cf0122033a028408480b3004605800d98150028205100a3811e0148029c08f8120003601840390104000a0178000003402b8033002001b1006206bc0ab810e00fe05a80ac015b016803980818195⟩, ⟨0x34d826712504001fc0f807982f01740a8050027813207802400c0040008,28,0x8e025c00c00830104008c0cf00b202c0067405480a1023c0364052015802b6029c0b1801b000002d0073010300c201c802f007f⟩]
def os : List (Nat × Nat) := [(379,0x69b04cc0f9079836014c08003c0120076011), (380,0x34d8266079836014c08003c0120076011), (381,0x1babd6369b049410007983841b00c905d029812007c03081700b005001f00e0060008), (382,0x1ac6d3609981e60d805302400f0048), (383,0x69b049410007c83cc1c20d806482c0150091), (384,0x358da6c12503cc1c20d806482c015009104081e00c2030), (385,0x1a6c0a003cc1b00d0064830414c0a004c824410006102080ec070030), (386,0x1ac6d3603e01e60e106c03241820a604882000f006102080ec060029), (387,0x34d824a07c83cc1c20d806482c0150091), (388,0xd3606d81e60ba05c029812c036), (389,0xdd5ed433442660fe04001e60e1060816c07c03c01d80e006e0290120080028008), (390,0x1babda86c8b4d826608003cc1c20d0060829812208803080f807803b01c00a4040019), (391,0x1babd36092833210007983601a00c905c02c01500a00488184078020), (392,0x1b22d3609984940f306c03241500a604881e0076031), (393,0xd9169b04cc0f306c02980f0048), (394,0x674033014006c02e014009104382000c204101f00f0070030), (395,0x1b23d3604001f20f306c03041740b005002440c204101f00f0070030), (396,0x37561fc0c604001e60f107082f011a07c), (397,0x1a6c11888902300f3068030417e0bc05c02b01500a004880ec070020), (398,0x6b235379a208e02b412208d03080f0040005), (399,0x1b23d3609281f20f30708360150091030812007c03b), (400,0xd91e9b04940f907983841b00a8053018409003b), (401,0x1b23d3607f01e60e106081e00c204802080e8052011), (402,0xdd5eb234d824a07c83cc1c20d805e02440c204801f00e0060020), (403,0x3647a6c12503e41e60e106c02f01500a60488184090020), (404,0x33a01980a003601820b8050024410e06102080e0060021), (405,0x69b04cc0f306c02980f0048), (406,0x1f907b03a81820be05e82dc1640b00530280122087), (407,0x6eaf4d824a05e82dc0c203701800a4040005), (408,0x1a6c12503cc1b00bd05302440f0048), (409,0xdd5eb1b4d810007983601920c105f02f016e0b0053028012207801e008003a014), (410,0xd3609282000f807983601920bc05b82c01500a605002440f00370100074028008), (411,0x34d80f8079830416209103c00e0052008), (412,0x19d008c04001ec0f407203601a00c906082f016e0b205802a014c0a004e824410e03801b8080028008), (413,0x1a6c07c03cc1500780388104070008), (414,0x37afa6c13389280f007203801200600290120080028008), (415,0x37af9a212503601a00c905b82c01500a0048821c0ea06501b80a4028008), (416,0x69b04940f807983601920bc05b82a014c0a004881e00ea03b01b8080028008), (417,0xd3609281f00f306c02981220780240080028008), (418,0x69b049419908003f81f00f306c03241700b0054028013c09103c00f006e020), (419,0x69b04940f807983601920bc05b82a014c09904881e006e020), (420,0x34d824a07c03cc1b00a604881e0090020), (421,0x34d824a07c03cc1b00b7053024411007801c00a4042019), (422,0x1a6c12503e01e60d805302440f0048), (423,0x9281f20f306c032416e0a60500264110087), (424,0x1a6c12503e41e60e106c0324150091), (425,0xd36099c4940f907983601620a604880a4040019), (426,0x69b02320f307802a0082008), (427,0x67402300f907b03d01b00c906082dc1640b0053024410e03801b8080032008), (428,0xd36099c4940f907983601920bc0540298122019), (429,0x69b04ce24a07c83cc1b00c905e02a014c091), (430,0x33a024a07c83cc1b00b70530264122087), (431,0xd3609281e60d805302440f0048), (432,0x36a1a6c13384641e604101800a4032011), (433,0x69b04ce0f306c03041500a603c0104032011), (434,0xd3609281e60d8053027c0f0048), (435,0xdd506dc1e60ea06c030416e09904381e0090041), (436,0x1a6c12506dc1e60d805301e0090020), (437,0x34d826712504001fc0f807982f01740a8050027813207802400c0040008)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 379 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x1c80df86f03611a80cf863c3191868c2c5ce2d615f0ab8552292141091441420810307543301950ca064c32218f0c6861030217e0ba05a823e11606b830c1580a9054028013a092048023011608303e01d80ea07303601ac0d0065032014c0a004e02300b8048022 else (if page<2 then 0x38c1bc4dd06d536a1b4cd926c83629ae4d6e68132c194cc9e6463141864c1660930317c0bd85df2e796d8b545972c81604b0057b2bd15b0a4c52128d144c9c04d0266932c9924c4257928c93e49724111fc8ec45d228113488c44521e0fe87b83d81df8eb474a39c else 0x529a9454a0a4d5232915488a42520a8f1472a2a509283d416a0a504281d40aa044ff27a53cc9e24e5270d36e9a14c7a6393109844c025f92f694e4a2a4c523490c48223f51b28d245ba29107c7df3ee9e3cf127673a31d14e887413a01cfce7a73b39a9cace54728)) else (if page<4 then 0x6d9369db1cd4268c3441a18ce8673b38d9a8cd066532e18f0c73637b115874c30617307983ac1960ab03d7d2be35f12f817babda5ec2f4578ab6c5b1ad81688b32598acc15c8ae35702b5d5a0ac05562aa154aa9f54f2a51518a7a53ca9e14eea74535a9a54cca64 else (if page<5 then 0x83ec1f20f7075839c1ca0e3070834bf69facfd57ea3f35f80fbe7debef1f68fad7d33e65f2ef967cabe51f18f6e7b63daded0f677b33d5de9af4c7a0bcd9e38f067793b95d64e907413995ca4e3c71c38d5c3ce17702b7f5bf4df66f937a5bc8de26efb765b7cdbd else 0x4b2258f2c6961cafe57d2bd95acace5572aa9544a864df24e922c91247b2358e8c6f23731b08cdc6663311698b4457a2a314b8a3450a28314089f44aa245121890447e23d11d88a440a1f70f386642fa1790b0857c2ba1590ab840c2020ff07e))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4458 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 33, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4458 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 353) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4458 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4458) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg353 : ∀ k : Fin 3, 4458 ≤ seedRef (353+k.val) ∧ seedRef (353+k.val) < 4515 ∧ seedMask (353+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (353+k.val)-4458) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 353 ≤ i) (hi : i < 356) : 4458 ≤ seedRef (i) ∧ seedRef (i) < 4515 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (i)-4458) := by
  have h := origin1Pg353 ⟨i-353,by omega⟩
  rw [show 353+(i-353)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 4458 ≤ i) (hi : i < 4515) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (i-4458) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 4458+(i-4458)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt1 (i-4458) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg356 : ∀ k : Fin 4, 4515 ≤ seedRef (356+k.val) ∧ seedRef (356+k.val) < 4582 ∧ seedMask (356+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (356+k.val)-4515) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 356 ≤ i) (hi : i < 360) : 4515 ≤ seedRef (i) ∧ seedRef (i) < 4582 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (i)-4515) := by
  have h := origin2Pg356 ⟨i-356,by omega⟩
  rw [show 356+(i-356)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4515 ≤ i) (hi : i < 4582) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (i-4515) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 4515+(i-4515)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt2 (i-4515) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg360 : ∀ k : Fin 4, 4631 ≤ seedRef (360+k.val) ∧ seedRef (360+k.val) < 4684 ∧ seedMask (360+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (360+k.val)-4631) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 360 ≤ i) (hi : i < 364) : 4631 ≤ seedRef (i) ∧ seedRef (i) < 4684 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (i)-4631) := by
  have h := origin4Pg360 ⟨i-360,by omega⟩
  rw [show 360+(i-360)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4631 ≤ i) (hi : i < 4684) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) (i-4631) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited5 i (by omega)]
  simpa only [show 4631+(i-4631)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt4 (i-4631) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Pg364 : ∀ k : Fin 2, 4684 ≤ seedRef (364+k.val) ∧ seedRef (364+k.val) < 4738 ∧ seedMask (364+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (364+k.val)-4684) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Eq (i : Nat) (hl : 364 ≤ i) (hi : i < 366) : 4684 ≤ seedRef (i) ∧ seedRef (i) < 4738 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (seedRef (i)-4684) := by
  have h := origin5Pg364 ⟨i-364,by omega⟩
  rw [show 364+(i-364)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin5Lift (i : Nat) (hl : 4684 ≤ i) (hi : i < 4738) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) (i-4684) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited6 i (by omega)]
  simpa only [show 4684+(i-4684)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt5 (i-4684) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg366 : ∀ k : Fin 13, 4738 ≤ seedRef (366+k.val) ∧ seedRef (366+k.val) < 4809 ∧ seedMask (366+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh6) (seedRef (366+k.val)-4738) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 366 ≤ i) (hi : i < 379) : 4738 ≤ seedRef (i) ∧ seedRef (i) < 4809 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh6) (seedRef (i)-4738) := by
  have h := origin6Pg366 ⟨i-366,by omega⟩
  rw [show 366+(i-366)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 4738 ≤ i) (hi : i < 4809) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State6) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh6) (i-4738) := by
  simpa only [show 4738+(i-4738)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt6 (i-4738) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<4809, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State6) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs360 : i < 360
  · by_cases hs353 : i < 353
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs356 : i < 356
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
  · by_cases hs364 : i < 364
    · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin4Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs366 : i < 366
      · obtain ⟨lo,hi,eq⟩ := origin5Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin5Lift (seedRef i) lo hi, ← eq] at v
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
theorem osLen : os.length = 59 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh7) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 59, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<59) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<59) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State7]
  by_cases h : i<4809
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-4809 < 59 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-4809) hj
    change Sat f (wantedMask (i-4809))
    rw [q]
    exact outGood f good _ hj
