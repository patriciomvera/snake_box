import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x10e004, 0xe005, 0x88041017809003e0140088030010005, 0x82408802400a0030010005, 0x69b022004101f80e804001f00d8044010005, 0x133092c25209002800c005e02000e0044010005, 0xcd1046013005801c0080010005, 0x34012005, 0x148044012005, 0x54012005, 0x148064012005, 0xe804401a005, 0x16804401a005, 0x26804401a005, 0x4400a0030010004401c005, 0x6bd023811806b035008203700e8064022005, 0x19a208c0260070037010007c022005, 0x4a00700300148098022005, 0x6402a005, 0x2500300148098032005, 0x1a6c094010407403701780a4032005, 0x25006701800a4032005, 0xa404a005, 0x4a00d003801800a404c005, 0x1a6c08c03001740980480160074005, 0x65d8280110087030012004101e00e006002000f0030010006, 0x8c01980ac03f01c009c03601900b8050010006, 0x4400600200088038018008, 0xcbb04401200500180080018008, 0x19d0125846013005801c005001a008, 0x880140082029010004401c008, 0x46007002000c8058028008, 0x4600b00380100064028008, 0x4a00d003801800a4048008, 0x4a00d004101800a4048008, 0x12580a4032009, 0x112009, 0x8240d803c01800b404800c, 0x8440d803c01800b404800c, 0x8500d803c01800b404800c, 0x6f5c0d803c01800b404800c, 0x10481f40e203c01800b404800c, 0x17807c02200f, 0xbc04e00f, 0x65d8120010, 0x19d01258084032011, 0x19d012584400e206101800a403a011, 0xce80184042011, 0xd1f00c4052011, 0x4cc24b07d01c40a2011, 0x122011, 0x6001d008203e01e00e80700360180090040014, 0x8240e803c01c00c8048014, 0x6f5c0e803c01c00c8048014, 0x7a015, 0x12a015, 0x1b80cc04e017, 0x1640ae017, 0x6688130018, 0xd360300042019, 0xe4052019, 0x3a81c00d80438180082019, 0x1af407981840b2019, 0x49601a, 0xce8092c03c01c, 0x668813801c, 0x92c03e01d, 0x10407a01d, 0x125850010004101f00bc052020, 0xa0030008203e01e00e0060020, 0xa0030010004101e00e0060020, 0xa0030010007d02080e0060020, 0x50018008002080f8060020, 0x19d01258184082021, 0x142021, 0x4a00d006701b80c0052024, 0x1b80bc052027, 0x3380bc052027, 0xfc05e027, 0x1bc05e027, 0x1f80dc066027, 0x1a40ce027, 0x69b0150028, 0x1a6c02080e8062029, 0x104072029, 0x3881a40ca029, 0x3881a40ce029, 0x6d4b6460e607201c40d2029, 0xd3600e805c02c, 0x67f015802c, 0x5e02d, 0x10407a02d, 0x36819409a02d, 0x3881b40ca02d, 0x3e81b40ca02d, 0x3e81c40da02d, 0xd36010407a02e, 0x68f815c02e, 0x2080fc06e02f, 0x15e02f, 0xa0030010004101f00f0070030, 0x5c010007103601a00a0030, 0x5c010007103701a00a0030, 0x5c010007103701b00d0030, 0xdb03d81700b7059029812c036, 0x3f810407e037, 0x1a6c06002e808003a, 0x2f40fa03e01ec0b403a, 0xd3668fc17403a, 0x674049603b, 0x1f408203d, 0x17a03d, 0x17e03f, 0xd360284132040, 0x4081f40c2041, 0x4081fc0c2041, 0x4081fc0fa041, 0x92c182041, 0x1640aa045, 0x1a40ca045, 0x18a045, 0x3c01c80e006a03481980c8048, 0x6a68190048, 0xe603b01b80d0066832811804c, 0x6b1819804c, 0x27e133092c1f404c, 0x66831411a04d, 0x76833418a04d, 0x4fe04e, 0x77833c19604f, 0x77837c19e04f, 0x4cc24b03d01c40c2051, 0xd7a03cc0ac054, 0xd916bd41b405a, 0x674049605b, 0x1e00cd04001c20da06c033c19a0ba050026c114060, 0xf004001c20de06e03601a0060, 0xd9103cc1c0060, 0x6d4b6460ea03901a80cc064, 0x21403901a80cc064, 0x36a1b2107303900cc064, 0x40a07f03901c40de064, 0x1b40d2065, 0x1d40d2065, 0x3e81c40da065, 0x1d40da065, 0x1f40ea065, 0xdd56b1c1e6066, 0x1d2069, 0xd9083e01e00ea03c01c80e006a, 0x36460f007501c80e006a, 0x36fdb4f07803a80e006a, 0x1b5107803a80e006a, 0x36460f807501e00e406a, 0xdbf6d441d406a, 0x6d4c1d406a, 0x34d806b, 0x1da06d, 0x6ea3642072, 0x1e6073, 0xdd56c841f0078, 0x6dfc1f0078, 0x1ba907f03f00fc07c, 0xdd588902000f306682b813607c, 0xdd587f02000f307882f015a07c, 0xdeb6ea41f807c, 0x6eac1f807c, 0xdeb6ea41fc07e, 0x6eac1fc07e, 0x202081, 0x69b0124086, 0x347c23106d03401600a004d8244110087, 0xe403a01b00cf0648244110087, 0x4c8244112087, 0x648244112087, 0x648264112087, 0x57824411e087, 0x31c11e087, 0x22d07883a01b00c90580280122087, 0x5b826412e087, 0x31c12e087, 0x6601b00c905b8280132087, 0x7201d00d80680324188087, 0x6401a00a00488238118088, 0x3300d8050026412c088, 0x34d808b, 0x2c415a08d, 0x8b01dc0be05802bc14c08e, 0xce80284132091, 0x19d0cd10384142091, 0x7882c415a091, 0x7882c415e091, 0x688334192091, 0x788344192091, 0x7883841a2091, 0x1e6093, 0x8841e80bc05c02c8148094, 0x6e8274136095, 0x2e416e099, 0x3e4172099, 0x49609a, 0x6681c20da06082e814209b, 0x7e837419a09d, 0x2c415a0a5, 0x7a01e00e907303901900a8, 0x68f815c0ac, 0x2f41620ad, 0x7883041620ad, 0x3f417a0ad, 0x7883b419a0ad, 0x7c02000f107703a01a00ad, 0x7e83c41da0ad, 0x2fc1620af, 0x7883041620af, 0x3bc1620af, 0x7883bc19e0af, 0x7f83c41de0af, 0x7c02000f107603a01a00b0, 0x7c02000f107703a01a00b0, 0x1e60b3, 0x3e41720b7, 0x7e01fa0f907b03601820b8, 0x7e01f20f607a03a01b00b8, 0x7e02000f907b03d01b00b8, 0x17a0b9, 0x3e41820b9, 0x67404960bb, 0x7f02000fd07d03d01d80bc, 0x7f82000ff07d03d81dc0be, 0x8083e41c20c1, 0x8083e41e20c1, 0x8083f41f20c1, 0x8083fc1f20c1, 0x1c407203501980c5, 0x4cc24b07d03841a20c9, 0x26607d03c41a20c9, 0x7c83c41d20c9, 0x27e133092c1f40cc, 0x7e83c41da0cd, 0x4fe0ce, 0x7c02000f107703b01d00d0, 0x1e60d5, 0x1e60d7, 0x1e60db, 0x8083e41e20e1, 0x8083f41e20e1, 0x8083f41f20e1, 0x8083fc1f20e1, 0xda86c8c1cc0e4, 0x1e60e5, 0x1e60e7, 0x8083e41e20e9, 0xdbf6c8c1e60ea, 0x6eab6460ea, 0x34d80eb, 0x8083f41f20f1, 0x1ea0f3, 0x1ee0f3, 0x1f60f3, 0x6c8b58e0f3, 0x6d3b6420f3, 0x8083fc1fa0f9, 0x40a10f, 0x41010f, 0x42a10f, 0x410111, 0x418111, 0x42a111, 0x37ae111, 0x41a119, 0x42a119, 0x37ae119, 0x41211d, 0x408129, 0x410129, 0x41a129, 0x428129, 0x37ae129, 0x408141, 0x410141, 0x418141, 0x420141, 0x37ae141, 0x422171, 0x40a17b, 0x438191, 0x448191, 0x462191, 0x438199, 0x44a199, 0x43a19b, 0x46219b, 0x43a1b7, 0x44a1b7, 0x4621b7, 0x4421c5, 0x4601c5, 0x4521c9, 0x4601c9, 0x4421cd, 0x45a1e1, 0x4601e1, 0x4601e9, 0x4521f1, 0x4381f9, 0x4401f9, 0x4501f9, 0x4581f9, 0x4601f9, 0x4421fd, 0x4501fd, 0x4581fd, 0x4601fd, 0x43a1ff, 0x3345977, 0x33a19a3, 0x34d99d1, 0x347d9fd, 0x358da9b, 0x3755b7f, 0x37adbab, 0x33a026612586401f40e1058022010e010, 0x4620da06c02e81700a004d8264110087, 0x36400f3, 0xe407101e60e806c032418c088, 0x19d01258104042011, 0xd3602e816c036, 0x69b01e60d805482980f0048, 0xce8092c2300b704b821c052011, 0x6f5f4d826612583cc1b00a603c0120080011, 0x11104001fc0fa07203881a00a0030]
def ts : List Step := [⟨0xdeb69b04cc24b0fc03e41e60d80648304052011,47,0x160015000c00800070007002e029400bc0188089014e025c05280e501d002a4076009401ba037c06f009c027404ec08001010204041004f0143013e00c800400000154030c018006c00da038809e013f01fa050007f00e1⟩, ⟨0x34d824b08801c40c2050014804401e005,16,0xb000a80060040003800b809d013b00640020018006c00da0388017813c⟩, ⟨0x1b5007981c40d2029,6,0x46005500ac03e407d0143⟩, ⟨0x37ada6c133092c2020f90798304052011,34,0xa6000e02940534017803101120294053809701ca039c07400e60152040800000aa0186041004f0143013e00c0036006d01c404f007e809a027e050004e00fe⟩, ⟨0x358c266125878033410007983841b00ba05002280c004c,7,0x21c077807c00fa03cc08100c8⟩, ⟨0x1a6c12588c41e60d806482e0132040,9,0x142015e01c407980aa01860320071013c⟩, ⟨0xd9169b04cc24b0f00668252100079836018209801c0090022008,29,0xd0006053c06480760112021001f0039000c007c0870114022402e406400e20206021404300f30024000005500c3005a00e809d813c⟩, ⟨0xd1f03c41820b1,3,0x33406a80cf⟩, ⟨0x34d826612583cc1b00a603c0120080011,62,0x6b80ef019a01f4068807f01b203680a900e9016c03ac04b814d012800840a8803c007405400a7012c025e04a40938123026604c80988134029601e809f00e10206026805000fd027e05000a4806a01fc027009d80f101f204080820143002c002000000aa018600c0029014700d801b4071013c⟩, ⟨0x133092c2000fa07c83d81e80f107203601a80c905c02c015e087,16,0x1de01f406b807f01d2036806c80b6025e04a40938132026203b006f80eb⟩, ⟨0x1bd703c01c80e006a024010407803001680a4022005,11,0x1e4028808e002200880140115002c002002a000c⟩, ⟨0x6dfb4d826612584001e60d805c02bc0f00700240104052011,60,0xe8011c08c80a5004c03b804e80e9014e03c005b00e4025e04a4093813901ac035009901310260055007600df014005000aa800c00b0018003180f101f20400080809e013e005800000aa018600c0036006d01c4015003a8145027803ac03d013e020603f0081009701fc02700820143⟩, ⟨0x65d818004402080f007003001780900400140088030010005,8,0x32041c08481170004000c0008032⟩, ⟨0xdeb6ea76439a2133092c2000fa07b03d01e20e406c03501920b805902b410e07802080e006002f0120080022008,40,0xf6020406280ef0100010403e800b001a055c03700a5006e038c06200cb0174033806c80d101d201e006900b6025e04a409a812b024e04c809880ec01be02800a0013a0000032003a80eb⟩, ⟨0x1b7ed36099849610007983601700a603c01c0090011,63,0x378050013001460494092007c00d000340370148003601140a3002b009c013004a00110044046808a810f0218056003080cd02ac01e809f0103012e03f007f009c027603c407c81000202040806d8104013c050c04f80160190002000000aa018600c0036006d01c40150029014700ea05140a9813c⟩, ⟨0x34d824b0db04601e60b805300d8052011,9,0x680290051808080db0154030c071013c⟩, ⟨0xd36099849610007983601700a603c01c0090011,31,0x55402c00600098056809300110268045408780df0280028409f81590138027c0800101000002a8061803000d801b4071013c00a8054c0290147⟩, ⟨0x69b01e6071028010407403001700a4040011,24,0xac022c011005d02260094085810a02120070006005800c0027009d013b0278027c00b00320010000005500c3⟩, ⟨0x9401c80e206a028010406002f0148080022005,11,0x42c00f008b0056015402b0011004400580040054⟩, ⟨0xd3609984960f30388104052011,33,0x430032002c0210118021604180028113022804440ae815c0062027009d013b013e040800080320010000005500c3006001b003680e200a801d40a2813c⟩, ⟨0x69b025210107983000f007002080e0060020,17,0xff014a025c02380a0027e04600a00113022a03f804e0104013c050c04f80a9⟩, ⟨0x34d824b07983a01b00b805302000f004101780a404e011,17,0x130024803780ad00a0021a050008c011a0088013802601000202050c0a2813c⟩, ⟨0x34d826612583cc1b00b805301e0090011,35,0x45c012800c008c01600300160011c01e40288094002200880af80a902b6027004f80160010000005500c3006001b003680e200a801d40a2813c02bc054c0290147⟩, ⟨0x69b049614108083cc1b00b904801e00e0041,29,0x3e007a006001d00f4018e021404b80a001fa04fc08681400230046807f009c027603cc00000aa018604100a1806d010c038809e0075⟩, ⟨0x69b049610107983601720780380104052011,20,0x9c0180024004602c400440af80a9000002a80618032006001b003680e200a801d40a2813c⟩, ⟨0x1a6c0a0030010004101c00c004e020,4,0x9c01800240046⟩, ⟨0x34d826612585002500f306c02e40f004802080bc052011,75,0x208044003d019403bc04000f001d600f803e007d025804bc03d001d001a04dc09b010f027c034c00100a40280021408180a60080010401d0095014002640370043006c031806e0045028c0164027004c00b403f809d80f30204050c043013d00ea05140700163012801dc03c80510022015004e009f02bc008800b0008000002a8061803000d801b4071013c⟩, ⟨0x1a6c133092c28012807983601720780240104052011,36,0x320010084010b004e0030022805800c00594047007900a20044011009c027404ec04f8001002c00fc0190008000002a8061803000d801b4071005400ea051409e015e⟩, ⟨0x1a6c12584a41e60b903c0104070011,29,0x40001e004001d0146018e037004280a001fa043808801400228044808a80fe027603c407980f2000002a80618143010c03880a2813c⟩, ⟨0x1a6c133092c1e60d805301e0090011,36,0x80003c008003a028c031c06e0085014003f408681100280046008b811a02cc059c0b0814500a8054c07f013b01e203cc07900000154030c0a18052028e0218071013c⟩, ⟨0xda869b049620909404601f20f305c8104052020,29,0x34011e00e004600600044007c009801500280048011803a028c031c06e013b01f203e80a18016000002a806180e200a8014c036813c⟩, ⟨0xdbf6bd34d824b09404601f20f306c032417009102080a4040019,34,0x6680be017e02c809980bd012e037801e814d012800f801100200024008c09d8100020204100a18016000002a8061806c01c40150029806d0278026804e00fe⟩, ⟨0x1a6c0a083cc18007d0388104074029013808002800c,25,0x92011800cc026804e00980160014806e01f203e80a18016000002a8061805400a6045c04d013f0280046804e00fe⟩, ⟨0xd36099849614107c83cc1b00c90488104052020,68,0xba0160046804f00cc019404180a70112041407b006b014a05ac0038009012e005c01080a901d8025006f80de0268050805e003a02d405a409d810002020408082009e0286027c00b00000190038802a007500a601b408b811c022c044c08681180236046404d013f0138021407e8140023403f8043013c01e602b805500c3⟩, ⟨0x69b04cc24b0a083cc1b009103c0120082029,66,0x48008c00ce01340278058005201b800380a5012e005c01080f6015203b004a00df01bc04d00a100c7011200e8024803b009405b0057007a027c040c04d00a001fa04fc08d81130280046408c0117023403f804e013b01e603e407d01000202041004f0143013e005800000aa01860320071005400ea014c036813c⟩, ⟨0x1a6c07983601920ba0530280132036,11,0x4900900068016a02cc06301460202036c05500c3⟩, ⟨0x7c83d81e80e806d03601740a004d8264110087,4,0x26803780a100c7⟩, ⟨0x68fb3a026612583cc1d00e106c03401920b0050026410e010,16,0x16802e00a20121025404a008f00ab028203cc08100c8015a00b009d013b⟩, ⟨0x1a6c133092c1e60d805002640f00690300120052010,34,0x6680be017e05c0061007a012a04f80a680890206026804c80a102de025007f009c013e03cc080010102860320036006d01c402b405500c3005804e809d813c⟩, ⟨0xd36099849612807983a01b00a603c0120082021,60,0x12a017405f802800c20160030008c02e0013002580ea02dc01e809f01400112040c04d00a0013202840b780fe0138027c07980f901f4040008081020286032003600e2015a00b009d0017000e00840b8803a007601d409d8049009405a000b005300da04f002a0052028e000005500c3⟩, ⟨0x69b01f00f307801e00cc03c01800b404800c,14,0x2e80280118050004d00950140028407f009c013e03e407d0143⟩, ⟨0xd36092c2800f307803841b00a004c82200f006602080f007003701800b404800c,32,0xbe025c014013f0144029c054006900c803d807b80a901be04d00a100c702e603f804e00f30200040405500c3020802780a1809f0190038809e0075⟩, ⟨0xd36099849614007983a41c20d806482bc14009903c01980c004101e00e006e030016809002000c,42,0x7a80a6029e017802e012200500230096811d0280040c04d00ab0282028004c80a1017e03b00ba00ea01fc02e404e009f01e603e407d010202860320036006d01c402b405500c3005804e809d813c⟩, ⟨0x34d826612585002500f307483601920a605002640f00680300104052010,36,0x50017404c00ec0280022807c009901fa02240ba806100b00180026004b02dc026c04e00fe013e03e407d006c01c4005c0038021002c014c036813c00a8000005500c3⟩, ⟨0x69b04cc24b09403cc1b00a603c0120082021,40,0x1f6037c0660134025c05080638099020604f803d017602e405c4056803a009200ec02500fe0138027c07980f901f4040008080aa01860320071007502da00b00b4013a027604f00290147⟩, ⟨0x8003e41ec0f406d03601740a004d8264110087,4,0x268037c0a100c7⟩, ⟨0xd3605002500f306c03001740a604d82440f00680240104074020,49,0x3501220140014004500b00180046004c009605b803d013e0280040c04d00a0013202840bc00bc015200e80b2000a000e00240120017004203f804e013b0278027c07980f901f404000808143002c000005500c300a8014c0290147⟩, ⟨0x34d9a3e0a003fc1e20e806c03241800a6050024410e04101c00c005c020,9,0xbb016401c006c00bf016001140308060⟩, ⟨0x1babd3668f828010007983c41d00d8064830014c0a004d824410206102080e0060020,21,0x13801c602ac06800d3017c016402d017a01500298039807201e60400081013d015c02a806180c1⟩, ⟨0x1a6c0a0030010004101c00dc060020,4,0xc401800240046⟩, ⟨0xd36099849612807c03cc1b00a604c81e0090041,37,0x17b015205f00b70171017801b002a00530128028004a814d013402840bc817702da01d40160168027404ec071006d027803200290147028601e809f01030132027004f80fe⟩, ⟨0x69b04cc24b09403e01e60d805301e0090041,66,0x9b80b2014802f802c806e00b601bc05e8045007a0068054803e00720590010001f002600540090023007405f403d0095021e04f80a68140010a040c04d00a00132028407f009c013e03cc00080000154030c0a1803f010c04f4036005400a602500bc817702da01480a38075005805a009d013b01c401b409e00c8⟩, ⟨0x4cc24b0fc83cc1d00d80648280122087,18,0x3f00b7016c030003e80ed01de02c40560144015c040808f8134024e04c40948132⟩, ⟨0x1ac7d36092c3f814007981a40cc041014809c040019,39,0x164052006e00b601bc022801a0072008000f810f012c050002b80930206026c04e00fe013e03e407d0001007e04f403600e20046004800000aa018602a40b2007500a8014c036813c⟩]
def os : List (Nat × Nat) := [(331,0xdeb69b04cc24b0fc03e41e60d80648304052011), (332,0x34d824b08801c40c2050014804401e005), (333,0x1b5007981c40d2029), (334,0x37ada6c133092c2020f90798304052011), (335,0x358c266125878033410007983841b00ba05002280c004c), (336,0x1a6c12588c41e60d806482e0132040), (337,0xd9169b04cc24b0f00668252100079836018209801c0090022008), (338,0xd1f03c41820b1), (339,0x34d826612583cc1b00a603c0120080011), (340,0x133092c2000fa07c83d81e80f107203601a80c905c02c015e087), (341,0x1bd703c01c80e006a024010407803001680a4022005), (342,0x6dfb4d826612584001e60d805c02bc0f00700240104052011), (343,0x65d818004402080f007003001780900400140088030010005), (344,0xdeb6ea76439a2133092c2000fa07b03d01e20e406c03501920b805902b410e07802080e006002f0120080022008), (345,0x1b7ed36099849610007983601700a603c01c0090011), (346,0x34d824b0db04601e60b805300d8052011), (347,0xd36099849610007983601700a603c01c0090011), (348,0x69b01e6071028010407403001700a4040011), (349,0x9401c80e206a028010406002f0148080022005), (350,0xd3609984960f30388104052011), (351,0x69b025210107983000f007002080e0060020), (352,0x34d824b07983a01b00b805302000f004101780a404e011), (353,0x34d826612583cc1b00b805301e0090011), (354,0x69b049614108083cc1b00b904801e00e0041), (355,0x69b049610107983601720780380104052011), (356,0x1a6c0a0030010004101c00c004e020), (357,0x34d826612585002500f306c02e40f004802080bc052011), (358,0x1a6c133092c28012807983601720780240104052011), (359,0x1a6c12584a41e60b903c0104070011), (360,0x1a6c133092c1e60d805301e0090011), (361,0xda869b049620909404601f20f305c8104052020), (362,0xdbf6bd34d824b09404601f20f306c032417009102080a4040019), (363,0x1a6c0a083cc18007d0388104074029013808002800c), (364,0xd36099849614107c83cc1b00c90488104052020), (365,0x69b04cc24b0a083cc1b009103c0120082029), (366,0x1a6c07983601920ba0530280132036), (367,0x7c83d81e80e806d03601740a004d8264110087), (368,0x68fb3a026612583cc1d00e106c03401920b0050026410e010), (369,0x1a6c133092c1e60d805002640f00690300120052010), (370,0xd36099849612807983a01b00a603c0120082021), (371,0x69b01f00f307801e00cc03c01800b404800c), (372,0xd36092c2800f307803841b00a004c82200f006602080f007003701800b404800c), (373,0xd36099849614007983a41c20d806482bc14009903c01980c004101e00e006e030016809002000c), (374,0x34d826612585002500f307483601920a605002640f00680300104052010), (375,0x69b04cc24b09403cc1b00a603c0120082021), (376,0x8003e41ec0f406d03601740a004d8264110087), (377,0xd3605002500f306c03001740a604d82440f00680240104074020), (378,0x34d9a3e0a003fc1e20e806c03241800a6050024410e04101c00c005c020), (379,0x1babd3668f828010007983c41d00d8064830014c0a004d824410206102080e0060020), (380,0x1a6c0a0030010004101c00dc060020), (381,0xd36099849612807c03cc1b00a604c81e0090041), (382,0x69b04cc24b09403e01e60d805301e0090041), (383,0x4cc24b0fc83cc1d00d80648280122087), (384,0x1ac7d36092c3f814007981a40cc041014809c040019)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 331 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x1f78f6077e3b41d80e706f436c19f0ce863c3191888b9c5cc2c91608ad05602a9138097842a214109084441e1d50e1065032617e0ba05b02d616a0af84102060eb06e835c18e0c406002a011608603c01cc0cc065032014c0a4050027011806e0360148094048022 else (if page<2 then 0x3fe1fd8fc07df3eb1e3cf127683b29d88e8e7353959ca8e086f136d9b50d966b43579aa4cb66462fe17e8bf05ef2f61774bb25cf2e21704b805bd2db96b4b545972c81634b105812bd15b0a4c51e28d9468a22510271138099e4a62529284940496228112488a429 else 0x5edaf657a2bc55c52dc9688ae45672b01550aa554faa314fea78535a9994c8a5252028a9424a0f507282d414a05501a7f93d29e64e5270d3509a14c7a6393109854c226012fc97b4ae25392949494a2a50d272931495a499208902478a32116e85541e20b5054812)) else (if page<4 then 0x7b1bd5de9af4c7a43d05e6cf2d790bc81e3cf1d7833bc9dcaec475abac9d42e907413a01ca4e4071fb8f1c70e2470ab839bfadfc6fd37d9be4de36ecb6f9b7adb26d6b68db44da16cbb641b1cd8b6c2360daf4d4268b32f593ec9263cb1dd868c19607afa57c6be0 else (if page<5 then 0x8b445462911468a044fa25f12e896c4b2255122890c48223d11d88a44121fd0fd86b433a1990c285f42c215b0ab84342060fb07b83ac1ca0e1044819bf69faefd67eabf51f80fbe7de3eedf74fa17ccbe5df2af8c7c53e21f0ef847c0be01ee8f6e7b5bda1ecef66 else 0x492e495246922474635d19c8cdc65e301169))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 1, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4458 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 321) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4458 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4458) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.u25Bank7962) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg321 : ∀ k : Fin 4, 4458 ≤ seedRef (321+k.val) ∧ seedRef (321+k.val) < 4515 ∧ seedMask (321+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (321+k.val)-4458) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 321 ≤ i) (hi : i < 325) : 4458 ≤ seedRef (i) ∧ seedRef (i) < 4515 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (i)-4458) := by
  have h := origin1Pg321 ⟨i-321,by omega⟩
  rw [show 321+(i-321)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 4458 ≤ i) (hi : i < 4515) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) (i-4458) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 4458+(i-4458)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt1 (i-4458) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg325 : ∀ k : Fin 2, 4515 ≤ seedRef (325+k.val) ∧ seedRef (325+k.val) < 4582 ∧ seedMask (325+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (325+k.val)-4515) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 325 ≤ i) (hi : i < 327) : 4515 ≤ seedRef (i) ∧ seedRef (i) < 4582 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (seedRef (i)-4515) := by
  have h := origin2Pg325 ⟨i-325,by omega⟩
  rw [show 325+(i-325)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 4515 ≤ i) (hi : i < 4582) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh2) (i-4515) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 4515+(i-4515)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt2 (i-4515) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg327 : ∀ k : Fin 4, 4631 ≤ seedRef (327+k.val) ∧ seedRef (327+k.val) < 4684 ∧ seedMask (327+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (327+k.val)-4631) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 327 ≤ i) (hi : i < 331) : 4631 ≤ seedRef (i) ∧ seedRef (i) < 4684 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) (seedRef (i)-4631) := by
  have h := origin4Pg327 ⟨i-327,by omega⟩
  rw [show 327+(i-327)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 4631 ≤ i) (hi : i < 4684) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State4) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh4) (i-4631) := by
  simpa only [show 4631+(i-4631)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25FreshAt4 (i-4631) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<4684, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State4) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs325 : i < 325
  · by_cases hs321 : i < 321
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
  · by_cases hs327 : i < 327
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 54 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 54, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh5]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<54) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<54) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State5]
  by_cases h : i<4684
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-4684 < 54 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-4684) hj
    change Sat f (wantedMask (i-4684))
    rw [q]
    exact outGood f good _ hj
