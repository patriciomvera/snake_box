import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
def ws : List Nat := [0x8a009002800c004, 0x49802800c004, 0x34012005, 0x54012005, 0x7402a005, 0x6f5f4d80c105b81d008203701900a4032005, 0x1b806402e007, 0x1b80a404e007, 0x334411804c024c0b003801b8080014008, 0x4a00700300148098048008, 0x9403a812606801b80c0052008, 0x25007903280c0052008, 0x5200d00580280124088008, 0x9300c8044014009, 0x9302480a4014009, 0xcd106601700a004980a4014009, 0x2480a4032009, 0x112009, 0xdeb899c126030014808003200a, 0x334411804c024c0b004901c00dc04000a, 0x66883300b8050024c0f206503080c005200a, 0xd3702a005000b, 0xd600b, 0x34d800b, 0x4700b803c010007402800c, 0x4780bc03e010007c02c00e, 0x2780bc03e00f, 0x65d8120010, 0x208084032011, 0x20808403a011, 0x126013, 0x37afa6c13381d00d004101800a4048014, 0x6f5c0e803c01c00c8048014, 0x74032015, 0x2e808403a015, 0x2f011804001e40ec06101c0080032016, 0x9b01d807c03801b80c804c016, 0x5b80fc06e017, 0x99c0ee017, 0x6688130018, 0x20808403e019, 0x1bd7da86c8c4ce0c103c8104052019, 0x3c8164092019, 0x668813801c, 0x20808403e01d, 0x30810404201d, 0xa002000c204101f00e006001d, 0x10407a01d, 0x19d00cf03781820b7050026812c01e, 0x674013c01e, 0x2080fc06e01f, 0xa0020008203e01e00e0060020, 0x608204082021, 0x19a204e0260082021, 0x4a00d003801800a404c024, 0x194052025, 0x1a40ca025, 0x4a00d006501c00c0052026, 0x5b80dc066027, 0x14e027, 0x34dc0a801d00b8058028, 0xd3702a00d6028, 0x34dc0ba05702b0150028, 0x1a6e07582e8150028, 0x69b0150028, 0x6f5c10007903380dc060029, 0xdebe6884ce09c04c024c060029, 0x348194092029, 0x3c81a4092029, 0x3881a40ca029, 0x3c81a40ca029, 0x6dfb6460f003c81a40cc029, 0x3c81a40ce029, 0x3c81c40d2029, 0x10407a02d, 0x674016e0a8050024c06c030, 0x5b80fc06e033, 0xe6033, 0xdd583f81f808003c81a0070037, 0x104072037, 0x3f810407e037, 0x6eaf6a1b2312504041d407603901a807e037, 0x5b81dc07e037, 0x674033c0e105b824c07e037, 0x6eac2fc0fe03c81ac082037, 0x3f81e40ee037, 0x6eaf6a1b230db03a41700b704981e40ee037, 0x7b82fc16e037, 0x99816e037, 0x5e00fa0790340160082038, 0x5e00f207603a01a00b0038, 0x5e010007903a01a00b0038, 0x5e010007903b01d00b0038, 0x1babd9186701d40e105e028013a09304001e40b0038, 0x2f00f8075024c0e607103501a00b4038, 0x5e010007903b01d00d0038, 0x6eac1f808003c81d80d0038, 0x10407a03b, 0x1f408203d, 0x2fc08003f81cc0bc03e, 0x5f810007f03d01d80bc03e, 0xd91024c0c003f, 0x99c0ee03f, 0x17e03f, 0x494040, 0x5f010007d03601940b8041, 0x4081e40c2041, 0x2f007903b01c40ca041, 0x37560fc04001e40d6041, 0x4081e40e2041, 0x4081fc0e2041, 0x4081f40f2041, 0x4081fc0f2041, 0x4081fc0fa041, 0x328134092045, 0x1f00ea064024c0f0048, 0xd4e69b4190048, 0x6a68190048, 0x3c81a40ca049, 0xd646a6c19804c, 0xd646a6c19c04e, 0x1a2051, 0x6d3c2f00f807803a812607403901a80d0058, 0xcd106601700a004981e40c2059, 0x4081e40d2059, 0x1b2059, 0xdeb83a412605a, 0xe605b, 0x1ba05d, 0x1be05f, 0x375610107e03a812608003c81a00c8060, 0x1b2407002180d6060, 0x1b2407002180e6060, 0xd91038010c060, 0x1b24d638380126060, 0xf004001c20dc06c0340140060, 0xf004001c20de06c0340140060, 0x99c1c2061, 0x7903a81cc0e403901a80cc064, 0x6d4b6460ea03901a80cc064, 0x36a5b2307303900cc064, 0xda86c8c0cc064, 0xda76c841c8064, 0x1b40d2065, 0x1d40d2065, 0xd6065, 0x3e81c40da065, 0xe6065, 0x1e40ea065, 0x1f40ea065, 0x1b2107c03c01d407803901c00d4066, 0x36460ea03c81d40d4066, 0x36a5b2303c81d40d4066, 0x1ce067, 0x1b50d9181e40e2069, 0x1d2069, 0xd9083e01e00ea03c01c80e006a, 0x36460f007501c80e006a, 0x36fdb4f07803a80e006a, 0x1b5107803a80e006a, 0xdbe6d3c1d406a, 0xdbf6d441d406a, 0x1baacbb02180e406b, 0xe606b, 0x34d806b, 0xdbf6c8c1e0070, 0xdd56df41e4072, 0x6dfc1e4072, 0xee073, 0xd926b1c126073, 0x6c88126073, 0x1ea075, 0x1ee077, 0x1b7d07c03a8126078, 0x1b2307c03c81c8078, 0xdd56c841f0078, 0xdd586d81ec0b8053024c102079, 0x9281f607b, 0x6eac1f807c, 0xdeb6ea41fc07e, 0x6eac1fc07e, 0x202081, 0x21c07083041500a004c824c120086, 0x38c0e606b033818e086, 0xd9165d81d6086, 0x126087, 0x2210c803901a00a80528280122088, 0x3300b80500264126088, 0x33a00f107403841b00c9063026412c088, 0x19907903a81b00d0064831814e088, 0x7201b00d00648318188088, 0x19907403901b00d4066032418c088, 0x43a0ea06082f415c08a, 0x12608b, 0x6701780a004e826812808c, 0x2b414a08d, 0x67817c0a004f826812c08e, 0x8801900a80500264126090, 0x10e83a817c0bd050027c126091, 0x788304162091, 0x708344192091, 0x12a093, 0x12e093, 0x6601c20c905c0280132093, 0x3300d805c0280132093, 0x8941f00e005c0280132093, 0x136093, 0x6701fa0e105e028013a093, 0x21d075030417c0ba058828013e093, 0x33c0ff07082f813e093, 0x2290db03d81d40b805b82b014c093, 0x6f5f58e26711608741d40e906482e0150093, 0x166093, 0x39416e093, 0x1aa093, 0x1ae093, 0x6b241d4093, 0x1e6093, 0x6c8b58e093, 0x6eab58e093, 0x6c93592093, 0x3640093, 0x6eab750093, 0x8841e80bc05c02c8148094, 0xdb03d817c0b805b82c814c096, 0x708364192099, 0x8901f40be05e02ec16409a, 0x7f83f41ec0ee05f02ec16409a, 0x49609a, 0x30417a09d, 0x7e83841ba09d, 0x6082fc16e09f, 0x7f837c19e09f, 0xe004001820be05e02e01600a0, 0x22107202b01500a5, 0x7382dc15e0a7, 0x39c18e0a7, 0x3a41ce0a7, 0x3bc1ce0a7, 0x7c02000f107703a01a00ad, 0x7883041620af, 0x45210007f83f41e40f107503a01a00b0, 0x3041720b7, 0x7f830417e0b7, 0x7f83dc1ce0b7, 0x1d60bb, 0x3f41820bd, 0x7f82000ff07b03b81bc0be, 0x7f82000ff07d03b81bc0be, 0x4940c0, 0x8083c41c20c1, 0x8083f41c20c1, 0x8083fc1c20c1, 0x8083fc1e20c1, 0x8083fc1fa0c1, 0x7201d00d8068032418c0c4, 0x1c407203501980c5, 0x1c407203741980c5, 0x3bc1ce0c7, 0x3dc1ce0c7, 0x70834419a0c9, 0x7883841a20c9, 0x43a0f207883a81d20c9, 0x1b50d9183c41d20c9, 0x7883841a20cd, 0x7e83841ba0cd, 0x7f02000fd07d03b01c20cd, 0x7f83841be0cf, 0x4420fc07c03d41c80d4, 0x23007903a81cc0e4, 0x36a5b2307903a81cc0e4, 0xda76c841cc0e4, 0x1d60e7, 0x7f83c41de0e7, 0x6eab6460ea, 0xdebeeaf6a60ea, 0x34d80eb, 0x364a0eb, 0x37ae119, 0x37ae11d, 0x37ae11f, 0x41a129, 0x422129, 0x37ae129, 0x37ae137, 0x418141, 0x37ae141, 0x41a179, 0x420179, 0x37ae179, 0x37ae17d, 0x37ae17f, 0x452191, 0x438199, 0x440199, 0x44a199, 0x450199, 0x45a199, 0x462199, 0x43819d, 0x44219d, 0x43a19f, 0x44019f, 0x44819f, 0x43a1b7, 0x4401b7, 0x4581b7, 0x4381c1, 0x4401c1, 0x4501c1, 0x4581c1, 0x4421c5, 0x4521c9, 0x4401e1, 0x4481e1, 0x4381f1, 0x4521f1, 0x43a1ff, 0x4401ff, 0x3345977, 0x33a19a3, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x364bb23, 0x369db23, 0x36fdb53, 0x37adbab, 0x67401f20b70540280126030, 0x8742000ff07e83d81e20ee07503a017c0bc05c02b8140093, 0xdd5ec8c43a10007f83d81e20ee07503a017c0bc05c02b814009304001e40e406601c00c0052026, 0x1bd705b82000f206501c00dc060029, 0xdd5ec8c43a10007503241780b7050024c10007903901a80b0037, 0x19d0075038016e0a80500274126030, 0x7c03a81cc0e005b8280132093, 0xdd5ec8b3a00ea07002dc1500a00498184060029, 0x44810007f83e01d40e706702f816e0a8050026412608f]
def ts : List Step := [⟨0x6eaf3a00ea07002dc1500a00498184060029,44,0x92027c030006c01fc03f40a880e8018800c001880b400a400c80280067011a00b80a6006a015c054006500d901aa013c034002b023c04bc06680f201f203900670099029e01080a7014800b0012c0a00149⟩, ⟨0x37579d0075038016e0a8050024c060029,40,0x1c0020039003e005c02300370282022c04c01430108020c04300ae028a02140a90099029e010805c801e0182036406a804f00d00390067005800960524015814e0280044c08d8148⟩, ⟨0x1babce803a81c00b70540280126030,65,0x15101d0031007b813d025a04440938125004e027403d80f4004601ac02e0051006202d002900250064014003380a1013000b804580a7005a026403500a9010c0438057014501b4050c0a08040007a054c090811e022c044c0a400ca01b203c807c80d5009e012c03400e4019c05240a1014401b000ac0a70140⟩, ⟨0x7f03c81d00d006102080dc06001d,8,0x23e047402f802e00aa0140027806a⟩, ⟨0xce803a81c00b70540280126030,55,0x14802f802e0240047408d0119007200ec07000f401e602cc0aa8130024a00500a60094008c043c04700a00080005c05300a2028201a804280aa028602bc08900de01b60550015814e0172032806a00d901ba03c807c80d5027e0500027804b00d003900670149⟩, ⟨0x67401c00b70540280126030,34,0x4601470298010401f80a700d405200a100a9010c036c0a20143015c03700a080b8022a045008800f502ac02e406c80d5027e0500027804b00d003900670149⟩, ⟨0xcd106602500f807503841700a004c824c0f006501b80c005200a,5,0x43001401cc00780cb⟩, ⟨0x11083e01c20b7054028013a093,16,0x18603a806f810c019e030809600d60192035007900d501ca03e407200ce⟩, ⟨0x37afa6ccd106601f00ea07082dc14009303c00dc060029,25,0x1000a001c01d0090004e00240050158001e03c807c804f00d00390067011b002e00dc04700a0015a029006e80d5⟩, ⟨0x11487803881b608003f41f00f1075039c1c20b7050026412607803481940c0029,21,0xef01a4040c08100ec01fe04040848087020a03840398043013603c807c80e4019c035409c013c⟩, ⟨0x3757b2211487803881b608003e01d40e707082dc14009904982040fe07801b80c005201d,41,0x800030021c0010004020a03840008073000e003801c800a02b60270059006e00e2013c0448058022e046c0a400aa002e023805000ad014805040a180da01ba0354017803401f201a007200ce⟩, ⟨0x6c8b3a012807c03a81ce0e1053826412607803280e0060029,20,0x1780384039809c0022010c0228009007203b0076803b0194037405500a40282050c06d0037⟩, ⟨0x36c0ff07382dc14c093,9,0xe001e803cc06500d401e403e407200ce⟩, ⟨0x1babd9167402000ea07382dc1500a004981e0060029,64,0x1a0038807480c60162019005600e00102039c00d803000620074016003302b802d00af015d005e0108015813a026c056409b8130025a049c0948128024c04940ad008e014002b406500d401ba03c807c80d5027e0500027806801c803380a4811b023c048c0a400650112055c02c004b014805040a180da⟩, ⟨0x37afb4fd9167402000ea05b82a014009d04981e4060029,40,0x1d2039c0638031003600a000e0012004e032c04f007500920110005000f026804980ac80e500d003c807c80e4019c04fc0a00058009605240ab811b014e02a806c80a4002e05040a180da⟩, ⟨0x35359a20cc04a01d40e105c028013209303c80dc060029,7,0x11003a800a0196003c00b8141⟩, ⟨0x1bab0cc84001e20ea074039c1a00b7050024c102079,19,0x528078011101e803cc07880f6016802c8038006f01b201a007900f901c803380928128⟩, ⟨0x3757b4fd9167402000ea07382dc1500a004981a4060029,48,0x1d2031c06300e7003600c400e802c00660588082809e00ea0124022009b027e013c08f00650112029c05500d901480504017802b00d0049409b012902c201080b0005802be050c06d011b0290055c025814001e403e407200ce⟩, ⟨0x3757b4fd9106642000ea07383841920b7050024c102079,16,0x2c40418082809e00da01a007200ce014e02a806c80a40282050c06d0125⟩, ⟨0x1babda7ec8b3a0100075039c16e0a8050024c060029,56,0x156017c06f8055017402d006400c601a2039c00d8031003a00b0019816400ea0038008800a02c604900968128024c04940b0802f008400ac0b000c901a803c807c80d5027e0500027806801c8033808d811e02420520032808902ae016002580170282050c06d015f⟩, ⟨0xdd5ec8b3a0100075039c16e0a8050024c060029,26,0x8003000e007c01b000b0128011801b808e02ca057c06e80d5009e01a007200ce00b0012c08d8148002e05040a180da⟩, ⟨0x37afb22cd103e01e00ea07082dc1500a004982000fa07803300dc060029,33,0x2200d2007c0158092008a025401b8159011c0498050009602b402b406e80d5024402a80520141028603680198062023c01940448058009e01a007200ce⟩, ⟨0x6eaf6459d0075039c16e0a8050024c060029,33,0x9e00920238041014c02ce02c807d80fa016a059804c80dd01f203540a0004f00d0039006701490112055c02c004b0290029c05500d9014805040a180da⟩, ⟨0x3757b22ce803a816e0a8050024c060029,29,0x8a0090002c005000f015a04a8050010d021e05a000b80a40282050c05500da01b2037407900f901c8033806a81400096052408d8148⟩, ⟨0x1bd7da96c8f344198075038416e0a004981e40d406401f00dc060029,30,0x120006000e00000028027002e05840a0814301520134054008b012e007806080f201f2013c03400e4019c046c08e01450132043806c80d5⟩, ⟨0x1babce806783300ea05b82a01400930320120060029,32,0x500048013803101960344079807400a8029000b016a00a601a007900f901c803380a000580096055c09181130290051006c00ae02d2052406a80d9⟩, ⟨0xdd5e7403300ea05b82a01400930320120060029,32,0x116029005480740286032c0b0804202b204b80b580f201f20390067014000b0012c0ab811b028803600a280ae0292026408701690226052006c80d5⟩, ⟨0x6eaf3a019807502dc1500a00498190060029,20,0x4e02ec0080011001401100b600f201f2039006701400096046c0a400ae02d2052406a80d9⟩, ⟨0x1babd91e74033210007503a016e0a805002641260700350190090030,48,0x1a203cc01880b40058018c019808102c4022008280e100ea050c054809f011603e4027808900b004780918145015c023404c810e0226052006c80d50274049c029812d024a012c017802b02b204980ab8149028001a007200ce⟩, ⟨0xdd5e7402000ea05b82a01400930348190060029,49,0x14b0180058807700eb00760414023815e01e803cc03a00a700a80290051816e0092011004d80c101e403e4027806801c80338091814401b002b804c810e02d2044c06c80d5026004940210159024c05b40ab8149029001600258140⟩, ⟨0xdd5e7402000ea05b82a01400930350190060029,35,0x5c007014102dc050c03f005e015201fc045804f00d003900670121028a026408701690226036406a804202b204980b68157029201600a0000a02de046c0a4004b⟩, ⟨0x6eaf3a010007502dc1500a00498190060029,47,0x41005f80bd01d80384069814302bc01d00a0800e00a8029000b0170002200280b780d600d003c807c80e4019c046c091814401b002b808701690226036406a8129026004940210159024c05b40ab8149029001600258140⟩, ⟨0x37579d007502dc1500a00498190060029,26,0x24809f010401b007d80fa016a05c4046806801f20390067008902ae016002580ae0292026408701690226052006c80d5⟩, ⟨0x1babce803a816e0a8050024c060029,38,0x9480bb0264009c0af0029016800ec050801100e000d8053800b0298011801b8091012605c808700ae02d2036407900f901aa0500027806801c8033802c004b0292046c0898148⟩, ⟨0x6eaf34410007883a81a00b7050026012608103c81a406e00a,27,0x4d407880e9018e006c00680f301ec002005a00b200f801c001a006f01b203c807c813f009e01a007200ce022c052004d8027⟩, ⟨0x6eac2000f807083601a00b7054028013a09304001b00ca060,12,0x16401a40730080010e04e40ac806801c803380910148⟩, ⟨0x3757b2308003e01d40e1068032416e0a8050027412608003901b00d4037,21,0x12b00ba053403e817501ca03e4027806801c803380448058015c022c04c810e01b203540898148⟩, ⟨0xdd5e9b734419807c03a81c20b7054028012606a03480dc06000a,44,0x9800800198021005e00d4015817602e8009c08280cb01f401d00528038011e01d804d00f201f2013c03400e4019c04780a200d80116026004c810e015c035408981480142029c054814501b4050c0a080d9⟩, ⟨0x8802000f106402f81780b80540280132093,7,0x31c07480c5026803e407200ce⟩, ⟨0x6b2353614807883841a20680328160092008,5,0x7200ee00300840079⟩, ⟨0x6eaf6a1b2310e84001fe0fd07883a816e0a004981e40ee037,18,0xa500eb00ac057809800f2015803d807980f901c80338088810e0226052006c80d5⟩, ⟨0x6eaf64619807c03a81c20b7054028013209303901a80d0037,36,0x18e03a405b013302f403cc07b00b4016401c005a805900b401e802d807d019802e407900f9009e01a007200ce0242051804c0099021c02b806a81130290028405380d9⟩, ⟨0x19a208c026012607902480dc04000a,7,0xa8009804f00d003900670027⟩, ⟨0x8742000ff07e83c41d40e807382dc140093,12,0x1d605780a5013001e403d807980f901c8033807a0111⟩, ⟨0x37579a208003a81c20b7054028013009304081e406e028,48,0x7c03c007780e9027604cc0be8105020e01d00be00e3022203d007980f6014a02d0059006d00e000d003780d400d003c807c80e4019c045800a810e0226052006a80a1014e02a40a280da0286050402000d9007a05080a200d8⟩, ⟨0x19a20a0027013008002080f8070030,4,0x6600bc01a802b⟩, ⟨0x37579d00cc04001d40b70540280126030,64,0x3400f003c001900c201280858081006603dc01400ee00620578068813e026204b80ac817f01e602d002a802600cc02b002f817e01f2013c03400e4019c016008c011e0242026004c810e015c035406c81130290009c0bd8177002a02a40a280da02860504020003d02e605080a200d802ae05240258140⟩, ⟨0x1babce806601d40b70540280126030,28,0x9c03f007d80b5030005dc07c8140009e012c03400e4019c055c01e80150284051006c00ae01b4050c0a0804002e6052406a80d9⟩, ⟨0x1babce803a816e0a8050024c0d2030,60,0x1d2031c06300e7003600c400e802c0066058808280fa00e8029403b009a013603c807c813f009e0478057008b0132043806a81130290028405380a9028a03680a181410080036401e81730284051006c01360252014c0968125009600bc0158159024c06040ab8149028001a007200ce⟩, ⟨0x6eaf6fdb2310e84001d40b7050024c102079,18,0x76817d02bc029405a00b200da01c0037806801c8033808701130290036406a8130⟩, ⟨0x1babce806781c20b704982000f207403400dc06001d,18,0x6880f3006202d001600550066017c07c804f023c04840a40053005e01a007200ce⟩, ⟨0xdd5e7401d40b70540280126030,34,0xc180b5030806080158159025a049809281810130029c04c80a9021c02b80a280da02860504020003d02e605080a2011301b0036406a8140009605240ab8148⟩, ⟨0xdd5edfb6461fe0fe072038c1c40db04001f40ee07603981c20d806482dc14c09304402040f2037,24,0x16e02f80858100020a03e00850057014a02d005900b000da01c003780d60172035c03400f201f2039006700d5⟩]
def os : List (Nat × Nat) := [(338,0x6eaf3a00ea07002dc1500a00498184060029), (339,0x37579d0075038016e0a8050024c060029), (340,0x1babce803a81c00b70540280126030), (341,0x7f03c81d00d006102080dc06001d), (342,0xce803a81c00b70540280126030), (343,0x67401c00b70540280126030), (344,0xcd106602500f807503841700a004c824c0f006501b80c005200a), (345,0x11083e01c20b7054028013a093), (346,0x37afa6ccd106601f00ea07082dc14009303c00dc060029), (347,0x11487803881b608003f41f00f1075039c1c20b7050026412607803481940c0029), (348,0x3757b2211487803881b608003e01d40e707082dc14009904982040fe07801b80c005201d), (349,0x6c8b3a012807c03a81ce0e1053826412607803280e0060029), (350,0x36c0ff07382dc14c093), (351,0x1babd9167402000ea07382dc1500a004981e0060029), (352,0x37afb4fd9167402000ea05b82a014009d04981e4060029), (353,0x35359a20cc04a01d40e105c028013209303c80dc060029), (354,0x1bab0cc84001e20ea074039c1a00b7050024c102079), (355,0x3757b4fd9167402000ea07382dc1500a004981a4060029), (356,0x3757b4fd9106642000ea07383841920b7050024c102079), (357,0x1babda7ec8b3a0100075039c16e0a8050024c060029), (358,0xdd5ec8b3a0100075039c16e0a8050024c060029), (359,0x37afb22cd103e01e00ea07082dc1500a004982000fa07803300dc060029), (360,0x6eaf6459d0075039c16e0a8050024c060029), (361,0x3757b22ce803a816e0a8050024c060029), (362,0x1bd7da96c8f344198075038416e0a004981e40d406401f00dc060029), (363,0x1babce806783300ea05b82a01400930320120060029), (364,0xdd5e7403300ea05b82a01400930320120060029), (365,0x6eaf3a019807502dc1500a00498190060029), (366,0x1babd91e74033210007503a016e0a805002641260700350190090030), (367,0xdd5e7402000ea05b82a01400930348190060029), (368,0xdd5e7402000ea05b82a01400930350190060029), (369,0x6eaf3a010007502dc1500a00498190060029), (370,0x37579d007502dc1500a00498190060029), (371,0x1babce803a816e0a8050024c060029), (372,0x6eaf34410007883a81a00b7050026012608103c81a406e00a), (373,0x6eac2000f807083601a00b7054028013a09304001b00ca060), (374,0x3757b2308003e01d40e1068032416e0a8050027412608003901b00d4037), (375,0xdd5e9b734419807c03a81c20b7054028012606a03480dc06000a), (376,0x8802000f106402f81780b80540280132093), (377,0x6b2353614807883841a20680328160092008), (378,0x6eaf6a1b2310e84001fe0fd07883a816e0a004981e40ee037), (379,0x6eaf64619807c03a81c20b7054028013209303901a80d0037), (380,0x19a208c026012607902480dc04000a), (381,0x8742000ff07e83c41d40e807382dc140093), (382,0x37579a208003a81c20b7054028013009304081e406e028), (383,0x19a20a0027013008002080f8070030), (384,0x37579d00cc04001d40b70540280126030), (385,0x1babce806601d40b70540280126030), (386,0x1babce803a816e0a8050024c0d2030), (387,0x6eaf6fdb2310e84001d40b7050024c102079), (388,0x1babce806781c20b704982000f207403400dc06001d), (389,0xdd5e7401d40b70540280126030), (390,0xdd5edfb6461fe0fe072038c1c40db04001f40ee07603981c20d806482dc14c09304402040f2037)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 338 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x2e71730b7c5972ca1620ad45652ae9524a7053527c93449844be24d125492448824390207ee3e81ee0ef876c38d1c10dd06de35c1aa0d045da2e71700a8050023b116889844221110488143fc1ea0ea074c39e1cb0e106fc35e1710b085581a60b302b814c00a003 else (if page<2 then 0x4b8a59d2ba9594a9a5211f68c2447217908083e41c200cfc67e23f09f80fbc7dc3ed1f58fa47c83d09e5cf207843c19dccea673539a1cc4e5e72e3959ca8e3871638a9c10e066f83789bbcdda6ec3729b8cd646ab33318b8bfe5fe2fe17e4bf05f62f9978cbbe5d4 else 0x5e3af0d778bb05d1ae896acaf757b2b8d5a6ad0567ab31576aad5542a95546aa054eaa1950aa8353ea9f14d6a5a526a93148ea4651ea8f1472a3751aa8c144aa0b505282540ea0550228054009fd4fda7d13dc9eb4efa7793ba9b14d826a134299b4cc265932a98b)) else (if page<4 then 0x7a83d3de98f487a3bd15e84f2e796bc91e30ef9779bbb1d86eab74d3911c86e4271e3845bd2ddf6eab711b74d916c53619af4d4268ab441a1ed0e686b431a14d09683b419a02cff67cb3d99deced674b3959c0cde66eb36d9b2cc165db269906c596253081820c0a else (if page<5 then 0x926c8fe47d223910482a4131dc8e7472e3951c88e3c6fe3791bb8cfc67a33b1988cbc64231f18e8c6c6323171838b3c5822a71508a7c3aa1cd0dd86843361990bd85b42a60cf06682ec17209d04d81dc0e6070fe97e73efdf7afb77d0be79f1ef897c1be09ec4f61 else 0x25552a8953ca8653b299940c9fe4f727693949b24d726092fc9764b724f))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 4727 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 4727 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 4727 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 4727 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 4727 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 9, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 4727 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 329) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4727 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4727) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.u25Bank10464) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg329 : ∀ k : Fin 9, 4727 ≤ seedRef (329+k.val) ∧ seedRef (329+k.val) < 4779 ∧ seedMask (329+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (329+k.val)-4727) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 329 ≤ i) (hi : i < 338) : 4727 ≤ seedRef (i) ∧ seedRef (i) < 4779 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (seedRef (i)-4727) := by
  have h := origin1Pg329 ⟨i-329,by omega⟩
  rw [show 329+(i-329)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 4727 ≤ i) (hi : i < 4779) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State1) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh1) (i-4727) := by
  simpa only [show 4727+(i-4727)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25FreshAt1 (i-4727) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<4779, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State1) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs329 : i < 329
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 53 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 53, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25Fresh2]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.u25State2]
  by_cases h : i<4779
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-4779 < 53 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-4779) hj
    change Sat f (wantedMask (i-4779))
    rw [q]
    exact outGood f good _ hj
