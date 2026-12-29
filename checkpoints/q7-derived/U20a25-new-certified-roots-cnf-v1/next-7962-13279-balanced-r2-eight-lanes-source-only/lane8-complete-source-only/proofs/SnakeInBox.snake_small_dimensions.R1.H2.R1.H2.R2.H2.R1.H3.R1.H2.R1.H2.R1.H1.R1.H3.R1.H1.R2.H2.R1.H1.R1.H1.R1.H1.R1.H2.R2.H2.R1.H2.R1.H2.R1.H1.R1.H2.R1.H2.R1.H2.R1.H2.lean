import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x652000c004, 0x6eab2ec07201d00b8058004, 0x10e004, 0x6520114004, 0xe005, 0x8e018409a03c0100074028005, 0xdeb81f40ca03c01c00c8028005, 0x7402a005, 0xa404a005, 0x4a00ce04901c00dc052005, 0x22c05601b006002e006, 0x5c01e007, 0x4780bc03e010007c03400e, 0x1976076034019a0bc05802b41480a00450220058010, 0x65d8120010, 0x2080c4052011, 0x4700b80410100074034014, 0x8240e803c01c00c8048014, 0x6f5c0e803c01c00c8048014, 0xea015, 0x4780bc03e010007c034016, 0x7f02d80f807803b019008003e016, 0x132019, 0x1d807c03a01b, 0xec06601b, 0x668813801c, 0x3645ac703081740ac01d, 0x3e81840ba01d, 0x3f81840be01f, 0x608104062021, 0x2080c405a029, 0x2080c405e029, 0x3c81a4092029, 0x3c81a40ca029, 0x3c81a40ce029, 0x67f015802c, 0xd2067f415c02e, 0x608104072031, 0x60810407a031, 0x608204082031, 0x162031, 0xec06e033, 0x1ec076033, 0xea033, 0xdb03d81700b7059029812c036, 0x4ce036, 0x5f82dc12e037, 0x5e00fa0790340160082038, 0x5e010007903a019c0b0038, 0x2f008003c81cc0b0038, 0xd37690417403a, 0xd603b, 0x3f81f40f603b, 0x5f010007d03d01d00b803c, 0x17e0bc02000fe07903381780b003e, 0x5f810007f03b01b80bc03e, 0x5f810007f03d01b80bc03e, 0x2fc08003f81cc0bc03e, 0x5f810007f03d01d80bc03e, 0x17e03f, 0x5e010007903a01a00b0041, 0x92c182041, 0x6a68190048, 0x3751ac605401c80ac049, 0xe603b01b80d0066832811804c, 0xd646a6c19804c, 0x6b1819804c, 0x1b22d6381680ac054, 0x3e81840ba055, 0x1e40ea055, 0x5e0100079034019c0c2057, 0x99849417803f81e40e8057, 0x3f81e40ee057, 0x2f008003c81d80d0058, 0x3e81840ba05b, 0x1ba05d, 0x998494060, 0x20503901a80cc064, 0x21403901a80cc064, 0xda76c840cc064, 0x6d300cc064, 0xda76c841c8064, 0x6d301c8064, 0x1e40ea065, 0x1f40ea065, 0x3f81e40ee067, 0x1ce067, 0x1d2069, 0xdbd6d341d406a, 0xdbe6d3c1d406a, 0xdbf6d441d406a, 0x6deb64206a, 0xde06b, 0x1baacbb02180e406b, 0xe606b, 0xf606b, 0x34d806b, 0x1de06f, 0x1bd6dd4ec843f810007a03c81ca0dc05e01f00e4070, 0x1e2071, 0x1baadbd83e00f0072, 0xdd46dec1e4072, 0xdd56df41e4072, 0x6ea358e072, 0x6ea3642072, 0x1e6073, 0x369c073, 0x1f40f2075, 0x1ea075, 0xdd56c841f0078, 0x3f40fe07d836817407a, 0x9281f607b, 0x1ba907f03f00fc07c, 0xdeb6ea41f807c, 0xdeb6ea41fc07e, 0x6eac1fc07e, 0x6520114086, 0x69b0124086, 0x3640086, 0x4c8244112087, 0x1d80d005e02c015a0a40500244118087, 0x29c11e087, 0x7c032010007883a01a00b00568280122087, 0x5b826412e087, 0x6601c20c905b8280132087, 0x6401a00b0050024411c088, 0x6601700a004c8258128088, 0x43a0ea05d02b815808a, 0x8901d40c105f82dc15808a, 0x11a08b, 0x6401e20e1058028012208b, 0x15a08b, 0x19608b, 0x34d808b, 0x56827412208d, 0x7883841a2091, 0x65db292092, 0x166095, 0x7c83841b2099, 0x39415a0a5, 0xd3602e815c0ac, 0x7f02000fd07d03941780ad, 0x4941fa07f03ec1b40ad, 0xfe04001fa0f407883841b60ad, 0x7883b41ca0ad, 0x7e83c41da0ad, 0x6082fc16e0af, 0x7c02000f1076039c1a00b0, 0x7c02000f107603a01a00b0, 0x7c02000f107703b01a00b0, 0x3041720b7, 0x6082fc1760b7, 0x7f830417e0b7, 0x7f02000fd07d03b01ca0bc, 0x7f02000fd07d03d01d80bc, 0x7883a41ca0c9, 0x7e83c41da0cd, 0x3ec1ba0db, 0x23007903a81cc0e4, 0x7e83c41da0e5, 0x3f41ea0e5, 0x1ea0f3, 0x6c8b58e0f3, 0x36400f3, 0x40a117, 0x42a117, 0x40811d, 0x37ae11d, 0x40a11f, 0x37ae129, 0x408179, 0x410179, 0x37ae179, 0x41217d, 0x37ae17d, 0x40a17f, 0x37ae17f, 0x438191, 0x448191, 0x44a199, 0x44a1b7, 0x4601cd, 0x4601f1, 0x4601f9, 0x4601fb, 0x4601fd, 0x3345977, 0x3535a6d, 0x3539a6f, 0x358da9b, 0x3591a9d, 0x3641ac7, 0x3645ac9, 0x3751b7d, 0x3755b7f, 0x6eab58e21d0fc04001ec0f207503600f0070, 0x6ea01f0078, 0x1bd607f03f00fc07c, 0xda803cc0cc064, 0xd916b1c2fc17c04001fc0fa07603080f807803b, 0x66881d40d005d02dc1600a004c824410e015, 0xd9001680ac054, 0x1ac6cd103c41820b0050026412c09104381f40c205d, 0x1a6c0540104074031, 0xdd56def58e1f808003d81e40ea07082e014009904381e00e4070, 0xfc04001f20f607903c41d40e1050026412c088, 0xd646a6f34411c07883401820bc05b82c015a0a004c824410e06101e0080028005, 0x1ac8d36e68846010007f03c81e20ea07083041780ba05b82b41500a004c821c0f207203501840b004101f00c403e005, 0x1babd91668b29023008003d81e20ea070830417e0bc05b82a014009904881e40b004101880b805801f, 0x33440f107082f01600a004c824411601c, 0x6eab6459a211804001e20ea070830417e0bc05b82a014009904901e40b004101b80c405201f]
def ts : List Step := [⟨0x1ba9d646a6c3980fe078834019408c03f018408203c0100074034005,11,0x27003800400036012c0208010000a029c0390007⟩, ⟨0x1bd7da76c8b58e26612502000fe07902f016008203e0100074034014,11,0x14c023804f003400d800800b00158029c02600bf⟩, ⟨0x369db210bc02000f207402c0104070029,4,0x9e0084018003c⟩, ⟨0x37adb4ed63892846010007f03c81e20bc05d01e40ea072,16,0xdc027403780620132027c038805100d6014c03600b80172018c05f8067⟩, ⟨0xda76c8b5379a212508c02000fe07903c41c20bc05d02c0140099048822c100079039016008203e01e00ec070036014808003e005,32,0x9000e8005002a0028004405200a8015e02ac05500d501ac035000e00d3000e005c0688084010202d40600016010e01300168004001002fc03380bd⟩, ⟨0x1b4ed91668b29023008003d81e40f107503841820bf05e02dc1600ac050026412208003c81c80b004101e00ec070036014808003e005,23,0xb003c808900fa01f805880b4016601dc03d807f010001d006b80bb0118025801d80970130024801e8087⟩, ⟨0x369dac712508c02000fe07883841780ad04001f80f207202c0104070029,15,0x238047808d00e00144035805300d80354056007200ce02fc05c00b9⟩, ⟨0x6a683e0100078838416e0b0056828013209104381e40d2029,8,0x16601f0059003e00f4008002b8087⟩, ⟨0x49423008003f81fa0f407883841780ad,6,0x47009a011e024405c00b9⟩, ⟨0x1ac612508c02f010007f03c81e20ea07083401780b005682a010007e03c81c80d40680308160082038,18,0x4d803e012800fc048004600a4014002c006500e0036c029806c005e00f005b00bd⟩, ⟨0x1ac6cd105f01e20c10580280132096048821c10007d03d01d00c203c,2,0x1a80ca⟩, ⟨0x24a11804001fc0fd07903c41d40e106802f01600ad,6,0x4f00a00126036c04880b6⟩, ⟨0x1b4ecd108c02000fe07903c41d40e106082f016e0b005682a0140099048821c10007e03c81c80d406102c010407803b01c00a4048014,17,0x2a0022037403580c5015a02ac05600dc01b402f406c80b600f60378043803d⟩, ⟨0x1b4ed63892846017808003f81e40f105e02e810007f03c81c80bc05802080f8070029,7,0xd8058004f01ac014c06a80bf⟩, ⟨0x369c24a11805e02000fe07903c41c20bc05d02dc1600ad050026412208704001fc0f2072035016008203e01e00ec070036014808003e006,21,0xa002a0294064804e009e0154024004500a600ac024803c01b402f407000b6002c0070026002d⟩, ⟨0x6f5b69db22d63892846017e0be04001fc0fc07903c41780ba04001fc0f207203080f807803b,10,0x21804a0088012001a80c7006801c406b0067⟩, ⟨0x5f823c11604001fc0f205e01f00ec06c033010007c030006,6,0x50048002800e800c002a⟩, ⟨0x369db22cd1652046010007b03c81e20ea070830417e0bc05b82c01500a004c824410007903901a80b004101e00ec070036014808003e005,34,0x4a8061012000dc04f005500ac0134029801101c6029005400af015602a8070801c01be032003a008301b0002000200b60076025c04c0016010e0130016803d⟩, ⟨0x6f5f69db22d90eb1c1000790308160082038014808003a01a,10,0x2300220034013c00800530026035405600a7⟩, ⟨0x1b4ed91668846010007b03c81e20ea070830417e0bc05b82c01500a004c824812208003c81c80d405802080f007603801b00a404001f,29,0xb0028003005400aa01aa007006b007201ca02f400b80bb00d0034403a80760006000000100e40076025c04c008801740130016803d⟩, ⟨0x1b22cd108c02000f607903c41d40e106082fc1780b7054028013209203c81c80d405802080c405201f,34,0x3a00cf0106008c01200010064032c073005900cc00a001d80970130024805e00be018000740138026004a013001680d201a00038007801e003e022005d003d⟩, ⟨0xd91668846010007b03c81e20ea070830417e0bc05b82a014009904901e40d405802080c405201f,26,0xe0039015e01c806080aa01580164018806a01ce00ec04c0027004a013001680d201a00038007801e003e022005d003d⟩, ⟨0x1baad6466881fc0f107503401820bc05d02dc1600ae0500264122080035818407c03c01700b004001f,24,0x7000700578072014c029c0670067004602f401200c801760004019005d00c0017c02e005e006602e805e00be⟩, ⟨0x1ba907f03f00fc0790340160082038,4,0x5e02b00380072⟩, ⟨0x1b500bc03cc10007f03c81a00b0041,5,0xc600aa014c024803c⟩, ⟨0x36459a211804001ec0f107503841820bf05e02dc1500a004c82480f205802080c405201f,49,0xdd006801ac0568071015602b007580ea01b6036803d808c019601d405d80bd00d0028805180a100d203a002d00e9009800b406900c201a002d8014003b012e02600490088018000f400e8027004c009400f801e010e003800780ba⟩, ⟨0x3755ac7ca407e02000f607903c41d40e105c02c014009904881e00e406a,10,0x588082018601d004500cc00da016c05f8063⟩, ⟨0x1a9a11804001fc0fc07b03c81e20ea070834017e0b705802b414009904401f80f007203500f007603801b80a4028005,20,0x136025001f009000120148028000601520160038007200c803100668029005c02d805b8073⟩, ⟨0xdebeb1b3440f106082c014009904b024410e08003e81d00c203c01d80e0048014,4,0x54004806e80ae⟩, ⟨0x668846010007b03c81e20ea070830417e0bc05b82a014009904901f80f00720350104062029,52,0x320014043004200f00034048008b00a4015007780a700b001c0039004c00c8031001680cd00f603b800400de019001dc001808c019601d404280bb017a03b405b80960050025c0490088007a00740138026004a0078043800e001e02e80398098⟩]
def os : List (Nat × Nat) := [(211,0x1ba9d646a6c3980fe078834019408c03f018408203c0100074034005), (212,0x1bd7da76c8b58e26612502000fe07902f016008203e0100074034014), (213,0x369db210bc02000f207402c0104070029), (214,0x37adb4ed63892846010007f03c81e20bc05d01e40ea072), (215,0xda76c8b5379a212508c02000fe07903c41c20bc05d02c0140099048822c100079039016008203e01e00ec070036014808003e005), (216,0x1b4ed91668b29023008003d81e40f107503841820bf05e02dc1600ac050026412208003c81c80b004101e00ec070036014808003e005), (217,0x369dac712508c02000fe07883841780ad04001f80f207202c0104070029), (218,0x6a683e0100078838416e0b0056828013209104381e40d2029), (219,0x49423008003f81fa0f407883841780ad), (220,0x1ac612508c02f010007f03c81e20ea07083401780b005682a010007e03c81c80d40680308160082038), (221,0x1ac6cd105f01e20c10580280132096048821c10007d03d01d00c203c), (222,0x24a11804001fc0fd07903c41d40e106802f01600ad), (223,0x1b4ecd108c02000fe07903c41d40e106082f016e0b005682a0140099048821c10007e03c81c80d406102c010407803b01c00a4048014), (224,0x1b4ed63892846017808003f81e40f105e02e810007f03c81c80bc05802080f8070029), (225,0x369c24a11805e02000fe07903c41c20bc05d02dc1600ad050026412208704001fc0f2072035016008203e01e00ec070036014808003e006), (226,0x6f5b69db22d63892846017e0be04001fc0fc07903c41780ba04001fc0f207203080f807803b), (227,0x5f823c11604001fc0f205e01f00ec06c033010007c030006), (228,0x369db22cd1652046010007b03c81e20ea070830417e0bc05b82c01500a004c824410007903901a80b004101e00ec070036014808003e005), (229,0x6f5f69db22d90eb1c1000790308160082038014808003a01a), (230,0x1b4ed91668846010007b03c81e20ea070830417e0bc05b82c01500a004c824812208003c81c80d405802080f007603801b00a404001f), (231,0x1b22cd108c02000f607903c41d40e106082fc1780b7054028013209203c81c80d405802080c405201f), (232,0xd91668846010007b03c81e20ea070830417e0bc05b82a014009904901e40d405802080c405201f), (233,0x1baad6466881fc0f107503401820bc05d02dc1600ae0500264122080035818407c03c01700b004001f), (234,0x1ba907f03f00fc0790340160082038), (235,0x1b500bc03cc10007f03c81a00b0041), (236,0x36459a211804001ec0f107503841820bf05e02dc1500a004c82480f205802080c405201f), (237,0x3755ac7ca407e02000f607903c41d40e105c02c014009904881e00e406a), (238,0x1a9a11804001fc0fc07b03c81e20ea070834017e0b705802b414009904401f80f007203500f007603801b80a4028005), (239,0xdebeb1b3440f106082c014009904b024410e08003e81d00c203c01d80e0048014), (240,0x668846010007b03c81e20ea070830417e0bc05b82a014009904901f80f00720350104062029)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 211 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<4 then (if page<2 then (if page<1 then 0x48023c514c87f429a0f107683a41ca0d504280c4059ffcfba7d53e39ec8ed075839c1cd0e5c7183839bf8de66bf34799bccd46673221908b2854728194009c24a824b91e47983cb1e30e9474039019d0c405fe2ae0b50504224106065831817601f00f007403400a else 0x667b1bd8d0c3761330197e6be85eb2e9d732b8d5bf2df56f2b6c5b42d756aab475a0acf1664b2b5952ca164eb255902c51624b0657dabe95f2af857b2bd55e8af35722b555a8ab755aaa99546a9f54eaa51520a7051e28753f09f44f9a7b93b29d44d9a50d282939) else (if page<3 then 0x9a9cd4269f34c9a54cf26593269904c525b32ac93e49c64df256928493e49524291ec8f237f1a68d2c67e32118c8b645a62c9137899c49e2070b18454052026fe17ee3f69f6efb47d83e71f1cf8b7c4be21efef6d780b989c28db26ce34399deceb67433819b6cd5 else 0x589ac33614b055826bfd5faaa9d39698b4c3a5752568894439bbcd966c9355)) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 4968 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u25Bank12546) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u25Bank12546]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 4968 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u25Bank12546) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u25Bank12546]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 4968 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u25Bank12546) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u25Bank12546]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 3, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 4968 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u25Bank12546) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u25Bank12546]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 195) : 0 ≤ seedRef (i) ∧ seedRef (i) < 4968 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u25Bank12546) (seedRef (i)-0) := by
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
    · have h := origin0Pg192 ⟨i-192,by omega⟩
      rw [show 192+(i-192)=i by omega] at h
      exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 4968) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.u25Bank12546) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg195 : ∀ k : Fin 1, 4968 ≤ seedRef (195+k.val) ∧ seedRef (195+k.val) < 5021 ∧ seedMask (195+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (195+k.val)-4968) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 195 ≤ i) (hi : i < 196) : 4968 ≤ seedRef (i) ∧ seedRef (i) < 5021 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (seedRef (i)-4968) := by
  have h := origin1Pg195 ⟨i-195,by omega⟩
  rw [show 195+(i-195)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 4968 ≤ i) (hi : i < 5021) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh1) (i-4968) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited4 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited2 i (by omega)]
  simpa only [show 4968+(i-4968)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt1 (i-4968) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Pg196 : ∀ k : Fin 2, 5135 ≤ seedRef (196+k.val) ∧ seedRef (196+k.val) < 5192 ∧ seedMask (196+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (196+k.val)-5135) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Eq (i : Nat) (hl : 196 ≤ i) (hi : i < 198) : 5135 ≤ seedRef (i) ∧ seedRef (i) < 5192 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) (seedRef (i)-5135) := by
  have h := origin4Pg196 ⟨i-196,by omega⟩
  rw [show 196+(i-196)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin4Lift (i : Nat) (hl : 5135 ≤ i) (hi : i < 5192) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh4) (i-5135) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited6 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited5 i (by omega)]
  simpa only [show 5135+(i-5135)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt4 (i-5135) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Pg198 : ∀ k : Fin 4, 5263 ≤ seedRef (198+k.val) ∧ seedRef (198+k.val) < 5331 ∧ seedMask (198+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (198+k.val)-5263) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Eq (i : Nat) (hl : 198 ≤ i) (hi : i < 202) : 5263 ≤ seedRef (i) ∧ seedRef (i) < 5331 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) (seedRef (i)-5263) := by
  have h := origin6Pg198 ⟨i-198,by omega⟩
  rw [show 198+(i-198)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin6Lift (i : Nat) (hl : 5263 ≤ i) (hi : i < 5331) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh6) (i-5263) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited7 i (by omega)]
  simpa only [show 5263+(i-5263)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt6 (i-5263) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Pg202 : ∀ k : Fin 1, 5331 ≤ seedRef (202+k.val) ∧ seedRef (202+k.val) < 5402 ∧ seedMask (202+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7) (seedRef (202+k.val)-5331) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Eq (i : Nat) (hl : 202 ≤ i) (hi : i < 203) : 5331 ≤ seedRef (i) ∧ seedRef (i) < 5402 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7) (seedRef (i)-5331) := by
  have h := origin7Pg202 ⟨i-202,by omega⟩
  rw [show 202+(i-202)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin7Lift (i : Nat) (hl : 5331 ≤ i) (hi : i < 5402) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh7) (i-5331) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited8 i (by omega)]
  simpa only [show 5331+(i-5331)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt7 (i-5331) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Pg203 : ∀ k : Fin 1, 5402 ≤ seedRef (203+k.val) ∧ seedRef (203+k.val) < 5472 ∧ seedMask (203+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8) (seedRef (203+k.val)-5402) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Eq (i : Nat) (hl : 203 ≤ i) (hi : i < 204) : 5402 ≤ seedRef (i) ∧ seedRef (i) < 5472 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8) (seedRef (i)-5402) := by
  have h := origin8Pg203 ⟨i-203,by omega⟩
  rw [show 203+(i-203)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin8Lift (i : Nat) (hl : 5402 ≤ i) (hi : i < 5472) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh8) (i-5402) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited11 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited10 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Inherited9 i (by omega)]
  simpa only [show 5402+(i-5402)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt8 (i-5402) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Pg204 : ∀ k : Fin 7, 5595 ≤ seedRef (204+k.val) ∧ seedRef (204+k.val) < 5671 ∧ seedMask (204+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh11) (seedRef (204+k.val)-5595) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh11]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Eq (i : Nat) (hl : 204 ≤ i) (hi : i < 211) : 5595 ≤ seedRef (i) ∧ seedRef (i) < 5671 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh11) (seedRef (i)-5595) := by
  have h := origin11Pg204 ⟨i-204,by omega⟩
  rw [show 204+(i-204)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin11Lift (i : Nat) (hl : 5595 ≤ i) (hi : i < 5671) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State11) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh11) (i-5595) := by
  simpa only [show 5595+(i-5595)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25FreshAt11 (i-5595) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5671, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State11) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs198 : i < 198
  · by_cases hs195 : i < 195
    · obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
      have v := h (seedRef i) (by omega)
      rw [origin0Lift (seedRef i) lo hi, ← eq] at v
      unfold seedMask at v
      rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
      exact v
    · by_cases hs196 : i < 196
      · obtain ⟨lo,hi,eq⟩ := origin1Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin1Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin4Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin4Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
  · by_cases hs203 : i < 203
    · by_cases hs202 : i < 202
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
    · by_cases hs204 : i < 204
      · obtain ⟨lo,hi,eq⟩ := origin8Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin8Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
      · obtain ⟨lo,hi,eq⟩ := origin11Eq i (by omega) (by omega)
        have v := h (seedRef i) (by omega)
        rw [origin11Lift (seedRef i) lo hi, ← eq] at v
        unfold seedMask at v
        rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
        exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 30 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh12) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 30, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25Fresh12]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<30) : wantedMask (i)=outMask (i) := by
  have h := outPg0 ⟨i-0,by omega⟩
  rw [show 0+(i-0)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<30) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.u25State12]
  by_cases h : i<5671
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5671 < 30 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5671) hj
    change Sat f (wantedMask (i-5671))
    rw [q]
    exact outGood f good _ hj
