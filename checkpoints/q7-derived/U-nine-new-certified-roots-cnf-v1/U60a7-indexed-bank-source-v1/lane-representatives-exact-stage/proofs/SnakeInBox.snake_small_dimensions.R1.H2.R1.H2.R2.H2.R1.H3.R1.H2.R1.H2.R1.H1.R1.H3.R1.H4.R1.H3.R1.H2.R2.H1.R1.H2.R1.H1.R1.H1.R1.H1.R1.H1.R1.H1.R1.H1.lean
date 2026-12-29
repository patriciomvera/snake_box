import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
def ws : List Nat := [0xcc60248114004, 0xe005, 0x84408802400a0030010005, 0xdeb89200ca05500a0030010005, 0xdeb89200ca05500c8030010005, 0x6f5c0ca04d0120050010005, 0x1bd7d0a09204460db063021c0ca04e0220050010005, 0x1bd7cdd036c09e03000c8054010005, 0x1af4108839c1b60a2043819409c03a0120064010005, 0x6f5c0aa0440120074010005, 0x1bd7cdd036c10006102f016009e04d0180080010005, 0x37af9ba06d813c0880300120064018005, 0x5401a005, 0x7401a005, 0xb401a005, 0x13401a005, 0x1bd7d6468504901cc078836c01a005, 0xe806402a005, 0x1a806402a005, 0x2a806402a005, 0x9402a005, 0x6bd337598c08c036c1b20c904c00e0040005, 0x124019404a005, 0x37afac9cc603841b20c903280b4052005, 0x37afa4007c83801b60b90548260074005, 0x32813408a005, 0x32815408a005, 0x28c066027012008e006, 0x28c06602b012008e006, 0x110031814c096047022010e006, 0x118831814c096047022010e006, 0x8440a00300100038018008, 0x8440a002f010007c018008, 0x6f5c0c204f0178080018008, 0x8c02600b002000c8058028008, 0x198c12404600f206101c0064028008, 0xcc6046013005701c0080028008, 0x34299ba108836c15806502a813c040008, 0x4a015006801c00a4048008, 0x6f5f591a14cc60a804901a8073836c1b00b805482380c2008, 0x66e8032009, 0x9602b00d803001680a804800c, 0xa603300d8050026812808800c, 0x1e00d, 0xa703380bc050027812808c00e, 0xa703380dc050027812808c00e, 0xa703380dc05e028013c09400e, 0x13c03e00f, 0x13c05e00f, 0x6200f, 0xd7039c1b60aa053021c09e00f, 0x37ae07d03080b403a014, 0xd7ae9001e20e406d82b40f204f01d00a0032015, 0x12a015, 0x2b807c032017, 0x12e017, 0x36c130018, 0xdc9839c1b60d506002a410e08001f00e8040019, 0x37279ba0b003801b60800308154040019, 0x184042019, 0x1c80dc052019, 0x2080e4052019, 0x3c80e4052019, 0x66e82300980308154070019, 0xdc983801b6079030813c09a019, 0x5801c0080030815409a019, 0x3081640aa019, 0x3081640ae019, 0x3c81840b2019, 0x19ba04f027003c01c, 0xcdd036c03c01c, 0xb002000c205e02b81540a001d, 0x3081740aa01d, 0x30817c09e01f, 0x1b93070036c10006102c015409e020, 0xb0038010006102c015c09e020, 0xb0038010006102e01600a0020, 0x42207203501980c8022, 0x1b6023, 0x964072025, 0x1f20f107403901b60c105802b415208703800b805a028, 0xf907883a01c80db05682a410e07001d00c405a028, 0x3981c80db0540288074028, 0xd403a01ce0b505682a410e028, 0x3c81d40e807203601a00c905c02a410e028, 0xd403a01600a90530290110028, 0xcf4036c150028, 0x4b2028, 0xc405a029, 0x5480e4062029, 0x12400e4062029, 0x3c81a40ca029, 0x960152029, 0x4a805c02b, 0xd0a679c15802c, 0x4ba02c, 0x1c406202d, 0x97006202d, 0x36819409a02d, 0x5682ac11a02d, 0x5682ac14a02d, 0x7682b415602d, 0x2dc07e03801bc0cc02e, 0x6d82b810e02e, 0x6b81dc0af055029811c02e, 0x6b81dc0be057829811c02e, 0x82031, 0x7881c40de031, 0x162031, 0x74030417e0b505782b41520a604e0260110034, 0xdc9036c168034, 0xd20684c168034, 0xd20684c16c036, 0xcdd66302300db04c01600ae038, 0x5e010007903a01a00b0038, 0x172039, 0x6d830008003a, 0xd85033809c03a, 0x1a9cd20830817403a, 0x66e81b603b, 0x17e03f, 0x28806402a0130090045, 0x1b40ca045, 0x18a045, 0x37afac8073836c152080032818409c046, 0x1bc0ce047, 0x1b6049, 0x52809804b, 0x52809c04b, 0x88c1b60c6056821c09c04c, 0x3980f106d833415a04c, 0x35901cc078836c15a04c, 0xd646a6c19804c, 0x76833418a04d, 0x96419a04d, 0x97019a04d, 0xa8419a04d, 0x6b2039c0db068032410e04e, 0x353a0e806d836010e04e, 0xe703781a00cf065031811c04e, 0x6b2043a0f1073836c14404e, 0xd646a6c19c04e, 0x6a7419c04e, 0x30817c0ae04f, 0x3f81840be04f, 0x96419e04f, 0x97019e04f, 0x1b6051, 0x35e9ac7cc603e41d00db06803240ac054, 0x35e9ac706c83240ac054, 0x35ea25c07403801b60d604001840b0054, 0xd7a6b1c1a8054, 0x6b241a8054, 0x1b93d64e9001d00db04001940c2055, 0x1aa055, 0xd7a6b1c1ac056, 0x6b241ac056, 0x1ae057, 0x1b2059, 0x6d8264100061, 0xcdd836c100061, 0x9601c2061, 0xf8072036c0f0064, 0xd7a83901b6064, 0x6cd81c8064, 0xce065, 0xd6067, 0xe6067, 0x1ce067, 0x1d2069, 0xdb26cdc1d406a, 0xde06b, 0x1de06f, 0x8003dc1e20e706c0324110070, 0x7c01e20ee07603a01a0070, 0x7c02000f107703a01a0070, 0xa801e2071, 0xdc96d941e4072, 0xfe073, 0x1ea075, 0xdc983e01b6078, 0xde06e4c1f807c, 0x6f041fc07e, 0xcc60248114086, 0x43a0ee074039c18c0bf05b8238110087, 0x324112087, 0x2bc11e087, 0x33c11e087, 0x7382a414e087, 0x7382bc14e087, 0x10007c83a01ae0d006482e016e087, 0x67832418e087, 0x6b832418e087, 0x73832418e087, 0x8881d00e706a8340192087, 0xd483c81e20ea06c0354192087, 0x88c1a00b00500238118088, 0xd403a01700b505682a414c088, 0x7201d00d00648318188088, 0x7201d00d80680324188088, 0x3e01d00db06c0354188088, 0xd783a01c80d0066032418c088, 0x11103a01c80d0066032418c088, 0x7201d00d8068032418c088, 0x1b608b, 0xe703b81bc0d0067832818c08e, 0x1b6093, 0x7501e80dc06c03541a4094, 0x32c0d605b0278130097, 0x7b82fc16e097, 0x7b83641ae097, 0x4420db06c0354188098, 0x492098, 0xcdd663413c09c, 0x1b609d, 0x37c0fe06002fc16c09e, 0x1b609f, 0x80830417e0a1, 0x8741e40ea07303901840a2, 0x8841e40ea07303901840a2, 0x33180a3, 0x8801ec0ee074039c18c0a6, 0x4b20a8, 0x3c41620a9, 0x6082e416a0a9, 0x7c83041720a9, 0x7883a41920a9, 0x6a81580ab, 0x4ba0ac, 0x3c41620ad, 0x7883b419a0ad, 0x7883bc19e0af, 0x7883bc1ce0af, 0xf804001e20ee07603a01a00b0, 0x7e02000f907b03a01b00b8, 0x80830417e0b9, 0x1b60bb, 0x8083e41e20c1, 0x1b60c3, 0x1cc076036c19a0c4, 0x6a83341920c5, 0x6c83541920c5, 0x1c407203501980c5, 0x7581f20e706d83601ae0c6, 0x1b60c8, 0x3c41a20c9, 0x6c835c1aa0c9, 0x1ac9cdd66304b80e006d83641aa0c9, 0x7083641aa0c9, 0x7c83641aa0c9, 0x7c83641ae0c9, 0x7883a41ce0c9, 0x7c83c41d20c9, 0x1b60cb, 0x7883bc1ce0cf, 0x1b60d3, 0x1ba0db, 0x1be0db, 0xdc903981c80db, 0x1ca0db, 0x1d60db, 0x1e00db, 0x1e60db, 0x1fa0db, 0x1fe0db, 0x33cc0db, 0x35340db, 0x6e4b5ea0db, 0x6f5b66e0db, 0x36ce0db, 0x6f5b7260db, 0x1b66d8583a81cc0e4, 0x37ae119, 0x422129, 0x42212b, 0x42212d, 0x422145, 0x422147, 0x42214b, 0x42214d, 0x42214f, 0x37ae161, 0x42216f, 0x37ae179, 0x440197, 0x4621a9, 0x4421ab, 0x4461ab, 0x4401af, 0x4461af, 0x4461bf, 0x4381c5, 0x4381c9, 0x4401c9, 0x4521c9, 0x4601c9, 0x4381cd, 0x4421cd, 0x4461cd, 0x45a1cd, 0x4601cd, 0x4401cf, 0x4461cf, 0x4601cf, 0x4421d5, 0x43a1d7, 0x4381f1, 0x4461f1, 0x4581f1, 0x4501f9, 0x9704b0248, 0xa844b8248, 0x542259, 0x34259e7, 0x34299e9, 0x3481a15, 0x358da9b, 0x3591a9d, 0x35e9ac9, 0x3615af5]
def ts : List Step := [⟨0xdc9e903374211073836c1aa0a904c0200040015,37,0x6d01c600e403c006800d203a005d0067004001140378011002400300498139021201dc00000b9005000e005e011f0242030807d80f5020a03d005b80d501ac036006600ce⟩, ⟨0x1a40108839c1b60a904001940c204e,50,0x7b801701a6015c0928136018c0178072007b0102001800281400184026004c813b021203d405c803b01f6041406080f400f804380858008002c03500140038013e02dc06e007700360454000800001aa028006b00d80198033803f00a5⟩, ⟨0x108839c1b60a904001940c204e,52,0x26008804c003701840078097012f011602ec04f008e011401d80a0807c0178040407600fd01dc03d405c803b00360454000807e014a03ec08280c101e80440087010b0010005806a00280070027c00000b70198033806e00d501ac036003b80a0⟩, ⟨0x359198c073836c15a04e,27,0x2b805800850110032804180c6025c03f8099012802480224046808c021403d408180dc017203ec08280c101e802dc06600ce⟩, ⟨0x8441ce0db04001940c204e,48,0x1cc03bc078002a00c40064040812a018402600a1800e01c8017c01d0136014203780a10119021c042c00400c101f6024c07a810501e801dc06e00b7007600a001c0117002c035004f800001aa028006b00d8019803380400116⟩, ⟨0x4220db04001940c204e,27,0x22c05d80bf025a01d406d810f0288040407e81060208043407700f5020a03d0081807701b802dc06a80a001ac036006600ce⟩, ⟨0x39c0db067831815e08e,7,0x39c066810101fa03d408280f4⟩, ⟨0x3900e806d835418c088,6,0x7880c6019603d408280f4⟩, ⟨0x12807483981b60a201d0090032008,11,0x9801f00520168038807e00a901e804140810103⟩, ⟨0x4a01cc0db04001940c204f,60,0x1601ec02c80c701bc015c07c00a1009601c4021809b0180051c0a400970008004009d8076027a0464088013e021c04a0092813f0204036806d810f01d80418082010d01dc04f008500f5020a040c03b80dc017202dc07a003b005000e000b00d4013e000006a80a001ac036006600ce⟩, ⟨0x6e4c3f00e706d835411007001d00e4052019,12,0x1d402b407680f900e802d001e803e00e603ec07a0105⟩, ⟨0x1f807c839c1b60d806082a4110070,7,0x2b407500ed01c203ec07a0105⟩, ⟨0x6f5f3741c907c839c1b60d806602a4130070032813c070020,30,0x4e008400480014003806a00e8052c079810a00ee02e40140038002c035000000c101e802dc06a80d601b003300670131024804d40930110⟩, ⟨0x6e4c1ce0db06c0354152080032818409e029,43,0x33c01a80b3004601c802d80440168053007800d3020003fc06a003b005004c00928110023604380a500b00270017009a8126028e03ec08280c10070027c05c80b701aa035806c00cc019c03d003b80a0⟩, ⟨0x37260e706d8354152080032818409e029,43,0x3900418040012c027005a007101f0005407b00f9013c05340a500b00270017003b8000007600e004f809a0254030807a8135024c051c07d8105018202e405b80d50140035806c00cc019c03d0088010e⟩, ⟨0x1b93073836c1aa0a904001940c204f,40,0xd003a005d00670042019000700e400be04d802a8057029c043800000d4007600a001c009f0242030807a811d024e051c07d80c1017203d006f8105017802dc06a80a001ac036006600ce⟩, ⟨0x6e4b3742110e606a01d00db05682a414c0650278090040019,29,0x6a003e01d001780e0018a011403700110024000800c800f0106024c0828077000002e405b80d501ac036006600ce01e800a009f010b⟩, ⟨0x8441b60d505482000ca061,50,0xf8032001c0184071805e01c8054009d8076027a04f8085814f017803b00770109012601dc01d80280070005806a009f0000047c090812a018403d408e8127028e03ec08280c10292051408880b9016e035405000d601b0033006700f4⟩, ⟨0x1ac8cdd08443980db05682a00ca04f0168090040019,26,0xf802f00b0011402b00110274000809d801900ec020c09e80ec01dc024c08280770050003800000d501ac036006600ce⟩, ⟨0x4220db06a82000ca061,56,0x1b2031007480d700c6019405c006800d202f407400ba00ce0084087010b027c0548072800e01c8017c09b00de02a20490099812a024404840a380c2021003d405c803b005000e000b00d4013e000007d8105018205240a2811101e802dc06a80a001ac036006600ce⟩, ⟨0x6b241c00db06a02000c204f,8,0x9401080858098027c00ec01c009f⟩, ⟨0x4220db05402000ca061,51,0x1140178011003e000802c007b00ac031809d0125027604a403b0152027a055000700e400be04d805080de01d803b804980f500ee02e401d80280070005806a009f000003ec08280c10292051408880f4016e035405000d601b003300670153⟩, ⟨0x34802110e6839c1b60ad054821c05002400c8030010005,18,0x1001200f601bc0630053024a0474094812c0272042407a80b901f6041406080f4⟩, ⟨0x1ac8cdd0960490211073836c1a80a9032813c040019,41,0x5100c002d000f8034021600bc04b80450026004400100190106055800700e400be017009b00930278042808180b70050005800000d501ac036006600ce01f603d00828076027a03b00770077⟩, ⟨0x1a40cdd09644220e706d82b4152098032813c09a020,42,0x36806900e803a005d006a00ce007c010002f008a01bc0088012019200080430019001e024c09c810901ea040c03b80b9005000e000b00d4000003ec08280c101e802f005b80d501ac036006600ce⟩, ⟨0x6b204220db05682000ca061,54,0xe008f005a00b8018006701d002b0057013402560398041808400fe0560085009300fc03d405b80010000035406b00d80198033808c0116022a029407d80f400ec04f407600ee00ee0244058013802ae05540a981490222051401d803801a8027c0500105⟩, ⟨0x359021106d82000ca061,42,0x3d00290016017408700300216007c04b800e00c2009402f00e402b204ec03b013d01d803b808480930278042803b803b005000e00898112002c035004f800001aa028006b00d8019803380a28153⟩, ⟨0x21106d82000ca061,45,0x2c0038012401b0045004400ac03f8009022002440018005021c028400d00130084042c0aa0098027c05680a98145002c0294049807e0002000006a80d601b0033006700d4007600a001c009f0140046008b0115⟩, ⟨0x8441b6080030813c01c00d,54,0x5600ae01f600b8058013401b401240730092026e04ac094004500bc017c042007f00200034007000f020c04100850109012603d408280f401b8000006a80d601b0033006700d4013e046008b010c014804ec03b013d027c028c0ad810301d803b803b80a0⟩, ⟨0x4220db06701900bc04f02500c405c00e,13,0xb2009a0198035807d015600b0017004e0126041408c011a⟩, ⟨0x6f0366fac8d0a036c144067030813003a014,19,0x1780418033025002d406d00b1015402a005380a6020e041808200ee02120414081810c⟩, ⟨0x108836c19c080030813c09800e,49,0x6600d600b400e015e0022011805b00490120023c0ae810800fc041406e00010000035406b00d80198033808c0115023404ec03b013d027c028c07600ee00ee007c049802102b800a0050003b0070027c08600a402b6040c03f8116⟩, ⟨0x8441b6080030813c09800e,33,0x129010404b40720146012402fc0af8084021403d0082813e014602e8033802102b800a001d8038013e0430052015b020602dc06a80a001ac036006600ce⟩, ⟨0xf803b81d00db05682ac06202d,6,0x57006500c003d408280f4⟩, ⟨0x22106d833018c080032018406202e,64,0x4e030c04b80eb002a00fc057805a0160037802b8137026c017c0b080e3026601a003480ca019202f407400fb01b6047808301040278042807a810501b8000005c80f401a800ec0140038013e044008600a4027601d809e813e0146040c07600ee00e801a803b80ba00ce02dc06a80a001ac036006600ce⟩, ⟨0x110039c1b60c604c021c05c006,20,0x1a003440690069003a032c06e80bd01d003ec06c00f5020a02e407a00ba00ce04700900125⟩, ⟨0x7203880e806d833018c088,7,0x3c8063014701ea041407a0103⟩, ⟨0x108836c1980c6040018406202e,42,0x11803e0028014805a014801c403f00b20123020403680b1812502c4041808200ee020a01dc06e00b9016e03d0000800001aa035806c00cc019c03500140038013e02800888110021802900ad8103⟩, ⟨0x6f5c1b6080030815c09e031,16,0xae016805080710096010c06a80a001ac036006a003b0070027c0880119⟩, ⟨0x4220db040018409e00e,58,0x64005001c403c002b0095012e016002080b001c8017c0508088010e02180b280c0013605980b0007400d401b0010801f02b8024c09e010a020a02e405b80d501ac036006600ce01e800ec0140038013e046408600a4027404ec03b013d027c028c0ad810301d803b803b80a0⟩, ⟨0xdb04001e40c806102b00a003a014,45,0x9500a80120039804c004601100830104012604f008500f5016e035406b00d80198033806a003b005000e004f81100232043005200a100ae038802b013a027601d809e813e0146040c07600ee00ee028007a0105⟩, ⟨0x6d835c10006403080a003a014,36,0xa8006007d00a202d00274083010401ea02dc00000d501ac036006600ce013e043005200a100ae038802b013a027601d809e813e0146040c07600ee00ee028007a0105⟩, ⟨0x6d82000c806102780a003a014,16,0x96010c04d81690142015c09e010a007600e004f80a3023204300520103⟩, ⟨0x4220db04001840ae04f,36,0x9e000805080790014012c0238024011e010c049807e0076045008801190056001c01880280000035406b00d80198033808600a402b6040c01c009f008c00bc0b380a0⟩, ⟨0x74036c1000640308158070014,22,0x510094004600fc09e010a01ea041407a00d501ac036006a00280070027c05000a3022004300520103⟩, ⟨0x74036c1000640308158052014,35,0x3b405f0074014401c001e803e007801cc0b60139021203d408280f4016e035406b00d80198033801c009f00ec04f409f00ec01dc01dc050009b027804280518103⟩, ⟨0x21106d82000c204f,30,0x11803e014403f00b6816b02d40118003802f0062059c07a01050000035406b00d80198033806a00280070027c0500110021802900ad8103⟩]
def os : List (Nat × Nat) := [(320,0xdc9e903374211073836c1aa0a904c0200040015), (321,0x1a40108839c1b60a904001940c204e), (322,0x108839c1b60a904001940c204e), (323,0x359198c073836c15a04e), (324,0x8441ce0db04001940c204e), (325,0x4220db04001940c204e), (326,0x39c0db067831815e08e), (327,0x3900e806d835418c088), (328,0x12807483981b60a201d0090032008), (329,0x4a01cc0db04001940c204f), (330,0x6e4c3f00e706d835411007001d00e4052019), (331,0x1f807c839c1b60d806082a4110070), (332,0x6f5f3741c907c839c1b60d806602a4130070032813c070020), (333,0x6e4c1ce0db06c0354152080032818409e029), (334,0x37260e706d8354152080032818409e029), (335,0x1b93073836c1aa0a904001940c204f), (336,0x6e4b3742110e606a01d00db05682a414c0650278090040019), (337,0x8441b60d505482000ca061), (338,0x1ac8cdd08443980db05682a00ca04f0168090040019), (339,0x4220db06a82000ca061), (340,0x6b241c00db06a02000c204f), (341,0x4220db05402000ca061), (342,0x34802110e6839c1b60ad054821c05002400c8030010005), (343,0x1ac8cdd0960490211073836c1a80a9032813c040019), (344,0x1a40cdd09644220e706d82b4152098032813c09a020), (345,0x6b204220db05682000ca061), (346,0x359021106d82000ca061), (347,0x21106d82000ca061), (348,0x8441b6080030813c01c00d), (349,0x4220db06701900bc04f02500c405c00e), (350,0x6f0366fac8d0a036c144067030813003a014), (351,0x108836c19c080030813c09800e), (352,0x8441b6080030813c09800e), (353,0xf803b81d00db05682ac06202d), (354,0x22106d833018c080032018406202e), (355,0x110039c1b60c604c021c05c006), (356,0x7203880e806d833018c088), (357,0x108836c1980c6040018406202e), (358,0x6f5c1b6080030815c09e031), (359,0x4220db040018409e00e), (360,0xdb04001e40c806102b00a003a014), (361,0x6d835c10006403080a003a014), (362,0x6d82000c806102780a003a014), (363,0x4220db04001840ae04f), (364,0x74036c1000640308158070014), (365,0x74036c1000640308158052014), (366,0x21106d82000c204f)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 320 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<5 then (if page<2 then (if page<1 then 0x26492c095a4ab24e124c92447e2038fa07a23a91c30d846a435019d8cbc65632a1750b74594279137090447622d115088c434215106066832c18e0c6854c2a213f08b03e01c8091045022010e07c03c01d40e607203501640aa051028013c0960470228100076037 else 0x5892c355baac3560aafd54ca294f726252d89624ada4d9260904468a34114c88443fa1ed05282040ba020fe07ea3f31f58f687b33d59e98eea76d3aa1c30e166f737a1bb8da86cb3649aa0d2c6923279824be05b52d716b4af65472a31450a224f027693ac9ce4e6) else (if page<3 then 0x77d3bd5ddeeed767bb2dd6ceac741b9adcc8e56722b8e9c68e2f708b835baedc76ceb665b20d7d6bdb5c5a9cd4d6a4b521a48d1168832518fcc7163831b18cec5e62eb1618aac52622304181ebf95fb2fb17d6be45ec2f2978aba75d2ae9173eb855ba2dc9646b15 else (if page<4 then 0x9874bea5bf2d896b4b4259d2cd9664b2e5952c29524a4a51928893f49ca4b922a90ac8423971c78e2c6ce34d1a58cd46463071778ba45c22a511a880c4021e10e1864c30e14906d833c1660a303c7fd3f9df7af827a5bd1de8cf457a23d0de64f107843c09df8efb else 0xac6562eb15589ac3d616b09565aaf5576aa9543aa0d4fea1f50aa8153fe9fd4fca7dd3e69f14f7a7853ba9d94eba6fd3569674b2a53d29a949488a3d517289941ca0ad03e8053fc9e0ceee7693a49accd266913479a2cd126873419a04cfe67d33d99dccea673338))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 5525 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 5525 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 5525 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 5525 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 5525 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 320) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5525 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5525) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (i-0) := by
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5525, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  obtain ⟨lo,hi,eq⟩ := origin0Eq i (by omega) (by omega)
  have v := h (seedRef i) (by omega)
  rw [origin0Lift (seedRef i) lo hi, ← eq] at v
  unfold seedMask at v
  rw [List.getElem?_eq_getElem hiw,Option.getD_some] at v
  exact v
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem checkOK : check ws ts os = true := by decide +kernel
def outMask (i : Nat) : Nat := val ((os[i]?.getD (0,0)).2)
theorem osLen : os.length = 47 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 47, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State1]
  by_cases h : i<5525
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5525 < 47 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5525) hj
    change Sat f (wantedMask (i-5525))
    rw [q]
    exact outGood f good _ hj
