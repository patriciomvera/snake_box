import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def ws : List Nat := [0x22009002800c004, 0x10e004, 0xcc60248114004, 0xe005, 0x6f5c08802400a0030010005, 0xdeb89200ca05500c8030010005, 0xdeb813c09a0300100038010005, 0x6f5c0ca04d0120050010005, 0x1bd7cdd036c09e03000c8054010005, 0x6f5c0aa0440120074010005, 0x6f5c09e04d0178080010005, 0x6f5c0aa04d01a8090010005, 0x54012005, 0x64012005, 0x114012005, 0x37af9ba06d813c0880300120064018005, 0x6f5c0880350148064018005, 0x1bd713281a00880300148098018005, 0xb401a005, 0x13401a005, 0x6630230098030016001a005, 0xdebe8533ce2480560110028005, 0xe806402a005, 0x2a806402a005, 0x1a400ea03e41b60d806a806402a005, 0x2a80d402a005, 0xdebe6e81b604f02680bc032005, 0x6bd337598c08c036c1b20c904c00e0040005, 0x1a80a404a005, 0x3280a404a005, 0x96025006803280dc052005, 0x10e831814c096047022010e006, 0x118831814c096047022010e006, 0x6f5c0a002f0100030010007, 0xdeb821808c02600b0038010007, 0xbc01e007, 0x2b807c02e007, 0x1780a404e007, 0x1b80a404e007, 0x3380a404e007, 0x6f5c0a00300100038018008, 0x6f5c0c204f0178080018008, 0x8c026007002000c8058028008, 0x8c02600b002000c8058028008, 0xcc6046013005701c0080028008, 0x35ea0f106d835c18c0a604c022010e07901c0080028008, 0x8c02600b0038010006402c008, 0x11804c01e40aa0380100074032008, 0x9401a00700300148098048008, 0x4a015006801c00a4048008, 0x9402a00d003801800a404c008, 0x37afa9d15004001d00e106d835410e008, 0x36c052009, 0x1b600b, 0x53019806b028013408800c, 0x12e092023006000c805802800d, 0x13403a00d, 0xbc03e00f, 0x13c03e00f, 0x1b6013, 0x4d016807301e00d4048014, 0x99428008002080a4040015, 0x12a015, 0x2b807c032017, 0x2b80dc032017, 0x12e017, 0xcc606601b00c906082e0128018, 0x36c130018, 0x6630130018, 0x492018, 0x104042019, 0x19bccc6836c042019, 0x69001f20e106d834015a06001d00e4052019, 0x4b824803000e4052019, 0x3c81640aa019, 0x3c81640ae019, 0x5c826412e019, 0x198d06d80e803c01c, 0x337998d04f027003c01c, 0x19ba04f027003c01c, 0x1a140d605001c20db055029014208001d00e0058020, 0x19ba04f0270082021, 0xcf4036c0c2021, 0x142021, 0xcf466ec144022, 0x1b6023, 0x5480a404e025, 0x3280d4052025, 0x14a025, 0x3380dc052027, 0x34819e705b02b8052027, 0x1a807403041600a90530264110028, 0xd403a01700b00548298110028, 0x4b2028, 0x1a9c06d82b0058029, 0x1bd7cdd036c0c2055027811005a029, 0x1c4062029, 0x1bd7dc9836c0f206502c011006a029, 0x34800f1070836c1b007903000e8072029, 0x25c03c8180072029, 0x331825c04c0180072029, 0x6e4f3741780a0036c1800790328160074029, 0xcdd83841b60d806a8220076029, 0x708284076029, 0x372617807f03f00f20760340160082029, 0x1b9312e09602f00f806d819c0ae029, 0x3881a40ca029, 0x3c81a40ca029, 0x36cc0a303c81a80d2029, 0x960152029, 0xd603b01600ad055029011802c, 0xd0a679c3580ec06682f015402c, 0xd0a679c15802c, 0x4ba02c, 0x9602000ed07403041700ad054828011002d, 0x11888b01f00e706d826410e02e, 0x6d82b810e02e, 0x6202f, 0x97015e02f, 0x82031, 0xd20684c168034, 0x4ca034, 0xd20684c16c036, 0x3c81dc0ae037, 0xcdd66302300db04c01600ae038, 0xcdd66302300db04c01e40ae038, 0x172039, 0x6d830008003a, 0x690414603a, 0x1a9cd20830817403a, 0xdc903800c003b, 0x7c036c0f003b, 0x36c14603b, 0x7303901b603b, 0x66341b603b, 0x66e81b603b, 0x1a4108083c41c203b, 0xdc983f81f803b, 0x35ea03b, 0x17a03d, 0x26412e09200c0040, 0xf806d82040c2041, 0x1b9306d82040c2041, 0x18a045, 0x18e047, 0x88c1b60c6056821c09c04c, 0x100078839c1b60cd05802b40e004c, 0x3980f106d833415a04c, 0x35901cc078836c15a04c, 0xd646a6c19804c, 0x97019a04d, 0x1b0acde663419c04e, 0x97019e04f, 0x1b6051, 0x1ac706b03500ac054, 0xd7a6b1c1a8054, 0x6b241a8054, 0x1aa055, 0xd7a6b1c1ac056, 0x6b241ac056, 0x1b2059, 0x2020f106081980c8060, 0xe4070036c0c8060, 0x6d981d40e607203800d4060, 0x12e06a01f20f1054828c110060, 0x25c12402e4132060, 0x6c2c3c00db06c0340132060, 0xf003841bc0dc06c0340140060, 0xf004001c20de06e0340140060, 0xdb30380146060, 0x4c825c05c82d4152060, 0x26412e0920180060, 0x7802000e106f03701b0060, 0xdb203801b6060, 0x6bd41c0060, 0xf806d82040e2061, 0x1b9306d82040e2061, 0x1b6605181a80cc064, 0x2020f107081e00cc064, 0xf8072036c0f0064, 0xd7a83901b6064, 0xe6065, 0x1ce067, 0xcf406a01b60c905181c40d4069, 0x1b9205881c80e006a, 0x1b6407503981c806a, 0x7c036c0f006b, 0x7303901b606b, 0x66ec1b606b, 0x7c01e20ee07603a01a0070, 0x7c02000f107603a01a0070, 0x7c02000f107703a01a0070, 0x542070, 0xa801e2071, 0xdc96d941e4072, 0xdb287501b60d806a82d4132078, 0xcdd83e01b6078, 0xdc983e01b6078, 0x1b9308083c41c2078, 0x36ca0fe07e03e01e4078, 0x1bd607f03f01f0078, 0x1f2079, 0x202081, 0x3901c607403981a00ce0648310110086, 0xcc60248114086, 0x32c0b604f026012e086, 0x36c144086, 0x38c0e606b033818e086, 0x324112087, 0x4001d00e7070836c132087, 0x146087, 0x7382a414e087, 0x6b832418e087, 0x73832418e087, 0x8881d00e706a8340192087, 0x7201d00d806b8340192087, 0x8881d00e706c0340192087, 0xcc03601700a004c8258128088, 0x6a01d00b805802a4146088, 0xd403a01700b505682a414c088, 0x7201d00d00648318188088, 0x7201d00d80680324188088, 0x11103a01c80d0066032418c088, 0x970192089, 0x4440e806c03401920c6061028812408a, 0x1b608b, 0x33415a08d, 0x14208f, 0x1b6093, 0x6a82d4132095, 0x7581ec0de06c035c1a4096, 0x6b82dc132097, 0x492098, 0x304142099, 0x384142099, 0x36c0f906b82dc146099, 0x5c82dc152099, 0x6082e4152099, 0x5c82dc16a099, 0x6c8354192099, 0x708364192099, 0x7c8364192099, 0xcdd663413c09c, 0x3780fc06002f416809c, 0x1b609d, 0x1b609f, 0x3841820a1, 0x8741e40ea07303901840a2, 0x8841e40ea07303901840a2, 0x8881e40ea07303901840a2, 0x11483e41c80db06c03401920a2, 0x66341b60a2, 0x14a0a3, 0x1560a3, 0x1ce0a3, 0x33180a3, 0x35ea0a3, 0x37240a3, 0x5a82b41520a5, 0x4b20a8, 0x5c82dc16a0a9, 0x6082e416e0a9, 0x3900f106c032418c0a9, 0x6a815c0ab, 0x3c41620ad, 0x7883b419a0ad, 0x7883bc1ce0af, 0x4ca0b4, 0x3ec0fe07c03dc1cc0b6, 0x1b60bb, 0x8083c41c20c1, 0x8083e41e20c1, 0x1b60c3, 0x1c407203501980c5, 0x1c407203641980c5, 0x6b833c1920c7, 0x1b60c8, 0x3c41a20c9, 0x7083641aa0c9, 0x7083641ae0c9, 0x7c83841b20c9, 0x1b60d3, 0x1ba0db, 0x1be0db, 0xdc903981c80db, 0x1ca0db, 0x1d60db, 0x1e00db, 0x1e60db, 0x1fa0db, 0x1fe0db, 0x33cc0db, 0x35340db, 0x6e4b5ea0db, 0x36ce0db, 0x1b66d8583a81cc0e4, 0x37ae119, 0x37ae129, 0x37ae135, 0x37ae141, 0x37ae14d, 0x37ae179, 0x444197, 0x444199, 0x462199, 0x4381a9, 0x4401a9, 0x4441a9, 0x4521a9, 0x4581a9, 0x4621a9, 0x43a1ab, 0x4461ad, 0x4621ad, 0x4441b7, 0x4621bd, 0x4381c5, 0x4421c5, 0x4441c5, 0x43a1c7, 0x4441c7, 0x4381c9, 0x4401c9, 0x4441c9, 0x45a1c9, 0x4601c9, 0x4381cd, 0x4421cd, 0x4461cd, 0x45a1cd, 0x4601cd, 0x4421d5, 0x4441d5, 0x4441d7, 0x4401e1, 0x4461e1, 0x4501e1, 0x4461f1, 0x4581f1, 0x4441f7, 0x4441f9, 0x4501f9, 0x9704b0248, 0xa844b8248, 0xa804b8258, 0x542259, 0x33d19bd, 0x34259e7, 0x34299e9, 0x3481a15, 0x358da9b, 0x3591a9d, 0x35e9ac9, 0x3615af5, 0x359198c073836c15a04e, 0x3900e806d835418c088, 0x7203880e806d833018c088, 0xd64e6eb31825c06d83641aa0c9, 0x3a41b6078, 0x36c100061, 0xd4e036c150028, 0x36c0f2061, 0x1ac8073036c14404e, 0x3500f906483041520a3, 0x34299bb06d833c09c02e, 0x1af506d82600aa00c, 0x36c0c204e, 0x7c836c144061, 0x25d11183e41b6061, 0xfc03e41b6061]
def ts : List Step := [⟨0x3e41b6061,17,0x10302b005ac0b8013402a805540b880c000fe02c00470084020205bc08a0167⟩, ⟨0x111836c0c2008,45,0x7000240250014800a024605b8064012202420008029015c02ba02040af8160024a04340880083029001d008500bf02a2059808a8114019402bc0b3811c018a047408f80cc01e403100b9016901e803d407080e4⟩, ⟨0x88c1b6061,51,0x1c803880ed01d200540ac0044008a05a002e800e0018003401a0173017c05440918115023e03280b300c80244048403f808d018002bc0b3800201a0033007900c401e803d407080e402280574040815f02c00494062810d0220020c0b90169⟩, ⟨0x36c0c2028,51,0x1f800d805c00b6034c0b4012801900488090807f011a02e00578167016a02cc05d000201a001480ae015d0102057c0b00125021a020c09980e002e8059808a811f01aa047008e80cc01e4031007a00f501c2039008080c502e405a40880114⟩, ⟨0x1b6061,53,0x92012c01c0038805f02ea023c04d80dc01bc03580a1817402ba02040af80d001aa058006600b80238049405a80f2015e02e806280b30190020c062017202dc05980b480ca02ce03d409100e401c203d008681210220048c0af0124022a047c08a011d⟩, ⟨0x37afa400f806f03581aa074039c1b60cd05681c00b005502200b0052005,41,0x61018e0308056803c0142043c087001901e601e0045810200b001bc0370107020604280ac00bd0124030009100f4024204800ad8123022a04500bb012a0210057405b009600e2042408f80e2⟩, ⟨0x1bd7d646903318222074039c1b60ad02a8110058029,46,0x318031018e01a800e80ad014403c407800e800da055c0ac80c102ee054809d8139026e05240a501460128025805000de01c0048809081200220045408f811d02ec037c0388034025203fc00100d50228033007080e4⟩, ⟨0x6f5f37425c0f0036c0e204f02200a4018005,18,0x5380ea01e0028800e800f01d001140ab80600182046c08d0115023e045008e8176⟩, ⟨0x6f5f37598c0f0036c1b00c60548298110066032015409e008,32,0x56012800400770082010c03f801f01d4038c02980a10164050405380ac020c046c08d0115023e045009400cc0006000807080e4010e02880bb011d⟩, ⟨0x6f5f5e99bacc609703c00db06302a414c066032015409e029,16,0x13c01f0032011701e002800bd00a202bc049008e817601be045001a0128⟩, ⟨0x37afaf4d2066eb3180e8073836c15a0550278110058029,38,0x3005100ee0230022803a00f2005c027800b0008002400e817b01a6040c0ac00c002f2004c04a014f029005e006a80b601ea03d008a011f02ec01c401a00cc000403840720160⟩, ⟨0xdebebd35399bacc603a01b60550278110058029,43,0x1f003200f00140027806e80d40222059004b0094028c04f00a100a301ee03e005d817c0102021c0868120023c0498088015e0248045408f811d02ec037c03881140250017807f80cc01c2039004e8160⟩, ⟨0x6f5f5e9a9ccc603a01b60550278110058029,38,0x4b009401bc051c0a7814e0150022006a806701040214044808102ba057002a017d02c0048808d810d023404840880055022a047c08e817601be01c408a005e01fe033007080e4⟩, ⟨0xd7a89701d00db063015409a005,17,0xa701e003a80a7816d01bc004c04b011b0234045408f811d01be04500570176⟩, ⟨0x37afb93cdd07801c20db0500194074029,14,0x3280a0021c031805380a80236046808a811f022805d8095812d⟩, ⟨0xdebebd737598c0f0036c0aa029,22,0x6300ac0094028000a016d008603a80c0011b0234047c094000201c203900450125016804740570176⟩, ⟨0x37afa9ccc603a01b60550278110058029,33,0x9301bc051c0a7814e030205fc02a015c02ba03540408127011405840bf010d023c04980880055022a047c08e80df00e2045002f00ff0198000807080e4⟩, ⟨0x66eb31825c11104601d00e7070836c0a8029,20,0xf80268032011701e0028006b00e0022005780920115023e05d807f80d50228033007080e4⟩, ⟨0x6f5f5eba9ccc609701d00db02a013c088029,52,0x28a008008300410140034c01b801402060020007815600ee010c074007f01d403d80718180029e060c02a015c02ba035400e8081024e02b805a012501140584086811e024c044002a811f023a05d806f8114006804a007f80cc0006000807080e4⟩, ⟨0x1bd7cdd66304b821d0f003841b60d5063029809e029,30,0x150008008201dc0320043003e01fc07500e300a6043805380ac022c046c08d0115023e05d806f8114006804a00660003000403840720087⟩, ⟨0x6f5f37425c06d826009e0440148090018005,8,0x11801dc03c800f0020010c0740176⟩, ⟨0xdebe90337598c11888b03a80e706d83601aa0990278134032015,7,0x1cc00d00180198000807080e4⟩, ⟨0xdebe90337598c12e03a01ce0db06c035415a0a904c813c09a015,23,0x2ac085804201b60294022818702ec034c0a2014b028404c009b014502c6035406600e101c8037c08a003e⟩, ⟨0x6f5f4819bacc609703c00e8073836c1aa0ad0278134088029,25,0xef03100618003801d014406140a0816301a6035408e817601be045001a00cc0206056006001790026000807080e4⟩, ⟨0x37afaf4d4e66eb31825c11183a01b60d5056813c088029,45,0x7d00c4027807500c601ae029c05601160284028c07c011c03120204043811b021a0468090011e024c04400af0124022a045008e8176025003fc066014f006c0258009800201c2039004c812c012805200b0011f⟩, ⟨0x6a733760db06a8288110029,15,0x4580330082011202040ae815c00a8048808681210220015408a0176⟩, ⟨0x1bd7d4e66301d00db0278110058029,23,0x35807c818a0316026c0c2018202400478088015e0248045408f811d01be01c408a005e01fe033007080e4⟩, ⟨0x1ac8cc6036c15a04e,3,0x5a80b100ff⟩, ⟨0x37af9bacc609701d00db056815009c029,41,0x3d015601fc02980e8021c032800380a7014c02b0048814f02ca060c04e011b0234045408f8034025004ac0570176003a02d000100d5024e05840b0018d023c04740930114019803840720087⟩, ⟨0x1bd7cdd66304b80e806d82b409c029,24,0x12603780a3814f029c05fc0c0818e022a047c06f800201aa049c0b08160031a047808e81260228033007080e4⟩, ⟨0xdebea733180e806d8110058029,15,0x5740ae008100a802280c78160031a063007f810d02200154038805e⟩, ⟨0x6b201b60ad055029009802c,10,0x37013901c404240a5009501280490084011f⟩, ⟨0x331a25c11104601d00db06783300aa029,41,0x3f009c00b801780470092031002180e8023003c0050009e01ba044c08880de027c050c0af0124022a047c08e80df022800d007900f401ea04000548176024c05680ae015d010003ec043009d⟩, ⟨0xcc689702300db06c815c0aa029,26,0x1f804e005c00bc02380490188010c074011801e0028008a003401e403d007a80a902ec04980ad015c02ba020007d8086⟩, ⟨0x663444614006d8360058029,24,0xc4014002980c60194029c056011b0234045408f811401f803f408080a902ec04980ae808001f6021809c014f⟩, ⟨0x1bd7cc683a01b60cf0660154058029,16,0x13c064c08b8194032404500af012400e204a00958100015203ec0bb0126⟩, ⟨0x25c0d403a01b60ad05180e8072029,18,0x2281560090040c06280da00c601f808a80df0228042008f8101010002a40bb0126⟩, ⟨0x66344b81d40d404a01b60d503c00e005e029,43,0xe002500f000c801880c3016e03a0060015602b0040c05200c500aa00d401d815b0246047c06f8034020202e407f00bc01e403d007a811d023c05700ae8080010c01d408b0114015203ec0bb0126⟩, ⟨0x6f5f31a25c07c036c15006802b80e005e029,22,0xe80000162009403480320062040c0930055006a00ec01a0129025a040407d80bc01e403d007a8075⟩, ⟨0x1bd7d2009701b60b905481a00880300148094018005,8,0x15401e0008801c00ac056c0918176⟩, ⟨0x37af98d12e036c1720a9034013408803801780a4040005,20,0x8603b000b005a000800c00cc804d007200a00098123013200d0094808001f6021803a8076⟩, ⟨0x6f5f31a25c06d82e415206802b813408c04401c00bc052020,23,0x9002700220070009401080230000066807a80f400aa00d404c803b006803480ad015c02ba020007d8086⟩, ⟨0xdebea701d00db0270110058029,58,0x528043008a011c0cd80da033001b00648197032c0278089809001bc05300998194022c026c0ca816c012e0578092011501be0450094812b0210047c0548176017803c807a00f5024e03f808f011d024c05680ae015d0100021804b019102c0040007e80fc01f6064002f0071⟩, ⟨0x12e036c172018,4,0x14a010c0228176⟩, ⟨0x25c05c82dc152060,6,0x55810b01d0041408200ec⟩, ⟨0x198d0a003e01b60d705c82d8058029,22,0x66804c01cc04300a9814d025c065008b80f50244046c08c811401a403f805480fb02ec04980ce8071⟩, ⟨0x1bd7cc6836c1720a903c80e0058029,40,0xfe03b4034002e008001ec025809e033e01e80cf0047033a0488090815e0248056c091817600e200d0094012b025a0400080815a02b805740400086019201b007d80bc01e403d007a8126⟩, ⟨0x198d0d485001d00db0670330058029,19,0x32c0890194028804fc09e8133026a04c40990115023e047406f80710228034807f00fb⟩, ⟨0x6f5f31a1a8074036c1600a903c80e0058029,6,0x6d01a001be01c408a00fb⟩, ⟨0xcc689602500db03400dc052027,14,0xf00b100000164013012600aa00d401d80fb017803c807a00f5⟩, ⟨0x331a0db01a80a404e025,14,0x1380b10000015c00e012600aa00d401d80fb017803c807a00f5⟩, ⟨0x6f5f31a0e806d83381980b003c80e0058029,53,0xd901dc039403c01a401ce01e80d18111019e032c06f013e025e05000a18194006403c0075006001d003000ab01580062040c0d1006c02b6048c08a811f023a037c0388114006804a406900fe0100021805480fb02ec049805e00f201e803d40d0812b⟩, ⟨0x37af98d074036c19c0cc05800e0058029,47,0x68c03d003201d6018005b80cf01d0030006f013a028005580ac01940206046005200c5034a056c0918115023e047406f8071022800d009480d201fc04040548176024c02f007900f401ea05700ae808001f602180d0812b⟩, ⟨0x6f5f5380e806d8110058029,19,0x6580d301a10130067004b019102c0040007e80fc010c03ec0c8010800bc047c038812b⟩, ⟨0x35ea25c074036c072029,16,0x1a203180320063023e04940570176024e058408f011d024c033807d8100⟩, ⟨0x6bd41b6078,16,0x2a002b007d0118018a031808d811a022a047c08a011d020004940570176⟩, ⟨0x6f5f53a2a008003a01b6008,24,0x280014025009c008603a001980d1025002d00570176024e058408f011d024c03ec00080ce020006a40b0015f⟩, ⟨0x1bd7d6489701b60c004c0200070029,35,0x27c016802c007a0118055804301d0047c0bb00df025004ac07d80d50228034c018806b035200d0094801d000202d00670100024e058408f011d024c01fc0450160⟩, ⟨0x37afa9d12e03a01b6029,36,0x29e036005380f001d406ac08700ca03540564036803100d606a40d4001d0002033809380ae016804000b0816002be046c08d011e024c045408f8114023a05d801a0129⟩]
def os : List (Nat × Nat) := [(370,0x3e41b6061), (371,0x111836c0c2008), (372,0x88c1b6061), (373,0x36c0c2028), (374,0x1b6061), (375,0x37afa400f806f03581aa074039c1b60cd05681c00b005502200b0052005), (376,0x1bd7d646903318222074039c1b60ad02a8110058029), (377,0x6f5f37425c0f0036c0e204f02200a4018005), (378,0x6f5f37598c0f0036c1b00c60548298110066032015409e008), (379,0x6f5f5e99bacc609703c00db06302a414c066032015409e029), (380,0x37afaf4d2066eb3180e8073836c15a0550278110058029), (381,0xdebebd35399bacc603a01b60550278110058029), (382,0x6f5f5e9a9ccc603a01b60550278110058029), (383,0xd7a89701d00db063015409a005), (384,0x37afb93cdd07801c20db0500194074029), (385,0xdebebd737598c0f0036c0aa029), (386,0x37afa9ccc603a01b60550278110058029), (387,0x66eb31825c11104601d00e7070836c0a8029), (388,0x6f5f5eba9ccc609701d00db02a013c088029), (389,0x1bd7cdd66304b821d0f003841b60d5063029809e029), (390,0x6f5f37425c06d826009e0440148090018005), (391,0xdebe90337598c11888b03a80e706d83601aa0990278134032015), (392,0xdebe90337598c12e03a01ce0db06c035415a0a904c813c09a015), (393,0x6f5f4819bacc609703c00e8073836c1aa0ad0278134088029), (394,0x37afaf4d4e66eb31825c11183a01b60d5056813c088029), (395,0x6a733760db06a8288110029), (396,0x1bd7d4e66301d00db0278110058029), (397,0x1ac8cc6036c15a04e), (398,0x37af9bacc609701d00db056815009c029), (399,0x1bd7cdd66304b80e806d82b409c029), (400,0xdebea733180e806d8110058029), (401,0x6b201b60ad055029009802c), (402,0x331a25c11104601d00db06783300aa029), (403,0xcc689702300db06c815c0aa029), (404,0x663444614006d8360058029), (405,0x1bd7cc683a01b60cf0660154058029), (406,0x25c0d403a01b60ad05180e8072029), (407,0x66344b81d40d404a01b60d503c00e005e029), (408,0x6f5f31a25c07c036c15006802b80e005e029), (409,0x1bd7d2009701b60b905481a00880300148094018005), (410,0x37af98d12e036c1720a9034013408803801780a4040005), (411,0x6f5f31a25c06d82e415206802b813408c04401c00bc052020), (412,0xdebea701d00db0270110058029), (413,0x12e036c172018), (414,0x25c05c82dc152060), (415,0x198d0a003e01b60d705c82d8058029), (416,0x1bd7cc6836c1720a903c80e0058029), (417,0x198d0d485001d00db0670330058029), (418,0x6f5f31a1a8074036c1600a903c80e0058029), (419,0xcc689602500db03400dc052027), (420,0x331a0db01a80a404e025), (421,0x6f5f31a0e806d83381980b003c80e0058029), (422,0x37af98d074036c19c0cc05800e0058029), (423,0x6f5f5380e806d8110058029), (424,0x35ea25c074036c072029), (425,0x6bd41b6078), (426,0x6f5f53a2a008003a01b6008), (427,0x1bd7d6489701b60c004c0200070029), (428,0x37afa9d12e03a01b6029)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 370 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<6 then (if page<3 then (if page<1 then 0x1f40f447683911bb0cec6722f11758b7c562282137891848223d11988c445e22d111888843420f0f2078c3c41d20e306c835619a0ca84781e20ef072031412408c045021c10c07903c01d40e006c03501900c206002d01600aa050025812408e04301d80dc06c003 else (if page<2 then 0x4b1256d262930489a4111a88d143da15106c8174091f90f567a63d19e58eda7593aa1d4ce9c7373989cc0e5a7283939c84e2670e37f1bd4de86d736819f0ce465631e18d0c125f82f11780b9e58d2889440a1450427713b095e4ac24f126890e47f23f11e880e3eb else 0x708b83dc1adad6d63695b30d916c235f5ab2d496a434e1a52d0968433f99f6cfa67ab3c99e0cee674b3519a2cc665d32c5958c94638b1c18d8c5e62eb159888c105f52e9570ab745b92ce5646adf560a9c14dea3450ba8013f69ef4f727b53d89d84e1a699312987)) else (if page<4 then 0x88d445e22110b885442220510188043c61c30c3854c29213909b84cc21e10308083d41da0eb06d82140ea010fe77e2be89f04f787b63d1de88f437993cb1e42f05781bc09df8efb776bb9ddc2eb6753ba71d1ee8373ab9c5cc0e5d72d395dcace55727b8d1c5ee1c else (if page<5 then 0xa72d3869c14dfa6953169614ada52d2929474a2a50d28293f492a47d2268f54189fc4f6276f3a49accd2268b3449a1cd0668133f99f4cf667733a99ccce261d2d1967cb365952c29534a4e52527292e495a4551f68f0471e3671a68ce462a2ff1768b844ce23d11c else 0x2c4761eb0e57f2bf35f0af6d7b2bd55e8af0576eb915b9ace5662b1958bac55626b0f585ac2560eacb563aaf5576aa9553aa6d50ea8352aa94d4a2a2350ba8553f29f74f9a7c53de9e14efa76d3b29d74e7))) else 0; (w >>> (13*(i%64))) &&& 8191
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
theorem origin0Pg320 : ∀ k : Fin 34, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 5525 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 354) : 0 ≤ seedRef (i) ∧ seedRef (i) < 5525 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 5525) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1.u60Bank27053) (i-0) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited1 i (by omega)]
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Pg354 : ∀ k : Fin 3, 5525 ≤ seedRef (354+k.val) ∧ seedRef (354+k.val) < 5572 ∧ seedMask (354+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (354+k.val)-5525) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Eq (i : Nat) (hl : 354 ≤ i) (hi : i < 357) : 5525 ≤ seedRef (i) ∧ seedRef (i) < 5572 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (seedRef (i)-5525) := by
  have h := origin1Pg354 ⟨i-354,by omega⟩
  rw [show 354+(i-354)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin1Lift (i : Nat) (hl : 5525 ≤ i) (hi : i < 5572) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh1) (i-5525) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited2 i (by omega)]
  simpa only [show 5525+(i-5525)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt1 (i-5525) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Pg357 : ∀ k : Fin 8, 5572 ≤ seedRef (357+k.val) ∧ seedRef (357+k.val) < 5619 ∧ seedMask (357+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (357+k.val)-5572) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Eq (i : Nat) (hl : 357 ≤ i) (hi : i < 365) : 5572 ≤ seedRef (i) ∧ seedRef (i) < 5619 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (seedRef (i)-5572) := by
  have h := origin2Pg357 ⟨i-357,by omega⟩
  rw [show 357+(i-357)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin2Lift (i : Nat) (hl : 5572 ≤ i) (hi : i < 5619) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh2) (i-5572) := by
  rw [OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Inherited3 i (by omega)]
  simpa only [show 5572+(i-5572)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt2 (i-5572) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Pg365 : ∀ k : Fin 5, 5619 ≤ seedRef (365+k.val) ∧ seedRef (365+k.val) < 5668 ∧ seedMask (365+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (365+k.val)-5619) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Eq (i : Nat) (hl : 365 ≤ i) (hi : i < 370) : 5619 ≤ seedRef (i) ∧ seedRef (i) < 5668 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (seedRef (i)-5619) := by
  have h := origin3Pg365 ⟨i-365,by omega⟩
  rw [show 365+(i-365)=i by omega] at h
  exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin3Lift (i : Nat) (hl : 5619 ≤ i) (hi : i < 5668) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State3) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh3) (i-5619) := by
  simpa only [show 5619+(i-5619)=i by omega] using OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25FreshAt3 (i-5619) (by omega)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<5668, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State3) j)) : ∀ w ∈ ws, Sat f (val w) := by
  intro w hw
  obtain ⟨i,hiw,rfl⟩ := List.mem_iff_getElem.mp hw
  have hn := hiw
  rw [wsLen] at hn
  by_cases hs357 : i < 357
  · by_cases hs354 : i < 354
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
  · by_cases hs365 : i < 365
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
theorem osLen : os.length = 59 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 59, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25Fresh4]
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.u25State4]
  by_cases h : i<5668
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-5668 < 59 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-5668) hj
    change Sat f (wantedMask (i-5668))
    rw [q]
    exact outGood f good _ hj
