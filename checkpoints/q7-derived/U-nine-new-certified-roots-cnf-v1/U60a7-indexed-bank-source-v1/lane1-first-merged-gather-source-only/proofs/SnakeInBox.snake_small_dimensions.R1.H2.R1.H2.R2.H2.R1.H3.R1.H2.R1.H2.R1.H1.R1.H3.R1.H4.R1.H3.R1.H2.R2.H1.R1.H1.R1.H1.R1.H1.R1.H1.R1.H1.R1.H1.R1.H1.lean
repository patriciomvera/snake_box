import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
def ws : List Nat := [0x2, 0x41801c00a003, 0xa802400a003, 0x12802400a003, 0x22802400a003, 0x41802c00a003, 0xa803400a003, 0x12803400a003, 0x22803400a003, 0x41804c00a003, 0x12805400a003, 0x22805400a003, 0x41808c00a003, 0x22809400a003, 0x41810c00a003, 0xb802400e003, 0x13802400e003, 0x23802400e003, 0x41802c00e003, 0xb803c00e003, 0x13803c00e003, 0x23803c00e003, 0x41804c00e003, 0x13805c00e003, 0x23805c00e003, 0x41808c00e003, 0x23809c00e003, 0x41810c00e003, 0xd8034016003, 0xd803c016003, 0x41804c016003, 0x15806c016003, 0x25806c016003, 0x41808c016003, 0x41810c016003, 0xd8054026003, 0xd805c026003, 0x19806c026003, 0x29806c026003, 0x41808c026003, 0x41810c026003, 0x49820c026003, 0x318094046003, 0x31809c046003, 0x3180ac046003, 0x3180cc046003, 0x41810c046003, 0x51820c046003, 0x318114086003, 0x31811c086003, 0x31812c086003, 0x31814c086003, 0x45821c106003, 0x49821c106003, 0x51821c106003, 0x61821c106003, 0x49822c106003, 0x51822c106003, 0x61822c106003, 0x51824c106003, 0x61824c106003, 0x61828c106003, 0xc8044012005, 0x148044012005, 0x248044012005, 0xe804401a005, 0x16804401a005, 0x26804401a005, 0xc8044012007, 0x148044012007, 0x248044012007, 0xf804401e007, 0x17804401e007, 0x27804401e007, 0x8801400600200088038018008, 0x48804401a009, 0x48804401e009, 0x148064022009, 0x248064022009, 0x488084022009, 0x2480a4022009, 0x4880c4022009, 0x488144022009, 0x488224022009, 0x8d016807401e00e006c02400a, 0x4d807403600b, 0x4d807c03600b, 0x4d80ec03600b, 0x4d816c03600b, 0x48804401e00d, 0x16807402200d, 0x26807402200d, 0x48808402200d, 0x2680b402200d, 0x4880c402200d, 0x48814402200d, 0x48823402200d, 0xe806c02a00d, 0x1e807403600d, 0x2e807403600d, 0x17807c02200f, 0x27807c02200f, 0x48808402200f, 0x2780bc02200f, 0x4880c402200f, 0x48814402200f, 0x48823c02200f, 0xf806c02e00f, 0x1f807c03600f, 0x2f807c03600f, 0x10, 0x108074032011, 0x10807c032011, 0x208084032011, 0x308084032011, 0x20808403a011, 0x30808403a011, 0x20808403e011, 0x30808403e011, 0x4880c4042011, 0x308104042011, 0x488144042011, 0x508244042011, 0x1880b4052011, 0x1880bc052011, 0x2080c4052011, 0x3880c4052011, 0x1880bc05a011, 0x2080c405a011, 0x3880c405a011, 0x3880c405e011, 0x388104062011, 0x488144062011, 0x588244062011, 0x288134092011, 0x28813c092011, 0x308144092011, 0x388144092011, 0x28813c09a011, 0x30814409a011, 0x38814409a011, 0x30814409e011, 0x38814409e011, 0x3881840a2011, 0x6882440a2011, 0x488234112011, 0x48823c112011, 0x508244112011, 0x588244112011, 0x688244112011, 0x48823c11a011, 0x50824411a011, 0x58824411a011, 0x68824411a011, 0x50824411e011, 0x58824411e011, 0x68824411e011, 0x588284122011, 0x688284122011, 0x6882c4122011, 0x4d8074036013, 0x4d807c036013, 0x4d80ec036013, 0x4d816c036013, 0x108074036015, 0x1e8074036015, 0x2e8074036015, 0x10807c036017, 0x1f807c036017, 0x2f807c036017, 0x1a, 0x4d807c03a01b, 0x1e808403a01b, 0x2e808403a01b, 0x4d80ec03a01b, 0x2e80f403a01b, 0x4d816c03a01b, 0x4e826c03a01b, 0x1f808403e01b, 0x2f808403e01b, 0x4d80ec03e01b, 0x2f80fc03e01b, 0x4d816c03e01b, 0x3d80ec05601b, 0x3d80ec06601b, 0x3d80f407601b, 0x3d80fc07601b, 0x4d816c07601b, 0x5d826c07601b, 0x3d816c09601b, 0x3d816c0a601b, 0x3d81740b601b, 0x3d817c0b601b, 0x4e826c11601b, 0x4f826c11601b, 0x5d826c11601b, 0x6d826c11601b, 0x4e826c12601b, 0x4f826c12601b, 0x5d826c12601b, 0x6d826c12601b, 0x4f827413601b, 0x5d827413601b, 0x6d827413601b, 0x5d827c13601b, 0x6d827c13601b, 0x6d82ec13601b, 0xb101c80d4066032018c084022, 0x7181940c6023, 0x71819c0c6023, 0x7181ac0c6023, 0x7181cc0c6023, 0x32818c08a025, 0x3481940c6025, 0x3681940c6025, 0x3a81940c6025, 0x33818c08e027, 0x34819c0c6027, 0x37819c0c6027, 0x3b819c0c6027, 0x3d81ac0c602b, 0x3d81cc0c6033, 0xbd01f80f807b03901a80b403a, 0x7d81ec0d603b, 0x7d81ec0e603b, 0x7d81f40f603b, 0x7d81fc0f603b, 0x3e81ec0ba03d, 0x3e81ec0da03d, 0x3e81ec0ea03d, 0x4081f40f603d, 0x3f81ec0be03f, 0x3f81ec0de03f, 0x3f81ec0ee03f, 0x4081fc0f603f, 0x7181940c6043, 0x71819c0c6043, 0x7181ac0c6043, 0x7181cc0c6043, 0x3481940c6045, 0x3681940c6045, 0x3a81940c6045, 0x34819c0c6047, 0x37819c0c6047, 0x3b819c0c6047, 0x3d81ac0c604b, 0x3d81cc0c6053, 0x7d81ec0d605b, 0x7d81ec0e605b, 0x7d81f40f605b, 0x7d81fc0f605b, 0x3e81ec0da05d, 0x3e81ec0ea05d, 0x4081f40f605d, 0x3f81ec0de05f, 0x3f81ec0ee05f, 0x4081fc0f605f, 0x62, 0x71819c0ca063, 0x3681a40ca063, 0x3a81a40ca063, 0x7181ac0ca063, 0x3a81b40ca063, 0x7181cc0ca063, 0x72838c0ca063, 0x3781a40ce063, 0x3b81a40ce063, 0x7181ac0ce063, 0x3b81bc0ce063, 0x7181cc0ce063, 0x73838c0ce063, 0x3d81b40d6063, 0x3d81bc0d6063, 0x7181cc0d6063, 0x75838c0d6063, 0x3d81d40e6063, 0x3d81dc0e6063, 0x72838c146063, 0x73838c146063, 0x75838c146063, 0x79838c146063, 0x72838c186063, 0x73838c186063, 0x75838c186063, 0x79838c186063, 0x7383941c6063, 0x7583941c6063, 0x7983941c6063, 0x75839c1c6063, 0x79839c1c6063, 0x7983ac1c6063, 0x7d81f40f606b, 0x7d81fc0f606b, 0x3e81ec0ea06d, 0x4081f40f606d, 0x3f81ec0ee06f, 0x4081fc0f606f, 0x7d81f40f6073, 0x7d81fc0f6073, 0x4081f40f6075, 0x4081fc0f6077, 0x7a, 0x7d81fc0fa07b, 0x7e83ec0fa07b, 0x7f83ec0fe07b, 0x82, 0xc103081440920450218108083, 0x4b822410e083, 0x53822410e083, 0x63822410e083, 0x4b823c10e083, 0x53823c10e083, 0x63823c10e083, 0x53825c10e083, 0x63825c10e083, 0x63829c10e083, 0x4d8234116083, 0x4d823c116083, 0x55826c116083, 0x65826c116083, 0x4d8254126083, 0x4d825c126083, 0x59826c126083, 0x69826c126083, 0x718294146083, 0x71829c146083, 0x7182ac146083, 0x7182cc146083, 0x718314186083, 0x71831c186083, 0x71832c186083, 0x71834c186083, 0x4c8244112087, 0x548244112087, 0x648244112087, 0x4f824411e087, 0x57824411e087, 0x67824411e087, 0xc803401600a00488238118088, 0x548264122089, 0x648264122089, 0x6482a4122089, 0xcd036817409e04e026c12408a, 0x56827412208d, 0x66827412208d, 0x6682b412208d, 0x4e826c12a08d, 0x5e827413608d, 0x6e827413608d, 0x57827c12208f, 0x67827c12208f, 0x6782bc12208f, 0x4f826c12e08f, 0x5f827c13608f, 0x6f827c13608f, 0x90, 0x508274132091, 0x50827c132091, 0x608284132091, 0x708284132091, 0x60828413a091, 0x70828413a091, 0x60828413e091, 0x70828413e091, 0x708304142091, 0x5882b4152091, 0x5882bc152091, 0x6082c4152091, 0x7882c4152091, 0x5882bc15a091, 0x6082c415a091, 0x7882c415a091, 0x7882c415e091, 0x788304162091, 0x688334192091, 0x68833c192091, 0x708344192091, 0x788344192091, 0x68833c19a091, 0x70834419a091, 0x78834419a091, 0x70834419e091, 0x78834419e091, 0x7883841a2091, 0x508274136095, 0x5e8274136095, 0x6e8274136095, 0x50827c136097, 0x5f827c136097, 0x6f827c136097, 0x9a, 0x5e828413a09b, 0x6e828413a09b, 0x6e82f413a09b, 0x5f828413e09b, 0x6f828413e09b, 0x6f82fc13e09b, 0x7d82ec15609b, 0x7d82ec16609b, 0x7d82f417609b, 0x7d82fc17609b, 0x7d836c19609b, 0x7d836c1a609b, 0x7d83741b609b, 0x7d837c1b609b, 0xf103c81d40e6072038c1840a2, 0xe2, 0x7683a41ca0e3, 0x7a83a41ca0e3, 0xfa]
def ts : List Step := [⟨0xe005,3,0x40988000⟩, ⟨0x16005,3,0x140988000⟩, ⟨0x26005,3,0x240988000⟩, ⟨0x46005,3,0x300988000⟩, ⟨0x86005,3,0x380988000⟩, ⟨0x16007,3,0x480988000⟩, ⟨0x26007,3,0x580988000⟩, ⟨0x46007,3,0x640988000⟩, ⟨0x86007,3,0x6c0988000⟩, ⟨0x2600b,3,0x780988000⟩, ⟨0x4600b,3,0x840988000⟩, ⟨0x8600b,3,0x880988000⟩, ⟨0x46013,3,0x9c0988000⟩, ⟨0x86013,3,0xa00988000⟩, ⟨0x86023,3,0xb80988000⟩, ⟨0x126013,3,0xa40988000⟩, ⟨0x146023,3,0xbc0988000⟩, ⟨0x54012005,2,0x10000⟩, ⟨0x94012005,2,0x18000⟩, ⟨0x114012005,2,0x20000⟩, ⟨0x5401a005,2,0x30000⟩, ⟨0x9401a005,2,0x38000⟩, ⟨0x11401a005,2,0x40000⟩, ⟨0x9402a005,2,0x50000⟩, ⟨0x11402a005,2,0x58000⟩, ⟨0x11404a005,2,0x68000⟩, ⟨0x5c012007,2,0x78000⟩, ⟨0x9c012007,2,0x80000⟩, ⟨0x11c012007,2,0x88000⟩, ⟨0x5c01e007,2,0x98000⟩, ⟨0x9c01e007,2,0xa0000⟩, ⟨0x11c01e007,2,0xa8000⟩, ⟨0x9c02e007,2,0xb8000⟩, ⟨0x11c02e007,2,0xc0000⟩, ⟨0x11c04e007,2,0xd0000⟩, ⟨0x64012007,2,0x22006e⟩, ⟨0xa4012007,2,0x22806e⟩, ⟨0x124012007,2,0x23006e⟩, ⟨0x64012005,2,0x1f006e⟩, ⟨0xa4012005,2,0x1f806e⟩, ⟨0x124012005,2,0x20006e⟩, ⟨0xa4032009,2,0x26806e⟩, ⟨0x124032009,2,0x27006e⟩, ⟨0x124052009,2,0x28006e⟩, ⟨0x112009,3,0x14c0b1806e⟩, ⟨0x1a00b,3,0x700550000⟩, ⟨0x1e00b,3,0x740550000⟩, ⟨0x5600b,3,0x7c0550000⟩, ⟨0x9600b,3,0x800550000⟩, ⟨0x7401a005,2,0x20806e⟩, ⟨0xb401a005,2,0x21006e⟩, ⟨0x13401a005,2,0x21806e⟩, ⟨0xb403a00d,2,0x2d006e⟩, ⟨0x13403a00d,2,0x2d806e⟩, ⟨0x13405a00d,2,0x2e806e⟩, ⟨0x11a00d,3,0x1800b1806e⟩, ⟨0x7c01e007,2,0x23806e⟩, ⟨0xbc01e007,2,0x24006e⟩, ⟨0x13c01e007,2,0x24806e⟩, ⟨0xbc03e00f,2,0x32006e⟩, ⟨0x13c03e00f,2,0x32806e⟩, ⟨0x13c05e00f,2,0x33806e⟩, ⟨0x11e00f,3,0x1a80b1806e⟩, ⟨0x1e00d,3,0x1640b1806e⟩, ⟨0x1e009,3,0x1300b1806e⟩, ⟨0x4200f,3,0x1980b1806e⟩, ⟨0x6200f,3,0x1a00b1806e⟩, ⟨0xa200f,3,0x1a40b1806e⟩, ⟨0x1a009,3,0x12c0b1806e⟩, ⟨0x4200d,3,0x1700b1806e⟩, ⟨0x6200d,3,0x1780b1806e⟩, ⟨0xa200d,3,0x17c0b1806e⟩, ⟨0x42009,3,0x13c0b1806e⟩, ⟨0x62009,3,0x1440b1806e⟩, ⟨0xa2009,3,0x1480b1806e⟩, ⟨0x62021,3,0x1dc0b1806e⟩, ⟨0xa2021,3,0x1e40b1806e⟩, ⟨0xa2031,3,0x2100b1806e⟩, ⟨0x4400a00300100038018008,2,0x25006e⟩, ⟨0x142021,3,0x1e80b1806e⟩, ⟨0x162031,3,0x2140b1806e⟩, ⟨0x1a2051,3,0x2400b1806e⟩, ⟨0x2a013,3,0x8c0550000⟩, ⟨0x2e013,3,0x900550000⟩, ⟨0x66013,3,0x940550000⟩, ⟨0xa6013,3,0x980550000⟩, ⟨0x3e01d,3,0x2ac0c300aa⟩, ⟨0x3a013,3,0x2800c300aa⟩, ⟨0x3a00b,3,0x1540c300aa⟩, ⟨0x7601d,3,0x2b80c300aa⟩, ⟨0xb601d,3,0x2c00c300aa⟩, ⟨0x3e013,3,0x2840c300aa⟩, ⟨0x3e00b,3,0x1580c300aa⟩, ⟨0x7601f,3,0x2d00c300aa⟩, ⟨0xb601f,3,0x2d80c300aa⟩, ⟨0x76013,3,0x2880c300aa⟩, ⟨0xb6013,3,0x28c0c300aa⟩, ⟨0x7600b,3,0x15c0c300aa⟩, ⟨0xb600b,3,0x1600c300aa⟩, ⟨0xb603b,3,0x2ec0c300aa⟩, ⟨0x4680b403a00f007002400a,2,0x2a00aa⟩, ⟨0x13a01d,3,0x2c40c300aa⟩, ⟨0x17603b,3,0x2f00c300aa⟩, ⟨0x8403a015,2,0x5200aa⟩, ⟨0xf404201d,2,0x5600aa⟩, ⟨0x17404201d,2,0x5680aa⟩, ⟨0x7402a00d,2,0x3080aa⟩, ⟨0xf403a015,2,0x5280aa⟩, ⟨0x17403a015,2,0x5300aa⟩, ⟨0xf403a00d,2,0x3100aa⟩, ⟨0x17403a00d,2,0x3180aa⟩, ⟨0x17407a01d,2,0x5780aa⟩, ⟨0x8403e017,2,0x5380aa⟩, ⟨0xfc04201f,2,0x5900aa⟩, ⟨0x17c04201f,2,0x5980aa⟩, ⟨0x7c02e00f,2,0x3580aa⟩, ⟨0xfc03e017,2,0x5400aa⟩, ⟨0x17c03e017,2,0x5480aa⟩, ⟨0xfc03e00f,2,0x3600aa⟩, ⟨0x17c03e00f,2,0x3680aa⟩, ⟨0x17c07e01f,2,0x5a80aa⟩, ⟨0x8403e019,2,0x38006e⟩, ⟨0x10404201f,2,0x3a806e⟩, ⟨0x18404201f,2,0x3b006e⟩, ⟨0x8403a019,2,0x37806e⟩, ⟨0x10404201d,2,0x39806e⟩, ⟨0x18404201d,2,0x3a006e⟩, ⟨0x104042019,2,0x38806e⟩, ⟨0x184042019,2,0x39006e⟩, ⟨0x184082021,2,0x3c006e⟩, ⟨0x4a023,3,0xa80808000⟩, ⟨0x4e023,3,0xac0808000⟩, ⟨0x56023,3,0xb00808000⟩, ⟨0x66023,3,0xb40808000⟩, ⟨0xc405e02d,2,0x3f806e⟩, ⟨0xc405e029,2,0x3e006e⟩, ⟨0x1c406202f,2,0x41006e⟩, ⟨0xc405a029,2,0x3d806e⟩, ⟨0x10406202d,2,0x40006e⟩, ⟨0x1c406202d,2,0x40806e⟩, ⟨0x104062029,2,0x3e806e⟩, ⟨0x1c4062029,2,0x3f006e⟩, ⟨0x1c4082031,2,0x41806e⟩, ⟨0x7a03b,3,0x2e409680aa⟩, ⟨0x7e03b,3,0x2e809680aa⟩, ⟨0x76033,3,0x2e009680aa⟩, ⟨0x7602b,3,0x2dc09680aa⟩, ⟨0x8a043,3,0xc00808000⟩, ⟨0x8e043,3,0xc40808000⟩, ⟨0x96043,3,0xc80808000⟩, ⟨0xa6043,3,0xcc0808000⟩, ⟨0x14409e04d,2,0x45006e⟩, ⟨0x14409e049,2,0x43806e⟩, ⟨0x1840a204f,2,0x46806e⟩, ⟨0x1c40a204f,2,0x47006e⟩, ⟨0x14409a049,2,0x43006e⟩, ⟨0x1840a204d,2,0x45806e⟩, ⟨0x1c40a204d,2,0x46006e⟩, ⟨0x1840a2049,2,0x44006e⟩, ⟨0x1c40a2049,2,0x44806e⟩, ⟨0x1c40c2051,2,0x47806e⟩, ⟨0xba05b,3,0x2fc09680aa⟩, ⟨0xbe05b,3,0x30009680aa⟩, ⟨0xb6053,3,0x2f809680aa⟩, ⟨0xb604b,3,0x2f409680aa⟩, ⟨0xce065,3,0x4080cb0101⟩, ⟨0xd6065,3,0x4140cb0101⟩, ⟨0xe6065,3,0x41c0cb0101⟩, ⟨0xca043,3,0x3ac0cb0101⟩, ⟨0xca023,3,0x3400cb0101⟩, ⟨0xd6067,3,0x42c0cb0101⟩, ⟨0xe6067,3,0x4340cb0101⟩, ⟨0xce043,3,0x3b00cb0101⟩, ⟨0xce023,3,0x3440cb0101⟩, ⟨0xe606b,3,0x4440cb0101⟩, ⟨0xd6043,3,0x3b40cb0101⟩, ⟨0xd6023,3,0x3480cb0101⟩, ⟨0xe6043,3,0x3b80cb0101⟩, ⟨0xe6023,3,0x34c0cb0101⟩, ⟨0x5880e406a0330190084022,2,0x678101⟩, ⟨0x1ca065,3,0x4200cb0101⟩, ⟨0x1ce067,3,0x4380cb0101⟩, ⟨0x1d606b,3,0x4480cb0101⟩, ⟨0x1b40d2065,2,0x818101⟩, ⟨0x1d40d2065,2,0x820101⟩, ⟨0x1a40ca045,2,0x778101⟩, ⟨0x1a40ca025,2,0x6a8101⟩, ⟨0x1d40da065,2,0x830101⟩, ⟨0x1b40ca045,2,0x780101⟩, ⟨0x1b40ca025,2,0x6b0101⟩, ⟨0x1d40ca045,2,0x788101⟩, ⟨0x1d40ca025,2,0x6b8101⟩, ⟨0x19408a025,2,0x6a0101⟩, ⟨0x1bc0d2067,2,0x848101⟩, ⟨0x1dc0d2067,2,0x850101⟩, ⟨0x1a40ce047,2,0x790101⟩, ⟨0x1a40ce027,2,0x6c8101⟩, ⟨0x1dc0de067,2,0x860101⟩, ⟨0x1bc0ce047,2,0x798101⟩, ⟨0x1bc0ce027,2,0x6d0101⟩, ⟨0x1dc0ce047,2,0x7a0101⟩, ⟨0x1dc0ce027,2,0x6d8101⟩, ⟨0x19c08e027,2,0x6c0101⟩, ⟨0xda06b,3,0x43c0968101⟩, ⟨0xde06b,3,0x4400968101⟩, ⟨0xd604b,3,0x3d40968101⟩, ⟨0xd602b,3,0x3700968101⟩, ⟨0xea073,3,0x44c0968101⟩, ⟨0xee073,3,0x4500968101⟩, ⟨0xe6053,3,0x3d80968101⟩, ⟨0xe6033,3,0x3740968101⟩, ⟨0xfe07d,3,0x4b80cc812d⟩, ⟨0xfa073,3,0x4a40cc812d⟩, ⟨0xfa06b,3,0x48c0cc812d⟩, ⟨0xfa05b,3,0x3e40cc812d⟩, ⟨0xfa03b,3,0x3840cc812d⟩, ⟨0xfe073,3,0x4a80cc812d⟩, ⟨0xfe06b,3,0x4900cc812d⟩, ⟨0xfe05b,3,0x3e80cc812d⟩, ⟨0xfe03b,3,0x3880cc812d⟩, ⟨0xe605b,3,0x3e00cc812d⟩, ⟨0xe603b,3,0x3800cc812d⟩, ⟨0xd605b,3,0x3dc0cc812d⟩, ⟨0xd603b,3,0x37c0cc812d⟩, ⟨0x5e80fc07c03901a80b403a,2,0x6f012d⟩, ⟨0x1fa07d,3,0x4bc0cc812d⟩, ⟨0x1fe07f,3,0x4c00cc812d⟩, ⟨0x2040fa075,2,0x95812d⟩, ⟨0x2040fa06d,2,0x93012d⟩, ⟨0x2040fa05d,2,0x7e812d⟩, ⟨0x2040fa03d,2,0x73012d⟩, ⟨0x1f40ea06d,2,0x92812d⟩, ⟨0x1f40ea05d,2,0x7e012d⟩, ⟨0x1f40ea03d,2,0x72812d⟩, ⟨0x1f40da05d,2,0x7d812d⟩, ⟨0x1f40da03d,2,0x72012d⟩, ⟨0x1f40ba03d,2,0x71812d⟩, ⟨0x2040fe077,2,0x96012d⟩, ⟨0x2040fe06f,2,0x94012d⟩, ⟨0x2040fe05f,2,0x80012d⟩, ⟨0x2040fe03f,2,0x75012d⟩, ⟨0x1fc0ee06f,2,0x93812d⟩, ⟨0x1fc0ee05f,2,0x7f812d⟩, ⟨0x1fc0ee03f,2,0x74812d⟩, ⟨0x1fc0de05f,2,0x7f012d⟩, ⟨0x1fc0de03f,2,0x74012d⟩, ⟨0x1fc0be03f,2,0x73812d⟩, ⟨0x116087,3,0xd00988000⟩, ⟨0x126087,3,0xd40988000⟩, ⟨0x146087,3,0xd80988000⟩, ⟨0x186087,3,0xdc0988000⟩, ⟨0x12608b,3,0xe00988000⟩, ⟨0x14608b,3,0xe40988000⟩, ⟨0x18608b,3,0xe80988000⟩, ⟨0x146093,3,0xec0988000⟩, ⟨0x186093,3,0xf00988000⟩, ⟨0x1860a3,3,0xf40988000⟩, ⟨0x6081840a2049022810c084,2,0x990131⟩, ⟨0x25c112087,2,0x998131⟩, ⟨0x29c112087,2,0x9a0131⟩, ⟨0x31c112087,2,0x9a8131⟩, ⟨0x25c11e087,2,0x9b0131⟩, ⟨0x29c11e087,2,0x9b8131⟩, ⟨0x31c11e087,2,0x9c0131⟩, ⟨0x29c12e087,2,0x9c8131⟩, ⟨0x31c12e087,2,0x9d0131⟩, ⟨0x31c14e087,2,0x9d8131⟩, ⟨0x264112087,2,0xa60163⟩, ⟨0x2a4112087,2,0xa68163⟩, ⟨0x324112087,2,0xa70163⟩, ⟨0x2a4132089,2,0xa98163⟩, ⟨0x324132089,2,0xaa0163⟩, ⟨0x324152089,2,0xaa8163⟩, ⟨0x11a08b,3,0x4f00c30131⟩, ⟨0x11e08b,3,0x4f40c30131⟩, ⟨0x15608b,3,0x4f80c30131⟩, ⟨0x19608b,3,0x4fc0c30131⟩, ⟨0x2b413a08d,2,0xab8163⟩, ⟨0x33413a08d,2,0xac0163⟩, ⟨0x33415a08d,2,0xac8163⟩, ⟨0x27c11e087,2,0xa78163⟩, ⟨0x2bc11e087,2,0xa80163⟩, ⟨0x33c11e087,2,0xa88163⟩, ⟨0x2bc13e08f,2,0xae8163⟩, ⟨0x33c13e08f,2,0xaf0163⟩, ⟨0x33c15e08f,2,0xaf8163⟩, ⟨0x11e08d,3,0x2580b1806e⟩, ⟨0x11e089,3,0x2480b1806e⟩, ⟨0x14208f,3,0x2680b1806e⟩, ⟨0x16208f,3,0x26c0b1806e⟩, ⟨0x1a208f,3,0x2700b1806e⟩, ⟨0x11a089,3,0x2440b1806e⟩, ⟨0x14208d,3,0x25c0b1806e⟩, ⟨0x16208d,3,0x2600b1806e⟩, ⟨0x1a208d,3,0x2640b1806e⟩, ⟨0x142089,3,0x24c0b1806e⟩, ⟨0x162089,3,0x2500b1806e⟩, ⟨0x1a2089,3,0x2540b1806e⟩, ⟨0x1620a1,3,0x2740b1806e⟩, ⟨0x1a20a1,3,0x2780b1806e⟩, ⟨0x1a20b1,3,0x27c0b1806e⟩, ⟨0x6401a00b00500238118088,2,0xa90163⟩, ⟨0x12a093,3,0x5000c30131⟩, ⟨0x12e093,3,0x5040c30131⟩, ⟨0x166093,3,0x5080c30131⟩, ⟨0x1a6093,3,0x50c0c30131⟩, ⟨0x13e09d,3,0x3240c300aa⟩, ⟨0x13a093,3,0x3140c300aa⟩, ⟨0x13a08b,3,0x3040c300aa⟩, ⟨0x17609d,3,0x3280c300aa⟩, ⟨0x1b609d,3,0x32c0c300aa⟩, ⟨0x13e093,3,0x3180c300aa⟩, ⟨0x13e08b,3,0x3080c300aa⟩, ⟨0x17609f,3,0x3300c300aa⟩, ⟨0x1b609f,3,0x3340c300aa⟩, ⟨0x176093,3,0x31c0c300aa⟩, ⟨0x1b6093,3,0x3200c300aa⟩, ⟨0x17608b,3,0x30c0c300aa⟩, ⟨0x1b608b,3,0x3100c300aa⟩, ⟨0x1b60bb,3,0x3380c300aa⟩, ⟨0x6681b40ba04f027012408a,2,0xab0186⟩, ⟨0x28413a095,2,0xc00186⟩, ⟨0x2f414209d,2,0xc38186⟩, ⟨0x37414209d,2,0xc40186⟩, ⟨0x27412a08d,2,0xad0186⟩, ⟨0x2f413a095,2,0xc08186⟩, ⟨0x37413a095,2,0xc10186⟩, ⟨0x2f413a08d,2,0xad8186⟩, ⟨0x37413a08d,2,0xae0186⟩, ⟨0x37417a09d,2,0xc48186⟩, ⟨0x28413e097,2,0xc18186⟩, ⟨0x2fc14209f,2,0xc50186⟩, ⟨0x37c14209f,2,0xc58186⟩, ⟨0x27c12e08f,2,0xb00186⟩, ⟨0x2fc13e097,2,0xc20186⟩, ⟨0x37c13e097,2,0xc28186⟩, ⟨0x2fc13e08f,2,0xb08186⟩, ⟨0x37c13e08f,2,0xb10186⟩, ⟨0x37c17e09f,2,0xc60186⟩, ⟨0x28413e099,2,0xb28163⟩, ⟨0x30414209f,2,0xb50163⟩, ⟨0x38414209f,2,0xb58163⟩, ⟨0x28413a099,2,0xb20163⟩, ⟨0x30414209d,2,0xb40163⟩, ⟨0x38414209d,2,0xb48163⟩, ⟨0x304142099,2,0xb30163⟩, ⟨0x384142099,2,0xb38163⟩, ⟨0x3841820a1,2,0xb60163⟩, ⟨0x14a0a3,3,0x5100cb0131⟩, ⟨0x14e0a3,3,0x5140cb0131⟩, ⟨0x1560a3,3,0x5180cb0131⟩, ⟨0x1660a3,3,0x51c0cb0131⟩, ⟨0x2c415e0ad,2,0xb88163⟩, ⟨0x2c415e0a9,2,0xb70163⟩, ⟨0x3c41620af,2,0xba0163⟩, ⟨0x2c415a0a9,2,0xb68163⟩, ⟨0x3041620ad,2,0xb90163⟩, ⟨0x3c41620ad,2,0xb98163⟩, ⟨0x3041620a9,2,0xb78163⟩, ⟨0x3c41620a9,2,0xb80163⟩, ⟨0x3c41820b1,2,0xba8163⟩, ⟨0x17a0bb,3,0x63c0cc8186⟩, ⟨0x17e0bb,3,0x6400cc8186⟩, ⟨0x1760b3,3,0x6380cc8186⟩, ⟨0x1760ab,3,0x6340cc8186⟩, ⟨0x18a0c3,3,0x5200cb0131⟩, ⟨0x18e0c3,3,0x5240cb0131⟩, ⟨0x1960c3,3,0x5280cb0131⟩, ⟨0x1a60c3,3,0x52c0cb0131⟩, ⟨0x34419e0cd,2,0xbd0163⟩, ⟨0x34419e0c9,2,0xbb8163⟩, ⟨0x3841a20cf,2,0xbe8163⟩, ⟨0x3c41a20cf,2,0xbf0163⟩, ⟨0x34419a0c9,2,0xbb0163⟩, ⟨0x3841a20cd,2,0xbd8163⟩, ⟨0x3c41a20cd,2,0xbe0163⟩, ⟨0x3841a20c9,2,0xbc0163⟩, ⟨0x3c41a20c9,2,0xbc8163⟩, ⟨0x3c41c20d1,2,0xbf8163⟩, ⟨0x1ba0db,3,0x64c0cc8186⟩, ⟨0x1be0db,3,0x6500cc8186⟩, ⟨0x1b60d3,3,0x6480cc8186⟩, ⟨0x1b60cb,3,0x6440cc8186⟩, ⟨0x1ce0e5,3,0x4740cb0101⟩, ⟨0x1d60e5,3,0x4780cb0101⟩, ⟨0x1e60e5,3,0x47c0cb0101⟩, ⟨0x1ca0c3,3,0x4640cb0101⟩, ⟨0x1ca0a3,3,0x4540cb0101⟩, ⟨0x1d60e7,3,0x4800cb0101⟩, ⟨0x1e60e7,3,0x4840cb0101⟩, ⟨0x1ce0c3,3,0x4680cb0101⟩, ⟨0x1ce0a3,3,0x4580cb0101⟩, ⟨0x1e60eb,3,0x4880cb0101⟩, ⟨0x1d60c3,3,0x46c0cb0101⟩, ⟨0x1d60a3,3,0x45c0cb0101⟩, ⟨0x1e60c3,3,0x4700cb0101⟩, ⟨0x1e60a3,3,0x4600cb0101⟩, ⟨0x7881e40ea07303901840a2,2,0xca8196⟩, ⟨0x3b41d20e5,2,0xcb8196⟩, ⟨0x3d41d20e5,2,0xcc0196⟩]
def os : List (Nat × Nat) := [(410,0xe005), (411,0x16005), (412,0x26005), (413,0x46005), (414,0x86005), (415,0x16007), (416,0x26007), (417,0x46007), (418,0x86007), (419,0x2600b), (420,0x4600b), (421,0x8600b), (422,0x46013), (423,0x86013), (424,0x86023), (425,0x126013), (426,0x146023), (427,0x54012005), (428,0x94012005), (429,0x114012005), (430,0x5401a005), (431,0x9401a005), (432,0x11401a005), (433,0x9402a005), (434,0x11402a005), (435,0x11404a005), (436,0x5c012007), (437,0x9c012007), (438,0x11c012007), (439,0x5c01e007), (440,0x9c01e007), (441,0x11c01e007), (442,0x9c02e007), (443,0x11c02e007), (444,0x11c04e007), (445,0x64012007), (446,0xa4012007), (447,0x124012007), (448,0x64012005), (449,0xa4012005), (450,0x124012005), (451,0xa4032009), (452,0x124032009), (453,0x124052009), (454,0x112009), (455,0x1a00b), (456,0x1e00b), (457,0x5600b), (458,0x9600b), (459,0x7401a005), (460,0xb401a005), (461,0x13401a005), (462,0xb403a00d), (463,0x13403a00d), (464,0x13405a00d), (465,0x11a00d), (466,0x7c01e007), (467,0xbc01e007), (468,0x13c01e007), (469,0xbc03e00f), (470,0x13c03e00f), (471,0x13c05e00f), (472,0x11e00f), (473,0x1e00d), (474,0x1e009), (475,0x4200f), (476,0x6200f), (477,0xa200f), (478,0x1a009), (479,0x4200d), (480,0x6200d), (481,0xa200d), (482,0x42009), (483,0x62009), (484,0xa2009), (485,0x62021), (486,0xa2021), (487,0xa2031), (488,0x4400a00300100038018008), (489,0x142021), (490,0x162031), (491,0x1a2051), (492,0x2a013), (493,0x2e013), (494,0x66013), (495,0xa6013), (496,0x3e01d), (497,0x3a013), (498,0x3a00b), (499,0x7601d), (500,0xb601d), (501,0x3e013), (502,0x3e00b), (503,0x7601f), (504,0xb601f), (505,0x76013), (506,0xb6013), (507,0x7600b), (508,0xb600b), (509,0xb603b), (510,0x4680b403a00f007002400a), (511,0x13a01d), (512,0x17603b), (513,0x8403a015), (514,0xf404201d), (515,0x17404201d), (516,0x7402a00d), (517,0xf403a015), (518,0x17403a015), (519,0xf403a00d), (520,0x17403a00d), (521,0x17407a01d), (522,0x8403e017), (523,0xfc04201f), (524,0x17c04201f), (525,0x7c02e00f), (526,0xfc03e017), (527,0x17c03e017), (528,0xfc03e00f), (529,0x17c03e00f), (530,0x17c07e01f), (531,0x8403e019), (532,0x10404201f), (533,0x18404201f), (534,0x8403a019), (535,0x10404201d), (536,0x18404201d), (537,0x104042019), (538,0x184042019), (539,0x184082021), (540,0x4a023), (541,0x4e023), (542,0x56023), (543,0x66023), (544,0xc405e02d), (545,0xc405e029), (546,0x1c406202f), (547,0xc405a029), (548,0x10406202d), (549,0x1c406202d), (550,0x104062029), (551,0x1c4062029), (552,0x1c4082031), (553,0x7a03b), (554,0x7e03b), (555,0x76033), (556,0x7602b), (557,0x8a043), (558,0x8e043), (559,0x96043), (560,0xa6043), (561,0x14409e04d), (562,0x14409e049), (563,0x1840a204f), (564,0x1c40a204f), (565,0x14409a049), (566,0x1840a204d), (567,0x1c40a204d), (568,0x1840a2049), (569,0x1c40a2049), (570,0x1c40c2051), (571,0xba05b), (572,0xbe05b), (573,0xb6053), (574,0xb604b), (575,0xce065), (576,0xd6065), (577,0xe6065), (578,0xca043), (579,0xca023), (580,0xd6067), (581,0xe6067), (582,0xce043), (583,0xce023), (584,0xe606b), (585,0xd6043), (586,0xd6023), (587,0xe6043), (588,0xe6023), (589,0x5880e406a0330190084022), (590,0x1ca065), (591,0x1ce067), (592,0x1d606b), (593,0x1b40d2065), (594,0x1d40d2065), (595,0x1a40ca045), (596,0x1a40ca025), (597,0x1d40da065), (598,0x1b40ca045), (599,0x1b40ca025), (600,0x1d40ca045), (601,0x1d40ca025), (602,0x19408a025), (603,0x1bc0d2067), (604,0x1dc0d2067), (605,0x1a40ce047), (606,0x1a40ce027), (607,0x1dc0de067), (608,0x1bc0ce047), (609,0x1bc0ce027), (610,0x1dc0ce047), (611,0x1dc0ce027), (612,0x19c08e027), (613,0xda06b), (614,0xde06b), (615,0xd604b), (616,0xd602b), (617,0xea073), (618,0xee073), (619,0xe6053), (620,0xe6033), (621,0xfe07d), (622,0xfa073), (623,0xfa06b), (624,0xfa05b), (625,0xfa03b), (626,0xfe073), (627,0xfe06b), (628,0xfe05b), (629,0xfe03b), (630,0xe605b), (631,0xe603b), (632,0xd605b), (633,0xd603b), (634,0x5e80fc07c03901a80b403a), (635,0x1fa07d), (636,0x1fe07f), (637,0x2040fa075), (638,0x2040fa06d), (639,0x2040fa05d), (640,0x2040fa03d), (641,0x1f40ea06d), (642,0x1f40ea05d), (643,0x1f40ea03d), (644,0x1f40da05d), (645,0x1f40da03d), (646,0x1f40ba03d), (647,0x2040fe077), (648,0x2040fe06f), (649,0x2040fe05f), (650,0x2040fe03f), (651,0x1fc0ee06f), (652,0x1fc0ee05f), (653,0x1fc0ee03f), (654,0x1fc0de05f), (655,0x1fc0de03f), (656,0x1fc0be03f), (657,0x116087), (658,0x126087), (659,0x146087), (660,0x186087), (661,0x12608b), (662,0x14608b), (663,0x18608b), (664,0x146093), (665,0x186093), (666,0x1860a3), (667,0x6081840a2049022810c084), (668,0x25c112087), (669,0x29c112087), (670,0x31c112087), (671,0x25c11e087), (672,0x29c11e087), (673,0x31c11e087), (674,0x29c12e087), (675,0x31c12e087), (676,0x31c14e087), (677,0x264112087), (678,0x2a4112087), (679,0x324112087), (680,0x2a4132089), (681,0x324132089), (682,0x324152089), (683,0x11a08b), (684,0x11e08b), (685,0x15608b), (686,0x19608b), (687,0x2b413a08d), (688,0x33413a08d), (689,0x33415a08d), (690,0x27c11e087), (691,0x2bc11e087), (692,0x33c11e087), (693,0x2bc13e08f), (694,0x33c13e08f), (695,0x33c15e08f), (696,0x11e08d), (697,0x11e089), (698,0x14208f), (699,0x16208f), (700,0x1a208f), (701,0x11a089), (702,0x14208d), (703,0x16208d), (704,0x1a208d), (705,0x142089), (706,0x162089), (707,0x1a2089), (708,0x1620a1), (709,0x1a20a1), (710,0x1a20b1), (711,0x6401a00b00500238118088), (712,0x12a093), (713,0x12e093), (714,0x166093), (715,0x1a6093), (716,0x13e09d), (717,0x13a093), (718,0x13a08b), (719,0x17609d), (720,0x1b609d), (721,0x13e093), (722,0x13e08b), (723,0x17609f), (724,0x1b609f), (725,0x176093), (726,0x1b6093), (727,0x17608b), (728,0x1b608b), (729,0x1b60bb), (730,0x6681b40ba04f027012408a), (731,0x28413a095), (732,0x2f414209d), (733,0x37414209d), (734,0x27412a08d), (735,0x2f413a095), (736,0x37413a095), (737,0x2f413a08d), (738,0x37413a08d), (739,0x37417a09d), (740,0x28413e097), (741,0x2fc14209f), (742,0x37c14209f), (743,0x27c12e08f), (744,0x2fc13e097), (745,0x37c13e097), (746,0x2fc13e08f), (747,0x37c13e08f), (748,0x37c17e09f), (749,0x28413e099), (750,0x30414209f), (751,0x38414209f), (752,0x28413a099), (753,0x30414209d), (754,0x38414209d), (755,0x304142099), (756,0x384142099), (757,0x3841820a1), (758,0x14a0a3), (759,0x14e0a3), (760,0x1560a3), (761,0x1660a3), (762,0x2c415e0ad), (763,0x2c415e0a9), (764,0x3c41620af), (765,0x2c415a0a9), (766,0x3041620ad), (767,0x3c41620ad), (768,0x3041620a9), (769,0x3c41620a9), (770,0x3c41820b1), (771,0x17a0bb), (772,0x17e0bb), (773,0x1760b3), (774,0x1760ab), (775,0x18a0c3), (776,0x18e0c3), (777,0x1960c3), (778,0x1a60c3), (779,0x34419e0cd), (780,0x34419e0c9), (781,0x3841a20cf), (782,0x3c41a20cf), (783,0x34419a0c9), (784,0x3841a20cd), (785,0x3c41a20cd), (786,0x3841a20c9), (787,0x3c41a20c9), (788,0x3c41c20d1), (789,0x1ba0db), (790,0x1be0db), (791,0x1b60d3), (792,0x1b60cb), (793,0x1ce0e5), (794,0x1d60e5), (795,0x1e60e5), (796,0x1ca0c3), (797,0x1ca0a3), (798,0x1d60e7), (799,0x1e60e7), (800,0x1ce0c3), (801,0x1ce0a3), (802,0x1e60eb), (803,0x1d60c3), (804,0x1d60a3), (805,0x1e60c3), (806,0x1e60a3), (807,0x7881e40ea07303901840a2), (808,0x3b41d20e5), (809,0x3d41d20e5)]
def seedMask (i : Nat) : Nat := val (ws[i]?.getD 0)
theorem wsLen : ws.length = 410 := by decide +kernel
def seedRef (i : Nat) : Nat := let page:=i/64; let w : Nat := if page<7 then (if page<3 then (if page<1 then 0x2d016408a044021810808204001e80f007603a01c80e006e03601980c806203001780b805a02c01580a80520280138090046022010808003e01e00e807003601a00c806002e01600a8050026012008804001a00c0058028012008003801800a0040018008002000 else (if page<2 then 0x9d04e427013709b04d426813309904c426012f09704b425812b09504a4228113089044422010f087043421810b07603ac1d40e9074039c1cc0e5072038c1c40cf06703341980c505b02d41680b305902c41600af057026410c085042020c10408102f01740b805b else 0x111888844222010f887843a21c10d886843221810b885842a212108884041e20e106883037a1bc0dd861c30c1850b285902c61620ad05642b01570ab05542a81530a905442a014f0a7053429814b0a505242901470a305142881430a1050428013f09f04f427813b)) else (if page<5 then (if page<4 then 0x29c94e0a5e52e2969480a3e51e28e9380906461230117c88043f21f106c83441920c0fcc7e43f11f80f947c83e31f10f5c7ac3d51ea0f446e231416b8b585aa2d415a8ad05662b21440a1c50c28514108d046223011788b845a22c11588a8452228113889844a224 else 0x30d9868c3261830b9858c2a6143099848c226103079838c1a5f12f817bcbdc5e42ee1744ba05b42d996a8b5259f2cf1600afe57e2bd95e8af25782bb95d8aea5742b995c8ae256e2b695b0ad656a2b495a0ace5662b29590ac65622b09580abe55e2ae9570ab653a) else (if page<6 then 0x3511a84d4069f34f1a74d3869b34d1a64d3069734b1a54d286933491a44d2068f3471a34d1868b3451a24d1068734319e4cf067733b19d4ce8665332198ccc46613301974c9864b325191cc6463131818bcc5c62d31498a0c4e6263129890c4662230f9878c3a61c else 0x10e284e426a130e647093841c1ce0c7053821c0ce047013801bfcdfc6fd37e1becda06cf3671ac4d606af))) else 0; (w >>> (13*(i%64))) &&& 8191
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg0 : ∀ k : Fin 64, 0 ≤ seedRef (0+k.val) ∧ seedRef (0+k.val) < 3390 ∧ seedMask (0+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (seedRef (0+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg64 : ∀ k : Fin 64, 0 ≤ seedRef (64+k.val) ∧ seedRef (64+k.val) < 3390 ∧ seedMask (64+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (seedRef (64+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg128 : ∀ k : Fin 64, 0 ≤ seedRef (128+k.val) ∧ seedRef (128+k.val) < 3390 ∧ seedMask (128+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (seedRef (128+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg192 : ∀ k : Fin 64, 0 ≤ seedRef (192+k.val) ∧ seedRef (192+k.val) < 3390 ∧ seedMask (192+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (seedRef (192+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg256 : ∀ k : Fin 64, 0 ≤ seedRef (256+k.val) ∧ seedRef (256+k.val) < 3390 ∧ seedMask (256+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (seedRef (256+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg320 : ∀ k : Fin 64, 0 ≤ seedRef (320+k.val) ∧ seedRef (320+k.val) < 3390 ∧ seedMask (320+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (seedRef (320+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Pg384 : ∀ k : Fin 26, 0 ≤ seedRef (384+k.val) ∧ seedRef (384+k.val) < 3390 ∧ seedMask (384+k.val) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (seedRef (384+k.val)-0) := by
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem origin0Eq (i : Nat) (hl : 0 ≤ i) (hi : i < 410) : 0 ≤ seedRef (i) ∧ seedRef (i) < 3390 ∧ seedMask (i) = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (seedRef (i)-0) := by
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
theorem origin0Lift (i : Nat) (hl : 0 ≤ i) (hi : i < 3390) : (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) i = (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) (i-0) := by
  simp only [Nat.sub_zero]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem seedGood (f : Nat → Bool) (h : ∀ j<3390, Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.u60Bank0) j)) : ∀ w ∈ ws, Sat f (val w) := by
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
theorem osLen : os.length = 400 := by decide +kernel
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1) i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg0 : ∀ k : Fin 64, wantedMask (0+k.val)=outMask (0+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg64 : ∀ k : Fin 64, wantedMask (64+k.val)=outMask (64+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg128 : ∀ k : Fin 64, wantedMask (128+k.val)=outMask (128+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg192 : ∀ k : Fin 64, wantedMask (192+k.val)=outMask (192+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg256 : ∀ k : Fin 64, wantedMask (256+k.val)=outMask (256+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg320 : ∀ k : Fin 64, wantedMask (320+k.val)=outMask (320+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outPg384 : ∀ k : Fin 16, wantedMask (384+k.val)=outMask (384+k.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25Fresh1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outEq (i : Nat) (hi : i<400) : wantedMask (i)=outMask (i) := by
  by_cases hh192 : i<192
  · by_cases hh64 : i<64
    · have h := outPg0 ⟨i-0,by omega⟩
      rw [show 0+(i-0)=i by omega] at h
      exact h
    · by_cases hh128 : i<128
      · have h := outPg64 ⟨i-64,by omega⟩
        rw [show 64+(i-64)=i by omega] at h
        exact h
      · have h := outPg128 ⟨i-128,by omega⟩
        rw [show 128+(i-128)=i by omega] at h
        exact h
  · by_cases hh320 : i<320
    · by_cases hh256 : i<256
      · have h := outPg192 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
      · have h := outPg256 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
    · by_cases hh384 : i<384
      · have h := outPg320 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
      · have h := outPg384 ⟨i-384,by omega⟩
        rw [show 384+(i-384)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem outGood (f : Nat → Bool) (h : ∀ o ∈ os, Sat f (val o.2)) (i : Nat) (hi : i<400) : Sat f (outMask i) := by
  have hb : i<os.length := by rw [osLen]; exact hi
  unfold outMask
  rw [List.getElem?_eq_getElem hb,Option.getD_some]
  exact h _ (List.getElem_mem hb)
end U25NextBalanced
open U25NextBalanced Q7Rup
set_option maxRecDepth 65536 in
set_option maxHeartbeats 900000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro f hf i hi
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.u25State1]
  by_cases h : i<3390
  · simp only [if_pos h]
    exact hf i h
  · simp only [if_neg h]
    have hj : i-3390 < 400 := by omega
    have good := check_sound ws ts os (seedGood f hf) checkOK
    have q := outEq (i-3390) hj
    change Sat f (wantedMask (i-3390))
    rw [q]
    exact outGood f good _ hj
