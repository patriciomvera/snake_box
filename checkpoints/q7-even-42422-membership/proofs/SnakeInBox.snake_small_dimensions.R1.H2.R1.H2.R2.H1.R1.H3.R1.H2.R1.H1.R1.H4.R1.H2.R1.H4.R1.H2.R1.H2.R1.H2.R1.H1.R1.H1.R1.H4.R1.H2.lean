import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
import Mathlib
namespace Q7.Orbit000356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 24 z).toNat +
  (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 24) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,mult] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;> rcases Bool.eq_false_or_eq_true (adjacent 24 z) with b|b <;> rcases Bool.eq_false_or_eq_true (adjacent 40 z) with c|c <;> rcases Bool.eq_false_or_eq_true (adjacent 48 z) with d|d <;>
      simp only [a,b,c,d,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) := ∀ z ∈ columns true, ¬bad w z = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,24,40,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) = 16 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0,24,40,48]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 24 (by decide)
  have h2 := bound 40 (by decide)
  have h3 := bound 48 (by decide)
  exact List.countP_eq_zero.mp (show (columns true).countP (bad w) = 0 by omega)
end Q7.Orbit000356
namespace Q7.Orbit000356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0,24,40,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit000356
namespace Cert000356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert000356
namespace Cert000356
open Q7.Orbit000356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,24,40,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  forced : ∀ x, x ∈ columns true → 2 ≤ mult x → ¬present f x
  filled : ∀ x, x ∈ columns true → mult x = 0 → present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem forcedC (x s : Nat) (h : x ∈ columns true ∧ 2 ≤ mult x ∧ s < 2) :
    Valid f (neg (slot x s)) := by
  apply negOk
  intro yes
  apply m.forced x h.1 h.2.1
  have := h.2.2
  rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl
  · exact Or.inl yes
  · exact Or.inr yes
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem filledC (x : Nat) (h : x ∈ columns true ∧ mult x = 0) :
    Valid f (both x) := by
  exact (m.filled x h.1 h.2).elim (fun a => left (posOk a)) (fun a => right (posOk a))
end Model
end Cert000356
namespace Q7.Orbit000356
open Cert000356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 24 40 48 = [0, 0, 0, 3, 5, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x hx h2 yes
    have bx := List.mem_range.mp (List.mem_filter.mp hx).1
    have mem := (h.present_iff bx).mp yes
    apply cut true x hx
    simp [bad,mem,h2]
  · intro x hx h0
    have bx := List.mem_range.mp (List.mem_filter.mp hx).1
    apply (h.present_iff bx).mpr
    apply Classical.byContradiction
    intro no
    apply cut true x hx
    simp [bad,no,h0]
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 24, 40, 48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit000356

open Q7.Orbit000356 Cert000356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s700175 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1126030764498567338) (lf 57349) (lf 57349)) (node (lf 10268876937) (lf 3277077) (lf 10268876937) (lf 10268876937)) (lf 132504104607889) (lf 131406606491791)) (node (node (lf 40133852274697) (lf 111225898279995991999184944) (lf 40133852274697) (lf 40133852274697)) (node (lf 15100780697) (lf 3195187) (lf 15100780697) (lf 15100780697)) (lf 101717107875993) (lf 7986667543)) (node (node (lf 81000834017446539126980612) (lf 140204713140411) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1035927981128999046) (lf 3473751) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 105015642808479) (lf 123709890928845)) (node (node (lf 1140973581) (lf 8658067521) (lf 1140973581) (lf 1140973581)) (node (lf 96768634470540) (lf 3195259) (lf 96768634470540) (lf 96768634470540)) (lf 57729259986953) (lf 1925349))) (node (node (node (lf 2483200005) (lf 68726792233005) (lf 2483200005) (lf 2483200005)) (node (lf 102265185861787) (lf 3244315) (lf 102265185861787) (lf 102265185861787)) (lf 3825639461) (lf 6510190665)) (node (node (lf 110511187370117) (lf 68727329169461) (lf 110511187370117) (lf 110511187370117)) (node (lf 24741763391493) (lf 3506491) (lf 24741763391493) (lf 24741763391493)) (lf 12819325083) (lf 48934106505241)) (node (node (lf 112711552835717) (lf 114852675792889672121417788) (lf 112711552835717) (lf 112711552835717)) (node (lf 101716168335525) (lf 3514795) (lf 101716168335525) (lf 101716168335525)) (lf 17248559289) (lf 69825498701911)) (node (node (lf 29139004497941) (lf 141303419248833) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318524477583) (lf 3441023) (lf 97318524477583) (lf 97318524477583)) (lf 58829979623499) (lf 16443547813))) (node (node (node (lf 4764803079) (lf 61030076637231) (lf 4764803079) (lf 4764803079)) (node (lf 990878240020267148) (lf 3178789) (lf 990878240020267148) (lf 990878240020267148)) (lf 3825655847) (lf 745559)) (node (node (lf 2885804043) (lf 13798732086115580952630) (lf 2885804043) (lf 2885804043)) (node (lf 125906229469349) (lf 3342661) (lf 125906229469349) (lf 125906229469349)) (lf 68723839311901) (lf 119311307448473)) (node (node (lf 43433863553039) (lf 69826975227999) (lf 43433863553039) (lf 43433863553039)) (node (lf 32438747488267) (lf 3391851) (lf 32438747488267) (lf 32438747488267)) (lf 117111478853765) (lf 140202833862871)) (node (node (lf 954862087519273109) (lf 3391749) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 62125695688745) (lf 1966192) (lf 62125695688745) (lf 62125695688745)) (lf 7315497029) (lf 1108016365720617126))) (node (node (node (lf 13356032135) (lf 140203773485263) (lf 13356032135) (lf 13356032135)) (node (lf 12819095703) (lf 3244331) (lf 12819095703) (lf 12819095703)) (lf 35737953558553) (lf 16443449557)) (node (node (lf 42332338626571) (lf 13872528069060857757752) (lf 42332338626571) (lf 42332338626571)) (node (lf 56627600613383) (lf 3178833) (lf 56627600613383) (lf 56627600613383)) (lf 34638576082975) (lf 53332555817037)) (node (node (lf 113811198713999) (lf 9445881521099197104318) (lf 113811198713999) (lf 113811198713999)) (node (lf 59926403964965) (lf 3309941) (lf 59926403964965) (lf 59926403964965)) (lf 12027736550504451858438) (lf 12987084341976450695256)) (node (node (lf 963870386017198214) (lf 3358987) (lf 963870386017198214) (lf 963870386017198214)) (lf 106114751783085) (lf 1695823) (lf 7047028777)))) (node (node (node (node (lf 1106053) (lf 68726792478797) (lf 1106053) (lf 1106053)) (node (lf 17044376608779) (lf 3227927) (lf 17044376608779) (lf 17044376608779)) (lf 8855301943827497287824) (lf 1071978770998050958)) (node (node (lf 79791760605864921497911300) (lf 140753663541424) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12953264273) (lf 3326259) (lf 12953264273) (lf 12953264273)) (lf 864792845495992472) (lf 16577667287)) (node (node (lf 112709673787531) (lf 2072701) (lf 112709673787531) (lf 112709673787531)) (node (lf 57727112241189) (lf 3391835) (lf 57727112241189) (lf 57727112241189)) (lf 7084410014100092207262) (lf 123709890863261)) (node (node (lf 9731956877) (lf 8657969217) (lf 9731956877) (lf 9731956877)) (node (lf 25841409253391) (lf 3309947) (lf 25841409253391) (lf 25841409253391)) (lf 5973286921) (lf 7315726437))) (node (node (node (lf 11074084997) (lf 1957999) (lf 11074084997) (lf 11074084997)) (node (lf 15944730714125) (lf 3375389) (lf 15944730714125) (lf 15944730714125)) (lf 7852171301) (lf 6510190609)) (node (node (lf 110512261177481) (lf 134705544077493) (lf 110512261177481) (lf 110512261177481)) (node (lf 55528088969221) (lf 3375425) (lf 55528088969221) (lf 55528088969221)) (lf 16845856923) (lf 5973385289)) (node (node (lf 7527046286980976582794) (lf 1153060609606975708) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 101716168319113) (lf 3228003) (lf 101716168319113) (lf 101716168319113)) (lf 55530505183301) (lf 69825498701855)) (node (node (lf 46732801155093) (lf 3162371) (lf 46732801155093) (lf 46732801155093)) (node (lf 7010555477762724118670) (lf 1179664) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 12175328519691929477130) (lf 7047274567))) (node (node (node (lf 2617434119) (lf 69826438094895) (lf 2617434119) (lf 2617434119)) (node (lf 52228882915351) (lf 3309861) (lf 52228882915351) (lf 52228882915351)) (lf 7986405399) (lf 1744981)) (node (node (lf 10403029131) (lf 139654554370230) (lf 10403029131) (lf 10403029131)) (node (lf 125905692565637) (lf 3260743) (lf 125905692565637) (lf 125905692565637)) (lf 68723570745373) (lf 6376104027)) (node (node (lf 43432789794823) (lf 115457138711704186634747998) (lf 43432789794823) (lf 43432789794823)) (node (lf 10994736874783114616842) (lf 3285391) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 125907840311429) (lf 140202833862815)) (node (node (lf 30238650343447) (lf 3482023) (lf 30238650343447) (lf 30238650343447)) (lf 35737416605737) (lf 7315496973) (lf 7047274569))) (node (node (node (lf 22541129293831) (lf 140203773452463) (lf 22541129293831) (lf 22541129293831)) (node (lf 10671595673) (lf 3391789) (lf 10671595673) (lf 10671595673)) (lf 3825655833) (lf 16443416773)) (node (node (lf 15944059559941) (lf 2056315) (lf 15944059559941) (lf 15944059559941)) (node (lf 56628540137479) (lf 3162451) (lf 56628540137479) (lf 56628540137479)) (lf 69823216672815) (lf 51133398229021)) (node (node (lf 96217938911367) (lf 8658083965) (lf 96217938911367) (lf 96217938911367)) (node (lf 90671650296583557193433100) (lf 3277175) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 113812943986823) (lf 15101321433)) (node (node (lf 48929945346069) (lf 3293453) (lf 48929945346069) (lf 48929945346069)) (lf 97318524493969) (lf 6375989263) (lf 8255283307)))) (node (node (node (node (lf 1089541) (lf 62129722662989) (lf 1089541) (lf 1089541)) (node (lf 50029725442059) (lf 3375385) (lf 50029725442059) (lf 50029725442059)) (lf 483383) (lf 7583948877)) (node (node (lf 110510650499207) (lf 8389566565) (lf 110510650499207) (lf 110510650499207)) (node (lf 864778000343957648) (lf 3522869) (lf 864778000343957648) (lf 864778000343957648)) (lf 4094124075) (lf 14967038103)) (node (node (lf 86321394720901) (lf 68727732019261) (lf 86321394720901) (lf 86321394720901)) (node (lf 57727112241161) (lf 3244383) (lf 57727112241161) (lf 57727112241161)) (lf 11806208975238779568176) (lf 139103053717661)) (node (node (lf 11879456911) (lf 141304359002337) (lf 11879456911) (lf 11879456911)) (node (lf 91276186993368266130636814) (lf 3416479) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 119310502109321) (lf 7852630117))) (node (node (node (lf 13221601413) (lf 69826572574823) (lf 13221601413) (lf 13221601413)) (node (lf 33537050976269) (lf 3490077) (lf 33537050976269) (lf 33537050976269)) (lf 12416622741) (lf 7583899665)) (node (node (lf 7379454313395251101828) (lf 134705476960436) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 55528894275589) (lf 3506497) (lf 55528894275589) (lf 55528894275589)) (lf 33539064438813) (lf 53332287234073)) (node (node (lf 17043571204107) (lf 2089087) (lf 17043571204107) (lf 17043571204107)) (node (lf 828755251310133384) (lf 3391845) (lf 828755251310133384) (lf 828755251310133384)) (lf 11953868503918762827780) (lf 69825364418639)) (node (node (lf 10182836931263069331460) (lf 3227907) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 8781505959783715618958) (lf 1376296) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 129206375243915) (lf 7986798631))) (node (node (node (lf 9597689991) (lf 132507192090831) (lf 9597689991) (lf 9597689991)) (node (lf 34636696838159) (lf 3309863) (lf 34636696838159) (lf 34636696838159)) (lf 12416639127) (lf 5973385237)) (node (node (lf 13624270987) (lf 7986913337) (lf 13624270987) (lf 13624270987)) (node (lf 1026919682362613892) (lf 3539273) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 35738356244511) (lf 6376087627)) (node (node (lf 87420906365067) (lf 115457138711701987074490430) (lf 87420906365067) (lf 87420906365067)) (node (lf 96218878664843) (lf 3441009) (lf 96218878664843) (lf 96218878664843)) (lf 1630279) (lf 140202699514015)) (node (node (lf 30238650327047) (lf 3383707) (lf 30238650327047) (lf 30238650327047)) (lf 62126769446957) (lf 112713566560397) (lf 62129454227529))) (node (node (node (lf 40134925950983) (lf 8855513644349823500462) (lf 40134925950983) (lf 40134925950983)) (node (lf 10671562897) (lf 3359023) (lf 10671562897) (lf 10671562897)) (lf 31339638497305) (lf 1761367)) (node (node (lf 42333143965709) (lf 68727732002907) (lf 42333143965709) (lf 42333143965709)) (node (lf 96218610196615) (lf 3293523) (lf 96218610196615) (lf 96218610196615)) (lf 140200686117051) (lf 53332555767837)) (node (node (lf 6420178585566483398790) (lf 8658083953) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 90673421238057828838834188) (lf 3408249) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 127008023109831) (lf 17248821469)) (node (node (lf 48929945329673) (lf 3408145) (lf 48929945329673) (lf 48929945329673)) (lf 106114751766697) (lf 131405532717255) (lf 8255266859)))) (node (node (node (node (lf 4630585349) (lf 62129722466349) (lf 4630585349) (lf 4630585349)) (node (lf 10404224882845128286218) (lf 3490073) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 1532087) (lf 5302198289)) (node (node (lf 84122371432581) (lf 7852564533) (lf 84122371432581) (lf 84122371432581)) (node (lf 1008911880251703440) (lf 3522871) (lf 1008911880251703440) (lf 1008911880251703440)) (lf 8254873643) (lf 1777753)) (node (node (lf 112710479126669) (lf 68726792364093) (lf 112710479126669) (lf 112710479126669)) (node (lf 89464347826477860678582308) (lf 3408225) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 11806492703664705568816) (lf 53332690034767)) (node (node (lf 11879456905) (lf 141304358772929) (lf 11879456905) (lf 11879456905)) (node (lf 91277957943850287122137102) (lf 3539325) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 118760746303624) (lf 7852564517))) (node (node (node (lf 7231862348606289805445) (lf 69826572574767) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10478164998020038606868) (lf 3440927) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 16443154581) (lf 12396716473472877395984)) (node (node (lf 1006739467) (lf 8523800631) (lf 1006739467) (lf 1006739467)) (node (lf 10773348927599370608644) (lf 3195205) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 35738221977629) (lf 123709622509721)) (node (node (lf 25839664226311) (lf 69827243728959) (lf 25839664226311) (lf 25839664226311)) (node (lf 32438747504683) (lf 3539301) (lf 32438747504683) (lf 32438747504683)) (lf 117111747322053) (lf 105785658228184424664186958)) (node (node (lf 117108525703317) (lf 3293443) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737416622125) (lf 1638472) (lf 35737416622125) (lf 35737416622125)) (lf 128656686538890) (lf 16040911047))) (node (node (node (lf 11208351879) (lf 132507192058031) (lf 11208351879) (lf 11208351879)) (node (lf 10551960965571011592206) (lf 3424553) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 12282290327) (lf 7852433429)) (node (node (lf 7453250302387237781643) (lf 7852597337) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 25841275035655) (lf 3293515) (lf 25841275035655) (lf 25841275035655)) (lf 69823350956087) (lf 6107521051)) (node (node (lf 96216999387271) (lf 141304358756543) (lf 96216999387271) (lf 96216999387271)) (node (lf 129204361715851) (lf 3539313) (lf 129204361715851) (lf 129204361715851)) (lf 56630151012359) (lf 6510338141)) (node (node (lf 10256777044239291965446) (lf 3178761) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 62125695639569) (lf 990904631520952460) (lf 57731139051561))) (node (node (node (lf 22541666164741) (lf 7584211049) (lf 22541666164741) (lf 22541666164741)) (node (lf 15100797073) (lf 3506479) (lf 15100797073) (lf 15100797073)) (lf 4362543145) (lf 6376054855)) (node (node (lf 42334217674757) (lf 69827243499579) (lf 42334217674757) (lf 42334217674757)) (node (lf 127005875364007) (lf 3490133) (lf 127005875364007) (lf 127005875364007)) (lf 140200686117039) (lf 51132995575837)) (node (node (lf 7600842271574514024582) (lf 70927023743041) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318390243469) (lf 3506553) (lf 97318390243469) (lf 97318390243469)) (lf 1035945575865442438) (lf 876645)) (node (node (lf 10330573028832560988180) (lf 3522833) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 132503030833297) (lf 131405532717199) (lf 16040943787))))) (node (node (node (node (node (lf 90117) (lf 68727060930667) (lf 90117) (lf 90117)) (node (lf 14564139161) (lf 3293461) (lf 14564139161) (lf 14564139161)) (lf 7084346957107568115856) (lf 1071978770998051014)) (node (node (lf 40134926016521) (lf 141303419363505) (lf 40134926016521) (lf 40134926016521)) (node (lf 12953297041) (lf 3227955) (lf 12953297041) (lf 12953297041)) (lf 106115288703145) (lf 103367511432038939215052822)) (node (node (lf 81000834017453136196747268) (lf 139654890217658) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1035927981531652230) (lf 3490135) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 140200551833775) (lf 139103322218709)) (node (node (lf 1140957193) (lf 70926889525313) (lf 1140957193) (lf 1140957193)) (node (lf 95119165653132) (lf 3219847) (lf 95119165653132) (lf 95119165653132)) (lf 4899512329) (lf 1925351))) (node (node (node (lf 78582687194285503361908741) (lf 110016824881924623630630988) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 102265051635850) (lf 3277083) (lf 102265051635850) (lf 102265051635850)) (lf 3825639445) (lf 7583932489)) (node (node (lf 110512261111941) (lf 13724936101521842143284) (lf 110512261111941) (lf 110512261111941)) (node (lf 55528357437477) (lf 3522875) (lf 55528357437477) (lf 55528357437477)) (lf 16845889723) (lf 5973401625)) (node (node (lf 112711552966797) (lf 114852675792886373586534460) (lf 112711552966797) (lf 112711552966797)) (node (lf 92919941079177) (lf 3539297) (lf 92919941079177) (lf 92919941079177)) (lf 17248559281) (lf 53332690001951)) (node (node (lf 46731190542357) (lf 1157564759124345024) (lf 46731190542357) (lf 46731190542357)) (node (lf 131403384971431) (lf 3473791) (lf 131403384971431) (lf 131403384971431)) (lf 50032947060747) (lf 15369543845))) (node (node (node (lf 1543626759) (lf 69826438291535) (lf 1543626759) (lf 1543626759)) (node (lf 1302559) (lf 3195173) (lf 1302559) (lf 1302559)) (lf 7986421815) (lf 185823505596500)) (node (node (lf 2885902347) (lf 140204310323415) (lf 2885902347) (lf 2885902347)) (node (lf 125905424130181) (lf 3162439) (lf 125905424130181) (lf 125905424130181)) (lf 33538661785629) (lf 123709622395033)) (node (node (lf 25840603750411) (lf 69826975227967) (lf 25840603750411) (lf 25840603750411)) (node (lf 58827831894059) (lf 3244397) (lf 58827831894059) (lf 58827831894059)) (lf 125907571875973) (lf 123710025162911)) (node (node (lf 954862087250813060) (lf 3416479) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 35737416622097) (lf 2064508) (lf 35737416622097) (lf 35737416622097)) (lf 5167947789) (lf 7584161895))) (node (node (node (lf 7305658333200028598407) (lf 140203773485231) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 14966579351) (lf 3260715) (lf 14966579351) (lf 14966579351)) (lf 4362543159) (lf 14564368533)) (node (node (lf 24740957888523) (lf 13872528069060857626680) (lf 24740957888523) (lf 24740957888523)) (node (lf 30239724199943) (lf 3211601) (lf 30239724199943) (lf 30239724199943)) (lf 69823216705583) (lf 68725987057755)) (node (node (lf 96217938911371) (lf 9445881518900173848766) (lf 96217938911371) (lf 96217938911371)) (node (lf 59927477723179) (lf 3342709) (lf 59927477723179) (lf 59927477723179)) (lf 12027736550504854511622) (lf 141302345490653)) (node (node (lf 1253401) (lf 3178765) (lf 1253401) (lf 1253401)) (lf 97318524526737) (lf 6375989319) (lf 108807456308923179341512744)))) (node (node (node (node (lf 1138821) (lf 68726792478765) (lf 1138821) (lf 1138821)) (node (lf 32437673631771) (lf 3277079) (lf 32437673631771) (lf 32437673631771)) (lf 8855301943827363070096) (lf 1071978770998018190)) (node (node (lf 79791760605869319544422404) (lf 140753663541424) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15100747921) (lf 3391797) (lf 15100747921) (lf 15100747921)) (lf 864792845495894168) (lf 14564384919)) (node (node (lf 95118293049483) (lf 68727732084845) (lf 95118293049483) (lf 95118293049483)) (node (lf 26940786663433) (lf 3539291) (lf 26940786663433) (lf 26940786663433)) (lf 9371810785588751548590) (lf 139103322218653)) (node (node (lf 97316511015053) (lf 8657838145) (lf 97316511015053) (lf 97316511015053)) (node (lf 61026049810471) (lf 3342715) (lf 61026049810471) (lf 61026049810471)) (lf 7047028745) (lf 7852597349))) (node (node (node (lf 13221568645) (lf 69826572574827) (lf 13221568645) (lf 13221568645)) (node (lf 33537051025429) (lf 3391773) (lf 33537051025429) (lf 33537051025429)) (lf 7852171285) (lf 7583932433)) (node (node (lf 110512261243017) (lf 138554908639444) (lf 110512261243017) (lf 110512261243017)) (node (lf 29140078338053) (lf 3408193) (lf 29140078338053) (lf 29140078338053)) (lf 35738222026797) (lf 48933972287513)) (node (node (lf 7527046286980775231620) (lf 140754468946140) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 6789194545579406164104) (lf 3260771) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 42336097181701) (lf 69825364451407)) (node (node (lf 29139004465157) (lf 3187075) (lf 29139004465157) (lf 29139004465157)) (node (lf 8781505959783715651750) (lf 1245208) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12175328519692063694858) (lf 7047274535))) (node (node (node (lf 4764917767) (lf 110621361578709332567834702) (lf 4764917767) (lf 4764917767)) (node (lf 34636696870927) (lf 3326245) (lf 34636696870927) (lf 34636696870927)) (lf 93696104730989123407757334) (lf 6241853525)) (node (node (lf 11476770955) (lf 135805122822326) (lf 11476770955) (lf 11476770955)) (node (lf 125906229436549) (lf 3293511) (lf 125906229436549) (lf 125906229436549)) (lf 95509714816837451367415836) (lf 6241869899)) (node (node (lf 43433863536647) (lf 115457138711704186634747966) (lf 43433863536647) (lf 43433863536647)) (node (lf 10994736881380184383498) (lf 3309935) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 954875284611965060) (lf 140202699579599)) (node (node (lf 47830836387863) (lf 3514795) (lf 47830836387863) (lf 47830836387863)) (lf 26941055115281) (lf 59928551661581) (lf 7047274537))) (node (node (node (lf 40133315338247) (lf 131407143362735) (lf 40133315338247) (lf 40133315338247)) (node (lf 10671595665) (lf 3440941) (lf 10671595665) (lf 10671595665)) (lf 35737953542185) (lf 14295802005)) (node (node (lf 24740152582149) (lf 69827377979499) (lf 24740152582149) (lf 24740152582149)) (node (lf 10847144912192706764806) (lf 3195219) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 69823216672799) (lf 68725718605853)) (node (node (lf 113810124955783) (lf 70927023841393) (lf 113810124955783) (lf 113810124955783)) (node (lf 90673421238059478307651620) (lf 3309943) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 127008023060679) (lf 17248821471)) (node (node (lf 31337759301641) (lf 3293455) (lf 31337759301641) (lf 31337759301641)) (lf 132503030849705) (lf 7449731087) (lf 7315742763)))) (node (node (node (node (lf 872488965) (lf 62129722662957) (lf 872488965) (lf 872488965)) (node (lf 50031738724379) (lf 3408153) (lf 50031738724379) (lf 50031738724379)) (lf 168229171806260) (lf 5302231057)) (node (node (lf 92919001325703) (lf 8389566549) (lf 92919001325703) (lf 92919001325703)) (node (lf 1008893188419813520) (lf 3359031) (lf 1008893188419813520) (lf 1008893188419813520)) (lf 4094124059) (lf 16577650887)) (node (node (lf 95117487743109) (lf 68727731888189) (lf 95117487743109) (lf 95117487743109)) (node (lf 57727112224777) (lf 3293535) (lf 57727112224777) (lf 57727112224777)) (lf 96718788228421268288241712) (lf 139103053652125)) (node (node (lf 9731940489) (lf 141304359002305) (lf 9731940489) (lf 9731940489)) (node (lf 91277957943850287122169894) (lf 3441021) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 118760746303684) (lf 7315693637))) (node (node (node (lf 11074183301) (lf 62129856897103) (lf 11074183301) (lf 11074183301)) (node (lf 51129237020685) (lf 3522845) (lf 51129237020685) (lf 51129237020685)) (lf 16443187381) (lf 7584096273)) (node (node (lf 7379454317793767399558) (lf 2023543) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 10773132750418941878276) (lf 3522881) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 68723570860077) (lf 6510288921)) (node (node (lf 25839664226315) (lf 70927023726687) (lf 25839664226315) (lf 25839664226315)) (node (lf 828759099802173576) (lf 3424613) (lf 828759099802173576) (lf 828759099802173576)) (lf 11953940561512800755716) (lf 52232641437727)) (node (node (lf 10182981046451145187332) (lf 3252619) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 8781505959233624260750) (lf 1409068) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 129206509461643) (lf 6912794663))) (node (node (node (lf 10134560903) (lf 132507192090799) (lf 10134560903) (lf 10134560903)) (node (lf 52228882882575) (lf 3326247) (lf 52228882882575) (lf 52228882882575)) (lf 16577405111) (lf 7852499029)) (node (node (lf 11476885643) (lf 7986815065) (lf 11476885643) (lf 11476885643)) (node (lf 1026919682631049348) (lf 3162443) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 69823350956091) (lf 8255168603)) (node (node (lf 96216999387275) (lf 141304358985951) (lf 96216999387275) (lf 96216999387275)) (node (lf 129204361732267) (lf 3457393) (lf 129204361732267) (lf 129204361732267)) (lf 47834058006599) (lf 1144037465621446814)) (node (node (lf 47830836371463) (lf 3424519) (lf 47830836371463) (lf 47830836371463)) (lf 62125695672337) (lf 121509793849485) (lf 62129454227497))) (node (node (node (lf 13745036271621) (lf 9372022478413690945710) (lf 13745036271621) (lf 13745036271621)) (node (lf 12953313433) (lf 3408175) (lf 12953313433) (lf 12953313433)) (lf 3825639465) (lf 6376071255)) (node (node (lf 42334217707533) (lf 68727732002875) (lf 42334217707533) (lf 42334217707533)) (node (lf 127005338443943) (lf 3342675) (lf 127005338443943) (lf 127005338443943)) (lf 106115691372719) (lf 68725987057741)) (node (node (lf 7600770206283894702214) (lf 8658083937) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 90673421238059478307602444) (lf 3424633) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 118211393151111) (lf 17248821465)) (node (node (lf 48932092846101) (lf 3440913) (lf 48932092846101) (lf 48932092846101)) (lf 97318390276241) (lf 113813078204559) (lf 109412288176133265261412394)))) (node (node (node (node (lf 1409392645) (lf 68726792429645) (lf 1409392645) (lf 1409392645)) (node (lf 10404368998033204142090) (lf 3522841) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 12483739828) (lf 7584096335)) (node (node (lf 92918464454789) (lf 7852433461) (lf 92918464454789) (lf 92918464454789)) (node (lf 1008911880117485712) (lf 3359035) (lf 1008911880117485712) (lf 1008911880117485712)) (lf 8254873627) (lf 6510288983)) (node (node (lf 112711552868493) (lf 114852675792889672658419804) (lf 112711552868493) (lf 112711552868493)) (node (lf 89464347790445215167578120) (lf 3440993) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 11806492703664571351088) (lf 69825498701915)) (node (node (lf 792713258540826760) (lf 141304224686305) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 91277957943849737030778894) (lf 3359103) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 118760746287240) (lf 6778560549))) (node (node (node (lf 1105927) (lf 62129856700463) (lf 1105927) (lf 1105927)) (node (lf 10478164998020038606860) (lf 3473695) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 1098979476296204436) (lf 12396716473472743178256)) (node (node (lf 1812045835) (lf 7986667575) (lf 1812045835) (lf 1812045835)) (node (lf 99517413531813) (lf 3227973) (lf 99517413531813) (lf 99517413531813)) (lf 68723839311925) (lf 119311441666201)) (node (node (lf 43431850270727) (lf 69827243663455) (lf 43431850270727) (lf 43431850270727)) (node (lf 25841543503883) (lf 3359079) (lf 25841543503883) (lf 25841543503883)) (lf 125907840344261) (lf 105784551419033653416149022)) (node (node (lf 117108525670533) (lf 3318163) (lf 117108525670533) (lf 117108525670533)) (node (lf 26941189365777) (lf 1671244) (lf 26941189365777) (lf 26941189365777)) (lf 1679437) (lf 16040911015))) (node (node (node (lf 13355835527) (lf 140203907735759) (lf 13355835527) (lf 13355835527)) (node (lf 10551960982613777399830) (lf 3457321) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 16577388711) (lf 102762974726248130400518164)) (node (node (lf 1155085) (lf 7852466233) (lf 1155085) (lf 1155085)) (node (lf 56628003282983) (lf 3342667) (lf 56628003282983) (lf 56628003282983)) (lf 35738356146207) (lf 8255135771)) (node (node (lf 113809185431687) (lf 9445881521099734106334) (lf 113809185431687) (lf 113809185431687)) (node (lf 1053944578930204810) (lf 3178869) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 12027736550504854519879) (lf 6510338137)) (node (node (lf 118208171532423) (lf 3211529) (lf 118208171532423) (lf 118208171532423)) (lf 62126769446929) (lf 112713499443340) (lf 7584161865))) (node (node (node (lf 40133852209157) (lf 7584210993) (lf 40133852209157) (lf 40133852209157)) (node (lf 15101075615) (lf 3522863) (lf 15101075615) (lf 15101075615)) (lf 4362543129) (lf 7986733143)) (node (node (lf 42334217805837) (lf 13946297033705294348346) (lf 42334217805837) (lf 42334217805837)) (node (lf 127005338427527) (lf 3539285) (lf 127005338427527) (lf 127005338427527)) (lf 105015911243935) (lf 68725718556701)) (node (node (lf 1187857) (lf 70927023611969) (lf 1187857) (lf 1187857)) (node (lf 792728653582860428) (lf 3539321) (lf 792728653582860428) (lf 792728653582860428)) (lf 1646665) (lf 876647)) (node (node (lf 10330573028832560988168) (lf 3178773) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 106114751733905) (lf 131406606491847) (lf 16846250187))))) (node (node (node (node (node (lf 90119) (lf 62129722712141) (lf 90119) (lf 90119)) (node (lf 7969822186296669536392) (lf 3326229) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 8855301943827497320616) (lf 999912930287337614)) (node (node (lf 40134926082057) (lf 17181843694) (lf 40134926082057) (lf 40134926082057)) (node (lf 15100780689) (lf 3277107) (lf 15100780689) (lf 15100780689)) (lf 101716973658265) (lf 14967054551)) (node (node (lf 86321394720907) (lf 138555311341754) (lf 86321394720907) (lf 86321394720907)) (node (lf 1384489) (lf 3539287) (lf 1384489) (lf 1384489)) (lf 140200551833759) (lf 123709890928797)) (node (node (lf 3288473613) (lf 70926889394241) (lf 3288473613) (lf 3288473613)) (node (lf 96768634421388) (lf 3244411) (lf 96768634421388) (lf 96768634421388)) (lf 57729259970569) (lf 15705358564))) (node (node (node (lf 9463472261) (lf 110016382146554406048989228) (lf 9463472261) (lf 9463472261)) (node (lf 102265185853578) (lf 3293467) (lf 102265185853578) (lf 102265185853578)) (lf 4094074901) (lf 5167980561)) (node (node (lf 92919001391241) (lf 139104664461525) (lf 92919001391241) (lf 92919001391241)) (node (lf 29139809902597) (lf 3178813) (lf 29139809902597) (lf 29139809902597)) (lf 12550758555) (lf 6510288981)) (node (node (lf 6346382602072256233604) (lf 141304224719069) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101716705222823) (lf 3162467) (lf 101716705222823) (lf 101716705222823)) (lf 1153027620231119024) (lf 69825498701903)) (node (node (lf 29138736029701) (lf 1157564759124213952) (lf 29138736029701) (lf 29138736029701)) (node (lf 105015105872015) (lf 3506559) (lf 105015105872015) (lf 105015105872015)) (lf 12175256455500821782538) (lf 134155788124324))) (node (node (node (lf 2617368583) (lf 69826438291503) (lf 2617368583) (lf 2617368583)) (node (lf 17044242358287) (lf 3227941) (lf 17044242358287) (lf 17044242358287)) (lf 3691307031) (lf 1761493)) (node (node (lf 80396297311661228071944203) (lf 140204310323383) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 99517413499013) (lf 3211591) (lf 99517413499013) (lf 99517413499013)) (lf 68723570810925) (lf 1008925627905638552)) (node (node (lf 43432789794827) (lf 69826975096895) (lf 43432789794827) (lf 43432789794827)) (node (lf 58827026554891) (lf 3309933) (lf 58827026554891) (lf 58827026554891)) (lf 125908377247941) (lf 140202833862863)) (node (node (lf 1237015) (lf 3424517) (lf 1237015) (lf 1237015)) (node (lf 62126769446959) (lf 2080894) (lf 62126769446959) (lf 62126769446959)) (lf 7315628109) (lf 62129454243913))) (node (node (node (lf 1122313) (lf 131407411798191) (lf 1122313) (lf 1122313)) (node (lf 14966841503) (lf 3309867) (lf 14966841503) (lf 14966841503)) (lf 31339772715033) (lf 14832804037)) (node (node (lf 42333143932939) (lf 13872528069060052320312) (lf 42333143932939) (lf 42333143932939)) (node (lf 56628540203047) (lf 3244369) (lf 56628540203047) (lf 56628540203047)) (lf 69823216705567) (lf 53332555816989)) (node (node (lf 113810124955787) (lf 9408965512754617893054) (lf 113810124955787) (lf 113810124955787)) (node (lf 59926403964941) (lf 3211639) (lf 59926403964941) (lf 59926403964941)) (lf 118211393167559) (lf 15101321437)) (node (node (lf 13745439023113) (lf 3244301) (lf 13745439023113) (lf 13745439023113)) (lf 132503030849709) (lf 7449731143) (lf 1925227)))) (node (node (node (node (lf 1138823) (lf 59930564993069) (lf 1138823) (lf 1138823)) (node (lf 50029859676187) (lf 3293463) (lf 50029859676187) (lf 50029859676187)) (lf 450613) (lf 5302231113)) (node (node (lf 84122371432583) (lf 17181843632) (lf 84122371432583) (lf 84122371432583)) (node (lf 15101075609) (lf 3424565) (lf 15101075609) (lf 15101075609)) (lf 864792845361676440) (lf 14967038151)) (node (node (lf 112710479093899) (lf 68727732084797) (lf 112710479093899) (lf 112710479093899)) (node (lf 31338833174537) (lf 3277149) (lf 31338833174537) (lf 31338833174537)) (lf 9371810785588751548574) (lf 139103053717709)) (node (node (lf 9731956873) (lf 70926084087873) (lf 9731956873) (lf 9731956873)) (node (lf 61026049810447) (lf 3375485) (lf 61026049810447) (lf 61026049810447)) (lf 99135754527523827993837576) (lf 7047258181))) (node (node (node (lf 10000375941) (lf 62129856929871) (lf 10000375941) (lf 10000375941)) (node (lf 33537051025421) (lf 3440925) (lf 33537051025421) (lf 33537051025421)) (lf 93091568025198314593222676) (lf 7584096329)) (node (node (lf 6198790635083801870468) (lf 138554908639412) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 55528894341157) (lf 3440961) (lf 55528894341157) (lf 55528894341157)) (lf 35738222026781) (lf 5973385241)) (node (node (lf 7527046286980976582788) (lf 139105000128732) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 828759099802173604) (lf 3309923) (lf 828759099802173604) (lf 828759099802173604)) (lf 55530505150469) (lf 52232909873183)) (node (node (lf 46731190509573) (lf 3195139) (lf 46731190509573) (lf 46731190509573)) (node (lf 8781442908838841073806) (lf 1277980) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 129206509478091) (lf 7986864231))) (node (node (node (lf 4765048839) (lf 110620845065368920025317422) (lf 4765048839) (lf 4765048839)) (node (lf 52228882915343) (lf 3211559) (lf 52228882915343) (lf 52228882915343)) (lf 12819308727) (lf 5973385285)) (node (node (lf 13624254603) (lf 7986913385) (lf 13624254603) (lf 13624254603)) (node (lf 810742502202318980) (lf 3342663) (lf 810742502202318980) (lf 810742502202318980)) (lf 1564735) (lf 8255152219)) (node (node (lf 43433863667727) (lf 115457138711704186634616894) (lf 43433863667727) (lf 43433863667727)) (node (lf 10994736881380318601226) (lf 3375473) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 1026937276696404100) (lf 122609976598687)) (node (node (lf 30238247673863) (lf 3547567) (lf 30238247673863) (lf 30238247673863)) (lf 62125695672361) (lf 100344827939107644646129676) (lf 57731273269289))) (node (node (node (lf 22541666164743) (lf 140203773255855) (lf 22541666164743) (lf 22541666164743)) (node (lf 12953313437) (lf 3457325) (lf 12953313437) (lf 12953313437)) (lf 35737953542169) (lf 16443416725)) (node (node (lf 42332338626565) (lf 69827377979483) (lf 42332338626565) (lf 42332338626565)) (node (lf 10847144912193109417990) (lf 3227987) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 69823216607263) (lf 53332555767885)) (node (node (lf 113811198697607) (lf 70927023841377) (lf 113811198697607) (lf 113811198697607)) (node (lf 90673421184014633310388236) (lf 3342711) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 118210990497927) (lf 141302345474265)) (node (node (lf 48929945346057) (lf 3326223) (lf 48929945346057) (lf 48929945346057)) (lf 132504104607919) (lf 100949364644899552838074382) (lf 8255299691)))) (node (node (node (node (lf 1409359877) (lf 68727060930637) (lf 1409359877) (lf 1409359877)) (node (lf 50029859659787) (lf 3424537) (lf 50029859659787) (lf 50029859659787)) (lf 1499317) (lf 6510207049)) (node (node (lf 110511187370119) (lf 8389566517) (lf 110511187370119) (lf 110511187370119)) (node (lf 1008911880251736216) (lf 3424567) (lf 1008911880251736216) (lf 1008911880251736216)) (lf 4228341787) (lf 16577650839)) (node (node (lf 112709673787525) (lf 68727329366109) (lf 112709673787525) (lf 112709673787525)) (node (lf 57728185999369) (lf 3318163) (lf 57728185999369) (lf 57728185999369)) (lf 11806492703664705601592) (lf 1135030266232471708)) (node (node (lf 97316510998665) (lf 141304358904033) (lf 97316510998665) (lf 97316510998665)) (node (lf 91277957880799342247591950) (lf 3473789) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 972888033719779464) (lf 7315693605))) (node (node (node (lf 13221666949) (lf 62129856897071) (lf 13221666949) (lf 13221666949)) (node (lf 10478020865789331144716) (lf 3359007) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 12148056213) (lf 12396716473472877428808)) (node (node (lf 7379454317793767399556) (lf 8523800679) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 10773348923201055662084) (lf 3547567) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 68723570860061) (lf 5973286937)) (node (node (lf 43431850270731) (lf 69827243729007) (lf 43431850270731) (lf 43431850270731)) (node (lf 828759099802157192) (lf 3457381) (lf 828759099802157192) (lf 828759099802157192)) (lf 11953940565910847266820) (lf 69825364418591)) (node (node (lf 10182981059645284720644) (lf 3260675) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1450033) (lf 1425454) (lf 1450033) (lf 1450033)) (lf 128656686547147) (lf 108203214782563847118569510))) (node (node (node (lf 11208302727) (lf 140203907735783) (lf 11208302727) (lf 11208302727)) (node (lf 52231030431767) (lf 3375401) (lf 52231030431767) (lf 52231030431767)) (lf 12819292327) (lf 6241820693)) (node (node (lf 13624369291) (lf 7986815033) (lf 13624369291) (lf 13624369291)) (node (lf 1368103) (lf 3195211) (lf 1368103) (lf 1368103)) (lf 35738356211759) (lf 6376087579)) (node (node (lf 113809185431691) (lf 141304358887647) (lf 113809185431691) (lf 113809185431691)) (node (lf 102815948431499) (lf 3482023) (lf 102815948431499) (lf 102815948431499)) (lf 47833655336967) (lf 1144036915261587614)) (node (node (lf 47832447049751) (lf 3457287) (lf 47832447049751) (lf 47832447049751)) (lf 35737416572945) (lf 121509793800333) (lf 7047258185))) (node (node (node (lf 22541129293829) (lf 1974385) (lf 22541129293829) (lf 22541129293829)) (node (lf 15100797081) (lf 3440943) (lf 15100797081) (lf 15100797081)) (lf 3825639449) (lf 7986683991)) (node (node (lf 24740957888517) (lf 68727731871803) (lf 24740957888517) (lf 24740957888517)) (node (lf 100616656707719) (lf 3391829) (lf 100616656707719) (lf 100616656707719)) (lf 140200686117047) (lf 53332555702301)) (node (node (lf 7600842271574581174410) (lf 8658083905) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 97318390292645) (lf 3449251) (lf 97318390292645) (lf 97318390292645)) (lf 127007486173319) (lf 1153045214564942040)) (node (node (lf 10330428896601853558792) (lf 3457297) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 132503030833321) (lf 131406606491851) (lf 16846282987)))) (node (node (node (node (lf 2483134469) (lf 68726792429613) (lf 2483134469) (lf 2483134469)) (node (lf 10404369013426366930954) (lf 3162395) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 1482805) (lf 6510206993)) (node (node (lf 110510650499205) (lf 68727329300565) (lf 110510650499205) (lf 110510650499205)) (node (lf 1351717) (lf 3391803) (lf 1351717) (lf 1351717)) (lf 94905178124558541550600218) (lf 53332287348761)) (node (node (lf 95118293049477) (lf 114852675792889672658419772) (lf 95118293049477) (lf 95118293049477)) (node (lf 89464347826477860678582280) (lf 3473761) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 12953575601) (lf 53332690034719)) (node (node (lf 1220629) (lf 141304224686273) (lf 1220629) (lf 1220629)) (node (lf 105015240155307) (lf 3383707) (lf 105015240155307) (lf 105015240155307)) (lf 1663051) (lf 107598678076773038304034852))) (node (node (node (lf 1543577607) (lf 69826438324303) (lf 1543577607) (lf 1543577607)) (node (lf 10478164998020038557708) (lf 3490079) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 1499191) (lf 712789)) (node (node (lf 2885787659) (lf 69826975162455) (lf 2885787659) (lf 2885787659)) (node (lf 95119098552453) (lf 3260741) (lf 95119098552453) (lf 95119098552453)) (lf 35738221912093) (lf 123709622493385)) (node (node (lf 25840603766799) (lf 69827243663423) (lf 25840603766799) (lf 25840603766799)) (node (lf 58827026571307) (lf 3424615) (lf 58827026571307) (lf 58827026571307)) (lf 112713432342661) (lf 105785658223678075989245982)) (node (node (lf 810733705035423876) (lf 3326211) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 35737416622121) (lf 1687630) (lf 35737416622121) (lf 35737416622121)) (lf 51132458688525) (lf 16577781927))) (node (node (node (lf 11208417415) (lf 140203907735727) (lf 11208417415) (lf 11208417415)) (node (lf 10551960982613777399822) (lf 3506473) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 9076653869361651826838) (lf 14832836821)) (node (node (lf 15944059559947) (lf 7047159865) (lf 15944059559947) (lf 15944059559947)) (node (lf 30239321546759) (lf 3391821) (lf 30239321546759) (lf 30239321546759)) (lf 69823350956079) (lf 104576584825608357357895706)) (node (node (lf 96217938927759) (lf 9445881521099734106302) (lf 96217938927759) (lf 96217938927759)) (node (lf 1053944579064422538) (lf 3195253) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 12027664488512367419398) (lf 6510321753)) (node (node (lf 819742003801809030) (lf 3260681) (lf 819742003801809030) (lf 819742003801809030)) (lf 91882494649641645356941328) (lf 120960038027404) (lf 7584161833))) (node (node (node (lf 40134925950981) (lf 7584194665) (lf 40134925950981) (lf 40134925950981)) (node (lf 10537345169) (lf 3260721) (lf 10537345169) (lf 10537345169)) (lf 3825541145) (lf 6376054807)) (node (node (lf 80999653353768227677749252) (lf 13946306040904549089338) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 819750800968704134) (lf 3359063) (lf 819750800968704134) (lf 819750800968704134)) (lf 140200551866543) (lf 68725718491165)) (node (node (lf 9346855575561) (lf 8658067569) (lf 9346855575561) (lf 9346855575561)) (node (lf 96768634470564) (lf 3162491) (lf 96768634470564) (lf 96768634470564)) (lf 7047028807) (lf 194620672491620)) (node (node (lf 10330573028832560971784) (lf 3195157) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 132504104607913) (lf 122609439662223) (lf 16846250155))))) (node (node (node (node (node (lf 141837671120900) (lf 62129722712109) (lf 141837671120900) (lf 141837671120900)) (node (lf 1269787) (lf 3211543) (lf 1269787) (lf 1269787)) (lf 8855301943827497320592) (lf 1071970524325265550)) (node (node (lf 79791760533807327459983364) (lf 16175186096) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15101075613) (lf 3309875) (lf 15101075613) (lf 15101075613)) (lf 106115288604825) (lf 14564384967)) (node (node (lf 95117487743115) (lf 139654822969530) (lf 95117487743115) (lf 95117487743115)) (node (lf 22542605918217) (lf 3359067) (lf 22542605918217) (lf 22542605918217)) (lf 140200551768223) (lf 139103322218701)) (node (node (lf 10035244958226898321416) (lf 8657969249) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1433647) (lf 3277179) (lf 1433647) (lf 1433647)) (lf 7047159881) (lf 1876069))) (node (node (node (lf 10000343173) (lf 110016824868412175078228012) (lf 10000343173) (lf 10000343173)) (node (lf 1286173) (lf 3326235) (lf 1286173) (lf 1286173)) (lf 3557072917) (lf 7584096333)) (node (node (lf 110511187435657) (lf 139104664461493) (lf 110511187435657) (lf 110511187435657)) (node (lf 55528894308389) (lf 3350935) (lf 55528894308389) (lf 55528894308389)) (lf 16845856939) (lf 53332287332377)) (node (node (lf 7526974222789667537028) (lf 140754468946164) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 101716705222821) (lf 3195235) (lf 101716705222821) (lf 101716705222821)) (lf 1613893) (lf 53332689936415)) (node (node (lf 46730922074117) (lf 1157564758318907584) (lf 46730922074117) (lf 46730922074117)) (node (lf 131403384938639) (lf 3539327) (lf 131403384938639) (lf 131403384938639)) (lf 12175328513094859710474) (lf 1892455))) (node (node (node (lf 4764852231) (lf 61029808201775) (lf 4764852231) (lf 4764852231)) (node (lf 34636696870935) (lf 3260709) (lf 34636696870935) (lf 34636696870935)) (lf 7986405415) (lf 1753300)) (node (node (lf 9597722763) (lf 140204310192311) (lf 9597722763) (lf 9597722763)) (node (lf 125906229502117) (lf 3227975) (lf 125906229502117) (lf 125906229502117)) (lf 68723570810909) (lf 977398781112287384)) (node (node (lf 25840603750407) (lf 69826438225983) (lf 25840603750407) (lf 25840603750407)) (node (lf 10994736881380318609451) (lf 3260783) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 117111747289221) (lf 123710025097375)) (node (node (lf 17044108140551) (lf 3449251) (lf 17044108140551) (lf 17044108140551)) (lf 62125695688721) (lf 6241755149) (lf 62129454243881))) (node (node (node (lf 13745036271623) (lf 140203773452495) (lf 13745036271623) (lf 13745036271623)) (node (lf 8191210140077751713934) (lf 3326251) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 3825655849) (lf 16443482325)) (node (node (lf 42334217674763) (lf 13872528067960540692536) (lf 42334217674763) (lf 42334217674763)) (node (lf 56628003266567) (lf 3293521) (lf 56628003266567) (lf 56628003266567)) (lf 34638307647519) (lf 68725718605901)) (node (node (lf 113811198697611) (lf 2105473) (lf 113811198697611) (lf 113811198697611)) (node (lf 59926403915789) (lf 3252619) (lf 59926403915789) (lf 59926403915789)) (lf 127007486189767) (lf 141302345490649)) (node (node (lf 31337759301653) (lf 3260685) (lf 31337759301653) (lf 31337759301653)) (lf 106114751783081) (lf 7449862223) (lf 7449976939)))) (node (node (node (node (lf 9262121092) (lf 68727060930661) (lf 9262121092) (lf 9262121092)) (node (lf 32437539397643) (lf 3326231) (lf 32437539397643) (lf 32437539397643)) (lf 483381) (lf 6510207053)) (node (node (lf 92918464454791) (lf 2007157) (lf 92918464454791) (lf 92918464454791)) (node (lf 15101075601) (lf 3506485) (lf 15101075601) (lf 15101075601)) (lf 1531963) (lf 16577716439)) (node (node (lf 112711552835723) (lf 68727732019293) (lf 112711552835723) (lf 112711552835723)) (node (lf 57728185999399) (lf 3211615) (lf 57728185999399) (lf 57728185999399)) (lf 1581121) (lf 121510330736797)) (node (node (lf 97316511015049) (lf 141304359002353) (lf 97316511015049) (lf 97316511015049)) (node (lf 61027123585063) (lf 3391869) (lf 61027123585063) (lf 61027123585063)) (lf 110514274869385) (lf 7047258149))) (node (node (node (lf 11074117765) (lf 62129856929839) (lf 11074117765) (lf 11074117765)) (node (lf 51129237069837) (lf 3473693) (lf 51129237069837) (lf 51129237069837)) (lf 12416622757) (lf 6510157841)) (node (node (lf 7379382255801213173892) (lf 138554908508340) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 55528357404677) (lf 3473729) (lf 55528357404677) (lf 55528357404677)) (lf 68723839311931) (lf 6510288969)) (node (node (lf 1171471) (lf 140754468896988) (lf 1171471) (lf 1171471)) (node (lf 792726454291169416) (lf 3342691) (lf 792726454291169416) (lf 792726454291169416)) (lf 55531042021381) (lf 69825364451359)) (node (node (lf 46732801187861) (lf 3219847) (lf 46732801187861) (lf 46732801187861)) (node (lf 8781505959783715651726) (lf 1294366) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 113813212455051) (lf 7986798663))) (node (node (node (lf 79187223900077411688054791) (lf 140203907735787) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 52231030431771) (lf 3260711) (lf 52231030431771) (lf 52231030431771)) (lf 12416639143) (lf 7852466261)) (node (node (lf 11476787339) (lf 7986913369) (lf 11476787339) (lf 11476787339)) (node (lf 1026915284316102788) (lf 3424585) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 35738356244527) (lf 6241869851)) (node (node (lf 81605370723237347941498886) (lf 115457138711704186097745982) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 102816082665643) (lf 3408241) (lf 102816082665643) (lf 102816082665643)) (lf 1026937276964839556) (lf 140202699579551)) (node (node (lf 47832447000599) (lf 3358983) (lf 47832447000599) (lf 47832447000599)) (lf 35737416605713) (lf 121509793849541) (lf 7584161893))) (node (node (node (lf 40133852209159) (lf 9372026984762366017710) (lf 40133852209159) (lf 40133852209159)) (node (lf 15100797085) (lf 3522861) (lf 15100797085) (lf 15100797085)) (lf 4362543157) (lf 9003002018649834291348)) (node (node (lf 24740957921293) (lf 69827377979451) (lf 24740957921293) (lf 24740957921293)) (node (lf 100617059377319) (lf 3277139) (lf 100617059377319) (lf 100617059377319)) (lf 106115691405487) (lf 68725987057749)) (node (node (lf 113811198828687) (lf 70927023841345) (lf 113811198828687) (lf 113811198828687)) (node (lf 90673421238059478307651596) (lf 3375481) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 127007083520135) (lf 15101305049)) (node (node (lf 31337759285257) (lf 3375377) (lf 31337759285257) (lf 31337759285257)) (lf 132503030849681) (lf 122609439695047) (lf 7449960491)))) (node (node (node (node (lf 2483101701) (lf 68727060930605) (lf 2483101701) (lf 2483101701)) (node (lf 50031738740763) (lf 3473689) (lf 50031738740763) (lf 50031738740763)) (lf 1532085) (lf 7583948873)) (node (node (lf 110512261111943) (lf 7852564565) (lf 110512261111943) (lf 110512261111943)) (node (lf 1008911880251736208) (lf 3506487) (lf 1008911880251736208) (lf 1008911880251736208)) (lf 3959775259) (lf 9076798002144061472918)) (node (node (lf 95118293082253) (lf 68727329366077) (lf 95118293082253) (lf 95118293082253)) (node (lf 89462576903014139050622984) (lf 3375457) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 11806492703664705601584) (lf 1826911)) (node (node (lf 11879456909) (lf 141304358904001) (lf 11879456909) (lf 11879456909)) (node (lf 91277957943850287122169870) (lf 3506557) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 110514207752328) (lf 7852564549))) (node (node (node (lf 13221798021) (lf 69826572574799) (lf 13221798021) (lf 13221798021)) (node (lf 10478164980977407000588) (lf 3408159) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 16443154597) (lf 12396716473472877428752)) (node (node (lf 1138699) (lf 8523800663) (lf 1138699) (lf 1138699)) (node (lf 10773348927599102173188) (lf 3178821) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 35738221977645) (lf 123709622509769)) (node (node (lf 17043571204103) (lf 69827243728991) (lf 17043571204103) (lf 17043571204103)) (node (lf 1400875) (lf 3506533) (lf 1400875) (lf 1400875)) (lf 11953940565911115702276) (lf 69825364353055)) (node (node (lf 10182981059645553156100) (lf 3285391) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 26941189365801) (lf 1572928) (lf 26941189365801) (lf 26941189365801)) (lf 128656552321162) (lf 16577847527))) (node (node (node (lf 13355786375) (lf 132507192058063) (lf 13355786375) (lf 13355786375)) (node (lf 10551816850382935736334) (lf 3408169) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 16577454263) (lf 7852433477)) (node (node (lf 13624500363) (lf 7986683961) (lf 13624500363) (lf 13624500363)) (node (lf 30239724216359) (lf 3244363) (lf 30239724216359) (lf 30239724216359)) (lf 35738356211743) (lf 8255135819)) (node (node (lf 87420906365063) (lf 141304358887615) (lf 87420906365063) (lf 87420906365063)) (node (lf 129204227498123) (lf 3506545) (lf 129204227498123) (lf 129204227498123)) (lf 47834057990151) (lf 1843297)) (node (node (lf 10256777044238889312262) (lf 3490055) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 62126769446953) (lf 120960038027460) (lf 7047258153))) (node (node (node (lf 40133315338245) (lf 7584211053) (lf 40133315338245) (lf 40133315338245)) (node (lf 12953313425) (lf 3457327) (lf 12953313425) (lf 12953313425)) (lf 35737953443865) (lf 5973401623)) (node (node (lf 42333143932933) (lf 69827243630683) (lf 42333143932933) (lf 42333143932933)) (node (lf 127004935774343) (lf 3424597) (lf 127004935774343) (lf 127004935774343)) (lf 106115691307167) (lf 68725987057693)) (node (node (lf 7600842271574581174406) (lf 70927023743073) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 95119232770189) (lf 3473785) (lf 95119232770189) (lf 95119232770189)) (lf 1035945575462789254) (lf 843877)) (node (node (lf 10330573011789929414664) (lf 3490065) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 132504104607917) (lf 122609439694991) (lf 16040943819)))) (node (node (node (node (lf 4630618117) (lf 59930162339885) (lf 4630618117) (lf 4630618117)) (node (lf 10404369013426501148682) (lf 3195163) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 4094107701) (lf 7583948817)) (node (node (lf 92919001325701) (lf 68727329300533) (lf 92919001325701) (lf 92919001325701)) (node (lf 29140078370853) (lf 3440955) (lf 29140078370853) (lf 29140078370853)) (lf 12819325099) (lf 5973401673)) (node (node (lf 112710479093893) (lf 114852675792889672658288700) (lf 112710479093893) (lf 112710479093893)) (node (lf 89464347826477860678565896) (lf 3490145) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 17248559295) (lf 53332690001999)) (node (node (lf 15944596496389) (lf 141304224555201) (lf 15944596496389) (lf 15944596496389)) (node (lf 97318524510351) (lf 3408255) (lf 97318524510351) (lf 97318524510351)) (lf 50033081294923) (lf 16443547845))) (node (node (node (lf 2617319431) (lf 69826438324271) (lf 2617319431) (lf 2617319431)) (node (lf 10537312397) (lf 3522847) (lf 10537312397) (lf 10537312397)) (lf 4228325431) (lf 745557)) (node (node (lf 1812062219) (lf 69826975031351) (lf 1812062219) (lf 1812062219)) (node (lf 125905692598437) (lf 3293509) (lf 125905692598437) (lf 125905692598437)) (lf 68723839311917) (lf 123709622493337)) (node (node (lf 43432789811215) (lf 69827243532351) (lf 43432789811215) (lf 43432789811215)) (node (lf 58827831877675) (lf 3178857) (lf 58827831877675) (lf 58827831877675)) (lf 125908377215173) (lf 123710025162959)) (node (node (lf 954848893111279748) (lf 3350935) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 26941189333009) (lf 1835104) (lf 26941189333009) (lf 26941189333009)) (lf 59928551710733) (lf 15503777959))) (node (node (node (lf 13355901063) (lf 132507191861423) (lf 13355901063) (lf 13355901063)) (node (lf 10551960982613777367054) (lf 3522857) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 1515577) (lf 14564368581)) (node (node (lf 24740152582155) (lf 13872528069060857757784) (lf 24740152582155) (lf 24740152582155)) (node (lf 56628540153895) (lf 3359055) (lf 56628540153895) (lf 56628540153895)) (lf 69823350956063) (lf 1810525)) (node (node (lf 113810124972175) (lf 9445881521099733975230) (lf 113810124972175) (lf 113810124972175)) (node (lf 1417261) (lf 3277173) (lf 1417261) (lf 1417261)) (lf 12027736546106405347334) (lf 8657838173)) (node (node (lf 963870386419859607) (lf 3326217) (lf 963870386419859607) (lf 963870386419859607)) (lf 97318524526761) (lf 120960037978252) (lf 62129453998121))) (node (node (node (lf 22541666230281) (lf 7584161841) (lf 22541666230281) (lf 22541666230281)) (node (lf 12953297049) (lf 3162419) (lf 12953297049) (lf 12953297049)) (lf 106115288719529) (lf 7986667591)) (node (node (lf 81000833945388945089052676) (lf 140204713140459) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1035927981531660455) (lf 3424599) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 140200551866527) (lf 105180088500219139439820828)) (node (node (lf 26939175854093) (lf 8658067553) (lf 26939175854093) (lf 26939175854093)) (node (lf 792728653582860428) (lf 3187075) (lf 792728653582860428) (lf 792728653582860428)) (lf 4899528713) (lf 1892581)) (node (node (lf 10268893333) (lf 3227925) (lf 10268893333) (lf 10268893333)) (lf 132503030800529) (lf 131405532684431) (lf 15772246187))))))
set_option maxRecDepth 524288 in
private def p700175 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10ac63c891f101623f20d9c76104be194424a81b313f626ac50e821d0c8232b20f9c6ef0d9e1c440f981b30c86001c4fd8723026e074c4d5825f143a125410e40fd84522eb4103819d01b603f412041f38d9e19544d481f313611c46367865515d22bb40f9c9ab136627ec510821d081e06da07ec229175a2ea41418bb7177e262c07e40ff90aa323207ec229175a1b7c5d4826b175e0a0c5db827d17562efc05d801b01b603fc249842501fa27fc5e184130e221c4c26b81c908c22eec32386270c1e18843598bc1177a2ee42b28cbb0ec22c5c58d8b1f13a2271c4e58a35142a2ac412f81fb0a3204bc03283b5033503fe5df8229175a2ea413e8bab05062edc1358baf0dbe07cc07f8bc30e221c4c5dd86470c4e183c31086b317822ef45dc847b0aca322c3b08b1f13962ac428a84df09b62f145da874b10b6305207fc3b50dbe08a400d86b308f6322c3b08b1916362c7c07f89c3138e272c2158b8f16e62ac447388e3123e145443f893909b633165e08bc5176a21744434c8b876a2ea406d87270492093c5de8515155a271c50a81fb00ca066c0b0815502b62ed400783b9077a31065d98c41176103fe5d480bb01b62c6c58f89c7139628545588515092a091c26b84db082607ec5da8a7f00ca26ac0cd89e302c2322c07f4cc390ba2222660c21d197f2bb465ecb67144107ce5df8229175a2ea413e8bab05062edc1358baf0dbe07cc5e187110e262eec32386270c1e18845e08bbd17721594359847b0a362ac44e58b1f0ec232ee38b8729178a263c42d860b032222220f9c2290176006c0f986b319752df65bf8b7c9977146c55889cb163e08a405d801b0ec21c741278cb9043a312c50e85c91356278c07f4cb9882232e20f9c46108da07cc62a8cb98936125428b8aab1562270c4e58b8f163e247c3b08723196927fe212849313fd32de53f841298ab104c4ffca7f150626ac4d989fb1442315207ec2290176006c25d84bf095e03f44f189e5135626cc50e89ff18ab31540db4cb5885619640db89fb135629fc5748413042e190a659ca0119632fec0034a3d939628f2657c74b10b6180a656c9850ca21d6c0d989fb135626a453f8ae9000e190c36d8217123e22542098cab89ae074412f4ca98c8627ec5bf8ae89923324428d85170c7e085c211843f0366104c4fd8b7f14fd329e42c88530f09324628d8517084612546484c8781562ec210cc51b0a2e11842368495190e086234ec69d0d4e190a652cc6b0a2d328e0e281fa9943190c0db8c9f8db610ac48f4c9d836e126c32c891e99372c7464ccb5513e931ae63589f4992f27345594c9580da0b640fd831d1927285c52dcb5514b5324610e8c490361323e4d58ae90c85323642787849917183c5de4c89973a29c204dc09b001d321e2098c8594422d9c5414c4b8a2a31e455589c3171e24846258922990727944d989ff13c626ac50e82190436103c31f81b699032d545a94c7f8e521c9c5e28bbd10b6258263ecbbd10b62f0263dc42b124531e6211842b0a2a31de627892298971b6c6254c758a2a31ce3b08ab118e32c8458f4c6f8a2e31b65a98c6b96aa2aba634c1fb18cf2ab4632cb751429257e3a0895f12c61fd44824c6396b20c7452fc9cd14bd31864e68b9898bf2e745cd4c5d91de1b6c10e8a2113662a0c57684130352190a62dc0a7177131665c88b8e98af278c4f289ab136628744ff81b10366103c62ac63f0439314e04e8bb898a3257c5e240998132003a627cb8f17222aaa626c0a51761279e4db89e69897196410e81b7189328745bf89fa988f14f42cd4c459306130428b4c4388a611344af4c41857a0e1261fc74510da305261ec37b176530b64148837185a0eba281c4fd0a0530ee5e585b901ae0eca61cc7030c8d30de3a2886d12c130d63a287749867256c4b189010a07140c20d4c31833e068c5fec00717fa190a617c62b0c222ea4616c16117793026311861117722ef43a2886d181130ae25c84ad082530a60ac8153001d309e097816104ba1cdc5de4c2588262a0454189af136629345308c2507260e5c17582530f622542612c34b0ef61fc4175894f04a60e62611c143072d308603f8c1f976230761fa888c98370ffc4464c1985460c4c18387b50ef9305e43188690f0930560b0860a982722444734c11945e29b65aa8a6c8adf166c2cc853b0a7a1e142b7800e981f2f9c2cd85990eea14e43468646981b1ee43c244f989f22ed256ecb9115b9302e0b0819a981315a43054c0794622c845cb4c0591122f02601cb2d0ef92f9619c839696b71bdc5f28bdd15d22dfc5ad4c018f221e641b94bff800e26ec4dc4bfd95de2fee5a489b497f322cc5fbc95b17892fd623f848308352fce268851497e3214c5da4bef972228aa5f5c7db17d52fb64c487dd11cd2fae4c488e697d316642cd85390a76191c2b5853d0ada1e1400785b101b12f9e35b86bd0c8d2f9637286f10c852f8e4c683d10a352f8613c8ba890f721dc43d836e97bf05540ad8189001e14f42ec4bdd8ca6228a5edc10706a20dfa5ecc5ad0bb92f5e336843911610bce5d882f317692f5629e860317a716bc007433186622ec25e8c5650a7e191a5e7cbb117660afc1c24bcd8a76177a5e5c0d10b710e7e1c18385073e0d725e4c6030c1603442db4bc78c362ef40af860a8887239c46f84431181) (ReplayFast.packedGroup 6 0x29345c18a8099eb0094007409f8126027c0074cb38c861df46598aee99e725845e24cf192de33be260851a99db0e145d94ceb975e09ec5db44c5904213141b94ce985ae13a41cc4ce78672138c1cb4ce5987223fc461878499c72cac3be4ce196521df266fc7471779337616a87c099b71c343234cd98e52137c12e4cd788f62eda66ac0950142003a501c9bb1405334e2b18007158a2e0c4d64cd1827a04fc5de8bb510be0f944444a899512190c4df8af2999f2a1420943a387ea0e8a666c3eb1985332e5de8bd38bbe17740158bd29993258c5e24bfb97f6104a663c0d30701302e1f48c0a9983057c0cd40fd82a203f265fc9cd147d26f600389bf1379219e4338bc4997b26bc5624cbb8f761e1265cc501083532d6209877d150a32ce5a48b2a943b28745384b47936e2d1a656c351075d32a60548bb897f7001c5fd8a8499430ebc5da495d92ba2f1264fc9b9162a2cb210cc2191775306e60d8bb0993b1fe41c04bdf82aa056c5ef800f0be614f42cb4c9196ea2b3a646c3df07620ebc177834f0835287e0038a1f156d322e15f8784874721644298785057e0e8c1964c8398be2aa263fccb3036931e62d685da98ab104c4df8a8887470e8c1bf46918d0a1a441024c158ca21a6c5eccca9036929fe5ce8ade944f04044f1c00713c6287e5bf89a8943b2e745544271975609c45d4449586a62ed213ec605177909ae5d48bad04fa2eaa04cc08d013108a65d68ba904d62eba07ec157001d026e047809a803708a45d680fd050e006a212c7dd1101006e07e8229175a081c0ce80db00361dc4120401b976e03f41148bad040e067406d801b04821c2c4c08bc284332f645de417f991227ba00dca27143e2edc07e8229175a02ec103801b033a036c53f8baf04821b7c38587051786191c338847b136605fc24a84df09ae32d462a84bb0a36313c60a417f976e287c07e8229175a067406d8207048226cc00d80bb144e29fc5d786df0e162f0c382864708f619c40bf8219084a14624d9c3b507b626ae4468bc08433289c53f8baf04522eb40ce80db040e090436f80fd0e162f0c38286470ce2006c05d8bb708f61c245dd85c904311096249842518aa07245548aad13a2271c51a8a1504be1b5410e8a1d144226ac4d989fb136206dc003865100ce07ea0bfca1f176e08a405d801b026e09140be817f000e14644d489b515562ab44d589b71386271c4fd8aef171e28540fd8651036e12ec6504c61905221e462ec8851781315e5bc8a1996422862625c67303f5305648f89230db61fa447e821d161f2e24574cb15144929fe07e822904de2eb2513c0fd04522eb41408baa943f03f411489ff975a0a145d442198a2a312c5598c61043107ce55481b1973a28d207ec0fd036208a45d6819d01b6081c0f98bbe836306c45df897f178521fe10e8cbf0c851cf65d882ef176919de16c839089eb26c400341b181fa2efc1148bad040e067406d81f3036113c627884f5083510fe4ce888c8847217c444424f8fd223f210cc411049d06ce65e89b0836308a45d681b1176e09b45d7827f175603f40bd8bbf0176081c00d819d01b606cc10c8493084a27fc1208413039218a431981830c5e18745dd8bc117722ef438786470aca1acc23481fb142a271c58d87610e2e1ca438e8bc5043a265c42d8caf1442222430585af13660fb40b88269936200ec003421b90a2215c3c241b3975a081c0ce81b2843308a40d88bb701fa2efc05d801b01b6060c0c082190c522eea10cc61d177a18bc5dc863317822f0c5d6826d175e05ec10c89ab13f6108c10d87170e521c743918bc5132e216c134821d144226cc4d88aed000e190c01d867684d32eb41368baf0e522f1442d89970e2e103c24781b70c92191c2b28caf0b5a2224482851d18fd086e5d6826d175e09fc5d58207033a1d8458b8b19163627444e189c7146a2e3c50a821b04821c3c3238671087e09a465a81a9123e328436d8cc08e2326fc513443f839210fc12f42198c3a2ef43178bb90c662f045d6826d175e05ec4d48ae9000e00ec10c87170e521c743918bc50c86265c42d86778c92191c2b28caf0c1616bc0b883ed111108665d6826d175e09fc5d589a9000e071c2118761162e2c6458d89d11386271c51a8b8f142a097c10c843f887e07ea211cbad04fe1acc5d54269882606dc541863f1366288410e421b881e327210cc9a904d2001c24a81c7026e097a0d8c0fd177e08a45d68207033a036c0d88bc303e718a45dd8713048106c607e818504522eb4103819d01b606c40d9c6df048106c600d80bb0452143c07e817b0362078c14c824319062efc0d9850f01fa05ec0d881e30532090c5df82290176006c10c8aab155a2ac44e189c713962e3c50a8b1f0d661d840c1861d0daa086c50e8a1f144226ac4d789b313f62c3c4d88aed000e07cc650873d0cb2247c62e8461039a07ea0f9c63d0cfa06dc21181fa836303f40f98185036109a650e8a7f043a327c209424f893632d448f41f38452006c05d8c5701fa2efc0d9c4bf0c52040a0d8c229175a2eac1348baf003602ec62b80fd177e324455489d1146a07cc3148181020606cc39481b08367324455889cb163e2aa44e88a3503e62aac4e18b8f0ec206cc33b8cac8363324455589c3171e1c74127875b1972087450e8a25135626ec4fd8b890362)) (q (ReplayFast.packedGroup 6 0x36c69989a1176e266c5e184c112ce145455589c31456078c32489ad136a26bc4db8a0715de22a40e586431a771bac656c20d047522a61fa8995178a266c5e189a1176e19245d787470c0a182c2e8821b1a7a0afc3d2867d065a22a40ec843d09112f4e67a8bd2995302c432480b3175a26845db8adf177a02941fa8995178a01946548bb9014602dc6568bad13362f0c4d08bb709822ea407886fd1a66259c28a8aab138628ac11e819f04762abc4e489f5171e2aa44e88b9b03c634ec148c243052134f6414821b0f0e346269dc3f5132a2f144cd8bc313422edc4b38649110e20a410d885f0f0e14fc15f87a5176a343444783c30daa247c0c388ef027233fe0d9821e995b133426f84dd175e2ed40b2885f195932a60598bad01622b7c5de8649014a18945d440a593422edc4cd8bc3098226545e2896700ca029404d80a9175602dc1428bb91a662eec35a86fd04f22ebc26f851515522aac55689d11386271c5838a2b171e28540fe81fb0342067c0e581c9038e001c4da89b7150a2bbc2098643041623bc3978cff047616fc4904adf95be2eec309860d19522ea269cc4570f81347e47588ed196532162098c85043d2b7e56f8bab014a347c5d44adf87ea2b7c443435386a60eb256fc0b11a66078c2f080b3175a266c5e189a1176e13044ca8bc512ce19244148d390bbe177401585390a8a16743fb8bb9194e16e435a8bb5001a1374057851515522ab413c89d1138e2ebc56f8b9b16e6053439b85ed1a1a15f46094d39821e046c0518ba91a6f18645dc4ceb930233aa69ac4dd129d34a63218d13149933ee321834b19f62bb2058cc1d016124a63218aef1692071c4da80068e93046c2ef466392522f0a0b9c05102e502c605888848c03260423c851a89f7177c5dd40b1816213ec5db40b18c0216d45d480b1177a34a45d78275016a1dd43a48d350a72198a69acbbd1a5e34d443983e5111934d63fb85d70cc534be3dc85929a532ea42878bbd0166090c1488d1f8c2618645dd8bb90a72025405085df0bae32e6066800e943b0ec45da49f99352001a3aaca1d072d02c6058860183322232058c0b30b6a1dd43a38755016218044424755852213ee1fb888c816316d43ba828d176e02c43aa84fa8cdb31ac0c344fb9a4222142fd8592850b043c2d785dc816316d43ba8bb1177202c43a28bc50e8e2ebc26f8ba9136602cc5d68065050a003c02b84fb178608fc55789c913ea19b468385dd0eab17d4442466d9752036c668818689f7137c4d9892b125e19a4452821b1112181c23c897507ca1fec28c8bb50b6e2abc09e85df1392036c4fa8186850b00ac01285df1a0d08fe260896f0a2d02c6005800d016106e65da84fb197102ce68f80b3037219b43228be70eea09bc11f866f0a7e0a143aa80ff11090a1610d888481670a04059410b939a27e2059c995178a26845db8967021606e4012800f00ae015409180db01660a145d48065175634cc68f809717620f546948bbd1a621d1c5d784df0a322abc4e489f5030e04f45da83e510be0eb430383530b6d34a61428ba90246198a68fc285175206e40918d031775322e1fa83ad10a62164645837c8a0314045da40a38146025c0074cd7882a10642268c8d06b932761d68bb4837334a40dc888a83770f0c26e8d2a8373042c0dc8285175234a45de81bb0b721774331c613177506ee1fa8c9c837334a41fa810b0372221c10d82bf1a3d06e669480b3021601940ce81b90cc606ec3358bab001e177c02b8097177234c4697828719ad34ce4d08cd69a5f0a145d4876b1a5d34c6302860b0fee16da697c775050e09bc3a28bb7175e2f144d984df1a571ad44ba81fd18ce1462694c285021616d469481b9037619ac05a8d11001d34a614285b50cda19bc6948539177634ac69743b387662ed2697cbbd050a34b63098ba89a5714fc085802b001e015c059821b0c161dac4424d29850a0a0405a45b597ce1afc05a40b38cda042c028800f0056009c33786bf17ce0a143b98c1d0165042e142810b0502003400580ad0b6a0fd40678380836706cc0034d2796ce26c2691c1c9038e2fea671c891124516d6006800b0cda02bc05685b506ae338c3c282bf0a7e1e92671c10b0016003405780ad19c62f9c44587b90b2619ac120488b87ea221a2dac3f517ce338c08580d91a4614e429f858f1a4a16d43c2885711161dac5e44d258fee221a691c3f50b260dfc44382bf0f721fdc3c24d218a7e163c10d860699c7034c085800d00160a1414080ad07ea0e02663c7c10f0919b6140866c990726dc6714a539906144a336c6610cd2331c1fa83f9016a19b468880ac8cdb294c336800b0052347e120838304de129411240b5816a00240594cc794a619b46634d1d83b2346e3218a071a272e0c5754c9f8efa327c0034cc78482331c6894d1992ea1454641cc831a19345e39b826f175d345637388ed123d25164a288e29a2709041378225094a0e02688c0570b2522b63d08437133622b2684c43705a1340e3128bb894a70a04012810b001e015c08b86610cd2340c04b8d09177126fe4df8a529a1f2a045c18a069a1b253c4a888eb11da342e45b88b51965342608b8ba90246341e3128bba9a0b0d3c1d44d038b2602d2680c4db04b933fe47686e70db933f6209834b150633ee5b38a6099f30f945e04cf78826) (q (ReplayFast.packedGroup 6 0x8e40fa89c394562e4450949bb83fa315c47349b780fe061c4f889c3145608ec11e820d0416068c0d0864315de2bc44db89bb136a2a1c00382dd082527862648cec818b03741048187018a27bc5ce89e0939b0b6c16c8c9e8c0b16bc30249c9939a29ea4e3c4bd0a362aac5568aaf1386271c4e48a2b16e62d4c47388e5110222dc45a88070efa2cac4db8aef0c86194c654c1a30479321e26f8c5b827e1cdc12f4c1d8b5a181256fc5650c092a265ab89d1964227da4d7c23b047203a406e81a117f522b644488e111be11d43568748915322045a789c3171e22364908923111723bc4768889912622543a44885818e33d242dc7010c8d214e11d8237098e068c3a4ca8908251d1e1a784ef07550bbe1778415191a0eac2f2c051019e003a2efc36f06e60ce419e829f054632d22dac5390a76191c3c2868f0f8112362eb858f0c0d122e23c851887cb18a43108c5b17510ebe15d843a870b34145da40b5891a105424540a5939a286a04ec09d014a1dc460e40a5816a2ea414780a484f3082c1048bfa8403072c49440a5875e08040528bb9013a1c045dd82791112216c3068bbc84f32edc5e28645013a30e45e18bb1070a2eac23b8705175a13041d780b5175208040528bb90e022eec36f864900ca1f8435a83e504f22eba1f2c96f09be14545558aad1386271c5c78a1516e60dec1bf88e5116a347c490880911121df44148b2b1a3226dc39783b195de190a1d7c77101390eb668f8920870b02d4145c28b17510d4e4b48d0c84030fe45d480b5813a1c045dd80a51a0502ce26f823e814b0274332865d1a2202743808bbb0e0a2eb40528ba901e2191461c8bc30cca197433386df01662ef43b8888d110a0fdc5db84c107ca2ed41da885b04362f142c987a509ba17fc2f8837506f200a411f800f155603644e18207145608ea059c09d0e022eec0528d2c8163321c5d540a5813a0fe43b8888c813b192403280b3175a02c44b389a1133626545db8bc3178a13040528bb108f202745de80b507f21dcc13c828b175e2eac39b84df0a2a2aac4e18b8f04022ee41a9838517761bf41bd43858a721d221a9cbb108f213041a9437f83961a8c0fd437b9036338a1a9cd191052221a100c4790a2a2ab44e38b73159e285432487e10d6a07f4473819d111e22443378d190a4e17942c6418d90a60d4a05ac09d177a02945d485b50c262eec05a8025021e003c30c805706f62ee205acba9177a177c29c8d36815706345d4409d80ca02cc5d680b112ce26845db8995178a266c5e184c1014a2ec423c809d025e02ac028800f005600942ef8bbb070a0ed41fc83e517522ed4078818709ba31ac28a409d813a2ed442f8201110d027610080ab016226845db80a5176211e40598bad13362f0c2608995178a259c1de84dd0a262abc4e489f5016a2eec1bf809d175203c40328187027a2ebc3a38d3100ae003c1c2c02907090276322876b1a62015c007809d11150dfe05a80b113422edc0528bb108f202cc5d6899b178613044ca8bc509ba08040558649004a003c02b8d310e2e34f44434285911e19ba05ac0b113422edc0528bb108f2259c1de80b3175a266c5e184c1132a2f1426e8513155a271c52c8201015601945e98057050a036c08d89a1176e2ec423c8967077a266c5e184c1132a2f1426e8513155e27244fa8065175216d40c3813d175e09d405a837b8a72164a142c5df0a722ee43f0831f053a0e12100c0ab016226845db80a5176211e40598bad13362f0c2608995178a259c1da83f907ca220c5d48bb509ba145455789c913ea08045dd8bd300ae0eb2100c0650b7603c40c3813d175e1d1c698860900ae16dc00787ff005200941c140ab816226845db80a5176211e40598bad13362f0c2608995178a259c032800b001a0a145dd80ab176a0ef426e8513155e27244fa837b04020fe45d480ad01e209d40c3813d175d0dee097815506f62ea2100c0b113422654052828501562ed45d880b3175a01941bf8887016226845db80a5176211e44b38995178a0a140558bb509ba02cc5d6899b178613041de8513155a271c5b98aab13862e3c55489d117362eec37e800d0016192432288290436215c2f887870aee34846868be704021e94447891f126e238447187cb0ce6347a100c0b1016622b4163866f040206f21bfc9a1176e11e44b38995178a13744cd8bc309820ef42898aad138e296455489d1173619241d6882904361e1c68687170c0a033406b837f053a1e8c18f87e117722f9c2c943ad8ed6182a1bdc0f1030d02ae006800b07ca217c0b38351075e0eb422a83010efe1e0c3df8bc90c0e1d1c066850d082e0b441bd40a581662eb4058864915be2ef40528ba907622eac055809f17720a14683488b8aee215c44343b18c9202cc5d680b113422edc56f8bbd014a2ea41fa8995178a01946548bbb050a028c5dc86b517a600ec02a805100ae222c45484cd09ba2ed442f83b0915334cc4cd8bc313422edc26089670a2a2ab44e38a1503fa07ec0cf88a89117177c4458545043522a669989a1176e266c5e184c112ce145455789c913ea2aac4e18b8f1552274451a81e3132a2f1432480db1a7e001c6a08baf11521d1c50386050c1626bc2e8821b1a7a2bac15f87a50cfa190c44788ed0d92247a6a0c2090262061c12e83c30e2e2ed442f860a9a7f) (ReplayFast.packedGroup 6 0x2eba0c9c193175106260c48ba885032eb45d58281177d0a2e5df828b1755266e4ff8bbe92a7254c5e247678ece2efa492c92517851db63b68bbe92ab25545e24991978a2efc4c88bc293272edc5e289931785263e5e08bc5131e2f0a4cccbc1178626745db499797822f144cb8bb6932b2f045e28995177d22ae5e08bbf13362f0a3b9c773177d21d65db8bc3133e2efa290c521176d1b1e5db8bbf13422f022bdcbb7177e26645e245238a462eda1afc90911550b4e2bd81e30d8d0b36182835f0599089e1af82d2825b0d7c113817b0b7604b2093c2270b7605ec093450f976a30a45d4440b86be0c140bd88750a1e102a094c22706be16ec0bd8128852f089c3ab824302f6143c14b429983c61d5c287817b04860a62149c2270eae078c121817b05250a6e113875702f6078c287829a90e330bc5da45778af615da2bcc5e10af10e1e1c388750bc221c2437c38710ea24c44374c17978a305c5da46078c0e2ef21d5c3ab176915be5dc856f17752f262dd8bc9177924164848904979717845e54873870e17844988872920f24c4483496592ca2f1261bcbc5176a2ef461b8bbe8447089c1114221844e090c11041bd844e078c0de42958eae089c0f1850f04860a52619cbc3178a30cc5da424184822eb21adc35f06b5125624a8bb286eb0dd45d9439d873a2ed21abc35717650d465d9835117690d661ac8bb486ab0d545d9435d870e0d72496c92d1785249e4938bc2874f0e9c5da432186422ec2191c32317610bc65da82f117610c06182830087430e845da42fb85f62ed217bc2f717610c0e1c3830285f30be45da42f585ea2ec2192c32517610bfe182838705fd0bf61c3830505f9077e0f1824303bd07860f181e083bb078c12181dc8383078c11381c08a072f142818bb4915f2424457448983c6143c244434f976a0d3c5d944fd978a13f45da450d8a1e24c4121850c874b0e945da44ef976a13bc5db44f3976e13cc5da426184c22eba4abc9571789147e28f8bb68a3b14745db450b870e143c498850a8a130e1c28782430a11141e5e28baf0a0e2ed2280c501175d13fe5e284ff175d13e65db84f9178913de5db8baf09ee2ed2148c2270a1e078c0bd82908c07180c5de460b8c162ef261fcbbf178a2ea45da8c3f17792f1e5d48bc7175d15262a48bba8a772eec29d8bb897ab2eec5de8bd5177115162a28bba8a732eec29c8bb88a8f151c5dd45418a822ee229ecbbb0a7a2ee229fc53f1771150e2a18bb88a9716ec2bd854a934f21d43ab89310a1e269a613cba9184e2ed2616cba9185a2ed219ac335176108161028baa8b2f165c5dc459b8b362ee22ccc5991771164e2c98bb8873f0e7c5d9437d86fa2eca1c1c383176524be4978bc2925724ac5e1438187022eca292c525176d163e2c78bb8812f2ee404b8bb081532ee45d480a917610ca61948bb081432ee40508baa814f2ee45d480a71755314e6298ba8832b06545d440b181622ee2047cba9011e2ec20ccc199175102b618281e302f602b2057c17b03c615ec0574405860a143c1c3835f10ea1012168c30505a10b3e182835f059d02d6182850f03c602d22e7c5cf177517462e88bba8b6716cc5de45b18b622eea2dbc5bb0b6d30ee2f08c3b176916e62f085b88b5f2eec2d78bbc82570d7c11385bb02550496113835f02f604920b8c387048605ec0b84175870e090c0bd85e102e9099e1338bae8c1318245de454f8b76153a0e1c1e3038506fe11381e3037d15362bd854c83b7076c5d7437986f22eca08ecbb3023a2eb208bc1171759046e5dd8ba902362eca1f9cbb317620fcc5d443df976a2ecc1ef8bb087ef2ecc5db83f717810f865d98bb707c22ed2090cbb302422eea089cba902262eca1f1cbb317520f8c5da4179870e1784121817882ef0e1c12185e102f605da203c38710ea143c0bd835f080d100e1c3850f060a05ec1af840288130e1c182817b10ea143c204419b83362ea208fcbbb023e2eb2087cbbb021e2eca084cbbb02122ea208acbbb022a2ea235fc6bf1759174e2e98bba8bab17545dd4703977e1c0c5e1470b975a2f0c3858bbe98732f0c61c8bbe8e1f2eec3878bac8e1b2eec3868bc28e032eec3808bbe8ec71d8c5df470797762efc3838bc28e2b1d5c48482270e291c265dd8bad0e122efa3b8c771177d1d2e5e2874b17791cfe5de873f177d1d065e28741177d1d3e5e2874f175d1d963b28bbe8ed31da45df47538eae24c412187528e9b2ebc3a68bbc8ea32ef45e28751175d25664ac8bc484cb09945d7476b8ed62efa66fcbbf19be2eba3a1cbaf0e862efa3bac775177d2f6e5da8ba917b62eca443c8871781268e484850f126221d44d149a5921224c4287875713490fb65da8bb707da2f021f3c3e7176d09ee5db8baf04f62efa1fecbb717820ff45d8440197822ea42008bb6851f2ea45df828f176d2196432886b0f0925861ea83c9022f2ea408b8bb292b7248c490889511de104a389cb7516e5115e4b0845712b51afe5e1871317750f9e5d883e717691ae635f86b90c8d341e041807f17721b0e3618baa9a0b23fc430896092c7258c3a5864692c7182c4b186930c8d340e21381b499eb050467349f7916e22d42b086431a262b124e5c8931122342a062c131018926de03f80ef0992061c4db89f7063a272c52e4ce39126068c35689ba94f7)))) (q (q (ReplayFast.packedGroup 6 0x330266dc3bd076a183c66bc85f110d33562b4860a8a972eb41da842f19da152c1eb83bd07aa046c44389ab10be183c4554cd18dbe1bd4455892e999b18844554ccb8efa2d0c5b38b28998725d445a89508a972eb41da842f06fa33b4065854b07b60f146464caf8fe62d3c5c88b4098572dcc5ba8ba0977f2a14615454b975a0ed4217837d19da032c20b854b06ba1fe4443454b882e10cc217837d19da032c5df8495194e0cbc01280a3195e24b466087a50cca152c2ea4cc19762221a657c417120d329e17982f10f0a003c01887a4991b044c04d8c2f801e0bc41974bbf931e249c47f835d185d2eb61dc83d107922eb41e883b5177e221a5e2c7c911c92f0e45a8948977f2efc217843307a20ee420b89311786241c4934bc387720f445d887a510be22ac5e1860f0a752f0e1dc83d110be18544554bbf87920f441e783b9076a26ac4558bbf1762217c16083350c2a02a2540cb831502104a5e0c1d71a1e104a5dfc3b507a2221a5dec47b04e12ed65d88c04975b263c6174bab84363172432cbbd10ca2ed24b0c9611759115e22b8bc48d732eac35c8bbe9777341c5df4bb3977a2f0c6828bc492c72f144b18bbc8c0b2eec3028bbc860b0c14684409d97822ecc04e8bbe97732f046998bbe97632f046538bb481472ee40518bb097a72eb468b8bbe95bf2ef456f8bb8976f2eec5e98bbc891b2ee45dd848d1779086e5de821b178116d65dd85b517712ebe6758bbe8b772ef42dd8d3081ff2f1407f8bc0837306e45d743af97620ebc5d94747976a2edc3a38bb2870b0e145d942ef97622ed41778bb299172f045da8bb119162eca60fcbc1183e2eca63ecbb319ae2ec20c6cbc1176606345da4c1d977233545d5409f9756027c5d843e587ca2eaa42dcbbb183a2ef22f0cd2f1771090e5dd885b177d05ee5e18bbf19ca2f120b9c17b048617840b94c799a4a2f021d1cbb3176a2f041d18bb0989b2ecc5da8c8d1761311e5d98cd117812ea66658bba81372ea404d8bb081332ea404c8baa8d231a445d54c43977a31e45dd4c35977a2ebc6608ba888472f045da842317792f7e5de8bbb17522f7c5dc4c0b977a2ec45d48c0b176930be5e08bb5178a33345d84c299776336c5e140fd975203f45d74c2197822f146578bbc92bf2eec6238bb889e32edc2788bc492132f14484895f177d306e5e28bb519862f0221fcbc1178610fc5db4c0f98862f125f8cbc118422eca433c867177921ae5de886b176921a65e28869176921565e08855178921665e08859176921865de88611789218e5da8863178924c65f88bc090a32ef44288bc0909f2f144278bc091ff2f0c47f8bc49187230c5e248c5918a2f12452c8a51785229e4538bc283ff07fc5d543a987522ed2463c8c71789240e484893112050896121822489032ec42408baa8bff17fc5de45fb8bf62ef22b5c56b1771159e5dc8567177915c62b88bbc90db2ef45da886d178924065e28901178514165e28505175d121e5d58bb7090e2ec2242cbab090a2ec25f4cbb917d22eea164c2c917650afe5d982bf17610b0e1618bb0858f0b1c5d942c185822ec2162c2c517650c9e1938bb08b2b16545dc432d865a2ec2197c32f17610cae1958bb085772ec415d8bb2857b2ecc15e8bb086670ccc5d844839762120c5db447f976e11fc5d84bf597622fd45db4c09975631345d44be79782306c5d445db8bb62eea2b6c56d177115d62ba8bbc97c32efc5e28c09176902465dc8091175102565dc80951755024e5d58093176102365d5808d175117ce2f98bbc8bfb17f45de4153976a054c5d44159976a05645d4415b977a056c5d44155977a05545d4416d977a05b45da4167976a059c5de4151975205445d74163976a058c5d74169976a05a45d741579752055c5d7416b977a05ac5d74165975e05945de415d975e2ed40ae8ba884c7098c5d74705977e1c145d646c197721b045d548c9926223223a2cbbf178a1d145de4565977a15945dc45ad977a16b45dd45f18be22ef22f7c5ef177917d62fa8bbc8bef17dc5de45f98bf22ef25e8cbbd17a22ee22b4cbb90ad22ef22b9c573177905865de8bb502c22ea242bcbbd10ae2f025e6cc7d1789217e5de8bc110be2ed20b7cbbd176a05bc5d7415f977a2ea40af8bae90bb2f145da885d178106460c88ba8831f063c5d443e9976a2ec41f48ba887f32ecc5d483f917810fc65d98bb707e22ec24ffcbb319f22ed21f5cbb517820fac5d843ff97822ec41ff8ba89107220c5e043ef976a2f041f78ba887f72edc5d483fb17610fd65d98bc107ea2ec22eec5dd1775175e2eb8bba8bb317645dd49a197722f345dd499f97762efc6078bb88eaf2efc5e28c3517791b0e5dc86c3177d080e1018baa8d772eac35d8bb88d6f2efc35b8bb88d8b2ee45f38bbe8b2316445dc46bd977e1af45dc41e383c61d5c3624123975a2eec0918bb282332eb45dd811917510dde1bb8bb2820f2ecc0838ba882232eb40888ba88317062c5d44197832e2ea2082cbad020a2ea2086cbbb021a2eb2136cbb7175e09b45d64277975e2ea413b8bb684e72edc5d78273175509d65d78bab04ea2efa138c271175d09be5d78bad04de2efa3b7c76f177d0a1e5d68bb7050e2efa13fcbad175609fc5db4283975a2ea41418bb685132ea45d58289176d0a365d58bb7051a2efa4cecbbf17c2) (ReplayFast.packedGroup 6 0x18b4084800f1a8b15a46ac405d832e064c13b899d04e21acc28587610a961c5c07e8d37098209a45558aa9155a2e445ce8b75145629a45388a1516e60174178800f02120334307885f0c11142e0c9899d04e2065c13b86f50236042425e800f04d22aac5548aad17222e745ba8a2b14d229c450a8b7300ba0bc42a5405d81fa036c20a84170a960b546a28d370dee08ec10386b30ec21c5c6aa806100ba099c266850b1ab6179c30785e907320ee408d4d5b979a182a6aac00f06060424066860f0f7e09f26a2c41d1aaa003c0308d450fb6356c2cb85990d0a197c0f14d458d6611ec4728d4511cd356e31387db0b2e174430d827c9a8b00ec1e28d450ec218b4313861b0e2e356613e8d578ba2165a6aac6270211351606d86f70dea1bc408d8c0111462d6c5ae8681170607e40fd89db033e18b4044426983c2065c4ce819304ee03f4134854b066a117c28d8515099a35141dc82f1001e04240658ca10c1e217a6a7c8ed1241351607e8107191a046c00784dd00c2183c5e68d3f8ea2182a134c33508be146c5f183c5020e32320f0c19704e226740c9827701b60a740f084c104d20aec69f881707a2351269fc193133a09c40cb827703c209a435982c10576130437b8985053a34fc3b08b23156a2acc6a78d5381fe221a6a8c7510c11353e16082bb04ee35345d88197110d35361dc84dd0a2d34fe07e87171a7e183c095821b1a9703343044d3f81fa036c084800f1a7e0ee45d882f11a96141c50e4d3f80760b1c5c88cff955611ec28d42c7945629a411e823b06d2067c36a8497018633fa134c4c10dee261414e80fd01b611dc6a686b31a7e2aac5588b91164228ac5348b1f047a08ec3b0819f0e2e1b546a782c706d20dcc24b80c31042087c0848a21001e2d9c13442c7820e0b1c08d800f0c42183c10d8cd49a9f0ef41e48107058e046c0078bb10c42183c66a4d3f8a3614541de83c9099a0b1c1bb8bb1194107864ce819303c234fc6a6c62d0c4e186c08d8109059e003c3d185690b2d34fe0f08197133a064c13b862d0c4e34fa6a5c7251a5e34942d68d498aea1e126a2c37314d22e445558d449a8f2e445344d4588f62f8a69fc109001e0b0421b854b05ee01843c285970baa24bc49689a711fd339619d89cc9653189c08d41e1832e221c4ce82710d6609dc4c58193032e34dc23b83af03c2049c165c98f1355078614e80db023626ac25e82cf131e146c3c38aab155a2e445ba8a6916e60dcc1b487eb10462d0c5b38b290efa22d4096c7cb11c9049e69b8415082e34fc45381270f4a0b1c165812d025609c407e86210c1e003406485970b36217c34385fb0a1607841334127914e00c43d1812704e202d421d81bf8cd606fa093c12d19ca049a6a1c6990d5e166a6a0c6b5051534fe307821a9a6f2b3c4d588ab0c5226ac4438acf115634f43178d369a7b187410d4d37914e0b0469ac53b0f4934ce08f800e9a5b27245d34ca78a3212f423d8280959f2f9c65380a91156263c4438acf09ba34b2698c4bd0a352b3e6538c09115602a435a847b12ce026c04783af0a322ac45908b1f159e1d8436f86210c2a04245d44acf994e302403288ab01521ad423d83af12ce14645568b75142a07ec0e28acf15522e74538898f1a56221c414809b016e105420b87170e4a1ca4390871b10be086c0af850b0f0e229c16087a504ce149c0c9822901aa2eb40cf81a304fa190c2a88af115de163458a8b490f922cb44da877d000e0cf402480430735329e653854a9a5f1c5c392872902be1822653cbe7082a22ac65380a9011e221c3dd83031a5b185442f4d258e4a1ca40af8d129a431a643578598994f329c4434d138e2e1c943054ca7931e329c26e88ab12ce0b541d7841510521eec1818009001a0164030819b1a26046408b822904d61ca4359847b0a322aa45588b9d164229c45cd8b1f07320e4c4a789510ec2053419e86cd0dda086c3c38d0a9a27066c4c784dd1156259c1d78d13086e0aec16084bd02561e1410d85170fea1c94558892d16421b7c2ea8b1f0b2e1abc3b04d13833620a44c784dd1156259c1d78417066a117c21984850a321acc5548ab1173a2c845388b1f07260cdc1be812b1a261e1410d87f50e4a24b468bc6df0ec1344e3c087a50baa33e2653c8ab05e2221c65383a71762066c1608111066a0a542424111820a04440074d118b5a1822653c15d1156066c443885f12622ec445382c1194e183c0844d0f909234d2195c433086e0caa675c4db0a2d2eb615d8cec8a970cbc2178332875f0ed45d6854b075e0f6c1eb83c5057633b45ed81130136003c178832a875f0ebc2a58bad076a33ac15d8ced06fa032c6888335065a343c6464d11975a152c67582bb076a33b41be80cb0786026c19a4d0f804a027c17880ae99d70ed46758d07915626aa675c3d5077a0ebc5d683b519d5341645987c099f3241c4964ceb8c4234124b0c08504e10ebe2a58bad076a33ac67c8d0712c234241d788aa9a130ed44d54d078576336c6768ce581960df24b0c3b5077a25846724cf999d60ed467c83bd07aa341608d8ce499f30aec66d810f19d933ae1da83db07ae02a415d8334875f152c5d683b5075e229c21b8ced06fa032c66d83bd1981336e0518334875f152c5d683b519b60aec1d78ced06fa00b419a80cb024e02a2672cced058e)) (q (ReplayFast.packedGroup 6 0x13ea442c88706fa0afc69e487b8de61bdc0914173910e1b7c3fc843f0de61bdc09185dd01ae05cc1ae475d82460e0234ec4370f42089a279c4ef09e517962db860689e713cc20d44f7993a287424f835a86571ff4253835c815f18a40574305892a0e02149c11d1881098645b874882d3014444240af815e1bdc1da816907a60f3c21f41698dbe02bc37b8261076a0c840b4800f021e0e040c6c0d70bb905a636f80af0dee05a41da818d078e26aa0c6c0af0dee1b7c0b4892f04c20ed4178818d08660ebc195852501260a4c27b418d8dbe02bc37b816912560ed41308305031a106c22983db1769114e5fa84f30a490636178834f09460eac3198bb082d30ed41308321060a18cc4cc83c3075e117400782f1031a106c1a781691915063600782f104c606340b4c29702d1098e1788bb10f0a098c028805b0666114c3e04263993a31f41318377065911fe24a878488bb043c1d1c35107010c860908c40860b09841da82bf19da0df4090810f001e0c8418283db078e0d3c1788bf506590c1600782bf076a26641e183af069e0bc420d830506590c861da8261057e33b4087837d0f0224bc49588a7094e106c1ae873d065a11fc182c29b090109861da83d507960efc1ec8999125e24ac211826102420be41be834f092a3014483885c85f31e84182426199da0e0421b87a1069e125420d8bb10f0a0c1427982f9006e30ec2ec40af876a098405783bf0746221a177c2d1086a0904112826c815f0ed405783cf0786048c177832104c50ca668d81d684c733b41c082bb057a0afc1a7849506a2106c00787850e7a0ccc13180571a710c860918ced07020aec15e82bf06420d3c24a83510836003c3c28c7d08a6016c3e042ef815e0f3c09183c304c20ed45e78bb0815f09841da86df05de02bc23f8bf50906121c1d183bb024633b41c082bd057e0ca419087f906aa129410d8785001e09043dc826d038605d432281df00c502be13083b5015e05cc1dd83a38c3a217a0b9c417024633b41c082bd094a090413f81c30cd613ea057c261076a02bc0918ced07020e8c15d82bd0ff20d7406980d70482176413f866b038502be13083b507762ec4498845d015e0cb40b987a306b6035c2ec40af97621cf4178841b058209fc19a84fb0a9202bc29d41739762217c196833305821e8c20d85d909e60ea413680d102e51176086811f001e0d6c178832d06660b04028841b09e60ea2177c26104cb0ed444342638756179450e4261876a0f641ed83d3078e048c1c08ced069e0d4424a82bd05760afc5fa841b001e1e14279873d04c20bbc19942618f6e0ccc029845c824f061c4f889f517222d545158a3b047a08ec12f81a1033e0824691405d933a049c313805c841f190c15c8af1162a292202ec41d04ee2674138805d08ee049c1eb819701fa064c06d811b021212f45f1800f15562aa45568aaf17222e745ba8b5514d229c450a8a5916a6083c372875d0fba186c31685690596099403c826106321a741314265933a186c13b898d06de220419b8829178e09943a88789907230b234ec2a30c3626341eb8477082a21dc1b0869d0f122f1c4e3886c8f13271c3a8469d8c360f5c17f83930f7613743a88bc684c72674316861b0ad2064c03182631ab1098616a830700c60dcc1b48261100e204c19b8ce507510b2e0fd831d038a0b1e16a8062841f12f423b8be315622c8458f8aad16ea29645558b9114d228ac01d898d07ae036c11e823b033e0b1c40388130f12083c108887b03e21a745788b15165a2a1c3be84130f8e0b2a43dc4bd08ee2f8c4c68ab116422c7c3b0861b0c5a1c5c6a2478995562e44515823d0346067c11d8ab116422c7c5568b75142a2aa45ce8b3b14d2001c4d889b513722d9c5a48b1514422a145778b2d0efa1f1c3c4821f0d3a190c24b87610cf619e433e887b06d230640fd478995622c8458f8aad16ea296436a82130ec2104c0f882cb85be0c72163c03b01b60dbc24b80c3000e26c45b38a21043e1b543b086990d62186c0f0c5690b31049e13b827100ba07840cb899d01b6049c26082c7134a0b2c68486008597130437b82ca858f0b1c26086f7130a03f43598789020e003c5ad8b23156a2acc30083bd19892d6e3b086210c1e1c5c2b48d5a8f1304ac066860f0ea22f3430442c789821bdc4c2847701b6046c08483c9001e146c01d8aab155a2ac45c88b75164228ac50a8b73163e08f411d819d034602d4359843b0ec2223c16386d511c6239c33d831303f6112468e42cb95562e44515823d033a2ac45908b1f155a2dd45b98b8f130a11dc05a86b308761d8444788e3126e247a093c27704e2017423b81e1032e267406d841d075e262c16586b3024e046c08484bd001e146c01d8aad15622dd45908a1514b22dcc58f8b29110e0ebc25e851b15622c8458f8aad16ea2dcc5548b9d17362aac5c88a6910522d6c10d8bb10e4a343c26e876112a2330c37286f11172177c3f48d0b18021e244734b5b914e34d2594c6b3010a1f840fd81fd063e239447384490d02068c1518b5b1a3a2b3e38d8760824f267413b8193032e0b2c093888684d315a4303405d832e267413b805d12ce26344d5405d832e267413b805d16462ad45598269098212f45948ace8a17165c2cc865f0a9d01760c9899d04e21acc07e850b0ec21c5c02e86270c36) (q (ReplayFast.packedGroup 6 0x2a9c4ef4a05954e2812525caa71495299e5538a66941f2a9c5074af1962a2bc2582cb1516252b9e58a8ae695b32c5456c4acb962a2b2a55fcb15157d27ae58a89ea93d32c544f44a0d962a2832564cb49159129f65a48a7c948f2d2452349dd96922772531cb4914c5293e5a48a4e96072d9c6704a9596ce2a52209cb67082513d65b384f4958f2d9c5634abb96ce2aea522cb6714892bde5c18af695272e0c54940079706001a580cb8317012bd65c18b5c95ab2e0c56a4ab997062ae2521cb83148527f65c189fc95872dfc57a4ab596fe2b0a24ecab5093910b655a842c94672ad4519468396421a0a54ecb211539013e590804e94632c845184afd96aa2bf24e2cb5513891ed65ba87b495f32dd457c4aa196ea2a8254bcb75152d2a0e5ba8a82939f2dd44e749c196ea27020bbcb7502ed1fce5c887f28f3b2e443ce46dd97221b7232dcb910cb52a3e5c88a8e93ab2e444ea40239722008a576cb9d15d92a7e5ce8a9e95172e7454549d7973a275a4d6cb9d13591fce5a087f28f6b2cf43da479d96621e7257fcb370f392bf659a879c95f72ce43ce4af996661e723becb2f0ef92bde593877c95eb2c943be46dd96121b72579cb0b0db92bb658386dc8d072c0c3414aeb96021a0a551cb050d052a8657f8682953f2bf4341465b95ea196a54ecaf90cb52a6e57d865a952f2bdc32d464395e6190a54acaed0c852a4e5758642893b2a8c24e4a91953e1272547ca9d09392a36550849c95172a6c24e444b952e112a541ca950895275e549844a885b2a4421649d5951610b24e9ca8f0859273e546842c88272a0c209404f93ae013a4e2c9d5009d27064e9804e935b273c02740239382008a0bbc9c50045001e4d6800682eb05dc0068174984b13b46124a5392de294a131c00d04c534ae23d8d2a94d7207453541bb810206ea2efc3b70bbd33d64248cf4991b0fa46464c27984e057260cc68918312f864388be09b5f1abc6a044538832114a668c6fd19a1340609e8d0097a71c945e94c158d6630525f6c47917d91d1e1f087469a130f5c6844dad87d626aa5f3c98f17cd36ae1fb843e97b70f8c5ed4d038042340a0dfc035037d36a668f89489b4f30742b74da58d76164a699c10d1a65368e38786469b4305940074d9f8cba1c526cec5af0c0d366e16b8d1c9b3322544714d9785ae0c726cac7411186128a6c9c6c1178d364629c86469b1f01440b8492986fe24a40fd4c7d896231f26c6c1cb0e46097a6c5c8b712a13626113832e9a4f001c6938b849a1b1a1c2cb4a3f9a162392515c9691a5a343250dcd810ec2082c1048b1916462e4455a8a2b147e286c6c3c23d04be07945cd4d858d8a1652686c9691a16343461588e49b0701e41508a689b0308ec12e81b11451256e27689690ec2256c58b88b5108a2c7e5ce8b1e946b284c5088b91173a28ac51a8d7f833e08f25cdc1fb03fa07240e381a1033e2fea446c96911192e3e4498c7e965722e44724b1f9736254254cc2430bb12a160488c530b22003c08485d892b725a435987290dee1d8458c8b23162e2c7c5c88ab5173a2c845c78a1b15322bf45bc89231242224444988ed11d6347c685877d03962c94595868316fe2d2459f8a8512b611a4275837f11ca112c18885810fc526de23e837f136d28265b38a0895a72dfc5694d7d82ce003a6bdc09305e20cca535c89105461f5c1b9879d14d62dd45994d2d867a23ac41f894f1a5a0e5a6bcc53d0b2d35de23e831c9aeb22d44724cbd8efa158465e8b269ae72b2c58a8a509ae31eac3be87e3164a2dfc59f4d6f85b60b5c65a4d6d89f20eaa55ecb49157935ae67485de9ad3165c197854b0a7a089a66ec8b319b9359e34281e29acb224c68f4d6391d224826b0c113001d2bc657886429abf1d143054d5d839207ea6acc4870665256e4ad84b5098e104a6aaccdf1a8b05ac3054d3d8fae304a4d4c1fb06fe07f40e481c7000e26a44d68b7f170627ec5b288c111c6225444981b69a732fbc4f84a25843e0d345128b1514c934d61e5807f030d348e1e5818694df2ad45374d1b8e6a097a672c2a30fb229a2662c2db063929a6534837294e32e745388bb5976a0e5a51ac3b7146a29c412e83970732082419e89cc996f1d0c3234c8b896631f619c836e898b0a7c2624a87950e104a61dc5930b36015c2bc4c2d8aca164a60cc68509472fdc66484a3120929a618f8a691722295a5f1cb7f196d27e65bf89f8978f14e42c94bb587320cf46724b7382ca18225adc1cb04bd2d4e38b8602965b164c596859896770b5418b4b2d8056153a577c72909da04f412e4ab389160c7c53bcaad14b32dd452c4a15916224b24e3c5990b361ee43d187848ebf13ec443821b05df1e8c676417381ae16e2057c2ef02e602bc36f862f0c5218743af89c710f627d627d853b04fd271e4d5898f09ba0cdc44388290ff2086c29d84fb0bae048406585f90be217d4007835d0b2e127c252809700a6099c245813d0ea926e65aa8a76936b0afc69a49b1853a30f2442c5ad10010bbe0b986df06fa0e04017887b110a0be4497892d12ce263c26e80af08f214645548b9d173623a444388290eb2253a168c18700ca18bc2cd427f8436221a0b9c43f0dbe1bcc37b887b070233b40b9827f031a0d743c087ff0bb200dc177427f882e1294120827f0066070c168898d8a8a) (ReplayFast.packedGroup 6 0x25ec7158ddf02c21ca43578e150dbe1d845918c971c3a0c82718cc971c3938ae30a8e2b087e38ac1448ddf0022058409781511c5a1abc1418e2f89da1ca44b68761164632fc12f81c9038e363412e84c912b6082c1068de5111211d40d0842d06ce286a716c6f7050538ae0b083b902a225ec27687290d5e38b41358e2b1c0938b6357847b0a3238ae5588c710ec21b7c70ac5dd0bf2221a704c1511c0f26944d54d53867602ec1b7415182a2381c4d589951aa6385408a81091bd603f46f7888701fe213c29d85b90bad37be5e6875119a9354e7038dff1c2a046408d8deb012226ac4c786f703120a546f787271aa638226f7cbcd1bdd354e29d8d529c430a841b94e159c0e05444d08d529083136c4208e149c37136c6c683b11906210619e8841072d36262a58d889c1f0724705c1b703f1328e3f08e0f11c9255618e8cdd11c9055e02b8ba882a3382c08d8e211c3626ac7098229133a263c4aa819b01fa055c0a889578a7a176c2dc87150f06191432e85790b2925567058e2104e2386c4ce86b31356263c6ff82290982259c7098bbd023602a4443885d01fe213c4ab8955077a14ec28d8c671945386e7108e1a9c530af461e4e278a6e07645078ac09c43382c08d8e131c42221c07f884f0a76176c2dc8e2581ae0e0233bc4db077a097412f820d0412082c1d88a63069619dc1c882d7065138867098e0b02361b7c6ff888710ba03fc7108e23932a26aa710c98b0e4e1abc3b08b23192e38745e74e1f89a2135c62a8b6d1181387626d83bd0915385e0af8d509c1737fc7058bbd1c321b7c70e89ab12ce2654709888710ba03fc427895512ae0ee429d851b1c2e2aac5568bef18ca328c06d8119022a37ac11d80fd0122081c133805f0b2d328e13885db0b722f2c06a819b04ce01946514e1d9c16386e70986151339386625f84bd0d7d385e35980a71a85382e7038e0b1c26385c054819b110e03fc427853b1796176a70bce071356265470987271bfe263c25f89670dbe380c5588c710ec21acc05388871a8614ec07f4e15897e380c5548c8903622aac62c83c909b60974106820b07622a545c288fd1242247c40e888919060b5c42383989c0f381c709cbcd110d2d1e1dc84bf08f234f447288e7176a224c4258b470761212e3d6884b101638463f689209c1f02140fd831d088a0b6c4604e0b8dbe37fc08c81151bd6174c2ea8e0b012226ac4ca8e090e2e1c9c5e68ddf0c1138264d5899512ce221c6a1885d1c121d82706c4bd1c062ac46388d430ec1382e7038bcd1bbe3014304860712ce265438b895900c21abc3b08a1d1c132c8c64b8e049c0f26ac30a89949c0b12f4675c3b919d5380e1e486009c030a8418f4dff932e26aa51acd81146a08241058b9a89df1d04323438589de0e125e1cbff1bfa300c4768bc29bfb26f456d85a88ab32c0c2ac84f49bf714e436286470e821dd26fcc599001e15b43234df7810216626ebc0511bad37d641a882f1805098647388df08d209826f9c53b0bad123660e80cd091937c60b680951bdf15a45a04ded801200340924deb822a04240074de98bbe29bc5ac486190ce21843c24de78b2616642e88169091937963b08b23197e2c9e12e825f0412082c0e48bfa8b2313ec2c8853d1bbe2c9a6f1c399063a378652c8a749b87204c1518dc29bbf056c0aa800e91ef2ffc4de8c0311ee190a6eecb751bb71b143ba46578cae14da6dbc5dd0b5e36fc5ba80a31b6e2e02599c6030c1616bc0518b329bb3191c6ddc70d16cd2c2e3e887c5190516462ee8219161617c42d785911b75375e015800e9bab314c048800f0b5e176c33287149ba7314c0074dd18b5e17e404d819a9b9f32ec27d432d89f62ea43d18055065937362f8856519e9372e106872f11da08dc6e4ca3315e5371e39f85f519e9371644488ad15e22dec5438475098e06842164dc391022be45a84dc18be2355a69cc0e9033e061c69c823c9b7f17742c88dbd8bba08642d786c50add32ee19a83330f4632ea6ddc4fb0b3214f429d8539166e078c6dcc00f0f0a1a2c3dd80628b2317d42f887f709f62ea429d85390b22014c3c286471b6b1edc34b4d859b0a36d46db86030aca090c2ee85d7018e00c40074db79b6a17cc3628bd50b2936d602d8db09b0b1cfc2fb8d849b6714e42eb4db18d8a16626cac4e51519338667085690aca3614066800f0d8a257a6c2c24319eb36442eb4ce18c0e17446c24c8d983a0334304876309192a3610584b511de2a325f0c6a317bf22dc47242a995e20ec460182a919612e7612281f497231774304873f04852e0e12186470a8e13ea4c6c5ad0ae615d41218647131a1e125c0cb750c1618242b485650b5e003c1218b7f8a7a13ea5bac73f0486191c5b3c53909f52d7629e85db09f617cc5aac7150cba16525a4cb370b352d0630385d1166e165259ec10f0242003a59ccd570c0d2cce2f985f716662f542cb4b378d821aec3234b3380b215a45998b358a76165a599c5ad0f0a16642cb87c10a722cc63448646965f176c2ee85390e292c9e0cd8c530122003c2d785db0b1e181a592c09b001e1f7c6294b2182da2874030860a962b2eb46264b138bba1824303868d1b45098e1fa8262961702ac5ef41bb88f606ea584c7831b292c1e1dd8cf4954f041c64644538c4e2f821f3c3e708a527b655389ec93bf))))) (q (q (q (ReplayFast.packedGroup 6 0xec08c811b01b61acc4ad443f828a05cc08c811b02a225cc14a843f1c0e1ffa21fcdeb012204546ef839b8ad22d04185cb35043505ce0b98289143605440a281730b2221240a6843f0d6613b44b987290dee1d8459189c9197e029412e820b04122b244d5852107020cdc1cb839b05aa0c2c0548332861711f41858b9a959313b439489730d661bdc3b08b23197e097c0e38d8d16322fbc71780f51c79286e0b982828b2316444d58283133237540cd857f96ba377a0b9c15109da25cc39481450afe05344248173052a029c0cd8e070ffe2b241de8e1d1552286c0d88c8918be1a6c35283971a1e1fc433b4a1b909213b44b987291552286c62f8d8a9593221c5648c290d760e0467687f9138d2b2644385dd01a231e42b782031b9d286e424814d09da25cc3948aa9156206c453f8c5f18e2336412f8d0f12a21d8436d88b90dbe1bc42ee83290b3a279602585ec8fff21240a684ed0e520ee47028aa90362322462f8cd904be0e5c1cc8ce71a1e254436d868100920cf422288fb03ae283c5c5417384d615fc70486bf0bba16740a2815113ca0e043ff817293cb11ec424814d09da25cc39483b90a322aa40d88c8914fe317c66c825f1b1a0e5c1cc8ce70bda343c66186db00920cec2c2c21d0ac22b24511457f828a05442c889ab134a376435f8565052a029c35d819b0b2a14f46ef414594360a3c50d8151028a036c08c811b0516361c6838737097a25d426f847b0a2a2ab435a8e370e262aac5f78dfd1a7639320a2c15112ea137c50d899b0afe1cdc145847b0d6a391468384c10a2a2aac5548aad15622fbc0d88c650e2638dc03d814504ba097c2c28e3e828b04bc0a48145033632c427a806513ca07f408081a31a760ec271fc25d04be0834104820b038e07244de8b9b1112190c0f28e3e9c8b286c14586b508f605442bf8737133625d426f84bd0a2a2aa45568ab10362317c63287131c6e01ec6838dfd10162074723825d04be39142c2c20d0412082c0e48b9b111216144734e478e6e25d426f812f029205140cd8cb117fe019470a88431805391635a847b12ea137c12e825f041a082c0e48bc51112068c71fc6fb153937f639b897509be11ec35a851515562aa45568c590362319471b8e411cae190c7228dd1828a2636104825c8aff15fc50d816110be066c6028b910ee21dac5d4898d0c15361e2bf8cd69b03283c5b6457f943615fc1474d419b02082c1048aab15522ab45f781b118ca361a2bfca1b1a8215fa57ec81d15f915fe6e88a1b02a2266c683828b12ea11ec424814d0e6e13b4260851515522ab40d88a7f18be319412e825f1a1e01ec10586db0412071c4758dfd173615fc2f64dd194360a2c35a8a1b1ba2394a573c47b12ea130428a8aad0e26239c4728893112222d468c883f15cd3746725815112ea286c6e880db023238145568c9705163194389847b1c7e341c4ba8e0515562fbc25e8d3b1c9d38fe0e588b717c216062c0837e9ba3286c683815112ea13b41dc8a1b051611ec28c8aad18ca38fc03d8a59155232247258dd11c8d2b9e601863795ce18da723c97509da0ee423d8519155a319403d84bd0e262aac62c8d47192e39047218e571c8e24a40e588b717c216062c08aa29caf1bac6a74e4b9436392c7294e558e5e1cd44ba84ed098214545548aad0e26239c47288b9126e272c444820b06862a2a729c11b1356221c10d87711ca30bbc27d4e4b9c7e054439787351436392c06d828b1a0e393e4ba8e05155a1c4c5558bef097a11ec7238e4d901620745e281a30df608f25e2caf11a162f146014e4b9436341c71f815112ea38145568c6514360a2c23d807b14b22aa464483b90e5e1cd47238dd1901620746e84e4991ce272c4724dd194360a2c0a884ed110e26ac41487710bba37443f08085063a2ed40a189cc9c8f38145568c65155631646a383b9097a390472186431c8b11ec03d89bd00de24a203dc19f00f607f2721c33b01c60dba720c8930df6248a71fc99b1437185450d4abf8a6e2afc5b04e3d8dee132411d823d041a38ee1048c309c6f072c2a988b71541286e71b8a1b1bd600ec08c811b01b60a243578cd712b7054421f84ed12e61ca437b84c912b61d84405881d16322c5c5f78c5f047a08ec0cf81a3041238e64de8353108a1df271bc61519ae286c08c811b02a225ec7028ab118e22aa462f8aab1a8e0ee425e84df01b61ca435787610de21b9430a88871052086c4a8894f0f0e342c19e8e358fd20dba719c94f1c2a23ac6414e2d88ea38ae0d081fc9c2b25444a78353117223bc0d18e2b199d286e30a8cd71c2a10fc0a884ed1c2a1abc4b98a1b05060a240cd80650e521bdc3b08b23162e029462f88871052086c4a8894f0f0e22e445a88eb11de0d4c3be81a318aa38ae23a81fc9c2b335c0a8897b1436066c70486af1c2a2c8c64b8e1d1812023c14a86bf17513856704815112f6286c0cd87290ec21b7c70a8ba9077a023a70ac15109be019436f84fb1752149c01d808d011e11ec69587e11c3a2ab46328a5919221c4c1bf831d063e163447382db0f32109c2b18bdd15eb2bd45624a1b8c2a38ac09781511bbe058400884ed1c2a0a2414186b1143626646028de599da0b2410d4a1b82a225cc14487291c5a1d845918cbf04ba097c10481c71bca13d423a84c713ca040450d4e1582a2) (ReplayFast.packedGroup 6 0xe5a73ec8ed1cae1e4448f4e519ca2086a73dc4d3150d13de2d784f686130c241b44e79952a323c5a189fb1a0639de1b48373067a208a73aca0703ad38ae2388e2a82c706e40b18ca09ce70adc10f89e386760da222ec8e9123d098e1c08ced064212541a782bb057e098a190c32108ba003a27fc4ff0a0a106a131c2630835040e4f181029ce323bc48f409f801e027c15e83349cdf265c6024e6d89d2138c6674e3f937a32c43218a0b034638fa735ca49057139a623184d70a31399e28d851708de118c2688cce9ccb22cc4724e63866e0da272fc8951cbd39860ce82409c4f11147134af997fe13246018c7315f1397e23988e69cbb0cf46414e5b8c5e051272cca410571394e2a4800e9c9f1d343234e4d912a32d647788eb19692be65ff8c7f18062254213881d15f1392e6a383729c8f1e043bf88729c8b1bbc37186429c7f07f423481d903ed38f601d800e9c6f11bc6674e359016320a717c7fb17ae24b2703c00714992e3e48f8895171d31ce40e8e40977b16c40074ac9910e0cd44f2c2bf0435229650588e511ce22e445b88951396333c0eb821704b51ac62d7860882a329b45574145828a05444ce415d8b5e215c2b3860682a305143588277045209c40a889e5135626940ae81150212046c6f58e0703260174166888712622ec42b7853b0b2e1e942b688a503c510fe4a78ac912a105760a881450d6209dc4f2815d177a09c4359897b0452066c21f80910152314c36f800f110e11740b984bd07921c9461acc730a3527960a889730d6205145de84dd186a046c4f28519077a0c8405480fd033530d60a884dd028a2ef413886b312e60ee428c8aab15522ab45588bef1a8e317c6328c7113ca036c08c8deb097a2b3c6fe8c351c5e1c9442487611a1e330c4a886f7117222dc2ef8af10fd22e2447d8d0b06720a8c1b44e2f8d620244704c30b110d30d63588091007605444b9814504e21acc567888710520c2c3928951117222dc5498d1d13b607ec0fc801501110c2e2b4830a93cb05141148ab118e22ab46328aa918be29fc0a884dd028a2ef413886b312e61ac45678c3500ca024462981fb03fa003c0d18887105205cc392876112a21b7c45c88b70bba34742ce814b13c930d60a282710d6605444b986b1033630d407e87250a7a1d846eac6df09f51ac60a286b11339362e62f83529a9f03d46bf46b1828a09dc0a88973028a09c43588bbd1a9e362c08c811b1bd612f401d8e070792021428d8aad1562319452c871318e23752703c14502ba37ac08d8109022a0464138809b05e201740dc8a1d075224c41ad841909120cca6c5c1511a9e046408d84bd12e635345588c71155a1c4c52c8c65077237ac01d8145177a1abc6c580851bab38b45944d8b9a9e036c08c811b097a05444b98d4d15562fbc6fe86af028a2ef45568c6500f62ac46388acf0e262aa462f8c891a8e0ee430a84dd1bd600ec443882904361e1c70387c91baa1c846c54dd595e22f146ea8a49067a103415b83689c0f23945f088b9116a3752567c6e5159d37f60d186f1047937565e28af1067a294417583929a9f185466b89ab02a205146a786150d5e08a44b989a5110e051461a806502a213741388bbd04361e1c5e783bd1baa37e6556848a9bab1f846328a590e2638b403d81fd0346239c4518b63063e292c15c4d4f828a05443578bbd0452137413889730772146430a8aa9155a2ac461a8c8918be31943898c7100ca07ec7168d2b0346221c70386af12e620a410d87871a9e1d844a886df0dca22e445b8ba9007634726a7c6af12e61c8438d8af1178a29445b0877b067a228c1cb839311c6239c02184470fc20baa56ac6e31a9d283e477894c82e716bc10d853b0bb505160b98145051d1646383892a828b05cc0a285911356283c0848deb01221dcc6c34acd9806210e4218cc2941f05cc0a2859113561dc421f459182a225d426f8173028a164408c811b1bd60ee425e8e0500762aa455681b1191229fc62f8dd50e6e0534424825f04ba25446618399072e339c340820d04120cf456a856113ee32f45628acd112e001c50782af1bf211140eb4df988f607240d189cf15012b562f6863b0b522b545714dd59bd602444d58a1b8ad2255e3b985988b2305cc145814502e6266c68384c102a225d426f847b0b22145403280910152314c5548aad001e0ef40d88c5f18ca296405b837f110e20a44ab8737029a097c12e8d0f12a2330c0e3820b041a23ac5cd86ad11a60aa418f4957935602443b88ba88b2305140b9819b13561dc43b982c789f617744af853901a237e20b9c14502a21ca44b981731356286c4cc859101b6046408a811b1bd61bdc28784c90076024414486b30ec22c6458d8bef047a08ec71e819f0342082c1048671039622dc5ff8a87154210f423484eb150615440ef82c68b23286c0a28173135626640a889730e5210fc2c886df05120a0c359876116462c5c0528c5f12ae019404880a918a6003c23e8887016e2e6c41484e516bb23bc4a749578336143c0ac815312ad286e0a28173143604640848deb052a2d726e7c2d51939361e44389310add2d76048888712622cdc2b74ac99a161fc471a4a1b82a205140b989ab134a10fc35f8c29052a029c35d819b12b7257c287443f934233020b9c43f02e60a22290c3b7176905ce21f81731bd6)) (q (ReplayFast.packedGroup 6 0x166a571c0db01de1c246df463580a626ac757847912ce22ac25f89951a9a2abc64c8aad14b22aac6a38145079e061c09c81330c6a2b8c00382a106d23ac61c483169d5f014c36389aa9d5b01fc1464bc189da1cdc0a083bb1a4627bc4f981b11912317c52c8c5b160e0e64674839712a21a04024833b1b360c7c239847d178134fe0b78d3e9d5305bc6a84e97825e04f46a8405380a6221a749ca951621014e0a280530c3a2f3222ac45506010eae65080590755396e005800d015935f629e8c4382da35f2029cc4300a5394609f813b026a32c45118ccf043e22e447689489ab302c42cd85970d7615e2184cd0b11c1014e66b81450c3a014c72d83091b560514443821b0a761d642c98b370536048c35f8e5080a7014c621c61d02892d5627188ef151d2bbe0588d5890a716b462185d702462cf42b4860702d22d52057cc99030d014e72d8309110e086c29d814500a626ac4b680af134a39b42d785f10b2e164c0328c1d01461a6423e83bf10a61d845918cbf014a042c0fe81870036036c5778e9290a7396c18488871cda16bc10d853b0be2165c0518c1d08fa164c34c80650bf217d44d589a5028a20a402980af0e521c6c390885301b63a4e27d865d0e2a09b2429c3bf030e27c44f789f317de32246328ce903f607141368e97040e088c24788529cdb086c29d8df30bb62cf42b4830b1d26164c0b4865d1ace3aa2029c145026604e409e812f1cb60c244d5896d015e221c414821b0f0e14ec7368ea90b5e17c42cb859300ca30740518699134a11f40298bff19623ab43b08b23162e029462f81fd04da38540d084e309d22a1a756c71b0e423ab2029c065027a04bc008800f00a63a5c103826d01d2270e0cf8237138607f2756c69913f226f455b86430a66224c1368e3f937a190c0d18e3f1d57029454d4ea98bb609f42b48b3c9d4f13b44a84ea599063a940ea8cce9d4b320c68f8ccf117225326eacc891ba93a8e18f831d0546273274cc9c906d20c1c1c84e79947a2e9258ec97313de326462f8b1d0ec21a6c3528d1f1cf2253210acc8318060ec410a8bfe836b2f8c4fd81b49d2b252473cc8cf123d39ce4b989ef1ce6317c476894e9bab317c1cb894f066e23a44004c858e421c6c39484c90dee25cc4f889ef17de3164644823d0476354c64288451276320c48f88930761366e150829f17f5354e448881d124506ce1dd8d53030e322c1b9803d043a005c0d94cdd873233744a84d1d825e04f4727860a90472a540d684f48613051472d89ab110e37544cc861d09ba20a44b983bb043614ec3ac85970b26019434c83090d7e3a3c74484fb08f6122c06d8d3315522ab45578ab10076317c6328a590e26326463881fb03fa061c09e8133104625444a78761117222dc32a86cd1a39208e4b9871b0e42366c4de8cb10c86282c32c8e988613086c29d87590b2e01944b983bb01de12f4184866d1a991d662b285f1185237ca184c973097a35345548c5f1556351c077821b0f0e1374414812f027a1d641848cc312a2253c45c85df0fd22c0c5a188228eb3086c7488e891b821d346144309826604e44b984bd1a9a2ab43898aa919122aac6a38bef01de13741dd84790e421c6c4b987590eb608f474a8e790cb206bc0d688e711c632c445c8ccf06720c241c94e9b87323a2e4dc8a3a9ce725cc4f889ef1932351c62f8b1d087e1a943b04e6d8a7617ec72785f50b2619746f94dd5828a18747398e5b110e051410d853b1baa01fc0328b489bab396c443821b0f0e39cc4d589a5105225cc0a283bb1baa03bc37b84c91cda348c4f889ef19322fbc62c8c8918be2c7411d823d1d161ca427687610d4a0d4a745c6f7105225cc64287610d6609ca642cce919ce132437b89730e361c84444891f127e2ed400181ab190939b626486f701de20a44b983bb027a04e40998e8b0d663a6c3b08b1916462c5c5f780a518be39b274dc6b309921bdc4b9871b0e423a6c5168e949d3f32c45ec8a23112639c410f4dd5843614ec3c389a5105225cc1dd8e9f1d1e11f4359826d0e5213b47508c6503fa069c4f78b17030e1d8406d8dd4834f322462f8bb5034e0d4a750c3bb14ea27cc5da80eb030d3a3e10d853b1d2634cc0b985db183a3a3a74fc9a5027a09b274ec6ef0ec13a6e23e8c6514b21c4c0fe81fb1b3626f465886431416224c74cc1d91172238a6cdc2a1034e366c18b4e93812a0c2a739c1451ce6019430e8e5b110e086c29d8e890b36165c32e8e8d8aca191a739c1450c3a396c443821b1d123a4406d8e8d1d3234cc26486df04361e1c4148973028a0eec0c389f113de27cc64c8bef1a8e32246328b1d19ce3a4c35987610e521c6c3908e2d1a7237f411d8a95191e28845208e729d33025c1854e939cb6086c29d80b116913a364b98e5b135626944438e911b82036c10d8e890dbe1e1c4148145025e04f409c81331d1a1acc749876116322c8c58b8bef014a317c3a68da3099239b67168dfd1a9e0d4c6588e6c8e9b1d3456f4e938d66036c36f89a50e2e1c6c390827d15be15a46d184c91d2a28b46328e3f1d2600440e2800f01923a5e28f82669d2b37f46a78bfc9d2738fc0cf81f69d23086c29d81730bb6028c747c5f10b2d3a360a28e8b827a09ca744c53b1be613ec6e0cdc11d0f16bc0514e85869e0e02741c4d90a313a061c08e7f866e) (q (ReplayFast.packedGroup 6 0x294c5558aa911261bec62c8c5f123e248c42188eb199620923b3c4c1027e1cdc26f83c3109208fc55481b11912317c643825d072e0e64687895100921114105820d041223ac45b834b14c2282427a8a9503ae01cc37d8d388ebf014c3b3870907121d7a3b3c76719ad27d65f182dd13f11d9e0a280530d8e017c1e1813d132a137c455823f06220e243b38887155a29645548c89078620a410d8397066e30f414e82bf08f2020c761476787123adc4fa4389828a1d9c30c838919ad350639f8cc1813a191a3b1c2430ec615cc30543898ece014c36388ab0622048c26080db028a017c4ca84df12ce0f0c09e851715522abc6448c99030e01940418619110e20a410d8399057e0e223b3c14500be361c09f8053132a1cdc66086c711560c4409184c101b6137c4b3888710522ec43c3853b0ece1a64361847b0a2a346437d8d409b0f335c660c0530d8e22ac188812309822cf406d814500be265426f8967078604f428b8aab15522abc5f781b1191229fc62f8c991a76061c0328e0910921cdc0ba8c8707320e5c12e8d0f038a0b54105820911d6018c1a5855114ca17b456c85a880bf017c75e81451b0e13ec660861919ad361e0a28d870c32017c66b444d889a12226c3c05f00a61dcc3b38cc18a7633023b3c311167a043c6c380570b25017e75e80530d8e388c23d8145132a259c18883c309ba14645548c8900be048c3b3875e80bf051475e805f1d8218643afc3110ebd3b0e3f0831e9d830c4475e805300be1b1c0a283c31c4611ec4b3899509ba14645548c8913ea1d9e0a088491d01017e02986c7115613040a283c31c4611ec4b3899509ba14645578c99155a1c4c5548c8915562fbc18880db167a00ec3b387731d8605044248399030e0e5c16a8065010201fc039854b06661664244805f00b610f42268267040e08d40d081f11d813b0e02980db0ee60c4459e803b0d8e22ac26081450786388c23d8967132a137428c8aaf19322ab46328aa918be2aac5f78ec301021ad40dd807b030e07ec0d1813319623b14443882904361e1c70a4ec58cfa0ec437586d504753b0e2b48eb31aa91d9e02986c7028a0f0c711847b12ce265426e8519155e32641888cdf0ece1d0c0a08647030e027404085390b353b0675f8a4d05d622d43d588e49d7f001c1a08a809d7b014c3b84ebb91d63ae63f589209d6f014c3b682430aca221c759c21b1d5f14ec2c94e2380a609d2609c5650a763692188c0531c460c444d541cd937a073462a432d8faa304a188c311028a18641964e65827e09d265ac2c306690cb619688868b4b04bc09e8cdf0c110e2616a832e865b0c440a2832d01020194757896700a622ac25f885f1a9a2aa464484dd07120f3c3b8828110be086c42b882900a6051475b87a3065e0b542d28398865b3abc4b38053115612fc42f8d4d1556086c3c388290622051419687c9196a036c07780df01d63acc38485490bba16742d7800f007626f43be87f3867a202c47587f2996b3abc4b380531156217c25f8d4d155e32640a283cf030e04f4137805306223abc45584bf12ce217c6a68145079e2abc64c8187027a04cc09c832d09ba161c414821b0f0e2aa462f87c9196a2ab463282751a5601ec0d181fb1c6632c433e8a0b03b2347c45c894a996b11bc23188d5196a252a196ceaf12ce014c45584bf10be35345578c99155a1c4c5548c8909ba086c3c38829071205141e78311065a399406d80ef01be03ac75987090f4615242ee85af001e00ec4de8eb9072e0e6419e82d50efa0cbc45a80930d6a239275cc13d04dd39961c48eaf12ce014c45584bf10be35345568c91155e32641968713028a0f3c0c3812f027a1dc4137805319be217c10d885712ce0c4475b85270a92151475c85af0be2191c00781db04ea1dcc35a8e650d2d3ae666f827d0aa2163435a82749d6f05142eb84fb0b5e37b45db800f1d6b0b0c65dc32f066a113c181432d90be214410d8eaf00a605141e7845f17722b6c06d80ef1d661c241968cba95b7061c2d2c13d04e90e260298d070622051430c83110fc2051475783cf08f212fc3008aad14b22aa46448389155513de27b8608871305141e7831101060c7c15182a1063a31644b784bf19ae221c26e82d905ae20a45da8133071226f47518d9b15b6202c47587f316aa18d42d24e4791d624823fbc13d09da061c75089ef18ca322403d8bb48f731b7c38484c911191b3e03281868c6b23b43678920862318d40a28eaf00a6221c4d58967132a22ac25f83110f722ec429d87f69ad31b142cd47f78d8a166c051877109f603342eb47b990520f3c26e8d4d0282391c5548aaf191229fc62f8c9907320e5c16a833b0fee061c0328d690a960cbc3dc82270012257c703c6b70af11fde0a0882901b603bc07587090bba16743fb88730f4e2f4c4a885ed117201346c2ce0705d50c467578053135622ac4ca8887105218d40a28311176224c429d8d849d67036c077870909f536163b884fb15fb175c06685b8862312fc1e78601155e32645568a591552322423c84dd02822c1c1cc839719d20b6419d8d9b1b0a01945dd80750622166c5da852711222bf26c2c187063e03ac3eb8bb499c336146708b8095c71cfc32346359356014c443821b0a7618d474482430eda30b231ac14500a6221c571821b0a76335c31a80651776) (ReplayFast.packedGroup 6 0x14c01689ff01260fbc3178a6f0ba617442d78bb70b2d024e029802d07da27fc25f83ef07d6220c06d83b51c062abc64c862f02ba34d40c38df100ca34cc0498167024a2cdc4af409381b6259c029802d07da0fac1f789ff097e18bc4418e03155e32640ae8d351be234cc37b83b5030e01945a081950aca182438b809282bb0574699812f00a600b44ff83ed097e0fbc1f58e03156231c45568c651556351c23c89a51106259c06d83b51be215a46f786b300fe182c30381310e2e25642e887610b2e1bbc371805512520ecc1508e6282bb014c01683ef0c5e014c01689ff07de37b409783ed097e0fac7018aad14b211e44d28883076a062c0328025024a02b42d780cb02ba123430485d50e2a199c4ac89530766221416a8785062e0de614e87a4831704bc02988831672014c01689ff07da12fc1f58e0315562fbc06d86f7047626944418967032a1594754824d01273644706402d80a6259c06d83b5005a0fd408d83f70246024c0a0818b132a22ac3b3847919e22abc64c818700fe09d20c5c02d02361874049c02d0236014c1fb8123167a0fd4441896701b60ed40498995115611e426e84c10a262ab45578c6514b21c4c64c818b030e01940418ce0831700ec4b3813d0266355413a856900fe1ad403d87e11c5a0cb45ff8e6b063d024e016811b00a60fdc59e837907ea259c06d83b50126263c26e862f091615a45548aaf18be32640c5818700ca01fc59b8598831715a44c780531106259c0978d1d1a26181c3868539178e19842d68597125a1e9402a88e90f0a34144a64093805a046c02983f702462cf41fa888312ce036c1da887b0982269431786010ad22abc5588c9918e2024c0c380651a42165c3b085d116a5024e097813d1bdd00b6029888303161b1c4ca88ab005a065c42484bf12ce036c1da814108062b9c699810d00762f4c63c80930c3231ca63cc1411092137428b8aa9155e322462f8c9907320e5c4218951030e0cec45c80731b0931ce26e86c30b3615bc2e882751baa2aa46754bd395ce2f4a58ec4bf09ba11ec28b8aa9155a2abc644871319320e641cb8187067601cc5ff8cb114a20ec444988e3116a22e41754ae78282212425f84dd12ce145c5558aa9155e2fbc6a38c591912317c64c87f3160e0e641cb8187007e0cec57388431a1e254447688b9116e0bac5268a9318e62bda573c7370e561cc457380731962288c1d8821f0df608ea573c73704e900b6029802d032d28fe02983ff0fc2137435a8ae6914b0cb451f402d83161b1c45584bf132a1374029888312ce036c1da8b1d1aa2332c4b384dd1a5a036c6f6823f15522ab455781b10e2632640c3806519c2020403580770b16162463c86b904ea1dac12f8d010c12071410485af19620494452802d08be08126a8cb1d03161b1c45584bf132a1374029888312ce0ed4097813d027204cc2d28cdf0b3a182c13a819508f606ec35a851715562aa4556838918be1c4c196826f0346067c71c4cf586a632164228c02963b062c36388ab097e265426e80531106259c06d83b5163a32146f68ccb8502145c5578c99030e01940408ce0990b1c5c26e80db1a6608fc5548aaf036232640c3806519c2020403580770b16162463c86090d7216bc13a800f1caa117c237846304f200b410281c504ad31e6063817104e92c7638b818b0d8e22ac25f899509ba014c441896701b60ed4097813d027204cc2d2860b032a09d423d808103761ad428b8aab155a2fbc63281fb04de278e0d1819f19623b120c5c0530316065a439cb8911f5062e30e818a8de31f5c151879c8317014c439818a8d9f2b3c3b086f11a1620fc21f418b8d9e1d7c02988830316100c5378b3313c605a42cc85970d0a197c3234a6f8aca06546148cf493c72ce474386068d9f014c36788738c5e065a367c75f134a12fc029888312ce036c1da818b0806278c4398b330ea21d2c6758647155e14e464c86cf0b2d21ce3af89a500a6220c0c58569032a34cc14b8d330ea235445b9887293c7014c441818b027a3a5c3a88195166521ce0b481250a7a257c6cf85d6904b022c4ed89fd000e340c4f147f3867a202c1b741958ad234cc2b2856700a6220c0c585d30ba216b42d787850c8e04945db895f005e19843d2418b831606546f5856916711d7e2918052871320fc3f942ef9126196a131c72909da1d845918cbf04be2c5c62f89c9163231646968d5305de098c5da8339112a224c4228ea4862b211464f431185460dca177ca6f1d31017e26486f713e2321462c8d5300bd098e177876116322c8c58d8c5913921c4c48f8bb5126a098a177c2ef176a211441f89411276300c48f8bff17260cec389839111be0c3c47142ef94e629d462c8713123e24dc131c8df062a238a0a2c7cb1905017e4f88c591ce6211458e405393560c44029838904c61c2427d805f110e0bbc5d8405f80a626543af8849028a1b1c1e183110712098c38485dd0b3a017c09f873709be259c4438c7910e61e9c4128ccb08f6146455481b1191229fc64383990bda07240e381cb05d618646b9cd730ac1332e02982630501282636180b10b3120961e1813f09162aa46448e8084c70514188896700a61b1c4ca88ab00be1d7c3b38389110e098c0a2831112ce014c36389951156017c3af876717621e1c41484c10e6e137c1ea84790916)))) (q (q (ReplayFast.packedGroup 6 0x20a41b0882312d2017c01680db00a60ed45158a3513fe048c0a084dd0ece08fc13a8aaf17e202ba51aca2b007625a406d83b51bda12fc13782810e5604fc26f8517155e326469a8c7907d5208e1b0882912d2017c01680db00a60ed442f821b0f0e1d6451584dd146a0fd4091847901061f8424584c115562ab45578bef18ca1c4c64c815d030e3464623882304e928d606d8ded097e35341378281155e04f404080ae94570fdc6f682868eb3086c02f85690a761b142c943618eb218641b04859853e11cc18f43618eb234cc59e84c91052017c06d8053076a0d84395888507d621645d8853b119201940dc8e6509191cae4b483b50e6e1cac398827508f6146c5548aaf1912326451583eb0bd234d2515c969076a050426e8403072e0e640c3833b007e01cc58e89bd0d5a190a1b0c05f04f61cdc1b04957837223262cd8e070b2d22162648969076a050426e84031a9a34b45558aa9155e2fbc62c8c8918be32641cc894f12a2330c43d818711da22e445b881d007e0bac7208d2886c313244b4805f01b6014c1da83fd07da09ec756814109da2f046918d2d0f961f5c4f889ef0efa2fbc6a381b11912317c69d8c5b160e33a41cb83991ad62ed41a989510d02222462a8361061e06b44ea47599a662cf42648053105225a402f80db076a217c10d8787024a1d6441ec4dd1a9a2aac5548bef1a8e317c3f9883d10f725a41a9894f12a2330c37d88ef11721df411e81af18a920f626489691a9a2abc64c8aad18ca2aa46448aab17de13744118275027a061c6738397073201dc2c5803f0b120cec72a8cb108de118c667482389ba020435a8d2b08f601ec0fd818703463b143b1c139026632c23acc05f00a6086c092878710be34cc59e882912d2036c1da828d07fa020435a847d0fc2338c3ac827b08fa132409e84ed14561bac51a47599a660a3423e808112d21f846718787167a132406d827b08fa1ad40408969027a13b439a872f1a6a3a844f887131a8e1fcc5e241259a662cf429d8d6902d2009409285af1be6090c185c73f15bd017e02981970c3a017a14bc85d18b9017e02f885f052d098e48f88e1116a347a02fc62f00be00b40298263024634cc201809718ba1874185474f91d224aa131c61d04c51c364bd8d4c84c7017c330829b04c51aee12f81c7164d19865e68297805a3172131c05f005a098c60f84bd0162198437b80db12f635345558bef047a08ec5588c71155e32645548c8918b2351c26e8053076a3174414821b0a76350c56787610e521c8414b818707320e5c00a803f067620940d78e9e852f04e409988231442087c20783391d3e00841b4426380be014c2018b3d052e098a02fc61d00bd1a1e3a78cc88737317407f88550a76165c2cd86870af1017e01682d10c5e0e6c02f805307fa0fdc01680db0d7637b435f892b125e23a4447826d027a13b469a89ef13e6317c389872908fa25cc35988e718c2253a35dc02d0372198662e821b0a761d642cb445988ce365a1cdc61d00be18bc0168c5d06b7086c3ac8c131b26191a02fc62f00bd0b465e68c5c818f031c0b8426382d60d6a049c51d04cd017e30e8093027a25fc02983fd07ee00b406d83b500be1acc03f847d1a6a27bc4f98c650e2607f469e8c5d034f20a45e6872909da069a02fc05f005a3a3c62e405f8dee014c1fb84c9012604f44bf83fd005a036c1da8c5d179a086c276853b00be348c168806900ea1a641314093812609b21adc0950735024e30e805307ee37b41fe82730372024a064c71311c9024e0168c5d043614ec2cd85970d0e078c32e8dcc80bf13244bf89f100be351c3f9402d80a600b41f780930c32014c01683ed13fe0d6c45584bf07d6265404983ef1106036c1da8601155e32640648459027e140669a828088b3014c1da8883005a0fb41f589ff07de024c1ad8995115609bc064c4bf0c022aa462f81b112ce036c064813f0e6e137c643848d04ba210c01e8065177601d4104859b17fe149c5358c0311d620f44a740c9897e18045578c9901b603240978d3504e903266f682750372255c6f68275037202d436280c88373009405640c99bda257c2cd81250a7214ec0df80cb019232dc1af82cf087606e41d982670f7e1164180435b80a600b41f7861d0125043604a86bb0ada1662049c053005a0fbc4ff83eb07da220c06d83b5012622ac086808306b6123625f866d1c050d6e01680db0126014c44183eb07de04340c58d3300761f8404183ed13fe22ac25f8479132a259c1da835b09be04c47018aad14b21c4c18f815d05420a7c6588a01036e34ac140435b81b600b4049805311060fac1f7810d04de062e02983eb0fc20fbc04183ed13fe22ac25f8479132a220c4b383b519e22aac5568aaf17de319452c8c910e26326418f831d1a460a841518045025e05740ca82cd19be182c2a8818a859b34ec0988bfc832b1a7c5ef418b80a60fac3f083ef01060fb423c82750d6a2f840fd8e270b19057644986a911cd04366708169004a323405685690ec61b146f3409380a600b41f789ff07d6220c049898f0c5e29bc0ae86bf023e34cc0868de702da182c30386850ba216b432385970ea6198402a818b0f4a1e143e088c9083214041ad83b283170b3420b8cf882bb014c01689ff01260fbc3178a6f110637b40ae860702ce05a46bc812482bb) (q (ReplayFast.packedGroup 6 0x122c5588c71155a1c4c52c8c651552317c6448aab18b2100c23c802d1052086c0b98e6d0f0e14ec2f885b10b2e1d840328c1d0e421ca40fd83790f9629bc45c8937119a247c48d84bb095e3154543877d141a1fac0ec8139072d29be4718d6512950de6473831f111e0de2492c02d1d2231720d3c035034e3172136cad91805069e02983fd07ee25b436f802d076a086c0b987870a76176c2f885b10b2e164c0328c1d0cba11f438a89250ec22c8c58b80a503fa09b409e81a6924b1ca4136410d821a191c2a385451a92003a395c5db1afa1caa429c56d012216623afc8ed041a1b723a9c1550b5e1cae5978b128d9f159c2b4800f0a7a214c3c282c90e2a16d633387a485ff16bc2ed86650c8d00d6029888312ce00b41da875f134a00d41f589ff07de18bc23c861d1bb2159407e82ff0b621a4427d82190a7a14ec3c2800f05f605b42da860a8d231b7c70c8c348b631acc60e8d2085ff1ca40b78d1281fb059c6ce403581fa1854029802d076a220c3af89a501fa1abc17f83f907fe11e43f085b109f608642ee85af12ce13743a9810d09162ab438988e511661b3c00480350a9200ac3c2872b0f82021417e844f0d22064430546cf80a6220c17f802d076a1d7c4d280fd0d5e0fe41ff84790fc216c427d82190bba16bc4b384dd0ea60434692848b156231c43b08aad0e26239c32988e5116a324452c8aa918be2aac6a386710c8a149c2a6800f0f0e00ec3678925063e163414f8563142b2bd44514925810a09aa367c4dd097a2b3c36783b101c603d465847538fc211e435786470a8e15140078ddf0f0a15d4305875312c21cac6fc45b192ce1b7c4928c291c3235345568ab114b231c43b08d2f1a4a1ca42e785ad0ae21e143d28271053a021418f42ff8c5e03f2086c5710ae6394c3c240fd8ebe13744d280531106259c01683b51b7629bc2ee859d021a1c94424861d07f20ffc323867101fa38740a68aa90362322453f8c5f04ba097c1cb839919ce17b468788430db601243f8856111f62c0456240fd9b76177427d853d0a76043432380fd1672212439284dd09162aa462f8d0f12a223a44598a150b6216e400787830122076c17f80628b6300342d882fd198d285620a8a14967315ac2b68bbd0f09043627d853b0a7a17746dd84dd043237642d78565001e0434359847b0a322aa45568aaf0362319464c8b45176e01fc59c81fd030e006c66c8e4f1a892ede2b28ddf0122182c3428598968b14ec3c28b3305ee16d2537c05314de2d1430e83f8968b29bc392875f134a1afc36f89671c3235345588c710ec21acc30e8b1d8ffe09c2537c75f134a30a433886bf0dbe014c0168dbb09ba220c4b383b50aca2d141fa83f909162c745548ab10362322462f8c71176e1ca43b086b30d4a304c33b87e5107e29ba5dbc5651c9e180c2e7829b1b492d162b286df1c3235345578ab1193231c45a28d2516bb1d845a9c6b3014e34825a2c565076a100c58e80ef1666061c3428b4180ca166259cc141163a16b42b38784963b050468e4b0793e227cc1c487131c912bf647788ed0e9129be66e87848de3224440e86f082e31594305860301a205c42e780510b2d138e2718b5c946b234c6d44a2b863e0c7416c8d9a8d8300b438a85390d822f1c2f785da92af2cdc6d346618416138412e40af89921fcc69d8cb280bf22d445c82ec805b00b402980af18ba2f3402f8619032d017e057802d00be198462e884f01fe2f343838a348cc3014c33081968cdb02145cd46618cda02bc30c86609263146c464c47b04e919b6016866d18b922165ff8b89180623f43acc891123919b6029819700be02bc330885501fe14ec427885d01b6014c1da81410eb2260433683f50246043c23c84c10a362abc64c818700ca2eec2b7466d80a6017c057866110aa03fc29d802d0eb2260442e814101b60ed425f84030cda37b404b8709133d19b66ac88c908f60194336851a8eb30ff41468a2b12ad02be02980af032d0496474888f0cc502be016805f015e1c1c0298759024a24c430c8884926325d406d83b507ea27fc26e81411256122c4748aa9155e317c64c8d0f030e1c5c5dd8774910b00b402f80af024a1d6462e870700a622144988bb1146b14ec57e488592ea0ed426e8885194e3532442c1410e0e036c411caaf1932061c032899e824b017c016875912ea02bc62e88290e0e036c02983b510be086c09284dd0f0e221441183f508f21f84245892b125e2aa455688e9111e317c389894f11ce1c5c34c8774910b09bc140813d08f6020433685189047137402f897501b6014c1da84bd0a2e2aac5548aad155e351c6448c650e2632644118275027a339c1cb8399030e162c2c4833b067a00fc03b8bff1962300c45a82e51c6e2392411c4bd00a6100c1da847b0d6a020403d81871c5a04e40998bff14922d1415b8e768eb300b402f8c5d1052036c02983b507ee0ff41f687590c321fde0a0828d04f63ab423e873709da061c4f789f30362322453f8c6514b2316c12e8397160e33a41cc837f038e030c19e82db1b360c7c3eb8b03197a2b5c2f686d90b511d6602983ed07fa0fdc016805f18ba20a406d83b504360a343c3847d00fe049435a82870fee09ea092c02d00be317410d8759024902be01680af18b91cae52c871312a90d8625f88490e562212057c053032e) (ReplayFast.packedGroup 6 0xb40298bcd0e8a1dd428e84fb1992197c598443b80320a1c00c805307da10ec1fe83f7076a186407788490fed10ee0a2805307da0ff400c86c707ee00b4146868b08761f8435a827b0bba1674143813d12d211f40778d3513e22c1c224c6eb08871cbc3af443b80321b1c1d0c02d1bb9051602983ed07fa00641fb83b50dbe1c1c38482430ce20e840a080ef099209ec756828d1a4634e44f889f317de351c632823b047a34ec3f98209034626dc1d887d702890e8600c83a10d8e0b421d0c0190e0e090c338805307ee1c2436f83ed07fa0ed4146827b073f01fc4b480ef099213b409e8d391a6a27c44f78bef1a8e3164644823d1aa6068c5da8845015d0d7e2838686859f0c7418f82db0546300a14dc65908562f620b8c19f196100d626a82d70731006601a801902e2263c30a82d082e300d40b8861500a610041ff8479006a1f8435783f9097e26141f78019076a18045558aad1a8e319452c871311ce057469e88e5112a0a6c04281fd03f60c7418f84490d020b6416d82a111822d944fe8af7000e06dc07187f28537014c2008985006a0ffc23c87e1076a0fe425f8601155a1c4c0ae86af07de0064138826b08f2261425f8601155a1c4c4728ab118e21bdc3b0867b1a7a2aa46448aab18b2351c5f784db0e3a2bc41d88b4b10960a6c5a3839901ea0b6c057429b8286051c1268cb101ea08ea0b8c62f006902d64498442806b006401a885d016a263c62e40b580a600d400c885d07de00b430e872b0b5a16bc05a84fb0a7214f429d810d0c8e003c3c282fb11861f0205ac01900a600d41f683b507de27fc25f83eb10ba18044c2861d005a1cac2d685af12ae01fc3598aaf193211e45568c6503f60a6c3898a590b9e1a446d187170aca34fc6ad859304a60e843448d350f8203ac06f878513521f2c1bc40598d1a1a4c5fb4035803200d44c7805302e200b462e80ff134214ec6148199031d00d601a898500a605c41ff83f900b20ed405a84790452053426d87271c3a2aa45568ab1036232243898c7104d61acc3b08d3d0dde1b8c70d884705b60e620dfc6b304d5063e686859a816b00d4029817107f212fc4c283ff00b2006401683b50dee063c3008aab15522ab45f78c5919121c4c6a9857f0e2e1c9c38f87190a0a268427d85390a7a0d7c1678271016a06fc6a7843b0bce17a41cf84ff176a22cc26784d512ca222422e457f897e18045588c711552322437b89850ec21a6c35986a504e2053442045058e2a14e432e81990b350e7e38c871f08f226143ad85e70bd22ed426784d51112238a0c7c059003200b407f8855134214ec38a86450cba30ea0b8c61d00b300d400c8bcd00b231744c78019179a00b43a9817109f614e429e8647176e003a0b8c05307fe006423c898507f20ed40b887170e96368c34886b30d8105c600c805302e2368c2b28c211ab6173c0c7859682e300b400c8bcd0ea6014c0b88d5b0ad21c54007865d18a6257a0b8c18f0afd016600c8bcd18ba263c00c8bcd005a05c42ee84fb043216bc29c853d0a760434323800f0f0a1d2c46187c100b2356a0b8c019005a05c43a586470a72197417ec5db0bde164a0b8c019179a00b43ce817101462ccc2b285691b46003c6cf895e82e300b400c8bcd0f3a00d402984030d9e368c38781710aca30846ad85cf0b5a05ac2cb8593001e00a4344839f0f0a1f0417e84190a0a24144b2439f8f4a22bc20b839e8d9f00645e686cf0c06173c38a865d0b251e762d782ff02e22dca347ccf30d1e257201ac03500a6187420040358032265c168401980a600641f7861d00691b7629d8bb118b90d6e42f8c5c806b006442f803518b9052e0a582d90731024e0d08c31196223e4667401981261854029835b07fe0fe42008093006a0ed400c84dd12f61c942458aa918be343c474892b12f61c9400c84790d7e1a443598b1c803311e426e897b10921c9425f851315562aa45568ab118be29643898c711a1e254447688eb13961b744a888b711ce1a941d88353157a2074151879d063e006429846dd88f225ec3eb88d31d3a34621adc61d012505ce2558a868127024c01685dd0b3a00d4345835b02e6014c20083f9097e13741ff896d076a11e43f086af0a262aac5568ab107121c4c6388e490e361b8c3b0468b805a13ec497879f175516c620b890712550d6e0498035005a13ec62e821b0c5e14ea111c2a3063d024e01a809302e6014c20083f91c3213744bd83ff076a11e42898aad1562319452c871318e21abc3f082230d7e1a443948961063e0c7414f82d9165209c2111c05307fe100423c83f91c3225ec1da8513155a1c4c01a81730fc21abc47288b9032a2aac62c86df02ba223440588a50e361a420b9cc5d005a086c0b9853b0bb617c42cb81a78122374a049c1a718521afc36f862f006a31742b28671005a20a410d835b02e614ec2ed85930bea17e4345829b005a14ec2ed859d0b6200d4492897300a60fdc07780930e5204f43b08c9b1a69024e077807f08fa14ec3c385b112e60ed40498207044612a44e18927111e25143b08b1916462c6c5f78a5f02161c4c11b8d2306f2068c09c8133126e1f2c47b86dc928b03bc03f847d12e61c6c49b8d3513de27cc6448713128a2ed249bc139026626f471f8ac10a65069e31786df006a069c62e84dd12da014c1da8035124a))) (q (ReplayFast.packedGroup 6 0xed44b389951156177426e84bf0b3a084c09e8d4d15562aa45568aaf17de0e240d88c650e2632640358281177202040dd86b503f60cb40c381c701d6037c00d8bff04ba300c39787c91c9101ae25f80ef1a76061c2c4808100ee01ac2c58e4908de118c13c825d047608d412b867d0df62f62109c019005a03fc02985dd043213ec2d7810d028a020c1f5899509ba220c4b3819507ea0ed466f82750c162ee4040812f0a322abc64c818701de09ba0cac019005a36da041c21310be020c62e418b80320e82041c14506c2084c42f805313fe11e407f8019005a0ed44b389951156177427d821909be12fc70185af0a4e2ab41338c6514b23244389818b0fc2020c18f815d032a0a8414f82811a561ad40db81fb11ca16344fd81c7116a2ad42b143618426217c07f8019005a337c0b7860b05a718242d685af049f043427d4213828a11e407f8019005a014c1da84030426136c16983611bba1f84127848b12ea0b42127c02d00323774041813d00a60ed45548aad155e322452c8c99063a0c7c0c382d9003a040c05e824e86c30b4c0a2821309b604f400c802d01fe014c20185dd0b5e086427d8479076a259c4418995115638741338aa9155a2abc3f080830362322452c871319320c7422c831f02ba06540c382d9003a040c05e80bb072e097412b883f0e5e229435a832885a703fc1b0868b01fe014c0a2802d00320d846ee80830fc2084c09e85dd0b3a11e41da84c11302146c5558aad155e29643898c99063a061c16c80dd01d232c4168815d032a0b4a1b0c213027a051400c802d01fe014c2ee85af0b3a086427d8479076a259c4418995115638745558aad155e29643898c9904ce1f840418195063a05740c382d901ba03a465882d388920ec2133c10d16ea1b145c0856f00a22f52109c019042609ba0bac1751559084e00c80ff005a014c0a284030bba09d403f8cdf09f608642d7810d076a084c6ee87750cbe0b4c338868b0d6a1f8423c84c1130218045568c6514b21c4c71581fb00f60c7422c831f1a7a012421d42138032337c23c8053076a259c4418995115635546788bd5001e2ab43f086b50a9205d652c871312aa1e1207fc145003200b402983b50dbe1c1c38484c1130214741098267027e03fc1f583f502ea136c67580ef15562aa4557861917de322464c86c50476061c103806517d20cdc127c67b072d03fe1098267027e00641218671028a1c24383898109821b7c02983b50c022aac5548aaf17de316462f8c9901fe27fc0778d531a6a123469d823b047a01a403a82090536093c5ff892309be1cdc4058acc81ff00641218053028a1c1c384821304ce141426d83b5098218045548c891556316409f851d0ce2260436f829106c201a403a824f01ba03fa127cc5917de34ec11d823d0416082414d8bff1246247c5c4824e86c3014c0a2821309b60064383870904ce14141da84c10c022abc64c8aa919122aac62c813f0a3a260436f818701ba03a407fcc5d105203fc1cc83970f0e27343f88eb884cf084c28e8019048619c40a287090e0e260426086df00a60ed41af826707d60fd409e8ceb01de2aac5568aaf17de351c62c8713193234ec11d823d0fe6061c1058209010201dc035858b0b06162414d8af917fe237c48f8b89116a23f2133c51d06be084c00c82430ce2051438487071302130402983b508f218045558aad17de2964389826713fe03bc3f08083063e057424682a1026e0b321afc0190afe090a133c14500a60ed400c87090e0e13043008aaf19322ab43898a5918ca2aa40d884790486084c28e8671130204f426d857f0fc2020c18e845902ba061c16c80dd01d22ffc6588b6b14160ec4106825d04ae1cbc0eb86b51945084e28e814500321c2438389810982090c02983b50c3a09d423d851b155e326410983eb07ea0504077818700ca020436283610b3215b41cd421380a60ed40a280190e0e260438484c10486147413a847b0a362abc64c8aa918be2aac5f7861d0e861b7c34089ff01de08ec103823d0ce2353c69a81a1025e04d409d85eb0bd230c41098e5110ba141c1af869504cd1a0630e861900a60514201861d02820ed400c87090e0e1304121851d0ce21b7c13a8bf11a7218bc00c86c5005a317407f884f0a76176c2cd8e5b0b7118be0a084c10c022abc64c818701ba2ab452c8aa919122aac62c847913021374424803502960e641cb888d17fe0b6c75d845d0fae300a30ec51d05a2147430e892500321c2402983f507d60514383898109821b7c1da8d4d155631646a9862f0cf720a462e462f898203bc4c0883c8c3b14741ad814500a60ed400c87090e0e13043008aad0e26296463284790486147433889810afe1f84041831d08b20b6430e82750d6a07ec6518d8103b1187602983b5028a00643848707098218045568a59048614742bf808308f21f8418f829d063a0b6c4c0871302ba11645558c590ce21b7c26e888d0f2a098c68f888f0032090c3a1857f155a32445548c5f18ba20a410d894b0f4a152446785270b9e16342a8827d0c2b05ac6d0457f80321b142b28eb318b9147600c87708a0b2604201876689ff0fac1fa80ef15cd11760c3831f01ba03a43ca89cc8317006402989ff01de062a21dc2b903b228345244145828a10ec22e8619003200b436384d59bf613ea22ec0190d8e) (q (ReplayFast.packedGroup 6 0xa5e03f89b308f6076414b831d05aa102c4c484cd09be0b3c64c82d3155e146a169c4bf097a18cc38586310c3e099a167cd350c3e04bc4368a1c852f262423d89b314b22ab4245851b0c6218ac319861f09be3864133c7451bb507664d981d914ba29644e88aad1a6a04f414b821192ea137c24541d980fe11ec4d9831f03b20a8c15089b3027a136c2018187180a27bc4148a7083b30064309835a832b1ab40db418b8e361c84578415d8c5200620a2c9ff19ad04ee245851907ea02c422f8ac8824f15a404b8598810719740f1407788ce0b5c45c8a8280d711dc18f405380fe132407784ed1a46049c4e88339151900b60748d7e803300640168053076a01ac20083f907de0ffc23c813b0fc201dc6d780830516021427d8527133a266c26d814d097a14445548aad036231946488e2b00f607ec2c681c70bc62c9a041c07700d60064016805301062f343a2819105a6357a041c06b0032266c03b80830d160064035828b027636bc02983ff0fc2100423c83ef147e39544ce407780a601ac1ff813b0fc2100423c83ef07f200641da86df0e0e1c241218e19130219c403b81450c020a2c5558aa9155a021435a8bef18ca29643898ce31c560c7422c8ca31a9e0b645b28b6d137a2a045498ebf0422133c47a8a8a828b26043f0847909ba21242898aab155a31643898d5302ba051203bc08305a20064384805300d61004121828b02761ad41ff80850ce21c1c4c083f91c321b7c3f0847907de0ed426e851315562aa45568c5918be319452c87131aa628fc18e845911ca39544a082d905b61ee471a80768107014c03583ff02761f84200847907de0fe400c802d076a259c4ca88ab09ba12fc2898aab155a1c4c0ae851d09f6149c37880831092051652981418e6e2672041c05300d60fbc00c88ab132a10041fc84bf12ce0ed41ff847909ba144c555802d0a3a17742ce8389155a296409d87e10106021431b82ce827701ac00c899b00a601ac2008019027605041fc84bd07fe11e41f7802d076a177427d859d133a136c2888aa9191229fc62f8dfb027605040c5805300d60fbc0a6840109b60ffc00c83b512ea212439b814b12a2210c2f688b70c7615845638ae4828304ec029806b08020fbc1fc80190dbe1c1c3848e19130226747028aab15522fbc62c8c891aa60502071c0e3041208ea0a0c35f00a60fbc00c899d029a100426d83f91c321c2436f83ff076a0a2c6a7867b176904ee029806b08020fbc00c899509ba259c1da83ff08f20fe445584bf0a262aa453f8883005a14742ee84fb0b3a14f409d8849033226743b985990e6e05342a885ec8277377c5c0408380320a2a035c06b0c32020a09ac4bd1c0a24c207fc9751a99020e02983b5028a01ac00c813501060fac1fa819501fe09bc1408141027506ee3f98c8b06de0cec442414188f6136c0a0897510921cdc28c8aa90362322462f8c8704ba339c1cc83971a1e210c0e381c906761b6c175821d15d229420cac13501fe00b40ca805301060fd40778145097a01ac1f58141003204d407f83b512ea208c6a6413b9bf604ea041c083026a1b7409dc0ff005a13ea041c019028a04d403580ff005a014c1da84fb0bba16740dd897509ba020c245826f02762aa439b892b18be23a468741bb805a065600c84d4810714ec29c8975010624ac3fd892f0b6222c209ac1350c3201aa09ac019005a03fc02985dd0b3a22ac4ca896700d605141da8135032a0fac1fa814109ba212425f826f19d61cdc55481b1191229fc62f8c87073217b4421895100921114175867f1ae5065609a8019005a03fc02985dd0b3a22ac4ca896700d605141da8479027627fc25f826f027e137c39b8e0315562aa45568aaf18b206c462f8c6514b23264643825d10860a0403f837f1a6a071c0e480eb01be006c5ff8cb103fa294435682ed07620c5c1b3863482770ed40a084dd109209bc70e8737155206c46448a7f18be34040a583970bda254468784e31086030c33f88ed0b0904d600c88ab132a01ac0a28053076a13fc00c88ab028a130401680ff00a613ec29d853d0a72149c2ee899512ce01ac1da808313fe03bc535813504ea1b0c09f848d00ca166459c8646826b03bc2608601155e32645568a591552317c23c807f1a6a04d409d85eb0bd2065435686a314a613642698d9b063e1f2c51a4195898218045568c6508f238ac0fe81a3033e294c5ff84d91cf5020e1da84c10c022abc64c8aad0e2631945548c5f191211e40a084dd1092141401a814b04ea01fc0c380dd01d232c403b86ad0d460ec4375862e80ef282c69e81fb1c2a19f40ec406b80d6051407f808300ee1a2c4c0805307ea12fc00c83eb076a06540dd8ceb155e32645568c65155232240d88aab18b2136c09e828105a2317423d80810d6a07f41bf81fb1052061c0e381c9072e03ac06f801b06ca32c412e888d161a1cbc32a86fe80d7051407f808300ee1a2c4c0805307ea12fc00c83eb076a06540dd8ceb155e32645568713155206c45558d4717de136c09e80ef030e1fcc040806b0e8a1ae43ba42138f7e0cc20ddccdf0eea09d4137869901de12f4040847b1302146c5558aad155e351c6328c910e2632643f981fd00f60cb40c381a3026604e45ff89f918062adc3e485370b1a1ebc472407781fe020c0ca805307ea0fac0a28019005a) (ReplayFast.packedGroup 6 0x21c4c784df08de2ac46388aad18ca2aac6a3872908f205744b380190d661d842bf85c50b8e1bb437081a518a6034a0d2c01903360414088819d8ad2165c2cc865f03c61a142dd40d380ca02441bf861903fa003c57880b712520a840d2837306da124454340bf82ba079c043898f09be11bc5588c71155a3194394847912ce02fc1948117033633b41c0826b00ca00a435981fd0ec215fc0ce86df01220904069800e86531ca44b380190c421acc35783e50336041c089800f0ad22d4a05fc08702ba079c4c784df08de2ac46388aa9191206c43948967003204bc0b08ddf19b2097c0088207017e188410682090d661a9434d86770c8620fc4de8049073102fe6ef811319da00cc13582410d66345a043c1e702ba021c25f80bf0651095626d825502c207ec032819a865305740f380870c760ca431f815d03ce021c25f83f90982045c25784bb134a0064379847912ce1acc3b08b23014a297c64b8e1d0916217426684d7150e280c24d81fd036e00440108b3b0711126e00c80650336183c0b0432983ce021c25784bb0982269400c86f308f2259c19486b30ec22c8c58d80a5192e1c4c24584d7150e280c24d888911ce238c3e58e1e893718f41bf81cb00f2382a194c15d03ce18ec043c0190de6079c23c815d12ce146c5558aad15622fbc62c8a5918e20dec043891f1242224c40483290ec21724359869b04d634ec11d823d15e2082c14d8c031112008400a82df062d0ca60ae801912ce079c23c851b1556316437980871242208405fc3f909fe221a043c0190de6079c4b384790a362aac62c837b155a1c4c52c8c651a8e26940ae80870e3a1c8c27f80bf0936248c194868b11262bc45c486430d1a300c47e87cb093223941b787b101f2039c18e806d13791a364498643140a22543f888f306de222407d80f91c1d0ca64b3815d03ce0064379808709fe02fc24d87270e461c744d283e50651126e34680188653006423c851b155631641bd8aad0e2629645548c891a8e2fbc4918893112a2bc45c48a490d82222447e84d70fda1fc424d88cd06520b5c367c3ef110d0ca6541839304920fbc0b0832889372394223849a8d83292423c88f30932300c3e588e50f62126e18e8319002e0ae4343836e817f1d6c043c0190de6079c4b384790a362ac46388aab18b20dec55481b117de26940ae87610afe183c35986a50d360f94360892311b2233c04386cf0db6126c321888913da135c4eb825f05ba0b5c05f814e8d9f096412d812f09b60fbc194c19b04d6036c11d4087912a2ab452c8aa903622aac56e8479065223d436b86db010e2a1c50681d7007a012418e408789ae11140e8825d063a0c6400b808713b62ae4003853501721732194caad14b22aa40d884790c86277c1948889088a074418e8319002e021a194c41109a2126c194804304b91b0600c85c9101209ac11d8d3b0d3f082c34acaf1171223f2348c019129e2484414868d90421a2e1fc88868d0f03ec1354681950e366c5ff80f906e518ee260826a8c5f12ec54343ed87da26aa30cc4651ab9178e061849710fd16162758584887704dc21d41e782ba079a258c20b0961168611b8443849207da200c49519410f760378b9a86bf249c49584370f420d7a130c3b71455079e0f389990bc5079e317863b05061a0400c86f512e6186422185a10c422c645918b1b17de32fc4e48713051211a423a82610b62315410584e5096a08e40f3825a84c3006462c84690d1211d423e845f0802195425a8c55199e29f41ee868b04c2246c468868684c312d447688eb121a09843be468b8152221c5648333066a20a416a82bf176213b40a6839884c31f54294826103460bba344c82109921952340c0190dea25cc5d28c710b421d82221c62f0c3218ec14184010886168635982888887006437a89730c422c645918b1b18b232fc38984430f0e0dec448881b098e238c473891b110e22dc45c878d12722bf45d8821b05de0534115825c888731645f7801908861a042d088e31172221c414894f06a623bc62a84c7035e195411e85cb05dd168644985a106a5110e62c80190b621df4475891b1126110c32188b70d0f25242d0c829110d110e2d084428d0313ac2728c55098e225448f893911c5199e41f83528cab0dec4908e4d124517a64148c0483df11d423481ef0bd118ee2008dfe8c6f1964473462f88021ca427f8e6e8c33186414446218dea1d8230ec8451d4d186620080190d66178c4b38999132e1bcc3948761162e183c62f88b5110e20a4753885e8bd309e411c45e3880226aa2d8c81b10121df2258c4b1047516162728a868aa71a7c2a988b7153d07ce12b81f31889160e0838d608aff18842b6c62d0031158624b80c317f5147626d814d04b9141e4908a6d1729141611c851714622ac227fc7290e4e2f3227bc3d508df262c24544639316387221dc13119610e8664b8cea87370e6c00c86310c661b0a1cdc6290c4a1b0a1c4c50f07de28721b0c569001d0d7e33388b086b709ec3198276865b0f8467642978fb6336a0ecc9b303b20cb426d8296865b102c4c4807f08f614645548aad155e18ac319861f18be319452c871319320dfc18f831d1a6a0a7c15082a305aa04bc09e8131026e26f40038b63149a0b4c02f88e511c21ab432188a311da1cbc4a642d390da1d14167cd1109ed)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5fe42f86ce825311ec25e80fb0dea0ee46a68aab155a2ac45f78d470e2631c411d823d0ec22b3c0d087210316190c5b087110176207c40688a31a16238a05dce4318fa087a018c967004a00bc02982650aca00444cb8bcd131e11ec70b86b30c8e167400c8821097a03ec37a8649110e0ed41f7851b15562ac45f78d4715ba3164638823b1916390c2e6837b0ec21b542f4402f80a609c4029802f07fe0fbc01280bb034900be012805318a609940058271023a066c018802f0b36080c66d8087180a2f3405d885e823b17fc44340c18c520092029c15d0049009e1f58886804b09942b2800b0032009c5e6885f04361e1c2a183d5018213b424d813d023a00942cd86bd02fe0eec09482850dfa0f2c1cf873500a50a164558c39050a1e84497417f823a126c060800b004e086c2a183d502fe0a446d5417f804e086c16485430f4a217c428878700160f540608bcd09da126c08e80250b361af400c80f1027a22bc1e5841700fe0efc23e835d06fa061c1fb8c99155e33c2012c01901e204f44148011001601940518029004a0efc0c389ef19122ed4676829107ed0476013885f0182126c09e800b0436150c1ea8bcd09da1e1c13288290aca004400c811d01460efc66080f3176a05fc69a411d804e217c060849b027a002c10d854307aa2f3427688290b361a643b98287136611ec4ba851915522ab45578c890e2632641cb8399066e047421c82c9070510e64148399072e150c3c38011176a0cf41618438823b150c3c380db005e047469a833d087335c4473888f0f4903064ce800b004e086c2a183d5018209ba1eacc1d0d86166a060c2650aca030432343cb804e086c2a1800b0032028c16183cb025210e21e5c3f515921e9421988ae850b1e9401c88a70381030600c80f1004e086c2a1878704ca17ec42f8bcd10521594008800b0c921af42cd827b014602741ea8477097a13742888aab1552351c56e8c5919122ed409c813313f213d455b8ad70a6a030445581d998721dd2060c4bd0dfa25bc41087f30b9a395c2d5402784ca1594008800b0032178c362849b0c8e15042cd80a10146009c04e83cb1042030466f827b08ee12fc13781d90ee231720ecc0190dfa1dd4337896707ca223c63b40c18032166c04e80f307960194324863b08ee12fc0608967132a146c2468aab155a10ec09b8bef18b231941bf82cd07621c141428d14818318ec25f8477003203cc41083cb0c92301420186770e2e1d1426f851115562aa45578d4718be32641b783731a6a0304151813717fe2d2c0ec83530f961fbc42646778eea0a44382463b8d8e3172310cc4f124117a610f85351576288224dc6c504ca159462984930b350c4e00c80f3076a07e40fe803d00fe0fac3f9833b1c922ffc3c7849a839b34f441084c50fe60dbc64583731c920cec3e583130efa07340fd449b9492300c15b88b51b3110e601c87a5087222ba132c26509361b122f1c8ab18b913fe079848c89ef137407884c10346061c68c81390266278a24dc0190936086c2a185970c52314a05dc1e709b602ea24dc26502ba314c27b85970936182a27bc15f110e317404383fe89371a14249c5410c8d0f964b38cef11550e264b38c5c84cb16640158592842b263c16842078176006430781a5810e0b4205dc08703ce25ec05d81b11552069423b8d090a3106960f3808712f602ec0d88aa9034a13dc13541a5803218a4684836d01a712f428b40bb83ce25ec04380190c5234241b680bb097a145c5558aa915622fbc6a38c5f18e2069205dc0190c5209ac00c81e7002225ec394820719b2097c314838907de021c1b68d0908ee36340e3851915562aa45588d47191231c41f282650c86178c4de8391072e02ec16d883f01a6207c10a42658032079c4bd872904c90e2600c81e712f61ca4103862900120444043857f0c1e314c684819b04d6058423b851915522ac46448c7107ca0e24132c6e104c90f9637686a70ec10e260f38d8d19b2178c2f4839686db0fe44d5432980d232c2103c20703ce021c68483291646325c2374329803218a413581e7010e34244bd848b15562aa44d58bef1a8e317c0d283f884cb1acc3b0420783ce25ec23b80870afe342428c8ab118e2099404381e708ee25ec6848519155a31945588c710e52096c103872903ce25ec00480190c521acc310876103f2044436f8e6084cb04bc39481e712f6004400480190086072c3148c530d6618843b081110dda1b840cd864307de06fe0a189bc817f045c1c04087810e183c00c408783ce021c1de885f04c9021e0ae896703ce006423c8087131e137c394846f15562aa45568ab117de351c0d88c5f14b231c405f83ef07f206940df87610dda1b842e285c704d6065c1948cd904b6010c0a181cb0c8626f415080791d620db2194c72909be11bc5588c710ec21b7c5568c65155206c45558d4708f2081c06982451cc207e2069c25f1b1a072419440bf8032183c0f38087131e137c2378ab118e22aa462f81b11556351c5f7872902ba259c00c80bf034a034c0978cd904be09ac3598d8d03921d842e285c70dda1b84194c5e315e20dbc24984b7150d069639481e709be006437a8621097a03ec25886b30d4a1a6c11e823b041a08245788643076229945028d0306e60da440f880d087e320c422834c81a7057413580bf03ce) (ReplayFast.packedGroup 6 0x1fbc1a5420581b603bc0e283e10701071606d80f101de0f9406e80e917fe1584118822d031a150c00c863106aa0cdc00c81c508360d3c24f83c7027a139c1028ced0b420fc2102c4e7066e006414e8375040a117c21a848705ae1f741c88de1063110d627380190392095c51d8a39137231941cb81f5105220ec0328ce0840b139c292857b051a20e40e483971d16095a0e2c019062e0f642d283e119da0a741628435085e003c0e2828d00fe11940fa8a1714b61f7418f41c583921b0c0e281c9012a08122d2c01907b20cdc09e84e70b410d5619b801906a20d541e3813d09ce106c18b85a185ae0e4453c8a3d04ae0724146418d8e0e21d4497892b094e106c21b8ced031a0f822b0c43d0a861c1c43a83e7065724ac29f818d831a0caa29fc8750e0e24bc1c083830a7e0fc22a1c4b5098e2a1a1f3c3e10e0e21d4676892f07ce14fe17c803709f5141e25684b9150d13de3d48041193d12ce7428bf48937200c723449387be0bc4190448d87be2c5221cc20d04710fae3f38e1086370c7418d842105710f96078863300310f2e3d9804d19a50eee18b84f0873f261c00c43898c1616540b68bd486bb15a42b28567021a003c323878509f60b242da42ff8c0615a42b285db0bba14f417f800e86af16bc2d68956862f0fc45d641af87320e5c16b82d90ac23afc73a8256835b08f411d820d0412082c1d881af035a333c4e684e707310c460d186ad0b410c2e42e89ff18090a1630f861300310996409831083c704545bf41e1832e13ea0e6c8ef0966141c645417f8c12182c2d9836082530574043817f00860edc4b38019039a09c423b822903c203ec25e898f0a361acc555812917de37f20f0c1cd097e006441086f3076e021c4b384770a362aac5f78d4718b2248411480fb0476269463e87f30db623f458780ba839b021c13b417f803218a40bf416b801a15a42f2413b86de054428d40c18b32197c2cb4043813a384c04e89ab0032010c36380870c5209da021c09d1356006402180c1013a221c021813b00ca086c36181e30b3104ee021800b02d61b0c0ce813b051506760078c1d03c104ee04e89ab02d6221c26e804312ce0ef409d8aaf1932067406d8ada833b1b0c10d81e30b261e8c29f8c3d0c8e035c067830a82d702744d5804300320306043862904e1010e04e888709ba0ef44d5896700160064060848b1552010c55640c180ca01fc6ef819b020e003c0ce81cc8087317c644882908f213741de809d1356259c005801918ca29640b58ddf0182021c359848b04522ac437a8c71008602dc00781a703390306005821b0f0e02744d5882908f213741de80191156266c260823f0dfa2aac5f78c59039a02dc083899d01820dfc16b888d1012273407b8d7e839b003c0d38a1a82d7086c3c38829077a02744d5896700160064132815d19be0734007856902d616ea0e6c09d1356259c26e815d11560ef42458aaf19322aac5f7801904361e1c414826508f202dc13786fd01e2061c09c84c109ba00b411d823d034613dc4de835303f61b54351864281830e4c18b83371361010e3b08acf03fa07ec3908c3105b2010c1cc409d813a03045e6899518b902b60b58dee813b0fe400c862907ee25d404e86c3015a0a141fb81cd0bc6027414084c107f2006407886fd08f231741da83e515562fbc11e8aaf19323164361800b0f0a05cc2b4800f016e0d5c2d985a51002061c474807500d22e3a0b9c17300310a1600c878103c616646a08bc883c7159466081e2815b027414083f9013a1b0c13a813d04360fdc4ba84dd076a0064078813b155e32640c3806503c6166204ec3f707f20ed4005801900fe11dc060809d10522f3410d885109ba1e1c056828501e225d428c8265155e337c64c8187025e09f436285991cb616da142c78704de25d4132c13d09ba11dc03f851915522ab45578c8918be326467483970732061c16c85c701da03842e18cb1139a0d0c3f88ccf129e1cbc39a83b10d5a226c0d48a96815b15a405681e2840f22dc33e895083c71b145e8859a813b03041fb847707f201fc1da800b00320e2462e88ab132a137428c8aaf1932073404e85690aca003c05686c50c8e166c33586650a7e1e141ab85b31002169448181870952036c0788240813b0fe406086c50b32164c72d809d1bae191c39f860a839b00643bf85670d8a05ce2cc809d165903060ae83f88017002c01280c102ba044a060c019001605cc06083f8834b150c164803882e73794443411d88ee146a029c4b702e5013e23d851880170064017800b018208a2005c02f004a0994005800903ce013c26f82070146014c08883ff023a066a013c85f004d013e13285650016013c60e84931691013e01281e7005e09942b385650016002400c82d112ce021c4c780a30d661bcc41084bf0c5204441ff8c0b033632ec1dc84db19d604bc14e82c3006e2aac5548ab10f0a166c6a38c59036231c43f281e306d624846c687610c920ce436986948063071c03682d9028e013a017c025005e00c414a81e6806306945e6803118b906960298c5304ca1594249859b004a00bc0d2827712f612f434c801901f600440f1847b0c9226ac1da83ef07fe146c0948aab155a20846a38c5918ca1c4c56a81cc834b014c629827704ca1594249859b0d3200bc01286470c92259c00c89a50252)) (q (ReplayFast.packedGroup 6 0x36c077818100620eec16e82851b6e2dd4121876d0aca164c2cc85cf0146033c56f42dd81e20f9406d80ef030200c41ba41d18bc2176c2d68784831b2d6465f80a5169e31647208e570402095c0c6801b08d207d20c6cb59197e2d3c62c825704be08bc39a888c83031c1c43a832b031900c6078801907b207141f280e901de03743ee897d030215ec0e8828d00fe11f416e8329027a0a1431880311102203c4e6831d1bc6295452e84e109ce322450c83950696298427a8413038e0fae0d081f480631d144be87dd08fa338c43b883500620c7c18e8459045a0a9c16c838b071e224413c800717fe32c45b28a8707d6284c5088c59151e06c449186cd04ae072c1d843eb88fa0dfc2e188c111ea23843898a90806311f452b8a5d14b6316450c8b7706fe00c44488d3d12461a6436f877480631df460189bd1596156c018432989f20f842bd82850e8a21b46648b210652116c3de830086530f8427c886d0af60ca21e5c53d0bb10b7623e807f0af62d6452f8285063a0b5416e83e109f221b4194cc371ada1d1c24a890485bb11f403f8b59014a0dfc085828514be0c741e5831f169e31645ab8ce3027a00c416d89cd08ba0aa444886eb124507461f281d108fa0a320e8c0f10032200c3f283e5030215ec4be87dd07b203bc0e88b99172a297c6408881050a060c414882f063a13e461b82d50e8e24120e8c0f10032200c4be81c503a21bac478892083a30714078801912fa200c720877b03021f741ec81d1081a225448e87ed11022d443898e5f11c219d45788b6b11810746078801910061de41f2818112fa1f741ec80e901de0b74194888116b2029452f81d105190ca62bd80190fba20a4416882f0e8a0a3427c807f0d4633241bf88b314322de447242dd838a03c400c897d100639043bc83e50fba0f6407480ef01ba2bc41d88a4919620ae4034831f14ba296450c8b5111020a341f581c70a7d0606078801912fa1f741ec81c501d203bc06e849f169e2d645a68c59197e297c62f81810ef2200c475882b1c82395c48e8895063622dc46883b106520b7218dc94912961cd42d042dd863a0c7c15c8a4113ea27e464784e5026e012468d41d180fe11f42e1831f148e0ae20c0c49f16b2297c0528b4f01e200644be87dd07b207141f280e901de03742d982850c620604146847d19c60dfc18e85a50636071c16e81d103ea203c11988a88b4b13d44de8ad70b4a190a2e1c47d19c6170a2f2c565048636f224fc0f1003225f43ee83d90b76127c2d9c07f0b6516ee401882b1101127e07880190c3e25f43ee83d9038a03a406e849f09ea26f45ff8cb115ae169c2d9847d19c616ec3be8831116a22042f28be111c20ec448588950e5e11242c28b9f129d17965b88b7b089202942e1c37f076116ee078801912fa1f7423e8ce301d203740038a4d19620f6440788911102060441c85b514722e4c72b8923123a0ec4117893b039609622daca590e260c7402f88e08b670f94146449f81e2037407780e900321f744be83bb07ca187c1ec81c5026e0c6c440880f03a20a32050c53d014216520e8c01912fa1f7423e81c719c6127c5bd8b99174e2f840e88a13142e296c18e82e118062b6457885a58b4e11220e8c47d17c2338c0e381fb03ea08cc00d81a104c6074457e88cf1d2a252c39785a195e2161224fc0a514be07d418e831f03420b841eac2b914961df218dc03b003225f43ee80db105220e443b831b1122120c007853d07aa11f40e3849f11c22dc45bd8c59014a248c29fc23303e9127e4a189351282247412f8cbf1731120e0b38b8086370064418897d0fba1df46018a4b15b2169c241863d0c7e39045cc8b93197e297c389831b05ba012429f825f04ae2504105849e8a7f25f42728943093f315423983e6890700644188c0312fa120c51c8b931cae2bc439a81d304be096449e822f1241120e00c88310efa292c3ee8a590636013402484830e5e08342248a3704b1120e00c883118062bc4685873515421a8c146446586fe2bc21ddc631003108b656189cd14820c6a0e2c3e501e2006407480ef01ba036c1168231038a04dc1468067038e0eec1ec846507c2063426384b5093e13e42bd852508be07d450b8a11143206c45bc8259050a1c5c4368cc91166296c00c87dd12fa120c18f88e113ea224472c449f88ca063425a84c700320f640e38067026e25ac3ee847d03a207d45f18ccf142e28445208c8114b606c421a825704b2251c44043e78fba2224470418d87ce063429f44879d36095a232c2d900320f640e3806708ca120c50b847d03e9120e52d8d7688cb1f7400c43bb838a036c07880ef07ca08b414681c700ce04dc01d8231003211942438631050a127c1dd845f090607d450881b104ae096427687171b6e158638382430e0215944578b33136a21821ddc3f1038e14942668257147626e41dd83f1003220e4740449f838e259c43a857b098e13b441c8257147628e451e89b918ca2e941cc81f503ee0b8c35688d70d462bf44a5448787e20c82232c0ef07e20714078803b00320f1c1904435901e200c18d82e1190507460e882dd08ce13ac45c844b040b28f412b41c587ca0a3406e80e917fe036c07880ef07ca071429f8543096a13d4530822d0032072410283c7027a139c12b8a3b13720d5416b837587e20e021aac3910732) (q (ReplayFast.packedGroup 6 0x19c0e28a3904be0964275801b070e28440be8a9e838b19c41218aa102fb155c2aa8db6819f060c0e586a307ca06342bd8735116e03c400c80db01de06044be81c501d203740678a37147228f462c8c650e262a845d2817d03f20dfc47188e50466224424d84f682fb11d41958585141d033e0c181cb0d460f940c6857b0e6a03c400c80db01de06044be8031019e124c1f881d1045e08cc12c825b025e04fc0be84cd09ca16141c2848d07520cac44a8bf510ca0d444dd82bf052d07460c181cb0d460f940c6857b0e6a22dc32080f10032036c077818112fa0714174801b04160cac0fc8a13143231645bc849b11c63924448831683070f940c6857b01e2006406d80ef030225f40678031038a03a406e81830c7e1bec44981a30d5a074452481ef038e0724102849b123e248c477880f06562a1c60182b50f8627545b88e48840b1ab40d18b99172e28cc0528a9d0472082c13c8387065610b43cd83ac83df1ab40d186fb003208140338251173228cc05281ef03f109463568893003225f448f892311de203c19583ad1d5607e2102c6ad0346224c37d897d03ee284c5f78c590472126c491820b101e0cac60187c319c507461f88bff00760c820c1c20507ca06342bd80e901ba0744397820d03062ffc09b81c704b1060e06d80f101de0f940c0818d0af60744476820d0e5e0acc102801912fa071407480dd05d2071c0e484f515ae094412e84e50b0a060c44a8a31172e247a128c8ed041a1cbc00c813f093e09445cf894f105620c42d38c0315da2e3473e42e987ca06342bd81c504b60964272858502fa0cac0d08a7a83a30acc10283e5031a15ec06780db01e203bc0c08031038a006407480dd04022bc41d8843b1962019c1f581d1173228cc052823903ea082c19541d1876232c45788a65149208044be849b0692074419581f514320ba42758585111a222440782b513a50fae00d81a10b0a095a195c46908ea2a1a174c0a5143225f424d832b111a248c49088b908d2112c44882e91a3d0cae4be880f180620c43e18442856708141f2818d0af603c400c80db01de06044be8031038a03a406e86eb045e08cc1008af10762292421d8cb10656096403384eb127e13942c2888908ea07d45098c5913aa247440782b4840b0f940c6857b01e2006406d80ef030225f40678031038a03a406e8a371472316463283eb093e0814397820107620acc658880311d6126c033891d046607dc46d81f4893f316400c813f026e10ec2d283b10dd6126a102c0f101ba03a40e280db01de0f940c083eb147a2e9451c8c65146e31640c6857b003225f40678031040a08041d882b31962200c41588eb0936019c4a4891d0466233c0fb43eb9472319451b8c5917de32fc00c897d0df6224c0d186ad1c822a6c11c880f075a07dc0e48386875b02040338a1f0a650e1e0fb8e2d038e09e2159ca3918ca08045788c8f0762299455b8cb10692019c0e882b3150e11d41f542b3949228e46328a3d0032103427588b908d2112c17482b31736300c35a880f11221f3c2988afe840b28f45d28a3718b215ec00c818112fa18fc47686eb1cae112424d8e7d070e0d4c2758204870f21dc00c4205803225f41a989491786139445a8067038e081218bc7c31805063606d80f101de0f940c08031019e0fc425980cf01de0f9407880db030200c40c64247838e097a0c2c80f0f9e25f40c288a8840b1df46018c5515e211d40d0820d14f50746272820b040a36520c6c3f10a4a0c5c2794183848e071c10086eb135d033e14280db01de03c41f2818100620fc45d6801901ba03a40e280cf03060e1c41c84ed12d60eec09e83c7051a36dc5ba86df04861c0433886b70aca22bc59989b5031a203c40183ad1126068c35681d10a4e196c54e8a73172e39c422ec39707320d2c5308b0305ce13d21d6c0191006203c41c84ed12d6110c4e483ad0732012410085a50e5e2e7c1a9444396f62e9c1a9872f15e2342c524894b056a242c4778dc508d223821d6c4ed197e272412f8257072e1cbc1058cfa831b0f9407880db01de060401880dd01d207141dd8db7048619c436f80cf051a00640c18387107213b44b5813d078e22045a7818d18b2019c720849b0b490e1e1dd83f1175a13c41f88bad075a0e1c3b284d4870f06041c3845d118a1edc20d844319e51176628845d0486135222ec44312110e1e00c845d070e1fe41c0445d999233cc26a8243118e106c221c4a70701060e07880db01de0f940c0803103060eec1f88bad050a0eb66db8b750ac10e5616a8332830703c400c887d03050dd639a81cb0653254473c825e830703c400c883909da036c07783e5030225ac09e80e901ba060c31e8641116e1cd44a88ba7197e097c100828c830703c400c87cf0f8620e427680db01de0f940c0896b01ba03a40e28031077604f41e383f106ea286451e83ad072a39045cc89c907320b540c1832915dd0eb6078801909da036c07783e5030225ac06e80e9038a04f45cf8c5905ba0cac146439580321f3c3e18d1f12d60d4c4a5872f11a6235414683b11252019c6584375974a2e5c7208d1f123a23344a54329947a0cac194873516b50cae375822f0df6080412b4329943228c416e8b8d18be0ca40d186ad0472110c71943299a3e0d4c4a5872f11a6235449442dd9c820eb2067c0f107ca) (ReplayFast.packedGroup 6 0xcac60182e50f622a1c44a88e0811715a459e85e4800b02f41a080c3068a0cec00283370c5625c4001863310720f1c276813d0362317c12b825d040e111439781eb1d7e2a4c44d808b15ee1f3c18781d71416283452782eb08e602f4061828d04da2aac5568bef0e26239c328864b046e0a02187c41d0c921e1c45887cf113611d435688e716f62ddc64b8c81009e220440782e98e0e0ad643a892e8117000c002813d09da030c0d88257088a18cc315833706760d141a080bd18be097439781eb1d7e20e44b8820715262c045218ab9078e1ddc3d582db0f620ad44a588fb05d2075c5058a0d13ba022c64c8aaf04da0a32045c1870c62022a174c89b0c6211d435681a9115a14cc5b882ef122627520f5c445107225c410383c7140e29340eb82e9030e01fc0f681e503d60bac3d587b1129623944748b7116f62ddc5f78c971902013c44083f10eba08d448888750b210ba64b88839078e27cc64c89d114b21c4c5578b57009e0ba4175807f08fa1f7418f88810f2a2c0c601877d16862bc462a88270d5a397a174c7ab0f6222b44a5870710ea1d3a136c5170a3239a4248841f150d09663d581c703922ffc6c287d3180508160d181ff83421d220cec5ad0bad03ae2eb8593019a0d82074c031000620e41e384ed027a25e425e8ceb15562aa45578d47191232641cb8399030e0cf419d803f01ba09944e640038c6603a400180730501000e074820512f218ac41c83c709da04f4075819d030e27bc64c8aaf0a2e12fc001419d89da20e4315820512f203a407586330e120a1431880db13463772001c4af097625e4001883909da06c46448c5f072e0e640ce8519155e32040ff8a23199e11140e28257043b1cbc10e41ff800600045278a6306961dec3f885bb1296111c0ff419d800600042208ccf149e298c1a5877b08f20baa075c001078e04f40ce818701d600ca0cec9ef193227446448aaf16ae0e5c1cc85190a2e110420f8491199e2f8c5278aa509960d8c44087ab061e0baa074c20512f218ac1428631000618cc41c83c709da04f4074819d04da09640c389ef193227446448aaf16ae0e5c1cc85190a2e38144408441083e12b43f58cfc8567298c1a542598c6618ac0ce82850c621c1c12c426d8e0e03a4000826d04b2061a136c9ef1932322455783990a32145c3d58441061e107c2568cf705d50966032807500e633846e68a08833b03a410289790c560a143188003002218cc41c83c709da04f426080b315562aa45578bef1a8e322462f8c99190234ec1cb818700ca01d40398017002a0e6c11a823d092e1bec12c887d033a28241b9810f0bc9096644085bb102e243c1a5894f14c21cd454a42058c660a3415982e901d218cc136887512ce20e41e384ed027a01cc120819f030e27bc4f989d10362322462f8c6514b21c4c5ab8299072e0e6412c8205044a1ec44a5849911590ace17480e90c6609b44b3800110720f1c276813d0f861f3c14680730482067c0c389ef13e606c46448c5f18ca0a641cb82b307310ba63198286856708943ee82eb149a2bdc54987f10d5a252c46a81fc84db18cc14386330c560a340398839078e13b409e80e9030e27bc4f989d10362322462f8b57072e0e6414c871314b231940cf883909da25c4120825904d90a66106872f04b909b64b8819f044a20e410287ab0f6225444a5871711d2126445687070eea198c34c888f11bd09663e788810f261e540bb4241916e0dd2102c19f044a000c00082050fba11f444081fd063e1fac35682a8844b110422281f4840b0bac5268af715260d0c3568e2d150107fe3ee82ea838b111c22283288387254462f8b4c81ab07d40fe86ad040100ce01880db0d7e18c406a8033125a070c1c184a5048226845eb41c38d7e00cc49687a11b7607ba019c4170d7e240425384a907020e0c1208033038607140ff892e838b1e845eb41c3850236ec0e140d580621afc06d81c5044a03542ee41ef886e22c20e2c63100621afc06d8241038a14e429d81ef0bb907fe4d3852283df2f5c496892f03de1e143238907118615ac4c9895313220a6459b81ff0d2d07be3c08e2e838b036c01886bf09f5061613685a881bb27e44ec808a806303c400c803107b6036c06e80ef01d20f940e28205050a0eec0f78b991552322455586c3030a096414bc009001a067212cc4f514c22dd436180191312096436f87070486130433885650142003c2d786050bb6180c09781670a7620a426d8861072e126c2d2834b112639c20c2c0f1003200c41ed80db01ba03bc07483e5038a081414283bb16ea07bc5cc8aa9191206c43618989007604dc12c86df0e0e090c26086710aca028400785af0c0a176c30181670a7620a426d839905c62184024849b030a095c105845c84b336fc5d48ce0840b0eec00c898907b605f4658803b040a146c28c84c109be1c1c128c99109a90816361801907b611e40588205188a136c119c3df06410816383859b0bba14f400780d501ae03445f441ef8d8600644c483db192e0a140f78479016217942cc41ef8a36146426084df0e0e26446ee41d1838e07d20e2c2910061063626884d7199d060e635860082fb39a45df8e6680630f94018828c819f1bac37d8af080630f940c6857b01e203bc06d8181006203a406e81830ce222dc39a86a30396090c0678bff026e)))) (q (q (ReplayFast.packedGroup 6 0xc14383c3000a259c1408bb9004a22ac00c813d0ad2159400780b701c201940be8cc081c315a42b384ed0786013c556871318ca2aa40d88aab18b2351c0018019027a00cc0798821097e05f4645836f06e601cc033829d09ea32ec51081c50392072c0f281ed111a1b9c18940338ad2159c1fa888713ca32ea002c0e10502000c14383c3003213b409e870b12ea11ec0198aa9155a2abc6448c5f0e263264002807f030e03cc07640058032307c0798025030e0194039806703521a6435e81af0b2e153c3c3879f0cf6198c1cb839911d20cec19e8d71000a06046c241af804a307c2b485e3001e19ec10d80b7072e0e643c3833d1ae200146ba8d8483531dd42cc85fb0bc505f607984bf194a061a070c003050e25bc14083c309da04f40198aab15522abc6a38c590362326407086c50cee191c2b28b410032061c0798123983e03b604e89aa81c325bc1e18003003213b409e871715c6097412f864901c2061c5f88821097e18d40d940e1839607240e380ed01c217242e3820117fe223410b862e818f22dc39a8950800b22e422088e4800718c431983c709da04f441c8003072e32245548a7913a225c400280c681d31bec17740d580ce30c2002c6330c560a141368285078e20e44b884ed027a000c1cb8c89155229e44e88633000a0194063c187006200ca002c3c7107225c4276813d00060e5c644863315520014019c287009e0a02002c3c709da04f441c8003072e29cc6a3862b0c6600c40028707102e13241b74005878e13b409e883900060e5c01880330c6618ac53c89d1000a34d46708db71b8e37046f680c704f900ce319862b0aca090c6e68ce080371f3c4098880800718ac319801b00061f6c3ee86c3016228242cd8539050a3a32002c63301d20a32001c6310066124424b840f003600144b880030c6620e41e384ed027a03540918aa902f9048e27681b11912097439a81ae81ab0f1c09e80d502463264557817d8a2e0a32091c3c7027a05f206ac0dd007e00f42434033803600144b8863310720f1c276813d00660e646448b4d155222043f581228067006c31589710c6620e41e384ed00660cf43f5888116b2325c142863101aa122c14640d58162022c5044033803600143158971000618cc41c83c7006600fc5ff8a65069618c401f89bd15822ffc06e82d7139a0c345438813113222046e18b510a621c4c32688e680670f1c01980d482fb061c018828081ab0f1c09e82850c6203540c38c99155e048e140828d1c0a0acc0be40d581b600c43848db680670b6416b89cd17fe32c46678a6508e606a41a5401b800a25c40018839078e00cc19c833d0246006c06a807f08fa27340d4cea3102629645a88880803704f4276883912e2090400183c70f861f3c12c8c030efa2ba45ff806705c6315423a801b174e06a450b8a11193206c40f541a988ea07d40fd81a911a62bc43978950838b095c10e825e81ab048c019833d067200144b88839078e13b409e81c500ce012417381d715d203545ac810b197e07ae0c3825704be00c410e40d5824607141718049078e25c441c863100ce00ec0198339027a13b412080050c56000c31982851102205c1b28707030e36dc4f789f31a6606c4632829901aa095a0ebc32b1806204c4408b590037042c0528cbf0036061a0e2c12300660cf419c813d09da20e40028003078e2ffc19581c5050a18c40eb41c5937a2ffc4b882411b0a300c45c81c510261cbc440864316a21ab406441d79712048c019833d067218ac4b8863310720f1c09e87770f62075c0f5806503de2e9c5d1810b1902061c1b2888083df13b40f741d7902e075c4408c8116ed07ae1958b8912e220e427681eb18be07be30e894b0e5e23ea0f5c70715522dbc02788e510ea1a646708dc70ee9048e019833d067200144b880030c6620e41e384ed027a0e6453c8c891372274451e8b4d15522e8c02781231102205c1b28813030e019c1438bff05322e2460188fb030322d44a54123907204f41e384ed073229e451e8a7512e2090400187db0f861f3c57b8c03158a2ffc03381c718b6156c4e04033806618cc315808105c900ce091863310720f1c276813d030229e40198398830327440c040338c66048c09e83c7006627bc0c0c181030d00ce0918033027a13b441c8971048200140018633078e06c40c0818713e227cc5f78c6503d6125c14384ed053207bc17180d5840a03541c3832b056b1ab457841ef97fe30c419580d483d725c4120825704ba071c39789bd0c860a1c37d8310830300c41434123827a13b441c8971000a18ac0018633078e11ec0278aa9155a2abc0d88c8918ca32641cc82850246061c01881030092006e12b801b03e9048e03f808105221c240918db6806704f427689710c5618cc1e38707006618c40c0804f155e32640c3828500fe36dc1488122830318ac01986310c661c1c002833710ea06044958b3d024623a401d81ef00ca0a1404581ea83df04f4276883912e2090400183c7030e27bc4f981b11912317c63282990732252c61887b1088e035423e8d8483d71c1c15a806500fe07ac67083f10d7a3a240f7837c800b18ac3198839078e13b409e833b017a00141cc8a7913a20c3a002c0bd067618ac31983c7027a00144f7830f830e18c4172c28504db0194103c08b1b6107ae0328df683af) (ReplayFast.packedGroup 6 0x11dc00c83d7001e00a45928deb10521c1c38489830982146c5578c811102205c1a4c19919d900ae015834585160d062b680828057020c00c862d00550c363ed8018805702ac6f585dd01061c043838ae304fa1544186802a862f31b4440402b9bd61774384870700320a3c4ce84c10fb637ac032802b001e02dc2ed85270d6a11ec2c68ad1014a325c5f98b9a805700ac2ed430d8032260c14742ff80a2015c13e40c193120062048c3e9065d020e0418091018215a42ff85fb1bd6177409185da84d311dc08e8c6703f908863ee847d18c622020bbc7f111f9030604882211bbe05dc0608bc70cba2a12110cc531af105de323809104fa2b8c0bb8e4f0e2e020c41486710e961a142c988530a7637ac432826904322d4c2cc80a908fa1b7c00c89770ec22c8c52f80a50b3202a41e0806503fa088417ec7c71989088658b8c5f0b3202a40d380b700ca0bf41104269812209f413482ff0dbe1a142cc80a900ca0064571874b12ee05dc38b830d0ec22c8c052847d03f90c365a98ae285ff05dc0418829012209f438b8ae31c9e19c43a586850b26166403280a9034e14ec432801910de1e9c13482fd016e088436f874b00322b8c4bb8717174a31c45ae42218dbe00644bb822116462d72110c4ed003225dc4a78a5f07822d4c3ee847d04420c5c18f8795004223da17ec6df003225dc353876116462c6c05287130fba11f4473865903f909a6048827d0d0a214c134422189da0f044bb8b530fba11f4440831716b22d345a880a514be317c38981fd063e253c47380210cb21e6447b4091810616b42fc85af0be2069c2cb856f018214f429d8db90c8d020e0bb809105fe020c17e85ad0b5e08840d3860b0ade03046b342fd81060bfc303856904d337ac2ee42218ad237ac2b385ad13421e12041c2ff012205dc1348341061a020c17e40d981b20884250841906020eca041c68501050d0617f860b0c1215942d685af0c8e069c32e856e85ff377c62981150a7a165c2fe85f305fd0ca64508200812333846298091034e377c6f585af0c0e15942c78a9884d304546f585d31bbe09a2190c8b913ad0c5e0e38c9481eb03d46c141c5854203d40e28d4e862b096c11581f88627083434f4311841a1b9411d4093833e024a187ca95117a2c0a0bbc0a7166e0c3c29c81770c8d0c3e053859a861b14e42e786470aca181a091c5390b9e048a14dc29b0a0a082c47e8b85152a227458140b59806320c5788b6901690c261ab860685df21842fc82e78a92176a172c7c518050ace1f9819a854f205c40a811b07010a364518af116c109b663e833d1616333a12cc461199d085e14f8216843b23a4331421788e238ac649831e807b108401e41ef8c62189400c417383ce05ca0f6c6cb0db208da0f5c1670be60f2c00741d7851a18cc0f341c598220dca0d9c77d117231520d7c34d0357299c3be41a983ce1b1a09fc12f027e09f20bbc5650b3105ce36383ec82472b7c32340ed854214ac0bb40dd92ea122a002c0030032189400240d588220b5c1aa40d388e20a9c18f4075907e321201ec2ad08520c22019c975009d008e1a5801597fe2992002c00302e600141e183bf01c10016001800502e600c400c84ed027a0a1400a802312ce22ac36386fd016613045558aaf17de326469d823d0476061c104806500860fd40198887141220a412080d48047000c1428123002b00140b98031000613b409e801514f232244e88aa900e6038469a828c802b00f401189750029008e276813d072e0cec19e8ce707320a14001800502e600c400c863b01c2086c67482d905b6366c3c3877d176a315403a84c30356061c4f88d47004617042ef401589da04f401e839706760cf41cc8003000a05cc0188019097a145c5558aa9155e2fbc6a381b118be326414c80c7030e00fc06988ab1356100c00a823d0b8a1be41b983b1002e32c200acc31002a0372069c4bd0a2e2abc64c8187155631646a38bef0dfa03b44108e41047a30c400a8824807b000c0028173003213b441480d3007a24cc49d863b097a145c5558c590bc603fe37e88211241034e4148003000a05cc27681b11552034a01ec829000a05cc00184ed007a351c55580d38c7601ce4ba80d2807b001409e84ed04ba082412f82991052000c0b98019007a103426181a900e603fc31d4073838e072c618803115562abc5f78c99047a061c37c8073040106a64228829000600140b9801909da06a407089750a2e2aac2f18c590dfa1a2201ec005027a13b412e820904be20a40018173006200640d780e112ea12f47028aab155e2fbc64c8187007a06cc06e80150bc61bf411e41b380e61aea0d7c005027a13b412e82090cc2097c14c8845107e00c40018019035201fc69a81cb038e072461886bb13e6366c62a81770a5a1df20d4c13d09da000c0b9883f035e20a40d441af803222ac07686c683530a342018c048303130c1b9417d87ee26aa0b9c00302b9001600180190c520012070c6c7004b0ff44d54005850a000c2768287078600144b3802509162abc64c80e081db0f0c0798821097e13fc1b7837300d201d419d82a3062a2ed2070c019027a010c0798500804b000c00288ab12ce0a1c1e184ed027a0a040278aa9155e322464c80250d8a0f0c00c859900ca061c0be80db07ea05cc44382bf105239fc61e402589da)) (q (ReplayFast.packedGroup 6 0x77415942ef8f7e0cba159c45f0e8a00642ee82190be61e145c188c30d2e1ad45f587731832223c15941dd88a20772161c74500321b7c12187070ee2260c40b8b0912421e1447485ad00b2180a109c77f1d6903061a0874502aa266c0ea805100320a2c4ce801f1abe18242d6810d0426036c08a8deb032e174c2ba80610ae60b4c3c28647018238145558d470666095419742b3932224ba12ac4bd07a20a7421787a106e606f433788170ee624ba109c3410e8a055400f86090b5a357c086899b03aa0a2c041819b04aa003c159821305861e142b88b828427084c2bb869303c21c1c3b884a285671d140aa800f0336007c30485ad1abe04341938039086207043228b8284ab0d043a281d50336055400f86090b5a357c086823f8ae6090c0f04155803e055435841d5803e02ac358809a80df16bc04d405182360fcc0148c411bbd007e041801900a21f6c00f402982360aca00fc345005221ac0418019003e0f14316828e803f007c04180190c5a266a023c817097e31bc440401f8052219c43587a71052020c00c801f06ae137425e851715522abc6448c5f19022204409880715ee2b14023804d8032137425e8517155e3204440880710261df44df8ac3156e2ab43898c9118ca2aa464486b508f601ec47288e71172195c2c6808500de0bac4de833b0725012e264820b06722d5200fc0830d6a075408d83410052219c43587a71052020c00c828f09ba012c10784c115562aa45568aaf17de31646448c5f18ca324464088810b76203c5618b0318062adc5888acb008e163429384fb0dbe090c3388e33003e14dc32b863f0346247c39d850503ee23bc129820908b9007e00f8d7e808f011c2b186790cfe2542023c04d008e0e62025c0190e0e13ec23d804f1a56149c5568aaf034606846328c910e2632040fd858d17c22fac440804b0ac61e4450a420f89ba08fa0eac11b00521eec0418065010a0fcc197819b057a377a014c083003218b44ce8083003218b401441ad87320e5c16d8e5c80530a3c1a080510052020c00c820f035a1c1c0ea85dd0b5a17e42d7878510de066c3c38c0b061a0a2c0f083b50fbe021423e86b50a920d8471e838283ab06b44cd820f00a220a4041801901b6046c0ea83d1097a137c28b8aaf19021f7c44088071556351c1328aad0e2629645548c5f17de031c23c82550e5e0bbc6858bc511c2162442c828c85df1aa45f686530cb208f212ac3d1097a137c28b8aaf19021f7c44088071556351c1328aad0e262aa462f8bef129e330c1368c83087e2e1c35488fb17da194c25841d59336083c00c8115035a1c1c014808303aa21bc3c087f5033a15343348663032e0952136c20d0d9a08ea12ac781022a377c08d8deb1b121dac030885a83ab014408d84bd09be00641e88517155e3204556871318ca2aac5f78deb0076036c414808310ca1e1c14587db0d6a11ec440807b11ce239440388b51906300c5af8bff0412038c11a81a117b906b64cd820f00a200a44148083003213040d680db1bd6046c01d83d1102e02cc5558aaf15622fbc6a38c8106e6220414e87df0b0e15f40ea82f1012107563e287d1102e0dcc1b78e430fe6300c5ff8021055608f413680cf0e6a075445f8682835b083c26f8051005220a404180190982095417787df07ae02cc5548aad155e32246488c81110216ec407830d035a2aaa186c16107c6066a0d6cbef010600643ef882910de1e042d682190bb61b7c38082430a4e15345718671002206b40978147028609f42d2828b0aa21aac042858c835b0e641cb82db139a320c05e81ac85df00a400c8c0b07e621bc0cd87f91c52377a12ac20f00a220a4041801907a2205c0598aaf19020952107c051005220a4041801910c221b43c383c50516266c10784c1011a2aac5568aaf17de319452c8c8106920c340cd82ef1bbd0c360418019061a220440b880307e6021423e8363063a07f416d86ab0d42320c60183b1019e10e21a4c8290032046c40b82558fb62202107c28b10da136c00c83c50e8a0144041870713221dd434c87db009e11ec556871311ce223c497408d89b60f146224051873e0142014c34104aa00a4028c0c1051d00a61078029011e01441a08099011a11f404180190fbe015c01d806510520d941b3885b0f0a1e1c1ab838309b614645548aad155e32246328a59190222040c98065010600643ef8099063e0a74414834909b61f7c4cd807b176a201c0a18ea2870720a443684df0a322aa45568aaf18be319452c8c8112a2253c30c831d11021ec43f482ed85da0dd64df877c86cf0d042fa8ae30e02064c2ee43658052020c35a808c841f00a4046808304aa1ad4107425586822672107c02900ae014438b885b0f0a1e1c04783410132023423e808300321f7c032882906ae06640c9899b041e12f408e826915562aa45568aaf0346067c5f78c8918ca29643898c8104aa07ec18f88810cfa0924129880706ce2ed411d886d0d922f12107c7850f0e00643ef836510da1cbc39a84df0a322ab46328a5903fa38ac03d831f0346083a1b2cced09b60a745594363863a0c7c16d842700420f521b0c0190fbe20a4202886d0e5e1cd426f8519155a2abc6328713190207f444088070c6e2f121abc341051d026600c83d7051d00ae749873880530d041478deb175200ac2d780990136) (q (ReplayFast.packedGroup 6 0x644c180990072020c1458477010a047435081cb18d10356055828f098200644c1806f0132020c01c87df025e057c6ef8161009602340088aab15522abc5f78d4718b206c46448c810182037441c88350212190403880510416082406a89bd17161df447e880f1241014602881f281ab082c104822f137a2ffc3be880f04ca0352038c07105b2074c2aa89c481ab2e2453288fd01aa247444f8a86821300640b0803901061f7c04c806f01560a3c4c184c1025e057c6ef804b011a2aac5f78aa919122abc64080dd106a20e406081b118b2042437586fb019e00ac5c48c030cc223f44078758821300640b0803901061f7c04c806f01560a3c4c184c1025e057c6ef804b011a2aac5f78aa919122abc64080dd106a20e40608aad14b2319462c8011021208240868817101e37d4116807117fd0436104820d04161304491892106260a6c35584770cd904260b080190072020c3ef809900de02ac1478983098204bc0af8ddf009602345558bef155232245578c8101ba20e40d88c5904ba1414084892312421964369802a82130a3c0af8019015605840468aab17de130411d89830132012c2828aa9036204bc12e803901061f7c0378ddf19122abc64080dd1072030462c8011102e203c6fa89e9160a040439c80bd0da60e44545891f085635ba06ec0190182004444083970732203c16d89cd1706300c10480bd0ce2033c11d40c1905e200c4404099813200e2055c28f007200641eb870700de020c3ef801f131211e410c85dd09f616bc086828b010a1ad4055860b1abe2b8c66f84df01ba15140ba40ab807211e400c808313120f5c3ef801f02be377c0b0854902ea3872037c083003200e43ef801f01b604546f5811b1bbe0f3414784bd03260a2c0cb8477010a018c4c486b5023a085c1348aab155a068c0cf8d4718ca2964648871304ca0b2c5f6855111462afc2c6406388ee0f344c18817023a2aac5568aaf1a8e2964640836f063a220419b82d507163272028c67d04b900e601c83568097057c26d81608073020c00c8341133a0a2c4cd805112f2137c025845f007204bc6ef8161031202ac0c88839078a14645558aa9155a31640d88c890e260a641cc839705aa117c03184fb006e0cba031c01912f21b7c38384c11d761f6c026c6b51c9100e6025845f0682267402884df003225e44cd828b003e018c01c86070c1616b42d78ae30eca026c01483d10a322aac6a381e10336036c08a8deb009a1e1417b8d88809b095419787a505ea10cc244403980c6012c1a0899b051601bc0cb8199064e013411f80830aee191439f8155001e00e421881c0809b01bc2a8834100a2266c14580830f4e0132037c063068203042ba85711bd6090c0cd806f0bb10306031801f0682012c22f899d00a2137c00c897913360a2c060878502120754304802903360f4406d81151bd6174c28c80610ae62aac19786471a8e0952084c7650bde175a060c01f01061e042d686090e7e1d942bb85d90012015c0308d890235018e02583410212030403141098a4e012c22f8341133a014426f801912f2266c145801f0106003405b85af02120554303873f0aa215dc3d387db0d6a01340cd80650339013600c87db12f20ed41f983e910720132031c01f0516267404d810d0c0e182c2e88ae30e7e066c2a38325001e018c22881de81830d0400f80830f021e0c2d686090c0e2b8c39f85470aee015c03080291b12065c5c8404b80320d0406081dd0096020c0de87db02b506f64cd828b003e04546f5819706660cd403087a10f460b04303860b037a174c57187690cdd056e00c805112f20d044ce84df0182077401483d100961e0400f8c0b033620e4023815b172215142d78ae3021a182a0eec0c10682267402884df003225e44cd828b003e020c03281930136075405b85af0eca181c2ec85510a4e11ec3ed86b5033b163456880a5192e2e6c2568514809703041a080510032020c02581dd181620e43ed819c83bb00a4145899d003e37ac0cb821306661e1403085ad0c0d0676025801900a225e41a0899d09be030401483d1133612f428b8aa918be0a2c00f8083008e1c1c0ee8deb032e084c3c285ad033a18242a687170ed619a410e894e842715d419a82f70c16018c113873f082a077a0eec707172213ec10c85af0a9a0434334860b0ed624ba025c01900a225e41a0899d09be030401483d1133612f428b8aaf19022aa4644808300220454605819b1072012c0ee82d50661077600c83d107320e4c0a38143067a2ffc0ee804711021c1c409821918061e9c3c241dd8fa20b92025c051003220e44bc8341133a137c1e8899b097a145c5568c651556351c1458083053a00dc0ad8817008e012c721836b0fa21f142c58587067a320c5cd846d04b1056e38381e081830d044ce805109be00644bc899b025e377c0b080ab032220e41e28335057a38145548c89072a0e62028c341003e1d140ea80c11bbe06240c8815b00a2180c2d68cb50e8a075400f8785066a00dc27d82430e0e1dc45844051818206246ef85f305ce056c0608191031205846ef834113361d140ea8051097a267400f801903ba1c1c1618c4f011907762ec80370669056e1a0899d0182058426d81910312056c6ef899b0e8a075402884bd00320f44145801f0106117c2888aab155a316438982130586) (ReplayFast.packedGroup 6 0x7bc2b284f90af61d044368963166604bc1e541838e1200c4383801907b602cc0c140678e1200c4383805f048619c438086df0032019c1ed801f050a060c3628565054a2b8c0598065155e32640c3812f026e18141318c1c8307090c3a0801907b61c1c00f82850d8a1594152886d00ca2ccc305812f0306061a152c56519c2165429d886484f321b4670406780be00c411d82091a7608f41dd81d704c6068c09b806707622bc45318b89065a0f4c0c389f11a8e31644be82e506de24841a68ebb02ed098e11d823d1a7638ea02fc4c909820f844f040458062001423e8ce3169e2d645a88bef0892042c052871307760ec41e58a4f0876011402f819f044a22b2000c031000a25ac23e8ce305ca200c131831f00022aac678832c8003200c172803107b22fbc22483bb07622bc45318a4719060d1c00082df018a32c41528a8684c7295c52d8bef08922ddc1dd83b11a16096416f8c82847311f41ec8971060e22040f68263063a2964556823884c711f41728279174e2e645bd8ce304f633c42608aab155a098c5f78a5912162254016831f0572290456188b505be252c2698be2860f2d6413ccc97047333c413d422b84861adc61641e5905620c4641409b87c6026c1a88bdb06463272069c4db0e260f0416c8bff1492034c106825d04ae1cb436481c90a0e14445558aaf17de326411c823b079606840f281e900720c7c07d82b90f322fb2069c4db0e260f0416c8bff01a6095c0e581c9040230c4283851115562fbc11c86530c962fb2069c4db07820b645ff822b0a222aa45578c891902034c6fa8399072e27343f589891101034e1e084db045614445548c8904160b645ff8a6501a60d5416b830704f2068444c89ce86ab0c6415183548457136c63283c105b22ffc25c822b0a0e1aec0e481f90ce60f3635683b085b30b64036831c879701fc018818681a70c7406982d7199d0f1e12e825703961ce21c7c99111fe2fdc22b88ca86b70f1c0eb883b10720d6c0ad828f00fe0f04018813d030e27cc3898a5918ca27bc0d889f117de20d4417897d08fa1f74671837f063a0c7c1c782d907961bac1068d3b0776095c11b84c71ade07a469e43cb8056263415443c7907620e41e3815b0e8a0f2c3838775003e1b121e5c15b0c560a3a1e3c83902b615ea1ddc4b5076f082c11d43ad8972068423681f918ce14421d1c4c10dfa260c62288150c410e7e17280fb0dfa2fbc6a38c59047a08ec1b980ff12461b6c32c80bb1892340a04fc3df1af6027a1cdc83907d21e2203ec0f900f90bbe4a787ad1299002600482bd05de32ea1cac2f1012e0cca1c8c83b072d0e2e2818c4c86ef160c55382f106ee0ea21c3c0a912b600a21c2c833105a320a1c1c41109b20df647d894a86f316641b0c59b0ace0d8444343679942327430587bf08a90d961f183a286930f5c1e2834886c3086c42f87a319750d5e2308e82869302a4605434581f23882090c38102420df21a0c1db0d2d0cc607c80e717fd06a61fd81a88607116c3de830283530a3c13b815b035226aa144c4e117c9075e0eb8288864b0c941a640ed8fba23ec5c284f516062a5444b852f01d9053e12d825f0412053a193c34b064b299c5c54297852e2cf2189c1690b2909ce19e882f072d075e0eb82728613082c11a4131826e04c45ff40fd81fa003c0b6830885f312d42638917199e119c45c88e085ef224c49142f58cce33d2173cd6f06390b9641088170031048609082f8802b00541a642dd8fba3802102c4b1047608f41068204859b0ce4267839685970b6c3e5831c82a3130c23583c90a36054404142c387de301442e872510bd02764d5809d07e90b06570863885672b9431c429b803e183400c415d8c660572134c4c110f5018e25f806284c725a413140d9801a0362000c0010869099601882cc84b325f41f3425592d20b72127c9690ca904d61dc8134847f0edc75141ad876e06b2023c983008d08be4b48e4883d71bac6e540ed879a370a02dc05b03d501f603e80ec821f043c241422d80122eda113cccd003101c60a3807081ff132407f421d907219ea10bc0f30d0d084e1e68264813b02744ff41f392d6126a0f6c96b0b750786398855280ef13a403b4035877a00d20efc7dd13550506392814083bb25b456a41d5897e380a0e9c86d1a7d017602e8228837b334400c419d92fe2eba0cbc15b135503860f380e0803f07bc00f415b8c66056a0c8c4bb18f506061a88ca082130b5441c8108803f15fc3118617003d05d647e817199062e1a0adc61b0c4e00e20aac4db029a097a086c3f31591042641488371886327206ecc7d182212c206ac06d028e071c16c89ac8157130c04cc1a10479020e14f818080df3154667864303da168c0b8403981060064316801f93360a2c00f80d501560a3c26080191306026404180390fbe11dc042811d155a2964389806f0e02090c57186090c1616b42e785710f0a1ad41bc40b987c633b2037c083051e00e423b8085003202ac4c184c1013204745568c6502121f7c52c831d063e2abc6408aa903622aac5f780dd133a01bc26f85bb021a34ec14c801d017201142d2410d813202ac00c828f1306130401c811d155e320404187df00de16ec23b8aad0e260132084c6ab034607f2037c01f01aa01bc3a28d5f02aa18242d6824e81bb267414780ab0982))))) (q (q (q (ReplayFast.packedGroup 6 0x1dd406f8991098204745568a59063e0a74045815703a6102467640df817a00e4162827500fe020466f877500320f6c001898913460ca406f80ef097a04745578c991a4604bc17d85ad0f0a159c2cc860b0f6e37641a08ba881bf0ca41628cdf0102022c0ab8dd904322ea46aa878503b636d205ec2c5010208ac18482430e9a059430a80a312bd000e0018119050a020416286c5000602046998569058a02f45e38ae2817b0b1404080031a6615a42cc811f0e120bfc2e880ea80070b144cd828500060b14384808116ce2b8a04bc01907ae26243ee84df106e0c5c2454003865a0b14143809700720b143848233050201fc137877500320f643ee898908f205b40018e1d027a26445568aaf14b23264640831f030e030400e80bd01be08fa05ec2c50e1208cc01c816d04de04f400c809707b20a0403f89891c3a2abc64c81870fba11e45568a59063e007416c8aa91912136c04581031cb602f41cb882902ae363c305423381020b14362416d812e11e400c803907b21f741628709010208cc205824910da1b143ba8281132201fc0ea8aad14b20c7416a82d302da016c5ea84fa8493006404b80390466102c183847913120f643ee82c50e12020426f85dd091616b455686c514b20a0403f8329063a21943c282d5059e159c0b68ba90711022e162808101161662119c2c50e1202042ee85af04921b142cc832909f621946eb860a812f02041198325023234cc04b828501020b1457185690d8a14e42ca4239858a00e4002874484670c1c0408325023234cc04b82850ad208cc5998005047108ce04080970ad205b4119827c865b0b14142899a865302044d04325858a266c384828506130b140408db6860f0b141374301810218246e6827c85f7048c30442f7938e049c65d42c981023a2443242c582b60062152ca1d19420bec23f42498b5e16b4040835c84732cd443042338102355a091c081007217742ed85390a7a14ec43280051c9e1854091422b810216b42d780a30add077e2608019130600e438b872d0e661dd436f8263017a289c61880130a0a09240fa41998eaa145a07ec0810ace219c599405185ca0f6c26f8979097e145c5558d4706e60a841098aaf1902326455481b117de011c0f688310efa300c098818700d226f410480e300a2033a050c081014203f20c1c8ef041613946ca849d14622e9c69d8235018e30c2047c233011e0564014414982922ffa0b7c3b1199e068c18441538fe20c9209fce4505ee190a06cc0c31449035e2408485083502e641788350ef9026e0d5834a8103007c00c406788ee146202cc0010e1200c400c80670fba020402c40678002019c040c1d70486019404086c5050a0a92033c0670e1200c402cc2850e120a74380870715c601640b6812f02ce003c0c382bd13e20b942648e4a80cf1c240eb829d0e0201fc23e831f14ba274414283cb15c604bc02cc1ef04862b7c2e7822a806f1c1c00082430ce21c2436f801900ce00e4145803709be1cdc05982b9106e2aac5548aad18b2317c4a788ef098207cc14e800d101e242c23d8353198622e40d18c83139e333a01bc7090e0e090c00080670516130414e80190e821dc404d8037017201643d1801f031d01663b7877104861c2438384c10dbe006460b813f161213343c28c451556351c62c836b12420cdc474880100b2173c00f859481731dc438487070982066405c8019003e02a204dc2e5006f0f8c01b819b01720afc60b809a8173047453b80b8806f00e428782c9058a00dc60b85030bb633cc3fd8bca81730a7403281df00d5019e38482430e020a4435c8019003e0a14152856515c630740b38604801b260c260847b19e22aac5578c591902248c72b8e4111220ec412a81e50019017e18b811c801b1f0c440400180020034142816f04861c0465b827503de017c2b286050d8a028c152405f801a00040f7807f02de1c0465b82430ce21c1c38486df0032159430581d30fba20a44328787047100364ce800180020a3c000806700721c24383805f04861b7c00c898303060c1c05c82e5001a1dc4145811d1556316449089230536035c474888f0d8a0cb40cc80590b29035e01c870705ca0a6c3b8853b182e173c12180190e0e260c36f828b1612047409f878515560e7462c8d6310010036383800103061b7c121870900ce0c1c05c82e50032260c01c805f051604745558c591242248c474888f05360ca40a98771001a173c29d8c17161203641ac8784801b00343a085db01ae0cb464e8b0908ae0c02196c7a5182d0ca636280390486069c19185950bb61dc402c88630b710c8e0d3853d0a1e066a183c019007202e441b84df0fba011a0c1c0010072060c14d80a88573260c05984df0e6e20dc58f8aa8830700041f4828b00321c1c4c1806700721c2402f86df033604bc287801119da0b9404883a7074a04fc05984df0e6e2aac5548bef18b206c407189231cae097c19486ba827f1dc400c87071306090c36f868f11d211ec4908c4f0a35019e00c83b5051e0f4467640018e121c1c02f801900ce2fbc555818300020f4c19640018e121c1c02f8067145e32645f78aab0306075c6408a2d14b200c412186710e021b7c00c81ef0d8a0a142b282a500ca0ae4571818712d604bc09f860b0c0a16744148865014611f43ee88810f0e000418e42b983ae) (ReplayFast.packedGroup 6 0x114362808b0e2e000c01c8095006200041f0801912fa075c03f847d07b2083437588ed00b612d405e8b3d02d215a402a8607193a28742ce8337099a2bb457981eb018a284465f8b9b03d2096a05ec081058a2dd2050c081058a0114362808b15c614e439f82430002006404a83e1101e175c27d859d0bee2cf401d8055193a0cdc43b80bc808b00040eb80390006006402887dd08fa01fc4be8095023200c41f08ce307b2020416280eb105221943c3853b0d8a022c07e8b3d02d200ec17f80550b3a174c3ba851f07520cdc06280bd044222045a78b59169a01145f784490216029462f80cf18620f2c05082250a8608d205ec019007201441ec800103ae01fc00180c50fba11f44be81190062338c04088030206060c0878d0b15e22a4c1d88c3114a2300c5628cb10aba047c0918a2d174202f2091c00103ae014423e80190fba1c4c3da82df04b1047e00c897d0002075c01c805100fe11f41ec87dd00060f2c69c89f3122a16d208cc37f18ae2f82087c20d0e5e34ec37588ed1b91040e00c88030002075c01c805100fe11f400187dd12fa338c26389171222040c685831b18562382081c9111232000c01c8031003225f402887dd0002075c106872f15da07ac5b7819f19620be207ec019007201441ec8001058a016427d40eb81d6037e06f8081167a05a466a40eb81be0204162810f012a00041f08019007201441ec80591bba13ec5d4851f0a76375c15240df81020b14103409580020b1413d405181020b143628081058a08ac02882430e7e159456f8b33012a048c7578860812b02042ea831280a308ac04082c500a236cc57140639062220202bc1f503ee0cac3518af080a300e4001805101de00641e9822b00020204162877504f6147c4b385230af621d400282e50992177402d805700ca028c0b480b70196182430283a9105221942a882d50f0e037c44087c300c603ac07e8a29145e28c462f8a6d172e0dbc1b98e410556025468581af11de0c6a07ec00103ae000c0cf84c9007203bc6a782350df6092c126824506a62e9c05281f511ba07da075c00103ae000c0cf80190f8600e407782e50992016c00283d3030e34e44f889ef0df62fbc6a38c5918be08d41b7837304160aac0d7809591d62474466831a80c7006401c83d305ca037c44087c30006132407780630262292460188eb012a28bc5188a6d172e0dcc48e8895056d025601c81311492000c07782e50992016c00c83d301d60adc1b98a6d172a390404a40eb800600040eb88950342247411a823d171a092c12686fb1b15018e00180390002075c07782e50992016c00c83d3030e27c44f98c9918b2390410089c11962018c1d840df800600e400081d701de0b94264805b00320f4c5a78b59169a32045f78c590216317c7208187012a067c05ec2350143092c1268352812b00e409b80030002075c132820100c71a8c39a88b715d5015e01c8001058a09ec3ba857b0456001402b40158416082400a405b9a76301c72b4057858a02046f9886519c101460318308800300e4001805700b600046f6809503720b14028809501022b8c29c873f048630742d785d6812b0b14028808115c614e46b4400180b6000c01c8001058a020436282910129016e04082c516ea014616280810d8a015c0018039000200c400c83db01020b1402882430e0e15942608601052216645578065183a32640c3812f0c090146028801900ae1f74000803907b6000c4c48081058a1dd41488991098218045578c8100b602541728881105203ac2d78c1d19c10256040829680b70004001803900a20b143ba8991098200c400c83db00ae18045558bef1a762abc6408c9918b2351c14887dd1312025420582e506de0dcc4408337054220a402d813d106a348c03481ba80b70204050856900b60d9a04ac081011602545d440518032015c3ee80030072000401883db131202041628005017a090c38380370aca014459e85d305fe166205ec001007200140018081058a0a4406f80fd0b5e174460e80bd0b2903f604080eb1be62192075c081058a18240b48ce081bf02042ee83290b5a21943c285670141015e16280810d8a0204162822b00ae1cfc57182431b65015e02b822b01020b1406f82430baa15941898ade81bf015c01c800300c637b425e8001006200641ed898901020b143ba82910162037c07e899105ca03ac70284071556351c1b9829d197503ae04080b1058a09e206fc00100720b14040800505923382031c081024e2cf202bc0010072000c04082c50612090c2b282911411000616280810d8a0204162800100ae090c2e985650e9a05a42cc405780c600e4162827500fe020466f84790032000406d83db0006262402b84bd1bda146c0dc8aaf0b323264691812f060202f62f88ce080af0b1466f808101162cf402b82ff0ba2164a031c00101020b141158063048617542b283130e99018e04082c519be08ac00083010c2a05a44af4001858a006401c83db0006020405e87dd08f2018c12187070aca13042cc860100ca2aac5568d4714b20c7c14e800108120bf422c8ced01de0b942ef4063803202f43ee82c519be00e41ed8003131209d43ba807f01be2644260811d155e326464080eb01de102c1728d23110204bc414806281d7006405e87dd00720f6c23c82c504ea01fc001898919be)) (q (ReplayFast.packedGroup 6 0x304456880f06961ec40d54013800e00641e28989000220ec00184dd002601540288737029a387455481b11912317c14c8dd10cc2052c1c880c71a1e330c3f880ed064e23ea02ac019000e0f1400987dd1312000441d84dd08f2000c2608513155e3204440880f01822ab43898aa918be06c401c82c5133a0a2c0a0814d05320d4c356822e8027001c26e8019078a2624000883b0006004c0088055097a144c5548aaf0362322462f8c810036014439b814d05320a246878cc304e605c447d4055858a004c3838011010200e4054800709ba00641e28989000220ec001811b005201142ee812f05161cdc2ce80d10a3209040bc8aab155200ec0d88c8914fe317c0aa86611ba20a641c883990bda3a9c6878cc30392309461887f11b0a32f44fb84b911360152009c00700320f144c484dd0006130401c80110a262ab46328aa918be32240d88aab17de000441d82c5133a0a2c0a0814d01160ae40aa8299018e138c6e88d0f19860e641f988b9038e222461888eb1b0a004c612826900ab0ac44ea401180720b1423d828a800f0b1401c828f0102001c1628011132200e402a81930e0e267a02ac2c500221c1c040800704a100de16289910e0e02043628dfb0b35007608d84d4802300644c480390002000c260805100221f741eb860115562aa45578bef1a8e31640d88c8100c20b9472088810bd6179c416801d01b637ac109837306de00ec1c282a1011e00545008d030469007600c801107ae01444c4803901020b1401b801d003200441eb800300a213043008aaf190226243ee806105ca220441480010bce17ac5568a59155206c45558d4708f200e4003805501ea0224047836b06320cdc16a83b2811f00040018019053e0a8c35d8385031901860018051003200441eb84c10c022ab452c8479131200e40038081058a046c01b81e31342143c60b806081131334281841d0d75018601c83e3023600643ee8081033601940d3831d06a2373a008c003098200644c48039000e000404082c501520fa400883d105ca02244348c170a76166c0c785970d8615e4030847b02b20cbc28d819b053a2aac06d8e4a81130044172801907a200e41f4800309822624162808901b637ac0ac82f10516327423d83370275022600c801107a200e41f48081015201444c482c5033600dc00ec1e30a1d004601c808e800f0b1401c828f012a000c028805900021cdc00c883712e2137c23d83d100e62aa45568aaf0362317c52c8c811ba2330c00d8007012e201c601801100da01e45ff401180321f7400180011ba2216416e81490d75001e00c8971000220dc02884df0e6e000c04a83d100e62aa462f894f11d200e4162801d0e0e020405483e9000e066c6f5811505e2024434e892c800f000c00080510e6e016426f809500320f440398aa9036237445568c6508f600e4040812f0a1e309c14c825f0022082c10081c7000e1ab44ed80891735025601c82c5003a1c1c040811b07c6177427d8e2506450076162801d0072014402c828f0117000c000873709920b9400c883709be11ec1e882b9008e22dc3e7800d0df6346202cc03900ab0b1414540518072011200ec001003220dc4b8800301020b1401c83e30516011439b805109be130423d851515562aa45568bef0362317c6328713018e25444a788b911da23ac00982690f9e203c11780970d320e1a009c88b11da23bc0018001008a1cdc6e8801317361ab41d88afd13ce06844ea801d0201004e0018001008a374408d80650026066c513812f048d0146162828e808b0b144ce4039850a0002018c8b5036500061628001008a00c413d823900a900c600c80510002000c01c81d7008a0d6c03f847d07b21f74162897d19c6016413d8031027a0f2c4f889f313a22fbc6328a5916ae0dfc18f82fd110203043ca8c0306c62bc4067820d046d016600c897d00a20004001803903ae01141ad807f07b21f7407782e50992088444082d705b637a202bc00504f5011602b82c5008a1c1c000887500a2075c01c80030102016443283291bda06e44cf405980ae0b14000805103ae00e4001808100b2011416287070102000443a8ddc80ab0b14383800110ea015202bc2c5008a1c1c000887500a202041f082e9024224ac24a834f0d8a241c3ab40458002075c02880390006020416280450e8a21b402b80df00b337b40dc8ce080af0b14000857b04f61d1400c803900a20f6402c805584661dd2022c00103ae00e4028807f08fa000c00c87dd12fa338c1ec804501de0b942648d8314d20a8c04a811900b60ec421d81e51a6a2a244404045858a0204022873f0486371c0288081058a0114362808b0e2e025400083e1003225f40eb803900fe0f643ee8003014202f402b80eb167a05a401d856900aa181c64e8a1d0b3a0cdc26680c5020603f441888b503862202081c82b03da23ac65740fd800600040eb8039003201443ee847d00fe25f408c8c3119c62bc4528803107b2300c1548891063e16d452e8a2d13e6286411a8b9d0795015e00081d70072000c00c80510fba11f403f897d012a046467180bd15e2020416286c501160f841ec84c7096a150c2c288b9039203ac59e8169007615a402a8607193a167419b80c51862015c50b8a111902296c4eb81ed063e0b7c15440eb81020b145ba8044817b02840288081058a) (q (ReplayFast.packedGroup 6 0x351c6328a5905960094143837f00ae02ba016c167030100160478004801f23ac47685aa800b05ac0078149000a05ca007c285005a003c0134013814630ba007c02d001e05740b5800511921374002801105ca12fc1e780ef0a262aac5f78d4718b20dcc03480290002353c11e823b1cae354c0094069800a09ba016c02d08f2004400782e5097e0f3c077815d02d607545558aad17de351c62c8a5906e6046c1b782a301620364014823b01c612c475d81af002a1f2c03482e1063903660b5801102ba003c07784bf05ca11e401681d515562fbc62c8aad18ca0f3c6a3836f0162137c1b982a3023603f45578c991552317c06c80ef00fe34d421d8131140205c412981c9199e23bc19f812481b3057414040b184de00a411d8e571d76125c06c402d8022003c1e7815d02d600140b4826e801f0a140a2828502ee0574058847b183e00440ac84c1005205ac1e184dd041e2aac5548aad155e2fbc62c8c5f18ca326407a877301e20044014823d034600b411d800b024e003c05b817900ca061c09c876317fe0bd436a8ec5189630c20bcc12707ea0de2058c3f50d8602c4504812706c105de142804302890566142816b02b200140a2417183ea06540fd416d932e05f20a9c2e500522fbc6a38c591a76038c1dd836f01fe054c0bb416b82ba265414282d082d30b94260802901e207545558aaf17de351c62c8001193208ec08d80ff1a6a1d8c36d8a23017505964ca830a8267265460f4011850a023c10a8133002200140acc15d04dd055e1b9836900a20ce4685837c82832d8c32188b711ca050447140258fae088a008c15d004a023c008405783461ab40fe402582ba00940998057050a023c02184031a0d015e02b813382ba0a14047885f0bc504961778c02804b0574012808f024a25d40084125811e0494008c2850021049604788ab02ae00941e180f1000a137413a804f08f62aac5548aad050a351c62f8713183e337c25e85e31052086c3c381330dbe00e406f80eb0eea0dbc34c833d1a16238c092894a826712f41e184dd009e2aa462f8aab1a8e2fbc00280f1047a08ec01681a102b204cc09c876317fe288c52482b706e60da40288339180600c410f8cc30da6252a0acc3c309ba013c5578c99155a1c4c5548c8908f60664673818707320cf401881f11ae22392012c08f133200920abc08f02ba05564558dac8293057413d41418f16228a09dc7c30f9e300a09bc5650d8a0762095c74517661b1400e81238aca0762000c39f000104861d18000823f0cc4000407d80fa000208dc345000101be03780008233142c00040ff81fe000208ac16b0001043e34080008217085c0004103849e0002080c5b1000103f6262800081f716dc00040f98256000207bc453000103d61bd800081e7172c00040f181e20002077c0f3000103b62e3800081d71be400040e78dda0002072c59f0001037e374800081a31b8400040cf81ce0002062c0e5000103062948000817b03e400040b581ee0002050c0fb0001025e4388000812b1844000408f8c560002045c60f00010226379800081031bd40004061903e000202cc81100010156404800080a320340004049900a0002022c819000100fe2e480008073171400040378b9a0002014c6fd000100765e48000803320540004013834202ec15b8a45144100465e685e2800f2f3c1c08ced0f0a1ff41af4003800216f42df888c800300041628039051d00060008019000e20ec1628989078a00e400887dd08f22674145814d09b638745548aad155e322452c8c81006a0e4400182cd00360cec13080790a41000e04082c50026000c4c880390e0e0072001c003003200443ee8039000e0f144c4800110760b9444080451c622d62001c0030982006400887dd0026001c1e28989000220ec028814d09b638740cc8aa9155a2abc0d88c890e26320401483991102030416d880f0efa320c5338059006e1ccc1e680b4806f0004003814d000619846e8834a8023004c0088081007202a401b4011800e00641e28989000220ec00182c5098201440a684db011a2aac5548aaf18b206c46448c81005200441218671007e0b940238273003639043e18cb2807f0b14040801104861adc33880510032000c003808d155206c401483c50002053441d84db19120e645568c6515562fbc2608989033200e4145877108f601240ef81c7007e0b8c12b81fb03ea082c35681fe8023014400c8003000e023455481b100522abc6408a7f19122aac62c800110760f140a684c11312136c0cc8081007202a400882e5008e09cc19d801b1c821f0c64182330b3215440c283b10e6617b2014c003000e0004106872d0a390046008800700320f140008051029a20ec26d8003011a2aa4644839905aa2abc6408aab18b213044c48199066e020401c80a900260b141f9828b00921c5c396873300aa1f0c3e783330a96122421e80290ee60a9c6078e4100c100a60408039015200a408d82c680c30ec44748c83123a0d0c44440558072001c00c83c51312000441d82a711010126162803905160fcc0038019078a0004028814d1076136c001808d155232241cc82d5155e3204556871303622aac260898903320204054825d0cc2097c6e8820d039611140248889186201543e1832f05d60a7452689d5150101560038019078a2624000883b1102) (ReplayFast.packedGroup 6 0xc3c39881cf0d462a8a009c003000205ac009817d008203940c14013812a0002007c0cf06760dba001c00101160362000c03b026200ec00680f1097e000c1e4800f01120b94050805b1a9a2aac5588bef18b200046388dfd03ba1acc009876114421c8454a405b8076003407884bf00060f24007815b0afe022408086b3023a2ac463887610252065201dc00d01e212fc00183c9001e056c04482e50e52137c28b8aab15522ac45f78d4718b206c4638811b1242248c3b088eb11de1acc327810b06de03f4600815d002b038c11e823b036a31fc00a81471955003e0be80550082036426f800f003e003425f800307920b9405080b315562ab4557805b02a22fbc6a38c5918ca038c11e823b0776046c1b783731246196475d82a3002a00ec5ec807118fd00ee1e48477010a02c43e680ae802b0cdc0a7813910be00540d78ca1193a00ec3d38454801f003c0be401389ba00a400680a1097e0f2417284770a262aac5f78d4718b208ec72b80ba801f015406c801303322aec0cd8ad30082003425f800307920b9405080b315562fbc6a38add18b2038c11e811b06e603fc491800f0cb20a8c29a8036802705f4001800d01b20f2426f80131072011c3ee80028027004c02ac0290081004e06c80030082137c00684bf07920b9405080b315562abc0908bef1a8e320447588ef01c6084c1b781af0f8e018a001c00d0366000c0ac8041011215fc0ad80a9001605a40c280f302ba041408886b30ad204642cb87a3002604c4002c7290ec20e8459140038366003417280a10052000c0af80550afe056c054800b000a05a407980f9020202dc065805d0d6603841dc81cd0e1a2aac5588bef18b231c411d8e570ec2087c3908711027d038642f816280ab05f4001c029001a02840d982e50006056c39480e100b6015438683b915562ac45f78d4718b231c411e80110ec206440108c1480ab26946d640038052003405081b305ca000c27680050772381402d8aab15522fbc6a38c5918be08f43f980111246064432c80210f320adc5208ac3191e21140634003836600340028003000a137c014800d014206cc17283d1024202cc47588ef15562fbc6a38c59030608f40718d4f00220dbc49181910f320d3415b8a4514c1000e0dc818309be0034172847b0a2a2aac5568c9718b231943898055000506e642f813902d602a4211800b02e203e43b58d4a8367003425f84c902b1035606a820917fd06a6004819d030a03ca002c005035106ae0028364834f00141bb40bf800a02fa0d1c005073506760028582833700141604199800a0aca0cac00505850436002810c83270014186404b800a012a048c0050121063e00281a6831300144294187800a08b20c2c0051bbd060e002828a830300140c4415f800a057a0bec0051339045e002811682f300141f94177800a0f8a053c005014d02a600280a8822300140884173800a30fa0b8c005181505b60028c0882d700141f44169800a0ffa0b3c00504ed0586002850e80bb001402e415d800a09aa0acc0050505053e00283ee829300141fc4145800a2f9a09ec005154d04e60028160826300141144107800a041a082c0050209044e0028c528207001408940f3800a066a006c00501e200344d280f307f2065a080c00504e103ce0ad800d800a00344ce407b800a0db2006c00501e200344d2815b06d9013623d86b318e90036002899b000a0a2c00280f1098200341fc84df08f614545558aa9155a2fbc62c8c5f18ca1c4c07980030f921f8402688871052086c06382bf027233b202ac7c90d6a00a407a89230206095446681c90e6a1602026c0050d6a01ec01480f518be06c409e87371ba2040434889bd11de0f72001c6b518b22fbc0148be10262239c472888d112a22d402a810118aa01341dd8003089103ce00280f1001a0fe4072836d028a1dcc02180e9800a02a40bc40e5898200a426f847b0a2a2aac62c80f5155a1c4c5548c5f0e6e210c0748be104aa015460180e5056a08ba072c0e5089103a600284df098211ec28a8aa918be1cdc42181b11ba200a45558c5901ea2ab46328bef192e1a4447588ed15862cfc3f18149110e20a4134835301e61ab40d180e8829300a407a8923020609544e588d903921864551807909ed00360068041800a266a006c00501e2137c006828b0fb600a4260801908f614545558aad18b21c4c0f98e5700990036002828b01e200a4260801909be11ec28a8aab15522ab464b8c590362317c63280f5001a1f0c02082551072031a006c005003203c4260802909be11ec28a8aab155a1c4c5f78be1012a003409c83488083001401481f30032395c07a8e411a16248c3e1813b11b209544f58735018e072c551837f106e01040a7413d84aa040c0e781e08273001401480db0b0600ec131413188d22caa092c0c517fd048e00280a9065e0afc08c40f1800a09dc06c80ef82b6079a06cc005051d00461728010819312fc4b7811c8163300c3be8af118aa1a8430c40af85ca12fc5348ce50a260a7c5558aad1a8e29643f98c8b05cd028e4ba835711720324556408f81be2bc2034c8b900d20e0a002c1ef000901fe0058bcd0c2a1822034c94b0da62542012c1230b31004625f8372800b0044002898112fe06744b4897d03ae05cc070847d00fe0efc09e816d01de34d44f889f317de)))) (q (q (ReplayFast.packedGroup 6 0x1c4405d805100c2320c058812c80ab01542bf800480ab001402d80310006022c094403b80d6057403b80f109be001439480690006118c5548c5f00e62ac46388aad0e262aac6a3803b0d661d8407380d101da00e402a85de80ef000c002805b00eb021c0a4819680e721146614055800603c423c84b709560152035c0050006016c043872901e2137c000808100d20ef42318aab15522ac4045857f17de351c62f8c71013a1d8405084bd0d661a6c35284b1062208f4578864317122814681837300a2018447d8d0b129901a6002800300b6021c018405b82b60016002804080a701841518c0101822bea002c17d01e2001400088ab000634241088aa91912317c03d84bd01422ab43898a591556351c5f7803108f2060c01d805317c20b6410280df01d6190c57883b100b61ddc03085de80b72e2403a80f109be000c0008157035a0a840df4053800603c46848211155a00ec25e80a11552317c5558d4717de137c3e587d7043a031c2ef820500a2037c0758cb28077072403b4031829e26aa002c01f030605f407880030fba0f5c23c800104222aac5568aaf17de351c3898c8117c2025400280a1097a01140418213110207944158b5f00761ab445183b111c2037c25880308077000c07883d704222abc64087dd008a22040508aab1a8e12f410981e516be020c23c8aad0e262f845f7800101462fb45ee8204800b000c07883d704222ab452c87dd08f200ec3568005105220e40bb803300ca063c089831d06a20422002c0030fba03c423c83d704222ab43898be1155e32045548c5f09be0004440809f000a01244a888e112961cbc059403b800603c41eb8211155a1c4c52c8c650fba11e40518bed11ca22d40028829105620e43ee83d708f200cc032806b03f60c743cc81c705d900ce09c8193033a040c2b481150f020462002c00301e20f5c1088aaf19022aac5f787dd1102027c01c8049007e016c65680b0800700140988005020200cc0298081000205a400281670006137401d83b900e62ac46388aa918be2aac6a38bef097a02843598dfd009a00f46a78acf0116062c443827f171229244148787056e055a01dc0050202014c0458053000200cc0b4800502ce34dc2bf80a90075014e002817c806700140ad817c800b001403481690002014a002c03301e2000c057800502ba00043ff8182800b01a40b680af02d203c400180011356221c455885110ae0bdc0ae8699097a02040024053844e26aa019c0f1000602bc1dc84ed00662ac46388aa918be2aac6a3806902d202fc02087290d661d8407380d101da022c443827f10521e1c0638ea7087e2bc445c8052817f03c400180af077213b40198ab118e201a400080bf11561ca435980810ec102fe0348169135502be05f857f015d02fe000806902d2341a057c00100d205a44d588ab015e022c05bc0a9021a080c074403b821a00ec05540af800201a40788169135622ac44380a9052a045c14980bf179e04643fc8c0c80d301a40ad804080d301a40ad818280e3050c4c6406981e2000c00f8071078a20e42768033155e320404f8aa918be031c5558d4717de000402280a1097a22041b787c3067a300c6418b8700d2081406f80eb15e101c6038872f0e6e000c07883c5107213b40198aa918be031c5568c65191211ec05740b3851a2bc420788728163016c6548d0a815f02a40bc80ab05aa0e640978143028e094c0798c3103f2067434c8126815702a40bc832f057a0614091809381e602462b4819c80e305e400180f1078a20e42768033155e320404f8aa918be031c64481b115562fbc661800d1d4e253c45c8091003e04bc0a180a901e6024c03880db11a6220401c804900b608f204fc0590f9e2202038c00301e20f1427680331552317c41c8ea71172253c0d8800d198605e40638aad18ca32245558bef08f601c4048812f028603cc04980db03f2091411a409187320e5c17587f106e901c600180f1078a13b40198aa918be20e475388b9036200345568c65191211ec25684b9062a01c46118c24801b051c12340038006022c0064027813e041c0d5400d801a009a031c1c703f101560008c55028100f605080aa803705ac197805501e500360ad80038002055400680d907a2010405084bd008a000c28b8aab1a8e0dbc19b8373155a1c4c5f78aa902d6025c0c1817d08f6006c414882b10f2068c64e8be105aa1cf4286848f015e028410280df01d600f43a4401b82d6007c0c180d908f6003402283d10082028425e80030a2e2aac6a38373053a0dbc5578c811552317c5f7817d0152220400d80c70f86024419a82d50e7a122420e80710e5e018c057c1c90641018e050820502de03ac0318c8280e325444a787f1093200c2031caf1067e2a1a006c00102aa05ac04a801f015200340c9405d857605ac09e8bac80b712b425c803080ab0af40b0403b889e1222009c0a902d603cc0ce81a7089a0e52006c19d02060bc42b481228007036426f817c8003000404580550002000c00984dd1092003425f82e500762aac5548c5918be248c6a9889306a61cdc0be403b801a004c00184bf1a99004e000829b0002022c0098041030600a400680a100060f2425f800105ca03240e281511556325c5f78d4718b208ec11e801106de395c4918497018619641518ebb069a29842ac8413152a) (q (ReplayFast.packedGroup 6 0x66000878700120f5c3ee847d0026262470e8aad14b20b6455481b11556316400380950e8a007c41480ed016a031407a8cb101a604bc6af85650ace0e3c3c2400f800200241eb87dd08fa004c4c48e1d155a296416c8c65155206c45558bef000e025400f84db105e20d46fa8acb160a003c2af801900f22ffc06a81430476037c1e3401988fa0b64007836300ae0dfc047823c802700040038009012a1d141eb898908fa20a400c84cd0026006c6984013827218240bb802d002603ea00cc009012a0f5c4c48067155a296400c801b80022aac3a28173131200e400f8991026d0066003882902720f5c23e87dd02ee006418e82d5193a0d4400f818f0065006603280850045005e118800f00da0742007c0b50249002606c8001012a001c4c4847b00320f1426d804f15562aa45568d4715ba06c43898009008a028425e836f06e60e3443c800f18021e6c15682af11ce1aec35186ad00561b4406f8036801f000400c8009002226444c484db078a013c5558d47008a028425e837318fa003c5568c6517de11ec04a8007017237d452580170d321a8c356875715e21b7c6564009812a006400f8025000202a40bc8023030a1d1400388290036002447f801c804b025400c801f09b60f1409088e90035008e00080071052024c6af401b800205e40548745000e20a4055801b0ee6049c0d48598803700045fb84570f7a0c0c0c388ca8033000423d8989012a1d140038829027205cc304801907a234c400f8aab015215942b3803902e20e3c00d40198002001c414813900ba0e2a009c00110c61002006c001057a0afc15d8161182e0e2a003c17d0026008c3f080d908f2001c1da80190292053c0c186b50082021426d800c8047001c0b48019803e004e0be8001000e004c4c8804101b2060c23d83b50032008c018814909b612f42888aab15522fbc6a38c89004a05340a5803505120e5c1cc833b00a2366c0d0803d13aa223c0de402580020852011c01901b2060c00389890fba008c02f81768033000406c80131322060c23d8007076a05a40b581790152262426d8045097a02846758aab155a2abc04a8d4718ca32043a2800f00760dcc63e809f11021f0c09d877d1496005c34c8024802f2e6c00b8bff056e071c1d64013808203640098981000e0ed42608601155e320400c8149029e0b9403b817c8027004c0204021802e00840fe4013800e05e40b580d9002205f2003c17d0082000400389951322259c06c8013078a011c0468aaf1902006400f8068802700040038995003e004a01cc3d100d5004e00080d9000e2644260899512ce004c02d818307a201ac67f40138002001c4ca899101b20f5c0384007800e05f2006c0a1097a00342888aab15522ab464b8d471912319402a805303f6094c29040079356001c00980410047036426d87dd07ae262423c8e1d15562aa45568aaf17de322452c8c8103060b6404f888100be012401f8039000600146b7839907260c740a180790045004e020818301b2001c3ee898900be007c009405f87ae011425e805e802700040038061012a03dc04b874502e621b42b3856506ce18241c7835101f5001e0008061028a007c06c89890152004c26d83c5000e01140208183026a028425e847b15562aa45568aaf1a8e32246328c811c8631f41b9803b013e220414e813b0f860cd41978c8305aa113c1cc8489028e10745ff8ccf002e067c0e481f4800f000400380950e89001e03086c5000e1dd2009c001015203644c480610082060c23d807d0026028402284bd0a362aac6a38373053a025404b832f0e8a05cc436817105e615941c786090037033407d401381b2060c054805d002606041828bcf00360bcc3c2400781521dbc61c8599031215ac0ce800680fb00040c180a9075e0f44009818102c201f427787690a82166a03ec0010a061b143ba87030382069460b8c3302f633ca030c17d00c226aa039c9231242224c34a4011800212fc17283b9130200a470280a1155603745f78d4718b208f469d87f3002203fc6a9819100420adc47e8b7d148101ae00084bf00d5018600f80d900c234240388073135501de00084bf08f2136c4c085131556351c007811b1552322462c8bef0052028407f8d5301ba09b43f9852111fa051c693407381b2136c684898100322d6464b808d00ce0a02038c00101b2260402084c10c022aac5578c8100320594035c0a102a5006600c842480c3018403489ab01b20104023c001097e0b941dc84db130200a470280a10242011c55580dd0f9e1f0c5f78d4704da1fcc0ba40698002036426d8981026601041e28019011a13040148aab15522abc0908c591912320407a809511021f0c05582d507320e4c0a187f10932026a030c00101b2260402084c10086060c23d805b01420f4428d81531555016e04a8001015205cc04881708087000460d400d88ee0ef425e80a10a222aac5548aad1a8e06c452c805500760214038800d008608fa02ac19f00f9000602a800112ea036202ac9730001014619c833d067635bc030810e80871f643e68c9e80770cf4028836e800b12e404c4003895a0eda000c03b02620014045803b020200ec07880050102000c02a83bd09ba11bc5588c710afe2ab43898aab1a8e2fbc02d847900021acc3b08acf0e42010c05084bd007a08ec6fe81410762) (ReplayFast.packedGroup 4 0x3cc08a8295022100160008003001e001c0f38017028a12fc1728089179a05a44c5847b0d661d840268b191646133426884d709b6012c6a38c59014a328407a8923066e2254449818d150e291c002800906e10016001800703ce11ec00786b301420012007c003001e001c03a400f801e045c0bc8007002602a407980170016061200bc08b0005004e2bf8002801f000c07782950005001e0ad80038002000c00389950cf5000e0c1817d00060102004c021056d001650180bd023e06dc031400381b2002423e87dd000e26241eb8095002620d400f8e1d15562aa45568bef14b20b640028017001e02840014017800200243ee847d1312001c04a87450026007c70e8aad0e2600141eb8a5905b231945558add17de2aa426d8835105212b425c84c1132204ac00c8a8715023154565801716ca02e42af80590036190431f88c100de23843cb80368037000458281b108fa006c03c8bff01aa050c1e3401b80ae119200cc00109b610f40e482d70a122a0c4808bf8801f00243ee847d1312001c04a8013003e3874556800507ae296416c8aab17de2aa441a800f0032000e00d8002800b000400e400389b611f4002823d0476000c543820d0412072416b8c3111762a0a00dc0011596157c00d801d8dbe00a44c88266803708f411d819f01a9))) (q (ReplayFast.packedGroup 3 0x52000c001002e0852017c017005d000e18880028067021c00140319c0a03c2016c001002e21b2015c005014d00a60008958804f00040a24025802e04e2011c7230005008625e80f0803f0ee4078401d8102000a00dc0f11316000a00cc0170c11003e07880030002262c039400d800a000442e8149001a003c06b84fd069e33b41d5819c801f0014013400b800a0572004c101000b00040018017000a001c5e6857f02523172002c005002e000c000815f0ea215fc0ad80ad0152002c0b480f3197201fa002c003000e0014043801700020b42002c0010006001c0f38169002e2f340028717002602a4005818502fe) (q (ReplayFast.packedGroup 2 0x3e406680cb003200a4650400380020034019807a8003004c00080070292001401989aa8003001c00580010022009a000c00b0142007c01080311556351c01d8bef155206c462c800700020284010800309620b9407a8e4101fa046c1b7800f00460052008c01101e100160028017016d005600280f1002e) (ReplayFast.packedGroup 0 0x2c00e801b0012001c0008003002600940a7802b01e6002c016802f0086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700175 : (runProg 6 (evenMask 217) (s700175,get4 s700175 0) p700175).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.pinC 24 0 (by decide))
  have Z1255 := (m.pinC 24 1 (by decide))
  have Z1256 := (m.upC 24 0 [25, 26] (by decide))
  have Z1257 := (m.upC 24 0 [25, 28] (by decide))
  have Z1261 := (m.upC 24 0 [26, 28] (by decide))
  have Z1271 := (m.lowC 24 0 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1272 := (m.upC 24 1 [25, 26] (by decide))
  have Z1273 := (m.upC 24 1 [25, 28] (by decide))
  have Z1277 := (m.upC 24 1 [26, 28] (by decide))
  have Z1287 := (m.lowC 24 1 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2086 := (m.upC 40 0 [41, 44] (by decide))
  have Z2090 := (m.upC 40 0 [42, 44] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2120 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2208 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2288 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.filledC 7 (by decide))
  have Z3894 := (m.forcedC 8 0 (by decide))
  have Z3895 := (m.forcedC 8 1 (by decide))
  have Z3896 := (m.filledC 11 (by decide))
  have Z3897 := (m.filledC 13 (by decide))
  have Z3898 := (m.filledC 14 (by decide))
  have Z3899 := (m.forcedC 16 0 (by decide))
  have Z3900 := (m.forcedC 16 1 (by decide))
  have Z3901 := (m.filledC 19 (by decide))
  have Z3902 := (m.filledC 21 (by decide))
  have Z3903 := (m.filledC 22 (by decide))
  have Z3904 := (m.filledC 31 (by decide))
  have Z3905 := (m.forcedC 32 0 (by decide))
  have Z3906 := (m.forcedC 32 1 (by decide))
  have Z3907 := (m.filledC 35 (by decide))
  have Z3908 := (m.filledC 37 (by decide))
  have Z3909 := (m.filledC 38 (by decide))
  have Z3910 := (m.filledC 47 (by decide))
  have Z3911 := (m.filledC 55 (by decide))
  have Z3912 := (m.forcedC 56 0 (by decide))
  have Z3913 := (m.forcedC 56 1 (by decide))
  have Z3915 := (m.filledC 61 (by decide))
  have Z3916 := (m.filledC 62 (by decide))
  intro h40 h60 h80 h94 h109 h116 h118
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u25 := Z1254
  have u89 := Z1255
  have u104 := (R u40 Z2030 40)
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u124 := (R u60 Z3052 60)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700175 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z2731 u118 118),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u80 Z602 80),Z3417,(R u80 Z602 80),(R u80 Z602 80)⟩,Z1247,Z2023⟩,⟨⟨Z159,Z2862,Z159,Z159⟩,⟨(R u80 Z816 80),Z3555,(R u80 Z816 80),(R u80 Z816 80)⟩,Z1428,(R u41 Z2186 41)⟩,⟨⟨Z270,Z3135,Z270,Z270⟩,⟨(R Z986 u81 81),Z3721,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1596,Z2366⟩,⟨⟨(R u40 Z357 40),(R u60 Z3277 60),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R (R Z1145 u94 94) u118 118),Z3867,(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,Z1828,(R u113 Z2507 113)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2754,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z667 u73 73) u109 109),Z3445,(R (R Z667 u73 73) u109 109),(R (R Z667 u73 73) u109 109)⟩,(R u25 Z1290 25),(R u40 Z2041 40)⟩,⟨⟨Z182,Z2965,Z182,Z182⟩,⟨Z895,Z3595,Z895,Z895⟩,(R u89 Z1485 89),Z2232⟩,⟨⟨Z292,Z3182,Z292,Z292⟩,⟨Z1017,Z3763,Z1017,Z1017⟩,(R u80 Z1651 80),Z2388⟩,⟨⟨Z471,Z3310,Z471,Z471⟩,⟨Z1180,Z3883,Z1180,Z1180⟩,Z1879,(R u113 Z2557 113)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2803,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z722 u94 94),Z3488,(R Z722 u94 94),(R Z722 u94 94)⟩,(R u25 Z1343 25),(R u41 Z2090 41)⟩,⟨⟨(R u1 Z206 1),(R Z3025 u57 57),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z924,Z3641,Z924,Z924⟩,Z1516,Z2264⟩,⟨⟨Z310,Z3228,Z310,Z310⟩,⟨Z1056,Z3803,Z1056,Z1056⟩,Z1753,Z2414⟩,⟨⟨(R Z508 u73 73),Z3330,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1208,Z3911,Z1208,Z1208⟩,(R u40 Z1936 40),(R Z2626 u116 116)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2827,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u80 Z756 80),Z3521,(R u80 Z756 80),(R u80 Z756 80)⟩,Z1400,(R u105 Z2146 105)⟩,⟨⟨Z251,(R u60 Z3074 60),Z251,Z251⟩,⟨Z946,Z3689,Z946,Z946⟩,Z1567,Z2331⟩,⟨⟨Z336,Z3261,Z336,Z336⟩,⟨Z1102,Z3848,Z1102,Z1102⟩,(R Z1789 u33 33),(R Z2458 u16 16)⟩,⟨⟨(R Z562 u73 73),Z3361,(R Z562 u73 73),(R Z562 u73 73)⟩,Z1229,Z1977,(R u60 Z2648 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2742,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z620,Z3425,Z620,Z620⟩,Z1252,(R Z2027 u104 104)⟩,⟨⟨Z164,(R (R Z2890 u104 104) u118 118),Z164,Z164⟩,⟨(R u80 Z820 80),Z3561,(R u80 Z820 80),(R u80 Z820 80)⟩,(R Z1443 u124 124),(R u105 Z2199 105)⟩,⟨⟨Z277,Z3158,Z277,Z277⟩,⟨Z993,Z3735,Z993,Z993⟩,Z1600,Z2370⟩,⟨⟨(R u80 Z381 80),(R u60 Z3282 60),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1160,Z3871,Z1160,Z1160⟩,(R u40 Z1836 40),(R u49 Z2523 49)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2787,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z676,Z3451,Z676,Z676⟩,(R u25 Z1297 25),(R u40 Z2045 40)⟩,⟨⟨Z186,Z2992,Z186,Z186⟩,⟨Z899,Z3614,Z899,Z899⟩,(R u89 Z1492 89),(R u60 Z2237 60)⟩,⟨⟨Z297,(R Z3207 u94 94),Z297,Z297⟩,⟨Z1029,Z3769,Z1029,Z1029⟩,Z1724,Z2392⟩,⟨⟨Z475,Z3317,Z475,Z475⟩,⟨Z1195,Z3893,Z1195,Z1195⟩,(R Z1896 u33 33),(R u49 Z2578 49)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2807,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z737,Z3495,Z737,Z737⟩,(R u25 Z1357 25),Z2117⟩,⟨⟨(R u65 Z225 65),(R (R Z3048 u121 121) u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z928,Z3647,Z928,Z928⟩,Z1520,(R u41 Z2277 41)⟩,⟨⟨Z318,Z3232,Z318,Z318⟩,⟨(R Z1065 u17 17),Z3823,(R Z1065 u17 17),(R Z1065 u17 17)⟩,Z1757,Z2418⟩,⟨⟨Z518,Z3335,Z518,Z518⟩,Z1212,(R u40 Z1940 40),(R u60 Z2636 60)⟩⟩,⟨⟨⟨Z147,Z2831,Z147,Z147⟩,⟨(R u80 Z804 80),Z3528,(R u80 Z804 80),(R u80 Z804 80)⟩,(R u60 Z1404 60),(R u105 Z2151 105)⟩,⟨⟨Z258,Z3105,Z258,Z258⟩,⟨Z956,Z3697,Z956,Z956⟩,Z1571,Z2338⟩,⟨⟨Z343,(R u60 Z3265 60),Z343,Z343⟩,⟨Z1116,Z3855,Z1116,Z1116⟩,Z1798,(R u80 Z2468 80)⟩,⟨⟨Z569,Z3378,Z569,Z569⟩,Z1233,(R u40 Z1986 40),(R u49 Z2686 49)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2746,Z35,Z35⟩,⟨Z627,Z3432,Z627,Z627⟩,(R u25 Z1261 25),(R u40 Z2033 40)⟩,⟨⟨Z174,(R u60 Z2957 60),Z174,Z174⟩,⟨(R u80 Z824 80),Z3570,(R u80 Z824 80),(R u80 Z824 80)⟩,(R u25 Z1452 25),(R u105 Z2209 105)⟩,⟨⟨Z284,Z3167,Z284,Z284⟩,⟨Z999,Z3753,Z999,Z999⟩,(R Z1627 u16 16),Z2374⟩,⟨⟨(R u80 Z387 80),Z3293,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1169,Z3875,Z1169,Z1169⟩,Z1859,(R u49 Z2527 49)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2792,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z688,Z3456,Z688,Z688⟩,(R u89 Z1317 89),(R u40 Z2049 40)⟩,⟨⟨Z190,(R (R Z2996 u121 121) u124 124),Z190,Z190⟩,⟨Z903,Z3618,Z903,Z903⟩,Z1508,Z2241⟩,⟨⟨Z302,Z3211,Z302,Z302⟩,⟨(R Z1039 u116 116),Z3776,(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R Z1734 u33 33),Z2399⟩,⟨⟨(R Z480 u9 9),Z3321,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z1199,Z3901,Z1199,Z1199⟩,Z1907,(R u49 Z2590 49)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2816,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z741,Z3505,Z741,Z741⟩,(R u89 Z1370 89),(R u41 Z2121 41)⟩,⟨⟨(R u65 Z233 65),(R u60 Z3056 60),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z933 u81 81),Z3660,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1556,(R u41 Z2287 41)⟩,⟨⟨Z328,Z3236,Z328,Z328⟩,⟨Z1071,Z3828,Z1071,Z1071⟩,Z1765,Z2428⟩,⟨⟨Z529,Z3341,Z529,Z529⟩,Z1216,Z1957,Z2640⟩⟩,⟨⟨⟨Z151,Z2836,Z151,Z151⟩,⟨(R u80 Z808 80),Z3536,(R u80 Z808 80),(R u80 Z808 80)⟩,Z1408,Z2170⟩,⟨⟨Z262,Z3113,Z262,Z262⟩,⟨Z968,Z3704,Z968,Z968⟩,Z1583,Z2342⟩,⟨⟨Z347,(R u60 Z3269 60),Z347,Z347⟩,⟨Z1120,Z3859,Z1120,Z1120⟩,Z1808,(R u80 Z2477 80)⟩,⟨⟨Z580,Z3393,Z580,Z580⟩,Z1238,Z2015,(R u49 Z2699 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2750,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z639 u9 9),Z3437,(R Z639 u9 9),(R Z639 u9 9)⟩,(R u89 Z1277 89),(R u40 Z2037 40)⟩,⟨⟨Z178,(R u60 Z2961 60),Z178,Z178⟩,⟨(R u80 Z828 80),Z3579,(R u80 Z828 80),(R u80 Z828 80)⟩,(R u25 Z1465 25),Z2223⟩,⟨⟨Z288,Z3178,Z288,Z288⟩,⟨Z1011,Z3759,Z1011,Z1011⟩,(R Z1631 u16 16),Z2384⟩,⟨⟨(R u80 Z396 80),Z3300,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1173,Z3879,Z1173,Z1173⟩,(R (R Z1869 u104 104) u116 116),(R u49 Z2531 49)⟩⟩,⟨⟨⟨Z87,Z2796,Z87,Z87⟩,⟨(R Z694 u16 16),Z3463,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u89 Z1324 89),(R u40 Z2055 40)⟩,⟨⟨(R u1 Z195 1),(R u60 Z3006 60),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z908 u17 17),Z3633,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1512,Z2256⟩,⟨⟨Z306,Z3224,Z306,Z306⟩,⟨Z1044,Z3783,Z1044,Z1044⟩,Z1749,Z2403⟩,⟨⟨Z498,Z3325,Z498,Z498⟩,⟨Z1203,Z3907,Z1203,Z1203⟩,(R (R Z1923 u97 97) u109 109),(R u113 Z2613 113)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2820,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z746 u16 16),Z3510,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u89 Z1381 89),(R u41 Z2127 41)⟩,⟨⟨Z244,(R u60 Z3066 60),Z244,Z244⟩,⟨Z942,Z3668,Z942,Z942⟩,Z1560,(R u41 Z2294 41)⟩,⟨⟨Z332,Z3247,Z332,Z332⟩,⟨Z1084,Z3832,Z1084,Z1084⟩,Z1784,(R u40 Z2437 40)⟩,⟨⟨(R Z538 u9 9),Z3351,(R Z538 u9 9),(R Z538 u9 9)⟩,Z1220,(R Z1972 u104 104),Z2644⟩⟩,⟨⟨⟨Z155,(R u40 Z2846 40),Z155,Z155⟩,⟨(R u80 Z812 80),Z3542,(R u80 Z812 80),(R u80 Z812 80)⟩,(R u60 Z1412 60),(R u41 Z2181 41)⟩,⟨⟨Z266,Z3121,Z266,Z266⟩,⟨Z980,Z3713,Z980,Z980⟩,Z1588,Z2347⟩,⟨⟨Z352,Z3273,Z352,Z352⟩,⟨Z1133,Z3863,Z1133,Z1133⟩,(R Z1817 u97 97),(R u49 Z2491 49)⟩,⟨⟨(R Z588 u16 16),Z3399,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1243,Z2019,(R u113 Z2720 113)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2736,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u80 Z610 80),Z3418,(R u80 Z610 80),(R u80 Z610 80)⟩,Z1248,(R Z2024 u104 104)⟩,⟨⟨Z160,Z2875,Z160,Z160⟩,⟨(R u80 Z817 80),Z3557,(R u80 Z817 80),(R u80 Z817 80)⟩,Z1431,Z2195⟩,⟨⟨Z272,(R (R Z3154 u109 109) u121 121),Z272,Z272⟩,⟨(R Z988 u81 81),Z3722,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1597,Z2367⟩,⟨⟨(R u40 Z366 40),Z3279,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R (R Z1146 u94 94) u118 118),Z3868,(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,(R u40 Z1831 40),(R u113 Z2511 113)⟩⟩,⟨⟨⟨Z61,Z2755,Z61,Z61⟩,⟨(R (R Z669 u73 73) u109 109),Z3446,(R (R Z669 u73 73) u109 109),(R (R Z669 u73 73) u109 109)⟩,(R u25 Z1291 25),(R u40 Z2042 40)⟩,⟨⟨Z183,(R Z2971 u57 57),Z183,Z183⟩,⟨Z896,Z3596,Z896,Z896⟩,(R u89 Z1486 89),(R u60 Z2233 60)⟩,⟨⟨Z293,Z3184,Z293,Z293⟩,⟨Z1018,Z3764,Z1018,Z1018⟩,(R u80 Z1652 80),Z2389⟩,⟨⟨Z472,(R Z3312 u124 124),Z472,Z472⟩,⟨Z1187,Z3884,Z1187,Z1187⟩,Z1880,(R u113 Z2558 113)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2804,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z724,Z3489,Z724,Z724⟩,(R u25 Z1345 25),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨(R u1 Z211 1),Z3042,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z925,Z3642,Z925,Z925⟩,Z1517,Z2267⟩,⟨⟨Z314,Z3229,Z314,Z314⟩,⟨Z1057,Z3813,Z1057,Z1057⟩,Z1754,Z2415⟩,⟨⟨(R Z509 u73 73),Z3331,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨Z1209,Z3915,Z1209,Z1209⟩,(R u40 Z1937 40),(R u60 Z2633 60)⟩⟩,⟨⟨⟨Z139,Z2828,Z139,Z139⟩,⟨(R u80 Z757 80),Z3522,(R u80 Z757 80),(R u80 Z757 80)⟩,(R u60 Z1401 60),(R u105 Z2147 105)⟩,⟨⟨Z255,(R u60 Z3075 60),Z255,Z255⟩,⟨Z953,Z3690,Z953,Z953⟩,Z1568,Z2332⟩,⟨⟨Z340,Z3262,Z340,Z340⟩,⟨Z1104,Z3849,Z1104,Z1104⟩,(R Z1791 u33 33),Z2464⟩,⟨⟨Z565,Z3372,Z565,Z565⟩,Z1230,(R u40 Z1982 40),Z2651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2743,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z621,Z3427,Z621,Z621⟩,Z1253,(R Z2028 u104 104)⟩,⟨⟨Z165,(R (R Z2891 u104 104) u116 116),Z165,Z165⟩,⟨(R u80 Z821 80),Z3564,(R u80 Z821 80),(R u80 Z821 80)⟩,(R Z1445 u124 124),(R u105 Z2200 105)⟩,⟨⟨Z281,Z3163,Z281,Z281⟩,⟨Z995,Z3741,Z995,Z995⟩,Z1601,Z2371⟩,⟨⟨Z382,(R u60 Z3283 60),Z382,Z382⟩,⟨Z1161,Z3872,Z1161,Z1161⟩,(R u40 Z1837 40),(R u49 Z2524 49)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2789,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z677,Z3452,Z677,Z677⟩,(R u25 Z1298 25),(R u40 Z2046 40)⟩,⟨⟨Z187,(R (R Z2993 u121 121) u124 124),Z187,Z187⟩,⟨Z900,Z3615,Z900,Z900⟩,Z1502,Z2238⟩,⟨⟨Z298,(R (R Z3208 u94 94) u118 118),Z298,Z298⟩,⟨Z1036,Z3771,Z1036,Z1036⟩,Z1725,Z2396⟩,⟨⟨Z476,Z3318,Z476,Z476⟩,⟨Z1196,Z3896,Z1196,Z1196⟩,(R Z1897 u33 33),(R u49 Z2579 49)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2808,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z738,Z3496,Z738,Z738⟩,Z1366,(R u41 Z2118 41)⟩,⟨⟨(R u65 Z226 65),(R (R Z3049 u121 121) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z929,Z3649,Z929,Z929⟩,Z1525,(R u41 Z2281 41)⟩,⟨⟨Z319,Z3233,Z319,Z319⟩,⟨(R Z1067 u17 17),Z3824,(R Z1067 u17 17),(R Z1067 u17 17)⟩,(R Z1760 u97 97),Z2425⟩,⟨⟨Z519,Z3337,Z519,Z519⟩,Z1213,Z1943,(R u60 Z2637 60)⟩⟩,⟨⟨⟨Z148,Z2832,Z148,Z148⟩,⟨(R u80 Z805 80),Z3530,(R u80 Z805 80),(R u80 Z805 80)⟩,Z1405,(R u105 Z2152 105)⟩,⟨⟨Z259,Z3107,Z259,Z259⟩,⟨(R Z960 u17 17),Z3699,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1572,Z2339⟩,⟨⟨Z344,Z3266,Z344,Z344⟩,⟨Z1117,Z3856,Z1117,Z1117⟩,Z1799,(R u80 Z2471 80)⟩,⟨⟨Z573,Z3388,Z573,Z573⟩,Z1234,(R u40 Z1987 40),(R u49 Z2688 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2747,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z628,Z3433,Z628,Z628⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R u40 Z2034 40)⟩,⟨⟨Z175,(R u60 Z2958 60),Z175,Z175⟩,⟨(R u80 Z825 80),Z3572,(R u80 Z825 80),(R u80 Z825 80)⟩,(R u25 Z1453 25),(R u105 Z2210 105)⟩,⟨⟨Z285,Z3168,Z285,Z285⟩,⟨Z1005,Z3755,Z1005,Z1005⟩,Z1628,Z2375⟩,⟨⟨(R u80 Z390 80),Z3294,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1170,Z3876,Z1170,Z1170⟩,(R (R Z1865 u104 104) u116 116),(R u49 Z2528 49)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2793,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z689,Z3458,Z689,Z689⟩,(R u89 Z1318 89),(R u40 Z2050 40)⟩,⟨⟨Z192,Z2999,Z192,Z192⟩,⟨(R Z904 u17 17),Z3619,(R Z904 u17 17),(R Z904 u17 17)⟩,Z1509,(R u60 Z2242 60)⟩,⟨⟨Z303,Z3219,Z303,Z303⟩,⟨(R Z1040 u116 116),Z3778,(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R Z1735 u33 33),Z2400⟩,⟨⟨(R Z481 u9 9),Z3322,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨Z1200,Z3902,Z1200,Z1200⟩,Z1913,(R u49 Z2591 49)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2817,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z742,Z3506,Z742,Z742⟩,(R u89 Z1371 89),(R u41 Z2123 41)⟩,⟨⟨(R u65 Z237 65),(R u60 Z3060 60),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z934 u81 81),Z3661,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1557,(R u41 Z2288 41)⟩,⟨⟨Z329,Z3240,Z329,Z329⟩,⟨Z1072,Z3829,Z1072,Z1072⟩,Z1770,(R Z2431 u109 109)⟩,⟨⟨Z530,Z3343,Z530,Z530⟩,Z1217,Z1959,Z2641⟩⟩,⟨⟨⟨Z152,Z2839,Z152,Z152⟩,⟨(R u80 Z809 80),Z3538,(R u80 Z809 80),(R u80 Z809 80)⟩,(R u60 Z1409 60),(R u41 Z2171 41)⟩,⟨⟨Z263,Z3114,Z263,Z263⟩,⟨Z969,Z3706,Z969,Z969⟩,Z1584,Z2343⟩,⟨⟨Z348,(R u60 Z3270 60),Z348,Z348⟩,⟨Z1121,Z3860,Z1121,Z1121⟩,Z1809,(R u80 Z2480 80)⟩,⟨⟨Z581,Z3394,Z581,Z581⟩,Z1239,Z2016,Z2705⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z2751,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z640 u9 9),Z3439,(R Z640 u9 9),(R Z640 u9 9)⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R u40 Z2038 40)⟩,⟨⟨Z179,(R u60 Z2962 60),Z179,Z179⟩,⟨(R u80 Z829 80),Z3589,(R u80 Z829 80),(R u80 Z829 80)⟩,(R u25 Z1466 25),(R u60 Z2229 60)⟩,⟨⟨Z289,Z3179,Z289,Z289⟩,⟨Z1012,Z3760,Z1012,Z1012⟩,(R Z1632 u16 16),Z2385⟩,⟨⟨(R Z402 u104 104),Z3304,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1174,Z3880,Z1174,Z1174⟩,(R (R Z1870 u104 104) u116 116),(R u49 Z2532 49)⟩⟩,⟨⟨⟨Z88,Z2797,Z88,Z88⟩,⟨(R Z695 u16 16),Z3464,(R Z695 u16 16),(R Z695 u16 16)⟩,(R Z1340 u94 94),(R u40 Z2056 40)⟩,⟨⟨(R u1 Z199 1),(R u60 Z3009 60),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z920,Z3635,Z920,Z920⟩,Z1513,Z2258⟩,⟨⟨Z307,Z3225,Z307,Z307⟩,⟨Z1045,Z3784,Z1045,Z1045⟩,Z1750,Z2404⟩,⟨⟨Z503,Z3326,Z503,Z503⟩,⟨Z1204,Z3908,Z1204,Z1204⟩,Z1924,(R u113 Z2614 113)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2821,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z747 u16 16),Z3512,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u89 Z1382 89),Z2143⟩,⟨⟨Z247,(R u60 Z3068 60),Z247,Z247⟩,⟨Z943,Z3670,Z943,Z943⟩,Z1561,(R u41 Z2295 41)⟩,⟨⟨Z333,Z3258,Z333,Z333⟩,⟨(R Z1093 u81 81),Z3842,(R Z1093 u81 81),(R Z1093 u81 81)⟩,(R Z1786 u33 33),(R u40 Z2440 40)⟩,⟨⟨Z556,Z3352,Z556,Z556⟩,Z1221,(R (R Z1973 u104 104) u118 118),(R u60 Z2645 60)⟩⟩,⟨⟨⟨Z156,(R u40 Z2850 40),Z156,Z156⟩,⟨(R u80 Z813 80),Z3543,(R u80 Z813 80),(R u80 Z813 80)⟩,(R u60 Z1413 60),(R u41 Z2182 41)⟩,⟨⟨Z267,(R Z3130 u57 57),Z267,Z267⟩,⟨Z981,Z3715,Z981,Z981⟩,Z1593,Z2348⟩,⟨⟨Z353,Z3274,Z353,Z353⟩,⟨(R Z1142 u94 94),Z3864,(R Z1142 u94 94),(R Z1142 u94 94)⟩,Z1818,(R u49 Z2495 49)⟩,⟨⟨(R Z590 u16 16),Z3412,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1244,Z2020,(R u113 Z2724 113)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2737,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z615,Z3420,Z615,Z615⟩,Z1249,(R Z2025 u104 104)⟩,⟨⟨Z161,(R (R (R Z2887 u104 104) u116 116) u118 118),Z161,Z161⟩,⟨(R u80 Z818 80),Z3559,(R u80 Z818 80),(R u80 Z818 80)⟩,Z1434,(R u105 Z2197 105)⟩,⟨⟨Z275,(R (R Z3156 u109 109) u121 121),Z275,Z275⟩,⟨Z989,Z3724,Z989,Z989⟩,Z1598,Z2368⟩,⟨⟨(R u40 Z369 40),Z3280,(R u40 Z369 40),(R u40 Z369 40)⟩,⟨(R (R Z1147 u94 94) u118 118),Z3869,(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,Z1834,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2757,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z670 u73 73) u109 109),Z3447,(R (R Z670 u73 73) u109 109),(R (R Z670 u73 73) u109 109)⟩,(R u25 Z1294 25),(R u40 Z2043 40)⟩,⟨⟨Z184,Z2989,Z184,Z184⟩,⟨Z897,Z3598,Z897,Z897⟩,(R u89 Z1490 89),(R u60 Z2235 60)⟩,⟨⟨Z294,Z3196,Z294,Z294⟩,⟨Z1020,Z3765,Z1020,Z1020⟩,(R Z1654 u94 94),Z2390⟩,⟨⟨Z473,(R Z3313 u124 124),Z473,Z473⟩,⟨Z1191,Z3885,Z1191,Z1191⟩,(R Z1893 u33 33),(R (R Z2574 u116 116) u118 118)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2805,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z735,Z3491,Z735,Z735⟩,(R u25 Z1355 25),(R u105 Z2101 105)⟩,⟨⟨Z218,Z3043,Z218,Z218⟩,⟨Z926,Z3644,Z926,Z926⟩,Z1518,(R Z2272 u124 124)⟩,⟨⟨Z315,Z3230,Z315,Z315⟩,⟨Z1058,Z3816,Z1058,Z1058⟩,Z1755,Z2416⟩,⟨⟨Z512,Z3332,Z512,Z512⟩,⟨Z1210,Z3916,Z1210,Z1210⟩,(R u40 Z1938 40),Z2634⟩⟩,⟨⟨⟨Z141,Z2829,Z141,Z141⟩,⟨(R u80 Z760 80),Z3524,(R u80 Z760 80),(R u80 Z760 80)⟩,Z1402,(R u105 Z2148 105)⟩,⟨⟨Z256,(R u60 Z3077 60),Z256,Z256⟩,⟨Z954,Z3691,Z954,Z954⟩,Z1569,Z2333⟩,⟨⟨Z341,Z3263,Z341,Z341⟩,⟨Z1105,Z3852,Z1105,Z1105⟩,Z1796,(R u80 Z2465 80)⟩,⟨⟨Z567,Z3375,Z567,Z567⟩,Z1231,(R u40 Z1983 40),Z2681⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2744,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z622,Z3428,Z622,Z622⟩,(R u25 Z1256 25),(R u40 Z2031 40)⟩,⟨⟨Z172,(R (R (R Z2892 u104 104) u116 116) u118 118),Z172,Z172⟩,⟨(R u80 Z822 80),Z3566,(R u80 Z822 80),(R u80 Z822 80)⟩,(R Z1446 u124 124),(R u105 Z2207 105)⟩,⟨⟨Z282,Z3165,Z282,Z282⟩,⟨Z997,Z3746,Z997,Z997⟩,Z1602,Z2372⟩,⟨⟨(R u80 Z384 80),Z3284,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1164,Z3873,Z1164,Z1164⟩,Z1842,(R u49 Z2525 49)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2790,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z679,Z3454,Z679,Z679⟩,Z1314,(R u40 Z2047 40)⟩,⟨⟨Z188,(R (R Z2994 u121 121) u124 124),Z188,Z188⟩,⟨Z901,Z3616,Z901,Z901⟩,Z1503,(R u60 Z2239 60)⟩,⟨⟨Z299,(R (R Z3209 u94 94) u118 118),Z299,Z299⟩,⟨(R Z1037 u116 116),Z3773,(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z1731,Z2397⟩,⟨⟨Z477,Z3319,Z477,Z477⟩,⟨Z1197,Z3897,Z1197,Z1197⟩,Z1900,(R u49 Z2586 49)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2810,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z739,Z3500,Z739,Z739⟩,(R u89 Z1368 89),(R u41 Z2119 41)⟩,⟨⟨(R u65 Z227 65),(R u60 Z3054 60),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z930 u81 81),Z3651,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1553,(R u41 Z2282 41)⟩,⟨⟨Z320,Z3234,Z320,Z320⟩,⟨(R Z1068 u17 17),Z3826,(R Z1068 u17 17),(R Z1068 u17 17)⟩,(R Z1762 u97 97),Z2426⟩,⟨⟨Z520,Z3339,Z520,Z520⟩,Z1214,Z1949,Z2638⟩⟩,⟨⟨⟨Z149,Z2833,Z149,Z149⟩,⟨(R u80 Z806 80),Z3531,(R u80 Z806 80),(R u80 Z806 80)⟩,Z1406,(R u105 Z2153 105)⟩,⟨⟨Z260,Z3108,Z260,Z260⟩,⟨(R Z962 u17 17),Z3701,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1573,Z2340⟩,⟨⟨Z345,Z3267,Z345,Z345⟩,⟨Z1118,Z3857,Z1118,Z1118⟩,Z1800,Z2473⟩,⟨⟨Z574,Z3390,Z574,Z574⟩,Z1236,Z2003,(R u49 Z2692 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2748,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z633,Z3434,Z633,Z633⟩,(R u89 Z1272 89),(R u40 Z2035 40)⟩,⟨⟨Z176,(R u60 Z2959 60),Z176,Z176⟩,⟨(R u80 Z826 80),Z3575,(R u80 Z826 80),(R u80 Z826 80)⟩,(R u25 Z1459 25),(R u105 Z2212 105)⟩,⟨⟨Z286,Z3175,Z286,Z286⟩,⟨Z1009,Z3756,Z1009,Z1009⟩,(R Z1629 u16 16),(R Z2378 u109 109)⟩,⟨⟨Z391,Z3298,Z391,Z391⟩,⟨Z1171,Z3877,Z1171,Z1171⟩,(R Z1866 u104 104),(R u49 Z2529 49)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2794,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z692 u16 16),Z3460,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u89 Z1322 89),(R u40 Z2051 40)⟩,⟨⟨Z193,(R u60 Z3004 60),Z193,Z193⟩,⟨(R Z906 u17 17),Z3620,(R Z906 u17 17),(R Z906 u17 17)⟩,Z1510,(R u60 Z2243 60)⟩,⟨⟨Z304,Z3222,Z304,Z304⟩,⟨(R Z1041 u116 116),Z3780,(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R Z1736 u33 33),Z2401⟩,⟨⟨(R Z483 u9 9),Z3323,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1201,Z3903,Z1201,Z1201⟩,(R (R Z1918 u97 97) u109 109),Z2600⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2818,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z743,Z3508,Z743,Z743⟩,(R u89 Z1378 89),(R u41 Z2124 41)⟩,⟨⟨(R u65 Z238 65),(R u60 Z3061 60),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z936,Z3663,Z936,Z936⟩,Z1558,(R u41 Z2289 41)⟩,⟨⟨Z330,Z3245,Z330,Z330⟩,⟨Z1076,Z3830,Z1076,Z1076⟩,Z1774,(R Z2434 u109 109)⟩,⟨⟨Z531,Z3345,Z531,Z531⟩,Z1218,Z1968,(R u60 Z2642 60)⟩⟩,⟨⟨⟨Z153,Z2840,Z153,Z153⟩,⟨(R u80 Z810 80),Z3539,(R u80 Z810 80),(R u80 Z810 80)⟩,(R u60 Z1410 60),(R u41 Z2173 41)⟩,⟨⟨Z264,Z3115,Z264,Z264⟩,⟨Z970,Z3708,Z970,Z970⟩,Z1586,Z2344⟩,⟨⟨Z350,(R u60 Z3271 60),Z350,Z350⟩,⟨Z1122,Z3861,Z1122,Z1122⟩,Z1810,(R Z2482 u104 104)⟩,⟨⟨(R Z586 u16 16),Z3395,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1240,Z2017,(R u113 Z2718 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z2752,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z643 u9 9),Z3441,(R Z643 u9 9),(R Z643 u9 9)⟩,Z1288,(R u40 Z2039 40)⟩,⟨⟨Z180,Z2963,Z180,Z180⟩,⟨Z883,Z3591,Z883,Z883⟩,Z1471,Z2230⟩,⟨⟨Z290,Z3180,Z290,Z290⟩,⟨Z1014,Z3761,Z1014,Z1014⟩,(R u80 Z1640 80),Z2386⟩,⟨⟨Z459,Z3305,Z459,Z459⟩,⟨Z1176,Z3881,Z1176,Z1176⟩,Z1871,Z2548⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2801,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z697 u16 16),Z3465,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1341,(R u41 Z2085 41)⟩,⟨⟨(R u1 Z200 1),Z3016,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z921,Z3637,Z921,Z921⟩,Z1514,Z2260⟩,⟨⟨Z308,Z3226,Z308,Z308⟩,⟨Z1046,Z3787,Z1046,Z1046⟩,Z1751,Z2408⟩,⟨⟨(R Z506 u73 73),Z3327,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨Z1206,Z3909,Z1206,Z1206⟩,Z1933,(R u113 Z2616 113)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2822,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z748 u16 16),Z3514,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1392,(R u105 Z2144 105)⟩,⟨⟨Z249,(R u60 Z3072 60),Z249,Z249⟩,⟨Z944,Z3672,Z944,Z944⟩,Z1562,Z2300⟩,⟨⟨Z334,Z3259,Z334,Z334⟩,⟨(R Z1094 u81 81),Z3843,(R Z1094 u81 81),(R Z1094 u81 81)⟩,(R Z1787 u33 33),(R u40 Z2446 40)⟩,⟨⟨(R Z559 u73 73),Z3355,(R Z559 u73 73),(R Z559 u73 73)⟩,Z1227,(R (R Z1974 u104 104) u118 118),(R u60 Z2646 60)⟩⟩,⟨⟨⟨Z157,(R u40 Z2852 40),Z157,Z157⟩,⟨(R u80 Z814 80),Z3548,(R u80 Z814 80),(R u80 Z814 80)⟩,(R u60 Z1414 60),(R u41 Z2183 41)⟩,⟨⟨Z268,(R Z3131 u57 57),Z268,Z268⟩,⟨(R Z983 u81 81),Z3716,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1594,Z2349⟩,⟨⟨Z354,(R u60 Z3275 60),Z354,Z354⟩,⟨(R (R Z1143 u94 94) u118 118),Z3865,(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,(R u40 Z1824 40),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨(R Z591 u16 16),Z3413,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1245,Z2021,(R u113 Z2725 113)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2738,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z618,Z3424,Z618,Z618⟩,Z1251,(R Z2026 u104 104)⟩,⟨⟨Z163,(R (R (R Z2889 u104 104) u116 116) u118 118),Z163,Z163⟩,⟨(R u80 Z819 80),Z3560,(R u80 Z819 80),(R u80 Z819 80)⟩,Z1437,(R u105 Z2198 105)⟩,⟨⟨Z276,(R (R Z3157 u109 109) u121 121),Z276,Z276⟩,⟨Z992,Z3733,Z992,Z992⟩,Z1599,Z2369⟩,⟨⟨(R Z374 u16 16),(R u60 Z3281 60),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1148,Z3870,Z1148,Z1148⟩,(R u40 Z1835 40),Z2522⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2759,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z671,Z3449,Z671,Z671⟩,(R u25 Z1296 25),(R u40 Z2044 40)⟩,⟨⟨Z185,Z2990,Z185,Z185⟩,⟨Z898,Z3613,Z898,Z898⟩,(R u89 Z1491 89),Z2236⟩,⟨⟨Z295,(R (R Z3206 u94 94) u118 118),Z295,Z295⟩,⟨Z1026,Z3767,Z1026,Z1026⟩,Z1712,Z2391⟩,⟨⟨Z474,(R Z3315 u124 124),Z474,Z474⟩,⟨Z1193,Z3886,Z1193,Z1193⟩,(R Z1894 u33 33),Z2575⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2806,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z736,Z3493,Z736,Z736⟩,(R u25 Z1356 25),(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121)⟩,⟨⟨(R u65 Z221 65),Z3044,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z927,Z3645,Z927,Z927⟩,Z1519,(R Z2273 u124 124)⟩,⟨⟨Z317,Z3231,Z317,Z317⟩,⟨(R Z1064 u17 17),Z3822,(R Z1064 u17 17),(R Z1064 u17 17)⟩,Z1756,Z2417⟩,⟨⟨Z517,Z3333,Z517,Z517⟩,Z1211,(R u40 Z1939 40),Z2635⟩⟩,⟨⟨⟨Z146,Z2830,Z146,Z146⟩,⟨Z776,Z3525,Z776,Z776⟩,(R u60 Z1403 60),(R u105 Z2149 105)⟩,⟨⟨Z257,(R u60 Z3078 60),Z257,Z257⟩,⟨Z955,Z3694,Z955,Z955⟩,Z1570,Z2337⟩,⟨⟨Z342,Z3264,Z342,Z342⟩,⟨Z1114,Z3854,Z1114,Z1114⟩,Z1797,Z2467⟩,⟨⟨Z568,Z3376,Z568,Z568⟩,Z1232,(R u40 Z1985 40),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2745,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z626,Z3430,Z626,Z626⟩,(R u25 Z1257 25),(R u40 Z2032 40)⟩,⟨⟨Z173,Z2946,Z173,Z173⟩,⟨(R u80 Z823 80),Z3569,(R u80 Z823 80),(R u80 Z823 80)⟩,Z1447,(R u105 Z2208 105)⟩,⟨⟨Z283,Z3166,Z283,Z283⟩,⟨Z998,Z3752,Z998,Z998⟩,Z1606,Z2373⟩,⟨⟨Z385,Z3292,Z385,Z385⟩,⟨Z1166,Z3874,Z1166,Z1166⟩,Z1848,(R u49 Z2526 49)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2791,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z680,Z3455,Z680,Z680⟩,(R u89 Z1316 89),(R u40 Z2048 40)⟩,⟨⟨Z189,(R (R Z2995 u121 121) u124 124),Z189,Z189⟩,⟨Z902,Z3617,Z902,Z902⟩,Z1504,(R u60 Z2240 60)⟩,⟨⟨Z300,(R (R Z3210 u94 94) u118 118),Z300,Z300⟩,⟨(R Z1038 u116 116),Z3774,(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z1732,Z2398⟩,⟨⟨Z478,Z3320,Z478,Z478⟩,⟨Z1198,Z3898,Z1198,Z1198⟩,Z1901,(R u49 Z2589 49)⟩⟩,⟨⟨⟨Z113,Z2815,Z113,Z113⟩,⟨Z740,Z3503,Z740,Z740⟩,(R u89 Z1369 89),(R u41 Z2120 41)⟩,⟨⟨(R u65 Z232 65),(R u60 Z3055 60),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z932 u81 81),Z3654,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1555,(R u41 Z2283 41)⟩,⟨⟨Z323,Z3235,Z323,Z323⟩,⟨Z1070,Z3827,Z1070,Z1070⟩,(R Z1763 u97 97),Z2427⟩,⟨⟨Z522,Z3340,Z522,Z522⟩,Z1215,Z1955,(R u60 Z2639 60)⟩⟩,⟨⟨⟨Z150,Z2835,Z150,Z150⟩,⟨(R u80 Z807 80),Z3534,(R u80 Z807 80),(R u80 Z807 80)⟩,(R u60 Z1407 60),Z2169⟩,⟨⟨Z261,Z3109,Z261,Z261⟩,⟨Z967,Z3703,Z967,Z967⟩,Z1581,Z2341⟩,⟨⟨Z346,Z3268,Z346,Z346⟩,⟨Z1119,Z3858,Z1119,Z1119⟩,Z1801,(R u80 Z2474 80)⟩,⟨⟨Z579,Z3392,Z579,Z579⟩,Z1237,Z2014,(R u49 Z2694 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2749,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z634,Z3436,Z634,Z634⟩,(R u89 Z1273 89),(R u40 Z2036 40)⟩,⟨⟨Z177,(R u60 Z2960 60),Z177,Z177⟩,⟨(R u80 Z827 80),Z3578,(R u80 Z827 80),(R u80 Z827 80)⟩,(R u25 Z1464 25),Z2221⟩,⟨⟨Z287,Z3176,Z287,Z287⟩,⟨Z1010,Z3758,Z1010,Z1010⟩,(R Z1630 u16 16),Z2382⟩,⟨⟨(R u80 Z393 80),Z3299,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1172,Z3878,Z1172,Z1172⟩,(R (R Z1867 u104 104) u116 116),(R u49 Z2530 49)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2795,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z693 u16 16),Z3462,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u89 Z1323 89),(R u40 Z2054 40)⟩,⟨⟨Z194,(R u60 Z3005 60),Z194,Z194⟩,⟨(R Z907 u17 17),Z3632,(R Z907 u17 17),(R Z907 u17 17)⟩,Z1511,Z2254⟩,⟨⟨Z305,Z3223,Z305,Z305⟩,⟨Z1042,Z3782,Z1042,Z1042⟩,(R Z1737 u33 33),Z2402⟩,⟨⟨(R Z484 u9 9),Z3324,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1202,Z3904,Z1202,Z1202⟩,(R (R Z1922 u97 97) u109 109),(R u113 Z2612 113)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2819,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z745 u16 16),Z3509,(R Z745 u16 16),(R Z745 u16 16)⟩,(R u89 Z1380 89),(R u41 Z2125 41)⟩,⟨⟨(R u65 Z239 65),(R u60 Z3062 60),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z941,Z3665,Z941,Z941⟩,Z1559,(R u41 Z2293 41)⟩,⟨⟨Z331,Z3246,Z331,Z331⟩,⟨Z1078,Z3831,Z1078,Z1078⟩,Z1783,Z2435⟩,⟨⟨(R Z536 u9 9),Z3347,(R Z536 u9 9),(R Z536 u9 9)⟩,Z1219,(R (R Z1971 u104 104) u118 118),(R u60 Z2643 60)⟩⟩,⟨⟨⟨Z154,(R u40 Z2843 40),Z154,Z154⟩,⟨(R u80 Z811 80),Z3540,(R u80 Z811 80),(R u80 Z811 80)⟩,Z1411,(R u41 Z2174 41)⟩,⟨⟨Z265,Z3119,Z265,Z265⟩,⟨Z972,Z3710,Z972,Z972⟩,Z1587,Z2345⟩,⟨⟨Z351,Z3272,Z351,Z351⟩,⟨Z1127,Z3862,Z1127,Z1127⟩,(R Z1815 u97 97),(R u49 Z2490 49)⟩,⟨⟨(R Z587 u16 16),Z3397,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1242,Z2018,(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z2753,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z644 u9 9),Z3443,(R Z644 u9 9),(R Z644 u9 9)⟩,(R u25 Z1289 25),(R u40 Z2040 40)⟩,⟨⟨Z181,Z2964,Z181,Z181⟩,⟨Z894,Z3593,Z894,Z894⟩,(R u89 Z1484 89),(R u60 Z2231 60)⟩,⟨⟨Z291,Z3181,Z291,Z291⟩,⟨Z1015,Z3762,Z1015,Z1015⟩,(R u80 Z1642 80),Z2387⟩,⟨⟨Z470,Z3306,Z470,Z470⟩,⟨Z1177,Z3882,Z1177,Z1177⟩,Z1873,(R u113 Z2556 113)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2802,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u80 Z708 80),Z3467,(R u80 Z708 80),(R u80 Z708 80)⟩,(R u25 Z1342 25),(R u41 Z2086 41)⟩,⟨⟨(R u1 Z205 1),Z3018,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z922,Z3639,Z922,Z922⟩,Z1515,Z2262⟩,⟨⟨Z309,Z3227,Z309,Z309⟩,⟨Z1051,Z3793,Z1051,Z1051⟩,Z1752,Z2413⟩,⟨⟨(R Z507 u73 73),Z3328,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨Z1207,Z3910,Z1207,Z1207⟩,Z1934,(R u113 Z2617 113)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2823,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z749 u16 16),Z3515,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1394,(R u105 Z2145 105)⟩,⟨⟨Z250,(R u60 Z3073 60),Z250,Z250⟩,⟨Z945,Z3680,Z945,Z945⟩,Z1563,Z2329⟩,⟨⟨Z335,Z3260,Z335,Z335⟩,⟨Z1095,Z3847,Z1095,Z1095⟩,(R Z1788 u33 33),(R u40 Z2449 40)⟩,⟨⟨(R Z561 u73 73),Z3359,(R Z561 u73 73),(R Z561 u73 73)⟩,Z1228,(R (R Z1976 u104 104) u118 118),Z2647⟩⟩,⟨⟨⟨Z158,(R u40 Z2859 40),Z158,Z158⟩,⟨(R u80 Z815 80),Z3553,(R u80 Z815 80),(R u80 Z815 80)⟩,Z1425,(R u41 Z2184 41)⟩,⟨⟨Z269,Z3133,Z269,Z269⟩,⟨(R Z984 u81 81),Z3719,(R Z984 u81 81),(R Z984 u81 81)⟩,Z1595,Z2351⟩,⟨⟨Z356,(R u60 Z3276 60),Z356,Z356⟩,⟨(R Z1144 u118 118),Z3866,(R Z1144 u118 118),(R Z1144 u118 118)⟩,(R u40 Z1825 40),(R u113 Z2506 113)⟩,⟨⟨(R u80 Z592 80),Z3415,(R u80 Z592 80),(R u80 Z592 80)⟩,Z1246,Z2022,(R u113 Z2726 113)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700175 ok700175)
