import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit344456
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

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

private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 17 z).toNat + (adjacent 33 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 17) +
      (l.filter w.contains).countP (adjacent 33) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 17 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 33 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 17, 33, 62], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 17, 33, 62]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 17 (by decide)
  have h2 := bound 33 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit344456
namespace Q7.Orbit344456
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
    (ports : Ports p a b c d e len = [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit344456
namespace Cert344456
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
end Cert344456
namespace Cert344456
open Q7.Orbit344456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 17, 33, 62]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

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
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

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
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 17 33 62 = [3, 4, 4, 4, 5, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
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
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit344456

namespace Q7.Orbit344456
open Cert344456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit344456


open Q7.Orbit344456 Cert344456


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

theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2562350 : Store4 := (node (node (node (node (node (lf 155655) (lf 1071952929991475342) (lf 197919140020264) (lf 131951596797976)) (node (lf 95667176464522) (lf 101717107974297) (lf 111830139851395719213236274) (lf 95667176464522)) (node (lf 237595) (lf 630859) (lf 1007735) (lf 237595)) (node (lf 12282306727) (lf 14899888326) (lf 3277145) (lf 12282306727))) (node (node (lf 13356032135) (lf 1466419) (lf 9224444023324234301610) (lf 123157785346106)) (node (lf 7674638256168252833928) (lf 138001394393267) (lf 16443662549) (lf 7674638256168252833928)) (node (lf 121508719730843) (lf 15906513101) (lf 3482023) (lf 121508719730843)) (node (lf 12416524425) (lf 6510321741) (lf 3178857) (lf 12416524425))) (node (node (lf 13624254603) (lf 1089973376486105234) (lf 139104127393965) (lf 13624254603)) (node (lf 99516339658901) (lf 103916399665309) (lf 2056315) (lf 99516339658901)) (node (lf 1288047087359016974) (lf 132506252353741) (lf 3326245) (lf 1288047087359016974)) (node (lf 129204361715851) (lf 1135030266232471708) (lf 3506547) (lf 129204361715851))) (node (node (lf 112711552966797) (lf 1499191) (lf 132507057856721) (lf 112711552966797)) (node (lf 12282159251) (lf 14228750536) (lf 16846250171) (lf 12282159251)) (node (lf 88521156264080) (lf 14295916691) (lf 3309885) (lf 88521156264080)) (node (lf 15906349229) (lf 23757406307) (lf 3441023) (lf 15906349229)))) (node (node (node (lf 1204363) (lf 11216124826914660876304) (lf 1908937) (lf 1277980)) (node (lf 88520417992841) (lf 12416639129) (lf 134706483716275) (lf 88520417992841)) (node (lf 3959644171) (lf 13691871370) (lf 1958111) (lf 3959644171)) (node (lf 11745419399) (lf 122059885166742) (lf 3490139) (lf 11745419399))) (node (node (lf 84122371432583) (lf 11289920813158069854226) (lf 68727060930667) (lf 1835104)) (node (lf 10403094675) (lf 138001260044443) (lf 16980549845) (lf 10403094675)) (node (lf 121506572181645) (lf 8707854109071898132620) (lf 3375377) (lf 121506572181645)) (node (lf 32438747504683) (lf 8389369885) (lf 3457387) (lf 32438747504683))) (node (node (lf 11476885643) (lf 7852204085) (lf 1135037413930401964) (lf 11476885643)) (node (lf 1237015) (lf 139100906021021) (lf 8389615675) (lf 1237015)) (node (lf 157231907782670) (lf 123709085524113) (lf 3457327) (lf 157231907782670)) (node (lf 1417261) (lf 1843297) (lf 3252619) (lf 1417261))) (node (node (lf 1140973575) (lf 11437512780695877238806) (lf 1085498367919587504) (lf 1140973575)) (node (lf 84122774184073) (lf 1630343) (lf 114852675792889672658288700) (lf 84122774184073)) (node (lf 160532187676712) (lf 6241853525) (lf 3195205) (lf 160532187676712)) (node (lf 25841409253391) (lf 16040927459) (lf 83572547584016) (lf 25841409253391)))) (node (node (node (lf 10134560903) (lf 132503030849705) (lf 15638012073) (lf 1425454)) (node (lf 114909770817673) (lf 1531963) (lf 1126034063570518226) (lf 114909770817673)) (node (lf 102814874558603) (lf 6241755211) (lf 8657969249) (lf 102814874558603)) (node (lf 3825541159) (lf 6241804363) (lf 3408225) (lf 3825541159))) (node (node (lf 900812294115631238) (lf 102816485367955) (lf 132507057873101) (lf 2064508)) (node (lf 14161207443) (lf 1126003273486385306) (lf 7986896951) (lf 14161207443)) (node (lf 8117288054694580748428) (lf 183623408467982) (lf 3440927) (lf 8117288054694580748428)) (node (lf 10994736874783114616842) (lf 123709890928797) (lf 3285391) (lf 10994736874783114616842))) (node (node (lf 86321394720907) (lf 12148170901) (lf 16175194287) (lf 86321394720907)) (node (lf 3691175955) (lf 1135011022429913260) (lf 1007723) (lf 3691175955)) (node (lf 6509830173) (lf 1008921229187940496) (lf 3162419) (lf 6509830173)) (node (lf 11879686315) (lf 12987084341976316379168) (lf 3375485) (lf 11879686315))) (node (node (lf 3154239499) (lf 100617327796375) (lf 1990771) (lf 3154239499)) (node (lf 101715631349909) (lf 7047159881) (lf 139104664395965) (lf 101715631349909)) (node (lf 12081004712) (lf 16443482325) (lf 3162439) (lf 12081004712)) (node (lf 1360112928808026126) (lf 15637995687) (lf 123154966773776) (lf 1360112928808026126)))) (node (node (node (lf 11208351879) (lf 1080961229026328744) (lf 13355992207350703931434) (lf 128655075131446)) (node (lf 7674566190327676371080) (lf 11585104750433446215706) (lf 2007157) (lf 7674566190327676371080)) (node (lf 102264984453258) (lf 14832738507) (lf 3293443) (lf 102264984453258)) (node (lf 15637749927) (lf 1558312547454107674) (lf 3539297) (lf 15637749927))) (node (node (lf 5033385995) (lf 133602945163411) (lf 130307900154029) (lf 131957099724906)) (node (lf 7748434236364146507923) (lf 68723570860085) (lf 1999032) (lf 7748434236364146507923)) (node (lf 8117414157133615890572) (lf 7583965257) (lf 3178789) (lf 8117414157133615890572)) (node (lf 102815948431499) (lf 139103053717661) (lf 3482023) (lf 102815948431499))) (node (node (lf 112711552835723) (lf 16443187381) (lf 13577380161132188991568) (lf 112711552835723)) (node (lf 10268893331) (lf 178126521466952) (lf 16980599019) (lf 10268893331)) (node (lf 88521223381137) (lf 1728595) (lf 3391803) (lf 88521223381137)) (node (lf 12685025453) (lf 123709958095008) (lf 3506557) (lf 12685025453))) (node (node (lf 385039) (lf 100617260679318) (lf 64329148424243) (lf 385039)) (node (lf 828750302635278472) (lf 14027399305) (lf 1139548160517701820) (lf 828750302635278472)) (node (lf 1324087979945549830) (lf 14967005383) (lf 3457359) (lf 1324087979945549830)) (node (lf 96218744414351) (lf 127558517047462) (lf 85772107743256) (lf 96218744414351))))) (node (node (node (node (lf 141838208024582) (lf 1450033) (lf 1974505) (lf 138548666662936)) (node (lf 95667176464518) (lf 12416639157) (lf 111830139851395168316571698) (lf 95667176464518)) (node (lf 3959660571) (lf 876619) (lf 210015311839350) (lf 3959660571)) (node (lf 11342766215) (lf 14899888278) (lf 3359067) (lf 11342766215))) (node (node (lf 13745036271623) (lf 32439284441139) (lf 9224435015574619766954) (lf 128655343566906)) (node (lf 1812127763) (lf 138001394393259) (lf 16443662517) (lf 1812127763)) (node (lf 121506840682645) (lf 15906611405) (lf 3514795) (lf 121506840682645)) (node (lf 15637881001) (lf 8389402717) (lf 3342697) (lf 15637881001))) (node (node (lf 10403045515) (lf 4094074931) (lf 1135039063399416012) (lf 10403045515)) (node (lf 117108525703317) (lf 139100906021045) (lf 8389615731) (lf 117108525703317)) (node (lf 157232310468630) (lf 123709085556881) (lf 3211559) (lf 157232310468630)) (node (lf 129205167022219) (lf 1135030266232406172) (lf 3539315) (lf 129205167022219))) (node (node (lf 918828891648401546) (lf 11437233557518980268054) (lf 132507057856689) (lf 918828891648401546)) (node (lf 12282159239) (lf 1630279) (lf 2072701) (lf 12282159239)) (node (lf 123156108116120) (lf 16309182611) (lf 3350935) (lf 123156108116120)) (node (lf 15906218125) (lf 23757471843) (lf 3473791) (lf 15906218125)))) (node (node (node (lf 9799024774) (lf 97318524526737) (lf 1908905) (lf 123155772080156)) (node (lf 114909770817679) (lf 12416622745) (lf 134706483585203) (lf 114909770817679)) (node (lf 221195) (lf 15705137290) (lf 16779165918) (lf 221195)) (node (lf 12282290311) (lf 53332287332377) (lf 3539291) (lf 12282290311))) (node (node (lf 92919001391241) (lf 102816619602099) (lf 68726792478765) (lf 1917034)) (node (lf 12013707411) (lf 846779546229620890) (lf 16980549813) (lf 12013707411)) (node (lf 121508719730837) (lf 183623811153990) (lf 3211543) (lf 121508719730837)) (node (lf 58827831877675) (lf 68725987057749) (lf 3506539) (lf 58827831877675))) (node (node (lf 13624369291) (lf 7852236853) (lf 1135039063399170220) (lf 13624369291)) (node (lf 1677910035) (lf 139100905971869) (lf 8255332459) (lf 1677910035)) (node (lf 1318945) (lf 132505178546321) (lf 3506479) (lf 1318945)) (node (lf 3288703019) (lf 53332555800657) (lf 3449251) (lf 3288703019))) (node (node (lf 3154255887) (lf 101717107957927) (lf 1085498367919390896) (lf 3154255887)) (node (lf 101715094462613) (lf 5973286983) (lf 114852675792889672121417788) (lf 101715094462613)) (node (lf 1417385) (lf 7852466261) (lf 3260741) (lf 1417385)) (node (lf 1360113478899417126) (lf 15638225095) (lf 100065222246416) (lf 1360113478899417126)))) (node (node (node (lf 11208302727) (lf 132503030849681) (lf 13355992207901063921738) (lf 102266795671606)) (node (lf 114910844559497) (lf 33539064422427) (lf 1126034063570518194) (lf 114910844559497)) (node (lf 85772310036618) (lf 6241787981) (lf 3162371) (lf 85772310036618)) (node (lf 7046832169) (lf 6241738779) (lf 3473761) (lf 7046832169))) (node (node (lf 900812294652502150) (lf 133603213615283) (lf 132507057873069) (lf 128657893703776)) (node (lf 12013756563) (lf 9224218816401005428890) (lf 16443580601) (lf 12013756563)) (node (lf 8117414157133615939732) (lf 1712209) (lf 3473695) (lf 8117414157133615939732)) (node (lf 102816082665643) (lf 139103322218701) (lf 3375473) (lf 102816082665643))) (node (node (lf 95117487743115) (lf 16443154611) (lf 1958123) (lf 95117487743115)) (node (lf 3691175943) (lf 1135011022429913244) (lf 8255266875) (lf 3691175943)) (node (lf 2214797329) (lf 1080978823225868432) (lf 3424567) (lf 2214797329)) (node (lf 12684992683) (lf 12987084341976047943712) (lf 3391869) (lf 12684992683))) (node (node (lf 122891) (lf 101167352135846) (lf 65428794531939) (lf 122891)) (node (lf 720660063086346376) (lf 14027399367) (lf 1139548161054703836) (lf 720660063086346376)) (node (lf 1368103) (lf 14832803989) (lf 3342663) (lf 1368103)) (node (lf 97318524510375) (lf 15235342503) (lf 128652524994576) (lf 97318524510375)))) (node (node (node (lf 13355835527) (lf 1080961229026328720) (lf 9224444023324234498250) (lf 131953610063926)) (node (lf 7674638247921714299016) (lf 11585104749883086422042) (lf 1675403390463148084) (lf 7674638247921714299016)) (node (lf 1286173) (lf 15906480331) (lf 3326211) (lf 1286173)) (node (lf 12416589993) (lf 1558312546783019034) (lf 3162467) (lf 12416589993))) (node (node (lf 9597722763) (lf 133603213598867) (lf 139104396091597) (lf 133056611369066)) (node (lf 86321931657363) (lf 68723570860077) (lf 16376463544) (lf 86321931657363)) (node (lf 2214813719) (lf 7584096337) (lf 3195173) (lf 2214813719)) (node (lf 129205167038635) (lf 139103053652125) (lf 3506545) (lf 129205167038635))) (node (node (lf 95118293082253) (lf 16443220149) (lf 13577380161132188991536) (lf 95118293082253)) (node (lf 100615582834823) (lf 1679561) (lf 16980598971) (lf 100615582834823)) (node (lf 123705863938201) (lf 7718215763) (lf 3473723) (lf 123705863938201)) (node (lf 11879686285) (lf 123709957996704) (lf 3359103) (lf 11879686285))) (node (node (lf 96216999387275) (lf 1515577) (lf 65428660052019) (lf 96216999387275)) (node (lf 828750302635262088) (lf 15638012041) (lf 1139544861982818492) (lf 828750302635262088)) (node (lf 100617059377319) (lf 14967005335) (lf 3490127) (lf 100617059377319)) (node (lf 1071953480082866342) (lf 130857454583974) (lf 1245208) (lf 1071953480082866342))))) (node (node (node (node (lf 1138823) (lf 62125695688745) (lf 16175145161) (lf 100066027552796)) (node (lf 95667109314694) (lf 101717107875993) (lf 138005152948451) (lf 95667109314694)) (node (lf 3959644179) (lf 614411) (lf 2056431) (lf 3959644179)) (node (lf 100617059360903) (lf 14094483606) (lf 3391835) (lf 100617059360903))) (node (node (lf 22541666230281) (lf 32439284424723) (lf 9224444022773874507946) (lf 131953878499386)) (node (lf 3422740499) (lf 102816351084699) (lf 139104664576213) (lf 3422740499)) (node (lf 103914654638221) (lf 14832738445) (lf 3547567) (lf 103914654638221)) (node (lf 15637749897) (lf 6510321693) (lf 3359083) (lf 15637749897))) (node (node (lf 11476787339) (lf 7852171315) (lf 1135039063399415980) (lf 11476787339)) (node (lf 954862087250813074) (lf 103916399599773) (lf 8389615723) (lf 954862087250813074)) (node (lf 157232310468622) (lf 132505178579089) (lf 3244331) (lf 157232310468622)) (node (lf 1053937981860438154) (lf 1135028616360984732) (lf 3309941) (lf 1053937981860438154))) (node (node (lf 918828892453707914) (lf 11437512781245968695334) (lf 132506789224625) (lf 918828892453707914)) (node (lf 819738705199775878) (lf 179225227747334) (lf 68726792364093) (lf 819738705199775878)) (node (lf 123156108116112) (lf 133055135768722) (lf 3547567) (lf 123156108116112)) (node (lf 8707709976289488486540) (lf 16309379299) (lf 3506559) (lf 8707709976289488486540)))) (node (node (node (lf 4764852231) (lf 132503030849709) (lf 16175145161) (lf 131951865233436)) (node (lf 114908697043081) (lf 12416524441) (lf 138005018599635) (lf 114908697043081)) (node (lf 483355) (lf 1679437) (lf 8658067569) (lf 483355)) (node (lf 819750800968704134) (lf 53332287234073) (lf 3318163) (lf 819750800968704134))) (node (node (lf 110511187435657) (lf 100617462112403) (lf 13429734148749316948012) (lf 1966192)) (node (lf 10403111059) (lf 1126003273486450858) (lf 16443416757) (lf 10403111059)) (node (lf 121508719730829) (lf 183623811153934) (lf 3359007) (lf 121508719730829)) (node (lf 32438747488267) (lf 68725987057741) (lf 3539307) (lf 32438747488267))) (node (node (lf 13624500363) (lf 12416622771) (lf 16175194347) (lf 13624500363)) (node (lf 1677910023) (lf 139100905906333) (lf 1007731) (lf 1677910023)) (node (lf 2214830105) (lf 132506252353681) (lf 3522863) (lf 2214830105)) (node (lf 4094009387) (lf 12987084341976316444752) (lf 3187075) (lf 4094009387))) (node (node (lf 139279) (lf 101717107957911) (lf 1085498367650955440) (lf 139279)) (node (lf 88520954929289) (lf 7047028807) (lf 139105067245789) (lf 88520954929289)) (node (lf 1482921) (lf 14832804051) (lf 3293509) (lf 1482921)) (node (lf 1360113478899417102) (lf 15638225063) (lf 102264245534736) (lf 1360113478899417102)))) (node (node (node (lf 13355786375) (lf 132503030833297) (lf 13355992207901063921706) (lf 1490998)) (node (lf 114910844690577) (lf 11585104750433446281258) (lf 1126034063570387122) (lf 114910844690577)) (node (lf 102265051635858) (lf 7315628109) (lf 3187075) (lf 102265051635858)) (node (lf 11879653543) (lf 1558312547454173258) (lf 3490145) (lf 11879653543))) (node (node (lf 1138699) (lf 102816619585683) (lf 139104127639757) (lf 131956428636256)) (node (lf 14161240211) (lf 1126002723126591642) (lf 1999080) (lf 14161240211)) (node (lf 8117414157133615939724) (lf 6510223437) (lf 3490079) (lf 8117414157133615939724)) (node (lf 96218878664843) (lf 123709890863261) (lf 3408241) (lf 96218878664843))) (node (node (lf 95118293049483) (lf 12685090997) (lf 16040943791) (lf 95118293049483)) (node (lf 10256632912558071889926) (lf 1135011022429847708) (lf 1007675) (lf 10256632912558071889926)) (node (lf 6509830169) (lf 1080987069898653840) (lf 3522871) (lf 6509830169)) (node (lf 11611234445) (lf 123709890896033) (lf 3416479) (lf 11611234445))) (node (node (lf 3154239495) (lf 101167352135830) (lf 65428794531923) (lf 3154239495)) (node (lf 828750302635278484) (lf 15638012103) (lf 1139548161054703804) (lf 828750302635278484)) (node (lf 30239724216359) (lf 16443416725) (lf 3359055) (lf 30239724216359)) (node (lf 97318524510351) (lf 130857454813382) (lf 131951059927056) (lf 97318524510351)))) (node (node (node (lf 11208417415) (lf 1080961229026295952) (lf 9224444023324234498218) (lf 138550679928886)) (node (lf 7674638256168252850316) (lf 103916399648939) (lf 1675407238955171892) (lf 7674638256168252850316)) (node (lf 88521223397525) (lf 13758980237) (lf 3350935) (lf 88521223397525)) (node (lf 11879653513) (lf 1810525) (lf 3309923) (lf 11879653513))) (node (node (lf 10403029131) (lf 837769598330101906) (lf 139104396091565) (lf 138554169589866)) (node (lf 117108257235091) (lf 68723570860061) (lf 1900728) (lf 117108257235091)) (node (lf 2214813711) (lf 6510223377) (lf 3227941) (lf 2214813711)) (node (lf 102816082649227) (lf 1135030266232471756) (lf 3391859) (lf 102816082649227))) (node (node (lf 112710479126669) (lf 16443154581) (lf 13577380161132188794928) (lf 112710479126669)) (node (lf 10268893319) (lf 1745097) (lf 16846315755) (lf 10268893319)) (node (lf 123705863938193) (lf 7718199315) (lf 3506491) (lf 123705863938193)) (node (lf 15906250925) (lf 123709823778976) (lf 3383707) (lf 15906250925))) (node (node (lf 96216999387271) (lf 31339772813337) (lf 111830139851395719213367378) (lf 96216999387271)) (node (lf 1269787) (lf 1044949476249747592) (lf 1056891) (lf 1269787)) (node (lf 96218610196615) (lf 14161600663) (lf 3539279) (lf 96218610196615)) (node (lf 1071953480082866318) (lf 130857051930790) (lf 123155503644696) (lf 1071953480082866318))))) (node (node (node (node (lf 1204359) (lf 62125695688721) (lf 16175145129) (lf 102265050841116)) (node (lf 82209907429036952849072136) (lf 12416639145) (lf 134706483716307) (lf 82209907429036952849072136)) (node (lf 221203) (lf 15705145547) (lf 2056415) (lf 221203)) (node (lf 12282355879) (lf 14899789974) (lf 3473755) (lf 12282355879))) (node (node (lf 40133852274697) (lf 63225878470707) (lf 1941613) (lf 138550948364346)) (node (lf 10134659219) (lf 138001260109995) (lf 139104664576181) (lf 10134659219)) (node (lf 121508719763613) (lf 15906480269) (lf 3383707) (lf 121508719763613)) (node (lf 1400875) (lf 8389369941) (lf 3391851) (lf 1400875))) (node (node (lf 13624270987) (lf 4094107701) (lf 1080994218401956012) (lf 13624270987)) (node (lf 954862087519248530) (lf 139100906021037) (lf 1024123) (lf 954862087519248530)) (node (lf 157232310435854) (lf 132506252353737) (lf 3359023) (lf 157232310435854)) (node (lf 1053944578930204810) (lf 1843423) (lf 3342709) (lf 1053944578930204810))) (node (node (lf 1171471) (lf 11437512781245968695318) (lf 1085498367919587536) (lf 1171471)) (node (lf 1253401) (lf 1646791) (lf 114852675792889672658419804) (lf 1253401)) (node (lf 123156108083344) (lf 5973385299) (lf 3178821) (lf 123156108083344)) (node (lf 1433647) (lf 16242262243) (lf 3539327) (lf 1433647)))) (node (node (node (lf 9597689991) (lf 97318524493969) (lf 16175145129) (lf 138548935098396)) (node (lf 97317584773257) (lf 833265998702641304) (lf 133605898215603) (lf 97317584773257)) (node (lf 102814874558611) (lf 5436448843) (lf 8658067553) (lf 102814874558611)) (node (lf 3288670247) (lf 1549287205720621080) (lf 3375457) (lf 3288670247))) (node (node (lf 110512261243017) (lf 133602945179827) (lf 139104396091627) (lf 1982578)) (node (lf 12013723795) (lf 1126003273486450842) (lf 1135041812513849524) (lf 12013723795)) (node (lf 6936696433977169445004) (lf 183623811121166) (lf 3408159) (lf 6936696433977169445004)) (node (lf 58827831894059) (lf 139103322218709) (lf 3309933) (lf 58827831894059))) (node (node (lf 7453250302387237781643) (lf 12685058227) (lf 1974511) (lf 7453250302387237781643)) (node (lf 3691192343) (lf 851282596235411612) (lf 8255332411) (lf 3691192343)) (node (lf 2214830097) (lf 1080987069898653896) (lf 3244337) (lf 2214830097)) (node (lf 4094042157) (lf 12987084341976316444704) (lf 3219847) (lf 4094042157))) (node (node (lf 3154255887) (lf 101717107859607) (lf 1085497268139327664) (lf 3154255887)) (node (lf 101715631349911) (lf 5973352521) (lf 139104664527069) (lf 101715631349911)) (node (lf 1482925) (lf 16443416787) (lf 3342661) (lf 1482925)) (node (lf 1360113478899384334) (lf 16040927431) (lf 1179664) (lf 1360113478899384334)))) (node (node (node (lf 10134610055) (lf 132503030800529) (lf 13355992207901063725098) (lf 123157516910646)) (node (lf 6493974569610265067656) (lf 11585104750433446281242) (lf 1126033512673722546) (lf 6493974569610265067656)) (node (lf 102265051635850) (lf 14027432139) (lf 3195139) (lf 102265051635850)) (node (lf 12416524455) (lf 1558312547454173210) (lf 3514795) (lf 12416524455))) (node (node (lf 5033287691) (lf 133603213631667) (lf 139104127639725) (lf 138553498501216)) (node (lf 14161436819) (lf 1548349) (lf 16376463544) (lf 14161436819)) (node (lf 8117414155484147122316) (lf 6510223433) (lf 3522847) (lf 8117414155484147122316)) (node (lf 129204361732267) (lf 139103322218653) (lf 3457393) (lf 129204361732267))) (node (node (lf 112710479093899) (lf 12416622741) (lf 1958063) (lf 112710479093899)) (node (lf 100615582834835) (lf 1135011022027194524) (lf 16980599027) (lf 100615582834835)) (node (lf 6509830161) (lf 1080987069898621072) (lf 3359035) (lf 6509830161)) (node (lf 15906218155) (lf 123709958095056) (lf 3473789) (lf 15906218155))) (node (node (lf 122887) (lf 101167352037526) (lf 65428794531891) (lf 122887)) (node (lf 828746454143238280) (lf 15638077641) (lf 1139548161054572732) (lf 828746454143238280)) (node (lf 30239724199943) (lf 1098999269653364884) (lf 3408207) (lf 30239724199943)) (node (lf 97318524477583) (lf 130857454813350) (lf 138548129792016) (lf 97318524477583)))) (node (node (node (lf 13355901063) (lf 1080961228892078224) (lf 8781713157805590528170) (lf 1523770)) (node (lf 7674638256168252850312) (lf 103916399648923) (lf 16980549875) (lf 7674638256168252850312)) (node (lf 121506840682651) (lf 14832771277) (lf 3449251) (lf 121506840682651)) (node (lf 15637815465) (lf 6510321749) (lf 3342691) (lf 15637815465))) (node (node (lf 11476770955) (lf 1089971177462849682) (lf 132507057627309) (lf 138554572243056)) (node (lf 99516339626131) (lf 11658900734476825231388) (lf 16376463544) (lf 99516339626131)) (node (lf 2214780943) (lf 7583965201) (lf 3309861) (lf 2214780943)) (node (lf 129205167055019) (lf 1008927826794610844) (lf 3424627) (lf 129205167055019))) (node (node (lf 112711552868493) (lf 9002857885867424759956) (lf 13577380161131920359472) (lf 112711552868493)) (node (lf 12282175639) (lf 1745101) (lf 16846315707) (lf 12282175639)) (node (lf 123705863905425) (lf 16309199059) (lf 3522875) (lf 123705863905425)) (node (lf 12684992653) (lf 1859683) (lf 3408255) (lf 12684992653))) (node (node (lf 79174434898054) (lf 31339772715033) (lf 111830139851395719213367346) (lf 79174434898054)) (node (lf 3959660571) (lf 1663051) (lf 1056887) (lf 3959660571)) (node (lf 11745435815) (lf 14966907031) (lf 3211609) (lf 11745435815)) (node (lf 1071953480082833550) (lf 1908841) (lf 128653061865496) (lf 1071953480082833550))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19062f782070c21 0x151a296c5dd0a59 0x14b42c745478bba 0x140a322c1470c87) (w 0x163a323c5270bb6 0x17742ed46498bba 0x1936281864b8b1e 0x17742ab464f87a6)) (q (w 0x19462ee85b28aaf 0xca417046538bb6 0x195e29285368cab 0x6fc1004659828a) (w 0x36c0c282768cb7 0x17962f2850281b7 0x14dc28185250bcd 0x15242dc85328a6f))) (q (q (w 0x197e08681448cbb 0x2a330c1af03d9 0x17342a846638476 0x8a60b482290a72) (w 0x5122a8c20d08d1 0x93411e46658cba 0x74c0eb84f48ccf 0x19ae21784668cd3)) (q (w 0x100c336c18707ed 0x18b43088615089e 0x19c624f84948cdf 0x19ce31882c90c3d) (w 0x165233ac40d0969 0x16e42bc46778b2e 0x19e61a383da8af3 0x152c2bdc5970af5)))) (q (q (q (w 0x147e28f85528cf7 0x160a2a9c64307a1 0x19fe2c7867d8bba 0x1572340c4c70c4d) (w 0x17542ac455d8a46 0x15762ae85888ab3 0x140a341c67d0ba1 0xebc17045e18bc2)) (q (w 0x14842a443b38766 0x45c00481148a93 0x45e28f8530822b 0x9e22a6c5250a99) (w 0x17542e94685830e 0x14d629185348ba7 0x148e291859507a1 0xb62261c4c309d1))) (q (q (w 0x14742a046878ace 0x10c100451d82d2 0x2cc135800b0a83 0x1a260d982b1055a) (w 0xab2345c49f0971 0x163a346c2af0092 0x127c249468f8a8e 0x1a4e1f2841c8d23)) (q (w 0x163c34ac5dd0ae9 0x1a662ea85848d2f 0x12d234dc4030c7d 0x15e4299469d893e) (w 0x188a350c32f0d3f 0xfea351c4d109aa 0x802352c18708ae 0x150415846a7830e))))) (q (q (q (q (w 0x15062848507037a 0x182a128c251018d 0x19740a346a98202 0xd841c146ab83de) (w 0x1abe29b81468d5b 0x1ac606b823504e9 0x18da290c5210b6d 0x10822dbc60b0752)) (q (w 0x1692359c1d303c2 0x172c2df45a58bba 0xfc02280968b7f 0x17762d285d08b97) (w 0x1ad61268255055d 0x14e435bc5cd0a25 0x16f235cc1690006 0x144c00145bd8baa))) (q (q (w 0x174c2da45138a2a 0x16d60e881c68a2b 0x1742292c5250abd 0x12c21245578aae) (w 0x10bc20e455f8092 0x15d632885748d77 0x69c100465188be 0x126415b84f68d7b)) (q (w 0x1b062dc85a88d7f 0x7640fe455b8ab6 0x156c14c46c383a6 0x17542d3455b882e) (w 0x1b1629282948b4f 0x18b2363c40508cd 0x10a427546c988da 0x1b36214845c8d97)))) (q (q (q (w 0x187a367c4990969 0x108431546d1835e 0x12f412c84ae8da7 0x5ac10d46d5896a) (w 0xffc367421b843a 0x1b5e126828e843b 0x13aa36cc6c1082d 0x159a293c5270ba2)) (q (w 0x1ade16c80030d6e 0x88e11182250d71 0x8961c1836d07b1 0x9e235cc34705c1) (w 0xc7c1ec46db846e 0x8dc15a46dd87b6 0x1b8628786308dbf 0xf061e082df0785))) (q (q (w 0x12421e1c5970b75 0x68c25c45bb86e2 0x114c34946e3896a 0x1b9611682748d27) (w 0xf3a2eac5d50a5d 0x1a642ef464d8c9a 0x1ba628183950dcf 0xc1618083050d6d)) (q (w 0x1ade17b82f307f5 0x45e1338117028d 0xf5c1ec815d06a5 0x1122375c2df05ba) (w 0x149c2c146ed8646 0xdf41bb4527872a 0x1314214841286fb 0x1bbe201846c8b07)))))) (q (q (q (q (q (w 0x1612378c10d0285 0xe6437885858baa 0xd0435c45d5821a 0xc0c08083988683) (w 0x77437646b989a2 0x161a376c46d08ce 0x10641ca85a90b72 0x6d40b845a98606)) (q (w 0x6240bf85b98016 0x94c12d82ac8de7 0x51432183d28deb 0x13ca321c06d067a) (w 0x3c01946f789ae 0xe62007c0a1013a 0x170237cc4c70746 0x17062c4847d0b2e))) (q (q (w 0x11621e1c3c30b29 0x177c28145958676 0x1bee25084908bbf 0x12d22b7c56f05b1) (w 0x19241e646fd88c2 0x70c33145db8bb6 0x1bfe29285e68c93 0x1552380c5030536)) (q (w 0x99c2f385558aca 0x7c1c145658a06 0x93425c401f8702 0x1c1615e82968e07) (w 0xf5a383c55504d1 0xf5a384c3230642 0x194c28146fd8dfa 0x166c2e685668ca7)))) (q (q (q (w 0x65c25e456785b2 0xfda2cdc40b07ee 0x8bc249470b8302 0x1374285470d8946) (w 0x1454273470f88a6 0x100c25a451588b2 0x1bde24f86f68e23 0xe6214dc10d0535)) (q (w 0x15b416c4713821a 0x1c5626385028adb 0xf422edc5db0a05 0x1a5e036832d0d2e) (w 0x162238bc7030929 0x1bfc28145898b2e 0xdde06183768b2f 0x107420d804d0611))) (q (q (w 0xa5e2cb8296809b 0xe8c38a864b07a1 0x140c37383968b2f 0x1b9e1e383d68c97) (w 0x51237fc40308cd 0xb8c197471580da 0x1b435081448e33 0x94605582508e37)) (q (w 0x1ab2349c4dd0d25 0xec437546ad81b2 0x175626a85d48dd7 0xa293c4c70a4d) (w 0x146c00145198a32 0xe28b80028a37 0x5a228bc53902d1 0x14f40b445398a76))))) (q (q (q (q (w 0x5a629f81688a77 0xb6229ec56905b1 0x179c28142d98ad6 0x140e2f185028a7f) (w 0xa2b4c5cd0ae1 0x173c29c40038b9e 0x14f62e7853c8a73 0xb6229dc5c90a75)) (q (w 0x163428c42d98b62 0x15ae2c6856c8a33 0xe0a28dc5630a35 0x55c3214563878e) (w 0x15c628785968adb 0x1c122c6c6990aed 0x9b433345978206 0x172602481c48b63))) (q (q (w 0xad415781d30389 0x173e00480b50b9b 0x105a2f1c65308b9 0x16140a245e78526) (w 0x16ee1b685ba8c87 0xcc4329c69f0289 0x1c76227850a8e0b 0x1c7e1c083eb0969)) (q (w 0x1c861b683710b76 0x119c23681dd0891 0x1c9636085028e47 0x1c9e27b81e1088d) (w 0x40c27586830731 0x1c42394c2bd0752 0xea435c472b8942 0x194e329832c8e5b)))) (q (q (q (w 0x1bb2397c06d067e 0x10a42f147318806 0x1cc622787308bc7 0x1cce2f285350285) (w 0xc1239ac14f0e35 0x1a0c1cb473786ba 0x1cee2e884e88e73 0x149e21483030a4d)) (q (w 0xaf408187390985 0x11e41cb4739899a 0x106a23cc4e90b2e 0x3241c3473d884e) (w 0x1d0600c800a8e7f 0x10b6216856b0b5d 0x11622d7c3a90e71 0xf1c1ec47398852))) (q (q (w 0x1d16229850a8e87 0x11d42cb85570985 0x11d61d484cd08f6 0x13ca23dc25502e1) (w 0xe0a261c4a90e4e 0x10cc234455786b2 0xea408184788e4f 0x4041d4839688f3)) (q (w 0x13342e083948e8f 0x1ba618186e88b83 0xb822edc33b0bb5 0x5c23a4c3b90776) (w 0x2c41b2474b842a 0xfd23a6c3870702 0x1d3e173844f080a 0xaba3a8c0770a35))))))) (q (q (q (q (q (q (w 0xb9c1fa475384a6 0x1d5e1f2874e8eab 0x1d6623582f708d1 0x114c3adc3e50835) (w 0x12941af84908ebb 0x37c1c3475f89ae 0xc4c188832a8ec3 0x1d8e16581708627)) (q (w 0x168a335c44d0cd5 0xb9c1c0451d8a3a 0xff417a83f68b47 0xad416381c485eb) (w 0x1d6c18c804c8ecb 0xba41c3475b87ca 0xac4127823e8ecf 0x154c0a14769856a))) (q (q (w 0x1db608882b08ed7 0x2dc2e7476f8386 0x1dc60dd82b08b9f 0x1dce16e82f30e99) (w 0x1dd616e82e70e99 0xb6c22784050e45 0x155e0648556880b 0x31a3bbc23704e5)) (q (w 0x1de607c80fb014e 0x6c629d85450361 0x632291c5230bc9 0x861fb83f50042) (w 0x9e413b824d0481 0x1dee20682e08a8b 0x1d9a3aac4090ea9 0x1134285477d81c6)))) (q (q (q (w 0x1e061b886d48eff 0x13e23c1c4030e22 0x9da3c2c4370d66 0x12f43c3c38707e2) (w 0x6323c4c28901be 0xfe400e819704de 0xa0c25b478b870e 0xb0c27b478d8956)) (q (w 0x2cc11f478f8956 0x1b523c8c2ad0562 0xfd23c9c2dd05ee 0xbfc39e479587fe) (w 0x1e5e1f883848e7b 0x12f425c827706de 0x11623ccc28901be 0x164c29084e7043a))) (q (q (w 0xe1210ec5910ba6 0xa0c25c459186b2 0x1e6e12d84ae8b27 0x1e76219859b02e1) (w 0x10dc3cfc2cd09f1 0xa1c0b847a189b2 0x1e9614384bc8f47 0x6ec0b847a78816)) (q (w 0x11a40cd84bc8f53 0x10bc22687ab881e 0x1ebe01580f88f5b 0x1ec616582cd02e1) (w 0x142a1adc35b0e6d 0x4341cb473789c2 0x114c26c850a8f67 0x1ede199846a8f6b))))) (q (q (q (q (w 0x823dcc4a30b25 0x78427b47bb8b36 0x1efe06781428f7b 0xaba1f1c56707c5) (w 0xcec39c4567846e 0x128c11984948e73 0x1f0e02d80968f83 0x1d523e2c43d09e9)) (q (w 0x12d23e3c3e508a6 0x11e23e4c49f0812 0x91424e4479857a 0x11aa122c47d0906) (w 0x1eea23ec433042a 0xb82241c4bd0512 0x4340a4449d8986 0x2f605e80b88987))) (q (q (w 0x5123ddc2dd077d 0x171424d47cb81fa 0x195c378449b8ad6 0x92c1b5849a8ad7) (w 0x126e1af86fa86d7 0xdae275836b09cd 0x120a275c19b08d9 0x12f22e2c5090806)) (q (w 0x142a37dc40b051a 0xf0c22f47cd89ae 0x1f4633182ae8f9f 0x12e23e9c55d0531) (w 0x33c2ea47d58956 0x1f6620483b28faf 0x16aa3edc0cf022d 0x12a438847dd8af6)))) (q (q (q (w 0x1f86321872c8fbf 0x13d23f1c6430d71 0x13843a247e583ba 0x1f9e08183968e8b) (w 0x2c600e80b10015 0x18123f4c18903fd 0xe8c1d2861d0592 0x1a5438c83868fd7)) (q (w 0x1fbe1f284248fdb 0x146a365c4c50d95 0x1c4a3f8c1050212 0xec4170471389aa) (w 0xf7c3ca47f3876a 0x1fde03e81fe8feb 0x1fe61f6846503fd 0x8023fdc20d03f9))) (q (q (w 0xfda2dac1ff0b6a 0xc6c18447fd82fe 0xaba3ffc425083a 0x2a409c48018476) (w 0xbec0074803826a 0x124a007c0a1034a 0x7ea402c2330946 0x2cc156480782fe)) (q (w 0x4040a248098562 0x1e063c084b49017 0xe1a406c22708fd 0xd42058c3810162) (w 0x93c16b480f862e 0x2bc00542d783b2 0x1244129823c9023 0x61c13b4813892e)))))) (q (q (q (q (q (w 0x205e0eb8468902b 0xfd41fe81990319 0x206e17483fc9033 0x13dc27a8323077d) (w 0x207e10385ec903b 0x992240c5bd0901 0x13c43cd45bd844e 0x1e6e0f0844a89e3)) (q (w 0x208600c801b07f9 0xfda3b2c765055d 0x110427c48238806 0x10dc16384f4904b) (w 0x1b8c333824d02e2 0x124c24880b70972 0xc6c2124827893e 0xcfc22f431b883a))) (q (q (w 0x18a40ab85ee9053 0xc6c24d82e09057 0x9340b886670376 0x124405b86e30972) (w 0x284415482d8926 0x1024416482f8296 0xcec196482d896a 0x165628885949063)) (q (w 0xac2416c4531059 0x1e6e18d841d0f36 0xcb2362c6c50a7d 0x10c3a048338b1a) (w 0x163a3a0c1fd03f6 0x137c11f47ed8fda 0x1d0241ac2b10556 0x6cc41bc2b11012)))) (q (q (q (w 0x20ee2ba832c9073 0x112241ec45103f5 0x11a423684498642 0xad40e982ae907f) (w 0x210e1f283f69083 0x7ea422c2550559 0x2112423c19b032e 0xe943074845849a)) (q (w 0x1a5419648498746 0x2136181832a9097 0x5c2427c3030659 0x9e2428c5f30416) (w 0x114c1fd4185830a 0x200626f880090a7 0x1b761ec86dd0789 0x13d242ac4e10389))) (q (q (w 0x2bc41a4857893e 0xc8c22348598556 0x196e22a865a90b7 0x217616d82dd0789) (w 0x13da2dbc8490b6d 0x392424c4f510b6 0x1fa242dc383003e 0x5f43fb47e99042)) (q (w 0x137c1f383f682fb 0xd24170485f89c2 0x11841a743438686 0x7fa230c32105ee) (w 0xefa430c017003a 0xdc43a4831f0766 0xd5416d835690c7 0x1bd402482ae86ab))))) (q (q (q (q (w 0xd5e283825304b6 0x14240eb81dd03f5 0x219619d83d08deb 0x211c0ff8045038d) (w 0x219e0cd819702d6 0x1012434c02d01e5 0xe1a202c2dd0682 0x113c363486b878e)) (q (w 0x13d443184f88d8f 0x100c227846890c7 0x1bfa437c1d910db 0x13543f346ff889e) (w 0x12ac16184f48fcf 0x113c236487189b6 0x21d61a083d690e7 0xf9c43bc44f07ed))) (q (q (w 0x1b8c25e849f032e 0xf9c0cb83f690f3 0x127c20787ad097a 0x12da43dc44f0dc6) (w 0x21f625584fb04aa 0xb8243fc3030731 0xb2c27b48818696 0x22160d784149107)) (q (w 0x140a443c40b07ed 0xe7427c48898992 0x223620482e09117 0xb52447c04b0231) (w 0x18a2169c2d302de 0xb3427d42d58dc2 0x135c34844fb8e92 0x122c05b82408d23)))) (q (q (q (w 0xb7c1a946e184a6 0x224e1eb889185ba 0x9ca44ac3030c79 0x1140fd489784a6) (w 0x9cc05782409133 0x22640ff489b84ee 0x227626e882c9133 0x1efa44fc40f107d)) (q (w 0x135c42b47bf829a 0xac40de881090af 0x115c28548a1855e 0x229606080fa9147) (w 0x229e2b780710a35 0x1d72278c37109e1 0x136c3c7475d89ba 0x1dbe270876e8f1f))) (q (q (w 0x2012366c50d0d99 0x135c413480589be 0x1b2e28686ca904f 0x217a403c457100d) (w 0x38c0c2485f8a0a 0x165e2638596830b 0x21923c2c4d90f09 0x134c44248658a22)) (q (w 0x1ca62648728910b 0x1fe239cc5110e71 0x5ac44f47f9889e 0x14562868514913f) (w 0x1ba22edc5110bb5 0x13fc23a46e989a2 0x1d6e26e875a88eb 0x87223cc4cd08f1)))))))) (q (q (q (q (q (q (q (w 0x14041421d8a1a 0x131c3a340818102 0x11d615e84748107 0x111a3a3c4530eb5) (w 0x115c353444783ae 0x1d6e19083508d4f 0x71a454c33d0bed 0x22ae0fd889903ae)) (q (w 0xc22394c3030e51 0x5c13b4309862e 0x22be20184bc915b 0x9ca458c403096d) (w 0x8e42dc48b3830e 0x10a420a45b9845e 0x22de0248740916b 0x1002034c069010d))) (q (q (w 0xf9c1fa451d8a3a 0x22ee19f85f09173 0x22f620e831b0895 0x1b4e17f83030da5) (w 0x106245fc3030735 0x2b408948c18606 0x231617d80329187 0x1fa032c32700c9)) (q (w 0x215415748c78086 0x215600480ad0556 0xab2464c0df04e9 0x10f427c48cb89be) (w 0x233e0eb82ac919b 0x12ba468c22b02e1 0x12c08948d386de 0x20da46ac8090562)))) (q (q (q (w 0x235e27081bf08aa 0x234246cc0cd0a35 0x114c21048db8302 0x237e20584b691bb) (w 0x2192465c2371195 0x136c27a421d843a 0x238e19f86cc91c3 0xfea472c2b70559)) (q (w 0x12f2473c45705d2 0x23ae1d988e98812 0x12f200cc0191159 0x8ac25748ad85ee) (w 0x10c36148ed846e 0x2262477c2ad056a 0x115421248f183b2 0x22f40ee841c91e7))) (q (q (w 0x9d446d827691eb 0x131c323873a91b7 0x23de20584bc8e77 0xa3a133c22704cd) (w 0xfec12c819704de 0x113c1bf84bd0e22 0x211c0b848f98806 0xa0c3d148fb908a)) (q (w 0x136c16182ae91fb 0x240614784b891ff 0x1aea481c1b31011 0x100c01046bb89b2) (w 0x241e24f84b6920b 0x156e26981af0ab5 0x175214cc4d30531 0x113c01045d58606))))) (q (q (q (q (w 0x1aee22686ba8043 0x79c010c4030041 0x133c26586229213 0x242e42786188997) (w 0x24360a981550be1 0x19760f6865d0cbd 0xcb2347c68f03d9 0x197233dc1ed0cf6)) (q (w 0x1e4322465d80d6 0x1434444464590ca 0x243e07f87be9113 0x5a60c8824902d1) (w 0x364124c0dd0015 0xa2c14180e49223 0xb52489c009000a 0x215400549158956))) (q (q (w 0x7412d816f06ae 0x94c12c827304ea 0x1aae03c86aa86af 0x20a42ac0790985) (w 0x190431649178b0a 0x24660cd82188c83 0x27404c819d0431 0x86611b8494833b)) (q (w 0x1f4e26a87d30731 0x27248dc1870de9 0x197248ec1e303ba 0x69c20b465d835e) (w 0xeb41d5856e923f 0x23be0de88ee8757 0x178a490c1110015 0x15cc17245e3898a)))) (q (q (q (w 0x42428945738a36 0x221e0bf88869247 0x249643681d7107d 0xf6c1ec83b10685) (w 0xdae216836a924f 0x7fa216c72b0681 0x163c432492980ce 0x34c289492b8a5a)) (q (w 0x4341d1876a925b 0x1d643a4492f8a1e 0x1ae2498c43d09f2 0xe943f349338b0a) (w 0xa3420784bc926b 0x135c24f84f6926f 0x24ee27784b49273 0x248a3f7c4dd0fdd))) (q (q (w 0x3444964923820a 0x1b160d786c4925b 0x1b1a413c3e5104d 0x7ba363c44f0d6e) (w 0x2dc11e493d8406 0x10bc226846a927f 0x250e1d983d89283 0x214e42983e707f1)) (q (w 0x14f629e857f071d 0x15fe0e881dd0841 0x11ac236843f0ef5 0x1dee1a2888088db) (w 0x2184408488188da 0x61c40a82731132 0x251e3ac8862928b 0x23a2385c1a30e15)))))) (q (q (q (q (q (w 0x95413948e98512 0x1e432f4949849e 0x25361ce87129297 0xf624a7c17b1135) (w 0x11c2bf495182be 0x1db60de876c92a7 0x75409b49558a0e 0x25660eb82b092af)) (q (w 0x7fc308495b83c2 0x255e4ab82b092bb 0x12e407b84a104a1 0x25861f2831a92bf) (w 0x186a437c1e110dd 0xcec2fa49638806 0x141c3464965867a 0x259e20583fa8d1b))) (q (q (w 0x141c093811f055d 0x25ae1b888ec92d3 0x18d24b6c4f10971 0xe8c39d496f8a1a) (w 0x6cc10581fc8e77 0x25ce03c814692e3 0x47c3c78939047d 0x12e24bac2c9021e)) (q (w 0x25e625589778516 0x71409b843500c5 0x8fc0eb80090176 0x18e283893909f2) (w 0x8fc12880af01ed 0xa34371868b0952 0x25e40b889790056 0xac14680f692f7)))) (q (q (q (w 0x25fe371817092fb 0x134431d4981893e 0x24b4343463b899a 0x202c1b3830f00e2) (w 0xbbc32b83970732 0x148c29f864d0d32 0x4041d287330bbe 0xc3c03a88a680e3)) (q (w 0xe64405835d06ce 0x1a641778657072e 0x177c291853f0c9a 0x1d62668101074a) (w 0xbbe28382c7119d 0x712031c063055d 0xc3e28382ad0d1a 0x1dc628382c70ee1))) (q (q (w 0x229e28382c712b1 0x11b2347c68f07a1 0x1f140e884a9128e 0x141c16388a70562) (w 0xb1c466446d8a12 0x121c1fe48a78a0e 0x541c2836f095e 0x3dc17d80310026)) (q (w 0x12f40b5816f0a12 0x43c08e82490972 0x1c1200ac1650222 0x47631c80790606) (w 0xbee43283c30b29 0x7941718427023a 0x122c029808f070a 0x202411f811312be))))) (q (q (q (q (w 0x5bc0a58507055a 0xffc25c815901fa 0x1e4197408f897a 0x21942c786950787) (w 0xb8c08ec11d0676 0x12408985cf070a 0x52c2838403011e 0x184425e815901fa)) (q (w 0x2a41ba80c6811f 0xff424383e68b9f 0x11ac08e82e3070a 0x3dc0148091031a) (w 0x142404781d903c2 0x3f40b586110296 0x5bc0ac84b90b9e 0xcec3e78864811f))) (q (q (w 0x8fc24488188123 0x47625c816f0a12 0x76404d83330ed5 0x14c021811d0d1a) (w 0x364076837f0226 0x52c04780c901ba 0x1092029c15901fa 0x202446a823f0912)) (q (w 0x23e2848507055a 0x364076c3eb0709 0x12c20e8113016a 0x6ec04786b303c2) (w 0x5bc0ac85090a0e 0x18cc03c87e2823b 0x12e408e80530c16 0xb540a585b7097a)))) (q (q (q (w 0x184400a815901fa 0x117c1d1863e802b 0x151c33b85b307a2 0x259432081ed0a96) (w 0xe8c2fb40538c22 0x10961d18630823b 0x151e34a858f07a2 0x151c48887190709)) (q (w 0xd4416f84af0916 0x14c206846b0666 0x69c03c82d50a12 0x12e431483ff0c22) (w 0x7440dc81d7097a 0x141c16282b1055e 0x59400a816f0296 0x14e1ba8250802b))) (q (q (w 0x202a2a3c50712b5 0x1e4304862d1256 0x18440a585cf8806 0x16dc3148159097a) (w 0x154a00ac01502b2 0x3f42f78145067a 0x1a3a2fbc61100f2 0x1a3e30889650c82)) (q (w 0x1d64235831f06a1 0x7440ea81370d1e 0x17dc2a382b1034e 0xb1416a85090a0e) (w 0xb621a8c61100f2 0xe3c19685810622 0x14cc17583690af2 0xcf40a2871b0ada))))))) (q (q (q (q (q (q (w 0xb6407e895685b3 0x141c1a8839d023a 0x184403c82c505aa 0x3c40a580e70c52) (w 0xdaa00ac165002a 0xf3c1b38301066e 0x20c37c83d110ca 0x174c2c784b10d72)) (q (w 0x14bc29680710d32 0x182430a8145098e 0x72407e80790c62 0x20e080860c80e3) (w 0xb662a3821510d9 0x163c16c88650c59 0x1e4304880b0a5a 0x18440a585b700e2))) (q (q (w 0x540ac862905aa 0x141c1608752802b 0x1bec251817080e3 0xcf429184b10c5e) (w 0x17bc30a84c70746 0xb660a584b90c62 0xc46145828d02e1 0x18a400a82d505b2)) (q (w 0xc442e784bc85b3 0xb640ac86290b6e 0x56308814b002a 0x166415886570f95) (w 0x259434783d1034e 0x1eb40b842d98a0e 0x3f4181846d0c56 0x195c34a8145065a)))) (q (q (q (w 0xcf41e885990b1e 0x184403c85ef05b2 0x141c03182b085b3 0x104417040638592) (w 0x5c421a828d097a 0x18c4ba82ef061e 0xe7427b84f90952 0x25e40b282c905b2)) (q (w 0xb6600a814b0a0e 0x10bc3d687a911b9 0x141c17f83030c56 0xa3401780f686a3) (w 0x18c0b881230e92 0x51c07e80c908da 0xcb42be8657028a 0x1bc4bc816506a2))) (q (q (w 0x14442f7862d067a 0x54308814b05b2 0x23c470402f8c52 0x25f2031c4370376) (w 0x44c0b880d90152 0x141c4bd868d055e 0xd141df408f92f2 0x10f410a84a908d6)) (q (w 0x142428388a70f8a 0x48e499880a8153 0x182403c862b074a 0x18e4bc808f00c6) (w 0x182431784b100e9 0x18c16389810c2a 0x18e0ac814b12f2 0x25e40b882c70151))))) (q (q (q (q (w 0x18c288862d126e 0x54017862902b2 0x1e6447640158c22 0xbe14488c90972) (w 0x9dc3cc83650f2d 0x232406f84bd046e 0x5600a82890d62 0x22ba031c6571015)) (q (w 0x25e40b8407584f6 0x141c3e28937011f 0xb663ad886c8153 0x22ba1a2c1811135) (w 0x1b843cb43518512 0x232425e84b904ee 0xcb21b5c0df0512 0xe7c29e438f8666))) (q (q (w 0x1c6c2b683d105d6 0x15fc4984435867a 0x18b43d68171059a 0x10d416a851112f2) (w 0xbfc18083030c56 0x17bc0b2833d065a 0x52c07385090a0e 0xd9c29e44358c52)) (q (w 0xe941e883cf066e 0x1acc4a3894086cf 0x10bc4bc8171042a 0x18b41b382d5126e) (w 0x219431582ff0602 0xe9449a86b90e26 0x163c21a81590c12 0x14cc29686990af2)))) (q (q (q (w 0x1e432f810d0a5e 0x5430886290c3e 0x39c28485070296 0xc0629a880a802b) (w 0x209c0b881bb0f21 0x1c425c43678a0e 0x6e415840718516 0x11b602d8134886b)) (q (w 0x44e00280070225 0x14f60b888d111fd 0x10d628382c50869 0x4622b6c5070ce1) (w 0x1c9a2c0c005000e 0x4c22e7c509042a 0x200c44745f780ba 0xeec41246718652))) (q (q (w 0x1eba347c2cd0a0e 0xf9440d4285850a 0x41c08585728d67 0x35629580d48ae7) (w 0x2a23ec50908f9 0x1c9e088852b821e 0x1d223a9c2e90709 0x19c409a475b8812)) (q (w 0x12c411382968ce3 0x142428387fe8f2f 0x1eb628387908f53 0xd6e1cc835b072d) (w 0x1ebe14584a30971 0x1f1626384d10c79 0x1923e7c25b0971 0x11ac050809f0076)))))) (q (q (q (q (q (w 0x127c14688de80cb 0x1ffe1d1863c8fc7 0x77e16881df0261 0x124424980b70ccd) (w 0x24fc249481b8a0e 0x22c2412c5070922 0x6ec3d6489b8946 0xab424488e0914f)) (q (w 0x106420981a7084e 0x233628383df07ce 0xa34054886f02e1 0x2a6483849f0516) (w 0x1e5617187950b29 0x233416387e302e1 0x104c21383e710e2 0x19cc30447e387be))) (q (q (w 0x18c4413862e90e3 0x203a466c4c7099a 0x5cc2e7857f0d6e 0x9ec14685bd02e2) (w 0x100c2848507097a 0x173e21786ff10da 0xd9e0b882c706cd 0xcf423582150bdd)) (q (w 0x2092407c5090666 0x18bc24f8857058e 0x140c2ca84b1084e 0x20c434a85790b66) (w 0x1714241862d07fe 0x25e40b886150a12 0x1b4420c48258df6 0x20c42bb85a70fc6)))) (q (q (q (w 0xf9c24f87110c5a 0x1344181882507be 0x184403c862b0c52 0x5cc49e809e8fc7) (w 0x20641fe88210026 0xccc19e85ef0a12 0x15d4418482585c6 0x17141ff862d0e72)) (q (w 0x18a428483030906 0xcb2467c61100f2 0x20963088331104a 0x1bfc038854702e1) (w 0xccc30480fd0c3e 0x1cb437c87130c5a 0x15ec2c48831065a 0x13a2038c3a30606))) (q (q (w 0x187c24c848911ca 0x18b40d381af0e22 0x16ac2ec85830832 0x131428386fb00e2) (w 0x18a41d1830307be 0x18c446783e700f2 0x1c6308862b0fc6 0x16cc412873d0b29)) (q (w 0x14fc323857b0a9a 0x176628485070bca 0xbfc418858d0e25 0x109c0dd875d0c3e) (w 0xe8c28a81710636 0x18c424c84a305c2 0x18bc413882d0936 0x185428385d90962))))) (q (q (q (q (w 0x233419d85090eaa 0x120c2e283ff0c5a 0x18a400a85090df6 0x120e308807900e2) (w 0x12c41b385cf0c3d 0x203430f45c58c2a 0x108433481bb0932 0x1714316883105fe)) (q (w 0x141c4bc8171086e 0x185425886290a12 0x229c30f45c58df6 0xa2c15b822702e2) (w 0x1b3c25e873b08fe 0x18bc25885e10b7e 0x15cc1ad45d98c2a 0x10840d381f102ee))) (q (q (w 0xcbc17f82eb084e 0xcec41885db0b2a 0x17641ff84030c5a 0x1bec2e286310746) (w 0x1e431485090a0e 0x16242bd83df0c22 0x14fc2aa854d0bca 0x17842df86470b66)) (q (w 0x120c1f2862f0962 0x18bc266861500e2 0x1c6038848307ca 0x2a21adc6490635) (w 0x24dc48240a98806 0x15542e744838a12 0xf7c113847f0b86 0x15ce38884990906)))) (q (q (q (w 0x15cc30f86fb06cd 0x120c1f38711122a 0x144431680a90c5e 0x1c427e84ff05aa) (w 0x12da038c6290c2a 0x54430440a98912 0xa6e0d7829a86cf 0x236c358868f018d)) (q (w 0xdac170897901ea 0x23a4144879901be 0x120e1d28608818f 0x541b580c7005d) (w 0x10f4407401580e2 0x1ae2017c33b0c5a 0x1a0c2734071874a 0xdae0e88170818f))) (q (q (w 0x1e3c3d644b7833e 0x18e031858a8ae7 0x170e18181010e5d 0xe961d285531015) (w 0x189a2e2c4c90c45 0x18fa262c4d3098a 0x18e2287c5110a1e 0x1cb22e7c625035e)) (q (w 0x207c312406380c6 0x176e26787968bb3 0x17ea324c4d50d01 0x14242cd468182aa) (w 0x13dc0f087628b37 0x1ac624f85070dee 0x1ae60aa81510bf1 0x18aa367c4d110fd))))))))) (q (q (q (q (q (q (q (q (w 0x197c181861f0ee2 0x1a540a2832d01fa 0x1cee2cc858f0cae 0x12761f387550939) (w 0x1ac427c87a1087a 0xb3439d83d1073a 0x141c0b8868f005e 0x79c00a86810a12)) (q (w 0xcec36446b18792 0x1ac2364c5090666 0x1ac603c82870506 0x1e8421e849f0939) (w 0xf441ce84f909ee 0x1a3c01782cd0e76 0x1a0403c85090a0e 0x12761e481e7002a))) (q (q (w 0x5c2347c6b10fa9 0x127434786b18f4e 0x1a0401783a4893b 0xbe1e481e7002a) (w 0x192347c2830fa9 0x17bc10b86c9034a 0xccc19d833d0c5a 0x1a3c0b883a50a12)) (q (w 0x12743048163005e 0x79c00a80790d02 0x75c3ae402f8792 0x1e440540658fde) (w 0x5542f4449d8c1e 0xf9431146c982ae 0x23e4322862c8e77 0x94c1d182750192)))) (q (q (q (w 0xbc34086310972 0xa0c1e481e7002a 0x18b423e85ee8e7b 0x21943158333067a) (w 0x1a642c7887f07a2 0xe8c4a5852f0a5a 0x18c430f84c9021a 0xf240f380150d02)) (q (w 0x132439e81708993 0x19431544c9805e 0x164a39ec2ff0606 0x5e21abc1e706ae) (w 0x69c0f681f1031e 0xc16282b10a86 0x33430480fd0216 0x51c40581450146))) (q (q (w 0xf3c2cc854d0cae 0x17ec340842504c2 0x79c28383c9002a 0x161443f4593805e) (w 0x151c31580fd028a 0x18b42f7880f08fa 0xf444328333067a 0x15bc19a832c88fb)) (q (w 0x334085851b060a 0x1a540a381450146 0x11f42cc858f0cae 0x1e42c9838b071a) (w 0xd5c0b88425098e 0x542fd86310d02 0x132401783c903ce 0x4d41b980c48147))))) (q (q (q (q (w 0x32432240cd825e 0x66420782770c5a 0x1a041d182870f4a 0x79c00a802f0c62) (w 0x1712017c0a30792 0x28e262863d098a 0xe02182c16d0689 0x434313434587de)) (q (w 0x163c19e884a86af 0x11f63f2884886e7 0x1b92262c1010c0d 0x67c1fb40d781ae) (w 0x19940f644c98302 0x110c190891c8a8f 0xbe40194443888a 0x1cda2c9c097013a))) (q (q (w 0x69446245c5889a 0x86626f82188dcb 0x1fba320c1e70c81 0x44421a476388a6) (w 0x1962298064886b 0x16f2336c4570cd9 0x137c3e045bd8962 0x16a626885a88ee3)) (q (w 0x23ea133c4b104cd 0x115c4a2479788ae 0x1d9626d87648f33 0xa6a362c4d30d89) (w 0x53c2e1429b89a2 0x1e6e270879a8b87 0x178a048c5110121 0x85444045e38a1a)))) (q (q (q (w 0xe960a883a48f5b 0x5c23e0c33d0659 0x10a431947d583ae 0x173c10385f28fc7) (w 0x78445e45cf835e 0x1fbe11a800a8fcb 0x1cfa406c14d0c15 0x115439b473f85c6)) (q (w 0x5b60b6894e8e6f 0xb82112c2250685 0x40bc45a38b46 0x63c29c82290a86) (w 0xa640f881cf0486 0x15240d786610536 0x43429785330ab2 0x188426986328003))) (q (q (w 0x6000894a82f3 0x6cc0b8418f80f2 0x27c092809a8453 0x90e1d186ca824b) (w 0x136c15882c70a79 0xa640dc853c8533 0x54439386088533 0x134e1af849482a3)) (q (w 0x187a29cc159025d 0x1364479453d89aa 0x203e45f862a8a87 0x1b7a40fc02d0131) (w 0x163442646df89be 0xdd61ba81368b1b 0x7ea412c16501e5 0x5ee228821102f6)))))) (q (q (q (q (q (w 0x209e05980b5092d 0x8a2416c5bb0779 0x212e0ff82010336 0x1d92252c4a509a5) (w 0x1e4c1a944d3846a 0xc16385830486a7 0x12e437186d70925 0x1d960ca889e8daf)) (q (w 0x1e4e010840310ee 0x188c2c6c58d0d9d 0x21fe367863c90ef 0x1cc2440c319060d) (w 0xf54453c4d709ba 0x6c00b8386917b 0x10a42868728917f 0x18b4304862b0c62))) (q (q (w 0x231626e84d70e53 0x2312466c0e30015 0x22f626f861f117a 0x21de303810110ed) (w 0xb8c43b872b0e51 0x1b74199836d0702 0x141c1ce88bd07b6 0x21de26f84dd09ae)) (q (w 0xf54376840d0fe5 0xe04246875487ab 0x141428387f305ce 0x10143f9448d90ee) (w 0x1bc42c287b2880b 0xd041ea83da8ddb 0x20ec36643d58762 0xc0c3eb4877867e)))) (q (q (q (w 0x1b2448685fc8faf 0x1636086858c8d93 0xc7c1de83710e21 0x229e24684d7114e) (w 0x147245ec33b0c59 0x72c0c982ed0572 0x1b3439c84170d96 0x163429086c10ba2)) (q (w 0xcec21485870cfa 0x1304181862d0e26 0x13741ce86290c56 0x135c318848d114e) (w 0x1ca20e5c4df0c3e 0x5342fd42ed8fe6 0xaf43e9414d8c12 0xa4c36541038206))) (q (q (w 0x16242e884170d9e 0x22242f286470d82 0x19ea20bc4290a1a 0x179c367448d80de) (w 0x179e2d2867d0606 0xf9419185bb0789 0x114428543c58e8e 0x1cac1a087308fa7)) (q (w 0x1c4a453c1cb078a 0x18ac181865f0b0a 0xf6c308814b00f2 0xe741ea834108a2) (w 0x1fca1eac3b1078e 0xf5645383d50eae 0xcf4037837307a1 0xdce251871080df))))) (q (q (q (q (w 0xef23abc5850d9d 0x1cc6398831f0e56 0xc8c41648a787aa 0x1c52416c74707ca) (w 0x229a2a9c33d0aa6 0xf561ea81cb105a 0x105a3d2c40f0f49 0xb8c42644178606)) (q (w 0xd642e883810d2a 0x229e19d85270d96 0x12d2462c4550a15 0x233e1d883b5111a) (w 0x1f1c1e287f31059 0x21741e282ec91ab 0x1e2a176c3d50396 0x121c25e83f508ae))) (q (q (w 0x1fcc2d1840905ce 0xec61d883b5119e 0x1472176c3c705da 0xf3439c819305e2) (w 0xcec2c785b30d9a 0x18ac31484290bce 0x64e15c82bb0c5a 0x1fd215cc8a70c59)) (q (w 0x2134209873905c6 0x175c34a85a50a42 0x1b2c214833b0ba2 0x142431682bb8606) (w 0x64c314862b0572 0x72c1ce82ed105a 0x64e1ea82910c92 0x1b3a15cc0af0b61)))) (q (q (q (w 0x13a063c429018e 0x1a0c36742ed8102 0x143431643b58d96 0x64e1ea8193079b) (w 0x3e18f8325001d 0xf5625a83eb0921 0xf1c39044138702 0x64e0c986308a3b)) (q (w 0x160a2d1c7e30c69 0x57c1ed45838606 0xd9c31443498692 0x2ec06c80f28b63) (w 0xc8c3af83be8ba3 0x1eea2ebc74707ca 0x13543d942db85b6 0x1a0e03d800a8bcf))) (q (q (w 0x1c8624f87d90969 0x228c00782ed0015 0xc940b1828f0efa 0xe1c06486ec85db) (w 0xa24333869107d6 0xb3c0ec866905da 0xdb41df881d04aa 0x1b8c209835906c6)) (q (w 0x12d434588810d46 0x1c8408a839d093e 0x16c414881cb0326 0x12d43ad81930e42) (w 0x18b2176c193093e 0x1ed417646678a22 0xae42b642ed8326 0x7ec00a456d86f6))))))) (q (q (q (q (q (q (w 0xb3c14781d90cd2 0xe141b6881d04aa 0x142440d83ed07d6 0xf541c24669878e) (w 0x163c33e87b287ab 0x764007896507a2 0xdb41df881d059e 0xa240b183d506b2)) (q (w 0x18a433386690f72 0x12d40e5839d0806 0x1a2c2b6849f0dc6 0xf1c2d882910d46) (w 0x64c24f84b50eb6 0xf1c2eb400f85da 0x12d4176800f0eb6 0x1272007c193093e))) (q (q (w 0x64e307863d1266 0x17bc181833f0919 0xbb6320862b0c5a 0x18a246c30310ed) (w 0x64c304862b00f2 0xf1c1ce88a30c22 0x64e0e583c10296 0x127631c80830fc1)) (q (w 0x72c28e81930db9 0x72c1e283c1078e 0x1be181806e8327 0x227a1e0c33d0d2d) (w 0x1db43e843c5889e 0x15b606e87668a3b 0x17ba2ebc1890fed 0x512037c62b00de)))) (q (q (q (w 0x1014398460f8eae 0x198c2e644058326 0x62c07186da8cd3 0x159c024852a8317) (w 0x1b042c146979196 0x14ac28e46db8b0e 0xcec31c451d8eda 0xec61e383b08a57)) (q (w 0x18d42c185dd0d95 0x3ea2eec6370c66 0x802365c28d0056 0xfec00b840b0452) (w 0x115c1748189070a 0x6f405c800a8453 0xfec244884706fe 0x5fc20586e3097a))) (q (q (w 0x48409582c502e2 0x115c3b882290a3a 0x69c2d4862a8453 0x5c236ec3df055a) (w 0x1b74376c2c1058a 0xd6424784870dc6 0x259a114c39d0452 0x228a36ec45702fe)) (q (w 0xff2114c61f0452 0x1cc622b82e90312 0x5c43abc457110d 0x2014398851d058a) (w 0x64c007861f0452 0x71415942298396 0x1bec42d8009021e 0x2484097475b82e2))))) (q (q (q (q (w 0xa3c07780eb01b2 0xef4192875b02d6 0x104c25e83710912 0x7c1c0869707d6) (w 0x8a430f87710706 0x3c0e581930762 0xcbc181852a8eb7 0x244c1c3452b8662)) (q (w 0x1b8c25c83eb02e2 0x2c15981b9096a 0x1e432c475f8e4e 0xe5c04c858b1056) (w 0x19661ce80fd023e 0x1b8c25c816f051d 0x196415981c50edb 0x1d9c45f80dd0022))) (q (q (w 0x18da0e2c611000a 0x62c0e242b38b46 0xef418f83250ebe 0xd8c1b6848f090e) (w 0x187c3e2875b06b2 0x72c0c983b10452 0x12241ea41c5801e 0x200415780e5091e)) (q (w 0x151a3adc6970e4e 0x69c320882b00f2 0xc7c192809901fa 0xef44b485cd055a) (w 0xa3c25c83710912 0x5c00e83fb0816 0x72c3b883850022 0x62c17480050a12)))) (q (q (q (w 0x54308800f0c3e 0x121c3b6830e8ebf 0x62c00a875f091e 0x543ad800f0c3e) (w 0xec4114861f038a 0x3c20281cb0326 0xc7c050806e838b 0xdc448c81a1077a)) (q (w 0xb5434086e3097a 0x18441ce83df0bba 0x9ca037c40b0df6 0x60611b88fd0302) (w 0x49c09682b700dd 0x71416282c102e2 0x10140c983b10c3e 0x1a5a037c229001e))) (q (q (w 0x122c36b412d8316 0x1bec187c85b038b 0xac433181b902e2 0x20143938801055e) (w 0x71415745dd8c3e 0xd6406e80110cb2 0x177400f8767117e 0x187c192831f0c22)) (q (w 0x4630f812d0762 0x13c18786cb0101 0xbb200fc009056a 0x7c0d38045033a) (w 0x1844402866902e2 0xb1440286b1058a 0x2c420583f8803f 0x7c00282e902e2)))))) (q (q (q (q (q (w 0x48409582c5024e 0x2014192831f0022 0x10d40b840118c3e 0x2063938668803f) (w 0xd6424586590b99 0x1b5c00e8013070a 0xba40c5882107fa 0x7c04086110c3e)) (q (w 0x4428480150b36 0x187c4028325063e 0x33c4b940118762 0x20630d8601003b) (w 0x1bc2dd80110779 0x3c0e583b10452 0x101444087c50326 0x1be0ab83c08023))) (q (q (w 0x2a090c3cd0c61 0x25bc31b4127837a 0x1b8c480412b8a1e 0x4b61b683710ee2) (w 0x4600881cb11a9 0x1fb2007c00f0c3d 0xcec32288650192 0x67603c860e8327)) (q (w 0x48e30481230c55 0x1b8a0e2c6570b59 0xb0c0b84229893e 0x207411482b5858e) (w 0x127c007812d825a 0x8a60e580110e42 0xdb440e82c71301 0x8a4345828b0826)))) (q (q (q (w 0x127c00781cb0e42 0x72c09642298022 0x20da096c3c7093e 0xb1c0d9885703ba) (w 0x25e400a86e302e2 0x8a428483c7025a 0x4424f800f0396 0x4b43e48748825b)) (q (w 0x20cc1ca412d8022 0x232a114c4d10606 0x5c2176c5670092 0xbb416182c70302) (w 0x8641b1818b0016 0x44096800f093e 0x1dd43f9400f8396 0x614070800a825b))) (q (q (w 0x23c42a0418184f2 0xc042f241cb8a12 0xbb62c485e48433 0x1b9a081c3a90205) (w 0x54c2f743018682 0x18bc395830082a7 0xc04008862e8603 0xc062ae87e68023)) (q (w 0xf6a187c06d028d 0x1cfc1974325878e 0x22bc12c88d286e3 0x14409843b18e22) (w 0xe2c1c6856e8783 0xe3612c828e8717 0xf3618181af0cf5 0x113c270876510bd))))) (q (q (q (q (w 0x1e6430843f98806 0x51a103c203040e 0x16c0b1440586e2 0xe841e844138136) (w 0xc5c1a7450f866a 0x157634f88308a83 0x5b22e6c4510ff5 0x225c458416d8336)) (q (w 0x113c37745dd8506 0x104e209809e8cb3 0x19a637f81dd0cb1 0x13e234bc4db0e39) (w 0x1dec40f46cb89b6 0x52236bc3b90e92 0x2445b46ef8a6e 0x1cfe0d787008e43))) (q (q (w 0x1b0a3adc67f0731 0x1ec4b8475f80fe 0x7ec4a982008ecb 0x13840de827111a2) (w 0x1b6c396476d88aa 0x1e2e0c383fc8db7 0x52017c02f0c51 0x66c0b8828f041a)) (q (w 0x14244318759115a 0x1bfc28384f50956 0x1ece16a86290cce 0x218c17b82f31171) (w 0x199c28382d50dfe 0x16423ddc5090c52 0xbfc1fd85c104de 0x1eec35d857f07be)))) (q (q (q (w 0x22b43d2817103a2 0x218c179875905ee 0x142427f87b30dfe 0x126431486670c5e) (w 0x13e41ce84f50956 0xb5442b850705aa 0x170612a84b88b23 0x14243d546bb84b6)) (q (w 0x199a3acc6290cce 0x1eae2c8862910de 0x1aec3d5875902e1 0x1c4433345918b22) (w 0x21e23acc9150c52 0x10bc3ac8171081e 0x16443148667087a 0xb8c1e1459185aa))) (q (q (w 0x43408088708eb3 0x1cd619f87348f57 0x16422c2c5850735 0x205c2e64591878e) (w 0x1a8418745cd841a 0xe0406482e300da 0x11c40a583b10706 0x17bc19985910022)) (q (w 0x1a8616a8121069a 0x11c435087830e85 0x1a8609082d50022 0x11c4350878307ad) (w 0x164416a81210022 0x17bc32e862a8023 0x199c31441219056 0x1b8c0e9817085ab)))))))) (q (q (q (q (q (q (q (w 0x13da32ec4b904aa 0x4426c878508f6 0x199e14584be88f7 0x135c24846a1922a) (w 0x1eee2c486ce8f67 0x834108887d02e1 0x1f2616a801108ca 0x11ee25c86e308f5)) (q (w 0x3c3ba46e388a6 0xb5400885910766 0x18ac17f86e28fa3 0xd0c426832b0952) (w 0x1cd429985ef0af2 0xe0406482e30286 0xccc31680110706 0x1f441ec814b07ae))) (q (q (w 0x1b8e08082d50b22 0x5c41a186fb02c1 0x1e1423d84ab0952 0xf641eb801108a6) (w 0x1a2a23dc2d50b22 0xb8c3a6886b01de 0xd0c2f781610e6a 0xf641eb862d0022)) (q (w 0x46c16a85910fa2 0xbfc23d41618202 0x11ee27e880f0736 0x61c1f788990015) (w 0x18541c387670c22 0x5143df80c900f2 0x11ec2c586570286 0x12d404a815f0bf6)))) (q (q (q (w 0x584254889106c2 0x46c08086e306b2 0xf640a583d70022 0x25616a85910fa2) (w 0x1cbc18187b50c55 0x17bc0a5862d0022 0xf6404a860902ba 0x58616a85910fa2)) (q (w 0x1dcc27c870905c1 0x1eac30f893909b6 0x18243758161021a 0x16443e883d7012a) (w 0x25616a801109c6 0x250a0b0c0ad0015 0xd0437f42d58cf2 0xcb434f87148683))) (q (q (w 0x11ee3ef877a87df 0x252271c0950022 0x17bc10984e30cb2 0x25403c806d0c22) (w 0x11be49d846e89c7 0x18a227ec43d0f3d 0x21ec04a46798d02 0x164416a46e38022)) (q (w 0xb560a580950022 0xd2c350874b08dd 0x2540088749081a 0x19e42d8882b0dc6) (w 0x1414234434b85aa 0x5c421e821509fa 0x25400886a108df 0x19e42d8882b0dc6))))) (q (q (q (q (w 0x1eb239ac34b05aa 0x13f427d85050952 0x1cd4206808f087a 0x20ac2d886790696) (w 0x1b8c04a801105aa 0xb562018094811f 0x11bc1a5c9150969 0x1b8c04a801105aa)) (q (w 0x1f240908610881b 0x119c234861f0406 0x1e8427e850509b6 0x441a58171087a) (w 0x100c20686e3012a 0x4043044121812a 0x1c14171874c8697 0x4416a869d0b22))) (q (q (w 0x23c27181210696 0x18ac22687848243 0x12a409082ff0606 0xb5404a8011096a) (w 0x9ec11387da8243 0x12fc2fd86150c3e 0x2454350878d0f1e 0x1a74317812102e2)) (q (w 0x138c00884ff05aa 0x252047c08f0dc6 0x164438e41218e22 0x44090809509da) (w 0x19d4170408f811e 0x48621d887509de 0x23c25483af0df9 0x4842c88011012a)))) (q (q (q (w 0x16440088095011e 0x4342c2865e8243 0xd063ef834085ab 0xe742bc838f07ad) (w 0xc0c0a2860f0a66 0x4409083408697 0x218a008c095011e 0xc5c026408f885e)) (q (w 0x83441c40958836 0x141c4b0412188a2 0x141c420438f8a12 0xf5e24085de875f) (w 0x1efa206c0790291 0xb8c429442f8202 0x114626f85668877 0x119623283ed03f5))) (q (q (w 0x27e03e8029013d 0x1ba237c6d90a05 0x101c43944818606 0x7160e28582880f) (w 0x12f225fc0790289 0x4821c6c4b5071a 0x1c641fd44e390de 0x201c100819f00ce)) (q (w 0x21921fdc17f08ae 0x2dc11f44fb8746 0x25441a483b2847f 0x13f619d83d28693) (w 0x13fe0b784ab1091 0x11be268830308dd 0x159e15785c90559 0x17622c2c40f0d39)))))) (q (q (q (q (q (w 0x16460f781f10b9e 0xfba2e4c4cd0c5d 0x133410c43ef80da 0x13361f287a88433) (w 0xfba2e7c3330dcd 0x17d431c89650606 0x115c41086a68bb3 0x80403d821e8beb)) (q (w 0x1a860de86759132 0x10622efc0110bbd 0x1c4c30344198e4a 0x1b8e08686248db3) (w 0x1c0237ec7070a7d 0x22d2380c4b1044e 0x245c21745018a02 0x1c1e1088806885f))) (q (q (w 0x21a238cc83b08b9 0x65432d472582b2 0x6560df845503fa 0x1cd60df820f100d) (w 0x22607b808901e9 0xcc207bc10f025d 0xf1c1a4474b80f2 0x1e163ba83b28693)) (q (w 0x22ea3c7c8310c6d 0x14cc290845f12ca 0x228442f83ff028e 0x1a8410181d90c5a) (w 0x32422b8799115e 0x44021801700ce 0x9b43d3807b1056 0x8340b8401784e2)))) (q (q (q (w 0x8ac0bd883d0d43 0x25ac44988ec82f7 0x8ac0b881cb0972 0x9c40de826d02f6) (w 0x5e03d80170f4e 0x1b2c04c811f02c5 0xdac0ee81db0562 0x47e11582c70826)) (q (w 0x208a071c0e30fdd 0x9b445741db889e 0x25ac1ba88ec8f3f 0x1ea600885e486eb) (w 0x1eae07181bd0d4d 0x10c00b87570531 0x8dc07183e70f56 0x1db41bf86dc802f))) (q (q (w 0x5e00b80e30e6e 0x18421b7c36f06c9 0x37c0a64017802e 0x38c14c81110e6f) (w 0x12f40d287788edb 0x52c0a684b90952 0xac41938446834b 0xedc08886cb026a)) (q (w 0x136c3b681a50ede 0x52c3cf80e30456 0xd4c1ee41a584da 0x1fcc09a805700a2) (w 0x12f420487370222 0x1e7c0718237034a 0x19e202bc26d0296 0x31202bc05701be))))) (q (q (q (q (w 0xa620d2c137002a 0xd4e08883278f4e 0x223411584410d61 0x9b425e84b90952) (w 0x183c31c43b78d96 0x244307863287bb 0x47a220c07907ba 0x8ac0b884db0dca)) (q (w 0x5c40f2821b01be 0xf41df831f0f4e 0x12a400282b10086 0xedc25c84ef097a) (w 0x1e7c00b81e706a6 0x38c26d822b04da 0x47c1528326823f 0x6e40f2411f81c6))) (q (q (w 0xd4e1ba84b88437 0xff21bac26d11ed 0x1aa21dfc50906fe 0x18aa041c0830326) (w 0x1e404187050606 0x1902041c2e30b6e 0x80c10d81630886 0x10c01e85b70882)) (q (w 0xff428282b101fa 0x6e41ff80df0106 0x20e1f384bd077e 0x20c088805506a5) (w 0x8ac11b837502e2 0x9b43cf80e304e2 0x15608f8057002e 0x1484273845b0c7d)))) (q (q (q (w 0x50429785330ba6 0x12e432080790932 0x542bf86e50826 0x102c3a2845302e2) (w 0xffc09581e70192 0x109c23085b709c2 0x10c02588dd0b92 0x70c3b782b101fa)) (q (w 0x47c25e805509c2 0x38c002822b046e 0x15c3cf801704da 0xe04199875880ab) (w 0x14cc2bc83c70dce 0x12e446980c912e6 0x25ac02b80170107 0x8dc11580550972))) (q (q (w 0x23ac1db805784da 0x156136805500ae 0x12f41a2836f0971 0x8d402a82a10a16) (w 0xba02bc26d046e 0xa7c02b83270256 0x38c3cf801700aa 0x25b40a5874280af)) (q (w 0x9b411b805700aa 0x25b402b822b0106 0x15411b826d002e 0x38c02a829f064e) (w 0x20ac08883c0802f 0x18d202ac14b0b62 0x150202bc9651176 0x25c415408385ee))))))) (q (q (q (q (q (q (w 0xf1c01740e38296 0x11ac4b2411f8022 0xcec31f41418666 0x86e274819387a2) (w 0x18cc115c3030ca5 0x9b629b865e846b 0x106c0d382ff0205 0x40e2848507083a)) (q (w 0x18aa14fc3a30901 0x4422c86310852 0x183403c849c8543 0x23bc46142f78c7e) (w 0x1eb2193c4570d0a 0xd4e22783458e56 0xcba1bac42d0cd1 0x115c4b843b7867e))) (q (q (w 0x1e403686110bd6 0x1ad40b843bf80ce 0xa0c44d4197832e 0x110614484bc8837) (w 0x111e26b849f08f9 0x197c29786990731 0x5c13b445b821a 0x1b7c0e9819688c3)) (q (w 0x9d413c845109be 0x11841394197846e 0x11460eb885684e7 0x53e304814f0bdd) (w 0x210a230c49f0f65 0x39c33c447d88a6 0x35e14080d6893b 0x175a252c4d70949)))) (q (q (q (w 0x4401744e988ae 0x13be28884fc805f 0x147227ec4570ff9 0x1344460451189be) (w 0xfe626d83f88a3b 0xb52269c00909a5 0x55c2a942d589aa 0x149e286852682af)) (q (w 0x892232c44f08c9 0x13440634225878e 0x14de0ac86d6818f 0x1e4a15dc4d10575) (w 0x143406344d1889e 0x105e2638416818f 0xaea047c4d9011d 0xd4c22442bb8746))) (q (q (w 0x3ea224c86d0cb2 0xc8c42b416582ca 0x102415a82e109ee 0x51a286c49f0816) (w 0xad427b45418aba 0x1a8c286869c856b 0x18ec26087c5094a 0x13062438380894b)) (q (w 0x1436181810d07dd 0x17c2183c317060d 0xae424a450d8a1a 0x187c03c82d48573) (w 0x48e24181228aa7 0x20342fe44838c52 0xe5a2aec4830d72 0x95434543978c86))))) (q (q (q (q (w 0x119a2ebc4a709ee 0x10c404a846b096e 0x4cc0a640958636 0xd5c43f431b8296) (w 0x45401e81388863 0x77c09941158232 0x18f40c7862683bf 0x126e283849a88cf)) (q (w 0xd6e284850706b5 0xa3c1c2848b0971 0x8ec11b80e50b36 0x184403c848281cb) (w 0xe341f881cb0d72 0xb8400f835b01ca 0x166c3aa81710cc6 0x8dc24d83c70a12))) (q (q (w 0x72e018882481cb 0xdfc00f80530eca 0xf1c00a83f50cc6 0x166c0b885090eaa) (w 0x14c018816486b7 0x54284801f0eca 0xe8c28a405382e2 0x12cc029800a82cb)) (q (w 0x1d5411d849106b6 0xf1c072859b0a12 0x9440e540538a0e 0xdec331801f0eca) (w 0x166c3aa817100a6 0x39400a849b0a12 0x67c403401f878e 0x7c314405389fa)))) (q (q (q (w 0x12744b9401f878e 0x822072c5fd019e 0x1cf42a788310f82 0x98c13e827f0a76) (w 0x14c4299851f0af2 0x88403c89730d56 0x5cc06781550392 0x26a0e4c50907fa)) (q (w 0x17ac302809b80b6 0x1864199833d00e2 0x80c0d384cd1216 0x15242bc81ef03e2) (w 0x72e29785330d32 0x181407e82c512ad 0xefc0e5880b028a 0x3c28381550392))) (q (q (w 0x14241fe8173046e 0x1b243e5883482ab 0x726162805b03aa 0x4e407e814b0289) (w 0x72616281c9026e 0x72435c880b0bf1 0xccc04d85e88393 0x1c419687c10bf2)) (q (w 0x69c26685ff0606 0x15e40f781f10406 0x14bc29986990a92 0x3c0aa80790392) (w 0x126c0628821000a 0x5c431480130476 0xba41fe81730306 0x1cc400a86110a12)))))) (q (q (q (q (q (w 0x4e1e38237003e 0x18b200fc9710c21 0x18ac1ff86310e72 0x16cc33e880e80e3) (w 0x3f4348840300e2 0x14241bc83f5075e 0x1294283849706b2 0xb1c17786ca80e3)) (q (w 0x157c0dd84cc8137 0xab20aac5090a0e 0x161c16286c1123e 0xc0c063839b0b6e) (w 0x18dc31a85a30c66 0x100c0aa80710f8a 0x5c41d780fd0136 0x12641fa83fd0332))) (q (q (w 0x125c249835906f2 0xf1c28485070026 0xd541944013801e 0xf43a0820b03ba) (w 0x223c08c8819036a 0x10a438c403d8b02 0xd5c371806d0ffe 0x25942f783ef00de)) (q (w 0x7f4101820b1056 0x1be09582ff008e 0x19241ab81650dc5 0x16542ec407192ca) (w 0x1c40a285330a42 0xd5419484271056 0x1bc027806700f6 0xffc00280591032)))) (q (q (q (w 0xff41fa819902e2 0x1b24332859080b3 0xc0c3c7869a80df 0x14cc3ff83a30af2) (w 0x1ae2038c145072e 0x17c038814b0262 0x1924201807900de 0x8a4311406f8d22)) (q (w 0x1e419d810d0746 0x100c03783570dc6 0x164005406f8d22 0x1a4424c87310de6) (w 0x124c2598275007a 0x126c3aa82e106f6 0xfd40cc81710806 0x125c1b1837907fa))) (q (q (w 0xf1c00780130a0e 0x31403740598a12 0xd6402c80150c22 0x12cc13a803d02e6) (w 0x1d54170837b0926 0x6640b884030936 0xd8c1bc83fd07ea 0x3c0098507092e)) (q (w 0x154a02cc509078e 0x6dc00a86110d02 0x164032838f05fe 0x126c3aa82e106b2) (w 0xff41fa819902e2 0x4c283849706f2 0x182a02cc509078e 0xc740db81d3034a))))) (q (q (q (q (w 0x1941c784390206 0x160c19c83e280df 0x161c29086c108b2 0xc0c063839b074e) (w 0x43403785a30c66 0x16431086370c6a 0x4ac13a830d007a 0x100c25982e10c92)) (q (w 0xf1c23887550d22 0xd64009849b001e 0x124c24c836306f6 0xfd40cc817107fe) (w 0x141c24b837907fa 0x9ac25c403d8a12 0xd8c11e83fd0dc2 0x1424009803d06f2))) (q (q (w 0x1be3de84f280b3 0xff4259837f04ed 0x12f2038c50907ee 0x9ac1c280c587e2) (w 0x141c248807104e2 0x1242038c059007a 0x40e02c8507093e 0x18943038101018d)) (q (w 0x16dc39486270c46 0x4dc0ac875e82ab 0xa3c0aa806103be 0x63400783c70a12) (w 0x6660db84cc8307 0x6640c1843f0aa1 0x14240c683f1018a 0x4c418d84828307)))) (q (q (q (w 0xca40fd808b03a6 0x1fc02f820b0112 0x142437a85b500ce 0x17e185800f078e) (w 0x2020aac3c702a9 0x1a5432b85b30542 0xccc03c832f0afa 0x59c0a581d9024a)) (q (w 0x5540308131026e 0x5430880850066 0x17e00783c700be 0x1e42a3845b0989) (w 0x16c420985b70c82 0x184404281370066 0x69c0e881d3002a 0x66417f8083063a))) (q (q (w 0x12cc02f8065099a 0x60c1fb83ff0806 0x5c4170838505c6 0x40c324859b0eaa) (w 0x2441380ab015e 0x12640388813000e 0x4c01e80590922 0x3c1e385090a0e)) (w 0x138936 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,34458333727990773306359822),(1,216055242899462),(7,1990877),(8,129),(9,133605831205044),(10,123160269013145),(11,102816619585687),(12,101167351849095),(14,1288059733152104473),(15,8781492447333552603182),(16,1085491767225467048),(23,123160269086767),(38,9224444023324234498252),(41,124256559382697),(42,8265132239754171080737),(43,131956428898385),(49,563008779441119246),(52,82209907429036952849022983),(55,1139548161054572717),(58,1974329),(64,86447051359340069157986336),(68,6789090952341408063631),(71,9335137998013873062076),(72,4169432588352093552672),(74,75566756128543770521739444),(77,9335056924972766609581),(79,62870636662092568835793031),(81,138554170097787),(84,1094502268035072179),(88,122059079606410),(94,64383048328715367900954771),(98,13356171431),(99,4612208498113751253018),(102,465519862336850895076083253388),(106,14462490561363849658374),(107,100617461899411),(109,828762948495417479),(113,8264934056631018258465),(114,10552546500047721127983),(118,128108340068502),(123,56826413324833400558870668),(137,10470252679),(138,66497856892333821424468114),(139,35665377961693285567348750),(142,1134986277444886544),(143,14966775855),(144,9224457507731615899821),(145,1053928081221484558),(147,842269349062525062),(149,138554573062273),(150,1089994819781763229),(160,8781713125364493721681),(166,10470228001),(167,10470162465),(168,842258351462817825),(169,9663946777),(171,576514084791599121),(176,85222285721734),(178,309521886338996906153726451792),(180,1819518574713471015),(182,8929061901823307538601),(188,1053965470590263392),(189,72844680538322124993282214),(190,8781442908838773792903),(192,824256600089084042),(194,100617260753031),(197,133603213631623),(199,4206339566405123694624),(201,871585958838557119476109377568),(202,1058448728514699406),(203,1094477526070411414),(206,481935740817899546),(216,32038452888361113923944458),(226,1292601820116246626),(237,16175087782),(239,623988277582909994478114914452),(259,828762944333815825),(268,4722897970849741250574),(269,517287688863402470791942855866606904901664),(270,309521886228293917665212891168),(273,17833685210871661313736710),(274,1013424825862111377),(277,481929142741450766),(282,70730425021190375439810574),(287,1089987120515678387),(289,14020088508102268952636),(290,7545972485668694524207276902482002),(292,84122774159498),(307,11437499272096421175318),(310,4722915986899330138126),(313,102816686727334),(322,6752269527285920612497),(331,38690127764679864059576346),(332,9334894775043940892811),(333,1414189110826254383),(335,576529478961602577),(345,9298240005718076661856),(346,9335178535359059812520),(348,75566866831512464336035991),(349,8781213191168756293692),(361,138551150198940),(362,369335855334293518),(363,1135011021960126620),(364,8892339564756923187344),(365,123160135016604),(374,190773858353270),(378,130857051955366),(379,76171182126805100819505184),(381,4169450606599229636640),(384,1418684465659994141),(386,8929296112644034846889),(387,15705186507),(388,14027415690),(391,157232310435857),(392,12416549017),(393,183624683593798),(402,15101198496),(403,619026543677067189293726007451),(416,139104396083425),(417,123709286916241),(418,1094507216575504529),(420,139103321661585),(421,8302034691112594259982),(424,16174735513),(425,133606837428369),(427,138550948364315),(435,10469777441),(437,98967926169768),(439,134706416476306),(440,1504324326701326350),(441,16309428405),(442,133606837854381),(443,9003002017000365203609),(446,9003002016999626956948),(453,1837521980254421017),(454,127555564011672),(459,4501419930232973115406),(466,576514083986317326),(469,1837537373954220104),(471,1004405533187612826),(472,138554707419347),(473,139103322218696),(474,4612194984015327363098),(475,1504264402646474766),(480,66496823744058005491163275),(481,183623811121199),(482,1135039612953428137),(486,3947963552182848315406),(490,1126034063570387094),(491,38690127764710654143512626),(494,72544182757557984500596750),(503,360328654267564049),(508,138004884054185),(509,1504298494219067472),(514,12323713192782568095758),(515,132505111232681),(518,157233317101590),(523,4612217505313005994043),(524,38690127764705705200271402),(525,133606837510325),(530,16912228445),(534,133606837854417),(535,562995037089275929),(536,12766281934768450797660),(538,1004405532851937419),(541,133056477577287),(544,15570755737),(545,76171182140358783877128334),(547,9335147007963584495793),(548,9298253520365921108113),(552,1139544309005394091),(560,139104530219218),(562,8892380107049778143402),(563,623992508823026418805413109792),(566,66497856833787026402918545),(567,576525630738096170),(570,4612222010010534109213),(572,940939013525417482116043071517),(573,139104395862161),(574,133606435258534),(576,576519582685822993),(577,1053965468576251918),(582,4612194984012374220814),(590,15032655897),(594,15704932475),(607,157233317150746),(608,1103515514604077254),(609,157234122375182),(612,1071980968410489001),(613,128655343706227),(616,9298244509317838848174),(617,76473192009125538680750227),(625,1126032410544562349),(628,96768768483463),(629,8892402627796627038377),(631,1585329197751664672),(632,134706416558269),(637,1585335795895246880),(638,127558516859049),(639,9335178533160976089269),(640,109412398897132852944322602),(641,233105056022646),(646,67705159042650404190380064),(647,1585337444088782880),(648,8965964399368870273158),(649,213856219643910),(651,213308745809960),(652,222652312666118),(653,224851335921670),(654,199018786078762),(655,3449143),(656,3481969),(657,38690127764700207239528480),(658,3547451),(659,4612194984015327543356),(661,12323506033797919981582),(662,3383583),(666,3514655),(667,626470505813202230350223360140),(668,56825306493165181198278796),(670,1523835),(671,237503102533750),(672,4169401050506291494926),(673,9335110971467836547242),(674,8929061901822569136274),(675,1771099123350495248398),(676,3481903),(678,3547439),(682,3547447),(683,14898847767),(684,3416379),(685,32644945066126123295170586),(686,1053965468577234958),(689,15101214870),(690,38690127764677664767885334),(691,75566497648920365718945964),(692,3187015),(693,238048227098646),(694,14899421319),(695,224306009833544),(696,563014831117565984),(697,626470808118727856323151970474),(698,3023183),(700,3481935),(701,3514703),(703,9224444022772263690413),(705,1630371792169033826),(706,139104530342057),(708,3514715),(710,481935743032803387),(713,435805674616520401644369838214),(714,1657386792527921249),(715,1414199006430904349),(722,3383659),(723,3416427),(724,481939042373091370),(727,38690238436167345175486493),(728,15033663521),(731,138553498763357),(732,73448995856160252103032966),(733,1126033512673812693),(734,11437499272096421175334),(735,3449203),(736,16376111285),(737,62129587855377),(738,132506923548859),(740,1982587),(741,6494024117452704669832),(742,8892402627794412347534),(743,15101296721),(744,720662262310920328),(745,3416445),(746,481935741623205910),(747,1139548160987463861),(749,4722884429816101527578),(750,132503433552038),(751,27918286966),(752,230906032767094),(753,4612217505313005895728),(754,235304079278198),(755,190221686292539),(762,1017914132845117575),(763,66498483964537087903039633),(775,481935739811217422),(797,16242262139),(800,131951059410991),(802,4169401060402902859798),(803,227057742069878),(804,16912957563),(805,4722915986901545140250),(806,38690127764700207239594016),(807,38690127764700206971093024),(808,12359895052267089952816),(809,360328654267564046),(810,71334740879533037279838348),(811,3547423),(812,16174940336),(813,1058448728514674830),(814,16376111275),(815,157234122457102),(816,11142315338119512449038),(817,1094477525801844870),(819,134155989328025),(820,16174940333),(821,1139543212648366288),(822,127558516924591),(823,124252330573870),(824,4787193422950786419182440184782988),(825,103914385932346),(826,594283156400384740791489446027),(827,3514721),(828,15033630753),(829,2951812344557387202574),(830,3383643),(831,2892123),(832,10201341985),(833,788210208870621318),(834,100617260753046),(835,213310893555784),(836,5071191717198030884435351511081094),(837,16980533432),(838,1004406083547447435),(839,16980041909),(840,139104530219186),(841,133606502391978),(842,3383631),(843,139104395968699),(844,3416411),(846,16980533480),(847,2744607),(848,1085466478122492072),(849,15704998011),(850,127556637876399),(851,100617059385486),(854,122060086124691),(855,4722915986897518116878),(856,12282396844),(857,1094505567106678919),(859,130855911104678),(861,1548469),(862,1071952929722843179),(863,1139548159443116093),(865,1071960626908471438),(866,38689980141187678482087983),(867,132506990485670),(868,123155504037921),(870,13577366650333239574576),(871,190222693007386),(872,102261762416683),(873,1126030764565413963),(874,138554707345620),(876,12765984654305782218780),(877,563012083009732637),(878,13288988841),(883,15101296848),(884,576525630670864466),(885,1080987620526956701),(886,103916399558813),(887,4722915986897115463694),(888,157234122457110),(890,1067475718978773158),(891,139104530301148),(892,1558314197057093658),(893,1384601),(894,38690127764677114676428822),(895,16175169744),(896,38690127751168515153149978),(897,16376045747),(899,132502896591017),(900,130307229204685),(901,1071980968544755881),(902,1126033512673501365),(903,16309379294),(904,1999089),(905,190221686227003),(906,157232310468625),(907,1126034063570387125),(908,38689795678261537136836622),(909,360326455244308497),(910,16779190494),(911,134155654119634),(912,1071953480082743435),(913,76171219038350535755956428),(914,7416298266895443984529),(915,102814874558598),(916,1135039063197450299),(917,16309428437),(918,190223901089821),(919,508947441970790417),(920,15168036999),(921,4722915986897518149654),(922,1058448728514699409),(924,13577366650333239771233),(925,1094499516503900218),(926,133606636101707),(927,316949526648469115558536011802),(928,8781442908838840983698),(929,15101296800),(930,15772401851),(931,133606502392029),(932,139103053611165),(933,183623408468015),(934,133055806865606),(935,16175087817),(936,224851335962634),(937,14094090375),(938,15973761225),(939,15168037033),(941,1589837744845701146),(942,133606502392010),(944,122059079737497),(945,133606435012778),(947,14899396743),(948,75566792792319196128297106),(949,38689205310393581574504470),(952,133604757168309),(953,133055806841033),(954,16242163913),(955,1094477526137757862),(957,132505379938449),(958,14899667079),(959,137455128633566),(960,138554707345629),(961,138554707419357),(962,1139543761733009629),(963,1049460771317538966),(964,14899667097),(965,1071980969417171119),(966,139103791669429),(967,100954604105709179537801230),(968,75566792796825545340256426),(970,111229957072600615260790855),(971,9224214311701665120426),(972,101167352119471),(973,623994324130717185555184304282),(974,8892402630547218383028),(976,1139539913106366621),(977,101717107966124),(978,16174735529),(979,1499305),(980,28723593334),(982,1085498366308491409),(983,16308936857),(984,139100905865373),(986,16980467934),(987,1085498367919128657),(988,16308953269),(989,235852425560090),(993,53199119357155448965939336),(994,16913350779),(995,16309379273),(998,139104530317534),(999,12685082805),(1001,137455128527023),(1002,130304208887976),(1003,3948017595378846400537),(1006,2974031),(1010,5111786262684194531511312586350762),(1012,1071980967940710535),(1013,6973711533054597242934),(1016,224854087524358),(1017,123709890822301),(1020,8892380107049778143374),(1023,1135035756072149085),(1025,8117414157133615882380),(1026,133605830910133),(1027,96768768688297),(1028,1126003273486385299),(1031,1558374122118594586),(1032,98416425255046),(1034,101167352111254),(1040,130857051480199),(1044,13577380161131920097297),(1045,15033565217),(1047,8265078190510791786529),(1048,1504264404458881038),(1050,56826413423925238221193362),(1052,75566645222872955261149357),(1055,76171219038350535755694252),(1058,1126002723596443818),(1059,1071958427885191337),(1061,71937986182618902122774670),(1062,183625623142470),(1063,183625623142414),(1064,70728802072555694746058768),(1065,133056477839526),(1066,157234122579990),(1067,139104530301116),(1068,56826413423925238221193367),(1072,1071953480082710663),(1074,1585329197751697440),(1075,8781704123665549222057),(1078,16175169712),(1079,16174784685),(1082,1085491220154384596),(1085,16980517033),(1087,12766281934764289785882),(1089,9335178535359059763357),(1090,13355929156955920621615),(1092,1909594969401598011),(1093,1139548160517439581),(1098,138554169589835),(1100,1071953480082833547),(1102,1099011915513610422),(1104,75564800543955386132258950),(1105,16779034799),(1106,6789217058629136621704),(1108,1134986279256858705),(1109,71939831077705953421156518),(1111,1974456),(1113,101167352135855),(1117,1008885488952279121),(1118,16106922065),(1122,137454725873839),(1123,85221816000646),(1124,101167352135833),(1125,1094478076094898346),(1126,100615448576138),(1128,842273747646120104),(1129,1135041812513841332),(1131,1058449279075877039),(1132,1841985993033531402),(1137,13577366650333239312401),(1139,127555094233223),(1143,75566645218364407764328587),(1146,623997346519066714172261015722),(1147,1507497),(1151,1139513522210095258),(1152,1098978376717500568),(1153,9224218816400804126867),(1156,1085491767225417775),(1159,1288061932712206361),(1160,10268893322),(1161,101716973510795),(1165,1067475719515660461),(1169,213858971246598),(1170,76171219038350535755694251),(1171,1013431972687749265),(1172,1071953480082833423),(1174,213858702778378),(1175,4612122911575667638294),(1179,16174620825),(1180,139104530170044),(1183,950361788171845811),(1188,103916131229862),(1189,157234122580000),(1190,190230343270459),(1192,1013431976714248337),(1194,8228094636420488208523),(1198,1071953479478657070),(1201,128105319366710),(1202,131951059804241),(1208,8781492448434943303822),(1209,157233317150742),(1211,16376045721),(1215,16376037548),(1216,139104529842348)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2562350,get4 s2562350 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2562350 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x163c27381930c6d 0x4ac297852d0ba6 0xf617e86548067 0xb5202cc0430231) (w 0x17e313863d0606 0x1882030c5090b99 0xaca032c6330a1a 0xcc2e9858f0436)) (q (w 0x1fa019c52f0a5a 0x11ba038c0070012 0x20e09586330566 0x2ae31f88950f1d) (w 0x2be0a581350b61 0x194a081c4d504d9 0x14d40a241258676 0x17c445d83ee82ab))) (q (q (w 0x60e31983030c6a 0xf420c9c3ef0239 0x64e18181930eb6 0x55a0ccc0111056) (w 0x440cc88510ffe 0x20ac0c189650f8a 0x4841f281710416 0x5c41e385091072)) (q (w 0x3c0098489056a 0x48628382b101fa 0xf420ccc3e50025 0x14b444a858f0746) (w 0xf720d2c1450ca6 0x69419d863f0746 0x1a041e3812b00f2 0x18d40e280e4834b)))) (q (q (q (w 0x6d631b86170c66 0x66438883c7034a 0x3f409080150c22 0x8dc1ef83c70562) (w 0x3c0098489056a 0xe8c05541218a0e 0x20403c80ab90ca 0x17942c785790a6a)) (q (w 0x4ac3e286470a06 0x19dc05580808257 0x20603c85350af6 0x191444a85010ffd) (w 0x141c1ea80c90a82 0x147431c40ab80f2 0x4ac04085ab0156 0x21b40da8681078e))) (q (q (w 0x75c1b580150c22 0x4840d381bb0366 0x123c0b883df078e 0x4c24482b5046e) (w 0x12d2040c507001e 0x240400a81fb07da 0xb5c14e82370a12 0x141c0078489056a)) (q (w 0xf1c0b88081058a 0xcc25f40818026 0x151a055c0110f8a 0xdac2c980790c82) (w 0xab404281a703aa 0x126405582b70d1a 0x184414781630972 0x66407e8507002a))))) (q (q (q (q (w 0xf1c007809b0b6e 0x5c404083af0226 0x126401981448157 0x1b0c1b18067092a) (w 0x23bc156800b056e 0x142428380ab0366 0x440cc87c501fa 0xf1c007809b0b6e)) (q (w 0x5c404083af0226 0x138c00a838c8067 0x1472055c5070806 0x14bc3ff81138b4e) (w 0x32419981430ed6 0x128417083850652 0xe3425c8409090e 0xa3c00883df001e))) (q (q (w 0x6cc0eb81d5002a 0xc2c15682e9034e 0xcc21a82c50e4e 0x3f41e385070156) (w 0x5c4040809b075e 0xce0098199001e 0x20ac00a807d12e1 0xebc28481510d02)) (q (w 0x5c404083c70066 0x160c33486348067 0x14bc11a85a70666 0x5430880e500f2) (w 0x16dc1da40ab8c66 0xab431a82b7058a 0x141c05581b309c6 0x4c1d780fd07be)))) (q (q (q (w 0x185c007809b0c6e 0x52055c3c70c66 0xb142fe82ad0366 0xcc05585b1093a) (w 0x2040b883c70a0e 0x67431940338332 0xccc33482f68157 0x14b42c783d110ca)) (q (w 0x16dc0558079028a 0x1c9c2d883270c22 0x141c01980110316 0x26c1d780fd078e) (w 0x66400781710102 0x17cc3eb85ec8067 0x188a040c5eb0bd2 0x2040ab8481021a))) (q (q (w 0x22a41ab83ee8103 0x1ffc1d1811d0606 0x44c29740818102 0x1884319894b035e) (w 0x24e40f086f68137 0x39600781710157 0x44e310810d0305 0x187c315810d0325)) (q (w 0x47641586a30022 0x82c415811312ca 0x50408e4121841a 0x1943db8112823b) (w 0x5642364065823a 0x1b3c18186d901fa 0x163c33e862b0e5a 0x44e00883a307a2)))))) (q (q (q (q (q (w 0x200c09a87210015 0x10c208ec15900b6 0xf442c7867d0226 0x11ac45e41138022) (w 0x19431481130666 0x13a408e85b70242 0x472089c12100ca 0x47641585b109d2)) (q (w 0x1a0c1b180d90709 0x44c37a818907e6 0x14240078121023a 0x12f2095c3c7002a) (w 0x120c09b813501e2 0x19c09580710e82 0x78c37a81fd07da 0x142408e81130faa))) (q (q (w 0x540728121001e 0xf1c00981710066 0x3ac3a081de81e3 0x121c1c280d901de) (w 0x3c28484bd096a 0xf1c00a80330026 0xb4c0fd83ed07e6 0x39409080f103a6)) (q (w 0xcc00981710a12 0x4c1f283c7002a 0x5c41f2812081cb 0x120c3a080cc81d7) (w 0x78c0fe806700e2 0xf9403281e10faa 0x1b240b8850901d6 0x20404d406582ce)))) (q (q (q (w 0xf94364801107be 0xcc00980650c22 0xe12032c3c701ca 0xe12040c363014e) (w 0x120c0408137015a 0xfcc0f181e1001e 0x7f434183630dea 0xf9427485090faa)) (q (w 0x19400981710416 0x22c4014081878e 0x1fe444c81d30016 0x11ac02d83ed08ca) (w 0x82c274855d08d2 0xd5c44a81248117 0x163c2d28582819b 0x18ac075c3a310ca))) (q (q (w 0x18b431480ef819a 0xf1c28480810116 0x39401983df001e 0x4c032817107ca) (w 0x22e07586228103 0x18542fd80cf125d 0x16b2075c33b0116 0x180c28e80cf0ad6)) (q (w 0x3c630e86270c7a 0x18e406783a30ba9 0x3ac312861b0c02 0x69c030862901e2) (w 0x19c0ff81fd07da 0xf7c1e385090102 0x82c1f2803301ca 0x186009806502e2))))) (q (q (q (q (w 0x2061ef83e50135 0x1e407783530c59 0x19e404083df07ca 0x5c403280610c22) (w 0x39433c80330026 0x5c400780ab078e 0x19600780aa80c3 0x61c09089290c1d)) (q (w 0x47c3158611021a 0x2061e383a30a12 0xa7c31283450bd9 0x142404086230116) (w 0x2061f2801107be 0x21b403380cd0c7d 0x246c0c3812103fe 0x11c404084670c22))) (q (q (w 0xf9413083c70a12 0x19431483c70cf2 0x1d4c0054065878e 0x8e427981211132) (w 0x61c3428489091e 0x142428383e51236 0x37c1e38015001e 0x5c4019806100ca)) (q (w 0x14240be40338026 0x1b40814061841e 0x19600885ef0c3e 0x184a040c7a70065) (w 0x1502045c619031e 0x18b42fd80cf0606 0x22c3158079019b 0x6641ef84710136)))) (q (q (q (w 0xf1c33c80810026 0x26e43388f68117 0xcc284808b0c22 0x26c00a408b8332) (w 0xcc1e385090116 0x19e4091408b8332 0x212c03383c7051a 0x22c284817f11ee)) (q (w 0x19ca04dc0330332 0xadc315862d0576 0x1424148809b0a22 0x5fc20588e70116) (w 0xcc204dc1990066 0x18cc181851d0fba 0x212c0d380670136 0x1b7447b82e3108e))) (q (q (w 0xf7c1e3850902fe 0x22c00981990066 0x1854066862a8027 0x5431486790332) (w 0x1e41e380810026 0x22ba009c0130c22 0x4a040c3c50336 0x4c04080330b0a)) (q (w 0x175a009c0330332 0xce009800f0a0e 0x4a040c3c70c51 0x22e00984a312ee) (w 0x1c5a04dc0d90171 0x1824318842f06b2 0xcc25186150bf6 0xce00985070116))))))) (q (q (q (q (q (q (w 0x15240f881730d65 0x19e403c81450a66 0x6fc00580150c22 0xab407e810f034e) (w 0x1924160868d055e 0x4c1e385090a0e 0x220a05cc4a50066 0x8cc05c40cd894e)) (q (w 0x4c01980cd0c92 0x1c0a05cc507001e 0x3ae00980e584a6 0x3be01d8059026d) (w 0x18aa081c1150265 0x16a403c8611037e 0x20141ef81a7072e 0xab4212877106b2))) (q (q (w 0x3ac16082af01fa 0x141c00780cd0172 0x44e00980810066 0x179c1ca83030e75) (w 0x4761b98624822b 0x258c14580cf0c01 0x1bc425c84b506e6 0x195c2c78865023a)) (q (w 0xd6408a858b0cfa 0x2e40758493092a 0x44c00980810a0e 0x3c205cc0130946) (w 0xa2c1f686110d7a 0x12e425a806700f2 0xf7c1f2835900be 0xe8c2518493092a)))) (q (q (q (w 0x20428481130172 0x3c0098033019a 0x19e2019c0eb0a0e 0xce1e380330116) (w 0x4e01987b90025 0x117a019c2110d41 0x36c005405f8676 0x2272045c28101ae)) (q (w 0x172205cc4a30e1a 0x70433a40cd8026 0xf4c19b83aa81af 0x2ec07b40db879e) (w 0x1f401487c281d7 0x37c144878681e3 0x17ac2e1861881ef 0x1b3a089c61b0c0a))) (q (q (w 0x95c079411585da 0x11c194411d81f2 0x1bc1b783828243 0x75c15680171012) (w 0x136c1e382c709f2 0x5c1e38784802f 0x5c22888ca802f 0x19044714017858e)) (q (w 0x1962091c62d0bde 0x2602092c86d0642 0x2ac49c868b04aa 0x23e047866a8257) (w 0x9dc13c81a311a1 0x5060ae89268267 0x1be27b806f059d 0xf1c0abc22507b5))))) (q (q (q (q (w 0x53c0a5815682bb 0x53a0abc5b1078e 0x16c40a580df02ba 0x2d41c1415d829a) (w 0x5f63f2841c82c7 0xb8417984c10e9d 0x1f1c22780130e46 0x1cac388869d05c2)) (q (w 0x1dfa092c403024a 0x121438e417f89ba 0x5fc0b8820d09a2 0x1c441b9869d0336) (w 0x4c0928403115e 0x5fe258862f04c2 0x12841c182b90971 0x12f20c1c01306be))) (q (q (w 0x1e2a0c5c40f09d6 0x10ec197418f88ae 0x20a20c9c06703ee 0x8c03441998aea) (w 0x1a608a86328047 0x11540be88f511ad 0x15ba08ac4e1037e 0x1934327839f066e)) (q (w 0x179433b850f0716 0x676008873282fb 0x24920d2c4e10f21 0x4428141b58806) (w 0x1e5a0e2c84d0af2 0x21140b841c983b2 0x5ec383820d1166 0x5ee22b818703f6)))) (q (q (q (w 0x7ec45981c90559 0x19420e4c457030e 0xcfc429832d07fe 0x1a2417f85ef0036) (w 0x23440ec857f0416 0x196c03380110336 0x115c11b81fb0406 0x13840bd862d030e)) (q (w 0x7240c38273037e 0x5820bdc1bf09c2 0xdfc3e940438086 0x15fc10f84630d4a) (w 0x61c0fd86850842 0x1ec22b88b3108e 0x59a0b0c6a7008e 0x95c09780ef025a))) (q (q (w 0x22cc0c382811292 0x64a01dc03b00f6 0x18b419f882907fe 0x182401d8171041a) (w 0x174c290857908f2 0x14bc29985590d32 0x1364318810d0292 0x1d8c31781610a0e)) (q (w 0x2c03d80470bde 0x3240bd861f0022 0x80c03388b3108e 0x10c22b818703f6) (w 0x1a1407086850d4e 0xec0e081808077 0x16e201dc185030e 0x1e640fd87e90346)))))) (q (q (q (q (q (w 0x1a4a021c457030e 0x67c1b5817103ba 0x11f41f2822f0086 0x35a021c03b030e) (w 0x151400c88110bba 0x61c0b8822d049a 0x5ec021803b08ae 0x82c03882408033)) (q (w 0xec353801902de 0x660bd804302da 0xdac11688cd0a89 0x61c0b680190382) (w 0x66021803b02f6 0x7ec12681b70f45 0x61c01d80190f32 0xcc200cc61108ae))) (q (q (w 0xb8c00c862b0606 0x18c201dc611031e 0x13d431485b30e72 0xec28383c70d2a) (w 0x2dc25983830cde 0x71c005881103a6 0x11441087991156 0x61c130806703ea)) (q (w 0xf9c33683ff0c56 0xee30884570032 0xec0ff80e506d5 0xf9c22b8187060a) (w 0x218201dc6110032 0x234409988a10992 0x6cc153829d054a 0x19b422b81870076)))) (q (q (q (w 0xee308801907ce 0xa0c1b588990301 0xec459870b030e 0x184422b801907ce) (w 0x17bc0cc83b68077 0x384005807b0087 0xffc00882610cde 0x17d40c782e30cda)) (q (w 0x1a9c033801907ce 0x61c01d81fb0406 0x18b206bc61108ae 0x5c4019820b0086) (w 0x35c40a8685049a 0x7ec02980670406 0xffc171803b0d4e 0x441f3866d031e))) (q (q (w 0x643088457030e 0x1e6411780328077 0x1adc16c40339166 0x5c4334820d06ea) (w 0x61c019841b050e 0xce01d861108ae 0x1a14352848f01d9 0x2c43087e90036)) (q (w 0x184422b81871132 0x1a54427401b8076 0x441ff88290b66 0x10e2f7862d067e) (w 0x16cc36684470c61 0x1a9417183b70d2a 0x66c10f81d90086 0xec00c862b0406))))) (q (q (q (q (w 0xcc316833f0c22 0x6e038801b0bde 0xfec2be86570985 0x324019862d067e) (w 0x187c3cc81f5102a 0x61c01d801b0eee 0x111a021c6110bde 0x1cf438c40d783b2)) (q (w 0x4406b86310852 0x5c4316862b08ae 0x1e64103822f0086 0x18b419f801b1166) (w 0xec00c86110066 0x2a4459401b8bde 0x87c264819f0336 0x7fc35381d10076))) (q (q (w 0x184422b81870036 0x84420d81708067 0x1a9c0ff81d10066 0x184422b81870036) (w 0x6e2f7806d0076 0x5c411782831165 0xec308820b041e 0x8e40c040338036)) (q (w 0xcc44c84e90016 0x61c22b803b0036 0xdc4187401b8c22 0xe84343403380da) (w 0x60c170403b873e 0x2a600987cc8087 0x18ba06bc4710f05 0x33c2fd40e189be)))) (q (q (q (w 0x3be3e6862e81db 0x2e2096c2230529 0x1d1c31740b987ca 0x58600786f68267) (w 0x17920b3c4570c21 0x57430a415582aa 0x18c415e80ff0bb6 0x16c40a6814f0692)) (q (w 0x25420b6c0110c12 0x18bc0bdc3c7001e 0x5340a7816d0307 0x5ec0a7416d8b62) (w 0x5c20bdc5b1029a 0x6a0c2c66906e6 0x1e40aa402f805e 0x83c0b841558022))) (q (q (w 0x5b430f41878416 0x89c0f486fc82db 0x63e00887010962 0x18ba05cc4dd0171) (w 0x137431741938946 0x68e1f2862e8333 0x18ba0dbc471095d 0x11c41f341c78cc6)) (q (w 0x72e23883648393 0x18ba0e8c4d70c5d 0xd7c31741d5893e 0x77e1b1862e83af) (w 0x11620f1c01108b9 0x441e841e98022 0x7de250862e83eb 0x1b520ffc0110d5d)))))))) (q (q (q (q (q (q (q (w 0x442b2420788e2 0x82e238874c8413 0x191a10dc72b0c5d 0x442d742218022) (w 0x896008853e8447 0x1ba2114c0110bc1 0x16ec317422d8022 0x8ce3e3862e845f)) (q (w 0x18ba11ac70f0c5d 0x11c43ba42378eba 0x8ee23887728473 0x1e0211ec0110c9d) (w 0x11c4278424188e2 0x9460088828849b 0x148a129c6910c5d 0x215c31742578022))) (q (q (w 0x9ae008829684c7 0x18ba136c0110d89 0x441d242718ec6 0x9d600885da84e7) (w 0x192a007c00f0c5d 0x11c41d842778022 0x9f6230862e84f3 0x234a13fc69d0c5d)) (q (w 0x11c42b9428188e2 0xa3e0088700850f 0x106210cc0110431 0x4423742918022) (w 0xa8600886ee852f 0x18ba152c4490c5d 0x65c31742a786ea 0xab62388768832f)))) (q (q (q (w 0x18ea158c4710b91 0x441eb42b388e2 0xae6238836e856b 0xa7a055c0ab0c5d) (w 0x2604317429f8022 0xaf6008873e8577 0x36a009c0130c5d 0x4402f40db8022)) (q (w 0x1a6008806880bf 0x5f20d2c4710349 0x10b431740118022 0x4ae095862e82fb) (w 0x18ba11fc471047d 0x10c3174125824a 0x2a6054862e8087 0x18ba0b0c1610c5d))) (q (q (w 0x5ec3174185830a 0xb3e3d7862e82f7 0x18aa05cc0b90c5d 0x1ea214dc61f0536) (w 0x81a169c3a90f76 0x165a103c38306c2 0x2fc09b42d58602 0x76c0f981b4817f)) (q (w 0xa5c30c41378a0a 0x200c08c8134836b 0xb5e11382088233 0x502168c1d905a1) (w 0x1a540194141878e 0x86c43a42d98a5a 0x2aa174c3c7001e 0x83401042ed801e))))) (q (q (q (q (w 0x724177c16b10da 0x98c13087a105ef 0xc2217ec2cd087a 0x1b1c2bf818d000a) (w 0x1d2410684ed0392 0x113c436871105de 0x98c0b582610cd2 0x1617e82cd087a)) (q (w 0x9840e884d905ed 0xd1c16d416b887a 0x21bc0e4808f09f2 0x10f417784030dfe) (w 0xbb40b5800504c2 0x23e2c781f4800b 0x52c3a4802d0ba1 0x2820b5c6791056))) (q (q (w 0x16c20c6c21500b6 0x924079416b82d6 0x162094c12900a2 0x47409780dd0e4e) (w 0x85c0b882cb0182 0x634094882f0a6e 0x1dec0a58679005a 0xeec0b582e11056)) (q (w 0xa82094c5b10772 0x7ba0b5c4b1031e 0x24b428b8175040a 0x73c0f6418d827e) (w 0x63e1498247057e 0x6a41f0816908fd 0x15840c7829504da 0x4140bb85190b3a)))) (q (q (q (w 0x8241348109027a 0x15542a6822702d6 0x8a42df82250a4a 0x11fa082c4cf0962) (w 0x6342ce824b07c2 0xa3c0d481ad0a32 0x34409d82bd04ea 0x15342df810501a6)) (q (w 0x133c25882250452 0x19fc0fa4105844e 0x4f612c81708277 0x84410688af0e22) (w 0x18a4139860882d3 0x54e0a985fa82d7 0x106020804b0261 0x18420acc1590781))) (q (q (w 0x1042d8418d8402 0x1534112418f8296 0x6b615882d68353 0x25622681990129) (w 0x73e07080131145 0x8d20f6c4b10025 0xfc29c41ef8026 0xbc30a403f8092)) (q (w 0x42c0a241ed83da 0x32c46c410b80e6 0x7fc08387508197 0x4408580cb0286) (w 0x18a42fd86790023 0x7220a1c2250cae 0x4aa100c0e109c2 0x1a3c3584205801e)))))) (q (q (q (q (q (w 0x1e240a14209886e 0x10cc11c82e10dd6 0x50e00c811f0872 0x10e0cc82330085) (w 0x14f40a1816d02a9 0x187c08684390086 0x50e00c811f0e8a 0x5b41d48475072d)) (q (w 0x55630f810d0c12 0x19e41d188bd0439 0x55437586290f12 0x109c0a1823905c2) (w 0x18b429e82090c62 0x47c3a280430866 0x5c421c801900f2 0x22f40b240438f4e))) (q (q (w 0xffc24c87090c52 0x12f425c862d0896 0x8243188427115e 0x6408f87450a7a) (w 0x10e021828302de 0x71205ec3610179 0xf2c01d811f85d6 0x17440d080f48287)) (q (w 0x6920aac0bb02b6 0x1c20adc2c50376 0x1e6a038c1950e6a 0x114c13881a30096) (w 0x6a4330404b8386 0x686308863902cb 0x55401882f90649 0xf1c49340318ba2)))) (q (q (q (w 0x6a603c82a082ab 0x56a04dc1df0135 0xa0c25e415b82de 0x187c13a86148377) (w 0x23e296808e83bf 0x108a104c0c9028d 0x1842108c41f0a0a 0x1b443154215881a)) (q (w 0x8ce109862c843b 0x3ea03ec07d0d05 0x4c3564235851a 0x4fc19742498d02) (w 0x18542bc851f04ce 0x7b401788890452 0x3d4171827b0d5a 0x92406c8361070a))) (q (q (w 0x30c1e4814b0c3e 0x131c19d83670d02 0x144005413f8c62 0x1a040a5809d013e) (w 0xf24415807d06ce 0x27e21482fa80fb 0x197a124c429052d 0x1852047c3a3011e)) (q (w 0x5a430841818302 0x92e0b9826482d3 0x3343d485350021 0x96610b84068023) (w 0x461e381ed0021 0x187a017c3c7005d 0x144c01d4265821a 0xcac196800d05d6))))) (q (q (q (q (w 0x3608581070726 0x15ec29a823d04ae 0x912083c0cd0f52 0xbac195839107c2) (w 0x171c2b8803b0286 0x1cc28d85130b3e 0x6740a280d301a2 0x15ec29a8013020e)) (q (w 0xda411485bf0f52 0xee066823d04ae 0x69c0df84270369 0x141c3f5828709f2) (w 0xc06a4107873a 0x9ac35f82b48007 0x184c00180a506ba 0x6740a28077020e))) (q (q (w 0x15c4085800d0c3a 0x17ec00a85070076 0xf1c0098011005e 0x1ea42bd8535047a) (w 0xe0668257073a 0xc006c4b10c29 0x17ba001c013005e 0xc19e80150426)) (q (w 0x19641e380110bf6 0xcec31680030666 0xe1e386290006 0xaba008c0290239) (w 0x1c283823102a2 0xa601585d0800f 0x1c0b885b11056 0xc0a585071206)))) (q (q (q (w 0x1e1e380150102 0x61c03080f102e1 0x52c2d8882b0016 0x374008402f802a) (w 0x52c017882b0016 0x1e00383c70006 0xc00389550b61 0x2532003c3c7002a)) (q (w 0x2401f81030da6 0x1c4c44586308023 0xa3c0d386d30df2 0x109c008808b0c2a) (w 0x1ea42d9858903c6 0xcec08681ed0442 0x84c0c3862d0182 0x4c28485070406))) (q (q (w 0x20ac2d8814b019a 0x2041e380150c3e 0x3d2008c003000e 0x16c4060814b0516) (w 0xee00183c71222 0x52c02d802902e1 0xec017882b0b62 0x18b2014c3c70006)) (q (w 0x4c1de813f01ae 0x364079802d0e92 0xa408c882b0176 0xec017814b000e) (w 0xf1c00180810b62 0x7e41478180807f 0xc7c0f2809d034e 0xac0b8803f0646))))))) (q (q (q (q (q (q (w 0x46407980fd0166 0x36405d80290a72 0x334009803b005e 0x187c41585b10296) (w 0xc00383c7002a 0x30c17040078022 0x4bc057831f005a 0x1ec390807d01c6)) (q (w 0x44003800900a2 0x52c28485b11056 0xf1c00a80810006 0x142432e81fc800f) (w 0x1ec0098007049a 0xf1c00a80031056 0x442e081868023 0x93400a80031056))) (q (q (w 0x461e38013000e 0x4c401580c102e1 0x1ec0a5872101c6 0xa62d8882b00a2) (w 0xa401dc6bb030d 0x1424415807b0d86 0x1c1e380150006 0xec00a40118022)) (q (w 0xc1e380071056 0xee3e780068053 0xbc06c80bb01e9 0x16c4008814b0076) (w 0x92a008c003078e 0x89411381fb0aaa 0x5c4258861f03a6 0xa2414686150dda)))) (q (q (q (w 0xa4008827b04aa 0x142400a80070b62 0xc06683c70026 0xe1e380030cf2) (w 0x1882003c4b10351 0x46319817902ca 0x4e0a6892702a5 0xc2b6814b0006)) (q (w 0x3740018766802b 0xb4200ac0150cf2 0x1440ac81350182 0x3c11d87f28053) (w 0x1a7c1e1402f87b2 0x5b40a581548077 0x53c0a5802e807f 0x4aa01fc03f0006))) (q (q (w 0x75c1c040618962 0xc3b0407b8006 0x24c48988a480fb 0x58c0984081830e) (w 0x1c9404682e1063e 0x3640a580030ba2 0x20ac2d886790176 0x644134408b807e)) (q (w 0x71412385550362 0x12c40d681cd044a 0x77c1138007051e 0xe0c06480df0c2a) (w 0x1e13280030396 0x16341d181610c61 0xc8400382370c56 0xb8c17982e1062e))))) (q (q (q (q (w 0x18a430f86790666 0xfc045800b006a 0x149c315408d802a 0x40c19082b7046e) (w 0xb407482e10082 0x18440338081012e 0x162c32b88550292 0x18431883a30bce)) (q (w 0x994314861f0296 0x2c028877b0c5a 0x20ac2d880150116 0xfc33c807d0c2a) (w 0xd641c380c9001e 0x10604680030702 0x68c0e082ff0a85 0x203c1cd86110c62))) (q (q (w 0x9dc2c480790746 0x18a402087a90542 0x54045800b04ca 0xd641c380c9007e) (w 0x82c04680030702 0x77a020c003011a 0x179c1ac838301be 0x1f630f86790006)) (q (w 0x1ec4015821701c5 0x16403e83a30c62 0x52c0818131056e 0x14413286290cf2) (w 0x20ac2d880150016 0x20409480d68103 0x12c41a886148103 0x1ab404086990bbe)))) (q (q (q (w 0x16c433c80c30006 0x75c0fb83768103 0xb7c1a78081001e 0x19e42d8804105ba) (w 0x2d42fb403f807e 0x2ec356838305c2 0xa2020c00301b2 0x144050809900b2)) (q (w 0x8441f582068053 0x1854258822d0c56 0x74c04e80850d0a 0x4bc12a817105a2) (w 0xac1ac80b5016e 0x17441c1838701ea 0xfc00a814b0006 0x3c05d80d90012))) (q (q (w 0xb8402e83230632 0xe7400186ad0e92 0x3640a587250082 0xc441540418176) (w 0x36400a814b0082 0xc92018c0d902ae 0x842020c03f0296 0xe0417f842707d6)) (q (w 0xd64315839903d2 0x105c0d385890b66 0xa3c3d4822104ee 0xffc07b86150962) (w 0x35c31688bd0482 0x1d24318862904ca 0xc1ce800f0472 0x206020861f0b62)))))) (q (q (q (q (q (w 0xb8c09c80c3000d 0xd6403e8381056e 0xc3d482770b12 0x14401a861f0296) (w 0x16c400a80310016 0x22f413280811056 0x1e22003c0410c52 0x61c30840358006)) (q (w 0x1640608105013a 0x1c05781390746 0x18a413281df056e 0x46c30f803f0296) (w 0x54018800b00a2 0x104040882b0b62 0x18b401a86150962 0x24dc09e88ae800f))) (q (q (w 0xfc00387110cd2 0x1ee1be807a800f 0x156c03ec2130c21 0xb8419484270886) (w 0x96c12a80f500f6 0x18ac3d881710606 0x9c4015802d03b2 0x12415b8099013a)) (q (w 0x63c08180fd00b2 0x187c01f814b0262 0x54018800b00a2 0x204020882b0b62) (w 0xcec1e64049800e 0x85c31581a10022 0x1843d8861104e2 0x61c0338047008a)))) (q (q (q (w 0x28404c80290406 0x52c06f80e90c2a 0x2c028861f007e 0x20441580150062) (w 0x16c402480c1000e 0x66c07c40078082 0x272008c02b0142 0x5c416881e10242)) (q (w 0xb9c17080110f62 0xfc0a58007070e 0xc400580510006 0x304040882b002a) (w 0x1042d880490186 0xb840ee8670800f 0x274015802d02e2 0x1c05780590132))) (q (q (w 0x20402480c10186 0x16c4415800b00a2 0xfc00a814b0082 0xc9433c40078062) (w 0x14f40a5803f000e 0x460078134800f 0x1c0a5811100a2 0x43c05d809a8053)) (q (w 0x1c00a800b038e 0x12a016c5b10cf2 0x9c402380990ef6 0xb1416081710056) (w 0x19e40a580290592 0xb40e1882b00a2 0x152014c0070b62 0x19e401480c3001e))))) (q (q (q (q (w 0xa62d8802d000e 0x67c17082e70079 0x30c0a580a10652 0xb040b8802b00aa) (w 0x44400780af058a 0x1c2d8802d00a2 0x18a2018c82b0cf2 0x213c2bb85d30486)) (q (w 0x18b422280310666 0xadc03380290c56 0x2bc1648631058a 0x144088804f001e) (w 0x16c4003882b005a 0x1dec10b80a08063 0x30c0b8802b0062 0x2bc02a82c50582))) (q (q (w 0x44433c814b001e 0x16c40168051000e 0xb0409740319056 0x1e433d403d8182) (w 0x26410183330606 0x18440b8802b0b96 0x69c0dc81bd008a 0x14401e80290c56)) (q (w 0x16c401681111056 0xfe0a580070cf2 0x10601583070131 0x1040b882c50021) (w 0xf401f8031008e 0xb408880510052 0x16c433c80070296 0x72c1c140119056)))) (q (q (q (w 0x4bc061883501be 0x3ac00581110372 0xc0b7805b058a 0x19e400380150296) (w 0xa6008882b0b62 0xf441a80df0509 0x25fa016c14b000e 0x4416f81b70052)) (q (w 0x6dc06180548063 0x16c41648679049a 0xac0a58234807f 0x12ea020c82b0cf2) (w 0x30c170828d0822 0xb24018803f0082 0x24008882b005a 0x16c4088803d02e2))) (q (q (w 0xa40a580070cf2 0x44001823a8013 0x232400685e2805b 0x2bc164829d0c62) (w 0x30c01682e1063e 0x66c19980fb0c5a 0x18ac04c8203042e 0x240e180450b96)) (q (w 0x44401e81710056 0x16c433c80070296 0x2601480111056 0xf40b8802b01e5) (w 0x2c08780d90176 0x1c00a814b0012 0xa441585b10cf2 0x5c411880bc8013))))))))) (q (q (q (q (q (q (q (w 0x2ec392802b05c2 0x2c2e8810f01b2 0xa4004805100ba 0x52c33c85b11056) (w 0x4a004c007002a 0x240a5800301ce 0x460a08008801b 0x55c06488a30429)) (q (w 0x14d4169862b09c2 0x1c00187a90202 0xd2415886090c62 0x5ec0ae86150962) (w 0x2400685fb0022 0xc01783da800f 0x52c0048007029e 0x6742ab8276800f))) (q (q (w 0x1dc3f840098006 0x461068610801b 0x1842009c1b30c21 0x86c3d64015832a) (w 0xcd41d681f48053 0xb61c580da8057 0xbe18a87950625 0x360ff800d0339)) (q (w 0x3406980d10a35 0x17ec0af85ee801b 0xc607f890f0e2a 0xf60d5842b0829) (w 0x1dea004c3a30011 0xfe33584b50952 0x5c4109878d0041 0x100c334865904b2)))) (q (q (q (w 0x1e74026402188f6 0x2e40d18199012a 0x113c0774041889e 0x62c0c240458006) (w 0x64c3334047889e 0x12e00187b48093 0x1fc40658077028d 0xc451404d8212)) (q (w 0x166432b8404809f 0x146001858f0d2a 0xc38882810705 0xe0c32b820880ab) (w 0xc19d832f0afa 0xfc0e4802080b3 0x10f40b840218806 0x16e001871e807f))) (q (q (w 0x88c1d4847705a9 0x51401c883080c3 0x24fc13e403980e6 0xc1c3407384a6) (w 0x1ee001838880ef 0x142a040c0030701 0xc1c140858006 0x236001820a8117)) (q (w 0x1c72049c0030471 0xc3be40958006 0x26600180b0812f 0x1d1204dc0030b89) (w 0xc3e9409d8006 0x29600186968143 0xca057c0030695 0xc16c40338006))))) (q (q (q (q (w 0xe00188c48163 0x1842059c1bf0c21 0x7ec30840b78312 0x2ee0de86108173) (w 0x184205ec20f0c21 0x201c30840c183e6 0x32e3a086108187 0x1342027c04f0c21)) (q (w 0x28430840cd83ce 0x3463ab86108143 0x134a069c7310c21 0x79c2b340d583ce) (w 0x36e27e861081b3 0x184206ec1cf0c21 0x454308405380a6 0x38e093861081bf))) (q (q (w 0x1842073c1370c21 0xc308407180e2 0x3a611986108007 0x182075c13b0d9d) (w 0xcfc019406188ea 0x22019c1410bde 0x3242b140ef84ca 0x16e1b6805a81e3)) (q (w 0x14f431480ef0c61 0x3be003804b0962 0x89432b80390019 0x1822079c7a90af6) (w 0x14942bd85970066 0x89c11287a90cae 0x14f430f86310c5a 0x3d6077804b0962)))) (q (q (q (w 0x89c03680f1022d 0x9e4258861f0bde 0x1b9c1a688af04f6 0x3d4201804b0482) (w 0x3be0f7800701de 0x15ba078c4b1023d 0xda401780f101e6 0x18a445e84ef10ca)) (q (w 0x8842d9858f02ce 0x12c431687a90af6 0xcc0188608805f 0x59c3aa83b30e86) (w 0x1ea42bd82250cae 0x724316802f0962 0x3bc265862b0c3e 0xbc41d5402f800e))) (q (q (w 0x13bc4328039001a 0x16cc2c786290b2a 0x15ec11286570442 0x1824019862d0f52) (w 0x18b431584290b2e 0x149432b802f0c62 0x89c3d4857b044a 0x12c407784cb0c3e)) (q (w 0x89c14d400d800e 0x3411285250c3e 0x3607784cb0962 0x94c039824f09fd) (w 0x340e880ef04c2 0x2a41f4827e805f 0x3aa006c00d005e 0x18ac45e82650746)))))) (q (q (q (q (q (w 0x18a4006863101de 0x1cbc2f7402f800e 0x99439481410606 0x3bc316862b001a) (w 0x2ba006c02f0c3e 0xbe315826500f2 0x2422006c0070019 0x12ac388403190f6)) (q (w 0x72401880db02e2 0x100c00280ef04c2 0x160068045001a 0x76c0b980750b79) (w 0x5fc11285550392 0x49403e80648063 0x28c30f803102fe 0x1c077800d000a))) (q (q (w 0x139400382568063 0xdc0ba8177025a 0x80c314866103d6 0x1bfc436833302fa) (w 0xf44428291084e 0x3340d783df0392 0x153429285a70062 0x18c40bf82250bbe)) (q (w 0x34130861f0c56 0x1607780050146 0x1852006c169107d 0x6600c8031800a) (w 0x24c0b887490f41 0xce0b587a70d1e 0xcc01bc08f0c61 0xc431488bd00f2)))) (q (q (q (w 0x4ca019c0190c3e 0x1e401b812b0086 0x6430f8629117a 0x8aa00cc0330062) (w 0x6c03c803384ca 0xc4314862b117a 0x1b401940198032 0x187a019c5ef0c56)) (q (w 0x6c01840379296 0x1ea429a80368073 0x1ba01bc0390a7a 0xecc37383430952) (w 0x184318868f09b2 0x504304861f0126 0xf4057862a807b 0x187c03c860901fe))) (q (q (w 0xdc01c80310282 0xb9438d40378032 0x10042d085691246 0x8c1288027004a) (w 0x2c429485b3010e 0x1e430f85ef067e 0xd42fd80370c82 0xba011c0390062)) (q (w 0x8c00c803903de 0x1e4000862a8033 0x18b2000c0050c3e 0xca00cc0070032) (w 0x842f7833d0096 0x23a010c6290032 0x185402186ff0666 0x8e00c8631000a))))) (q (q (q (q (w 0x514026802b0059 0x7c42a585350cee 0x72410e81db02e6 0x18c422085fb0046) (w 0x185431480790042 0x187c00c8403000a 0x5a400c40058072 0x2010c019024a)) (q (w 0x1401080190082 0x1e9401f83408003 0x51a002c4030f1a 0x20406482e30076) (w 0x9e419980790ac6 0x1401c80d70dce 0xba400c80010062 0x600380190002))) (q (q (w 0xb0c00040058462 0x8627080008033 0x2011c0b30001 0xaa400040258222) (w 0xae0878000804f 0x2016c4db0001 0x384000402f8556 0xce15180008063)) (q (w 0x2009c0130001 0xb1c00040358176 0xe61628000806f 0x201dc8590001) (w 0x23fc000403d91a2 0x7e00f8000807f 0x2020c09b0001 0xa640004043813a)))) (q (q (q (w 0x12e0528000808b 0x2026c3f90001 0x364000406181aa 0x5600a800080cb) (w 0x2036c0dd0001 0xab4000406f832e 0x5e00b800080e7 0x203ac1a50001)) (q (w 0x38c000407d81be 0x21e10080008103 0x2047c15b0001 0x8c041400180e2) (w 0xc40504071834e 0x94015800a8107 0x8640768604804b 0xac43d48535028e))) (q (q (w 0x24e05a82b88057 0x18ac30482d30c61 0x18ac12486308137 0x1824080809a813b) (w 0x181408082d28137 0x18a2051c6190c3a 0x18ac31885ef053e 0x2f44638014814b)) (q (w 0x2d403d40158186 0x31403b407b815a 0x5c4256808c8153 0x4c01181c901a2) (w 0x2a4053825f018a 0x59c0428033000a 0x4c0e480d102e2 0xfc41c6408d8046))))))) (q (q (q (q (q (q (w 0xd404683110132 0x4c01181c901a2 0x1c42bd852a811b 0x185a04cc0230f52) (w 0x186c30c861d013e 0x2fc1ce80990962 0xfc159814100ba 0x7240688171000a)) (q (w 0x181202ec0130046 0x12c430c861d00c6 0x27e02e802b8056 0x12b412e82e10112) (w 0x5c4002803f0972 0x4c01181c901a2 0x19c0b380850066 0x244404f82e08113))) (q (q (w 0xd425c8089095a 0x3440b88005007e 0xcc00980230392 0x2260338167010a) (w 0x185a015c0230055 0x12c41b0861b00b2 0x50402e809905c2 0x1fc04483110056)) (q (w 0x25741ff82e300ce 0x2341fb82f507fa 0xd40b380850066 0x204002803f0566) (w 0x8c0e480d102e2 0x3a402b402b8026 0x16cc02f8639109a 0x1ea411080710af6)))) (q (q (q (w 0xce01182030566 0x187430b83a30121 0x80c01984b10c36 0xd60a0821e8067) (w 0x40402bc473018d 0x187430286db0752 0xd404e84b10c32 0xffc17180330c5a)) (q (w 0xac06083f707fa 0x59c0408005007e 0x7240688171034e 0x13a002c0130046) (w 0x7240694013805a 0x1c00240238046 0x9c02740058046 0x40b84005800a))) (q (q (w 0x6010808f00e6 0xbc01d823f0115 0x72402981710072 0xa000c0050002) (w 0x4c04d40218042 0x8e01080010562 0x44c0318067003d 0x5c430c861d0c0a)) (q (w 0x14c011801f8962 0x59c00080210392 0xba000c0050026 0x1400086bb01ca) (w 0x32c1f9807a8003 0x540b881d90172 0x4c0b3807d00ea 0x26a00ac0050002))))) (q (q (q (q (w 0x7240298025003e 0xac40098167002a 0x1a200ac0050002 0x16242db887f0012) (w 0x24c4bb40098f52 0x33c00485630bf6 0xac407e819d0192 0x1b6a004c2b10146)) (q (w 0x187430283a900ae 0x24258861b0c32 0x3f400a80250086 0x722000c0130002) (w 0x63441080870006 0x2001c167016e 0x1b40028003000e 0xec05680ca8003))) (q (q (w 0x5c4437801100aa 0x724073804d02ce 0x10c05080130106 0xc0b7800c8007) (w 0x59c00084030086 0x1d2a000c01b0026 0x18ac03b82e30606 0x32400087a90af6)) (q (w 0x12c402182b303fe 0x13ea001c00100f2 0xc30a400580a2 0x18ac2be884e8007) (w 0x11404b800a8013 0x195c0a280fd00c2 0x18a445e87a70012 0x10c000800300f2)))) (q (q (q (w 0x18a445e80048013 0x2400080790c62 0x640b840058c5a 0xb400b803d00ca) (w 0x50403186088013 0x2e315800100f2 0x17bc2d9833f0161 0x24318800b0246)) (q (w 0x2631580010f4e 0x18b40018043000a 0x2e00c84fe800b 0x6ec25e826f00a9) (w 0x724025840303b6 0x1c00280030082 0x32407e806e8007 0xc0008973028a))) (q (q (w 0x812002c00100f2 0x11c45e400d8006 0x18a4001884f0666 0x15e403c80430c56) (w 0x17ec30a801d0a66 0x213a008c6790002 0x14cc2bc800f0b9e 0x18543158079003a)) (q (w 0x10c2fd80030002 0x22f2007c0070022 0x18a4315884f012a 0x403c80430062) (w 0x1429985790006 0x18b2002c00f0cf2 0xc404a80070012 0x10c00780050006)))))) (q (q (q (w 0xa410b8170800b 0x100c024844f054a 0x8ba004c0050006 0x9fc20482e100b6) (w 0x2ac01b82630646 0xc400581d50576 0x1440fa400b8006 0xe8c00088bd00f2)) (q (w 0x10c00586290c62 0x12c00480a48017 0x1e00380430016 0x1c00280030305) (w 0x1904035848c8013 0xa9c31680090bde 0x4315863102e2 0xc167800d0086))) (w 0x380050df6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3052 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h31 h32 h39 h55 h79 h95 h96 h97 h107 h108 h109 h115 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u124 (R u115 (R u107 Z3052 107) 115) 124)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u45 := (R (R (R Z4069 u32 32) u96 96) u109 109)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have good : Claims4 f s2562350 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z1181 u95 95),(R (R (R Z2671 u50 50) u51 51) u60 60),Z3936⟩,⟨(R (R Z350 u79 79) u103 103),Z1423,Z2935,(R (R Z350 u79 79) u103 103)⟩,⟨(R u45 (R u15 Z622 15) 45),(R u45 (R u39 Z1854 39) 45),(R u63 Z3237 63),(R u45 (R u15 Z622 15) 45)⟩,⟨(R u115 Z952 115),(R (R (R u107 Z2217 107) u108 108) u123 123),Z3729,(R u115 Z952 115)⟩⟩,⟨⟨(R u65 Z130 65),Z1235,Z2750,Z4056⟩,⟨Z405,Z1480,(R u124 Z2994 124),Z405⟩,⟨Z707,(R u98 Z1943 98),Z3335,Z707⟩,⟨(R u82 Z1010 82),(R u45 Z2331 45),Z3793,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1286 u81 81),Z2799,(R u65 Z227 65)⟩,⟨Z497,Z1532,Z3124,Z497⟩,⟨(R (R u15 Z745 15) u31 31),Z2051,Z3496,(R (R u15 Z745 15) u31 31)⟩,⟨Z1065,(R Z2378 u109 109),Z3840,Z1065⟩⟩,⟨⟨Z293,Z1341,Z2897,Z293⟩,⟨(R u107 Z554 107),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u127 Z3165 127),(R u107 Z554 107)⟩,⟨(R (R Z824 u79 79) u96 96),(R u107 Z2094 107),Z3603,(R (R Z824 u79 79) u96 96)⟩,⟨(R u82 Z1120 82),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u51 51),Z3883,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1208 u32 32),(R u124 (R u115 Z2681 115) 124),(R (R Z3946 u32 32) u96 96)⟩,⟨Z384,(R u124 Z1430 124),Z2947,Z384⟩,⟨(R u15 Z632 15),(R (R (R Z1900 u97 97) u103 103) u109 109),(R u127 Z3260 127),(R u15 Z632 15)⟩,⟨(R u115 Z962 115),(R (R u107 Z2222 107) u123 123),Z3739,(R u115 Z962 115)⟩⟩,⟨⟨Z172,(R Z1259 u17 17),Z2755,(R (R Z4070 u32 32) u96 96)⟩,⟨(R u65 Z437 65),Z1493,(R u124 Z3003 124),(R u65 Z437 65)⟩,⟨Z715,Z1955,Z3392,Z715⟩,⟨Z1025,(R u45 Z2339 45),Z3806,Z1025⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1303 18),(R Z2804 u114 114),(R u65 Z237 65)⟩,⟨Z512,Z1536,(R u63 Z3128 63),Z512⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z2055,Z3540,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨Z1076,Z2435,Z3854,Z1076⟩⟩,⟨⟨(R u39 Z307 39),(R Z1367 u31 31),(R Z2907 u128 128),(R u39 Z307 39)⟩,⟨Z593,(R u115 (R u107 Z1792 107) 115),Z3200,Z593⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z2128 34),Z3633,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1141,(R u115 Z2621 115),Z3895,Z1141⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1215,(R u124 Z2693 124),(R (R Z4019 u32 32) u96 96)⟩,⟨Z397,Z1447,(R Z2959 u123 123),Z397⟩,⟨Z652,(R u34 Z1910 34),(R u63 Z3272 63),Z652⟩,⟨(R u18 Z972 18),(R u45 Z2281 45),Z3759,(R u18 Z972 18)⟩⟩,⟨⟨(R Z190 u66 66),Z1267,Z2782,(R (R Z4078 u32 32) u96 96)⟩,⟨(R u65 Z447 65),(R Z1497 u95 95),(R u63 Z3031 63),(R u65 Z447 65)⟩,⟨Z719,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3463,Z719⟩,⟨(R Z1046 u17 17),Z2368,Z3823,(R Z1046 u17 17)⟩⟩,⟨⟨Z275,(R u82 Z1322 82),(R u127 Z2841 127),Z275⟩,⟨(R u15 Z524 15),(R Z1548 u96 96),(R u63 (R u45 Z3138 45) 63),(R u15 Z524 15)⟩,⟨(R u15 Z781 15),(R Z2059 u103 103),Z3553,(R u15 Z781 15)⟩,⟨(R u82 Z1103 82),(R Z2459 u47 47),Z3873,(R u82 Z1103 82)⟩⟩,⟨⟨(R u15 Z314 15),Z1381,Z2912,(R u15 Z314 15)⟩,⟨Z603,(R u34 Z1813 34),Z3222,Z603⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z2160 98),Z3642,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u115 Z2630 115),Z3909,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1230 u96 96),(R Z2726 u55 55),Z4045⟩,⟨Z401,(R Z1471 u31 31),Z2965,Z401⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1936 98),Z3325,(R (R Z670 u79 79) u109 109)⟩,⟨(R u82 Z1000 82),(R (R u45 Z2300 45) u47 47),Z3764,(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1277,Z2789,Z4158⟩,⟨Z455,Z1507,(R (R u124 (R (R Z3120 u108 108) u123 123) 124) u128 128),Z455⟩,⟨Z723,(R u39 Z2017 39),Z3488,Z723⟩,⟨Z1057,Z2374,Z3830,Z1057⟩⟩,⟨⟨Z283,(R u82 Z1329 82),(R Z2880 u55 55),Z283⟩,⟨(R u107 Z542 107),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u127 Z3152 127),(R u107 Z542 107)⟩,⟨Z814,Z2064,Z3591,Z814⟩,⟨(R u82 Z1113 82),(R (R Z2484 u108 108) u128 128),Z3878,(R u82 Z1113 82)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R (R Z1393 u95 95) u123 123),Z2922,(R u39 (R u15 Z320 15) 39)⟩,⟨(R Z616 u108 108),(R u98 Z1838 98),(R Z3227 u128 128),(R Z616 u108 108)⟩,⟨(R (R Z941 u17 17) u51 51),(R u107 Z2207 107),Z3684,(R (R Z941 u17 17) u51 51)⟩,⟨Z1167,(R (R u115 Z2644 115) u123 123),Z3918,Z1167⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1182,(R u124 (R u115 Z2678 115) 124),Z3939⟩,⟨(R (R Z351 u79 79) u103 103),(R u124 Z1424 124),Z2938,(R (R Z351 u79 79) u103 103)⟩,⟨(R u45 Z628 45),(R u45 (R u39 Z1866 39) 45),(R u63 (R (R (R Z3247 u31 31) u47 47) u55 55) 63),(R u45 Z628 45)⟩,⟨(R u115 Z953 115),(R (R (R u107 Z2219 107) u108 108) u123 123),Z3733,(R u115 Z953 115)⟩⟩,⟨⟨Z146,Z1236,Z2751,Z4060⟩,⟨(R u1 Z417 1),Z1482,(R u124 Z2995 124),(R u1 Z417 1)⟩,⟨Z710,(R u98 Z1948 98),Z3337,Z710⟩,⟨(R u82 Z1011 82),(R u45 Z2332 45),Z3800,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1293 18),(R Z2800 u114 114),(R u65 Z231 65)⟩,⟨Z498,Z1533,(R u63 Z3125 63),Z498⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z2052,Z3500,(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨Z1069,(R Z2379 u109 109),Z3841,Z1069⟩⟩,⟨⟨(R Z296 u66 66),(R Z1362 u31 31),Z2898,(R Z296 u66 66)⟩,⟨(R u107 Z558 107),Z1746,Z3177,(R u107 Z558 107)⟩,⟨(R (R Z826 u79 79) u96 96),(R u107 Z2106 107),Z3613,(R (R Z826 u79 79) u96 96)⟩,⟨(R u82 Z1121 82),(R (R (R (R Z2512 u17 17) u33 33) u50 50) u51 51),Z3884,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1211,(R u124 (R u115 Z2682 115) 124),Z3952⟩,⟨Z388,(R u124 Z1436 124),Z2948,Z388⟩,⟨(R u45 (R u15 Z633 15) 45),(R (R (R Z1904 u97 97) u103 103) u109 109),(R (R u127 (R (R Z3263 u95 95) u123 123) 127) u128 128),(R u45 (R u15 Z633 15) 45)⟩,⟨(R u115 Z963 115),Z2236,Z3741,(R u115 Z963 115)⟩⟩,⟨⟨Z184,Z1262,Z2762,(R (R Z4074 u32 32) u96 96)⟩,⟨(R u65 Z440 65),(R Z1494 u95 95),(R u124 Z3004 124),(R u65 Z440 65)⟩,⟨Z716,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3424,Z716⟩,⟨Z1032,Z2341,Z3808,Z1032⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1306 18),(R Z2805 u114 114),(R u65 Z238 65)⟩,⟨(R u15 Z513 15),Z1545,(R u63 Z3135 63),(R u15 Z513 15)⟩,⟨Z777,Z2056,Z3542,Z777⟩,⟨(R u18 Z1077 18),Z2446,Z3861,(R u18 Z1077 18)⟩⟩,⟨⟨(R u15 Z308 15),Z1369,(R Z2909 u128 128),(R u15 Z308 15)⟩,⟨Z594,(R u34 Z1801 34),Z3201,Z594⟩,⟨(R u82 Z906 82),(R u34 Z2131 34),Z3637,(R u82 Z906 82)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u115 Z2623 115),Z3901,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1218,(R Z2721 u55 55),Z4034⟩,⟨Z398,Z1455,(R Z2960 u123 123),Z398⟩,⟨(R (R Z666 u79 79) u109 109),(R u34 Z1916 34),Z3317,(R (R Z666 u79 79) u109 109)⟩,⟨(R u18 Z983 18),(R u45 Z2285 45),Z3761,(R u18 Z983 18)⟩⟩,⟨⟨(R Z191 u66 66),Z1268,Z2783,Z4136⟩,⟨(R u65 Z449 65),Z1498,(R u124 Z3112 124),(R u65 Z449 65)⟩,⟨Z720,Z2011,Z3464,Z720⟩,⟨Z1051,Z2369,Z3826,Z1051⟩⟩,⟨⟨Z276,(R u82 Z1323 82),(R u127 (R u115 Z2843 115) 127),Z276⟩,⟨(R u15 Z529 15),(R Z1549 u96 96),(R u63 Z3139 63),(R u15 Z529 15)⟩,⟨(R u15 Z782 15),(R Z2060 u103 103),Z3575,(R u15 Z782 15)⟩,⟨(R u82 Z1107 82),(R Z2460 u47 47),Z3874,(R u82 Z1107 82)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R (R Z1389 u95 95) u123 123),Z2914,(R u39 (R u15 Z315 15) 39)⟩,⟨(R Z613 u108 108),(R u98 Z1826 98),(R Z3224 u128 128),(R Z613 u108 108)⟩,⟨Z917,(R u98 Z2161 98),Z3651,Z917⟩,⟨Z1156,(R u115 Z2636 115),Z3913,Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z1232 u96 96),Z2747,Z4046⟩,⟨Z402,(R Z1473 u31 31),(R (R Z2989 u50 50) u60 60),Z402⟩,⟨Z671,(R u98 Z1937 98),Z3327,Z671⟩,⟨(R u82 Z1007 82),(R (R u45 Z2302 45) u47 47),Z3765,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1280,Z2793,Z4159⟩,⟨Z486,Z1509,(R u124 (R (R Z3121 u108 108) u123 123) 124),Z486⟩,⟨(R u15 Z725 15),(R u39 Z2019 39),Z3489,(R u15 Z725 15)⟩,⟨Z1058,Z2375,Z3831,Z1058⟩⟩,⟨⟨Z287,(R u82 Z1332 82),(R Z2881 u55 55),Z287⟩,⟨Z546,(R u98 Z1735 98),(R u127 Z3154 127),Z546⟩,⟨Z816,(R u45 Z2070 45),Z3594,Z816⟩,⟨(R u82 Z1114 82),(R (R Z2486 u108 108) u128 128),Z3880,(R u82 Z1114 82)⟩⟩,⟨⟨Z329,Z1394,Z2928,Z329⟩,⟨(R Z617 u108 108),(R u98 Z1841 98),(R Z3229 u128 128),(R Z617 u108 108)⟩,⟨Z948,(R u107 Z2209 107),Z3686,Z948⟩,⟨(R Z1177 u95 95),(R (R u115 Z2645 115) u123 123),(R (R Z3925 u32 32) u96 96),(R Z1177 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1189,(R u115 Z2679 115),Z3944⟩,⟨(R (R Z352 u79 79) u103 103),Z1428,Z2943,(R (R Z352 u79 79) u103 103)⟩,⟨(R u15 Z630 15),(R u45 (R u39 Z1867 39) 45),(R u127 Z3254 127),(R u15 Z630 15)⟩,⟨Z960,(R (R (R u107 Z2220 107) u108 108) u123 123),Z3735,Z960⟩⟩,⟨⟨Z158,Z1247,Z2752,Z4061⟩,⟨(R u1 Z420 1),Z1490,Z2997,(R u1 Z420 1)⟩,⟨Z711,(R u98 Z1949 98),Z3339,Z711⟩,⟨(R u82 Z1012 82),(R u45 Z2333 45),Z3801,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1297 18),(R Z2801 u114 114),(R u65 Z232 65)⟩,⟨(R Z509 u66 66),Z1534,(R u63 Z3126 63),(R Z509 u66 66)⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z2053,Z3521,(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨(R Z1072 u81 81),(R Z2380 u109 109),Z3848,(R Z1072 u81 81)⟩⟩,⟨⟨(R Z298 u66 66),(R Z1363 u31 31),Z2904,(R Z298 u66 66)⟩,⟨(R Z559 u79 79),(R (R (R Z1770 u33 33) u43 43) u51 51),Z3197,(R Z559 u79 79)⟩,⟨(R (R Z827 u79 79) u96 96),(R (R Z2115 u97 97) u109 109),Z3620,(R (R Z827 u79 79) u96 96)⟩,⟨Z1126,(R u115 Z2525 115),Z3885,Z1126⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1212,(R u124 Z2690 124),Z3957⟩,⟨Z392,(R u124 Z1440 124),Z2955,Z392⟩,⟨(R u45 (R u15 Z634 15) 45),Z1905,(R u63 Z3266 63),(R u45 (R u15 Z634 15) 45)⟩,⟨(R Z964 u81 81),Z2241,Z3756,(R Z964 u81 81)⟩⟩,⟨⟨Z185,Z1264,(R Z2776 u50 50),(R (R Z4075 u32 32) u96 96)⟩,⟨(R u65 Z443 65),(R Z1495 u95 95),(R u124 Z3007 124),(R u65 Z443 65)⟩,⟨Z717,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3460,Z717⟩,⟨Z1037,Z2343,Z3809,Z1037⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1316 82),(R u127 Z2834 127),(R u65 Z239 65)⟩,⟨(R u15 Z517 15),Z1546,(R u63 (R u45 Z3136 45) 63),(R u15 Z517 15)⟩,⟨(R u15 Z778 15),Z2057,Z3543,(R u15 Z778 15)⟩,⟨(R u18 Z1081 18),(R Z2456 u47 47),Z3866,(R u18 Z1081 18)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1370,(R Z2910 u128 128),(R u39 (R u15 Z309 15) 39)⟩,⟨Z596,(R u34 Z1802 34),Z3209,Z596⟩,⟨(R u82 Z907 82),(R u98 Z2148 98),Z3639,(R u82 Z907 82)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u115 Z2624 115),Z3902,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1224,(R Z2722 u55 55),(R (R Z4035 u32 32) u96 96)⟩,⟨Z399,(R Z1469 u31 31),(R Z2961 u123 123),Z399⟩,⟨(R (R Z667 u79 79) u109 109),(R u34 Z1922 34),Z3318,(R (R Z667 u79 79) u109 109)⟩,⟨(R u82 Z997 82),(R (R u45 Z2297 45) u47 47),Z3762,(R u82 Z997 82)⟩⟩,⟨⟨Z194,Z1273,Z2787,Z4137⟩,⟨(R u65 Z450 65),(R Z1499 u95 95),(R (R u124 (R (R Z3118 u108 108) u123 123) 124) u128 128),(R u65 Z450 65)⟩,⟨Z721,(R u39 Z2013 39),Z3465,Z721⟩,⟨Z1052,Z2370,Z3827,Z1052⟩⟩,⟨⟨Z281,(R u82 Z1325 82),(R u127 Z2847 127),Z281⟩,⟨(R Z536 u43 43),(R Z1550 u96 96),(R u63 (R u45 Z3140 45) 63),(R Z536 u43 43)⟩,⟨(R u15 Z784 15),(R Z2061 u103 103),Z3579,(R u15 Z784 15)⟩,⟨(R u82 Z1108 82),Z2476,Z3875,(R u82 Z1108 82)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1390 u95 95) u123 123),Z2915,(R u15 Z317 15)⟩,⟨(R Z614 u108 108),(R u98 Z1828 98),(R Z3225 u128 128),(R Z614 u108 108)⟩,⟨Z922,(R u98 Z2163 98),Z3680,Z922⟩,⟨Z1158,(R (R u115 Z2641 115) u123 123),Z3914,Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1233 u96 96),Z2748,Z4049⟩,⟨Z403,Z1478,(R (R Z2991 u50 50) u60 60),Z403⟩,⟨Z698,(R u98 Z1938 98),Z3328,Z698⟩,⟨(R u82 Z1008 82),Z2329,Z3773,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1282 u81 81),Z2794,Z4161⟩,⟨Z489,Z1510,(R (R u124 (R (R Z3122 u108 108) u123 123) 124) u128 128),Z489⟩,⟨(R u15 Z726 15),(R u39 Z2020 39),Z3491,(R u15 Z726 15)⟩,⟨Z1063,(R Z2376 u109 109),Z3835,Z1063⟩⟩,⟨⟨Z288,(R u82 Z1334 82),(R Z2883 u55 55),Z288⟩,⟨(R u107 Z547 107),(R u98 Z1736 98),(R u127 Z3161 127),(R u107 Z547 107)⟩,⟨Z818,(R u45 Z2083 45),Z3595,Z818⟩,⟨(R u82 Z1115 82),(R (R Z2487 u108 108) u128 128),Z3881,(R u82 Z1115 82)⟩⟩,⟨⟨Z332,Z1397,Z2933,Z332⟩,⟨Z618,(R Z1850 u108 108),(R u63 Z3232 63),Z618⟩,⟨Z949,(R u107 Z2211 107),Z3688,Z949⟩,⟨(R Z1179 u95 95),(R (R u115 Z2646 115) u123 123),Z3931,(R Z1179 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1192,(R u115 Z2680 115),Z3945⟩,⟨Z378,(R u124 Z1429 124),Z2946,Z378⟩,⟨(R u45 (R u15 Z631 15) 45),(R (R (R Z1899 u97 97) u103 103) u109 109),(R u127 Z3255 127),(R u45 (R u15 Z631 15) 45)⟩,⟨(R u115 Z961 115),(R (R (R u107 Z2221 107) u108 108) u123 123),Z3738,(R u115 Z961 115)⟩⟩,⟨⟨Z159,Z1248,Z2753,Z4064⟩,⟨(R u65 Z434 65),Z1491,Z2998,(R u65 Z434 65)⟩,⟨Z713,(R u98 Z1950 98),Z3341,Z713⟩,⟨Z1023,(R u45 Z2335 45),Z3803,Z1023⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1299 18),(R Z2802 u114 114),(R u65 Z233 65)⟩,⟨(R Z510 u66 66),Z1535,(R u63 (R u45 Z3127 45) 63),(R Z510 u66 66)⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z2054,Z3536,(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨(R Z1074 u81 81),(R u127 (R u107 Z2414 107) 127),Z3849,(R Z1074 u81 81)⟩⟩,⟨⟨Z300,(R Z1364 u31 31),(R Z2906 u128 128),Z300⟩,⟨Z565,(R u115 (R u107 Z1780 107) 115),Z3198,Z565⟩,⟨(R (R Z828 u79 79) u96 96),(R u34 Z2119 34),Z3632,(R (R Z828 u79 79) u96 96)⟩,⟨Z1129,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3886,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1214,(R u124 Z2691 124),Z3960⟩,⟨Z396,(R Z1441 u96 96),Z2958,Z396⟩,⟨Z650,(R u34 Z1906 34),(R u63 Z3267 63),Z650⟩,⟨(R u18 Z971 18),(R (R Z2247 u43 43) u60 60),Z3758,(R u18 Z971 18)⟩⟩,⟨⟨Z187,Z1265,Z2781,(R (R Z4076 u32 32) u96 96)⟩,⟨(R u65 Z446 65),(R Z1496 u95 95),(R Z3016 u114 114),(R u65 Z446 65)⟩,⟨Z718,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3462,Z718⟩,⟨Z1038,Z2367,Z3816,Z1038⟩⟩,⟨⟨Z244,(R u82 Z1319 82),(R u127 (R u115 Z2837 115) 127),Z244⟩,⟨(R u15 Z518 15),(R Z1547 u96 96),(R u63 Z3137 63),(R u15 Z518 15)⟩,⟨(R u15 Z779 15),(R Z2058 u103 103),Z3547,(R u15 Z779 15)⟩,⟨(R u18 Z1087 18),(R Z2458 u47 47),Z3868,(R u18 Z1087 18)⟩⟩,⟨⟨(R u39 Z310 39),Z1375,(R Z2911 u128 128),(R u39 Z310 39)⟩,⟨Z597,(R u34 Z1810 34),Z3220,Z597⟩,⟨(R u82 Z910 82),(R u98 Z2151 98),Z3641,(R u82 Z910 82)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u115 Z2626 115),(R (R Z3903 u32 32) u96 96),(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1227,(R Z2724 u55 55),Z4041⟩,⟨Z400,(R Z1470 u31 31),(R Z2964 u123 123),Z400⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z1932 98),Z3319,(R (R Z668 u79 79) u109 109)⟩,⟨(R u82 Z998 82),(R (R u45 Z2299 45) u47 47),Z3763,(R u82 Z998 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1274,Z2788,Z4140⟩,⟨(R u65 Z452 65),Z1500,(R (R u124 (R Z3119 u123 123) 124) u128 128),(R u65 Z452 65)⟩,⟨Z722,(R u39 Z2016 39),Z3467,Z722⟩,⟨Z1053,Z2371,Z3829,Z1053⟩⟩,⟨⟨Z282,(R u82 Z1328 82),(R u127 (R u115 Z2850 115) 127),Z282⟩,⟨Z541,(R Z1552 u96 96),(R u127 Z3151 127),Z541⟩,⟨(R u15 Z786 15),(R Z2062 u103 103),Z3589,(R u15 Z786 15)⟩,⟨(R u82 Z1109 82),(R (R Z2482 u108 108) u128 128),Z3877,(R u82 Z1109 82)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R (R Z1392 u95 95) u123 123),Z2916,(R u39 (R u15 Z318 15) 39)⟩,⟨(R Z615 u108 108),(R u98 Z1837 98),(R Z3226 u128 128),(R Z615 u108 108)⟩,⟨Z934,(R Z2166 u108 108),Z3682,Z934⟩,⟨Z1161,(R (R u115 Z2642 115) u123 123),Z3917,Z1161⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z1234 u96 96),Z2749,(R (R Z4050 u32 32) u96 96)⟩,⟨Z404,Z1479,(R u124 Z2992 124),Z404⟩,⟨Z701,(R u98 Z1942 98),Z3333,Z701⟩,⟨(R u82 Z1009 82),(R u45 Z2330 45),Z3774,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1285 u81 81),Z2795,Z4164⟩,⟨Z491,(R Z1526 u32 32),(R (R u124 (R Z3123 u108 108) 124) u128 128),Z491⟩,⟨(R u15 Z729 15),(R u39 Z2021 39),Z3495,(R u15 Z729 15)⟩,⟨Z1064,(R Z2377 u109 109),Z3837,Z1064⟩⟩,⟨⟨Z289,Z1337,(R Z2884 u55 55),Z289⟩,⟨(R u107 Z548 107),(R u98 Z1739 98),(R u127 Z3163 127),(R u107 Z548 107)⟩,⟨Z821,(R u107 Z2093 107),Z3596,Z821⟩,⟨(R u82 Z1119 82),Z2488,Z3882,(R u82 Z1119 82)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1402,Z2934,(R (R Z348 u79 79) u103 103)⟩,⟨(R u15 Z621 15),Z1852,(R u63 Z3233 63),(R u15 Z621 15)⟩,⟨(R u115 Z950 115),(R u107 Z2214 107),Z3726,(R u115 Z950 115)⟩,⟨(R Z1180 u95 95),Z2647,Z3935,(R Z1180 u95 95)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
