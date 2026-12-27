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
private def s1091097 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1666395090623021106) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 1876141) (lf 3416479) (lf 1876141) (lf 1876141)) (lf 1414163272302936090) (lf 1558296054712582170)) (node (node (lf 114909770817679) (lf 9298262528114529304756) (lf 114909770817679) (lf 114909770817679)) (node (lf 58827831894059) (lf 15033810990) (lf 58827831894059) (lf 58827831894059)) (lf 1679561) (lf 123709958095056)) (node (node (lf 1269787) (lf 1139548160517701820) (lf 1269787) (lf 1269787)) (node (lf 132503030849705) (lf 1876192) (lf 132503030849705) (lf 132503030849705)) (lf 14027432139) (lf 127558517047462)) (node (node (lf 270353) (lf 3326245) (lf 270353) (lf 270353)) (lf 1396146674501828646) (lf 132505178546321) (lf 8855504637150434525356))) (node (node (node (lf 1335443) (lf 138005018599635) (lf 1335443) (lf 1335443)) (node (lf 30239724216359) (lf 16107307024) (lf 30239724216359) (lf 30239724216359)) (lf 1126002723126591642) (lf 139103322218701)) (node (node (lf 14161207443) (lf 1900728) (lf 14161207443) (lf 14161207443)) (node (lf 15906218155) (lf 15033876534) (lf 15906218155) (lf 15906218155)) (lf 1876181) (lf 16309379299)) (node (node (lf 102265051635858) (lf 1958111) (lf 102265051635858) (lf 102265051635858)) (node (lf 32439284441139) (lf 2064608) (lf 32439284441139) (lf 32439284441139)) (lf 14027432077) (lf 1908937)) (node (node (lf 123705863905425) (lf 3506479) (lf 123705863905425) (lf 123705863905425)) (lf 101167352135830) (lf 16309199059) (lf 16175194287))) (node (node (node (lf 110511187435657) (lf 1099011914909499570) (lf 110511187435657) (lf 110511187435657)) (node (lf 6715398561535624495238) (lf 102265050841116) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 139100906021045) (lf 139103053652125)) (node (node (lf 99516339658901) (lf 16980598971) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906349229) (lf 16107651130) (lf 15906349229) (lf 15906349229)) (lf 1630343) (lf 1876195)) (node (node (lf 8117414155484147122316) (lf 3449251) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 133603213631667) (lf 2064613) (lf 133603213631667) (lf 133603213631667)) (lf 183623811121166) (lf 9224444023324234498250)) (node (node (lf 811043) (lf 3457359) (lf 811043) (lf 811043)) (lf 12416639157) (lf 7852433491) (lf 132506789224625))) (node (node (node (lf 7453250302387237781643) (lf 16443662517) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15637881001) (lf 1835043) (lf 15637881001) (lf 15637881001)) (lf 139100905906333) (lf 1135030266232406172)) (node (node (lf 12282159251) (lf 139104664527069) (lf 12282159251) (lf 12282159251)) (node (lf 1071953480082866318) (lf 1876058) (lf 1071953480082866318) (lf 1071953480082866318)) (lf 1663051) (lf 15638225095)) (node (node (lf 1318945) (lf 3440927) (lf 1318945) (lf 1318945)) (lf 16443154611) (lf 123709085556881) (lf 139104127639725)) (node (node (lf 1859747) (lf 3391859) (lf 1859747) (lf 1859747)) (lf 12416524441) (lf 14899888326) (lf 1085498367650955440)))) (node (node (node (node (lf 1335431) (lf 138005152948435) (lf 1335431) (lf 1335431)) (node (lf 1876149) (lf 85771570872336) (lf 1876149) (lf 1876149)) (lf 1126003273486450858) (lf 1810525)) (node (node (lf 114909770817677) (lf 1999080) (lf 114909770817677) (lf 114909770817677)) (node (lf 102816082665643) (lf 15369355310) (lf 102816082665643) (lf 102816082665643)) (lf 1745097) (lf 123709958095008)) (node (node (lf 6107144219) (lf 1139544861982818492) (lf 6107144219) (lf 6107144219)) (node (lf 132503030849681) (lf 15705309290) (lf 132503030849681) (lf 132503030849681)) (lf 14832738507) (lf 130857454583974)) (node (node (lf 88521223381137) (lf 3408175) (lf 88521223381137) (lf 88521223381137)) (lf 1396146674501828630) (lf 132506252353681) (lf 9298226494919463764140))) (node (node (node (lf 89070240874630) (lf 1126034063570518226) (lf 89070240874630) (lf 89070240874630)) (node (lf 30239724199943) (lf 16912613392) (lf 30239724199943) (lf 30239724199943)) (lf 1548349) (lf 123709890863261)) (node (node (lf 12013756563) (lf 16376463544) (lf 12013756563) (lf 12013756563)) (node (lf 12685025453) (lf 12482986042) (lf 12685025453) (lf 12685025453)) (lf 125358554317000) (lf 1089999767986790562)) (node (node (lf 102265051635850) (lf 16779165918) (lf 102265051635850) (lf 102265051635850)) (node (lf 32439284424723) (lf 15705350250) (lf 32439284424723) (lf 32439284424723)) (lf 15906611405) (lf 1908905)) (node (node (lf 88521156264080) (lf 3424567) (lf 88521156264080) (lf 88521156264080)) (lf 101167352037526) (lf 14295916691) (lf 1958123))) (node (node (node (lf 10403045515) (lf 1675403389523623988) (lf 10403045515) (lf 10403045515)) (node (lf 11879653543) (lf 15033663516) (lf 11879653543) (lf 11879653543)) (lf 139100906021037) (lf 1135030266232471756)) (node (node (lf 1237015) (lf 16846315755) (lf 1237015) (lf 1237015)) (node (lf 1360113478899417102) (lf 16912957498) (lf 1360113478899417102) (lf 1360113478899417102)) (lf 14027399367) (lf 1908965)) (node (node (lf 157232310468630) (lf 3482023) (lf 157232310468630) (lf 157232310468630)) (node (lf 6863008549520194945170) (lf 16913350762) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 183623408467982) (lf 9224444023324234498218)) (node (node (lf 1368227) (lf 3391835) (lf 1368227) (lf 1368227)) (lf 12416639145) (lf 14832804051) (lf 1085498367919587536))) (node (node (node (lf 3154255887) (lf 16980549845) (lf 3154255887) (lf 3154255887)) (node (lf 1400875) (lf 1835171) (lf 1400875) (lf 1400875)) (lf 466977) (lf 1135028616360984732)) (node (node (lf 12282159239) (lf 1139548161054703836) (lf 12282159239) (lf 12282159239)) (node (lf 1450033) (lf 1966170) (lf 1450033) (lf 1450033)) (lf 7181393995) (lf 15637995687)) (node (node (lf 2214830105) (lf 3473695) (lf 2214830105) (lf 2214830105)) (lf 12685090997) (lf 132505178579089) (lf 139104396091597)) (node (node (lf 10773348927599370633250) (lf 3342709) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 833265998702641304) (lf 14899888278) (lf 1085497268139327664)))) (node (node (node (node (lf 1204363) (lf 134706483716307) (lf 1204363) (lf 1204363)) (node (lf 1026919682631073954) (lf 15033565200) (lf 1026919682631073954) (lf 1026919682631073954)) (lf 1126003273486450842) (lf 139103322218709)) (node (node (lf 14161191059) (lf 16376463544) (lf 14161191059) (lf 14161191059)) (node (lf 11879686315) (lf 16107552814) (lf 11879686315) (lf 11879686315)) (lf 1745101) (lf 123709957996704)) (node (node (lf 6107389979) (lf 2056431) (lf 6107389979) (lf 6107389979)) (node (lf 132503030833297) (lf 1966304) (lf 132503030833297) (lf 132503030833297)) (lf 14832771277) (lf 1974505)) (node (node (lf 123705863938201) (lf 3440943) (lf 123705863938201) (lf 123705863938201)) (lf 101717107859607) (lf 1008921229187940496) (lf 16175194347))) (node (node (node (lf 11208351879) (lf 1126034063570518194) (lf 11208351879) (lf 11208351879)) (node (lf 12282306727) (lf 15033630744) (lf 12282306727) (lf 12282306727)) (lf 4094124085) (lf 139103322218653)) (node (node (lf 14161240211) (lf 16980599027) (lf 14161240211) (lf 14161240211)) (node (lf 11879686285) (lf 15033909306) (lf 11879686285) (lf 11879686285)) (lf 1630279) (lf 827491)) (node (node (lf 121506840682651) (lf 3162371) (lf 121506840682651) (lf 121506840682651)) (node (lf 63225878470707) (lf 1966309) (lf 63225878470707) (lf 63225878470707)) (lf 183623811153990) (lf 16175145161)) (node (node (lf 123156108116112) (lf 3391803) (lf 123156108116112) (lf 123156108116112)) (lf 100617260679318) (lf 16309182611) (lf 1958063))) (node (node (node (lf 11476885643) (lf 16980549875) (lf 11476885643) (lf 11476885643)) (node (lf 12416524455) (lf 16107405340) (lf 12416524455) (lf 12416524455)) (lf 139100906021021) (lf 1008927826794610844)) (node (node (lf 3691192343) (lf 16846315707) (lf 3691192343) (lf 3691192343)) (node (lf 1360113478899384334) (lf 1835075) (lf 1360113478899384334) (lf 1360113478899384334)) (lf 15638012103) (lf 1941733)) (node (node (lf 157232310468622) (lf 3514795) (lf 157232310468622) (lf 157232310468622)) (node (lf 8929061900174174208146) (lf 2064624) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1712209) (lf 9224444023324234301610)) (node (node (lf 1400995) (lf 3342691) (lf 1400995) (lf 1400995)) (lf 12416639129) (lf 16443416787) (lf 1085498367919587504))) (node (node (node (lf 139279) (lf 16980549813) (lf 139279) (lf 139279)) (node (lf 32438747504683) (lf 1966243) (lf 32438747504683) (lf 32438747504683)) (lf 401441) (lf 1843423)) (node (node (lf 101715631349911) (lf 1139548161054703804) (lf 101715631349911) (lf 101715631349911)) (node (lf 3288719377) (lf 2064474) (lf 3288719377) (lf 3288719377)) (lf 15705145547) (lf 130857454813382)) (node (node (lf 270365) (lf 3490079) (lf 270365) (lf 270365)) (lf 16443187381) (lf 132506252353737) (lf 139104396091565)) (node (node (lf 1876137) (lf 3449251) (lf 1876137) (lf 1876137)) (lf 1531963) (lf 14094483606) (lf 1990771)))) (node (node (node (node (lf 1335435) (lf 134706483585203) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 15369109520) (lf 1368103) (lf 1368103)) (lf 1126003273486385306) (lf 123709890928797)) (node (node (lf 12013723795) (lf 1999032) (lf 12013723795) (lf 12013723795)) (node (lf 12684992683) (lf 16912859182) (lf 12684992683) (lf 12684992683)) (lf 1876173) (lf 13060772240729089523746)) (node (node (lf 85772310036618) (lf 2056415) (lf 85772310036618) (lf 85772310036618)) (node (lf 797232803100295312) (lf 16242180210) (lf 797232803100295312) (lf 797232803100295312)) (lf 15906513101) (lf 16175145161)) (node (node (lf 123705863938193) (lf 3457327) (lf 123705863938193) (lf 123705863938193)) (lf 101167352135846) (lf 1080978823225868432) (lf 1974511))) (node (node (node (lf 11208417415) (lf 1126034063570387122) (lf 11208417415) (lf 11208417415)) (node (lf 12282290311) (lf 16912678936) (lf 12282290311) (lf 12282290311)) (lf 4094124061) (lf 139103053717661)) (node (node (lf 14161436819) (lf 16980599019) (lf 14161436819) (lf 14161436819)) (node (lf 15906250925) (lf 128655343566906) (lf 15906250925) (lf 15906250925)) (lf 1646791) (lf 958565)) (node (node (lf 6936696433977169445004) (lf 3350935) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 133603213615283) (lf 16242221170) (lf 133603213615283) (lf 133603213615283)) (lf 183623811153934) (lf 16175145129)) (node (node (lf 123156108083344) (lf 3408207) (lf 123156108083344) (lf 123156108083344)) (lf 1515577) (lf 133055135768722) (lf 132507057856721))) (node (node (node (lf 13624500363) (lf 16443662549) (lf 13624500363) (lf 13624500363)) (node (lf 12416589993) (lf 16912711708) (lf 12416589993) (lf 12416589993)) (lf 139100905971869) (lf 1135030266232471708)) (node (node (lf 12282175639) (lf 139105067245789) (lf 12282175639) (lf 12282175639)) (node (lf 1071953480082866342) (lf 1835098) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 15638077641) (lf 2007269)) (node (node (lf 157232310435854) (lf 3408159) (lf 157232310435854) (lf 157232310435854)) (node (lf 12416622771) (lf 16913416306) (lf 12416622771) (lf 12416622771)) (lf 132506252353741) (lf 139104396091627)) (node (node (lf 1466531) (lf 3482023) (lf 1466531) (lf 1466531)) (lf 12416622745) (lf 16443482325) (lf 1085498367919390896))) (node (node (node (lf 385039) (lf 16443416757) (lf 385039) (lf 385039)) (node (lf 32438747488267) (lf 16241680498) (lf 32438747488267) (lf 32438747488267)) (lf 811075) (lf 123709890896033)) (node (node (lf 828750302635262088) (lf 1139548161054572732) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 132503030849709) (lf 1835109) (lf 132503030849709) (lf 132503030849709)) (lf 13691871370) (lf 130857454813350)) (node (node (lf 270361) (lf 3178789) (lf 270361) (lf 270361)) (lf 16443220149) (lf 123709085524113) (lf 132507057627309)) (node (node (lf 1482925) (lf 3187075) (lf 1482925) (lf 1482925)) (lf 1414163272303001626) (lf 14899789974) (lf 1666395641519816754)))))
set_option maxRecDepth 65536 in
private def p1091097 : Prog := (q (q (q (q (q (q (q (q (w 0x96a132c27d04c9 0x15213ec26704ee 0x28405942d9808a 0xb76030828485b7) (w 0x34a16fc13302fd 0x73411140d381ae 0x9c613b827085c3 0x9b2128c25104d5)) (q (w 0x45416442778502 0xa6c00542e3855a 0x6240c2812a8537 0x94e12982668313) (w 0x1602580050091 0x1260da81b70475 0x972025c25104b1 0x6dc11e425184aa))) (q (q (w 0x93c1304255836a 0x854113424f80f6 0x97610a820c84b3 0x88a130c28104e5) (w 0x9c412d4267842a 0x9aa0a8c15105cb 0xada132c0b504ca 0x82a135c2930086)) (q (w 0x15a173c1b1036e 0x5ea174c0b504fa 0x2c40ea416b82d6 0x25c06342eb814e) (w 0x97c13f824c818f 0x9e2000c07b0002 0xa04131407b8502 0x71c0f9424d84da)))) (q (q (q (w 0x8a406e822084bf 0x32c00042638446 0x57409540018192 0x32e06880ec8193) (w 0x3b60d281450345 0x65e0cb81250331 0x89a0ccc1770415 0x95a04cc2230132)) (q (w 0x4cc0e1426d8502 0x12c02b41c3826e 0x52c0f1404b81c6 0x78e0e281f881c7) (w 0x9ca13cc04500a5 0x60413c826d84da 0x55c0644273808a 0x4ec02181808193))) (q (q (w 0x7cc05780e284f3 0x8b411d40e383f2 0xa06068820c84ff 0x682176c1ef0445) (w 0x6820a3c14b028e 0x8cc12542ef85da 0x67415042f183d6 0xbd60e2822285e7)) (q (w 0x3aa17bc21504fd 0x5c09f42f981ea 0x9fa00bc1d303a2 0x6740d0413f830a) (w 0x9fe0e281f283a7 0xbee00e815100a9 0x24206ac07701a9 0x6dc110409180e6))))) (q (q (q (q (w 0x6ae03c81aa8443 0x34a0f0c1b503c1 0x6bc10940d380ee 0x1c603881a6835f) (w 0x2a039c0730015 0x1d4005407980f2 0x1de03b800a80eb 0x2a0d3c29f0015)) (q (w 0xc042400b853a 0x1e00380848007 0x1c2004c0090109 0x6aa038c1ad023e) (w 0x67417840858362 0x6ae130826e823f 0x1de003800300ed 0x6620abc1570549))) (q (q (w 0xb9402a419982e6 0x79c125415382a6 0x5e40dc8222835b 0x84e0b981770332) (w 0x98611f80b103c1 0x85c17a413f827e 0xa760e280e284df 0x4fa14fc185054d)) (q (w 0xa7c153822d04de 0x47c151812b042e 0xa760f3829c827f 0x47c1518189054a) (w 0x55c0d0813f02ae 0x1ca08fc19d027e 0x6740d1400d801a 0x86c130823a80e7)))) (q (q (q (w 0x63c0c8812a827f 0x5e4014816e82af 0x71c0de402982fe 0x6f20e3c12f03ce) (w 0x6a40e34261825e 0x4d409981f2838f 0x7dc09b81f4853f 0x7460d481d085e3)) (q (w 0x5a17ec12f02f1 0x50e0d481d10286 0xa2098c13102fd 0x4aa0e8c123025e) (w 0x72413042ff839a 0x4c601d813084c3 0x71417a817704c5 0x764175824084c7))) (q (q (w 0x25407280908603 0x3e0bf81c1001e 0x24610e80f10449 0x39610e8111047d) (w 0x89a0ddc1bb02f9 0x46412041c181e2 0xc1611781d90607 0x73c0fa80970451)) (q (w 0xc260eb81e5060f 0xc2e0f5822f0495 0x14a0e0c2190381 0x3440824053806a) (w 0x864067820e820b 0x8660ee823c819f 0xc3610a81c90445 0x4aa187c0c503ed)))))) (q (q (q (q (q (w 0x48c0ca413f827e 0x72c07c82288623 0xc4e0e481888397 0xbd201ac0350095) (w 0x6240e681f30472 0xa9c15082a30342 0x86c17a404b854a 0xa8c18bc0c9062b)) (q (w 0xa8415382a50096 0x12c0f382a48097 0x61c095404b85e6 0xac08142a18316) (w 0x10c02a402b820e 0x5060a081648547 0x8fc11e814b0329 0x38606680e082cb))) (q (q (w 0x89c04c80db01f5 0x8c410a8280854b 0x764089823c8503 0x34c06b81b300ee) (w 0xbc11380990446 0x35e10a820d0416 0x69a106c0970449 0x69e16780070006)) (q (w 0x32153c1ab029d 0xac05c80b70026 0x5cc0b7400d820e 0xae06481f88027) (w 0x66a05bc13b0299 0x8f205cc1a301da 0x48c0cd40ed842a 0x2140df414d8242)))) (q (q (q (w 0x5640af812a85e7 0x5140c481948633 0x97a18dc17702ae 0xc6c120431d83ce) (w 0x79c0fa431b847a 0x9fa18fc0ab038a 0x3240d0427f83ce 0x21404a81be8643)) (q (w 0x8540e783090452 0x89204ac1e70132 0x6fe10e824301b6 0x4aa0c0c13b0301) (w 0x5dc05c422582c2 0x4aa191c2470346 0x46412143258392 0x8b412e432782ae))) (q (q (w 0x81c01780d484bb 0x4940b3402f81b2 0x78412140d58246 0x14a06cc125030a) (w 0x8b4076405380b6 0x4960f6824a81db 0xfa103c21f0255 0x4a018c0f70062)) (q (w 0x8c40724013805a 0x1de0048076807f 0xc0206bc22d01ad 0x20419340e5845e) (w 0x7ac1198142843f 0x78605481e08287 0x8a200bc1b5002d 0x2140de41eb838a))))) (q (q (q (q (w 0x3a601b80e8810b 0x902081c2350205 0x2403c41bd83ba 0x92e0d88003000e) (w 0x40a0bac1750441 0x3cc125410381a2 0x3ec113422181e2 0x2400180748603)) (q (w 0xc9e09d82b680eb 0xa6a139c13b04e5 0xa6e00380090006 0x2ce059827d05b1) (w 0x69a13ec2c10535 0x6c05941a78012 0xa6e10e82c88037 0xca60db81b30445))) (q (q (w 0x91c0d182370645 0x83e068820e8647 0x55a00dc0a10035 0xcae0ee824105e2) (w 0x6ba196c26d04f1 0x73c114417182e2 0x73401541af81f2 0x8b410a823e8057)) (q (w 0xcc611c8222865f 0x27c04580890001 0x5c41004001813a 0x1c613d807103fe) (w 0x1c2045c1a901ad 0x7940fb407184ea 0x994070409f83ae 0x7e40ef82fe81af)))) (q (q (q (w 0x56c11240e183ee 0xc6a0efc0e102e3 0x7c16c41ff85e2 0x1a603481a28403) (w 0x28416d824d0201 0x2a60548106844b 0x1d2126c0b1063d 0x3dc1134075800e)) (q (w 0x2641254265843a 0x11a12ec21504ba 0x9f2023c009000e 0x69a13ac1130222) (w 0x44c05441a7859e 0x7fc07040a9848e 0x41c10c80a50436 0x92412381130152))) (q (q (w 0x91c08981bc814b 0x4a40ca80488153 0xaea024c247024e 0x9f2070c2950086) (w 0x8a2083c1af03ba 0x73405282f1018e 0x41c120804d02ae 0x9241238265058a)) (q (w 0xb2403681150582 0x7dc0ad8194809b 0x8640ee80c50436 0x1b612482470152) (w 0x91c03a80470211 0x9f413a806c808f 0x18c13282c5035e 0x9f2026c2c9009a))))))) (q (q (q (q (q (q (w 0x2a61248107061e 0x75404f82f10281 0x27e124824703ae 0x6ea063c07704b9) (w 0x8a411380eb005e 0xbe01b80f501d2 0x434163824f00e1 0x22400080ff0116)) (q (w 0xad414c82bf0552 0x6164809d0586 0x21c000803705f1 0x9dc03d8253016a) (w 0x95c12d801b0166 0xa140228201017a 0x16400f82ad056e 0x53a000c04d0096))) (q (q (w 0x754054813902aa 0x91c13281070612 0xb2416280718492 0x40404d80a10586) (w 0x95c12d827704e2 0x9ac00f8201021e 0x18c15682b70526 0x13402580590002)) (q (w 0x11e03b80468003 0xc40088207044d 0x440c8823e8023 0x91c07b821d022e) (w 0x4ac0e682288023 0x91c195806c8063 0x3e4018404d8492 0x90413e818f0322)))) (q (q (q (w 0xa4c02082e3014a 0xb0412382a300aa 0xc6a018c107055a 0x9fc13a80418386) (w 0x94c05a80870396 0x994083803104b6 0xb041248247058a 0xc6156801f056e)) (q (w 0x904054816102ad 0x441628107035e 0x17416e829305c6 0x4616082470062) (w 0x99413a804d04f9 0xb1414282c1035e 0xb2400880bb017a 0x6156804b0002))) (q (q (w 0x9a408d825105b1 0x9fa008c0b501ae 0xb1c00880870082 0x994162810701da) (w 0xadc1608249048e 0x1c2008c2a9003e 0x27c02e82a305ca 0x46405580a70526)) (q (w 0x994162830904fa 0x4408582250586 0xbc15b8045003e 0xb2400080fd0096) (w 0x41c0ff80a88023 0x9241238265035e 0xa1405d82c50582 0xc9c161402f817a))))) (q (q (q (q (w 0x5541388071029e 0x9f4054825b014e 0x47413281af05b2 0x2f41628285005e) (w 0x7c00082c90022 0x2a000c04b056e 0xb3400380030012 0xa5c00f82a28007)) (q (w 0xacc05082d2800f 0x4611a820e8013 0xaa017c235019d 0x2040ef402b8246) (w 0x106040832a8063 0x102018c0c50061 0x16c14b40418232 0xbf4095404d851e))) (q (q (w 0x16e0d580b680ab 0x7ca031c1990325 0x842036c1b3036a 0x85c0b4822701a6) (w 0x854152832e80e3 0x5cc0bb821080ef 0xabc02d818080f7 0x80c0bc405b8556)) (q (w 0x91c09b81330446 0x22e036829c8113 0x67c1168233048a 0x26c11682d48137) (w 0xb4c13982bc8137 0x18402e8282813b 0x1c4013807a80c3 0x5e411a82230372)))) (q (q (q (w 0xc8c123817302f6 0x91c116809b0172 0xa44021805a804f 0x13404e40438556) (w 0xcc0218027006e 0x5cc0bc817b025a 0x26c0d280b902aa 0x8cc11682470306)) (q (w 0x7341504027846a 0xde0cf806d01c6 0x10e15c82730595 0x4bc0bc820904c1) (w 0x60c01980430542 0x1640138245048e 0x4d415040438466 0x5fc10183290446))) (q (q (w 0x9c123804302f6 0x22419482a08087 0x9c1238043034a 0x741538180804f) (w 0xb2c14380450276 0x55406481630572 0x10c01b81a48087 0xaca01bc1870306)) (q (w 0xb2411a822d004e 0x6640cd4027845a 0x1360a181a90296 0xca413780430539) (w 0x16e013804d0306 0x2414580bd0165 0x164033801f057a 0x10c0f481a50096)))))) (q (q (q (q (q (w 0x67407e8183006e 0x6c400b4009830e 0x5c0e382a0802f 0x9c0c5800903ca) (w 0x9bc0c9400980b6 0x79c004808b028a 0x6a40a58062802f 0x2401380170286)) (q (w 0x5e17380548013 0x62c19483250445 0x6e41054037830e 0x84a021c1790446) (w 0x7b41304055833a 0xb52007c229001e 0x17414940098012 0x176090831080b7))) (q (q (w 0xc4a031c1c50589 0x1b610a82230652 0x1b410a80630445 0xcb400340098012) (w 0x49408f829705a6 0x1640ce814d0306 0x2e415e8027032e 0x65c0ce802700aa)) (q (w 0x32a003c027009a 0x3a01dc08f0076 0x81415081c9025e 0x62c01b80170652) (w 0x39a007c19d030e 0x5e0688221011a 0x9c003800f0591 0xbc04c8300800f)))) (q (q (q (w 0x1a007c17302ee 0x2600482ad00da 0x59413a82150131 0x1b410a8009001e) (w 0x31a017c027000e 0x10c0b981650226 0xca412c809901ee 0x24013806d005e)) (q (w 0x11a017c007042a 0x59408881130132 0x12410a8027001e 0x2bc006400f833a) (w 0x11c08980a301da 0x3c13280010132 0xbc124819d0092 0x1c10a8009004e))) (q (q (w 0x9541868156801b 0x9c004800d022a 0x54081400d800e 0x5c125400f820a) (w 0x1e400781110226 0x440b682810076 0x1c0068009042a 0x58c0304009804e)) (q (w 0x69a006c059034a 0x88c114821d012e 0xac12f81cd015e 0x6240e9400f859e) (w 0x74a007c2cf001e 0x3e00782cf04c6 0xb5c00782cf062d 0x3240e9400f83ce))))) (q (q (q (q (w 0x46007826f0652 0x1e0088007001d 0x5d2007c01d00ad 0x4617a81eb01ba) (w 0x78a00ac03902d5 0x4cc042401783ce 0x37c06d8226804f 0xbe12483068057)) (q (w 0x8f201bc27f0589 0xb24123829b0056 0xbe01782c48057 0x92417480870385) (w 0x940274039803a 0xcc0be801302de 0xa7c02e806f0072 0x90418d804b0002))) (q (q (w 0x2ec05580ad017e 0xa1410a8249048e 0xac017827d05ba 0xdc164821b02e2) (w 0x53a000c2c1058a 0x96c1618271064e 0xc6c0a082a305d6 0x402082f10526)) (q (w 0xa1415b82dd003a 0x924123821b02e2 0x9f40aa82c50582 0xac1648037005e) (w 0x4126823c8003 0xb14015802f04fa 0xbb4000c2c9048e 0x9c0954013858a)))) (q (q (q (w 0x7bc009821b042a 0x75c0ed81b50492 0x4e1648001058a 0x9240e7820d03f1) (w 0xae132827c804f 0x9b4029402f835e 0xadc149826b04f2 0x8fc15481570306)) (q (w 0x88c06d80f1039a 0xb0c14d8247044e 0x774017828d03ae 0xb2400081b5058a) (w 0x85404982f2805f 0x9f40e7802703f2 0x4c0eb8249005e 0xb2400082c503ba))) (q (q (w 0x5440074001833a 0xcc096800f803a 0x164008817b02f2 0x554000800703fa) (w 0xb2416a81630516 0x4413180728023 0xb2400381fd05a2 0x98c0d0401185aa)) (q (w 0xb4400381fd0022 0x1e00082c905aa 0xb74142801b0585 0xa9403f80d88023) (w 0x20413e401381f6 0x1d200dc08300fa 0x89c06d8099014e 0x89a013c1e10486)))))))) (q (q (q (q (q (w 0x418580990026 0x4e003821b058a 0xbe14d80f70455 0x9f201bc0c504f9) (w 0x7c405f80c1037e 0x68a01cc2c5000e 0x74201dc18d00ce 0x2600081890012)) (q (w 0xa40bf803d04b1 0x35407082fb025a 0x1c03480650512 0x68c02c81a102aa) (w 0xac201ec2c50002 0xbec0288045022a 0x5bc012802d00d6 0x59c0a3814905ee))) (q (q (w 0x55400382df02f6 0xf415d81a300b2 0xb140d080d50512 0xcc00740258002) (w 0x6840aa8289004a 0xb1400081a300b2 0x8fc0898002801f 0x960038231007e)) (q (w 0x4fc06d81d90005 0xb6003823f0476 0x5409880190015 0x8bc009813d004e) (w 0x2640128005005a 0x56418c821b044e 0xec011802102be 0x68c0d082cd000e)))) (q (q (q (w 0xa002c2c50002 0x1dc0e080f30162 0xa412c82f7065e 0x1406a800f025a) (w 0x40d08007007a 0x241624003858a 0xe0038003059a 0x1613f81b70191)) (q (w 0x68411c831d0311 0x1c18a81708013 0xa005c0030036 0xa14061800b002e) (w 0xc00f801d0096 0x7414381888017 0x88a007c15d02c6 0xca40c481cd0012))) (q (q (w 0xa1c18b4009801e 0x240d08163003a 0xc00380010016 0x2e19881fa8013) (w 0xa32007c1dd0605 0x254001401380be 0x6340064015800e 0xc00380010346)) (q (w 0xdc005400d80b2 0x55c0e68161005e 0x6c00a8003000e 0x34009805b05ba) (w 0x3c12281f48017 0x5e13e81dd018a 0x540018007005e 0x34009805b05ba))))) (q (q (q (q (w 0x86c01840198016 0x774007821f048a 0x2c00c81cd0056 0x3416e805b0026) (w 0x2e00a8003000e 0x88a006c1c50005 0x3400b80138536 0x5e00a8003000e)) (q (w 0x2ec01c80110095 0x8c40f981f5055a 0x774182800f048a 0xc003801304fa) (w 0x71400b82b7002a 0x4b4014400f8006 0x34133800102a6 0x24007826b000e))) (q (q (w 0x794072400f8016 0x3c09c813b0586 0xc00382230436 0xd2007c00d056e) (w 0xaa415680ef019a 0x24401f822b051a 0x3c13e829b005e 0x1c0068267058e)) (q (w 0x2600580150012 0x6b2005c2f50005 0x2c00182370002 0x4aa004c009000e) (w 0x6d4190823905c2 0x614177400b83b6 0x1c00180090436 0xc004800b0002)))) (w 0x12000c001000e 0x1c00082f5062a 0x30012 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1091097 : (runProg 5 (evenMask 217) (s1091097,get4 s1091097 0) p1091097).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h15 h31 h32 h39 h55 h64 h79 h95 h96 h97 h107 h108 h109 h115 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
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
  have u51 := (R u115 Z2594 115)
  have u123 := (R u124 (R u115 (R u107 Z3052 107) 115) 124)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u61 := (R u64 (R u63 Z3232 63) 64)
  have u59 := (R u64 (R u63 Z3233 63) 64)
  have u47 := (R u64 (R u63 Z3235 63) 64)
  have u62 := (R u64 (R u63 (R u32 Z3268 32) 63) 64)
  have u56 := (R u64 (R u63 (R u32 Z3273 32) 63) 64)
  have u48 := (R u64 (R u63 (R u32 Z3274 32) 63) 64)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1091097 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z2938 u59 59) u61 61),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u82 Z912 82),Z3875,(R u82 Z912 82),(R u82 Z912 82)⟩,(R (R Z1471 u31 31) u61 61),(R (R Z2300 u47 47) u61 61)⟩,⟨⟨Z388,Z3016,Z388,Z388⟩,⟨Z1038,(R Z4025 u48 48),Z1038,Z1038⟩,(R u98 Z1735 98),(R (R Z2482 u108 108) u128 128)⟩,⟨⟨Z618,(R Z3227 u128 128),Z618,Z618⟩,⟨Z1215,(R Z4134 u48 48),Z1215,Z1215⟩,(R u98 Z1932 98),(R (R u115 Z2644 115) u123 123)⟩,⟨⟨(R u32 (R u15 Z785 15) 32),Z3496,(R u32 (R u15 Z785 15) 32),(R u32 (R u15 Z785 15) 32)⟩,(R (R Z1363 u31 31) u59 59),Z2056,Z2802⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2955,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z922,(R Z3914 u56 56),Z922,Z922⟩,(R Z1499 u95 95),Z2369⟩,⟨⟨(R u65 Z447 65),(R (R u124 (R (R Z3122 u108 108) u123 123) 124) u128 128),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u82 Z1109 82),(R Z4041 u48 48),(R u82 Z1109 82),(R u82 Z1109 82)⟩,(R u98 Z1742 98),(R u115 Z2525 115)⟩,⟨⟨(R (R Z667 u79 79) u109 109),(R u127 Z3260 127),(R (R Z667 u79 79) u109 109),(R (R Z667 u79 79) u109 109)⟩,⟨Z1236,(R (R Z4140 u48 48) u62 62),Z1236,Z1236⟩,(R u98 Z1944 98),(R u124 (R u115 Z2681 115) 124)⟩,⟨⟨Z821,Z3542,Z821,Z821⟩,(R (R Z1390 u95 95) u123 123),(R u107 Z2093 107),(R u127 Z2841 127)⟩⟩,⟨⟨⟨Z185,(R Z2962 u123 123),Z185,Z185⟩,⟨Z964,Z3945,Z964,Z964⟩,Z1533,Z2375⟩,⟨⟨Z497,(R u127 Z3154 127),Z497,Z497⟩,⟨(R u82 Z1120 82),(R Z4061 u56 56),(R u82 Z1120 82),(R u82 Z1120 82)⟩,(R u115 (R u107 Z1792 107) 115),(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨Z722,Z3333,Z722,Z722⟩,⟨Z1274,(R Z4152 u62 62),Z1274,Z1274⟩,(R (R (R u39 Z1983 39) u47 47) u55 55),Z2747⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z3684,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,(R u124 Z1424 124),(R u34 Z2125 34),Z2904⟩⟩,⟨⟨⟨Z244,(R u124 Z2995 124),Z244,Z244⟩,⟨(R u82 Z1011 82),(R Z3999 u48 48),(R u82 Z1011 82),(R u82 Z1011 82)⟩,Z1546,(R Z2379 u109 109)⟩,⟨⟨(R u107 Z554 107),Z3220,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1179 u95 95),(R Z4126 u109 109),(R Z1179 u95 95),(R Z1179 u95 95)⟩,Z1852,(R u115 Z2623 115)⟩,⟨⟨Z777,Z3463,Z777,Z777⟩,(R u82 Z1323 82),Z2052,Z2788⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z3835,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R u124 Z1440 124),(R (R (R u107 Z2217 107) u108 108) u123 123),(R Z2910 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2944,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u82 Z914 82),Z3896,(R u82 Z914 82),(R u82 Z914 82)⟩,(R Z1495 u95 95),Z2329⟩,⟨⟨Z394,(R (R u124 (R (R Z3118 u108 108) u123 123) 124) u128 128),Z394,Z394⟩,⟨Z1051,Z4027,Z1051,Z1051⟩,(R u98 Z1736 98),(R (R Z2484 u108 108) u128 128)⟩,⟨⟨(R u15 Z622 15),(R Z3229 u128 128),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1218,(R Z4136 u48 48),Z1218,Z1218⟩,(R u98 Z1936 98),(R (R u115 Z2645 115) u123 123)⟩,⟨⟨Z814,Z3538,Z814,Z814⟩,(R (R Z1364 u31 31) u59 59),Z2057,Z2804⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z2959 u123 123),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z934,(R Z3917 u62 62),Z934,Z934⟩,Z1500,Z2370⟩,⟨⟨(R u65 Z449 65),(R (R u124 (R Z3123 u108 108) 124) u128 128),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u82 Z1113 82),(R Z4055 u109 109),(R u82 Z1113 82),(R u82 Z1113 82)⟩,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2539 u97 97)⟩,⟨⟨(R (R Z668 u79 79) u109 109),(R (R u127 (R (R Z3263 u95 95) u123 123) 127) u128 128),(R (R Z668 u79 79) u109 109),(R (R Z668 u79 79) u109 109)⟩,⟨Z1247,Z4144,Z1247,Z1247⟩,(R u98 Z1948 98),(R u124 (R u115 Z2682 115) 124)⟩,⟨⟨(R (R Z824 u79 79) u96 96),Z3575,(R (R Z824 u79 79) u96 96),(R (R Z824 u79 79) u96 96)⟩,(R (R Z1392 u95 95) u123 123),(R u107 Z2094 107),(R u127 (R u115 Z2843 115) 127)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z2991 u60 60) u62 62),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u82 Z997 82),(R Z3952 u48 48),(R u82 Z997 82),(R u82 Z997 82)⟩,Z1535,(R Z2376 u109 109)⟩,⟨⟨Z512,(R u127 Z3161 127),Z512,Z512⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z4064 u62 62),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,(R u98 Z1826 98),(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z3335,(R (R (R u15 Z747 15) u31 31) u47 47),(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨Z1282,(R Z4161 u62 62),Z1282,Z1282⟩,(R (R (R u39 Z1984 39) u47 47) u55 55),Z2748⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z3735,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R u124 Z1429 124),(R u98 Z2148 98),(R Z2906 u128 128)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R u124 Z3003 124),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1023,(R Z4000 u48 48),Z1023,Z1023⟩,(R u64 (R u32 Z1625 32) 64),(R Z2380 u109 109)⟩,⟨⟨(R u107 Z558 107),(R Z3224 u128 128),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1182,(R (R Z4129 u56 56) u109 109),Z1182,Z1182⟩,(R u39 Z1866 39),(R u115 Z2630 115)⟩,⟨⟨(R u15 Z778 15),Z3464,(R u15 Z778 15),(R u15 Z778 15)⟩,(R u82 Z1325 82),Z2053,Z2793⟩,⟨⟨(R u18 (R Z900 u2 2) 18),Z3849,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,(R Z1441 u96 96),(R (R (R u107 Z2219 107) u108 108) u123 123),(R Z2911 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2946,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z3909 u48 48),(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,(R Z1496 u95 95),Z2367⟩,⟨⟨(R u65 Z441 65),(R (R u124 (R Z3119 u123 123) 124) u128 128),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u82 Z1103 82),(R Z4030 u56 56),(R u82 Z1103 82),(R u82 Z1103 82)⟩,(R u98 Z1739 98),(R (R Z2486 u108 108) u128 128)⟩,⟨⟨(R u15 Z634 15),(R u127 Z3254 127),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1224,(R (R Z4137 u48 48) u56 56),Z1224,Z1224⟩,(R u98 Z1942 98),(R u124 (R u115 Z2678 115) 124)⟩,⟨⟨Z816,Z3539,Z816,Z816⟩,Z1375,(R Z2059 u103 103),(R u127 Z2834 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z2960 u123 123),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u115 Z952 115),(R Z3931 u48 48),(R u115 Z952 115),(R u115 Z952 115)⟩,(R u32 Z1501 32),Z2371⟩,⟨⟨(R u65 Z450 65),(R u127 Z3151 127),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u82 Z1114 82),(R Z4056 u48 48),(R u82 Z1114 82),(R u82 Z1114 82)⟩,Z1746,(R u34 (R u18 Z2551 18) 34)⟩,⟨⟨Z701,Z3317,Z701,Z701⟩,⟨Z1248,(R Z4146 u56 56),Z1248,Z1248⟩,(R (R (R u39 Z1979 39) u47 47) u55 55),(R u124 Z2690 124)⟩,⟨⟨(R (R Z827 u79 79) u96 96),Z3591,(R (R Z827 u79 79) u96 96),(R (R Z827 u79 79) u96 96)⟩,(R (R Z1393 u95 95) u123 123),(R u107 Z2106 107),(R u127 (R u115 Z2850 115) 127)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R u124 Z2992 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u82 Z998 82),(R Z3957 u56 56),(R u82 Z998 82),(R u82 Z998 82)⟩,Z1536,(R Z2377 u109 109)⟩,⟨⟨(R u15 Z518 15),(R u127 Z3163 127),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z4085 u48 48),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,(R u98 Z1828 98),(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z3337,(R (R (R u15 Z748 15) u31 31) u47 47),(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨Z1286,(R (R Z4164 u56 56) u62 62),Z1286,Z1286⟩,Z2011,Z2750⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z3774,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,(R u124 Z1430 124),(R u98 Z2151 98),(R Z2907 u128 128)⟩⟩,⟨⟨⟨(R u39 (R u15 Z309 15) 39),(R u124 Z3004 124),(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,⟨Z1025,(R Z4010 u56 56),Z1025,Z1025⟩,(R u64 (R u32 Z1626 32) 64),(R u127 (R u107 Z2414 107) 127)⟩,⟨⟨Z597,(R Z3225 u128 128),Z597,Z597⟩,⟨(R u32 Z1190 32),(R (R Z4132 u62 62) u109 109),(R u32 Z1190 32),(R u32 Z1190 32)⟩,(R (R (R Z1899 u97 97) u103 103) u109 109),(R (R u115 Z2641 115) u123 123)⟩,⟨⟨(R u32 (R u15 Z780 15) 32),Z3465,(R u32 (R u15 Z780 15) 32),(R u32 (R u15 Z780 15) 32)⟩,(R u82 Z1329 82),Z2054,Z2794⟩,⟨⟨(R u82 Z909 82),Z3861,(R u82 Z909 82),(R u82 Z909 82)⟩,Z1447,(R (R (R u107 Z2220 107) u108 108) u123 123),Z2912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z2948,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,Z3911,Z917,Z917⟩,(R Z1497 u95 95),Z2368⟩,⟨⟨(R u65 Z446 65),(R (R u124 (R (R Z3120 u108 108) u123 123) 124) u128 128),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u82 Z1107 82),(R Z4033 u62 62),(R u82 Z1107 82),(R u82 Z1107 82)⟩,(R u98 Z1740 98),(R Z2511 u51 51)⟩,⟨⟨(R (R Z666 u79 79) u109 109),(R u127 Z3255 127),(R (R Z666 u79 79) u109 109),(R (R Z666 u79 79) u109 109)⟩,⟨(R Z1229 u96 96),(R Z4138 u48 48),(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R u98 Z1943 98),(R u115 Z2679 115)⟩,⟨⟨Z818,Z3540,Z818,Z818⟩,(R (R Z1389 u95 95) u123 123),(R Z2060 u103 103),(R u127 (R u115 Z2837 115) 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z2961 u123 123),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u115 Z963 115),(R Z3939 u62 62),(R u115 Z963 115),(R u115 Z963 115)⟩,(R u32 Z1503 32),Z2374⟩,⟨⟨(R u65 Z452 65),(R u127 Z3152 127),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u82 Z1115 82),Z4060,(R u82 Z1115 82),(R u82 Z1115 82)⟩,(R u115 (R u107 Z1780 107) 115),(R u34 (R u18 Z2561 18) 34)⟩,⟨⟨Z718,Z3328,Z718,Z718⟩,⟨Z1268,Z4148,Z1268,Z1268⟩,(R (R (R u39 Z1982 39) u47 47) u55 55),(R u124 Z2691 124)⟩,⟨⟨(R (R Z828 u79 79) u96 96),Z3682,(R (R Z828 u79 79) u96 96),(R (R Z828 u79 79) u96 96)⟩,Z1394,(R (R Z2115 u97 97) u109 109),Z2897⟩⟩,⟨⟨⟨(R u65 Z239 65),(R u124 Z2994 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u82 Z1007 82),(R Z3960 u62 62),(R u82 Z1007 82),(R u82 Z1007 82)⟩,Z1545,(R Z2378 u109 109)⟩,⟨⟨(R u107 Z548 107),Z3209,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1177 u95 95),(R (R Z4124 u48 48) u109 109),(R Z1177 u95 95),(R Z1177 u95 95)⟩,(R u98 Z1837 98),(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z3462,(R (R (R u15 Z749 15) u31 31) u47 47),(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨(R u82 Z1316 82),(R Z4166 u62 62),(R u82 Z1316 82),(R u82 Z1316 82)⟩,Z2051,Z2781⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z3830,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,(R u124 Z1436 124),(R u98 Z2160 98),(R Z2909 u128 128)⟩⟩,⟨⟨⟨(R u39 (R u15 Z320 15) 39),(R u124 Z3007 124),(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1037,Z4012,Z1037,Z1037⟩,(R u34 (R u1 Z1669 1) 34),Z2476⟩,⟨⟨(R Z617 u108 108),(R Z3226 u128 128),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1212,(R Z4133 u48 48),Z1212,Z1212⟩,(R (R (R Z1900 u97 97) u103 103) u109 109),(R (R u115 Z2642 115) u123 123)⟩,⟨⟨(R u32 (R u15 Z783 15) 32),Z3488,(R u32 (R u15 Z783 15) 32),(R u32 (R u15 Z783 15) 32)⟩,(R u82 Z1332 82),Z2055,Z2795⟩,⟨⟨(R u82 Z910 82),Z3866,(R u82 Z910 82),(R u82 Z910 82)⟩,(R (R Z1470 u31 31) u61 61),(R (R (R u107 Z2221 107) u108 108) u123 123),(R (R Z2934 u59 59) u61 61)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1091097 ok1091097)
