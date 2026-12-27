import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit123444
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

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
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 131955623329876) (lf 548883) (lf 548883)) (lf 1387141674337476628) (lf 121510599237829) (lf 1693419987324829752)) (node (lf 963857191877664914) (lf 35738221977645) (lf 53332555816989) (lf 3350935)) (node (lf 35736342732825) (lf 11806208974138999439392) (lf 9445746397716005191840) (lf 3318163)) (node (lf 10994736874783114616866) (lf 120410416439491) (lf 69826572574823) (lf 102266661453876))) (node (node (node (lf 1679533) (lf 139652607492186) (lf 1679533) (lf 1679533)) (lf 66524279136309) (lf 14967054551) (lf 13946306041454304903226)) (node (lf 7969822190145161560200) (lf 139101174472877) (lf 123709890928845) (lf 3260687)) (node (lf 2885984291) (lf 46734412161093) (lf 66527500754985) (lf 3441009)) (node (lf 7315267629) (lf 14832738507) (lf 140203907735727) (lf 123157516910646))) (node (node (node (lf 1220629) (lf 136354877866086) (lf 1220629) (lf 1220629)) (lf 106115288719513) (lf 66526963769417) (lf 17249067247)) (node (lf 981886983818403986) (lf 35738356211743) (lf 69825498701903) (lf 3457321)) (node (lf 56628540153895) (lf 56630687899719) (lf 1117024664621220008) (lf 3359103)) (node (lf 7449468967) (lf 14027448519) (lf 141303419363561) (lf 128655343566906))) (node (node (lf 117110136348821) (lf 9150449853405433495704) (lf 9150593986187843240088) (lf 141304224751857)) (node (lf 14832345237) (lf 140200551866551) (lf 8265145767599913156766) (lf 3342661)) (node (lf 128104984289447) (lf 128107132035269) (lf 139104396091627) (lf 138548666662936)) (node (lf 11215908654132681343016) (lf 12396716465226540220488) (lf 9445818463007429755056) (lf 139650862661696)))) (node (node (node (node (lf 1597603) (lf 119861129461846) (lf 1597603) (lf 1597603)) (lf 103366442524820) (lf 120960776315076) (lf 16712016089)) (node (lf 18143619768341) (lf 106115557187765) (lf 68725987057749) (lf 3547567)) (node (lf 10625756950164884652056) (lf 9445602264933595545760) (lf 61029808136231) (lf 3490145)) (node (lf 129204227498147) (lf 981897982156300482) (lf 69826572574767) (lf 1474612))) (node (node (node (lf 1433759) (lf 131956428636256) (lf 1433759) (lf 1433759)) (lf 66524279136297) (lf 66526426882133) (lf 141304224653533)) (node (lf 102815008792731) (lf 7084401006900703232156) (lf 139103322218653) (lf 3195157)) (node (lf 1351717) (lf 117111747289283) (lf 66527500509225) (lf 3375481)) (node (lf 11611234469) (lf 15906513101) (lf 140203773485231) (lf 131953610063926))) (node (node (node (lf 46732801187861) (lf 136355146301546) (lf 46732801187861) (lf 46732801187861)) (lf 106115288703129) (lf 123709622509781) (lf 141304358887615)) (node (lf 6241394717) (lf 69823216705591) (lf 69825364418591) (lf 3391797)) (node (lf 96218610196643) (lf 113812943986883) (lf 130857723322570) (lf 100065759117336)) (node (lf 12819243183) (lf 14966972619) (lf 132507191877809) (lf 139650460008506))) (node (node (lf 1237015) (lf 105016045559979) (lf 122610379350219) (lf 141304224686273)) (node (lf 2214846487) (lf 140200551833759) (lf 53332690051153) (lf 3457353)) (node (lf 128104984289445) (lf 128107668971721) (lf 139104127639725) (lf 102265856147496)) (node (lf 132503030849709) (lf 123709085556937) (lf 2039991) (lf 1638472)))) (node (node (node (node (lf 110512261243017) (lf 128657222615126) (lf 110512261243017) (lf 110512261243017)) (lf 34638307581975) (lf 120960574849172) (lf 1024091)) (node (lf 101715631349909) (lf 103916399665325) (lf 123709890977997) (lf 3195149)) (node (lf 123708011454621) (lf 4765294659) (lf 16040927463) (lf 3457383)) (node (lf 129205167055019) (lf 5436448837) (lf 110620845065368920025317422) (lf 136351522422836))) (node (node (node (lf 1204243) (lf 1884262) (lf 1204243) (lf 1204243)) (lf 66524279119913) (lf 53332287348761) (lf 140754468831452)) (node (lf 120409073885339) (lf 9298010295745849426076) (lf 1826911) (lf 3375385)) (node (lf 99517145063587) (lf 116561655931074) (lf 128108608430249) (lf 3473785)) (node (lf 15906250925) (lf 8707854109071898132676) (lf 8855513644349823500462) (lf 105565599039546))) (node (node (node (lf 99516071190675) (lf 138554572243056) (lf 99516071190675) (lf 99516071190675)) (lf 136901614280857) (lf 123709622493385) (lf 17114587327)) (node (lf 10805813403) (lf 106115691405487) (lf 140202833862875) (lf 3391803)) (node (lf 127005338427555) (lf 1035945575865450695) (lf 130857655943338) (lf 116558433779736)) (node (lf 12819226791) (lf 16040845519) (lf 141303419314385) (lf 119859653066816))) (node (node (lf 47832447000599) (lf 104466222637226) (lf 122060556427466) (lf 9482770504547611443392)) (node (lf 12819095707) (lf 9371810785588751483038) (lf 12986944728738600517664) (lf 3391829)) (node (lf 128105521160329) (lf 8560262138234951729288) (lf 1135039063399415980) (lf 117659019165736)) (node (lf 106114751766697) (lf 1008921229322191048) (lf 1892567) (lf 136352864600136)))) (node (node (node (node (lf 630829) (lf 139652339056726) (lf 630829) (lf 630829)) (lf 855785096552431766) (lf 1540282755513507862) (lf 1040443)) (node (lf 6789122479188201341064) (lf 139100906021021) (lf 139103053766869) (lf 3326221)) (node (lf 1008911880453079196) (lf 13624729795) (lf 66528037642343) (lf 3285391)) (node (lf 1417261) (lf 7315497029) (lf 140203907735787) (lf 105565330604086))) (node (node (node (lf 10134659219) (lf 2064508) (lf 10134659219) (lf 10134659219)) (lf 66524816023577) (lf 66526963769429) (lf 139104060407996)) (node (lf 120409073868947) (lf 35738356244527) (lf 53332690034719) (lf 3178785)) (node (lf 98967322140834) (lf 47833655337027) (lf 136904835670185) (lf 3195259)) (node (lf 8707709976289488486564) (lf 6375989319) (lf 13577312605488510992464) (lf 119859250413626))) (node (node (node (lf 117110136283283) (lf 139654889193596) (lf 117110136283283) (lf 117110136283283)) (lf 136901614182553) (lf 119311307448473) (lf 141304359002305)) (node (lf 10805813397) (lf 140200686117039) (lf 140202699612375) (lf 3522881)) (node (lf 89464347826477860678565896) (lf 99135754527527676485877768) (lf 62129722712109) (lf 126454038577176)) (node (lf 1450033) (lf 53331750395977) (lf 9445818464107210014896) (lf 128655746220096))) (node (node (lf 87421443301523) (lf 104466155389082) (lf 122060489179290) (lf 3195139)) (node (lf 14966841503) (lf 35738356162593) (lf 141302345490649) (lf 3473751)) (node (lf 8560118005452542083208) (lf 129206509478091) (lf 62129856929895) (lf 131952670539816)) (node (lf 864788446912544936) (lf 1744981) (lf 2039929) (lf 123159530176596))))) (node (node (node (node (node (lf 141841429446674) (lf 136353669906516) (lf 141841429446674) (lf 141841429446674)) (lf 103916265447573) (lf 121510599237781) (lf 17249018089)) (node (lf 963870386419859607) (lf 35738221977629) (lf 51133398294605) (lf 3416479)) (node (lf 53330676293661) (lf 141300197744829) (lf 9445746397716005126304) (lf 3342687)) (node (lf 102816082665643) (lf 129206509461699) (lf 62129856897103) (lf 105565196386356))) (node (node (node (lf 13691617436) (lf 1835104) (lf 13691617436) (lf 13691617436)) (lf 35737953558569) (lf 999917878962077846) (lf 2072701)) (node (lf 1269787) (lf 139101174472861) (lf 139103322218709) (lf 3293455)) (node (lf 11208532131) (lf 1459208065542299714) (lf 57731273269289) (lf 3457393)) (node (lf 4094009381) (lf 15906480331) (lf 131407411994831) (lf 1490998))) (node (node (node (lf 29138736029715) (lf 138553901154406) (lf 29138736029715) (lf 29138736029715)) (lf 136902151184567) (lf 53332287234073) (lf 17249067231)) (node (lf 1286173) (lf 69823350956087) (lf 69825498701855) (lf 3244331)) (node (lf 56628003266595) (lf 56630687883331) (lf 1925227) (lf 3383707)) (node (lf 7449600047) (lf 14966989007) (lf 132507192074449) (lf 131953878499386))) (node (node (lf 810733705035423890) (lf 1531963) (lf 9150593986187843141784) (lf 141304224751841)) (node (lf 14832607389) (lf 140200551866543) (lf 9371954918370892693662) (lf 3211591)) (node (lf 101716168335497) (lf 128107668906181) (lf 132507057873101) (lf 139648178307096)) (node (lf 11216124826914795126824) (lf 123709085573321) (lf 2089209) (lf 116561655005256)))) (node (node (node (node (lf 13020446866) (lf 123159664394326) (lf 13020446866) (lf 13020446866)) (lf 101167217803412) (lf 990910679573102740) (lf 16712016057)) (node (lf 18143619768329) (lf 106115557187757) (lf 53332555767837) (lf 3383707)) (node (lf 123708011454623) (lf 9445602264933595480224) (lf 1612349146718330950) (lf 3514795)) (node (lf 129205167038635) (lf 1053955576194228418) (lf 69826438324327) (lf 126455917625396))) (node (node (node (lf 1695903) (lf 136354475212896) (lf 1695903) (lf 1695903)) (lf 66524279136281) (lf 48934106603545) (lf 141304224653501)) (node (lf 120407194837147) (lf 9298023808194401697964) (lf 139103053717709) (lf 3277077)) (node (lf 29140078338083) (lf 117111747322053) (lf 132506789404873) (lf 3408249)) (node (lf 12684992683) (lf 14832738501) (lf 140203773452495) (lf 136351656640566))) (node (node (node (lf 10182836931263069331474) (lf 138554169589866) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 136902151184565) (lf 119311441764553) (lf 141304358756543)) (node (lf 4093878293) (lf 69823216672815) (lf 105785658228184424664121374) (lf 3359031)) (node (lf 100616656707747) (lf 118210990497987) (lf 130857723322538) (lf 102264782405656)) (node (lf 16040468655) (lf 16040714443) (lf 141303419347177) (lf 109964048269376))) (node (node (lf 47830433718291) (lf 105016045559963) (lf 122610379350171) (lf 141304224555201)) (node (lf 10805829787) (lf 7084410014100092207262) (lf 53332690051105) (lf 3178833)) (node (lf 128105521160357) (lf 8560262142083443769540) (lf 139104396091597) (lf 105564391079976)) (node (lf 106114751783081) (lf 132505178579145) (lf 2089191) (lf 126457259802696)))) (node (node (node (node (lf 11275534473) (lf 131955757547606) (lf 11275534473) (lf 11275534473)) (lf 1396149973103861798) (lf 1761367) (lf 1024059)) (node (lf 119307817394325) (lf 103916399665309) (lf 139103322218715) (lf 3244301)) (node (lf 123708011454617) (lf 5033730115) (lf 15638257831) (lf 3506535)) (node (lf 129205167022243) (lf 6241787981) (lf 110621361578709332567638062) (lf 138550545711156))) (node (node (node (lf 1543675923) (lf 1917034) (lf 1543675923) (lf 1543675923)) (lf 66524279119897) (lf 66526426882121) (lf 140754468831420)) (node (lf 102815008776339) (lf 9298023808193998979228) (lf 53332690034775) (lf 3490073)) (node (lf 99517413499043) (lf 116561924366530) (lf 136905372803273) (lf 3506553)) (node (lf 12684992677) (lf 1695823) (lf 9372026984762097385646) (lf 109963645616186))) (node (node (node (lf 117108257235091) (lf 139654083887216) (lf 117108257235091) (lf 117108257235091)) (lf 106115288604825) (lf 136904298930389) (lf 1153061708313116862)) (node (lf 10537361557) (lf 106115691405471) (lf 123710025195679) (lf 3350935)) (node (lf 1035927981531660455) (lf 1035945575865442498) (lf 1941613) (lf 117657945423896)) (node (lf 16040452263) (lf 8781650092566125297862) (lf 141303419314353) (lf 123158187999296))) (node (node (lf 47832446984211) (lf 104466222637210) (lf 122060556427418) (lf 9482761497348356702400)) (node (lf 14966579355) (lf 9371810785588483047582) (lf 12986944728738332016672) (lf 3424597)) (node (lf 6789194545579406164104) (lf 8560262142083443769480) (lf 1080994218401956012) (lf 123156577386536)) (node (lf 132503030833321) (lf 1080978823360118984) (lf 1892535) (lf 138551887888456)))) (node (node (node (node (lf 147339658756124) (lf 123159932829786) (lf 147339658756124) (lf 147339658756124)) (lf 1515577) (lf 1540279456911376406) (lf 876635)) (node (lf 7969714099905612644488) (lf 106115557138605) (lf 121510733455517) (lf 3162383)) (node (lf 1008911880453079192) (lf 111063963566275) (lf 62129454243913) (lf 3309935)) (node (lf 3288703019) (lf 7315628109) (lf 132507192090831) (lf 109963377180726))) (node (node (node (lf 10403094675) (lf 2080894) (lf 10403094675) (lf 10403094675)) (lf 106115288719541) (lf 53332287332377) (lf 2089087)) (node (lf 837756402579759250) (lf 35738356244511) (lf 53332690001999) (lf 3211553)) (node (lf 98967590576290) (lf 56629748359235) (lf 1117024664621465800) (lf 3219847)) (node (lf 1433647) (lf 7449731143) (lf 13577312605488510992432) (lf 123157785346106))) (node (node (lf 99516339658901) (lf 9150449853405433594024) (lf 123709622395033) (lf 141304358904033)) (node (lf 12684894365) (lf 140200686117023) (lf 122610245099679) (lf 3547567)) (node (lf 101716168335525) (lf 128106595147973) (lf 68727060930605) (lf 128653061865496)) (node (lf 62126769446959) (lf 62127843418185) (lf 8892402629997261095088) (lf 131954281152576))) (node (node (lf 118207768879251) (lf 1548349) (lf 1810525) (lf 3219847)) (node (lf 1318945) (lf 11806208975238779568176) (lf 141302345490593) (lf 3490135)) (node (lf 8560118009301034123400) (lf 120410282221763) (lf 69826572574827) (lf 138549740404776)) (node (lf 1080969475564880040) (lf 1531274456747122756) (lf 206716307046488) (lf 1736788))))) (node (node (node (node (node (lf 1335443) (lf 138552693194836) (lf 1335443) (lf 1335443)) (lf 103915996881045) (lf 119311307415701) (lf 17249018073)) (node (lf 963870386419851410) (lf 68723839311925) (lf 51133398294557) (lf 3449251)) (node (lf 53330676293657) (lf 106115691323553) (lf 9445746396616225063072) (lf 3375457)) (node (lf 129204361732267) (lf 129207314800843) (lf 62129856897071) (lf 109963242962996))) (node (node (node (lf 647215) (lf 126458870415456) (lf 647215) (lf 647215)) (lf 35737953558553) (lf 1777753) (lf 8389501021)) (node (lf 10404224882845128286226) (lf 139100905971885) (lf 123709890928797) (lf 3326223)) (node (lf 11476967587) (lf 112713432342723) (lf 66528037642313) (lf 3482023)) (node (lf 7315234853) (lf 14027432133) (lf 131407411994799) (lf 126456051843126))) (node (node (node (lf 46732801122323) (lf 139653412798566) (lf 46732801122323) (lf 46732801122323)) (lf 101717107875993) (lf 66526963769369) (lf 17249067199)) (node (lf 1946378261) (lf 69823350956079) (lf 52232909938767) (lf 3309873)) (node (lf 56628540137507) (lf 56630687948871) (lf 131407546245291) (lf 3441023)) (node (lf 11879702699) (lf 16040730831) (lf 132507192074417) (lf 136351925076026))) (node (node (lf 954848893111279762) (lf 4228358203) (lf 1794139) (lf 141304224751809)) (node (lf 8117414157133615939732) (lf 140200551866527) (lf 9371950412022486253726) (lf 3342663)) (node (lf 128105521160359) (lf 119310502109321) (lf 132507057873069) (lf 98967321215016)) (node (lf 97318524526761) (lf 132505178595529) (lf 2040039) (lf 117661166649416)))) (node (node (node (node (lf 1122313) (lf 1753174) (lf 1122313) (lf 1122313)) (lf 103366241058964) (lf 120960776315028) (lf 1040509)) (node (lf 84628054252200188107210772) (lf 106115557187741) (lf 105181121517887267174711324) (lf 3227913)) (node (lf 106113677893785) (lf 9445602264933327044768) (lf 1612349146718330918) (lf 3359079)) (node (lf 102816082649251) (lf 1053962173263995074) (lf 69826438291535) (lf 128654940913716))) (node (node (node (lf 1695919) (lf 138553498501216) (lf 1695919) (lf 1695919)) (lf 35737953542169) (lf 53332287348809) (lf 141304224522429)) (node (lf 102814874558611) (lf 9298023808194401697948) (lf 139103053717661) (lf 3326229)) (node (lf 1315075283132653602) (lf 954875284611965122) (lf 132506789404841) (lf 3424633)) (node (lf 15906218155) (lf 15906480325) (lf 9372026984762366017742) (lf 138550679928886))) (node (node (node (lf 10182981046451145187346) (lf 139653681234026) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 101716973658265) (lf 119311441764505) (lf 17114718431)) (node (lf 6241361941) (lf 69823216672799) (lf 123710025195735) (lf 3408183)) (node (lf 127004935774371) (lf 963883583378350274) (lf 1071986469458493610) (lf 105563317338136)) (node (lf 12819226795) (lf 14966972615) (lf 132507057856721) (lf 116561118134336))) (node (node (lf 30238650343447) (lf 103916399583387) (lf 121510733373595) (lf 141303419248833)) (node (lf 14966595743) (lf 9371810785588751548590) (lf 53332689952801) (lf 3342673)) (node (lf 101716705222793) (lf 7969930299079227113608) (lf 139104396091565) (lf 109962437656616)) (node (lf 132503030849705) (lf 132506252353741) (lf 2089175) (lf 128656283091016)))) (node (node (node (node (lf 13423018121) (lf 136353804124246) (lf 13423018121) (lf 13423018121)) (lf 1396149973103861782) (lf 52232641372183) (lf 1040491)) (node (lf 119307280490633) (lf 139100906021045) (lf 123709890977949) (lf 3260685)) (node (lf 864779649745649816) (lf 13356277955) (lf 1071984270166769830) (lf 3309933)) (node (lf 837765199746654370) (lf 7315529805) (lf 110621361574202983892762670) (lf 139650057355316))) (node (node (node (lf 1812111379) (lf 1966192) (lf 1812111379) (lf 1812111379)) (lf 35737953443865) (lf 48934106505241) (lf 140754468700348)) (node (lf 120407194820755) (lf 1564735) (lf 53332690034767) (lf 3244315)) (node (lf 99517413531813) (lf 116561924391109) (lf 136905372803241) (lf 3539321)) (node (lf 15906218149) (lf 5436465223) (lf 1974385) (lf 116560715481146))) (node (node (node (lf 99516339626131) (lf 138555109113976) (lf 99516339626131) (lf 99516339626131)) (lf 136902151184553) (lf 123709622493337) (lf 141304359002353)) (node (lf 12684861595) (lf 140200686117051) (lf 140202833862863) (lf 3375425)) (node (lf 1035927981531652258) (lf 1646665) (lf 68727060930667) (lf 123155503644696)) (node (lf 16040583343) (lf 1712209) (lf 132506789224625) (lf 1572928))) (node (node (lf 47832447049751) (lf 855787295844155546) (lf 999920078253801626) (lf 3162371)) (node (lf 12819095703) (lf 1581121) (lf 12986944727638820388896) (lf 3359063)) (node (lf 8560118009301034123428) (lf 8560262142083443753096) (lf 1135039063399170220) (lf 1376296)) (node (lf 132504104607917) (lf 1080987069898670284) (lf 1761463) (lf 139651399532616)))) (node (node (node (node (lf 1417373) (lf 1785946) (lf 1417373) (lf 1417373)) (lf 35737953558581) (lf 12617996333166656798742) (lf 876603)) (node (lf 7969822186296669536392) (lf 106115557138589) (lf 139103053766861) (lf 3211535)) (node (lf 1335331) (lf 1613893) (lf 62129454243881) (lf 3342703)) (node (lf 3288703013) (lf 14027432139) (lf 132507192090799) (lf 116560447045686))) (node (node (node (lf 10403111059) (lf 128658296356966) (lf 10403111059) (lf 10403111059)) (lf 101717107974313) (lf 66526426865737) (lf 8523604031)) (node (lf 981871590655615122) (lf 69823350956091) (lf 69825498701911) (lf 3277089)) (node (lf 98967590600869) (lf 47834058006599) (lf 1117024664621465768) (lf 3391869)) (node (lf 3288719403) (lf 7449862223) (lf 13577312605488242360368) (lf 1523770))) (node (node (lf 117108525703317) (lf 9150449853405433594008) (lf 136903761928345) (lf 141304358904001)) (node (lf 14832378013) (lf 105015911309487) (lf 140202699612367) (lf 3178821)) (node (lf 128104447402149) (lf 110514274869385) (lf 13429734148749316948012) (lf 131951596797976)) (node (lf 62126769446957) (lf 62128917192781) (lf 9445818464107209818288) (lf 136352327729216))) (node (node (lf 118209782161559) (lf 35738222026805) (lf 53332555817045) (lf 3227907)) (node (lf 35736342749209) (lf 11806208975238779568160) (lf 9445746397716005191888) (lf 3391835)) (node (lf 8560118009301034107016) (lf 129206375243971) (lf 62129856929871) (lf 139649252048936)) (node (lf 1482805) (lf 1531274456747122708) (lf 206716307046456) (lf 126458065109076))))) (node (node (node (node (node (lf 1597587) (lf 139652204838996) (lf 1597587) (lf 1597587)) (lf 103366442524836) (lf 121510330671253) (lf 17249018041)) (node (lf 1253401) (lf 68723839311917) (lf 53332555767885) (lf 3482023)) (node (lf 10625612834976808796184) (lf 9445602264933595545776) (lf 1892455) (lf 3440993)) (node (lf 102815948431523) (lf 129207314768067) (lf 69826572574799) (lf 117659824472116))) (node (node (node (lf 148439304618014) (lf 128657893703776) (lf 148439304618014) (lf 148439304618014)) (lf 66524816023607) (lf 53332287348821) (lf 1711436585126035516)) (node (lf 10404368998033204142098) (lf 139100905971869) (lf 139103322218701) (lf 3522835)) (node (lf 93469629776035) (lf 117111478853827) (lf 66528037642281) (lf 3252619)) (node (lf 11879686315) (lf 14832771277) (lf 140203773485263) (lf 128655075131446))) (node (node (node (lf 46732801155093) (lf 131957099724906) (lf 46732801155093) (lf 46732801155093)) (lf 106115288703145) (lf 66526426767385) (lf 141304358887647)) (node (lf 2214830101) (lf 69823350956063) (lf 69825364451415) (lf 3375413)) (node (lf 56628540203047) (lf 12027664488512367419458) (lf 130307900137643) (lf 92369177608216)) (node (lf 11879702695) (lf 13893198023) (lf 141303419363505) (lf 138550948364346))) (node (node (lf 954862087519248530) (lf 11584834534455803985946) (lf 12765570287955624935450) (lf 141304224686305)) (node (lf 1302559) (lf 140200551833775) (lf 1843297) (lf 3375433)) (node (lf 128104447402121) (lf 128106595131529) (lf 139104127639757) (lf 100066832859176)) (node (lf 106114751783085) (lf 132506252353743) (lf 2040023) (lf 123158724870216)))) (node (node (node (node (lf 145138219417609) (lf 126458199326806) (lf 145138219417609) (lf 145138219417609)) (lf 846777897163456660) (lf 118761551593620) (lf 1024107)) (node (lf 88520954912905) (lf 139101174472891) (lf 123709890978005) (lf 3178765)) (node (lf 123705863938201) (lf 9445602263833815416992) (lf 1612345848116068390) (lf 3424615)) (node (lf 129204361715875) (lf 1679437) (lf 69826438291503) (lf 131953475846196))) (node (node (node (lf 13825851550) (lf 139653010145376) (lf 13825851550) (lf 13825851550)) (lf 66524816023605) (lf 66526963769431) (lf 139104127525053)) (node (lf 120407060603027) (lf 9298023808194401632412) (lf 9298167940976408625308) (lf 3277079)) (node (lf 95119098552483) (lf 112163609419970) (lf 136904835915977) (lf 3449251)) (node (lf 12685025453) (lf 15906611405) (lf 9372026984762366017710) (lf 139650191573046))) (node (node (node (lf 86321931657363) (lf 136355548954736) (lf 86321931657363) (lf 86321931657363)) (lf 136901614280873) (lf 123709622509769) (lf 17114718399)) (node (lf 6241624093) (lf 106115691405495) (lf 123710025195727) (lf 3424567)) (node (lf 100617059377319) (lf 1035945575462789314) (lf 129758144315562) (lf 109961363914776)) (node (lf 16040452267) (lf 16040714439) (lf 132507057856689) (lf 117660629778496))) (node (node (lf 47830836387863) (lf 105015911211163) (lf 122610245001371) (lf 9482770506747171569856)) (node (lf 10671579287) (lf 9371810785588751548574) (lf 12986944728738600517712) (lf 3375445)) (node (lf 128105521225897) (lf 8560226109437932765320) (lf 1135039063399416012) (lf 116559507521576)) (node (lf 132504104607919) (lf 132506252353737) (lf 2089143) (lf 131954818023496)))) (node (node (node (node (lf 13423149193) (lf 138552827412566) (lf 13423149193) (lf 13423149193)) (lf 1396146674501730326) (lf 1540282755513507910) (lf 1040475)) (node (lf 119309428007061) (lf 139100906021037) (lf 121510733455565) (lf 3293453)) (node (lf 1008894837821505688) (lf 13624713411) (lf 1908841) (lf 3342701)) (node (lf 1053937981860438178) (lf 6241755205) (lf 132507192090855) (lf 102266795671606))) (node (node (node (lf 1234000593027235859) (lf 2031736) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 66524816023593) (lf 66526426882073) (lf 1153060608667254972)) (node (lf 120409073901723) (lf 35738356244535) (lf 69825498701915) (lf 3277083)) (node (lf 94569275629730) (lf 1630279) (lf 132506789159081) (lf 3187075)) (node (lf 15906349229) (lf 6376005711) (lf 62129856946225) (lf 117660227125306))) (node (node (node (lf 117108525670547) (lf 139654620758136) (lf 117108525670547) (lf 117108525670547)) (lf 136902151184537) (lf 136903762026697) (lf 141304359002337)) (node (lf 14832345243) (lf 106115691372719) (lf 122610245099727) (lf 3440961)) (node (lf 1384489) (lf 99135754527527676485877828) (lf 62129722712141) (lf 1245208)) (node (lf 8781505959783715651750) (lf 62128917192783) (lf 141303419117745) (lf 126456722931776))) (node (node (lf 10256777031044749778962) (lf 103366643761306) (lf 120960977551514) (lf 3187075)) (node (lf 14966579351) (lf 35738356260913) (lf 141302345490653) (lf 3424599)) (node (lf 8560081976655523119240) (lf 120410416455883) (lf 1957999) (lf 128654135607336)) (node (lf 132504104607913) (lf 1080987069898653896) (lf 1144050660230742198) (lf 117661971955796)))) (node (node (node (node (lf 1679517) (lf 128657491050586) (lf 1679517) (lf 1679517)) (lf 31339772813337) (lf 122610110881991) (lf 745531)) (node (lf 7969822190145161576584) (lf 139101174472885) (lf 139103053766813) (lf 3244303)) (node (lf 2617548835) (lf 46734412128323) (lf 66527500755017) (lf 3375473)) (node (lf 4094042157) (lf 13758980293) (lf 140203907735759) (lf 117659958689846))) (node (node (node (lf 84672462880915) (lf 131956831289446) (lf 84672462880915) (lf 84672462880915)) (lf 101717107974297) (lf 66526426865689) (lf 1720444884026638398)) (node (lf 981886983952629915) (lf 35738356211759) (lf 53332690001951) (lf 3227941)) (node (lf 1368103) (lf 56630151028807) (lf 1117020816129196200) (lf 3416479)) (node (lf 4228243495) (lf 14027448523) (lf 13577312604388730732592) (lf 126456320278586))) (node (node (lf 117110136316053) (lf 9150418326558640242840) (lf 9150593986187843240136) (lf 141304358772929)) (node (lf 12684861589) (lf 105015911309471) (lf 140202699612319) (lf 3195205)) (node (lf 101716705222823) (lf 119311039013061) (lf 13429788191944845393964) (lf 136349643374616)) (node (lf 62126769446953) (lf 62128917192777) (lf 9445818464106941382832) (lf 138551351017536))) (node (node (lf 118208171532435) (lf 35738222026797) (lf 53332555817037) (lf 3260675)) (node (lf 53330676293663) (lf 11806208975238511067168) (lf 8302034753247350751392) (lf 3342685)) (node (lf 1400875) (lf 129207314784459) (lf 62129856929839) (lf 100067638165556)) (node (lf 1387141674337476644) (lf 1531272257522401300) (lf 206716306915384) (lf 128657088397396))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20aa42dc0d30045 0x21764018815084e 0x217e21c84291015 0x217c3fb842f0ff1) (w 0x10bc411485d90ba 0x146441a485f901a 0x1e0a430c8371062 0x1dfa431c221044e)) (q (w 0x21964318799045e 0x1f9a433c21b040e 0x1f92434c42f0866 0x21a6434880b0882) (w 0x20063fe85191001 0x17ea435c22f0f31 0x17c207486d8a32 0x21c628c85fc90df))) (q (q (w 0x9a439c3170a91 0x1cec34e48758d3a 0x21de00180270cf2 0xc6a43cc145028e) (w 0x9ca1a4c3490702 0x1374238487b8512 0x8a43fc38510fb 0x17ea440c5690ace)) (q (w 0x1b2a441c68b0e52 0x84c39488858e86 0x22261c3854e910f 0x143233ac6750005) (w 0x19ec348488b8af2 0x1a4634e867b8036 0x16a434ec5a7005d 0x223e1bf8022911b)))) (q (q (q (w 0x15440db83a30045 0xa5c01148918a96 0x220244ac2991127 0x127401148978532) (w 0x226e34586ee9133 0x137c44ec4dd005d 0x226e44d86f4913f 0x852450c1410425)) (q (w 0x2e423948a380e2 0x9cc07c8472914b 0x1c463928710914f 0x22a603a807310f1) (w 0xba455c73f0e55 0x9d2456c2e505c6 0x2dc01748af8306 0x22ce1d186309163))) (q (q (w 0x8a45ac3a308ed 0xba45bc3a3035a 0x64c2a848b986ee 0x22ce1d088b29177) (w 0x1c3245ec29b0045 0x22ac36448bf8e86 0x13141a284169157 0x105c1de850a9183)) (q (w 0x1cbc39048c3868a 0x22fc39448c58e5a 0x1d063a18740918f 0x8a464c73f0de1) (w 0x1cac2ff48cb8542 0x1bc637886838d06 0x1b22466c48f08e5 0x233e0ff86838d06))))) (q (q (q (q (w 0x1cf2468c1f7061d 0xca4204473d8e7e 0x23561c2847891a7 0x9ca343c6870d81) (w 0x3e417946c1851e 0x1cb439786d691af 0x2366342872c8daf 0x1b5636587430da9)) (q (w 0x1aca46dc32b0811 0x15b401146b38e16 0x1b2639f86c891bb 0xba342c6850e0d) (w 0x1d0438241d183a2 0x237e17082728e0b 0x13ca46ec56b11b9 0x1a0435248e187be))) (q (q (w 0x15ac0114681804e 0x234612388d08d4b 0x1464471c3410a15 0xa9c15286a491cb) (w 0x239e3a186f48d4b 0x1bda44dc89b082d 0x1bd420b46f78e5e 0x384440468b8d16)) (q (w 0x1bd631a86330412 0x1804474c8c90e55 0x1ba639286e891d7 0x17fa0bcc14902f1) (w 0x127c44c48ed844e 0x18c431982a11133 0x23c6151863491df 0x15b42b588990046)))) (q (q (q (w 0xeac19948f391de 0xcb61d5832c91eb 0x2372465c2a31195 0x23de31a8633095a) (w 0xaae156801d0555 0xab618b839f0665 0x164435187010e35 0xd0420b4591804e)) (q (w 0x19d633b86748e37 0x17fa33bc04707f9 0x1a3c00d48f98466 0x8bc13e81fe8d1f) (w 0x23f6201820c91f7 0x1c3247fc27d05f9 0x1c410b48839106 0x68c0ce83009203))) (q (q (w 0x1a4634880269207 0x1cec33c49058206 0x1b2c3a186b08cf3 0x1b2e15b82148d63) (w 0x8ec187490780e2 0x242e1ef85be9213 0x142a486c3df0b71 0x1a2436c490f8b16)) (q (w 0x1b6632a86308d13 0x11e2488c6550c65 0x239c36349138716 0x1c420c46c78402) (w 0x245e4738728922b 0x1cb244dc89b07f9 0x17fc27886858d0a 0x13c2396c239020a)))))) (q (q (q (q (q (w 0x8e42ff4919818e 0x1f404f491b887e 0x1bc637883fc80fb 0x1b3a387c72f0e1d) (w 0xf7c27746cf8e5e 0x247e21c886c923b 0x982490c6850bf5 0x1cb2491c25b00be)) (q (w 0x164106472d888a 0xf7c22084ee924b 0x11042928921124f 0x24a62bc850a9243) (w 0x1c7a495c5b30a91 0x19342a4471f8e86 0x1c05c89128e87 0x1c2638587089227))) (q (q (w 0x13c4342c6850c01 0x1c14278492d820a 0x1a7e34f80268e0b 0x24be10a88a90425) (w 0x24c62fd88e907f5 0x1802391c7250e45 0x10b448e4725888e 0x1be638886f8923b)) (q (w 0xff2379c72f0de5 0xe4042472f8112 0x237201cc09f0142 0xc5c1c5493381be) (w 0x1a6e39b869a926b 0xba39bc0d508ed 0x6bc154493785b2 0x7b42d085de9273)))) (q (q (q (w 0x24f615b82129277 0xea41f8493f8446 0x250e21383fa9283 0x12ec27983b5082d) (w 0x11f425b872c876b 0x129c25480228e5b 0x12b42558022928b 0x252645581fe928f)) (q (w 0x252e03884350835 0xd042fd89170839 0xa4176494d8a3e 0x22cc01142ed85de) (w 0x11cc23881b701aa 0x253e24c863505df 0x254600f801d0ae5 0x15be2b780210ae1))) (q (q (w 0x9e413880d51121 0x16e438f870c8ae3 0x3ac06881168e1b 0x254e14483088e3f) (w 0xba09dc1230275 0x64c138495587a2 0x2566076811692af 0x27a4adc1a904e1)) (q (w 0x18ca04fc01108ba 0x1cec36f495d851e 0x257e13d82708dbf 0x177a33cc6790005) (w 0x2a4b0c5d90752 0x1c0434b40b38166 0x70410946978036 0x142410941c18386))))) (q (q (q (q (w 0x1a6e34d802692c7 0x8a4b2c18b04e1 0x8a4b3c5630aca 0x166c01749698316) (w 0x9ca4b6c59d12d7 0x151c23b496f81e6 0x28600880a092e3 0xf4a4b9c21f1145)) (q (w 0x168c2a44975870a 0xe142a44977870a 0x25ee1c2854e92f3 0x12bc4bec0210565) (w 0x8b417e497f81c6 0xe7c49a4981820a 0x2576332895c926b 0x239204fc259013d))) (q (q (w 0x19a447942598af2 0x2396219894c8cd3 0xa33ec67d0005 0x1a5400d40038cfe) (w 0x1a4e349801a8cff 0x9a00dc6990035 0x1a8c01346958d42 0xde3538036804f)) (q (w 0x1bea310c7390c41 0x1b6c01b46998e16 0x1a8639f86d0806f 0x1aa2351c73f0df9) (w 0x1cec31046a78e76 0x1a36393868c8c43 0x19f2354c7270d7d 0x1c64001467d8e4e)))) (q (q (q (w 0x19fe38c867e8007 0x9a34ac7190d29 0x1b4c35640278e02 0x6e369801a8d5b) (w 0xbea35fc2cf0d81 0x88c0a082130daa 0x6b42a846c1856e 0xe1c18d46d18a92)) (q (w 0x11a419784088da7 0x4da36ac38706fe 0x1b6e10582090366 0x11a424d86d10045) (w 0x152436885748df7 0x2054218875e8dfb 0xca437e47019056 0x11143a9470b862e))) (q (q (w 0x69c2a54719885e 0x1bee24b86fa8e4f 0x1ce620780e10811 0x1c6440584370ea9) (w 0x208c22287568e33 0x1cfe2aa88328e77 0x88e11a82230e91 0x88c3b382250e8d)) (q (w 0x8d629388368447 0x1c02479c0f70109 0x110c3f847018e32 0x1d3a38cc82b0ebe) (w 0x1d524a6c7e7088a 0x1c644a68441088e 0x184c30687c88e33 0x1cfe39f8834929b))))))) (q (q (q (q (q (q (w 0x1e624c1c0f30175 0xd4a164c2bd0592 0x3dc0414985879a 0xf341e4831a930f) (w 0x184c30787c09313 0x154436881949317 0x15224c6c02d0792 0x259c2a5498f92ce)) (q (w 0x74c09349918326 0xd8c2ed4993839e 0xf5c348499586be 0x64c2b8499787ba) (w 0xf0c1e683729333 0x26760c2854c9337 0x20bc40c84b31041 0x12dc25e88089043))) (q (q (w 0x206c263880a9013 0x1ee2263c8211012 0x1d9a3dcc6190c2e 0x1dfa3b3c7650442) (w 0x1d9e3b382290462 0x8c63b582310f05 0x8c411b822f0ec9 0x202635c81068463)) (q (w 0x1af240dc4b31019 0x17a43d146bd8cfe 0x18d415188809043 0x17ac418499f8c62) (w 0x1b060ef86c09343 0x12ac44088cb0c65 0x1ea24cfc99f095a 0x1ab437049a3922a)))) (q (q (q (w 0x1ca2356c3230096 0xf7c3f6468b8d16 0xf6427749a5908e 0x14a43f443d988fe) (w 0x14a62f8883088ff 0x220238bc01b0e2d 0x269e3198635095a 0x19ea4d4c43b0ced)) (q (w 0x1cda4d5c48b090e 0xeb41978023062e 0x1264206841108ae 0xec4c14737836e) (w 0x8c4598477135b 0x6dc4a7873701be 0x1cde24c86350c62 0x18ca4a7c3c91269))) (q (q (w 0xbbc31849af9102 0x1bfc24642ef8c6a 0x13c427983930036 0x11dc4d684108037) (w 0xa8c46588b3075a 0x123630a88328547 0x4b237fc6191075 0x29c35a812d8d52)) (q (w 0x1ad602482008d53 0x26b613e80ff05f9 0x23c24d8c1890a95 0x90c3a448f1893e) (w 0x1141ff49b384ae 0x26de21c85fe936b 0x1bc218fc31f07f5 0xc7c33e89b9808a))))) (q (q (q (q (w 0x1a7c43a868f1356 0x17fc39588c90d36 0x17d43d149bb8872 0x1eba4dfc80d137b) (w 0x23ba4e0c7e1056e 0x1062478c8f11102 0xc7c33c49c3897a 0xa8c17749c58d1e)) (q (w 0xa8e24c86310c6a 0x271634d89c510e9 0x15721ddc3bb082d 0xfc22aec6970e2a) (w 0xcc20c469786fe 0x41c34d86b88e2b 0x271e2f988308d73 0x31c40449c98f46))) (q (q (w 0x221c2fe48098d36 0x2a443c5210282 0x15c07249cb816a 0x3e0078358939b) (w 0x18e24e7c8810c71 0x2bc00549d19196 0x34c01d806293a7 0x27262c089c893ab)) (q (w 0x11da4ebc3870015 0xc9c00549d981e6 0xf6c2ab85b893b7 0x247406484f287b7) (w 0x1af24eec42d07be 0x13bc074810707ba 0x6ac2a5410789e2 0x27664ec84708d7b)))) (q (q (q (w 0xcba4efc3c70715 0x11c21adc31506b6 0x20c24f0c5490c52 0x10324f1c8350b02) (w 0x113420649e58932 0x1de019807693cf 0x13c24f4c44b0811 0x105a066c103019a)) (q (w 0xe642dc49eb8672 0xd041ab49ed87ba 0x27c64ea841093df 0xc5c4f9c39f065d) (w 0x10624fbc40913eb 0x1cbe37b86f30e5e 0x14024fcc27b0611 0x18d24fdc493099a))) (q (q (w 0x124c17749fd8946 0x2806251840c93ff 0x280e18c83c70699 0xaa2502c48f0819) (w 0x10a420c4a07836e 0x22ae45582009413 0x23e621f804711f2 0x1772505c6670c69)) (q (w 0x23743194a0d83ea 0x284646e8630941f 0x284e22384351029 0x27a250ac0410819) (w 0x10c1004a178656 0xce619c841a8087 0x6fe10a81bf042d 0x1a6a50cc0ed0229)))))) (q (q (q (q (q (w 0x286e10a81bf0582 0x17f250ec0eb09fd 0x9e250fc5b9118a 0xaca510c2730356) (w 0x288e13982790356 0x19da512c1ad04ed 0xfbc28246778856 0x28a618a8352944f)) (q (w 0x18c2515c0b108ed 0xa644a38023075a 0xa9c0114a2d852e 0xd1443b4a2f854a) (w 0x17c1044a318686 0x28d61e484769467 0x10ac02386c71229 0x1b1e1a08928808f))) (q (q (w 0x247251bc1910a95 0xbe427a491d8966 0x1c2439887230b7a 0x32c1fe4a398e66) (w 0x31c1fe40cb819e 0x32606582fd0192 0x33e1c8839307f5 0x23e21c9c42907f9)) (q (w 0xaec4d648f98466 0x28ee1478270935b 0xd044a54a3d85aa 0x28fe26f84709297) (w 0x17fa520c0750831 0x1b410a4a438852 0xadc47f406d859a 0x245c38d42cd843a)))) (q (q (q (w 0x1b5e36b82fc91ff 0xa0c35a4a458bfe 0xb0403a82148d6b 0x65c13b42c1843a) (w 0x6441718278948f 0x292e0ea82f29493 0x2912526c19104f1 0x293e21782830206)) (q (w 0xbea01bc045006d 0xa040ff8045833a 0x294e171827094a3 0x152252ac11f03fd) (w 0x29662388a5787a2 0x24c252dc4b30831 0x12cc20b46258c4a 0x169451b4a5d8682))) (q (q (w 0xffe47483fe94bf 0x1062046c0710119 0x189a1dcc41b0772 0x195c318441b850a) (w 0x298625e84ee91d3 0x298e26482c70c7d 0x824106824f026d 0x8844a485fc94cb)) (q (w 0x29a606c830a94cf 0x2ea535c1a90329 0x116404d4a6d81aa 0x29c622c806294df) (w 0x105a539c3ad065d 0x77434843118622 0xcb61b1832c94eb 0x1e0253bc8a1101d))))) (q (q (q (q (w 0x1dfc3c787830d82 0x18a360c7650f16 0x122c278476581be 0x121c5304a798206) (w 0x8741094a6187ba 0x28d651a847294f7 0x1ad40d283990ab9 0x106c30788cf0c4a)) (q (w 0x1b2439e822f050a 0x1f1c49e87ac8abb 0x114427e46258fbe 0xa9c31a46b587de) (w 0xa6446e493d9102 0x18ca53ec6350c62 0x12a44a288dd052e 0x38c0114a7f94fa))) (q (q (w 0x19dc3bf4a81875e 0xdba125c24b1366 0x22fc28546778026 0x38c0d58022917f) (w 0x1c724d9c27304f2 0x6dc011471d8d02 0xa4414980229507 0x2a0a543c207150b)) (q (w 0x2a0e105820701be 0x27ca544c1930a9d 0xa5413849f390e6 0xd4c18c85489517) (w 0x2a3e0a68176951b 0x18fa548c05f0819 0x11da165c2cb0b12 0x23fc2fd4a938172)))) (q (q (q (w 0x2a5605c827691ff 0x966219888304b1 0x16dc31c827b05f5 0x195c31a45b78aa6) (w 0x2a5e44288a29107 0x11c254cc5250bf5 0xb0c4514a9b870e 0xedc1de85b89147)) (q (w 0xeee1de83ba876f 0xef634087030995 0x2ea265c1db14e9 0x15843184703800a) (w 0x5f409d817a94eb 0x48e09181368277 0x78a4e1c4271385 0x161c50f41e3833e))) (q (q (w 0x1c742ca4a1f87ae 0x2a760c9854a8b2b 0x18e254fc4590819 0x49409b4aa1852a) (w 0x2a962178a5a9547 0x18a553c24d0415 0xa144674aa9800a 0x23143004aab845e)) (q (w 0x241607f8904918b 0x18d24a1c4891285 0x14c01f4aad851e 0xdc41e08374955f) (w 0xf060928a6a86eb 0x2802535c5e31075 0x146c3634ab18892 0x26361e8898c8d8f)))))))) (q (q (q (q (q (q (q (w 0x11a496c2391259 0x147c12c4047843e 0x966215872e843f 0x16ba397c63b0dfd) (w 0x24b22d6c5ad005a 0x8944514445888a 0x74e0e9802e8b5f 0x11c406b83ab095d)) (q (w 0xfd2451c2ad08f2 0xba1cec3bf073a 0xf405d492d8b52 0x2ad600e84ae9567) (w 0x11e423880d70175 0x2ae607a82ea956f 0xba365c21d0d95 0x6cc1384abb899e))) (q (q (w 0x2afe0d381f8957b 0xba0b6c16d0025 0x3d401f415182a2 0x2b0e46586369583) (w 0xba562c2db126d 0x9da563c1d501f2 0x3c42394ac98162 0x36408a4acb81f2)) (q (w 0x2ace0778ab2959b 0xe0e0048383032d 0x10d436386f90839 0x148c28746f98682) (w 0x12f438d4acf8282 0x1a663898699085a 0x1bd2389c66511e1 0x24f431846f5852a)))) (q (q (q (w 0x127c51789ae95a3 0x2b4440e8ad3893a 0x65256bc61f15ab 0x89c4974ad9839a) (w 0x152256ec2b715b7 0xa543de4adf8c9e 0x652570cad70c66 0x2b8e2a78549039e)) (q (w 0x111256bcad70f79 0x20743ab880d0966 0x11162f688370faa 0x158422285eb10c1) (w 0x1cb43ab44459046 0x20dc3ea881d1076 0x91c12684450ff6 0x8340c9813714ca))) (q (q (w 0x2b5c37a82771046 0x35c07084ad0952 0x2b8431788810ad2 0x1116568847b15a6) (w 0x1c6a37ac2c30c7d 0x1294011472d885a 0x114419744a58942 0x25ba532c40d0822)) (q (w 0xdec238496f81f2 0x152a56bc0231132 0x1a9c35d4ae19102 0x2a6621e8a988d77) (w 0x18cc572c1b50419 0x8b40214ae7945e 0x8b621485fa8087 0x1802574c22f10e1))))) (q (q (q (q (w 0x2a575c239086e 0x125c0114aed8262 0x15842a64aef8936 0x1f6122807c95e3) (w 0x62c579c0b10045 0x2bde138827315eb 0x2be63ba85211061 0x25aa57dc053153d)) (q (w 0x2bf62a4854f039e 0xa5c57fc18704e1 0x2c0605e802301e2 0x29fa022c1a30089) (w 0x248c10641a38cce 0x195453e4a7f840e 0x2c1614b89469607 0x2c1e146828b0045))) (q (q (w 0xba584c4a311d1 0x167c0174b0b831e 0x18d43528630961b 0x2c460988206961f) (w 0x18cc31884ab145d 0x2c5647b86a51627 0x28662828a1909f9 0x8ae11c822b0f31)) (q (w 0x8ac3a682270e91 0x1d2625188828457 0x223a441c29712c9 0x223e23984710162) (w 0x6e245ec29d1179 0x26fa2e9c5d30b96 0x25962fe822d0442 0x9ca4dfc2271379)))) (q (q (q (w 0xebc0d8802301ae 0x2c660d68270962f 0x2c5c18580dd0046 0x176a58bc3af0cca) (w 0x27258dc59d03da 0x2c3258ec01708be 0xe1c5714b0d8b42 0x2b1e1e88ac6963f)) (q (w 0x282e31886a51415 0x9ca590c1c90bb9 0x4144174b23859e 0xb7416f802e964b) (w 0x10fc21e874e964f 0x2ca61c38548887f 0x13de27c84f70811 0x1ce6207873900c5))) (q (q (w 0x2c5223fc47f0ee9 0x23144854b158caa 0x4d410748c58882 0x2cae2268a90841f) (w 0x149411b81df1189 0x12cc2178416846f 0x10943418200918b 0x1a0e20884090082)) (q (w 0x2cb651a893508ed 0x2cbe152856d0c65 0xc1c1858241022d 0x124c35f82cf016e) (w 0x90644c82a1093e 0xa860f582d70619 0xf6077803d0109 0x259c042ca851591)))))) (q (q (q (q (q (w 0x263a167c54b0ac6 0x152216bc02306fe 0x136c01746bf875e 0x2cc614c80229593) (w 0x49a599c60f1065 0x8c09781b902c2 0x28d4195826f0162 0xd8c27e88a282c3)) (q (w 0x14f429d836102c2 0x58626e86450bd6 0x5860b0826b1469 0xddc59ac8950c71) (w 0x12244114b3788e2 0x1fdc21d87529673 0x10ac3aa443b9016 0x10c43fc442b884e))) (q (q (w 0x10ae21d842b0ea2 0x137459b85e302c1 0x10ee25e882282c3 0x18e4318828f0ce1) (w 0x2cde28981268eab 0x20da59dc60d1075 0x2cec41c4b3d90be 0x9ac31c8161167f)) (q (w 0x10ec4064161946a 0x2d0624489308877 0x21325a1c60f1091 0x2d1641c860d0c1e) (w 0x2d1e41f83410fdd 0x214c40984bd1051 0x205c25e882c9053 0x93c1034b4990b2)))) (q (q (q (w 0x2c461278b109697 0x2d361e48a891689 0x2d3e0fc866f0bb9 0x13745a8c6391689) (w 0x2a2423b847104d6 0x1e344c0875a96a7 0x1a2430a88230fb2 0xab45a949818e6a)) (q (w 0x201c5a0882e96ab 0x2a1a5a0c85710b2 0x248c01c89d50266 0x8c16a8119081a) (w 0x196c27e42e185c2 0x14dc2f682e116af 0xefc197836306ce 0x2426e887d06ee))) (q (q (w 0xb8651a80b10056 0xb84238838516a1 0x5845aa8a3504d6 0x9261248a3296b3) (w 0x2d625adc7670bf9 0x18e40b082e1169a 0xb865aa8a3504d6 0x20c43f48341121d)) (q (w 0x2d42487c833101a 0xe7c5a94b4d84d6 0x241708533065e 0x2ec23b416182c2) (w 0x24199801f05c3 0x58401582ad000a 0x2ce659c87fa96a3 0x8ee45e823b040d))))) (q (q (q (q (w 0x54a1ffc3ff0bf5 0x1e120a9c1270bde 0x1e2c3c3878d0d8e 0x1e2e30987bc8f0b) (w 0x49a5a9c3630819 0x2ec51a4b558262 0x24002832f003e 0x20aa5acc02b02c2)) (q (w 0x21a43f88815085a 0x2d7606980ba90d3 0x10325afc6ff0f79 0xac0028a3516ba) (w 0x5845a88b5906c6 0xb8600282e082c3 0x2d4607c80f108e9 0xccc156801f05c2))) (q (q (w 0x7342a542e18012 0x18643e34b5983aa 0x123441d494d929a 0x2d8e11585fc96c3) (w 0x3e401782e316c1 0x5841568a8908e2 0x63409342e185c2 0x7c5a9832e96cb)) (q (w 0x1459680bb16ba 0x2d6401482e10012 0x1cfe39f883885c3 0x21420efc1df0fa9) (w 0x212c4218817043e 0x107c1a64b678fe6 0x107e03886f8869b 0x58456582e1005d)))) (q (q (q (w 0xb8c5a68b2c85c3 0xb840b08acb005e 0x17741d2832e85c3 0x2d6417046f98a66) (w 0x5860b08acb005e 0xb8600f8021055d 0x2da61b083a50669 0x21525b5c4391045)) (q (w 0x18744254b439686 0x2d725b6c98b0f8e 0x192c3184b5d8076 0x2dc62fa84e296df) (w 0x2dce3e4861d1099 0x2dcc30c86150f81 0x2db42388b6f16e7 0x21f40174b6f855a))) (q (q (w 0x2dde1568b5116eb 0x2de6116843d0fc9 0x1f72435c86310d5 0x21ae43587ab043a) (w 0xab41718b4d08ed 0x5044454b4d96de 0x2df605c800a96f7 0x2ddc5a24b7f88ee)) (q (w 0x1cb44084b4d969a 0x208c30a87ed107a 0x4e40dc4b7791ce 0x18e413584769703) (w 0x2d361568b6f169a 0x2dbe1b083a507e1 0xb845c1c24d0411 0x107c3ab42e1865e))))))) (q (q (q (q (q (q (w 0x1e8c4198831101a 0x20ea20fc8350fd2 0x17ec3988711121e 0xb45b84b85906e) (w 0x2e1e02c800a96e3 0x8843d14b89881a 0x2dc41764b8b8f12 0x11c432584f905e2)) (q (w 0xc0c4f2836313ea 0x18e4596863116ba 0xbb65a68acb16da 0x2dd2178c3170015) (w 0x18e45658b4505c6 0x2cb405c82f104d6 0x23e2176c2ed02c2 0x1b1c3ed430384fa))) (q (q (w 0x2d363e787cb0fae 0x1dc25b8c8bd0419 0x1f8a3b8c79f14ee 0x215a53bc4330852) (w 0x2a4a397c7c50e5e 0x11c242bc02f0792 0x1522178c8a505e2 0x26342384b7583aa)) (q (w 0xab45a88b75005e 0x1e544558870931b 0x1e025a8c84510a6 0x2d641764b8d8402) (w 0x27d45ae8b52971f 0x15225c8c47108e6 0x21fc01749f393e6 0x2d745a989f29727)))) (q (q (q (w 0x2e440178a3507a2 0x584176898d1596 0xe14017498d971e 0x2b1c2a44a3588e2) (w 0xbb41568471158f 0x2e5e11385fc972b 0x2a6c5ccc8a50015 0x2e6e4c682ed02c2)) (q (w 0x5844ed89f5158d 0x2e6c5c7885705da 0x5865ca8acb131a 0x2ea176ca850419) (w 0x24c24c6c0d701e2 0x205c42a89db8852 0x263423c4ac7900a 0x23d41568b8f800e))) (q (q (w 0x1fec4988836972b 0x2dca5cec85d1737 0x1c4c684790ca2 0x26360b082ad11ea) (w 0x26345cfc49916d9 0x24d423c498d82c2 0x28325d0c02b01e2 0x11e25d1c65d0b3e)) (q (w 0x2a559c4231566 0x2e3c1974ba5807e 0x2c825c7c3ab13ea 0x22f410441d583aa) (w 0x2154443877a9643 0x1f725d3c7ad1086 0x2832111c2310446 0x25d40174ba98cba))))) (q (q (q (q (w 0xba4173869d8d3a 0x11b455c8ba485cf 0x193c4d88adf16b2 0x1a72173c2e715de) (w 0xd6c17382db05b2 0xc9c20383610756 0x5844c68b8f172a 0xba64a6883a85cf)) (q (w 0x1a760c4897b005d 0x2e5424c82e705d1 0x3e444e42e782c2 0xb9c2348b7516be) (w 0x82a173c98d02c2 0x23ac1fd494d847e 0x25ee093800a91d7 0x1cbc37f89310f69))) (q (q (w 0x1b1c42846ff90ba 0x212c3f988171086 0x1e163c2878e931b 0x8323c7c23d0415) (w 0x8a55cc0e101c6 0x8a44434b75892a 0x235646a802e971f 0xcb25cac6130f89)) (q (w 0xf442d9432d8802 0x11e25d5c4690a92 0xe142d94bad84de 0x2d640c5854b0a9e) (w 0x2ec647a8160975f 0x9da5d9cb331071 0x169c4ba4bb596fa 0x2ede017897589ba)))) (q (q (q (w 0xd8417282e31766 0x12641d5835b065e 0x2ee60b08bb105ce 0xbb40d481331769) (w 0x108a5ddca85176b 0x17d417980f501f2 0x25b41c2854c81eb 0xb7c5a2818b005e)) (q (w 0x19bc0ea80f50bee 0x1264247832d05ce 0xd6c5dc8bb115de 0xeac197852b06c2) (w 0x1a745c040f582c2 0x7d45da8b610316 0x3d416882d30516 0x2bbc20382e70756))) (q (q (w 0x3d60b08bb11772 0x2d140c585110a95 0x2ee424c80f50a7a 0x5841738bb115de) (w 0x75607c8ba081eb 0xcb640884bd104d 0x2d12337c537065d 0x14c424c8aef175e)) (q (w 0x3d433782e7065e 0x5845d88bb90756 0x13742cf83d281eb 0x1a7617182e5005e) (w 0x2d145ac896b10e5 0xc545b4869d01f2 0x25ae17380f5062e 0x2d125c0c3d3005d)))))) (q (q (q (q (q (w 0x25ac23c826f1112 0xc5c18a8b690d3a 0x2d824b5c2e701ea 0x3d418a83170d3a) (w 0x153a5d0c2e716d2 0x22645d08bb18316 0xc5c173816112d6 0x2aac3c4496b81ea)) (q (w 0x4d441b88390faa 0x9bc13581b90252 0xf0c2f584790a7e 0x1a7401788690baa) (w 0x2d1417182d50bda 0x123c577832703aa 0xb9c07a8317062a 0x2ec40b0896b0932))) (q (q (w 0xb9c0b0896b15de 0x2272135c0f5062e 0x276c41b43c385c6 0x17b42eac7fb101a) (w 0x11ec18e8b450a2e 0x16ac1e9469d82c2 0x16ae171802f09ba 0x227628b85f11739)) (q (w 0x18ca4b5c5ed1739 0x226414b84930ce2 0xbc26b83d29557 0x16b45ce8aab05a2) (w 0x1a74249889d12d6 0x11ec18e851703aa 0x3d418a831705ce 0x1a760b08b6904d6)))) (q (q (q (w 0x9bc23c80f912a9 0xc5c2a78b5910e6 0x14ec2d58b4492ab 0x123c24c832707ee) (w 0x5841d5826b0d3a 0x25540ea8315062e 0x291a07ac2e701ea 0x14cc19741d585ba)) (q (w 0x16ae2f18b4484d7 0xeac07a83330932 0xb945db469d82c2 0xd842978baf05c6) (w 0xd6c199832f15de 0xeac07a826b05ce 0x2d820b0c69d02c2 0x255407a826b8bc6))) (q (q (w 0x211a07ac2e702c2 0x20f20b0c83f0b16 0x5860b085810af6 0x1e8c173c2b70fa9) (w 0x190c2ee452f8f7a 0xbc2d081ed0af7 0xeac43e8a3f08e2 0x27d4197853f074a)) (q (w 0x2ce44ed458b8bd6 0x20e441b87fb101a 0xab423884d10d3b 0x2e44015893492ab) (w 0xadc5d34a4788e2 0x1dec3d687df0452 0x2aae3c587c710aa 0x123c47a4b9d8bd6))))) (q (q (q (q (w 0x134432d84fd1743 0x92438f830a976b 0x29bc12f4bb7917a 0x2edc01780eb061a) (w 0x24d42038479007a 0x16842cf85c5148e 0xd9c45186530656 0x171632e85ed0a6e)) (q (w 0x1684537c1ef0bb9 0x2e7432e85c5113e 0x2ed42f7853701ea 0x162e2c5836306c2) (w 0x1b642e2c49911e9 0x1c44487458b8b16 0xeac2384bb58e62 0x2d7a5dbc9f5065e))) (q (q (w 0x291c156458b8b16 0x21ac3bf4a4788e2 0x10cc3a7486390c6 0x7bc017474f8ea6) (w 0x1e3c0ae821890d7 0x8662f9853f047a 0x27ca5dcc0f316b9 0x2a4f9c58b0b32)) (q (w 0x2d741064bbd80ae 0x2f064d8800a977f 0x2f0e239885b0076 0x190c2ee81c5157d) (w 0xdfc156840d1786 0x162c2cc85490a96 0x27cc29b836106c6 0x177426f886a838b)))) (q (q (q (w 0xd840e2865d0ca6 0x166407a887f13e6 0x17bc55541c58b16 0xeac2f5866f10d7) (w 0xcbc1b08ba9038a 0x7141d588f515de 0x2b8a0e2c58b0b32 0x11dc4c189f3800a)) (q (w 0xab400f802108e2 0x165c2a44abf8666 0x11da5d4c9f50a7e 0x8a5e2c4711772) (w 0x2ef40114bc19782 0x7160e28b5e977b 0x2f025e3c2ad0a91 0x17725e4c0ab016a))) (q (q (w 0x3dc01f47278e4e 0x2f36585854a9797 0x2f3e3d882c30f2d 0xaa45e8c1ab15c1) (w 0x279451780df17a7 0x18e42e08bc70656 0x7142e28a750cd2 0x2f1e2c58ba906c6)) (q (w 0x19bc1cf89d915f9 0x162c0e285c5178e 0x162e2698aba838b 0x24d255dc1ab0419) (w 0x17ac29d4bc78796 0x8240b5820c97ab 0x2f6609a820697af 0x2b8a4aac31d12a9))))))))) (q (q (q (q (q (q (q (q (w 0x842a789d91616 0x25dc47a8333055a 0x2f6e3c5883895c7 0x2f762d481850a95) (w 0x16ca5efc6130f85 0x4bc0934be18052 0x2f965e6800a97c7 0x26725f3c149024d)) (q (w 0x2fa6234802f0b52 0x2f740174beb95de 0x2a5f7c02317db 0x1ef25f3c18517ce) (w 0x3ac5c84bf18c32 0xd8c1b082ad09fe 0x13445db847108e6 0x2ef42064ba19742))) (q (q (w 0x16945e6854b030a 0x73c2a74bf3805e 0x190c3184bf58a92 0x11e023875e97ef) (w 0x17145238bf716e5 0x98436d4a4797b6 0x17c42f584e297ef 0x17144bb8ae31722)) (q (w 0x1f32571ca4717b6 0x171455f4bf9856e 0x27443218670957f 0x2afc19586311722) (w 0x17140e28ae30a76 0x2ea4e8ca4717b6 0x7c010847713e6 0x2f6c2e28333055a)))) (q (q (q (w 0x133c5f949f3948e 0x13e45028bc506fe 0x291c4e88b910c62 0x2afe5ed85c513e6) (w 0x1cac30c86c91719 0x86c3978b510bfa 0x14f457081d302e6 0x6bc0d981ab157e)) (q (w 0x27d40118a2f06ce 0x1045e280df06fe 0x9ec27c84cf140a 0x27cc31c86311722) (w 0x145c52389d11742 0x1cbe5ed85c5038a 0x2f0a455c8ab0bf9 0x24d41bf84df0c82))) (q (q (w 0xd8c4f286310056 0x1cbc4ec82ad13ea 0x11ca4e8cbdb0b8a 0x274433884d3143a) (w 0x232c1b183610c62 0x24d41bf89f50c72 0x714397802b13b2 0x20ca0e2cbdb0b8a)) (q (w 0x77c3ba45c58c3a 0x1cbe5fc879c83bf 0x27463ed82b70f51 0x24d45e384dd0ca5) (w 0xc2c129871e93e7 0x1d0c238471f860e 0x202c24487f68e87 0x291e30987ba943b))))) (q (q (q (q (w 0x2dc255fc9d317dd 0x37c5344ae380aa 0x1e6c4f787a494d3 0x1f3c15b877093df) (w 0x2b3a3b8c7b70f3e 0x96c04c4acf8682 0x1e7c1ef89ee8133 0x1e7a4f7c79b0f42)) (q (w 0x1ea43d287a7043e 0x2f740114b518f36 0x2e8601780af171b 0xe7c49a85991791) (w 0x137c0158a3f08e6 0x2f0e0558022947f 0x6862de81a10b71 0x1f4c3d082b704cd))) (q (q (w 0x24543ad4bef8f76 0x24543ac4bf39022 0xcec43c4759901e 0x24d219dc033067e) (w 0xcfe239847709ba 0x74e2a581d312f5 0x295a0d7c1af0561 0x2c2c0e9497b870a)) (q (w 0x6140f381b894af 0x29661c28a5897f3 0x11d25fdc05d0819 0x1ed2077c0f701de) (w 0x11d63e387bb0912 0x81a4e0c9c10f91 0x2a425fec8bd048e 0x10dc3f24bff88aa)))) (q (q (q (w 0x24fa3a7c74f1426 0x276c3db493f8282 0x9440324a138f6a 0x205a600c20d040e) (w 0x178c0e24a1d943a 0x2fd452c892a838b 0x300e0158b5c9257 0x30165e28b2d126a)) (q (w 0x2d7a603c1d7005d 0x180c50c41c5838a 0x30265e2840c9433 0x18c2040c0ef0101) (w 0x2d443d540ef8c06 0x15245fa85b296a3 0x3036544800a9817 0x2d5a607c59905ad))) (q (q (w 0x2d940174b5789a2 0x30465fa802e96cb 0x1772609c4d108e1 0xbc5b28993038e) (w 0x305628881d6838f 0x1ffa60bc60d1071 0x2a245d94c198912 0xab45498aa10016)) (q (w 0x10842384c1b838a 0x23d647a8c1a8843 0x8c13881870015 0x30761958c1b950a) (w 0x18460e4c1f8a76 0x80c0b94c2180b2 0x6340a481ed04e2 0x2d92611c131005e)))))) (q (q (q (q (q (w 0x30960058131029a 0x308c544887d1689 0x5429f89d9183e 0x16460d839f0656) (w 0x2a84548840d00c2 0x2c0e288f501ea 0x5647a840d00b2 0x2a2460dc5eb1689)) (q (w 0x16460e89f50016 0x3d40e28aa1002a 0x5647a840d00c2 0x20410c8c130bed) (w 0x11245ff89f51526 0x71400a8363080a 0x1502040c0f511ea 0x13445a24219984a))) (q (q (w 0x20410c852d1752 0x27645498aa1099e 0xd8c0e28bb713ea 0x13645a24081802a) (w 0x2bb429f8aa708c6 0x92210cc53f181a 0x2d3c2a042498512 0x2bb40988aa695db)) (q (w 0x1444271802d0492 0x2a8421085eb08c6 0x20410c800b13b2 0x2edc5498021074a) (w 0xd8c20289f5065e 0x71455088f5002a 0x9c41448a18802b 0x133c005802f031a)))) (q (q (q (w 0xcbc5db89d9074a 0x2ffc0e28c1d13ea 0x281402c806101ea 0x20647a801508a6) (w 0x8662f485e7083d 0x182c37c895303f1 0xb41e885350c06 0xcbc01089d909c6)) (q (w 0x2a2410c806112b2 0x2edc25889f50bc6 0x2a4407a840d1842 0x540e288f50102) (w 0x16400a85e70016 0x542f288f5081a 0xbb200ac0150c12 0x2bbc040ca8512b6))) (q (q (w 0x23d400a83ab080e 0x9e200ac1c501ea 0xa2c57f42198326 0x143441842498046) (w 0x5760ae81d6883f 0x2d92210c187024d 0x1d5434e415182a2 0x2c0a884d7099e)) (q (w 0x2764238813d0bd6 0xab401085311526 0xc7428b83330662 0x1082198c1c5002a) (w 0x61c13881b30a26 0x2c42a0832b0046 0x5a460a4421965a 0x133c0178151031a))))) (q (q (q (q (w 0x1d545a24169829a 0x10842988bb702d2 0x2dc05c85eb0016 0x71407a8331165a) (w 0x18e41368b3682d3 0x8409e800b1836 0x27d41978b2d1526 0x540b4852b0a5a)) (q (w 0x37c1394169838a 0x11bc0c58023081a 0x2dfc2a5839f055a 0x15041b18b990a22) (w 0xcc60b481c501ea 0xcc429889f516fd 0x14b45d44331838a 0x2dc13c44218a56))) (q (q (w 0x10841988193005e 0x3d40b4897714be 0xb0c3ec4169838a 0xe7c57943318f4e) (w 0x54a210c47108e6 0x108449a8187005a 0x2dbc0e3445388e2 0x114c26e84d10c86)) (q (w 0x2dfa0e3c1c5147e 0x114e0e282f1129e 0x61c13882971765 0x23e43ab45118842) (w 0x11c40a45138ff6 0x26c28988030f56 0x19c2f7803d0f12 0x28f401181190656)))) (q (q (q (w 0x9c413d8bb3052e 0x1374268802f031a 0xd9c2f685110962 0x5407a853b06c6) (w 0x2dc229800502d2 0x11e0e2833f0162 0x10840c38abd038d 0x29ba033c1c501ea)) (q (w 0x15ea0e3c5a10cba 0x9c40e382b303d2 0x2c444f85a1031a 0xd8403386d9067e) (w 0x5a400a80f50a7e 0x19e02381c508a6 0x6340a481ed03ad 0x27d443e802f0b42))) (q (q (w 0x2dc02380670a6e 0x114c0e280f5067e 0x19e11885fc808f 0x75a023c04716c1) (w 0x6cc0e941698292 0x9c40c580b7114a 0x11cc44783850316 0x11c0e280f508e2)) (q (w 0x2e4524885683a7 0x9b42a7423189be 0x2f2c42b433f88ee 0x64401180df0016) (w 0x11bc10c82790316 0x11bc1394453867e 0x144e1cf8b7e8a23 0x14c6544846f0431))))))) (q (q (q (q (q (q (w 0x3d40e2851103a5 0x11c0e9853116fe 0x114a29ac0f5038a 0x74c29a833f073e) (w 0x11e02381c501ea 0x7144ab851116fd 0x3d44ab8b9901ea 0x37c51141d3838a)) (q (w 0x27d45838363081a 0x541cf846f055a 0x14c45bf80f5038a 0x114e0e980f5038a) (w 0xa6414b85130045 0x71407a853108a6 0x295c005445383a6 0x223c05b81b3070a))) (q (q (w 0x114c452847108e6 0x178c5a281c503a6 0x1a6441141d3808e 0x20343f4883b121e) (w 0x11c07781d288a7 0x276452c8c10808f 0x14460c1827083a7 0x8a611382290ed5)) (q (w 0x5760c1815d0371 0x17ea289c43d0fcd 0x74c5a2453196f2 0x15ea29ac047062e) (w 0xca429f802303ca 0x145c34e85a1064e 0x24043ab4541863a 0x1ca4442880d0f46)))) (q (q (q (w 0x17ac2a0457b8bf6 0x276426e802f16de 0x2c429a84d909a2 0x1506023831708ee) (w 0x15044aa832717a9 0x11c28b853509b2 0x150614b86388a6b 0x180e31c83291125)) (q (w 0x11c18b81d316c1 0x18dc323815c8c13 0xc94011829703ca 0x17ac581853b0a7a) (w 0x3d430484dd005e 0x11dc058853513b2 0x2db2192c047062e 0x11c192831703a6))) (q (q (w 0xb9e17387bc8a6b 0x18263f184410ff1 0x11dc4ec8a6d0c71 0xc5c00383250a6a) (w 0x29b45df4325808e 0xc5c19284708a6b 0x74c2d54325808e 0x11e1928047062e)) (q (w 0x1e722d5cc19104d 0x2cfa34cc7a10912 0x2d343ec46f98bc6 0x1f9e30987b68ed7) (w 0x11a401c4d71591 0x2bba023c32501de 0xccc077c46b1442 0x11c07a81c50756))))) (q (q (q (q (w 0x2bbc0c582e8864b 0xbc26f84991112 0x11c2348bf512f6 0x18345634893864a) (w 0x11ec0c588991682 0x1bfa47ac85d09be 0x224c47a847b063a 0x162c401802f09be)) (q (w 0x145c444897b17ea 0xc940238469063a 0xeac07a89b2864b 0x12645b6804708d6) (w 0x175237fc325008e 0x11ec18e8517099a 0x1a722eac6ff008e 0x1bfc2ea831d0a2e))) (q (q (w 0x1a764d98b5e8bab 0x11ac07a85d509b2 0x22ba2eac0470756 0x145c5cd4893852e) (w 0x22be42e847b063a 0x11c2ea84930dfe 0x200c4498b728dff 0x11c23585d51132)) (q (w 0xc9437f84d901ea 0x1e6c49f87ca864b 0x17563d9876d0fd6 0xeac23580f50d39) (w 0xc9619285e3008e 0x23ba229c4531061 0x2c1c13a469d8cca 0x1db629983348dff)))) (q (q (q (w 0x153c3f5c46d1441 0x2d14577818b15de 0x126407a81c51007 0x2ec417448ef808e) (w 0x21a45c2831711eb 0x2bbc28b88ef064e 0x24060238499091e 0x2e02487cbb116c1)) (q (w 0x17442e089538306 0x7cc583871f04e2 0x25565d88b448e3f 0xd6c47783171566) (w 0x100419283ab1202 0x11c24c8aef0936 0x2ec423689b291df 0x2e8c017490195de))) (q (q (w 0x4fc2bd495b838e 0x9c40d98837024e 0x1c04111800b030e 0xf44ad81190136) (w 0xd9c1b080b9016e 0x54197866f1366 0x101c24d8517038a 0xeac2f6848f15de)) (q (w 0x3d42f780470802 0x17441e9401591de 0x1d6a111c59f0ca6 0x183c10b881100e2) (w 0x20e439488850f46 0x20dc04e85fb10c6 0xa4409f816502ce 0x16840c1815d03ae)))))) (q (q (q (q (q (w 0x2ec405b871f005e 0x21a424c84070a2e 0x17bc23c803d091e 0x14fc0f984010bda) (w 0xc5c1118aef064e 0x11c1d5835b002a 0x27607a832511de 0x2745b6859910e5)) (q (w 0x23bc0238499002a 0x7144808bb2802b 0x3d400a853b064e 0x5602384990756) (w 0x11c24c88f515dd 0x2d1400a853313ea 0x200a04ec0470932 0x59e023849901ea))) (q (q (w 0x2ec0158c0b08a5 0x1c18b832708f2 0x126c28b8167038a 0x11c2f3848f013a) (w 0x542f18015064a 0x1dbc0a0879c802b 0x2b1c3098a12813b 0x26600b80988283)) (q (w 0x8a0b3c2c91381 0xc94451849512aa 0x11c1d58015055a 0x5060a08836838b) (w 0xc740e28ab30a2e 0xcd41b1835b08f6 0xc944518495055a 0x88e02383ab002a)))) (q (q (q (w 0x2eca164c5a10ca5 0x125401182ad1762 0xeac00a83251146 0x88c2f68141008e) (w 0x11c23d831d0a2e 0x7141744141802a 0x9c20a0c1410bc6 0x3d431985c112a6)) (q (w 0x226414b8b6906b6 0xc940a08479016e 0x5415680470756 0xbc0f2815c838b) (w 0x71429e85ad07a6 0x3d414b8bb1016e 0x11e444c8b6906b6 0x11c1d583250282))) (q (q (w 0x22ba0aec015055a 0xd6c19a83631566 0x50424f815d0926 0xab402383ab064a) (w 0xc7428b896b002a 0x11c0a0849308f6 0x243c44c415d802a 0x540238141055a)) (q (w 0xac6058b60838b 0x127c00381c50176 0xccc3b682ad08f2 0xc9400a80470756) (w 0x5742f1814102ba 0x17c459d8ac6802b 0x5423d831d0a2e 0x25545774141808e))))) (q (q (q (q (w 0x2bbc3f58141008e 0xba402380f50282 0x11ec18e889c81eb 0x3d424c8493002a) (w 0x2dc23c4047808e 0x17ac02340f5805e 0x5600a85e5002a 0x144a023ca0d0045)) (q (w 0x2ad20a0c6090872 0xe04017415d8042 0x7961c0800a838b 0x1024208805f08c5) (w 0xab624784088447 0xba61c2859b0a91 0x28da18bc49116e9 0xda428043258b3a))) (q (q (w 0xd2400543338a06 0xd2618b8332866b 0xd6e2088a710811 0xe84257436195de) (w 0x11e4577831701c6 0x2e44528a2104e6 0x2c41bd802286cf 0xc6a229c47308e2)) (q (w 0x2bbc208434b8696 0x15241e78c0a8a27 0xcb218dc3870636 0x21f2196cb770c2a) (w 0x7bc0eb41e583ca 0x215c45243cf8b42 0x16b657784728af7 0xc1c185810d04bd)))) (q (q (q (w 0x17461458b1884bf 0x2c8a304c54704ed 0x123c5ff466f960e 0x144e03085128e3f) (w 0x3a0f0c1e10b79 0x35c23c400f8d1a 0x217443787008d1b 0x1164437476d884a)) (q (w 0x1fae02c84108edf 0x10fc3a884470fc5 0x111e24786b4887f 0x1024208845913a9) (w 0x3ac06881148d6b 0x124c3338a0a8ea3 0x200e0d48aa28fc7 0xec2156c4510559))) (q (q (w 0xba4017485786fe 0x21ce44c888e90df 0xc9413b80f1005d 0x2a54005895705d2) (w 0x21cc0c582971112 0x12441d8487d8ac2 0x2a248c56306fe 0x4441a448899112)) (q (w 0x159450643498046 0xd261f7866d0692 0x12462b180150921 0x22f443d8af504e1) (w 0x11e4b3804690f7 0x1a6c27986eb07c1 0x227651786388dd7 0x22be57b88831661)))))))) (q (q (q (q (q (q (q (w 0xdfc477c3eb0761 0xfac24e83b091eb 0x18e2480c56106fe 0x2a487c8950ac2) (w 0x62c2a5495380a6 0xcac24b83b092ab 0xfae2b1837f07d6 0x2bda4adca8515ed)) (q (w 0x1845a9496b960e 0xd2a4bbcaef0a26 0x2bbc447434b870e 0xb44169802e9417) (w 0x16341a2850a85a3 0x2664594800a8b1b 0x62c09a81b89427 0x223a50cc29103e6))) (q (q (w 0xc940174a23862e 0x2160428022946f 0xe1c174832501e9 0x2141bf854e947b) (w 0xd9c560802e947f 0x2966070802294af 0x832537c37f1511 0x184c3d94a718076)) (q (w 0x19b408588d0954f 0x2ace30987be8217 0x6e255ac3870da1 0x234255ec12f0312) (w 0x16745e64ac18cda 0x2458f4ac7805e 0x2ae40b582089593 0xba45634aed81c2)))) (q (q (q (w 0x140c0688472958f 0x27d42084af3862e 0x286257fc0d315eb 0xfb42484a198aca) (w 0x19b445e83068923 0x19b624881f7048e 0x259c1c38aef1455 0x2664509800b0aca)) (q (w 0x2f2414b8b5c9427 0x10441bf85c110b6 0x11c431c8a9b0c62 0x158400a849908e6) (w 0x9f411782fa8b83 0x305c43e8bf09457 0x18de44a863690fb 0x2ec258cc0411155))) (q (q (w 0xb5a58fc89908d2 0x7c01088570b86 0x158400a8b1f121e 0x123460b887d17e2) (w 0x91c09a81728b87 0x259c2ce899c90fb 0x3ac22d8114921f 0x2c8e1f7833309fa)) (q (w 0x24cc06a8b2d0821 0x23dc53a863111ba 0x21f401149338932 0x2b0408581d10222) (w 0x42e0fb84910cda 0x9ca0e8c1ab1121 0x259c563466d839a 0x4dc0928a3e9583))))) (q (q (q (q (w 0x29be2b18a6e824b 0x20ea594c4591521 0x184c3b045c38b86 0x88410a4b318e96) (w 0x265c36281e0966f 0x1b4450541e1804e 0x2b4e5698ad09677 0x18e45c1805b1101)) (q (w 0xfa61f488569683 0x124c5688a2f0c56 0x16c08780a090af 0x18e2050c45b049a) (w 0x124c440801510ae 0xddc1bd835290af 0x223c0e6858a969b 0x7c00e88af010a))) (q (q (w 0x2af40aa41cd8926 0x7c443e8bf90476 0x127444c8629026a 0x445a08ad3053e) (w 0x2f6444c423b853e 0x2122c5c247053e 0x2f1243ec0b112e2 0x81a4b8c05513ae)) (q (w 0x28442b4b41853e 0x2bda050cad30ce2 0x2d3e01c802f05ba 0x10220a5c14b02e5) (w 0xa84017417388b2 0x27ec26784d30072 0x19ac089845b0666 0x44e12980110926)))) (q (q (q (w 0xe4c27880c7020d 0x18ca083c4bd1386 0x2a52150c49d112a 0x275420643938316) (w 0x27ee44b86349387 0x2fc25a9c881093e 0x2cd20e6c857039a 0x215e249801507d2)) (q (w 0x1bd45a782450f45 0x12c426684cf09a6 0x15a444b810f111e 0x1ef442b85671102) (w 0x2ba439487410c32 0x4422d81130faa 0x7343c484930b02 0x2c62089c8351062))) (q (q (w 0x13ec31f80e505ee 0x16ec058888f0962 0x22042b4889716a6 0x18643de88570aa6) (w 0x20c441a85810a2e 0xbde3ab82330926 0x124c00a83e91585 0x2d4c5f843e98cd6)) (q (w 0xbdc3ea866b07d2 0x1cc439487230e82 0x44c3ab82330bfa 0x123428b81cd0f12) (w 0x14f411d80a08227 0x28659f85c30a76 0x1ef45a982a10ea9 0x2fc20e6c6710c32)))))) (q (q (q (q (q (w 0x20341a5800b0726 0x23244738709020e 0x5439587290e66 0x7c455e89650872) (w 0x1fec46581990ad2 0x11ec24c849d1132 0x41e17a80870a2e 0x7c630c87550f79)) (q (w 0x2843c481cd020e 0x20d441b81131046 0x170c29e853b167e 0x12c44398bf0820f) (w 0xad445787bc8477 0x159c11d863f0c32 0x1f45c5423b8ad2 0x17ec2fe8425167a))) (q (q (w 0x43411d874511b2 0x2840e681071102 0x20d42c085170022 0x2cfc41b81131062) (w 0x1f62e1853d0a76 0x2d04239813113a5 0x220412384b11536 0x1ef2050c29f0c72)) (q (w 0x18fc30c82b510f6 0x162c31c85670142 0x2865698671053e 0x11ec24c89a90ff5) (w 0x7c4083c7570f12 0x232439487410142 0x1f439d85fb0e56 0x160429d81131046)))) (q (q (q (w 0x2cfc41a88371062 0x7c628b85c30a7a 0x7840cf819d14cd 0x12c43d1806d0596) (w 0x8cc058888f0cde 0x30c2a985bb05ea 0x22042b48a1f17e2 0x41c0f885530ace)) (q (w 0x2843c48233039a 0x23243918741110a 0x17ec39587310e52 0x145c03e873b0eae) (w 0x20c441a858102ae 0x2cfc41b81131046 0x12342e1853d0a76 0xe8c5e2841080db))) (q (q (w 0x18c414a8a2f075a 0x42203ec4990c6a 0xe4c44440a181d2 0x17454f40c38316) (w 0x1b6036883a820f 0x104028843f0de1 0x83400583ef0436 0x69c0d485dd040e)) (q (w 0x11ec18b81ab1362 0x2f2413782ea8213 0x201430987b48227 0xc5c084818b033f) (w 0x152c1c3811308e6 0x194c3f18adf16b2 0x196c2cc84d10bde 0x259c2b28af28213))))) (q (q (q (q (w 0x5c408541cd8b9a 0xd241e0853f040e 0x152c08482d5117a 0x194c0e682e916b2) (w 0x1664268865b0922 0x574607410980da 0x152c551820c8217 0x166408580e101c6)) (q (w 0x14dc084806d02ba 0x736230836c81c3 0x2bb203dc07b0015 0x14fc08581e181c6) (w 0x386084806d01c2 0x384085c65515a5 0x26c406140e180da 0x14fc47a8023150a))) (q (q (w 0x38400a806d0b32 0x30e0368c0f1432 0x15240c9857b13ad 0x256c0428a4905ca) (w 0x30c00f801d0162 0x30e070806d0b32 0x19442f7811308e5 0xbc26f84728227)) (q (w 0xe1c0058a7103e3 0x2f740d581a90467 0x26c4174854b0a92 0x38429f88f50046) (w 0x8ee0368599002a 0x15245ee81ab0465 0x26c409a82e90a96 0x8ec119cc0f0b32)))) (q (q (q (w 0x2aaa137c0e100da 0x30c085805b129a 0x1b42cc854b1546 0x2fda14fc26f003a) (w 0x1b400580550bde 0x137c5e484728597 0xa7c16582eb958e 0x74564801f01c2)) (q (w 0x1b42cc80c304de 0xb2e3f38816853f 0x12c426c80690832 0x274c0058473007e) (w 0x239c175800b00aa 0x14dc0a085fb0e52 0x7c00e8ac9053e 0x166428b80c304de))) (q (q (w 0x384084806d0216 0x21ec1bf87428187 0x2b8c005414185aa 0x50400e8ac9026e) (w 0x38429f88f50476 0x50603680c3002a 0xb6c11dc4df0ca5 0x7c43f83f084df)) (q (w 0x14dc0fb85dd0466 0x19741378ac70282 0x1b42cc80e10186 0x16c13040c38212) (w 0x237c5518a83041a 0x259c14980b1010a 0x301a042c5630aca 0x38623984df0ca2))))))) (q (q (q (q (q (q (w 0x506313861308e9 0x42c061808510d5 0x2bb4447408580da 0x8ce149895b0ca2) (w 0x2e0a0f0c1e112cd 0x2a9c3f9405b80b6 0xa7e4b88bd68527 0x34c0b2854701c1)) (q (w 0x4c41068a83178a 0xa7c004834f12ea 0x78441c814104f6 0x154c04285370466) (w 0x15944b385cd0b9e 0x17ec395873d0ac6 0x166406185ed10ba 0x145c036810b0212))) (q (q (w 0x38616a895a810b 0x1efc3b488870f2d 0x86c15a8ba70c26 0x374187830b1212) (w 0x19442394109853a 0x7865b880d314d2 0xe1401782d9079d 0x7840918aa30aa2)) (q (w 0x1664137810b0212 0x36410440e181c2 0xa74070824711a2 0x259c2b28563010a) (w 0x1b406185cb0b9e 0x152c0d48a7e810b 0x2142cc86bd0bde 0x25dc01140c380da)))) (q (q (q (w 0xf9449b830a81c3 0x22f40fa8a0d022e 0x74061865d04de 0xfac156876f01c2) (w 0x21403685990a7e 0xe1c5c340c3802a 0x4d44d88549041a 0x386011859903a2)) (q (w 0x384084c021181d 0x7428940e180da 0x5406180e10217 0x16c23140c3810a) (w 0x11dc23880d509a2 0x25dc20689f50a7e 0x17b424d80610216 0x21406189670aca))) (q (q (w 0x16644aa405b80da 0x1c9a061c06d010b 0x3862cc865b07de 0x2a6c2398bc9005d) (w 0x6142cc864305d2 0x26c409c80210ba6 0x57406182ab0b32 0x48e036853f01c2)) (q (w 0xe1c089823b005d 0x1d0c174854b17ba 0x48c09cc5990042 0x1b429f80e102ba) (w 0x2b840d5891081c3 0x384091c01d0b32 0xe8457b40e180da 0x16641748549115a))))) (q (q (q (q (w 0x746036831712fe 0x2c4174832503e1 0x1b40e881e1981e 0x18da0e8c05b01c2) (w 0x74432a89011132 0x38429f801500da 0x21ac03641d180b6 0x226436c41d183a2)) (q (w 0x1b407081d103e3 0xa3457b40e180b6 0x30c2a48c0f06fe 0x746036859905aa) (w 0x9bc50683e517d9 0x291a119c5990cba 0x2743fe423b89de 0x287434c8a09042e))) (q (q (w 0x205a04ec7670476 0x2174034809d0832 0x13441ea8a69007e 0x221447387090962) (w 0x194c0e381ef0016 0x6544e987290e66 0x17bc2a58b5b15b2 0x16641378ac70bda)) (q (w 0x8cc32e8c0f1592 0x14fc07081d10cd2 0x27602d806d0a2e 0x28f4070c3670015) (w 0x64444f85991332 0x223a119c97f04e2 0x8cc2a58191113e 0x166432d80850c8a)))) (q (q (q (w 0xb8c172886e810b 0x137426f8a368467 0x166404282330ca6 0x21ca042c05b00da) (w 0x1b62119c1230ca2 0x19541198653163e 0x2160368599010a 0x137426886970a91)) (q (w 0x7dc16a85dd0ca6 0x1b42cc80850cba 0x74a042c09d0a6e 0x2145ed409d870e) (w 0x48e09181f0810b 0x1a5a042c06d010a 0x16643298adf05d2 0x42600f810883a7))) (q (q (w 0x74e0e984dd07e1 0x1b40618aef03c1 0x2d7420840c3810a 0x137c26e8bea83c3) (w 0x39422c811a83e3 0x8ce05780570816 0x195441c80c30f15 0x14dc555423b80da)) (q (w 0x2bbc0d385dd03a6 0x152c1c38113091e 0x194c2f78b5915be 0x4242cc80850b82) (w 0xba089c06d0476 0xfc42ee828d83da 0x8cc607429d8a7e 0xaac04e800b0272)))))) (q (q (q (q (q (w 0x166400a829d158e 0x137c26884dd0212 0x21411d811303e2 0x24cc061806d00b6) (w 0x194a04ec0850476 0xf945f4826f126e 0x126c577804703a6 0x4242cc826f091e)) (q (w 0x11ca023c06d0cba 0x7dc2ee40c383c2 0x19742cc853f03a6 0xda4204411380da) (w 0x1344089802f038e 0x424023887f0186 0x19741378085002a 0x7440368599013a))) (q (q (w 0x15845ed4047813a 0x2e440614085808e 0x1eec39687b6813b 0x1ecc39488e70f7e) (w 0x266400541098c26 0xe1c017811385c6 0x21fc23b84df0462 0x16642b2849b1416)) (q (w 0x259c04280b100da 0x25fc3044139808e 0x4e444f888f08f2 0x29242b2856100b6) (w 0x11c04289670162 0x1344511413980da 0x159403680850272 0x35c46a4085808e)))) (q (q (q (w 0x9bc32982d91726 0x38c562830a8273 0x94c18641c781ba 0xd8c231853f021a) (w 0x17b45348411081a 0x151c0eb410d80da 0x97c068816508ee 0x20e20b2c3070616)) (q (w 0x1cf40b2827b0282 0x17bc42e85fb0e56 0x71c01782d9021a 0x154c28b813909ba) (w 0x436036826f0bda 0x134424a81110a05 0x43416a896a8223 0x259c2b180850222))) (q (q (w 0x172c2e785cd0ac2 0x1b42cc805b008e 0x9f41178682808f 0x1f7c3e3879300b7) (w 0x436082808c810b 0x2172088c5ef0f45 0x34459141398bda 0x596268833308e6)) (q (w 0x20320e3c5c50f79 0x1ef20e8c8310e36 0x11c0e341d38c3a 0x7c626889fe83c3) (w 0x2eca0fbc60f1071 0x4343ab42338caa 0x1f54411880d0f46 0x1b40238232821b))))) (q (q (q (q (w 0x1f542ae87888467 0x2eca11dc8390ff6 0x16ac4254253808e 0x9be003838a84bf) (w 0x17ec3958b390475 0x1fa214ec8390477 0x74639488e703a2 0x94e119893304a5)) (q (w 0x94c2da85170475 0x1b42f688691072 0x15b414b89108477 0x8ec14fcb031132) (w 0x2c0a11dc06d03c2 0x8ec41981f70926 0x8ee03681e1008e 0xa72175c29f00d9))) (q (q (w 0x1b42da85170272 0xa760f082eb04a6 0x204442584290ab9 0x7dc3c687d90ffe) (w 0xbac14e816508f6 0x8ec29b80670e56 0x78402385b50a2e 0x94c03682330bda)) (q (w 0x596454811080cf 0x7dc5818b2f1131 0x19c0f080471066 0x205a033c06d0466) (w 0x7da0f0c8050852 0x11c03388330cd2 0x19e4b382e8808f 0x48a023c047106d)))) (q (q (q (w 0xe1459d41238ac2 0x19c346887e83ef 0x3bc1184233870a 0x227c2d082e31426) (w 0x10440788b5c8463 0xe8423c423b88e6 0xa76075802e84a7 0x382175c4730a06)) (q (w 0xb6432940e185ca 0xdfc35f42f78b42 0x91e1238b20864b 0xabe44881ab055d) (w 0x1b42199c3431151 0x2f3455f4349870a 0xd3e2d389788697 0x1f0211dc48f0475))) (q (q (w 0x1f0c3d987b7043e 0x22045e443698f7e 0x11c4055837f06db 0x1264239809d1536) (w 0xf3e2f7806c813b 0x1b0a1f4c8fb0f11 0x99c0908181025a 0xfa43c4804504fa)) (q (w 0x1e8c0a282128243 0x23243fd831f0006 0x20c439488850e56 0x99c05386b70cfe) (w 0x22ac0dc80c702fe 0x28ac13e81d905fa 0x1a240cc872b0d42 0xfa409487890e6a)))))))))) (w 0x96c72b0d92 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220456510832658),(7,8052928732750802665032831071485976),(10,129758010237125),(13,58488547073515931913835093444899635228),(19,222656339492894),(27,15975263202939601338387),(28,534854781291855223646099546248),(30,117659959255191),(33,11363487116369768685587),(34,11806208975238511042597),(35,1117025214377279707),(45,66498779274552056658485301),(51,1085496717511090332),(54,1144050660432199899),(59,10256777031044749778965),(61,968380583385440407),(62,1153060607526346933),(64,7527127368819182772372),(66,5111711978120038397104955753201785),(70,693273021577830176428665282580),(76,41210124826677110246065858751696650388),(78,626469599635688664952007729338),(79,9187383865151929393302),(80,10625756950164750401559),(89,873801142920011931),(97,67103500542409780936261790),(100,841895944026637555944877654045),(101,1531272257522343965),(102,106389051217824414873919509),(103,1531272257522507853),(112,631425590553520425547173478559),(119,8228243272802927886523),(122,8191340770308690239662),(131,990909029500035225),(132,933476311120909793757267730526),(133,986405429537317021),(134,5679629350844683287914051453517844),(136,2089014),(137,77077802709064273244840082),(144,29233534382872013802842290333625170862597355143194),(145,1148557009375551707),(146,584378731015118026148848926885),(150,10408628904014010298410969495289078446595564026183542040295873359485583378),(156,1148554259455443033),(157,70124486750212318741995656),(160,940910600448620940967193444412),(165,55617340003330373889319048),(168,8523323606392395554974),(169,77077507286426321207722147),(174,1135030266232471725),(176,1080992568865448047),(178,77072821421567847019372567),(179,9371810782839703068731),(180,71938096822548198619160739),(182,101716705083529),(185,990909029500354713),(188,70124486727690471777525896),(207,138552693702740),(208,13577312605488242360365),(209,139104395993275),(215,9298010295745849467036),(223,1396146674501804054),(224,1396176911138742319),(226,986399931912011934),(227,1917114),(230,41210611658986027591526183109144019080),(232,13909880977152463847512),(233,1523819),(234,579413671530262612657850040474),(239,105564391481393),(240,9298122900026426335321),(241,11216124833512066236456),(242,9408830389920308936850),(248,1153061709319774427),(251,71939757236704607479652539),(263,6936804533563641110676),(268,1058450378587398298),(271,4464621031426389368905),(273,614085967448978315447620894901),(276,864783495552507959),(277,864791194214801465),(278,1693419987324821589),(280,77077913389544660568547515),(281,9408924974309583839439),(282,136347026006057),(283,36574175493945281862967337),(285,68010268694097047655538874),(288,633901772826652601057090658480),(291,918840439003750548),(292,7527140881267734896796),(293,6896635817718628974937810970255414),(297,999920628009640090),(300,127242910916704578211946521),(303,9298212978621948969053),(309,2040042),(311,1053955576194228371),(326,1085480771773603998),(329,138551888396360),(334,113261375922331),(335,1148557009375420603),(336,9445872506202220093627),(337,9445872496855834173626),(341,1135012671898730676),(342,1013430326977437892),(343,76171108344352201986490524),(352,11437373174605322559519),(356,9445881516150320775343),(357,138552827920470),(358,11806208973589176557600),(359,72846562340426815028764842),(360,113262651236539),(363,8892402629446632571036),(368,41874738836952595795633343026619949204),(371,105565599031351),(372,1085497268340744399),(373,633893310382813304694974824622),(374,918837140468826260),(375,1153060607727730907),(376,8191345281054807646370),(379,9445881516150320799919),(385,4464494907544125743129),(392,12617996333166656790595),(395,123709890977964),(397,628946084214071732561113546947),(399,12544200349672429690947),(402,1071985918763294925),(406,124830224987388032319029375),(408,8633941017688607113279),(409,31133049939865333999656983),(410,8080606259921722556562),(412,12617969311018197213206),(413,255037713608681681500409880597),(415,71335294317890092899213499),(420,1071985918628978861),(421,42373970163508593561573356679871053979),(422,8228225251256720482498),(423,1148547663123931343),(429,66498779297111294199693458),(432,542282119923364961535164383378),(435,9298158932676165722259),(436,594281949503896141948596985914),(438,5132038960215044953374242639151259),(442,8560262141533687939208),(449,7637866384454172639403),(457,8670956106328527184019),(462,131956429430987),(474,106398090135931332913127456),(475,13577312604388730855503),(476,1540279456911450134),(477,1540292101362344015),(478,38084705520614419095470110),(480,102266259726501),(481,9408843900718117511326),(487,1117020816129351863),(492,106389051217826065685258313),(493,111225344864161332294426697),(500,11364005063862826524708),(501,8892389109851255054537),(511,4464580488583174455316),(525,14020088505352482988085),(527,1612415117818658854),(528,8191345281054807646380),(533,1008923978503487577),(541,123159664648287),(546,140754468823221),(547,77380144799411771832705225),(553,8191345281054673428652),(570,9298167936026860560442),(575,109962438058089),(582,1917055),(594,123709890928812),(611,1144037465285902431),(613,34155032438498081972142108),(635,1157548814259364036),(648,855787295844196525),(660,1761382),(663,105565600006207),(664,13872915423709123903573),(666,6863004037123065208978),(672,1139540462862295213),(695,138554573168874),(696,1071985916682657962),(701,8117553783566612283539),(710,13208440771110232580175),(712,33854018603831621241389086),(714,38085258972482823352860702),(726,999919528095088794),(727,11437553330685716389913),(731,6490997537323502481006968720310328),(744,1067459227311104173),(746,767592344971126034494074978376),(769,626468994619286449688080244892),(784,14499708363665591451706),(786,767598993767958985974502326310),(820,139104395944129),(822,846779546028302490),(826,213859441066002),(827,70125372288515545213763736),(828,216058464321554),(829,216059135492124),(830,218257487577106),(832,224855362748446),(833,66498779274552056322916405),(834,1589837195895308344),(835,3481897),(836,3547457),(837,1697908742471475270),(839,213310356422684),(840,2878034374362090684444),(841,217708402933788),(842,220457316237342),(845,213860246470686),(846,1139547610761879745),(847,217708537167902),(848,3416379),(849,3416411),(850,1139543212782231733),(851,3219733),(852,1825525815142730859966071876837394),(854,1541641414099589639752234892959762),(856,2547993),(857,3514649),(858,8117526769666906030235),(860,23576414872910430543773720),(861,2367765),(864,4868347815329774526725513747595316),(867,13208377722364716834889),(868,3416373),(869,11437274092114985525270),(871,3449143),(872,130857655943341),(873,1058466322244468931),(874,71032620136623418419798216),(875,13909137799641668452384),(876,1148557009375559900),(877,828761848514101396),(879,3219781),(884,3481929),(885,479136183784248836259495849087835696267294),(888,4464526445387645911060),(889,3449173),(890,14093884489946221781047),(891,3449175),(892,2064633),(893,8781708647608557986005),(894,9298240007917838893258),(895,7527140881267734954138),(896,1117015867252736089),(897,837759151493054619),(898,14130642861308592717856),(900,3514721),(901,76171182144862936817508547),(902,13245271212161739063376),(903,3449191),(904,3481959),(905,1139547610694770881),(906,12617996333166656397331),(907,200665972703260),(908,1117015866313211993),(909,12618036868861905264713),(910,201765618565150),(911,1013430326977274009),(913,3481969),(914,13872496536163998695449),(919,7822284278442500808763),(923,9445872513348911407290),(924,7969952814327376576658),(926,3416445),(927,138554573144173),(928,3383679),(932,1148557008301629628),(935,9150548940841559203929),(936,105563922063512),(940,846820508001719015980996952119),(946,851279295821291666),(949,886437612311621326649788203072),(950,9150593984537367584857),(951,959377234703327385),(952,6288116494234704843226664334442552),(962,886437612311621326649788104756),(965,1523837),(967,824258248953856148),(988,14631256191),(1013,990909029164687507),(1024,8855473099851233566804),(1025,11476992165),(1028,23576414872910430543740949),(1037,117654254510171),(1040,2039862),(1044,9372026976514685665375),(1069,112161730027669),(1070,1117015867253227609),(1071,123159664599129),(1072,136355549855849),(1073,9150449851756031451193),(1074,864791196093849657),(1075,7084396501100978446393),(1076,1117015867253129305),(1078,1693419987928932440),(1080,1693419987928932408),(1082,215509513912350),(1083,2877989338365145890834),(1084,31132717844420014532444178),(1086,4807512974382910690750731004510365),(1087,1148547112361484495),(1088,139104127639708),(1089,1139539911093215405),(1090,3383607),(1093,13208377722364784074790),(1094,140203773485214),(1095,8670969634721742938284),(1096,1071985916615409820),(1097,9334908288042316177562),(1098,139101912670395),(1099,1139541013624758459),(1100,139103053766828),(1101,28413151358217949832331284),(1102,1139540462862434485),(1103,140202699612334),(1104,11437445230550160171049),(1105,9298167941526634266821),(1106,999920078253678739),(1107,8117553784117240520858),(1108,31133049939862585220587543),(1109,4464580473188065386516),(1110,140201558532283),(1112,986401580642582683),(1113,140754468577483),(1114,1067474072664383642),(1115,130305752391836),(1116,986401031960510622),(1117,1071985917487964323),(1118,112163139592373),(1119,1860047126223708230),(1120,12618036867212637823055),(1121,108211478896886720471162959),(1122,12618117935304666701894),(1123,3088743),(1124,3416405),(1125,139101912703165),(1126,1013431976647631002),(1127,4464508415594027458596),(1129,990910679573176515),(1131,9371950397727291392174),(1132,3449209),(1133,990910679573176521),(1134,139104396091548),(1136,106389641527148872540430368),(1137,13208364209916567281737),(1138,4464575988282216226838),(1139,3383639),(1140,1148557009039925468),(1141,36573843380489414056116280),(1142,1693419986250899511),(1143,72846488485888830205403332),(1144,1153060608600137921),(1145,1004420376862843026),(1147,1153060609002741948),(1148,544982288182976537),(1149,11363739320698083385380),(1150,8154438278809367519396),(1151,36573843430032308693557321),(1153,11806208971939237896224),(1154,29319329160039565072105505),(1155,93694961046369001632358425),(1157,111225344855152483302449200),(1158,111225344864161882050404425),(1159,8892389100502855819420),(1160,1148557009375559868),(1161,70730351788226115544768659),(1162,12617996333166656675865),(1163,3088727),(1164,106389051217826615440678933),(1165,1693419986049572889),(1166,106389641527147773230243913),(1167,13872496541113814622293),(1168,4464621025928227291209),(1169,74961259993875254596665493),(1170,959370086870974611),(1171,106389936747113295601434697),(1172,13208377722364784074822),(1173,628946084214071732561180844234),(1174,1148549312391266462),(1175,767553957406875633023147507767),(1176,4464580490782399176772),(1177,1153060609002791125),(1178,128656686538949),(1180,7084401006900703273116),(1181,77380661380308926557708457),(1182,9445872506752915439797),(1183,11437445232199628939305),(1184,1067476271016558792),(1185,12544348973408069525572),(1186,139103322218668),(1187,139103053717676),(1188,1697890048626040868),(1189,12618036865012607672345),(1191,128657827389637),(1192,131957302050973),(1193,959373384130699413),(1195,1058450378654703779),(1196,1008928922883293336),(1197,8670956115124821647541),(1198,1139547610761666747),(1199,104466155388989),(1200,9445818464106941358256),(1201,93695846661227923003342903),(1203,132507057873052),(1204,1058458075168858268),(1206,132507192090782),(1207,122608164495519),(1209,11437373172956055117849),(1213,1062978719642771663),(1214,9298082356639026282652),(1216,7647047844221995566671809110065212),(1217,1004404981955256466),(1218,1035950524204638402),(1219,1004420376862851223),(1220,122609439637699),(1221,15704998013),(1222,886441239310459122617369034876),(1223,1085498367852232860),(1224,8892402629444485013660),(1225,131403384914083),(1226,72846562344929316084162736),(1227,34155733437280435375947804),(1229,8560293671679284551816),(1230,8781713157803979694253),(1231,1153060608600088769),(1232,2089062),(1233,846823529135496283452978421785),(1234,8855491107651666583633),(1235,1153060608600088764),(1237,1769967986112372780),(1238,96717644530287048760139807),(1239,1153060608599883932),(1240,1071986469458256035),(1241,995407680587128986),(1242,12544182333623511719955),(1243,1693419986855043128),(1244,36573400640615595303673875),(1245,164712784203381060304669810682378391371804),(1246,1761334),(1247,118205620691001),(1248,9371810782839703584831),(1249,8117540287061783961752),(1250,462799306919490355346504152959616456818706),(1251,1499238),(1252,69826572574774),(1253,986394981894971547),(1254,66498779238544706291056787),(1255,1139539913106489500),(1256,8855301946572114747451),(1258,98966449619093),(1260,120960977551519),(1261,4464580490782332067908),(1262,106389641527148872473321501),(1263,1053954476615459010),(1264,77682819034727140338393290),(1265,131956831412335),(1266,1139531116745236628),(1267,990910129816936596),(1268,990910129817329860),(1269,12617996333166656823363),(1270,111225344864159682557222981),(1271,446488685248939730403087891663531482316854),(1272,8117526766917053014168),(1273,77380661348776582005170366),(1274,13624737989),(1275,990910679573160136),(1276,9445602264933326913597),(1277,9445872506752915439803),(1278,1153060607929000124),(1280,1139534415280119956),(1281,117661368910023),(1282,1013430327178862740),(1283,8744621485983115149468),(1284,12618117933655130808342),(1285,8670969634171584471212),(1287,1153060609002537116),(1288,1153060609002799260),(1290,120960776314901),(1291,990910129817362633),(1292,8892389092256921264297),(1293,117579473290164895983525910),(1296,104466155413658),(1297,8670983146620136677548),(1298,1067456478330593434),(1299,77380144799410672119652512),(1300,1035945575865442501),(1301,96718529974004236287385648),(1302,9445872493556225515707),(1303,139101912670389),(1304,31133049908326391303356434),(1305,959370087072440473),(1306,8670969634721742831774),(1308,62642161486027617442526184440708210751),(1309,1139516821349032106),(1311,71335294313368899676373162),(1312,12617996333166656675871),(1313,1693419986183954488),(1314,36573252963067570082480160),(1315,123157785583712),(1316,1148547110146531482),(1317,9372022455321329320094),(1318,1058450378587496602),(1319,299610809168213918172934742045),(1320,96725429056287803458363437),(1321,1148521271623278762),(1322,11363464596172608692259),(1323,5111716931693953180404876351537299),(1324,121509726486677),(1325,12618009845614873600022),(1326,103366958043229176145305673),(1327,1062978720179380399),(1328,871548175221081536211844767821),(1329,14093884489945752018975),(1330,8302025742198999892116),(1331,4464580473187998277668),(1332,9445602264932790018197),(1333,2039934),(1334,851282594758877330),(1335,8892389109850718036131),(1337,130305551278274),(1338,1153060609002922204),(1339,954873080286224471),(1340,106389051217824416216391709),(1341,11437274093764252966950),(1342,1153060609002799291),(1344,130306960498860),(1345,1067465274222354596),(1346,112162871140533),(1347,918837140670292132),(1348,1062978718233223331),(1349,1139515171880214698),(1350,71939794188745597435625671),(1351,70126220726137000102748296),(1352,990910679572979865),(1353,990912328102273171),(1354,986391685037899923),(1355,15237402452140289875993),(1356,1693419987928784969),(1357,1058467972988494019),(1358,1071986469458370723),(1359,990909029500002452),(1360,1139540462862295221),(1362,12618117935304666701846),(1364,810737553594581141),(1365,76171477256715677839311016),(1366,1153060607593291963),(1367,959351393294139539),(1368,1139534415213011092),(1369,126456320467046),(1370,1071985918628880557),(1371,8191340768108593004690),(1372,121508182917277),(1373,815246651786821780),(1376,8892389109847899226268),(1381,120960977461407),(1382,864779649745617045),(1383,13208332675371313324073),(1384,1153060608600146101),(1385,1153060608600137909),(1386,1153060608599826522),(1387,9335052420823920246940),(1389,6287846589754574833312759378591799),(1390,6287846589754574833312759378567223),(1392,1139541563380416668),(1394,1067456477927940244),(1395,9445872488607349317780),(1396,13872496541113814360117),(1397,13872496536164938293273),(1399,121510733455532),(1400,9335137999664885350570),(1402,990909029634605204),(1403,8670956115124821655739),(1404,126455112474729),(1405,990909029500002451),(1406,1085497268340605086),(1407,8117526770766685905051),(1408,626463553862685261213461602450),(1409,1148557009375428795),(1410,1139532216055341243),(1411,112163139592379),(1412,1148557009039925461),(1413,1058459173606678686),(1414,140203907735710),(1415,1153060609002799285),(1416,1121499673456353443),(1417,1153060608667197621),(1418,1148557009375371445),(1419,626472924255425522336682967227),(1421,72846488553457668425375913),(1422,41210611658986027296301700240565780628),(1426,9371954865034578108441),(1427,113262516986039),(1428,990909029500231833),(1429,990910129817165977),(1430,1053963273782206618),(1431,1153060609002479789),(1432,138550948593688),(1433,1917053),(1434,1139540462862434491),(1435,11437526295343385714710),(1438,136354475982937),(1439,2081020),(1441,138555110015096),(1442,17047716074),(1443,8855473093253559672903),(1444,9372081019710214209631),(1445,1121499673456353444),(1446,8486488679886291034311),(1448,614090803668837666171980791862),(1449,9445872506752915431611),(1450,815245002385178787),(1451,77077913344507015027425488),(1452,129758144225455),(1454,102265185853589),(1455,2080954),(1456,2081002),(1457,13872816334623797616744),(1459,623994323983120708371173310585),(1461,123153423212629),(1462,16913350842),(1469,108203030301612311140818985),(1470,986394983572717723),(1473,846776247090618516),(1476,8117540287062723698850),(1477,100067638714425),(1478,9408902456310238666908),(1479,544992183921860649),(1482,136351925117048),(1483,1693419987324641335),(1486,77078319276444032689422504),(1487,1053963823538151610),(1488,5172598827662191161713734290989203),(1490,873787398487720084),(1493,5152326321881675633142842877763758),(1494,8191340768108928786603),(1495,5152326321881675633140641840980141),(1496,1062978718233223341),(1497,2064618),(1498,113949892610850871248412776),(1499,999919527222878402),(1500,122608030015637),(1501,66196215769284165007417492),(1502,7859231816388424515733),(1504,71939794188731302441877650),(1505,986400480124199067),(1506,990912328102264981),(1507,131407344656581),(1508,589330793994154389098380648603),(1510,8781713157804248031390),(1511,7084387493899240202298),(1512,9335124487213648552092),(1513,626469599635503999223128817820),(1517,2064570),(1518,1148547663123570861),(1519,131953878605936),(1520,9372026984762097385631),(1521,779216205366214819),(1522,71939794188732401953521810),(1523,71031550027285117208395922),(1527,6369231270719526713488124816998426),(1528,1523839),(1529,846821716927538632809194913847),(1530,129758144315567),(1531,614076294640320205283031974036),(1533,990910679572783257),(1534,918840439003750564),(1536,75263454537274165730443410),(1537,113811936993429),(1538,8634067138823836876949),(1540,8117553799512148492474),(1541,76775645045663053291045066),(1547,2064511)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2176902 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x226424f8bd1135d 0xadc3d1418185de 0xc43ea812d0333 0x26c401780e70016) (w 0x2264314862d17ba 0x2174431846508f6 0x4840de82668063 0x1f54096c27d1456)) (q (w 0x6f605185430a5e 0x1dfc0dd82b70241 0x150c0de8783005e 0x2ac1b641218146) (w 0xe1c01884730242 0x6044f0838506fe 0x145c3de88630bda 0x1b240368bdb013a))) (q (q (w 0x1cd4344872b0d42 0x2f741a4802e8063 0x1440b881cc8243 0x1b4c005820d040e) (w 0x48401583f5151a 0x18b409a80151362 0x1b444c849d0c52 0x5245aa412195a6)) (q (w 0x2ac057800b005e 0xdfc44e88810a8e 0x11cc54d887f08e2 0xf3c01885ed0242) (w 0x274023853b02ae 0x17ea018c06d17b6 0xc404e85170272 0x1f52018c06d17b6)))) (q (q (q (w 0x1aa204ec789045e 0x1a2402288ab006a 0xfa43c485fb0e6a 0x1162fd872b0d92) (w 0xc4090c65911e1 0x1b2018cbdb00da 0x107a0b8c0310c82 0x31c022418194aa)) (q (w 0x1a8436482fd025a 0x17ec39a86890e56 0x1c440c081991156 0x1cac36487d50e62) (w 0xbc07387890bf6 0x1ef4431854308ca 0x4e44d7827b0bde 0x15dc0ab851702e2))) (q (q (w 0x1b401885a90b4e 0x1165ed849f0932 0x2f6c022864115a5 0xbba022c06d0062) (w 0xc45ed80450c82 0x2f6c036812100da 0x124c32b82ee8063 0x14f45ed806d0062)) (q (w 0x2ec23c4031808e 0x11601580070702 0x30a018c031038d 0x4143ad406d8932) (w 0x24fc3bc40e7904e 0x4b641f87db0f52 0x20da09cc61d0eed 0x272c23940318062))))) (q (q (q (q (w 0x8ec32941579536 0x60624c82ee82e3 0x20ea0ccc5e316bd 0xebc2ba41bd8b02) (w 0x2c0978be6839b 0x7660158be0825f 0xc20dec1bd1069 0x1a9431a40318332)) (q (w 0x2cbc44c8b0e8477 0x1834403436d8cc2 0x148c3ba43cf900a 0x12bc1d385e087d3) (w 0x34c03243a792ce 0x89448340658076 0x10fe3ac87a4883f 0x204c3ae88291345))) (q (q (w 0x163c31f445b8856 0x50c28642c5858a 0x3fc27841438b0a 0x2912248c4bf08c3) (w 0x16fa15dc2bb01fe 0x6740d2890309da 0x12564f68322833b 0xe0a257c1b71501)) (q (w 0xf341a64383805a 0x13ee2fc874e869b 0xbda289c4990811 0x98c0b342f78cba) (w 0x10b62168a5c82cf 0x44a07cc0f90785 0x7448741138b52 0x41e24d81068787)))) (q (q (q (w 0x3012291c22f149d 0x840404537880e 0x8ce26e82328103 0x2982121c2430495) (w 0x84573424b884e 0x14fe3178b168a77 0x1ad22aec42911d5 0x2c04060456d8932)) (q (w 0x162e1a78ba08183 0x295a0a0c6230281 0x21f4011458f8172 0x2cbc4a28b0e8b57) (w 0x14745bd45bf8cce 0x14fe29f895c8a3b 0x162a060c0050181 0x147c471458b816a))) (q (q (w 0xaee21782ba8b83 0xff22e1c04907f9 0x20da2e2c0490916 0x3b404f45cb8332) (w 0x14e44cd84e301ee 0x1eba04fc45d0022 0x1762076c763122a 0x39207bc5df1282)) (q (w 0x514518445d815e 0x239c1608a7b082e 0x22a44454539910a 0x226411d86d88b9b) (w 0x23211dc655165e 0x414112841f0d62 0x127c44a8a0e811b 0x1be43308a7d093a)))))) (q (q (q (q (q (w 0x15422e7c5f90b96 0x16a40c88113070e 0x174e1c380f48227 0x38601484df01c2) (w 0x29222eec0b70432 0xbc089c1130172 0x182645685dd0bc3 0xbc2eec2e50bb9)) (q (w 0xa8615086308c4f 0x1c32317c1db0b75 0x15e41ef86c70a36 0xb0c10e892e8c6f) (w 0x18fc17c85bc8cd7 0x1d14390870709e6 0xd0c335882085f3 0x1b3c37b8417068a))) (q (q (w 0x19ae40684271062 0x19ac3a286f51041 0x1f54411843b037a 0x178c3fd883b1062) (w 0x142a0dec7890b9e 0x2d2437a45cf8686 0x132c2de466b90b2 0x28840cb466f87be)) (q (w 0x3e007869e832f 0x9d22c9c71d0b25 0x14743a3427588da 0x18dc3e5451d97e6) (w 0x2a842b385aa8cff 0x220a2d5c1351132 0x16ac09b81b5175e 0x16ac30382068b57)))) (q (q (q (w 0x228a2d5c29515a6 0x24ac18d8bf51756 0x2624271431b870e 0x7341d68a9b13b2) (w 0xc6e1c3831b0aea 0x9a41bf8a590411 0x2e4447836708f2 0x15d40e688b484d3)) (q (w 0x25bc1bf8a84839b 0x9a44bd84e31816 0x2c05c81cd147e 0x172c12781350636) (w 0x2ebc138468d8bf2 0x4dc40181b50366 0x1a362fc85cb0d1a 0x73423c897b1815))) (q (q (w 0xdfc18d800b0172 0x8a34bca850522 0x2b2c2d98055064a 0xbcc18d802b0016) (w 0x9dc139818b0322 0x81c106825100ca 0x17a42d5868d0d2e 0x1962fc85cb037a)) (q (w 0x22046008baf0249 0x2a2c58882770162 0x2cfc0c98005052a 0x17e42e581bd00ca) (w 0x4dc0d98a9480cb 0x261c23c41259006 0x2a14101837f007e 0x25bc17942038172))))) (q (q (q (q (w 0x1962f18064840f 0xbcc033801f12b5 0x19ac3d64067805e 0x4143b142518fbe) (w 0x208c278860d0fc2 0x1bdc383874504a2 0xd4404f842b082e 0xeac2bb86d3066e)) (q (w 0x12c44b78a85064a 0xac4ec80f508f6 0xdb42fc85cb00ce 0x27e1c381bd00ca) (w 0xc6e2ce8191059d 0xc6c2f4809f0015 0x17e42e581bd00ca 0x14403c803e813f))) (q (q (w 0xfc4c3858e80a3 0x25bc134459d8172 0x1442ce8205152a 0xba2134c0b90056) (w 0xbc2bd8273095e 0x3b2174c0b905e6 0x1d0447382510c1a 0x12c41e783fd0dde)) (q (w 0x94623c857708f6 0x158c1bf82d7067e 0x2d2c543804101be 0x144134842b0b3a) (w 0x27c05c82e90056 0x17a41b6824f1432 0x172c0de80650636 0x109c411409f8bf2)))) (q (q (q (w 0x1b6c02087fb1136 0xd4429983a70c0e 0x2a141d586d3066e 0x7e4258896f1572) (w 0x11ec0ae80f5026e 0xe1c03389d90056 0xc6c2f4836d0016 0x17e42e581bd00ca)) (q (w 0x9445494067813e 0x2a1c010837f05ae 0x167402a80410856 0xba401580b900a2) (w 0xe9c56540f58636 0x182c1c9827303f2 0x15407a86070406 0x49401580510b3a))) (q (q (w 0x27c03380b905d2 0x17e42e585e90636 0x1560de806506da 0x2dc13b8a6f1509) (w 0xc6c167859b005e 0x178c02a40678326 0x172c0de806500ce 0x58431f40558bf2)) (q (w 0x2d82033c4bd00cb 0x114c005405580aa 0x20342f18054813f 0x1543898b3e80ab) (w 0x1c1403340f58bc6 0xad407d8125897a 0x11ec1478307061e 0x3ee2138665155a))))))) (q (q (q (q (q (q (w 0x964121851d08b5 0x1d1437986f70e1e 0x12f42138067024a 0x10fa092c25704aa) (w 0x19c09287450dee 0x3ec12b853f056a 0x1994556847b097a 0x90407a883b084e)) (q (w 0x2ab434e88990362 0x1542fc85cb0cca 0x3d45a288230ff6 0x19a459f40678bc6) (w 0x20342f1805500ce 0x19e13a8bb080ab 0xaca07acb530541 0x6cc09e40fb836e))) (q (q (w 0x1562f38054824b 0x19603286150661 0x157a09ec21d0429 0x4b43e1415d8e2e) (w 0xdc41d283f4825b 0x4a40bb416186e6 0x1bb41f04177827e 0x7e624f88dc837b)) (q (w 0x1dca101c66d04ed 0x1eec3e987a1127e 0x90e55988428483 0x53e0f6814f02f5) (w 0x5ee014802b0ba5 0x2dc1b382190015 0x198c07a424f82f6 0x6645b08055167e)))) (q (q (q (w 0x6340c1809e8333 0x26cc2394183914a 0x9561f4883084a3 0x20c43d18acf0ee9) (w 0x1fa212bc80d0fd2 0xc5c281425584aa 0x133c2ef81f5060a 0x178c0cc425987ce)) (q (w 0x22040c580668333 0x127444a8899093e 0x9a62f2819880cf 0x9da129c2531225) (w 0x7c4be4275830e 0x2e412988a4859f 0x62c2b2854a84a7 0x1e8c4b9875685af))) (q (q (w 0xc163c482e9901a 0x1120cbc19704f1 0x11623c847101ae 0x18a13cc387156d) (w 0x19fc3e7430f94d2 0x203218bc7d70fa6 0x1d5c3d187bd011a 0xc5c3ec431b9046)) (q (w 0x106c3c043178fb6 0x155418b433f8c26 0x270a18bc7db0fb2 0x3821b3c5ad15de) (w 0x169c0fb40e18056 0x44c017836d89ba 0x21e410b40e181c2 0x5865148160842f))))) (q (q (q (q (w 0xfa1b8c1050e95 0xc6c3ea43938806 0x1d5a1d3c0410637 0x6a413b43ab820a) (w 0xbf20d4c2ed0522 0x126420843cf8206 0xfa614288aa87c3 0x3ba20dc3f10bb5)) (q (w 0x1640d440ef85c6 0x20b449087f2884f 0x1954499442b90a2 0x114e32b8180887f) (w 0x205c3ef841f0f59 0x147629287e888b7 0x2152299c22b0bfd 0x18dc420453f972a))) (q (q (w 0x2054424882b109e 0x1b1c41945558fe2 0x203441888350fd2 0x15542fd87310e22) (w 0x28b431a45558e7e 0x1c4410087848abf 0x219439587310d92 0x218443488370bf6)) (q (w 0x2ab431a827b0ac7 0x1a0c4fc83168acb 0x26343c2822107d2 0x2d442fd87310e22) (w 0x24c04b8565106e 0x1044204804108c6 0x24e43088690446 0x17bc049855f0aa9)))) (q (q (q (w 0x136426888690c86 0x178c2f580f910c2 0x13bc30789a48127 0x1ccc3888709131a) (w 0x20dc2fd88230e62 0x12c4049847b0932 0x218426c84d110d2 0xa8a049c5e30bd6)) (q (w 0x16c3b540f98cb2 0xda439887110f0a 0x218443488370bf6 0x21a42aa405b8446) (w 0x254450342a390c2 0x18c431a807d06d3 0x178c15180f90c86 0x24c26884d90bd6))) (q (q (w 0x1a0a049c093173e 0x1e143b582a3850a 0x17fc3988711131a 0x6bc186455590ca) (w 0xc5c3ef41af8612 0x63445682708613 0x6d42ed418d805e 0x2a0bec1f302fa)) (q (w 0x1c4412b418d831a 0x9542fd83178e62 0x136443484df051a 0x190c32680f70bde) (w 0x13442f585e3008e 0x3da049c09309ba 0x9562d0865d03de 0x24e2f18093106d)))))) (q (q (q (q (q (w 0x1e2428f822f07d1 0xa3641887e90faa 0x132a12ac255005d 0x257c2b143e981fe) (w 0x18c22682e30bde 0xec17181831516 0x144c061804101a6 0x11cc2f585e307c2)) (q (w 0x24c23889350052 0x8bc1514063805a 0x1cc4388898d0f0a 0x88c18488610bf6) (w 0xb449a85eb10d2 0x178c031809308e2 0x7a420d40638bda 0x9c407d82b3059e))) (q (q (w 0xb417180b10306 0x11cc11180c30b42 0x11c401689350052 0x178c023843f0126) (w 0x18e2f680630bd6 0x2632069c6590301 0x17ec39887111666 0x17ac43480d310c2)) (q (w 0x24c03182f70bc6 0x22dc31c40638bda 0x22e444a40fb84da 0x2dc07d864504e2) (w 0x18c23984710162 0x16a07dc0930302 0x11c42f580fb13ea 0x155202dc5e30126)))) (q (q (q (w 0x17bc4fa88690446 0x16c2f1809308e2 0xddc124405b8bd6 0x2dc0e2800b005e) (w 0x2db416a88a50162 0x11cc031805b01a6 0x16e2f6809308e2 0x5f4138812502a5)) (q (w 0xefc0f28023030e 0x25c04a802f06ee 0x11c208840913aa 0x2dc05888a50bd6) (w 0x178c049847108e6 0x219418b85fe81f7 0x147c3f4412590d2 0x7cc32285de82fb))) (q (q (w 0xddc1df8023024a 0x2c342f780fb005e 0x2dc05885eb008e 0x24c238806308e6) (w 0x3ee2f1805b0446 0xb54092cb0d0ca5 0x2dc4fa80fb0cba 0x16c049847308e2)) (q (w 0x104146808481f7 0x88c2f580fb0822 0x27d42f1805b087e 0x6ba0f2c09308e2) (w 0x102405589d5012e 0x167c14e802f0822 0x197421f84730ca6 0x6bc07880c2835f))))) (q (q (q (q (w 0x24c23985e30446 0x11c407d81e513ea 0x17b402d80630126 0x1fcc0be88e280b7) (w 0x1c445998843102e 0x7042c940638e62 0x1e343d382c11186 0x239c442860f1022)) (q (w 0x17fc39887110e52 0x20c40be87d510ca 0x21942ff80631072 0x3ee24c8bb280c7) (w 0x262c5b3405b80b6 0x7ce2f1883683cb 0x114c41c405b80b6 0x183c124c09300b6))) (q (q (w 0x123c4fa840a84db 0x160c19c8216851b 0x1d6c2e080710086 0x104160828d08aa) (w 0x1b24388888511ce 0x1cac39887291156 0x10cc28f8ae9050a 0x1fb4423878d0fb2)) (q (w 0x2d44136883d1022 0x17bc43282490bd6 0x24c02d848f08e2 0x11543a840438bc6) (w 0x23342478b570a06 0xb8c16442178cb6 0xfb41f3838b038a 0x123c238865b042e)))) (q (q (q (w 0x2baa10bc8cd016e 0x1d8428f87110e62 0x1fcc3ef8817131a 0x1c7c30782499086) (w 0x16c22982170086 0x2d42136c5eb0126 0x1ca4473894b0bde 0x2044423875b10da)) (q (w 0x13ec2f1826d107a 0x16c10b80430e3e 0x1fb2136c5eb0126 0x1c7c124826d0c1e) (w 0x114c2f582170086 0x114c5b6809300b6 0x2032021c09300b6 0x85e41887e90b82))) (q (q (w 0x114c2f180431685 0xc3a021c09300b6 0x72c22a82710512 0x16c420484110306) (w 0x2e432989f30796 0x123c23888cd05aa 0x147c3f741cb8cbe 0x72c0f242498a32)) (q (w 0x24c02184530bd6 0x2dc09241cb80b6 0x24d2092c65f05aa 0x11c40b8865304b2) (w 0x6ba0b8c65f091e 0xb6c011830b0536 0xbc1f685c90156 0x167c5e3829d05d6)))))))) (q (q (q (q (q (q (q (w 0x11c17b812502e2 0x23342f585e30396 0x197c049848f08e2 0x178c5a1805b0086) (w 0x17b4049805b08a6 0x16e089889e8087 0x1c6a049c9ef0f51 0x147c47f412591ce)) (q (w 0x29ec19d88aa82e3 0x26b415b827d06ae 0x1edc3c386cb07be 0x5c440587cf1026) (w 0x1ca444288650126 0x1cc437487350d12 0x2f020d7c51f0bf6 0x72e029805d1102))) (q (q (w 0x37c23b89f507c1 0x18c431a888101aa 0x79602184990c86 0x147c2fd81090109) (w 0x79402d82430962 0x13642f184d110d2 0x16c14980430bd6 0x6ba042c1e50086)) (q (w 0xa4c258831d0bde 0x17ac021805b0486 0x79426c84d110d2 0x24845ef42598bc6) (w 0x9b623d842b148e 0x16c1498259010a 0x13440f284b10086 0x13742f08042810b)))) (q (q (q (w 0x5c43b8425989be 0x17ec39488850452 0x17c17041718a3e 0x118c36a8c088453) (w 0x24c38581710452 0x1cc437485ef0c9a 0xa4c28f84b10bf6 0x21a40f282590486)) (q (w 0x88c18e85eb0086 0x134426c85e3010a 0x79412c829304da 0x72a042c4d10962) (w 0x1b4c5e2846306fe 0x24e24c83e10a26 0x2152092c1250dcd 0xc7404981718c26))) (q (q (w 0xf7c3e2812506ae 0x44c2d483410a36 0x20ac4208815109e 0x10c04287f1113e) (w 0x17ac26e83510962 0x178c26c84d110d2 0x24e0d385da810b 0x16c3c541258a9a)) (q (w 0x21421f81cb9072 0x22c35c40858086 0x160c1ac84f301d2 0xd0447289dd07be) (w 0x1fcc40b885111c6 0x1cc438886e9105a 0x22e2fd87330e12 0x178c43488ff1341))))) (q (q (q (q (w 0x203426c84b109a2 0x268412487e909b2 0x11ec18e822283cb 0xd041ef892106ae) (w 0x21a43dd87b70f86 0x1cc437486130492 0x19644cf42238bf6 0x79402382548453)) (q (w 0x13442f584df09ba 0x5c20f2c0850bc6 0x44c3e280850452 0x178c0f28043113e) (w 0x1b454d8bb6810b 0x11ec215406d8932 0x6bc18e80c30212 0x17bc4d082490bf6))) (q (q (w 0x17ac03688690526 0x2142f180290226 0xe5c1ab41098086 0xf7c485833f0996) (w 0x148c25f84bb0682 0x1edc3e187b10f02 0x42441c8613148e 0x194c15a8b590aa6)) (q (w 0xa403686730526 0x21402181130b52 0x1ba4391872b0e7a 0x268412485fb0e62) (w 0x1e2a084c5e310d2 0x34c41c80430226 0x20e2084c0850212 0xa4042811300da)))) (q (q (q (w 0x92411141718086 0x252c00741af90d2 0xf7c1a084bf046e 0x1eec3db87b10f2e) (w 0x1ba439183b70c26 0x17ec39488e70e62 0x154c0b881af17be 0xa4c329824916b2)) (q (w 0x21a40dd86730486 0x17b4084806d0bde 0x21401481130bd6 0x3e2f180430b52) (w 0x30c1bf8a730695 0xb454d847108e6 0x10c2d481130052 0xd043db4109810a))) (q (q (w 0x90c41c86130a1e 0x1c44149802900da 0x21842fd813f0e62 0x2bbc0f3818503ae) (w 0x1b400782d90212 0x44c2d485ed10d2 0x10c2f585e30052 0x15a42a0400f810a)) (q (w 0x7dc01741098932 0x10c042865305ca 0x4fc2d38626827f 0x10c0428a0b0212) (w 0x42400785e30ce6 0x3e02180851416 0xb54145895701c1 0x10c5058109001e)))))) (q (q (q (q (q (w 0x19045e4400f810a 0xdfc070c0ab1102 0x11cc54d847100da 0x21402184990302) (w 0x11ca007c00f17b6 0x424313406d93e2 0x4fe505811306da 0x282a0b8c0850086)) (q (w 0x10c042859905ae 0x2a6c5db80c2835f 0xbc5ee804283af 0x75c24d8aef12ce) (w 0x3c0d78043010a 0x6be021800f0466 0xdfc05589671791 0x2ae54d847108e6))) (q (q (w 0x259c1f880930a95 0x2ac24d8aef092e 0x11c04281af0056 0x3c2cc85eb0bc6) (w 0xf0455d400f8086 0x114005854d00b2 0x1164d8802d070a 0x123c0b881d70085)) (q (w 0x2f6a049c085001e 0x114c04981718bba 0x3c247887f010a 0x224a007c1f30086) (w 0x1c19383610ada 0xe8c2b684768087 0x2a4c0c640858656 0x10c042838b112a)))) (q (q (q (w 0xb8c26f84dd001e 0x1ccc359810c8087 0x24e02080858c02 0x10c03ec64300f9) (w 0xa82021c56f12a2 0x102a021c0430c86 0x8ac086418d88b2 0x17ec39986b30bde)) (q (w 0x10c5d941af90c2 0x10e26f84dd005e 0x75e00f832b06b5 0x2db20f2c53d0ced) (w 0x37c0f3c9510c72 0x3c021841106b6 0x260c53681e683e7 0x10c26f81f3165a))) (q (q (w 0x1e8c17382e883cf 0x1ca40fbc88503e7 0x8ce29982238f12 0x2db426c80f90bde) (w 0x178c0f38afb0e02 0x3e602184d9001e 0x79e1cb839109dd 0x3e211bc3191309)) (q (w 0x10e0218b6d00fa 0x1f644e8a2f15c9 0x10c24c80ef16d9 0x10e26f84dd005e) (w 0x15ca077cb3d0bfd 0x20da07cc89d00fa 0x173a021c5e30086 0x20c43ea8adb0af2))))) (q (q (q (q (w 0x203441988350f46 0x1cc43948711110a 0x219413885fd056a 0x61c0eb80d3112a) (w 0x17bc2f683b30842 0xbc449a85eb10c2 0x229423980b106b6 0x2ecc2f18471001e)) (q (w 0x299c3d641d78086 0x3ec0eb42558f26 0xb9405b8a2081f7 0x178c07d883683af) (w 0x8ac3b6809281f7 0x34c4f483e10bde 0x2184007876f0932 0x178c02180fb0bd6))) (q (q (w 0x4c40c181268127 0x79404f802f0292 0x178c42d8377169a 0x3c4f487eb0ede) (w 0x2dc238839d0822 0x60c529409f88e6 0x57e0af8be28307 0xf1c54381b903ca)) (q (w 0x2c1c581870266 0x841488183038a 0x1fac1ce80b7013e 0x3c3b7847108e6) (w 0x178c02180fb0bd6 0x144204fc0930ade 0xcd401741c585c6 0xa440e281d7001e)))) (q (q (q (w 0x96607d809f15de 0x5b4201816f06e9 0x2a1c17682d503f6 0x4cc01782710372) (w 0x5b614881c5030e 0x5b412c80b9084d 0x27c577849703ae 0x3c3b780930ade)) (q (w 0x2184042409381f6 0x17b42f580410e02 0x6d42f7807d10ce 0x34c5508b290842) (w 0x2a1402185e30932 0x3ec00780930656 0xb540af81fa80fb 0x4cc13881b9150e))) (q (q (w 0xbc42108183030e 0x27e007832b150a 0x27c57784071775 0xc9c195807d0ade) (w 0x3ec021800f0126 0x1b203ec5e3106e 0x3c021806d82e6 0x88a049c07d173e)) (q (w 0x17ac43085fb0bde 0x279454f84250896 0x10c2f1849901a6 0x3c049807d0a6e) (w 0x178c41b807d16da 0x1042f581ae8127 0x34c4f483e10eda 0x1dbc02185e30932))))))) (q (q (q (q (q (q (w 0x1f45b6800f0126 0x14dc24c80f88087 0x1f4049832b16da 0x178c41b800f0086) (w 0x10c156800e8087 0x4540478a0480fb 0x13fc1b9865f01a2 0xac1f183c709fa)) (q (w 0x15bc03e8935002a 0x1144466845308e2 0x3c021848f09a2 0x1acc432810c802b) (w 0x1d7a021c5fb0e66 0x1f743d58815011a 0x10e021882b0f8a 0x10411488610bde))) (q (q (w 0x42c440889c80fb 0x2f141bf85eb00fa 0xf84212845900b6 0x3c2f184990a26) (w 0x5203ec4d9002a 0x23626f84dd0bc2 0x2c00e81cd1799 0x116420889d506b6)) (q (w 0x6dc5ee40938812 0x7ac4ac80230616 0x794049804300ae 0x137c26e85e310c2) (w 0x102422c842500fa 0xdfc1c38041001e 0x10445e28237073a 0x16a426c85eb011a)))) (q (q (q (w 0x19442f78643002a 0xe1c5f24043913e 0x7c00e86fd0aea 0x794097889e80af) (w 0x8c00a800f0bc6 0xe1c1bf839d046e 0x42c3f58411178a 0x3c2f580431652)) (q (w 0x10e04684d9002a 0x1f644f85a90df5 0x3a021c043002a 0x2ea046c04300da) (w 0xc6a049c0290226 0x6242f7815317fa 0x22c400585eb0266 0x8c21280410126))) (q (q (w 0x1fac20489e90822 0xdfc0468b290216 0x21fc54d847108e6 0x2360218015001e) (w 0x14c13c85ed06a5 0x3c22c840f06d6 0x9740ba40538062 0x7940b4814905b2)) (q (w 0x2f341a981b50362 0x9e439c800b0896 0x6142d4800f0bc6 0xa408980530062) (w 0xdaa04fc015005a 0x20c1a9846d0726 0x27c00385ed0da2 0xfd401885ef00a6))))) (q (q (q (q (w 0xb401481130b52 0x17ac24b8aef001e 0xdb43134053802a 0x2ada04fc0150107) (w 0x20a05cc02b070a 0x10c04680530932 0x12645ed4053802a 0x27a029c08d00a6)) (q (w 0x27e24c80150226 0x6241b5889111f9 0x2ad400583530266 0x20c207ccaef0936) (w 0x58c09340fb8a16 0x2c09a81890416 0x49e369836f03ca 0x17ec398871101f5))) (q (q (w 0x3ee4308337106e 0x3ec1b58403024d 0x2e41fa80f90aee 0x178c3b6809f0062) (w 0x2342f5849715de 0x14c3b780150086 0x163a04fc5ed001e 0x2b9207cc11306da)) (q (w 0x116c3e340fb895e 0x1ca4442878b1662 0x49c2fd853e824f 0x16409a82470f1e) (w 0xfd41a981e4824f 0x5242d380448293 0x3e443080fb024e 0x16420784250896)))) (q (q (q (w 0x14c3b7809f000e 0x2bbc24b84990bd6 0x3c2f18043011a 0x191c5f24043802a) (w 0x137408388810c62 0x3c00a832709be 0x190c31a40538932 0x3c1b189e50eca)) (q (w 0x23602180530932 0x1b0204fc1ff0f11 0x27c094817903e6 0x154423780e504f6) (w 0x219408d800b031e 0x1ca4442872b0d92 0x97441b802f0bf6 0x10141b2870110c2))) (q (q (w 0x1c041d3409f864e 0x27c4408be481f3 0x126407c840d064e 0x14c04685ef125a) (w 0x137c26e822900b6 0x3c00a80430bd6 0x540e585e309b2 0x8c08480ba80a7)) (q (w 0x2360f9878880b7 0x17bc41b82230bf5 0x112c04fc8610e02 0x74058810706ce) (w 0xcac00a85e300b6 0x11cc02185eb001e 0x384029849901a6 0x5424c818108e6)))))) (q (q (q (q (q (w 0x10c029832b064e 0x18245ed405b801e 0x16b202dc05b002a 0xdb405c40bb9786) (w 0x54029805b01c3 0x2bec2f5809e80a7 0x3c2f184990452 0x137c017811309b2)) (q (w 0x2f6c00a84dd00a6 0x137426f802f0226 0x22042c5405b802a 0x5424c8473015e) (w 0x14c00780430656 0x44c041405380b6 0x162c5ee85ac80b7 0x5402d8bda813f))) (q (q (w 0x1e4557405380a6 0x3e63218ad280f3 0x83408b830b1245 0x19445418b29025e) (w 0x6dc0da80570c86 0x17bc03e85750362 0x178c2d4800b179a 0x14c07c84df09ba)) (q (w 0x3c02183270656 0x220203ec89f002a 0x28bc57d811b08ba 0x3c24c8229113a) (w 0x3ec4ce40f980b2 0x249208bcaef08d2 0x2674097c1b7036a 0xfc23780af0046)))) (q (q (q (w 0x17bc08b8afb130e 0x1f402c802f0b52 0x5426c84dd09be 0x14c00780430656) (w 0x824098826080fb 0x1842f78117841a 0x28bc59488810016 0x178c24c80d3113a)) (q (w 0x101c23940d3801e 0x6dc0da8535041a 0x16a40058bcd0aea 0x34c07080290226) (w 0x5400783270656 0x54070802e8293 0x10c029807d0292 0x5407080d302e2))) (q (q (w 0x1f4029832b064e 0x3e2069c00f0086 0x386002849902ae 0x27c07cc12f0ae9) (w 0x34c00a807d01c2 0x3c021832b00a6 0x169c0228aee813f 0x4a022c02f146a)) (q (w 0x1fc0b08701024e 0x11cc028803f0802 0x11401580b50176 0x16c01880f9013e) (w 0x2184069805901c2 0xcac029807d0bd6 0x5400785e30086 0x16a402b80928027))))) (q (q (q (q (w 0x21fc0b8802f0052 0x13442478453119a 0x281200ac0150026 0x233422880150076) (w 0x4e00984d1001e 0x5620484250635 0x53a018c7010465 0x2eca01fc2450022)) (q (w 0x11a021c013087e 0x221418240458a56 0x8c402140518e52 0x5cc00740538026) (w 0x16605789cc80af 0x2e3200ac0410029 0x54208405b92ce 0x14c26c80570bde))) (q (q (w 0x11a41e1889e802b 0x4c021801515de 0x41c560800a802b 0x7a42ec405795f6) (w 0x39203ec9670046 0x2c2c2a8846f074e 0x1c0408d80590016 0xc9c26f84dd09b2)) (q (w 0x10fc02982ab002a 0x114321807d0bde 0x166400783eb0bc6 0x1f408380130086) (w 0x10c1f585990c86 0x4c00785e3008a 0x2bbc23483c2802b 0x4c44f801500a7)))) (q (q (q (w 0x7a44ca40158086 0x2e7202cc9670046 0x42c206835f1276 0x190c2f7807d00c2) (w 0x1141f58599087e 0x542f1800f0026 0x4c02980430226 0x103200ac89f0086)) (q (w 0x126c534841106be 0x7bc16c807d0bbe 0x197400783eb0b32 0x7d42ec40538026) (w 0x54029889e80fb 0x3c00980450086 0x15c01840158bc6 0x17bc17b81130052))) (q (q (w 0x4c00a80431536 0x14fa018c00f0bc6 0x4c089843f0bc6 0x17b401840538086) (w 0x45c005403180a6 0x103402c80af01aa 0x2d740188b290186 0xfac2f18a9b08e6)) (q (w 0xbdc0898029001e 0x4c02185990bde 0x126c02d4031802a 0x4c02183eb0062) (w 0x2ac0174031801e 0xc400a80130b32 0x492029c04310fe 0x259c01783e5070a))))))))) (q (q (q (q (q (q (q (q (w 0x14c2cc8aef0936 0x3c00980450062 0x2aaa02bc0430bc6 0x69c03c825d02ea) (w 0x17bc2a581550782 0x15c0058bc90bd6 0x1141f5843f027e 0xc400a85e3001e)) (q (w 0x126c4b389b1156a 0x2bbc00980430b32 0x10fc041401580a6 0x15e00980430062) (w 0xabc2a583c11249 0x10fc00a80570016 0x259c4d88ab50062 0x4c02185990936))) (q (q (w 0x1f200ac05315de 0x2bbc4b380150cba 0x178c02280530936 0x4c0218599001e) (w 0x134432d8446802b 0x3e0078013002a 0x4e44c846b1125 0x5631a83690c61)) (q (w 0x592018c4171019 0x282444583450686 0x1fec4068831082e 0x1ca447387310e22) (w 0x10e41a88330bf6 0x3c258885d10c2 0x26d2022c4d90bd6 0xb0436e8a31092a)))) (q (q (q (w 0xd1410e8a1b028a 0x11441b40538686 0x15e00787fa808b 0xcf448583e909e5) (w 0x230c2e6405987be 0x222a02dc7bf0f2e 0xc8a03cc8c30666 0x1b7c02583ff03ce)) (q (w 0x1d403988750d4e 0x1c2439488e7122a 0x11203ec22d0e66 0x9bc47940458bc6) (w 0x7c06e8b1d08ee 0xe408c80d101b2 0x3c22f84df09ba 0x1d5a00bc01709b2))) (q (q (w 0x20dc3c487d50606 0x1fec3de825b002e 0x105c1654017801e 0x2c0a01cc72911ce) (w 0x18a03fc2e30026 0x16d431d85ef10ba 0x11403f85eb09b2 0x5a031c837001e)) (q (w 0x195407b81ed0bde 0x17ac02385a109ba 0x18c5b68063008a 0x18e0be8830802f) (w 0x217425881d10bf6 0x2d0c00784d90bd6 0x5e02280170476 0x2eca041c2870d21))))) (q (q (q (q (w 0x1efa03fc04500fe 0x1fc0e940938c3a 0xadc0398538813f 0x1f043c687a71412) (w 0x27c47387d9107a 0x17bc43285ff0e52 0x6ec258823b0ff6 0x1fc2e5804510ba)) (q (w 0x27e2f584d9001e 0x27e04f807f16d9 0x122453c84910105 0x1d8401f87ac8107) (w 0xfc3cb40ab8ef6 0x2ac30987690e96 0xfe521891b044e 0x23ec53d81ed02ed))) (q (q (w 0x1b2444281390022 0x1cac3948b8f0ea6 0x9f42ff82b711f2 0x17bc3c388650f3e) (w 0x1edc3e7880f0476 0x27c165800f0fee 0x11c00b807f0b96 0x1364007885d0bd6)) (q (w 0x18d200bc5e3008a 0x196416c828f0026 0x1efc1a1805a8027 0x3c42e88e70c3a) (w 0x17bc009886109b2 0xff2022c0170bd6 0x20ca02dc48b1232 0x105c3988711008a)))) (q (q (q (w 0x17ec39488e71412 0x136442e805710c2 0x1162f584b1001e 0x1fe423861d0f85) (w 0x11600b8013008a 0x17bc42180790f59 0x239c50484170c1e 0x8b439887290e22)) (q (w 0x1464307884280f3 0x3a4404407980f2 0x105c2788089068a 0x239c38483fd1412) (w 0x1cac39487331192 0x209c41e825f123e 0x214203cc2f500f2 0x11403c88470c1e))) (q (q (w 0x5c0dd84b100ae 0x13642f5800f10ba 0x1d424586b8808b 0xd1427784f3122a) (w 0x1e6421882d0f5a 0x1c2450484170c1e 0xbd4394873311ce 0x6dc06d82b08113)) (q (w 0xc1c1868b07117a 0x209c12f84ee813f 0x17fc39980890e12 0xf543fd809f0436) (w 0x17bc4b085d90bbe 0x168432e81ef008e 0x6ec25880450cd2 0x3c42e801705b2)))))) (q (q (q (q (q (w 0x136440684d90bd6 0x172c0098b42808b 0x662009c017008a 0x4e00780130bd6) (w 0x1cc03a8a31082d 0x239c1098215028a 0x89c3008729110a 0x5e3e6879d0e5e)) (q (w 0xd1403a862110e9 0x1edc3cb84170832 0x239c01840458f7e 0x44c2e585fb0e52) (w 0xc625884d90026 0xd141a18add0f45 0x11444288310113 0x188c2fd872911ce))) (q (q (w 0x4c2a181130b96 0x18ec25884d90376 0xc426c880d08ca 0x17ac42e85ef0faa) (w 0x17ac43084d9001e 0x1ed2018c0130246 0x2be3fb8801002e 0x265c041855b0281)) (q (w 0x250c24884ef03ce 0x1f0c3e3847514f2 0x184c3d640838f76 0x20e04180b595ba) (w 0x20c3d886130fbd 0x1c2416583450686 0xe4464873d110a 0x17ec39587290e66)))) (q (q (q (w 0x1f0c30988508107 0x2bc04185190177 0x21740dd85ef0486 0x1a040f381bc8107) (w 0xd044a1849109de 0xe44648709068a 0x1e5c476872b0e66 0x1eec3df87c708ea)) (q (w 0xa4c30980aa815f 0x246c28f8521044e 0xe601c85fb0bfe 0x2ae39488850169) (w 0x17ec290803f02f9 0xe41a283430156 0x16d40dd80af0486 0xfe03e84188073))) (q (q (w 0x67c16580390fa9 0x172c04180470bde 0xc425880130226 0x3c26c885d0bd6) (w 0x99409582548063 0x8842e282130d1e 0xfa01cc7ad0f26 0x1cc438885191186)) (q (w 0x1ca447384170686 0xe40fe805b123e 0x1e4518869b07ba 0xd0c454807300ea) (w 0xd5420b8a091186 0x1c4444288e70e12 0x1ca4399808b1192 0x247c28c872b0e62))))) (q (q (q (q (w 0x214442187c70f5a 0xd1403a88088073 0x105c504891509e2 0x2324473870907fa) (w 0x247c39587290e66 0x184c3e187bf0f2e 0xbd40dd80390912 0x13bc24480788073)) (q (w 0x239c38484171412 0x86c07787290e66 0x17642ef809f07aa 0x19740f7804712c2) (w 0x6ec25888230072 0xb6417a885d0b52 0x17ac2e580310242 0x4c08984d9001e))) (q (q (w 0x17bc26c880d00ae 0x23ea009c89f0bc6 0x1bc44e2804b023e 0x1b244648019090e) (w 0x1a5435589b70e56 0xbec0cd82668033 0x64347403184fe 0x1ef41098031083e)) (q (w 0x1a5434d86b7014e 0x1a8444286890192 0x1cac39487351192 0x12ec25f8227136e) (w 0x168432a86528033 0xd1445484188073 0x71444c403f8686 0x173c56e404b8306)))) (q (q (q (w 0x1cc43948711110a 0xbba02dc2270c02 0x1e60e485d903f2 0x1e22021c4130085) (w 0x24a420a8a31006e 0x21d431088350376 0x20c44618823097e 0x28c005811d0086)) (q (w 0xa6414b847315ae 0x94c025862d052a 0x3c31d84650ca6 0x188c0dd802d0026) (w 0x1c4408982e304c6 0x1ca447387350e62 0x14c3c440378bf6 0x1ca439588c9110a))) (q (q (w 0x17ec3988723082a 0x142c41188350f46 0x1c44418850d11c6 0x10c2f785fb0e62) (w 0xdc2bb81cf1516 0x3c42e81bb10c2 0xb8c08984130bd6 0xf6c337403780ae)) (q (w 0x13a40d089aa8087 0x21d4370849513b6 0x12a029c4bf0d02 0xdc41b407d852a) (w 0x20e41981d3006f 0x188c20b80890089 0x17ec39488e7110a 0x17ac2e585ef0a86))))))) (q (q (q (q (q (q (w 0x6ec007841310ba 0x62022c4650c76 0x12ec15b8add0002 0x1143de87a30003) (w 0x20c42fd8729110a 0x218404185ef1046 0x17ac02b80370b96 0x6ec007841310ba)) (q (w 0x1e401c401988ca 0xde2d080470caa 0x2e2c3d18211125d 0x173c02984190bde) (w 0x1c8c2bc821f1116 0x239c44287310e22 0x208c41985fb0e52 0x1c4447388311186))) (q (q (w 0xe62fd87310e52 0xe2022c28f0095 0x1f6c209885d10c2 0x44c03e80450fba) (w 0x6402b800f0376 0xe600985eb006e 0x1f52022c61d0f75 0xdc00c81c70242)) (q (w 0x662f580390026 0x2eca01bc4bf1481 0x2f6a01cc0190226 0x1f5200cc0390032) (w 0x644064039844e 0xadc3e940198bda 0x1fea023c7bb0f42 0x178c00c404b96d6)))) (q (q (q (w 0x20d428e88368033 0x20d411a877480af 0x1f615b87bc80f3 0xee2041c4bb082d) (w 0x22634d867500e6 0x11ca045c57f0d21 0x2dc1728251093a 0x132a055c02f013f)) (q (w 0x2be2dd85b9019e 0x2ae00c80130155 0x24a40a38053007d 0x1e8c2bc888b0b9e) (w 0x1c8c4118831043e 0x1ca447387310e22 0x1fec05583b30bf6 0x17ac007885d001e))) (q (q (w 0x20342da85eb10c2 0x9425d8016807f 0x1e74400857900b6 0x1fe43fe87b50f9a) (w 0x14c50440178b6a 0x222c10f81471152 0x239c38888c30b9e 0x1cc439185790e52)) (q (w 0x18743cb40258bf6 0x14e0228093004a 0x5c02985190125 0x3c42e803f101a) (w 0xd1404140178bd6 0x5e00b8832807f 0x74c00b829f1069 0x5e2f788371066))))) (q (q (q (q (w 0x18cc2e888991559 0x14e32c82d5051e 0x1143fd80250f45 0x14c2e588311066) (w 0x5c2f785b510c2 0x2034007885d0bd6 0x94334807e804b 0x5e5d9801700a6)) (q (w 0x19f40448073037d 0x3d2012c6930d1e 0x27c017838513c2 0x2292022c0190026) (w 0x2dc10c800b00ce 0x169c456802f02f6 0x5c00c8013008a 0x93c00c802e808b))) (q (q (w 0x660228013002e 0x21fc257832515ed 0x5c00c85a7069e 0x1542022c8ad0033) (w 0x193c0228385175a 0x4e00b80130032 0x9435b80a70061 0xe10a80730006)) (q (w 0x51c2848001082d 0x221403e821300b6 0x17ec39488e7007e 0x20c441187bd044e) (w 0x17ac09187fb10c2 0x3c42e8013002e 0x5c09087d508ca 0x20e440685ef0f46)))) (q (q (q (w 0x600987bd0c26 0x154405c80050329 0x20da009c3850692 0x90441240018002) (w 0x178c2f68000802f 0x1fec214880c8003 0x432b88388033 0x142c4638b96804b)) (q (w 0xfe0f880008063 0x2ccc01280459072 0xe641cd855c804b 0xeec1db85cf0006) (w 0x1cc5188417077a 0x8540a3814500ea 0x239c34480c90c4a 0x1a843918711110a))) (q (q (w 0x1cc439487351192 0x21b415b82270e56 0x1f7c40287c70a32 0x1eb4421881703c2) (w 0x17b4273863b0f16 0x197c32b860908ca 0x17ac05d800f0002 0x195c32d80250c12)) (q (w 0x2df2001c5ef0002 0x22ec5118479156a 0xe142d3800109a2 0x3e01685a70026) (w 0x9400084d10006 0x4e01f86088007 0xc009878b0089 0x4268800f004a)))))) (q (q (q (q (q (w 0x1d7a000c837004a 0x178c0004003844a 0x802007cb610003 0x6d401140138196) (w 0x961048a8700c2 0x282201fc4a7145d 0x42714045922e 0x12bc589405389c2)) (q (w 0x18c414b894480b7 0x15a44a240678c66 0x10c452d40738c6a 0xb0c3d1407d80e2) (w 0x36c075811880ff 0x226251855e8107 0x24e4e08167179d 0x292a04fc2b504e2))) (q (q (w 0x29e13b827101e2 0x2072055c0e70fb1 0x89c4db40b58002 0x2ee454850e8173) (w 0x108a022c0451485 0x1a42588031066e 0xc616182150c7e 0x30e00e818b15c1)) (q (w 0x1d2425181b711d1 0x33e2518a748197 0x19e033889700e5 0x195c474803f0c65) (w 0x3460f383fa80e7 0x34e082844309e9 0x216a06cc49904d1 0x376204840d075a)))) (q (q (q (w 0xbca070c3ad0811 0x10bc27840e7805a 0x1f8400087d081df 0x280207ac6190c3e) (w 0x3e602f80f788aa 0x2072083c4fb0bf5 0x17ea085c83b0c2e 0xb4c138411380ae)) (q (w 0x47e0da8136822f 0x20543af84350fe1 0x64c13b412189f6 0x1df449f87c88247) (w 0x49642287e10f5e 0x9cc2e880d70045 0x49e30b883a81af 0x18ca069c3df01a5))) (q (q (w 0x178c085412f92a2 0xbca09bc2690217 0x3c613b827101e2 0x103209cc1d504e5) (w 0x293209fc05d01c6 0xf2c2a7414185ba 0xac07341498a96 0x53e1e8805281cf)) (q (w 0x35a097c2a7025d 0x15206bc3af095e 0x1562f286611266 0x1540a9c7b914d5) (w 0x154249815280ab 0x19843188633112a 0x154255813680ab 0x9aa02ac6610c62))))) (q (q (q (q (w 0x207202ac0550ac2 0x186c41941378c36 0x54c09b881e82a7 0x1e3430a8794826f) (w 0x1f6430a87e082ab 0x4de007813682af 0x37c0d982050551 0x5860008b3e82bf)) (q (w 0xfca0b1c10309e5 0x596280850509aa 0x59e214868b1485 0x5a624183211261) (w 0x2f20b6c47d08c1 0x1c05e4005800a 0xee01d800a800f 0x2a027c04f0015))) (q (q (w 0x165c4c7400b815a 0x2f622088e0815b 0x44a0b4c43d02d1 0x449541138bf2) (w 0xde47380368003 0x4a018c5810061 0x16c56840138092 0x199c0674049934e)) (q (w 0x33e11f8a3280b7 0x23fa0b7c8c51019 0x229a0b8c4330492 0xf240174173816e) (w 0x5cc101847308ee 0x5d62cb854a82e7 0x1ae037806b10ed 0x16ca037cb2704e1)))) (q (q (q (w 0x1bc05341779326 0x174440860282f3 0x26a0bdc40d0812 0x27ec318417d86ba) (w 0x60458289a68303 0x5b625c816c8303 0x60e1eb84b509dd 0x5ca0c2c1810e6d)) (q (w 0x129446d41738162 0xc9c204418f8046 0x66e0d680dc832b 0x18ca0cfc00b0045) (w 0x35e1478aad01ae 0x3c20d3c9630c7d 0x6be014802b00de 0x2cc054837d0045))) (q (q (w 0x18ca059c1930316 0x2cc44085490c82 0xb9413882730152 0x1f9421e87f68153) (w 0x28b415441b994ee 0x1d2407c8409027e 0x115432b80cb0946 0x6ee292890c827f)) (q (w 0x6f623e84390de1 0x109442e8a910e01 0x4260848022837f 0x36614c80d902e5) (w 0x423b856901b9 0x614302851313ea 0x66402a81370932 0x236a000c6f90bca)))))))) (q (q (q (q (q (q (w 0x3640844055892e 0x305c5f885e50332 0x15409b85e31076 0x17940cc800108ae) (w 0x38401140018216 0xf3a06cc4a500ab 0xb5406b40e18506 0x161431740d78cb2)) (q (w 0x42e16f81968213 0x5ce3ab84371019 0x1c92085c10b005d 0x61608282390dae) (w 0x66649384410d09 0x149405e83e91215 0x23ba0e2c7210e0e 0x726255856b0656))) (q (q (w 0x72e3148bfb1101 0x10a0e6c24d041d 0x26ba021c10301fe 0x14a01fcad1007e) (w 0x217a029c02d0052 0x3c06041cf93fa 0x2a3a007c95304ea 0x3c5af40118022)) (q (w 0x1d244a881730ae6 0xeb442f81cf0cce 0x1740b9400f864e 0x1094204800f1102) (w 0x18e2007c85f0946 0x1fa2060c85f0946 0x304007880d0866 0x37c0db8054801f)))) (q (q (q (w 0x185c42940558946 0x6de27683008183 0xd601a80c50149 0x852052c3ab0fa9) (w 0x12cc07740338066 0x3be4a48870818b 0x51e0a382bf0425 0x24f20e7cb051605)) (q (w 0x23da0e8c6570946 0xcac5de41cf839e 0x1b20e9c409081a 0x1b625884c715de) (w 0x16ec0d283950cf5 0x146401841d58b7a 0x75e4698b888063 0x364204839f0a9d))) (q (q (w 0x67a06cc4a10042 0x2cc01783790706 0x254a059c1910316 0x154500419f82f6) (w 0x1563a48b0908a2 0x22fc20e85830175 0x2ee47389eb0682 0xcba0cac19503a5)) (q (w 0x115402e840b02f6 0xa540e3417b803e 0x2c243a481d103a7 0xa64459898e83a3) (w 0x19542b08911112a 0x22cc2a441e18b32 0x9c40c5894683cb 0x19540e741e78c72))))) (q (q (q (q (w 0x7a602f8b82839f 0x3320acc52702b1 0xa0c07082010c7a 0x3860cf840c819b) (w 0x42a0cac9470329 0x92014c02b0052 0x24743f44025950a 0xf1427f402b901a)) (q (w 0x1514053410b87a2 0x1f3c03e874c814f 0x20743088838833f 0x441b416182c2) (w 0x1eac00187dc83d7 0x7aa001c0010456 0x28ba01cc7a30072 0x19542cc863303ca))) (q (q (w 0x38c5e941ed8ac2 0x29d40f681e10b32 0x79446540e38caa 0x19542b0891101c6) (w 0x2182071c1610b32 0x429e41e18002 0x7b600085f683cb 0x1e420f7c0010ebd)) (q (w 0x440a41f18002 0x7d6000846283e7 0x21220fcc0010f55 0x433841fb8002) (w 0x81600087dc83ff 0x1c02105c00104c1 0x438c420f8002 0x84e00088688423)))) (q (q (q (w 0x26210cc0011679 0x409040998002 0x15e00080568243 0x2fda0dfc001037d) (w 0x403c421b8002 0x1e622281608003 0x285a10ecb8b03d5 0x5cc0f5421f8956)) (q (w 0x2ce0c980b282e7 0x6ba0d4c0210351 0x14940cc4117822e 0x63e228818e8333) (w 0x5c20d7c21703d5 0x864086417186aa 0x85e1bf881c821b 0x207210cc3871039))) (q (q (w 0xe1440e422189ae 0x8a6249881c844b 0x2072115c4cd1039 0x134c40e422d899e) (w 0x8ce26d881c8463 0x207211ac49d1039 0x126440e423786f6 0x2de05b881c8477)) (q (w 0x2072058c0b11039 0x127c40e423f88da 0x90e1c0881c8483 0x2072122cb7d1039) (w 0x11c440e424788e6 0x93623b881c8493 0xe2205fc465017d 0x11941c6424f88ca)))))) (q (q (q (q (q (w 0x1e232800684a3 0x1392002c4650009 0xc086425388ca 0x16ec1ca85bc8007) (w 0x95638a86ac821b 0x1b9433c81430d01 0x16da0a1c3470dc6 0x16433785950386)) (q (w 0x1c8c31d88c5067a 0x1a2439488e70e62 0x58c05a83d90e6a 0x3fc0cc847b07be) (w 0x18043998709017a 0x10a0ccc4410a4a 0x15642ab81030116 0x7142be81ba8087))) (q (q (w 0x22e22083df02c6 0x91a0b1c295019d 0x236a0ddc19700a6 0x300c12341c388b2) (w 0x9320e2c94f126a 0x2fa12cc2491772 0x884017425b81e6 0x9f43de42218466)) (q (w 0x97e18c89de84bb 0xea130c2291541 0x914123403b800e 0x996114824884c7) (w 0x922133c0b10499 0x8641264269845a 0x2c409180e5009e 0x9ae10b8022809f)))) (q (q (q (w 0x1522136c54905ae 0x12c4124426b84d6 0xb4411f86fe84df 0x8fe0a4818b1762) (w 0x91213cc2190a91 0x9fe05882791322 0x922128c3a104a1 0x2bfc4e74283844a)) (q (w 0x37c31c42858476 0x15cc0118947081a 0xce019804c850f 0x104427c839f0491) (w 0xe7c27b404d881a 0x1344ea824d048e 0x40608084ca8513 0x1d5a0e6c2a50399))) (q (q (w 0x2d7a11cc7d50472 0xe601c81630bde 0x8e20b1c32b0319 0x2bc201cc1eb0072) (w 0xc9c0fa418d92da 0x2c06e84110bda 0x82c07282ed0262 0x159c012811b00c2)) (q (w 0x2a8405489cf0ad2 0x454085400b852a 0x15242f8817703b2 0x112420481d713ea) (w 0x39610b825881bb 0x83410481310415 0x58a085c9cf00c2 0x7d4206411580be))))) (q (q (q (w 0x4c612182688237 0x1acc08d80410005 0x15c10986010e66 0x7a42f582568007) (w 0x180439887110006 0x1d240f580390426 0x17b45b08b1500ae 0xe5b085ef16c2)) (q (w 0x56c0b580a70a29 0x7b401282ed0436 0x1044532831516be 0x184558801f0216) (w 0x15840ff80f9139e 0x9600186390092 0x8f408f800914c9 0x7fc012820d0412))) (q (q (w 0x273c030801f0092 0x2600186390ac2 0x273c03085ed0235 0x10b4418401f8e92) (w 0x17ac41187e9101a 0x180439488e7016a 0x243a48b2b0426 0x158402b81eb0072)) (w 0x2400f80030c72 0x12dc40c40038006 0x49c11d40098966 0x12c003003f)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16107503721),(1,76472675617394412182012085),(2,734173611150237787),(3,878288799226093659),(4,1144031959606616155),(5,347130055861644851191644339043393686904984),(7,76472454256458927711395929),(8,574474001110883036473429614745),(9,102770058257956385145135133),(10,633901773527696444696206721204),(11,767592345856569750032133455968),(12,117661972242521),(13,58488547073515931913835093444899635228),(15,139654957080789),(18,76776124557406934306095285),(19,222656339492894),(20,8633918500242575319194),(21,106393368233332969453617243),(24,520002968621563464655624341563841704296503),(25,6288230345423433221739562450223125),(26,1270046982769172501),(27,15237447502432295116831),(28,1139527816599478329),(29,5977456734395329323099),(30,117659959255191),(31,9445872505652732403868),(33,500914421664109477556881665654933736923166),(34,4464535452037144838166),(35,8265006138417130242111),(36,1153060608600088757),(37,123159530381401),(38,77681785935982123541495898),(39,581898316321025566623774482522),(40,13909808901964898172990),(41,123160269340847),(42,1148557008301629641),(43,16107765865),(44,275402446795499807081887587115162723432378289468481564),(45,1139543212648308949),(49,126457259958377),(50,945858734197319567749109768286),(51,1153060608600187067),(53,26297014565956549695709207),(54,5152286701150514705735107072065631),(55,927844889882189994),(57,1148557009039925429),(59,10256777031044749778965),(60,17181794485),(61,968380583385440407),(62,12618009845614806229017),(63,100064081485887),(64,855786745685713044),(65,1008911882332151963),(66,37222724793056812717511004731463893012),(68,9445872500154369089723),(69,4683657445824024747046153008232773483569422401),(70,93699647091390703979626648),(73,1144019870952112191),(76,4056957344718186047839883005968532),(78,105565196853305),(79,9371810783939215573055),(80,10625756950164750401559),(82,105563317608481),(84,9408979017502830321823),(85,8634085138375918829601),(86,1085496718316355740),(87,4103799919326223907297704544108240209245880348),(88,102814874558554),(89,1058457525413044379),(90,2089050),(91,102815008776282),(92,13872496532316513378359),(93,68628656664840273986929401022168768567),(94,106389936747113295601279008),(95,837756402579759195),(96,139654083772507),(97,1139541563380555949),(98,106389936675052952583069728),(100,841895944026637555944877654045),(101,1148557008301629613),(102,58492522948218918115934890391652179997),(103,959370087005331609),(104,871612549930666696256900472909),(105,106389641527147772022104089),(107,140204712665275),(108,71032693910087264571310236),(110,1557195080400708095925003200074631547090837189920820527256),(112,626468692387845065625224626329),(113,17114734827),(114,8670960619273936085082),(115,1144028117692047542),(118,846827760376045096232773419095),(119,36574175471406941620052004),(120,76773873942032803559751850),(122,12885426235),(123,1139534415078301844),(124,1139534415078531225),(125,1067474619869798548),(128,279798025736176287515989491737),(131,13872915423711204417640),(132,111225344855152483705036847),(134,13577312605488242335792),(136,2089014),(137,1693485414709403736),(138,8117526771866264838297),(139,1144017671995867295),(144,117661167190105),(145,1058449279075770522),(146,767599599632848366691696312446),(147,2080859),(150,767595368392479715489584840816),(151,9445872508402115453085),(152,1013430876330549338),(155,234),(156,70729097265501268687995034),(157,70124486750212318741995656),(158,11437274093764252966934),(159,9408979012006949945497),(160,1058448729051619482),(161,487303126885849982038906854632398101135378),(163,11437445232199427612719),(164,129758144356522),(165,55617340003330373889319048),(167,1076483471210889374),(168,8523323606392395554974),(169,1917019),(170,139653681676340),(171,139653681774656),(172,732897077432204853901338640392),(174,4575283480918569091100),(175,864795044787560597),(176,252),(178,5192928280498714375092293632327840),(179,4464535452037144952888),(180,4464580490232441970761),(182,106389051204313617334280223),(183,12618536783264554377286),(184,8854982147566654382153),(185,14362542169),(186,1085497268340842666),(188,76775608017043274732101802),(189,5132031529552531626079864787017881),(190,534850852836411352306643288212),(192,1153060608600088763),(193,106389641527147773230252111),(194,299612925157369155694870626329),(198,9335137998013403054238),(199,1013427027637010588),(202,9335025395928023793826),(203,8633932013241286017178),(204,2843689398674844051277013747285902688428499000),(205,8744747601617900363931),(206,61150978456985183217012938381191389221),(207,846815671486783815472097263671),(208,13577312605488242360365),(209,139104395993275),(211,7748648029806490263139349709652023),(212,842272647731691668),(215,1612415124798767214),(219,792310945099015232005712838704),(220,963886881912594521),(221,4746638510890906870621708316000346),(222,4464548965035050205204),(223,1008927277172826201),(224,1396176911138742319),(225,990909029768831129),(226,70730277929187277658038362),(227,1917114),(228,9335137985918976737481),(229,77682819030223540308320409),(230,9334867747948685631636),(231,1148557009375371451),(232,1148557008301629621),(233,139103925936309),(234,973132096223173055749980200988),(235,8117540287063461896354),(236,1144046262788341919),(239,105564391481393),(240,16108011625),(241,11216124833512066236456),(242,131957033582760),(243,76473266012291109381177531),(244,959370086871015577),(245,120),(247,10201530392),(248,12080578612),(249,14362280022),(250,1008925627905540248),(251,124829486946467405228081205),(252,12214796342),(253,15704457322),(255,1157564758318907584),(257,103366643802266),(258,12885884992),(259,628940944655826710425184420014),(263,123159664853081),(264,123158725328985),(265,123159665246297),(267,129206375243866),(268,129206240960602),(269,58035154771588933066358932),(270,12215287865),(271,1139528917520589001),(272,122609976328282),(273,113949154569935742655955096),(274,129206509461594),(276,139103322218586),(277,123710025162842),(278,123710025097306),(280,123710024704090),(281,122609976205402),(282,139103053652058),(283,112713566543962),(285,139103053717594),(287,4787230565080937023368633322389594),(288,139103053258842),(290,873801142919979098),(291,122060555894874),(292,122060556288090),(293,106390158108042179646234701),(294,120959836307546),(295,927853687049044059),(296,1053963822464254043),(297,9371950409822925733979),(298,3813555389741971541523111532822838682633568277),(300,990902981179383898),(301,1004404981955256411),(302,102258943959093),(303,128656552321223),(304,9335115474516701519962),(305,8191345267310241005658),(306,1139534415682682970),(307,990902981246558298),(309,8781713157801966272602),(310,72846562344939210748952666),(311,120959835824218),(314,846779545894019226),(316,1071986469458436186),(319,72846562344939210748944474),(321,1058467972988395610),(322,626468692129532094651376558170),(323,76473413581741750241296556),(324,636369190387565556054082388058),(349,299610809168213917073624465439),(354,14093884486097931083823),(358,11806208973589176557600),(360,113262651236539),(380,69787045924535445265488724573532323905),(392,12617996333166656790595),(399,12544200349672429690947),(406,124830224987388032319029375),(408,8633941017688607113279),(422,1004422027338637506),(440,6862873395893990015009),(474,106398090135931332913127456),(477,1540292101362344015),(492,106389051217826065685258313),(527,11437373174605591011353),(534,12618036870511374032969),(541,123159664648287),(575,109962438058089),(582,1917055),(613,34155032438498081972142108),(635,1157548814259364036),(660,1761382),(663,105565600006207),(664,13872915423709123903573),(665,13872816334623797616728),(669,1153060604975882388),(687,9445872497405590020283),(696,1071985916682657962),(710,13208440771110232580175),(712,33854018603831621241389086),(727,11437553330685716389913),(735,139104395993269),(737,12544200349672429494301),(738,12544222867670566346781),(746,767592344971126034494074978376),(769,626468994619286449688080244892),(828,216058464321554),(833,66498779274552056322916405),(835,3481897),(836,3547457),(840,2878034374362090684444),(842,220457316237342),(848,3416379),(849,3416411),(861,2367765),(868,3416373),(885,479136183784248836259495849087835696267294),(888,4464526445387645911060),(890,14093884489946221781047),(897,837759151493054619),(900,3514721),(904,3481959),(913,3481969),(928,3383679),(932,1148557008301629628),(949,886437612311621326649788203072),(952,6288116494234704843226664334442552),(1025,11476992165),(1037,117654254510171),(1071,123159664599129),(1082,215509513912350),(1088,139104127639708),(1089,1139539911093215405),(1090,3383607),(1094,140203773485214),(1098,139101912670395),(1099,1139541013624758459),(1104,11437445230550160171049),(1109,4464580473188065386516),(1110,140201558532283),(1113,140754468577483),(1120,12618036867212637823055),(1122,12618117935304666701894),(1124,3416405),(1127,4464508415594027458596),(1131,9371950397727291392174),(1132,3449209),(1134,139104396091548),(1139,3383639),(1140,1148557009039925468),(1154,29319329160039565072105505),(1166,106389641527147773230243913),(1175,767553957406875633023147507767),(1178,128656686538949),(1180,7084401006900703273116),(1186,139103322218668),(1187,139103053717676),(1191,128657827389637),(1192,131957302050973),(1193,959373384130699413),(1204,1058458075168858268),(1206,132507192090782),(1207,122608164495519),(1216,7647047844221995566671809110065212),(1227,34155733437280435375947804),(1235,1153060608600088764),(1237,1769967986112372780),(1244,36573400640615595303673875),(1245,164712784203381060304669810682378391371804),(1246,1761334),(1247,118205620691001),(1251,1499238),(1252,69826572574774),(1255,1139539913106489500),(1256,8855301946572114747451),(1258,98966449619093),(1265,131956831412335),(1267,990910129816936596),(1268,990910129817329860),(1269,12617996333166656823363),(1270,111225344864159682557222981),(1272,8117526766917053014168),(1274,13624737989),(1275,990910679573160136),(1280,1139534415280119956),(1281,117661368910023),(1288,1153060609002799260),(1290,120960776314901),(1298,1067456478330593434),(1299,77380144799410672119652512),(1302,9445872493556225515707),(1303,139101912670389),(1308,62642161486027617442526184440708210751),(1309,1139516821349032106),(1320,96725429056287803458363437),(1327,1062978720179380399),(1329,14093884489945752018975),(1330,8302025742198999892116),(1342,1153060609002799291),(1348,1062978718233223331),(1349,1139515171880214698),(1355,15237402452140289875993),(1356,1693419987928784969),(1358,1071986469458370723),(1360,1139540462862295221),(1362,12618117935304666701846),(1364,810737553594581141),(1368,1139534415213011092),(1382,864779649745617045),(1384,1153060608600146101),(1386,1153060608599826522),(1402,990909029634605204),(1404,126455112474729),(1406,1085497268340605086),(1417,1153060608667197621),(1418,1148557009375371445),(1421,72846488553457668425375913),(1426,9371954865034578108441),(1428,990909029500231833),(1429,990910129817165977),(1434,1139540462862434491),(1435,11437526295343385714710),(1443,8855473093253559672903),(1454,102265185853589),(1455,2080954),(1456,2081002),(1457,13872816334623797616744),(1461,123153423212629),(1490,873787398487720084),(1498,113949892610850871248412776),(1527,6369231270719526713488124816998426),(1528,1523839)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2176902 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x4cc10681350435 0x34c41a40a7841a 0x1d5c3ea87e91046 0x84430087330e12) (w 0x128c23d81eb0072 0xc0128b1500ae 0xf4c19b816e81a7 0x1924325800704a2)) (q (w 0x20429d88ad05ca 0x24742ea40818352 0x2042f5812d0ee2 0x221447387091046) (w 0x84c30087290e66 0x8ec23d81eb0072 0x128c1fb8057095a 0x251c0e680cf0956))) (q (q (w 0x9458a80d300be 0x20601285ed0006 0x39c003824f0319 0x220c0c581a9022e) (w 0x2a444680c28217 0xc4a380250102 0x1dc448e80168103 0x17ac04085d5025a)) (q (w 0x734067823b08f6 0x1c24394888500be 0x17b410986010e66 0x15c251894701a6) (w 0xe40018025162a 0x714204400383d6 0x237431c401784b2 0x940ff8634804b)))) (q (q (q (w 0x9d408b8004804b 0x11442064081830e 0x253c12340d38946 0x784042411b849a) (w 0x54c05a4085841e 0xc06981fe823f 0x18431c85610092 0x1ca2030c137139e)) (q (w 0x1d5c406852f152e 0x1e8c2f581e10c02 0xe400585ed037e 0x4dc31c856103d6) (w 0x1842f780610e92 0x21200fc01f0017 0x7c58a85eb0bda 0x128c0f580390082))) (q (q (w 0x2c4a380a70016 0x2c2f7801e8017 0x7e0018b290017 0x1ca444286170249) (w 0x5f2030c85f0c02 0x96c05f842301d6 0x2be4030807b174a 0x103c085832702ea)) (q (w 0x12ac31481ff0266 0x128c11d8947095a 0x1240f58039003e 0x8344018459019e) (w 0xc0f4813700be 0x77c0ac40618016 0x26c00688350eea 0x2a413b8119007a))))) (q (q (q (q (w 0x217c30087310d0e 0x187c3de400d8002 0x17b405a800d00f7 0x2c543a4801f095a) (w 0x7a4094880300c2 0x17c0678459041a 0xe400181370016 0xeb4589400383d6)) (q (w 0x2e2558411009a 0x363e4841f1031 0x1d8a00bc0170819 0x7e3fa87e1030a) (w 0x2a02fc1d30005 0x12ac14a821704b2 0x343d7400b945e 0x185c006c7e10ec6))) (q (q (w 0x1804030c729110a 0x57c06e40858242 0xe402b80851562 0x12ac153829503d6) (w 0x2c02d8a2f0ace 0xa940c7800300be 0xbf2042c003054e 0x7c3ea861906e2)) (q (w 0x1cd4350868917de 0x2c6c28b85ff0e56 0x1c0c110817f0436 0x28c1d281f5031a) (w 0x934208840d01e6 0xe410b82590492 0x12ac153827b03d6 0x28bc2b382950126)))) (q (q (q (w 0x17c02481ff0006 0x17fa00fc0850422 0x49c00f406180c2 0x83c0308216803f) (w 0x7fc00f821f0392 0xe402f8049010a 0xc517829503d6 0xbf2030c1d1003f)) (q (w 0x67c3cc4085814a 0x1a2404288228137 0x84402b86010e6a 0x27443e140a38faa) (w 0x9ec29780a2814b 0x1cd434480848147 0x214473809a810b 0x208c10785330e52))) (q (q (w 0x28c10f852f016a 0xa5413d81eb0072 0x7c58a8003145e 0x2c0e3401f80c2) (w 0x131420b4061852a 0x185c3fa8819067a 0x216300872911ce 0x1d8a04dc0fd0201)) (q (w 0x26c17e40a38c2e 0x185c3f0409b85f6 0x28c042809b8136 0x1cd434480610182) (w 0x7ac01c81210c02 0x28bc02b838f04f6 0x17d400f40618006 0x20ec15e87bc810b)))))) (q (q (q (q (q (w 0xa5400585f30ed6 0x18643b1400b8006 0x49c00540a78e96 0x18430087310e22) (w 0xe402b80850242 0x63c2df801f03d6 0x2e00182a7054a 0x12ac00b80e50819)) (q (w 0x185c59282fc80c3 0x21639a8689014e 0x2a944f5833d00d5 0x20bc15c84b3118a) (w 0x185c3e487f51032 0x239c1088085014e 0x3d43d8406b8e52 0x47403085ff00d6))) (q (q (w 0x7ac01c81f503ae 0x28bc255829504f6 0x17d400582110006 0x85c0e34061803e) (w 0x12ac14a841104b2 0xc51780610656 0x4141da86ea80d7 0x16d415c82bb0012)) (q (w 0x7fc3e48819105e 0x29c0e380490c2e 0x1ccc04288e70e12 0x7ac01c85ff0e52) (w 0xd541c7829504f6 0x28bc030821f041e 0x1f54035800b0006 0x3e4005c01f0bde)))) (q (q (q (w 0x9340798afc803f 0x159c25582170492 0x17c02481ff024e 0x7e0018a2f003e) (w 0x20cc19e80430115 0x231407f87e9106a 0x2d41c788230966 0x239c398872311b2)) (q (w 0xbf439987090e52 0x84c30087350d12 0x203408a80571656 0x662024c52f1656) (w 0x1f0c3cb87b30176 0x2d1a02fc0b50966 0xcf43f440618bd6 0x1840ed81dd0d22))) (q (q (w 0x208c08180ff118a 0x1ca447380b5071e 0x1cd434482fd05f6 0x2cac07c82130c02) (w 0x45400f8b1500ae 0x7ac51784ab0016 0x203401c800304f6 0x28bc255800b1656)) (q (w 0x10b40cc40618006 0x12cc02f82b70f36 0x1eda02fc8e7016a 0x29402f879f056e) (w 0x1242a18061008e 0x1c44394829504f6 0x3e410986010e62 0x7c58a80571656))))) (q (q (q (q (w 0x28bc255800b022a 0x2e0f580390006 0xa54005861f0f61 0x17bc001801f016a) (w 0x1445b14003803e 0x1c41988b368017 0x1e343ad87a7109a 0x6b404f800a803f)) (q (w 0x2e02b82890ae6 0x8ac01cc9d5048d 0x18e2023c4a31562 0x11c25186350016) (w 0x27c4126400b8006 0x225414488b3145a 0x7c40840498946 0x2c024800d0c2a))) (q (q (w 0x15c5b18729110a 0x13da005c003008e 0x91a00fc2470236 0x2c44fa805189ee) (w 0x2fc4006405f84ce 0x18d44e7805f001b 0x17fc39488850946 0xc10e80470242)) (q (w 0x275457a400b8016 0x32035c24900c3 0x1ca4442800b0092 0x87402381210bfe) (w 0x2e0f581270006 0x3602d81a3038d 0x275408d400b8016 0x128c2048a0100b7)))) (q (q (q (w 0x2160b9853280e3 0xc038c12700e1 0x652045c00b08a2 0x764e78123003a) (w 0x37c14b8aa90329 0x103400ec9d5003a 0x2c22884a3011a 0x21439488850116)) (q (w 0x289431c40858006 0x782045c895050e 0x49c023408d8be2 0x802042c003010a) (w 0x2804020801d04ba 0x1b34364861503f6 0x7bc22884a30b5e 0x185c023409f83e2))) (q (q (w 0x7e441d809f03e6 0xc10e8085040a 0x2a244a9400b8016 0x362023c217009a) (w 0x225422a80e10326 0x128c0bd84a3139e 0x2164fb8248809b 0x2d84005804d17e1)) (q (w 0x9ec50a88aa809b 0x1154251817b139e 0x28435d8032813f 0x9f416688ab018e) (w 0x27c04987c9027a 0x1343ca87e10f5e 0x1ca439a88850d12 0x139c1fc80570bfa))))))) (q (q (q (q (q (q (w 0x2c0438003043a 0x27d42a7403396c2 0x3401981ea809b 0x24d413780648067) (w 0x1ca4016874102a2 0x17fc08b80f10102 0x3c0da81ad12a6 0x225414383270c72)) (q (w 0x3dc0e1840900ba 0x2c22a821d0946 0x5a007c0030066 0x1154251800f0c2e) (w 0xc3c4400f8016 0x70c0e58b3480cb 0x4400040878302 0x24e4455851703c2))) (q (q (w 0x273c0d9895304f6 0x10402e8023064e 0xc07b81c30812 0x19404384550946) (w 0xc10e84a3001e 0x20ec019800b08aa 0xe2c124400183d6 0x204138822b01ce)) (q (w 0x3e0118895030e 0x11540078127002d 0xc9c4a9805d043e 0x44f3803313d2) (w 0x2d72007c00b0946 0x8ac2f8824703b2 0x153c2a58149049e 0x115404388810312)))) (q (q (q (w 0x254c02e821f0046 0x128c4f389e9064e 0xcc0058001001e 0x14140878a108003) (w 0xcc000866707de 0x6251800b08aa 0x8742b983ad0d05 0x1e2425188e90196)) (q (w 0x43a4827b0006 0x1ca422a81f68017 0x78406d85fd02ca 0x17ac44088970ace) (w 0x1e243a4821d0016 0x447486570006 0x402a81eb0946 0x48411185fe8017))) (q (q (w 0x2c0d18003043a 0x4fc0f580010bda 0x1144513400f8002 0x2c46e80db001e) (w 0x1d2447486570bda 0x4c2000c4a30002 0x45c4ea8a65000e 0x8c0d6827700de)) (q (w 0x27545548138800f 0x1c01083ad0822 0x30404d80a2800f 0xecc0cb82b5013a) (w 0x2b342818253005a 0x10444ea8aa90052 0x22542af838f0752 0x1c13d80490c56))))) (q (q (q (q (w 0x254400084a30006 0x18e40938048800f 0x1cd434484a3000e 0x1e02b8003020e) (w 0x5427c806b003d 0x1c09384a30006 0x273a003c00300e2 0x604251804900be)) (q (w 0x2e0038003024e 0x96412484f90819 0x27d41428050801f 0x3e25189a7001e) (w 0x35420889f50499 0x13dc01c401181be 0x6ac318804d0822 0x3c00882a91102))) (q (q (w 0x1c30b84a30006 0x1ba003c83b0016 0x22aa005c6390336 0x3e0ab8155045e) (w 0x18ac194804700ae 0x8b4005827b112a 0x1040018085049a 0x22400089f501ee)) (q (w 0x128c00384550812 0x49c12c4017824e 0x3dc20489f5002e 0x7ac00384550946) (w 0x744ea808a800f 0x79200bc4090656 0x24404783730296 0x8b412484ff04be)))) (q (q (q (w 0x2040da81b107c6 0x17cc04582870016 0x5c043805d12a6 0xcac50088950c72) (w 0x128c2288409064e 0xc000800716be 0x17bc00680010bea 0xc00740018002)) (q (w 0x18d413d818100ae 0x7fc2af84110082 0x185c11d40078002 0x20ec0f580070017) (w 0x360018014800f 0x18c444086170021 0x7fc41d800d134e 0x20ec00580070002))) (q (q (w 0x102402e81f4800f 0x36058811b0822 0x7d44ea811b0811 0x560a685148023) (w 0x8dc4a98017865a 0x175c2e383b11406 0x3c28b847f0276 0x84c04e85ff0e52)) (q (w 0x102404b80950082 0x5c23f401d8022 0x17fc394800f0a2e 0x53c1e68213013a) (w 0x2dc4a98053005e 0x27d408d86030492 0xc0208011003a 0x9ec00388dd14fa)))))) (q (q (q (q (q (w 0x340128895052e 0x14b400a400f8002 0x4601e8099065a 0x442f980631769) (w 0x2dc122834d029e 0x46c30182490106 0x103420881f513ea 0x3446e8025001e)) (q (w 0x2742ff8729000e 0x185c00180010426 0x25b2006c1eb1076 0x934007c27f016e) (w 0xdf42a44011842e 0x5e30b8010802b 0x3b44fa89530821 0x17cc0568a9d002a))) (q (q (w 0x2421688450b2e 0x5c41787f51032 0x2742ff872911ce 0xa640f580110426) (w 0x342b08639112a 0x2c00380010006 0x182003cb5f1076 0x2141238249089a)) (q (w 0x158410b8b348013 0x6040c881ff031a 0x8cc110848d0476 0x1c001823b0012) (w 0x20ec30b883b0002 0x1b2003c83b17e2 0x9414b88950656 0xc25882470162)))) (q (q (q (w 0x4444a40098476 0x3600088228017 0x7fc2b0800b0c71 0x552005c23b0302) (w 0x56000800b0006 0x8ec01280b104e5 0x275455481ba802f 0xa6419581c30822)) (q (w 0x8ec0018017112a 0x17401240178016 0x11640e1840d112a 0x2ac140801a803b) (w 0x18544c08157019a 0x540068017056a 0x1cd436487090d12 0x242ff872b0e66))) (q (q (w 0x2741fc862310be 0x8ec00e800b0006 0x1032004c001000e 0x2422589e900b6) (w 0xc11d800b003a 0x7ac30b80070002 0x1e41d8bf11076 0x1c05a881b0019)) (q (w 0x16407480428013 0xf6405e8199067a 0x1204062400b816a 0x5c4005400d8206) (w 0x2a9446287310e46 0x1c24006872911ce 0x20d405a85fd0e66 0x2441187e9101a))))) (q (q (q (q (w 0x1c0e780570426 0x1f540018001013a 0x17ac003400b83d6 0x21c31681e6802b) (w 0x1d5c15a84590396 0xd0c460807d125e 0x20cc0888181082e 0x2d430d80151062)) (q (w 0x17fc39488e7110a 0x274004882310be 0x400180070016 0x60c1ee89048003) (w 0x2032001c4f109de 0x1c2f681eb0002 0x1c03d80b48003 0x1e3fd80018002))) (q (q (w 0x48a004c22b04c9 0x225401182630162 0x8a413282170432 0x56087804e8017) (w 0xbc0c882dd0ae1 0x30c0058231045a 0x6e440826a802f 0x7626480750089)) (q (w 0xa642d780150ead 0x185c06182290036 0x22142bb880d0f46 0x271c5f885310e52) (w 0x20d43fd858100ae 0x14a200ac00116c2 0x5641a80150b02 0x168c01780b7048d)))) (q (q (q (w 0x30c005401f8b4a 0x2a72010c229003e 0x91444a888102f2 0x85c10c80b30162) (w 0x6bc00482470506 0x185c25882290042 0x1d0430c863f0f7a 0x2a6439887290e22)) (q (w 0x2d8400a80070fd2 0x8c40174009906a 0x1e8c30b8016802b 0x168c00a801e802f) (w 0x185c0d780158b4a 0x5c3888883128a 0x44c4e487bd0e62 0xaf415a80010372))) (q (q (w 0x2416189bd0586 0x20ec3ea8b61106a 0xa6405882028013 0x8b4061801b005e) (w 0x8a401080150462 0x2600481ea802b 0x80c4b7822d005d 0x273c2b480b10016)) (q (w 0x185c14a822904c2 0x185c00a400b96c2 0x20d45b085811062 0xe641cd83fa802f) (w 0xa040d288ce8037 0x1634057801b02ba 0x540f088310026 0x1c443a0861714c6)))))))) (q (q (q (q (q (q (w 0x1ca446486c90e46 0x2742ff872b0e62 0x2c40687890852 0x188c41a8017000e) (w 0x7ac3ea8b610a86 0xbf2005c83b17e2 0x2a009c2ff03c6 0xc441840158be2)) (q (w 0x1ca444287410f46 0x113c00a85f50bfa 0x2c004808d106a 0x2a004c7d51076) (w 0x7ac3ea8009137e 0x170a004cb5f0346 0x24411400b890a 0x1a445288788802b))) (q (q (w 0xdc12580c915aa 0x20341618617044e 0x1b2438486890f46 0x1ca439987351192) (w 0x10e45b081ff0e56 0x16242c38015000e 0x5e41a80091076 0x5a00dc0b90f45)) (q (w 0x54003801b0be2 0x5c28389c6802f 0x1e8c21d86f4802f 0x5c2f980091076) (w 0x17cc00d40178be2 0x5c3a288d90ff6 0x563ea80150002 0x240ff807916c1)))) (q (q (q (w 0x20ec00a89e2802f 0x68414081b6803f 0x28e2010c6910996 0xfea012c48707ba) (w 0x21d401089ab13da 0x424086815c8043 0x18f4528802103b6 0x1cc439184c10986)) (q (w 0x10e42e287350d12 0x17f439588c90d92 0x75414080ee8043 0xf5c43a89970996) (w 0xbe416282c7004a 0x1e242e280210c7e 0x20d43fd84391062 0x1c8c3a08823003e))) (q (q (w 0x1cc439488d91192 0x5c04e85fd0e56 0x2441d80010c46 0x540f08b610a86) (w 0x164200ac1eb0faa 0x59c1dd81c1034e 0x5e25e801d0c7e 0x25a200ec48701a1)) (q (w 0x2a8413b8241046a 0x2fc42b0800f052a 0x98a00fc01516c2 0x225413988d70482) (w 0x3c52f8a9d04da 0x165c2a4821704f2 0x2fc45b080150ac2 0x13ac03b86f08043))))) (q (q (q (q (w 0x1abc3628013020a 0x13042618695004e 0x9cc10182068027 0x11ec1318011112a) (w 0x2a745d280410de2 0x4c31f857704f2 0x228410a814700d2 0x1d042a185b5002e)) (q (w 0x1a2439488e7110a 0x158400785ff0e6a 0x20c43d18b61002a 0x8400f809d000e) (w 0x1f5403f80091046 0x1a009c83b17e2 0x1e004801316d6 0x8c112824104cd))) (q (q (w 0x9dc16f818b005e 0x260a0889504e6 0x3c00482350021 0x2d840038bf10ac2) (w 0x49c0f5883b002a 0xb94002803a800f 0x6b407d8a8b04ee 0x2d414a8635128a)) (q (w 0x4bc0e380730cae 0x1600385bf0cae 0x1401f84a915a1 0x1a002c0070cae) (w 0x7412a4009823e 0x12cc03e800d0622 0x6f4015880d06aa 0x11f41fd87d5044e)))) (q (q (q (w 0x232447387090bda 0x6c39587290e66 0x208c41a87fb0f46 0x7f405a80010faa) (w 0x14003800901c6 0x62002c0070bde 0x1a002c0050002 0x160f580050bda)) (q (w 0x2403d865700cd 0x119a006c007016a 0x4ac0ce86790626 0x143a007c281119e) (w 0x5a40a284b30286 0x1a444dd8003063e 0x1adc30f8035001e 0x26e41fd869510ea))) (q (q (w 0x6f40b68183028e 0x1e8c41a883108fa 0x1fec00587d51046 0x1c2434485eb03c2) (w 0x1a8c3918711110a 0x1ca439987351192 0x2d42ff872b0e62 0x12c071809d0f12)) (q (w 0x3400380010012 0x7ac00385ef000a 0x151c1688a3a8003 0x18e44e78267044a) (w 0x8fa001c001051e 0x8d444080230316 0x185c00180010482 0xe41d848d16be)))))) (w 0x405a80d700f5 0x1610006 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h50 h58 h59 h61 h64 h114 h123 h125
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4119,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1292 u25 25) u58 58),Z2154,(R (R Z3078 u58 58) u64 64)⟩,⟨(R Z522 u67 67),Z1492,Z2333,Z3328⟩,⟨Z751,(R Z1613 u64 64),Z2484,Z3756⟩,⟨(R Z1027 u5 5),Z1889,Z2811,Z4049⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4139,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1379,(R u123 Z2202 123),(R u61 Z3129 61)⟩,⟨Z579,Z1522,Z2366,Z3386⟩,⟨(R u1 Z798 1),Z1704,Z2656,Z3828⟩,⟨(R u6 Z1073 6),(R u70 Z1940 70),Z2841,Z4069⟩⟩,⟨⟨⟨Z421,Z4155,Z421,Z421⟩,Z1407,Z2240,(R u123 Z3242 123)⟩,⟨(R Z631 u69 69),Z1540,Z2390,Z3512⟩,⟨Z907,Z1754,(R Z2699 u114 114),Z3880⟩,⟨(R u7 Z1129 7),(R u71 Z1991 71),Z2890,Z4085⟩⟩,⟨⟨Z466,Z1426,Z2272,Z3301⟩,⟨(R u70 Z677 70),Z1573,Z2430,Z3641⟩,⟨Z984,Z1837,Z2781,Z4030⟩,⟨(R Z1184 u8 8),(R Z2034 u8 8),Z2911,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4123,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1318 u89 89) u122 122),(R (R Z2164 u105 105) u122 122),(R u123 Z3086 123)⟩,⟨Z528,Z1508,Z2341,Z3339⟩,⟨(R Z761 u8 8),Z1636,Z2613,Z3762⟩,⟨Z1037,(R Z1900 u69 69),Z2815,(R (R Z4056 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4143,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1384,Z2226,Z3198⟩,⟨Z609,Z1528,Z2371,Z3413⟩,⟨Z845,Z1724,Z2667,Z3858⟩,⟨(R u70 Z1089 70),(R u70 Z1947 70),Z2847,Z4073⟩⟩,⟨⟨⟨Z440,Z4159,Z440,Z440⟩,Z1413,Z2250,Z3246⟩,⟨(R u6 Z648 6),Z1547,Z2401,Z3564⟩,⟨Z925,Z1773,(R (R Z2747 u113 113) u125 125),Z4017⟩,⟨(R u71 Z1144 71),(R u71 Z1999 71),Z2895,Z4089⟩⟩,⟨⟨Z474,Z1456,Z2304,Z3305⟩,⟨(R u7 Z691 7),Z1579,Z2437,Z3656⟩,⟨Z990,Z1842,Z2788,Z4034⟩,⟨Z1193,Z2048,(R u123 (R u121 Z3029 121) 123),(R (R Z4106 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨Z187,Z4127,Z187,Z187⟩,Z1339,(R (R Z2168 u105 105) u122 122),(R u61 (R u57 Z3111 57) 61)⟩,⟨Z565,Z1512,Z2357,Z3373⟩,⟨Z781,(R u1 Z1644 1),(R u123 Z2625 123),Z3789⟩,⟨Z1045,(R u6 Z1918 6),Z2829,Z4060⟩⟩,⟨⟨⟨Z368,(R (R Z4147 u50 50) u114 114),Z368,Z368⟩,Z1390,Z2230,(R (R Z3205 u122 122) u125 125)⟩,⟨Z616,Z1532,Z2382,Z3432⟩,⟨Z873,(R (R Z1743 u66 66) u114 114),Z2683,Z3862⟩,⟨(R u70 Z1099 70),Z1952,Z2855,Z4077⟩⟩,⟨⟨⟨Z450,Z4163,Z450,Z450⟩,Z1417,Z2260,(R u123 Z3256 123)⟩,⟨(R u70 Z661 70),Z1562,Z2411,Z3591⟩,⟨Z937,(R Z1797 u67 67),(R (R Z2752 u113 113) u125 125),Z4021⟩,⟨(R u71 Z1153 71),(R u71 Z2004 71),Z2902,Z4093⟩⟩,⟨⟨Z484,(R (R Z1476 u89 89) u125 125),(R (R Z2323 u105 105) u125 125),Z3315⟩,⟨(R u71 Z726 71),Z1584,(R Z2458 u64 64),Z3708⟩,⟨Z997,Z1849,(R Z2801 u114 114),Z4038⟩,⟨Z1200,(R Z2059 u72 72),(R u123 (R u121 Z3039 121) 123),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z4131,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1369 u89 89),(R (R Z2193 u41 41) u59 59),(R u61 (R u57 Z3118 57) 61)⟩,⟨Z574,Z1517,Z2361,Z3380⟩,⟨(R Z789 u72 72),(R u65 Z1679 65),Z2652,Z3823⟩,⟨Z1057,(R u6 Z1924 6),Z2834,Z4064⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R Z4151 u50 50) u114 114),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1394,Z2235,(R (R Z3209 u122 122) u125 125)⟩,⟨Z625,Z1536,Z2386,Z3469⟩,⟨(R (R Z895 u66 66) u114 114),Z1748,Z2693,Z3867⟩,⟨Z1105,(R u7 Z1976 7),(R Z2880 u64 64),Z4081⟩⟩,⟨⟨⟨Z457,Z4167,Z457,Z457⟩,Z1421,Z2264,Z3294⟩,⟨(R u70 Z670 70),Z1569,Z2420,Z3619⟩,⟨Z977,Z1824,Z2757,Z4026⟩,⟨Z1163,Z2022,Z2907,Z4097⟩⟩,⟨⟨Z501,(R (R Z1480 u89 89) u125 125),(R (R Z2328 u105 105) u125 125),Z3319⟩,⟨(R u71 Z732 71),Z1595,Z2467,Z3721⟩,⟨Z1001,Z1881,Z2807,Z4044⟩,⟨(R Z1210 u72 72),Z2117,Z3052,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4120,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1307,Z2156,(R u123 Z3083 123)⟩,⟨(R Z525 u67 67),Z1493,Z2334,Z3331⟩,⟨Z755,Z1617,Z2485,Z3757⟩,⟨Z1032,Z1890,Z2812,Z4050⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z4140 u50 50) u114 114),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1380,(R Z2218 u105 105),Z3158⟩,⟨Z580,Z1523,Z2367,Z3388⟩,⟨(R u65 Z821 65),(R (R Z1716 u2 2) u50 50),Z2657,Z3829⟩,⟨(R u6 Z1074 6),(R u70 Z1941 70),Z2844,(R (R Z4070 u50 50) u114 114)⟩⟩,⟨⟨⟨Z424,Z4156,Z424,Z424⟩,Z1408,Z2241,(R u123 Z3243 123)⟩,⟨Z633,Z1541,Z2392,Z3521⟩,⟨Z911,Z1760,Z2700,Z3881⟩,⟨(R u7 Z1130 7),(R u71 Z1993 71),Z2891,Z4086⟩⟩,⟨⟨(R Z468 u66 66),Z1428,Z2274,Z3302⟩,⟨(R u70 Z679 70),Z1575,Z2433,Z3644⟩,⟨Z985,Z1839,Z2782,Z4031⟩,⟨(R Z1186 u8 8),Z2042,(R u123 (R u121 Z3026 121) 123),Z4102⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4124,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R (R Z1319 u89 89) u122 122),(R Z2165 u105 105),(R u123 Z3087 123)⟩,⟨Z532,Z1509,Z2342,Z3341⟩,⟨Z775,Z1637,(R (R Z2615 u49 49) u59 59),Z3763⟩,⟨Z1039,(R Z1901 u69 69),Z2817,Z4057⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4144,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1385,Z2227,Z3199⟩,⟨Z610,Z1529,Z2372,Z3417⟩,⟨Z850,Z1730,Z2679,Z3859⟩,⟨(R u70 Z1091 70),(R u70 Z1949 70),Z2849,Z4074⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4160,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1414,Z2251,Z3247⟩,⟨(R u6 Z650 6),Z1552,Z2406,Z3572⟩,⟨Z926,Z1774,(R (R Z2748 u113 113) u125 125),Z4018⟩,⟨(R u71 Z1146 71),(R u71 Z2000 71),Z2896,Z4090⟩⟩,⟨⟨Z478,Z1457,Z2306,Z3306⟩,⟨(R u71 Z714 71),Z1581,Z2439,Z3689⟩,⟨Z992,Z1846,Z2793,Z4035⟩,⟨Z1194,Z2049,(R u123 (R u121 Z3036 121) 123),Z4107⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4128,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R (R Z1344 u25 25) u59 59),Z2170,(R u61 (R u57 Z3112 57) 61)⟩,⟨Z566,Z1513,Z2358,Z3375⟩,⟨Z784,(R u1 Z1647 1),(R u123 Z2629 123),Z3791⟩,⟨Z1048,(R u6 Z1920 6),Z2830,Z4061⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R Z4148 u50 50) u114 114),(R u1 Z370 1),(R u1 Z370 1)⟩,Z1391,Z2231,(R (R Z3206 u122 122) u125 125)⟩,⟨Z618,Z1533,Z2383,Z3437⟩,⟨Z876,(R (R Z1744 u66 66) u114 114),Z2690,Z3863⟩,⟨(R u70 Z1100 70),Z1958,Z2857,Z4078⟩⟩,⟨⟨⟨Z451,Z4164,Z451,Z451⟩,Z1418,Z2261,(R Z3261 u125 125)⟩,⟨(R u70 Z664 70),Z1563,Z2412,Z3613⟩,⟨(R Z949 u67 67),(R Z1798 u67 67),Z2753,Z4022⟩,⟨(R u71 Z1155 71),Z2005,Z2903,Z4094⟩⟩,⟨⟨Z490,(R (R Z1477 u89 89) u125 125),(R (R Z2325 u105 105) u125 125),Z3316⟩,⟨(R u71 Z727 71),Z1585,(R Z2460 u64 64),Z3710⟩,⟨Z998,Z1850,(R Z2802 u114 114),Z4040⟩,⟨Z1202,(R Z2060 u72 72),(R u123 (R u121 Z3040 121) 123),Z4111⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4132,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1375,(R (R Z2194 u41 41) u59 59),(R u61 (R u57 Z3122 57) 61)⟩,⟨Z575,Z1518,Z2362,Z3382⟩,⟨(R Z790 u72 72),(R (R Z1687 u105 105) u113 113),Z2653,Z3824⟩,⟨(R u6 Z1060 6),(R u6 Z1925 6),Z2835,Z4065⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R Z4152 u50 50) u114 114),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1402,Z2236,Z3211⟩,⟨(R Z627 u69 69),Z1537,Z2387,Z3470⟩,⟨(R (R Z896 u66 66) u114 114),Z1749,(R Z2694 u114 114),Z3868⟩,⟨Z1110,(R u7 Z1977 7),(R Z2881 u64 64),Z4082⟩⟩,⟨⟨Z459,Z1423,Z2267,Z3298⟩,⟨(R u70 Z673 70),Z1570,Z2421,Z3620⟩,⟨Z979,Z1828,Z2768,Z4027⟩,⟨Z1172,Z2023,Z2908,Z4098⟩⟩,⟨⟨Z504,Z1481,Z2329,Z3320⟩,⟨Z739,(R Z1609 u64 64),Z2471,Z3722⟩,⟨Z1002,Z1883,Z2808,Z4046⟩,⟨(R Z1214 u72 72),(R (R Z2138 u41 41) u58 58),(R (R (R Z3073 u58 58) u59 59) u64 64),(R (R Z4116 u50 50) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4121,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1312,Z2158,(R u123 Z3084 123)⟩,⟨(R Z526 u67 67),Z1494,Z2336,Z3333⟩,⟨Z758,Z1621,Z2487,Z3758⟩,⟨Z1034,Z1892,Z2813,Z4051⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4141,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1381,Z2223,(R u61 Z3166 61)⟩,⟨(R Z601 u5 5),Z1525,Z2368,Z3390⟩,⟨(R u65 Z824 65),Z1720,Z2664,Z3830⟩,⟨(R u6 Z1076 6),(R u70 Z1944 70),Z2845,Z4071⟩⟩,⟨⟨⟨Z431,Z4157,Z431,Z431⟩,Z1409,Z2242,(R u123 Z3244 123)⟩,⟨(R u6 Z638 6),Z1543,Z2393,Z3550⟩,⟨Z913,Z1763,Z2730,Z3883⟩,⟨(R u71 Z1139 71),(R u71 Z1994 71),Z2892,Z4087⟩⟩,⟨⟨(R Z469 u66 66),(R u61 Z1432 61),Z2276,Z3303⟩,⟨Z682,Z1576,Z2434,Z3651⟩,⟨Z986,Z1840,Z2783,Z4032⟩,⟨Z1190,Z2043,(R u123 (R u121 Z3027 121) 123),Z4103⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z4125 u50 50) u114 114),Z141,Z141⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2166 u105 105) u122 122),(R u61 (R u57 Z3106 57) 61)⟩,⟨Z550,Z1510,Z2354,Z3353⟩,⟨Z777,Z1638,(R (R Z2616 u49 49) u59 59),Z3784⟩,⟨Z1041,(R Z1903 u69 69),Z2823,Z4058⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4145,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1387,Z2228,Z3200⟩,⟨Z612,Z1530,Z2374,Z3420⟩,⟨(R (R Z868 u2 2) u50 50),(R Z1741 u66 66),Z2680,Z3860⟩,⟨(R u70 Z1093 70),(R u70 Z1950 70),Z2853,Z4075⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4161,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1415,Z2253,(R u123 Z3254 123)⟩,⟨(R u6 Z651 6),Z1553,Z2409,Z3574⟩,⟨Z928,(R Z1794 u67 67),(R Z2750 u125 125),Z4019⟩,⟨(R u71 Z1150 71),(R u71 Z2002 71),Z2897,Z4091⟩⟩,⟨⟨Z480,Z1462,Z2311,Z3310⟩,⟨(R u71 Z721 71),Z1582,Z2444,Z3696⟩,⟨Z994,Z1847,Z2794,Z4036⟩,⟨Z1196,Z2051,(R u123 (R u121 Z3037 121) 123),Z4108⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4129,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R (R Z1345 u25 25) u59 59),Z2188,(R u61 (R u57 Z3116 57) 61)⟩,⟨Z568,Z1514,Z2359,Z3376⟩,⟨(R Z786 u72 72),(R u65 Z1670 65),(R Z2643 u113 113),Z3816⟩,⟨(R Z1051 u69 69),(R u6 Z1921 6),Z2832,Z4062⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R Z4149 u50 50) u114 114),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1392,Z2232,(R (R Z3207 u122 122) u125 125)⟩,⟨Z619,Z1534,Z2384,Z3445⟩,⟨Z882,(R (R Z1745 u66 66) u114 114),Z2691,Z3864⟩,⟨(R u70 Z1102 70),(R u7 Z1965 7),Z2859,Z4079⟩⟩,⟨⟨⟨Z453,Z4165,Z453,Z453⟩,Z1419,Z2262,Z3292⟩,⟨(R u70 Z667 70),Z1564,Z2416,Z3614⟩,⟨(R Z950 u67 67),Z1799,Z2755,Z4024⟩,⟨(R u71 Z1156 71),Z2011,Z2904,(R (R Z4095 u50 50) u114 114)⟩⟩,⟨⟨Z493,(R Z1478 u125 125),(R Z2326 u125 125),Z3317⟩,⟨(R u71 Z729 71),Z1587,(R Z2461 u64 64),Z3716⟩,⟨Z999,Z1851,(R Z2805 u114 114),(R (R Z4041 u50 50) u114 114)⟩,⟨Z1204,(R Z2061 u72 72),(R u123 (R u121 Z3041 121) 123),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),(R (R Z4133 u50 50) u114 114),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1376,(R Z2195 u59 59),(R u61 (R u57 Z3123 57) 61)⟩,⟨Z577,Z1519,Z2363,Z3384⟩,⟨Z792,Z1693,Z2654,Z3825⟩,⟨(R u6 Z1069 6),(R u70 Z1935 70),Z2836,Z4066⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4153,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1403,Z2237,(R u61 Z3227 61)⟩,⟨(R Z628 u69 69),Z1538,Z2388,Z3472⟩,⟨(R (R Z897 u66 66) u114 114),Z1751,(R Z2695 u114 114),Z3874⟩,⟨(R u7 Z1113 7),(R u7 Z1978 7),(R Z2884 u64 64),(R (R Z4083 u50 50) u114 114)⟩⟩,⟨⟨Z460,Z1424,Z2269,Z3299⟩,⟨(R u70 Z674 70),Z1571,Z2422,Z3632⟩,⟨Z981,Z1829,(R Z2776 u50 50),Z4028⟩,⟨Z1178,Z2025,Z2909,Z4099⟩⟩,⟨⟨Z510,Z1482,Z2330,Z3321⟩,⟨Z745,(R Z1610 u64 64),Z2482,Z3735⟩,⟨Z1003,Z1884,Z2809,Z4047⟩,⟨Z1269,(R (R Z2140 u41 41) u58 58),(R (R (R Z3074 u58 58) u59 59) u64 64),Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4122,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1317 u89 89) u122 122),Z2161,(R u123 Z3085 123)⟩,⟨Z527,Z1496,Z2340,Z3335⟩,⟨(R Z760 u8 8),Z1635,Z2594,Z3760⟩,⟨Z1035,Z1895,Z2814,Z4053⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4142,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1382,Z2224,(R (R Z3184 u58 58) u64 64)⟩,⟨(R Z602 u5 5),Z1526,Z2369,Z3410⟩,⟨(R (R Z840 u89 89) u113 113),Z1721,Z2665,Z3854⟩,⟨(R u70 Z1086 70),(R u70 Z1946 70),Z2846,Z4072⟩⟩,⟨⟨⟨Z437,Z4158,Z437,Z437⟩,Z1412,Z2243,Z3245⟩,⟨(R u6 Z644 6),Z1544,Z2394,Z3563⟩,⟨Z916,(R Z1768 u3 3),Z2736,Z4015⟩,⟨(R u71 Z1142 71),(R u71 Z1997 71),Z2894,Z4088⟩⟩,⟨⟨(R Z472 u66 66),(R Z1449 u25 25),(R Z2298 u41 41),Z3304⟩,⟨Z686,Z1578,Z2435,Z3652⟩,⟨Z987,Z1841,Z2787,Z4033⟩,⟨Z1191,Z2045,(R u123 (R u121 Z3028 121) 123),Z4105⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4126,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R Z1321 u122 122),(R (R Z2167 u105 105) u122 122),(R u61 (R u57 Z3110 57) 61)⟩,⟨Z564,Z1511,Z2356,Z3372⟩,⟨Z778,Z1639,(R (R Z2618 u49 49) u59 59),Z3787⟩,⟨Z1043,Z1905,Z2824,Z4059⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4146,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1388,Z2229,Z3204⟩,⟨Z613,Z1531,Z2381,Z3427⟩,⟨Z872,(R (R Z1742 u66 66) u114 114),Z2681,Z3861⟩,⟨(R u70 Z1097 70),(R u70 Z1951 70),Z2854,Z4076⟩⟩,⟨⟨⟨Z448,Z4162,Z448,Z448⟩,Z1416,Z2254,(R u123 Z3255 123)⟩,⟨(R u6 Z653 6),Z1561,Z2410,Z3575⟩,⟨Z929,(R Z1796 u67 67),(R (R Z2751 u113 113) u125 125),Z4020⟩,⟨(R u71 Z1152 71),(R u71 Z2003 71),Z2898,Z4092⟩⟩,⟨⟨Z481,Z1468,Z2317,Z3313⟩,⟨(R u71 Z723 71),Z1583,(R Z2456 u64 64),Z3707⟩,⟨Z995,Z1848,(R Z2800 u114 114),Z4037⟩,⟨Z1198,Z2054,(R u123 (R u121 Z3038 121) 123),Z4109⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4130,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R (R Z1346 u25 25) u59 59),(R (R Z2191 u41 41) u59 59),(R u61 (R u57 Z3117 57) 61)⟩,⟨Z569,Z1516,Z2360,Z3378⟩,⟨(R Z787 u72 72),(R u65 Z1673 65),Z2647,Z3817⟩,⟨(R Z1053 u69 69),(R u6 Z1923 6),Z2833,Z4063⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),(R (R Z4150 u50 50) u114 114),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1393,Z2233,(R Z3208 u125 125)⟩,⟨Z622,Z1535,Z2385,Z3446⟩,⟨(R (R Z894 u66 66) u114 114),Z1746,Z2692,Z3866⟩,⟨(R u70 Z1103 70),(R u7 Z1967 7),Z2863,Z4080⟩⟩,⟨⟨⟨Z454,Z4166,Z454,Z454⟩,Z1420,Z2263,Z3293⟩,⟨(R u70 Z668 70),Z1565,Z2419,Z3616⟩,⟨Z951,Z1820,Z2756,(R (R Z4025 u50 50) u114 114)⟩,⟨Z1158,Z2019,Z2905,Z4096⟩⟩,⟨⟨(R Z496 u3 3),(R (R Z1479 u89 89) u125 125),(R (R Z2327 u105 105) u125 125),Z3318⟩,⟨(R u71 Z730 71),Z1589,Z2464,Z3719⟩,⟨Z1000,Z1880,Z2806,Z4043⟩,⟨Z1207,(R Z2063 u72 72),(R u123 Z3050 123),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4135,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1378,Z2201,(R u61 (R u57 Z3124 57) 61)⟩,⟨Z578,Z1520,Z2365,Z3385⟩,⟨(R u1 Z795 1),Z1698,Z2655,Z3826⟩,⟨(R u6 Z1071 6),(R u70 Z1938 70),Z2840,Z4067⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4154,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1404,Z2239,(R (R Z3236 u59 59) u64 64)⟩,⟨(R Z630 u69 69),Z1539,Z2389,Z3491⟩,⟨Z898,Z1752,(R Z2697 u114 114),Z3875⟩,⟨(R u7 Z1127 7),(R u71 Z1988 71),(R Z2885 u64 64),Z4084⟩⟩,⟨⟨Z463,Z1425,Z2270,Z3300⟩,⟨(R u70 Z676 70),Z1572,Z2424,Z3633⟩,⟨Z982,Z1836,(R Z2778 u50 50),Z4029⟩,⟨Z1181,Z2028,Z2910,Z4100⟩⟩,⟨⟨Z513,Z1483,Z2331,Z3323⟩,⟨Z749,(R Z1612 u64 64),Z2483,Z3749⟩,⟨Z1004,Z1886,Z2810,Z4048⟩,⟨(R (R Z1291 u25 25) u58 58),(R (R Z2141 u41 41) u58 58),(R (R (R Z3075 u58 58) u59 59) u64 64),Z4118⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
