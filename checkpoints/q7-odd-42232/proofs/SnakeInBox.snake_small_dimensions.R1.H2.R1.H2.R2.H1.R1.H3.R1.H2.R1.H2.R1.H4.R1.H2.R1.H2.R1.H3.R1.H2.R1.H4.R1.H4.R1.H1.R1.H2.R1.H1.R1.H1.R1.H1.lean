import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s1851744 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 10201735192) (lf 548899) (lf 548899)) (lf 15906349229) (lf 6241787981) (lf 1144046262788374734)) (node (node (lf 10403111059) (lf 116560447045686) (lf 10403111059) (lf 10403111059)) (lf 855784546461073558) (lf 66526426882133) (lf 141304358887615)) (node (node (lf 1286173) (lf 14630568026) (lf 1286173) (lf 1286173)) (lf 139101174472891) (lf 139103322218709) (lf 3244331)) (node (lf 95119098552483) (lf 5033730115) (lf 62129454243881) (lf 3252619))) (node (node (node (lf 1122437) (lf 98966247473176) (lf 1122437) (lf 1122437)) (lf 1450033) (lf 7449731147) (lf 141303419314353)) (node (node (lf 99516339658901) (lf 123157785346106) (lf 99516339658901) (lf 99516339658901)) (lf 136902151184567) (lf 136903762026649) (lf 141304358904001)) (node (node (lf 6375596055) (lf 16643981412) (lf 6375596055) (lf 6375596055)) (lf 9298023808194401632412) (lf 69825498701911) (lf 3473729)) (node (lf 819750800901554310) (lf 55531042054213) (lf 1630362445917274154) (lf 12080021509))) (node (node (node (lf 7379382255801213173892) (lf 100066832859176) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12282405043) (lf 62128917192781) (lf 843863)) (node (node (lf 819738705199775878) (lf 136352327729216) (lf 819738705199775878) (lf 819738705199775878)) (lf 1414164371881811994) (lf 122610379350171) (lf 3227907)) (node (node (lf 53328528777241) (lf 139654620758136) (lf 53328528777241) (lf 53328528777241)) (lf 105015911309487) (lf 12986944728738600517712) (lf 3391829)) (node (lf 8560118009301034107016) (lf 113812943986883) (lf 59930565189709) (lf 15704342533))) (node (node (node (lf 1695879) (lf 105565196386356) (lf 1695879) (lf 1695879)) (lf 103915996995733) (lf 1744981) (lf 208915598770268)) (node (node (lf 7969822190145161576584) (lf 128657088397396) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855786745484361882) (lf 68725718605853) (lf 3227927)) (node (lf 12013838499) (lf 11806208974138999439392) (lf 15772442819) (lf 3375461)) (node (lf 1053937981860438178) (lf 8560262142083443753096) (lf 1135037413930401964) (lf 13422878792)))) (node (node (node (node (lf 1597573) (lf 12885426193) (lf 1597573) (lf 1597573)) (lf 7449468971) (lf 14832738507) (lf 1974385)) (node (node (lf 14161240211) (lf 12214632502) (lf 14161240211) (lf 14161240211)) (lf 31339772813337) (lf 53332287348761) (lf 140754603065534)) (node (node (lf 6241624093) (lf 138553095848026) (lf 6241624093) (lf 6241624093)) (lf 139100906021037) (lf 139103053717661) (lf 3391797)) (node (lf 774711505958748292) (lf 15235326147) (lf 57731139051561) (lf 3219847))) (node (node (node (lf 73735) (lf 109961363914776) (lf 73735) (lf 73735)) (lf 62126769446957) (lf 14027448519) (lf 9445818464106941382832)) (node (node (lf 6641530511650192507012) (lf 131953878499386) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106115288703145) (lf 1008925627771322520) (lf 141304224751809)) (node (node (lf 12819112095) (lf 16107044966) (lf 12819112095) (lf 12819112095)) (lf 35738356244535) (lf 52232909938719) (lf 3178821)) (node (lf 89464347826477860678582280) (lf 117111478853827) (lf 131407411962027) (lf 12885426181))) (node (node (node (lf 630801) (lf 116559507521576) (lf 630801) (lf 630801)) (lf 12550856883) (lf 123709085573321) (lf 1693419987324829752)) (node (node (lf 84628054252200188107210772) (lf 13422477384) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 105016045559963) (lf 122610245001371) (lf 3514795)) (node (lf 106113677893785) (lf 140200551866527) (lf 12986944727638820388896) (lf 3539285)) (node (lf 10994520702001000833058) (lf 1646665) (lf 62129722662989) (lf 16644087928))) (node (node (node (lf 927837191354318982) (lf 119858847760436) (lf 927837191354318982) (lf 927837191354318982)) (lf 846777897163571348) (lf 121510599237829) (lf 1711436585126035516)) (node (node (lf 50031738740763) (lf 139652204838996) (lf 50031738740763) (lf 50031738740763)) (lf 33539064504365) (lf 68725987057741) (lf 3244315)) (node (lf 15235080355) (lf 141300197744825) (lf 1603340847951945796) (lf 3506533)) (node (lf 3020251173) (lf 58829979607107) (lf 69826572574827) (lf 15033491552)))) (node (node (node (node (lf 1335443) (lf 1187926) (lf 1335443) (lf 1335443)) (lf 16040468655) (lf 15906513101) (lf 13577312605488242360368)) (node (node (lf 46731190509587) (lf 136351656640566) (lf 46731190509587) (lf 46731190509587)) (lf 35737953542169) (lf 53332287332377) (lf 141304359002361)) (node (node (lf 12684861595) (lf 128657893703776) (lf 12684861595) (lf 12684861595)) (lf 139101174472885) (lf 9298167940976811278492) (lf 3522869)) (node (lf 56627600613411) (lf 15235375299) (lf 136904835670185) (lf 3441021))) (node (node (node (lf 1122439) (lf 123155503644696) (lf 1122439) (lf 1122439)) (lf 106114751783081) (lf 16040714443) (lf 1728691)) (node (node (lf 47830433718291) (lf 116561118134336) (lf 47830433718291) (lf 47830433718291)) (lf 136901614280857) (lf 52233044189211) (lf 141303956119745)) (node (node (lf 14966579355) (lf 131957099724906) (lf 14966579355) (lf 14966579355)) (lf 35738356211743) (lf 140202833862863) (lf 3490121)) (node (lf 128105521160359) (lf 954873085387358340) (lf 1071986469458690218) (lf 14228168788))) (node (node (node (lf 1679533) (lf 11275108392) (lf 1679533) (lf 1679533)) (lf 12550824083) (lf 8855446076609906966672) (lf 136904835801273)) (node (node (lf 119307280507029) (lf 128656283091016) (lf 119307280507029) (lf 119307280507029)) (lf 105015911276715) (lf 990912328639266970) (lf 3211529)) (node (lf 8265006124671624773776) (lf 9371810785588751483038) (lf 123709890961617) (lf 3318163)) (node (lf 102815948431523) (lf 128106595147973) (lf 132507057873069) (lf 10201653272))) (node (node (node (lf 1187977) (lf 128654940913716) (lf 1187977) (lf 1187977)) (lf 1499191) (lf 990910679573217476) (lf 139104127525053)) (node (node (lf 120409073885339) (lf 835670) (lf 120409073885339) (lf 120409073885339)) (lf 35738221977645) (lf 123709890977997) (lf 3359011)) (node (lf 29139809902627) (lf 106115557171361) (lf 7449927751) (lf 3391851)) (node (lf 11611234469) (lf 120410416439491) (lf 62129856897103) (lf 15704342535)))) (node (node (node (node (lf 73733) (lf 15704342545) (lf 73733) (lf 73733)) (lf 12819226791) (lf 8707854109071898132676) (lf 141303419363561)) (node (node (lf 46732801187861) (lf 109963645616186) (lf 46732801187861) (lf 46732801187861)) (lf 101717107974313) (lf 136904298930389) (lf 141304358969585)) (node (node (lf 14832378013) (lf 139653010145376) (lf 14832378013) (lf 14832378013)) (lf 139100905971869) (lf 53332690034767) (lf 3522875)) (node (lf 100617059377319) (lf 55530236715075) (lf 136355079848104) (lf 3383707))) (node (node (node (lf 40134926082057) (lf 131951596797976) (lf 40134926082057) (lf 40134926082057)) (lf 7084346957107568115856) (lf 8781650092566125297862) (lf 991319)) (node (node (lf 100615582834835) (lf 12885721152) (lf 100615582834835) (lf 100615582834835)) (lf 136901614182553) (lf 1558297154291458074) (lf 3162371)) (node (node (lf 8191210140627843104918) (lf 136355548954736) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691372703) (lf 1008928926708908190) (lf 3178833)) (node (lf 128105521225897) (lf 47834058006599) (lf 1941613) (lf 819205))) (node (node (node (lf 647185) (lf 138549740404776) (lf 647185) (lf 647185)) (lf 1387141674337476628) (lf 14295916691) (lf 136904768684216)) (node (node (lf 101715631349897) (lf 119860995244116) (lf 101715631349897) (lf 101715631349897)) (lf 855787295844221098) (lf 68725987057755) (lf 3162383)) (node (lf 2885984291) (lf 11806208975238779568176) (lf 9445746397716005191840) (lf 3473761)) (node (lf 129204361715875) (lf 7969930299079227113608) (lf 139104396091565) (lf 12214919222))) (node (node (node (lf 1543675923) (lf 139650057355316) (lf 1543675923) (lf 1543675923)) (lf 855785096552530086) (lf 990910679573102740) (lf 1153060608667254972)) (node (node (lf 120409073868947) (lf 16912449622) (lf 120409073868947) (lf 120409073868947)) (lf 68723839311901) (lf 139103053766869) (lf 3408169)) (node (lf 55528894308389) (lf 9445602264933595480224) (lf 62129454243941) (lf 3441009)) (node (lf 12685025453) (lf 1053955576194228418) (lf 140203907735759) (lf 16644104312))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12080021521) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8707709976289488486564) (lf 6241755205) (lf 1144046262788374702)) (node (node (lf 12013723795) (lf 12214517814) (lf 12013723795) (lf 12013723795)) (lf 1515577) (lf 48934106603545) (lf 141304358756543)) (node (node (lf 2214830107) (lf 128657491050586) (lf 2214830107) (lf 2214830107)) (lf 103916399665325) (lf 139103322218701) (lf 3309867)) (node (lf 99517145063587) (lf 13356277955) (lf 57731273269289) (lf 3449251))) (node (node (node (lf 1220741) (lf 100065759117336) (lf 1220741) (lf 1220741)) (lf 35737416622121) (lf 6375989319) (lf 9445818464107210014928)) (node (node (lf 117108525703317) (lf 12483067962) (lf 117108525703317) (lf 117108525703317)) (lf 101717107875993) (lf 136904298930377) (lf 141304358772929)) (node (node (lf 86441664369572614550798358) (lf 16912449636) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 9298010295745849426076) (lf 53332690001951) (lf 3506497)) (node (lf 1384489) (lf 55531042086981) (lf 131407546245323) (lf 12080685108))) (node (node (node (lf 7379454313395251101828) (lf 102265856147496) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12550840499) (lf 62128917192777) (lf 843831)) (node (node (lf 819742003801809030) (lf 138551351017536) (lf 819742003801809030) (lf 819742003801809030)) (lf 1414163272302936090) (lf 121510733439131) (lf 3416479)) (node (node (lf 53330676293661) (lf 139654889193596) (lf 53330676293661) (lf 53330676293661)) (lf 105015911309471) (lf 12986944728738600517664) (lf 3424597)) (node (lf 1400875) (lf 109964519030918) (lf 68726792478797) (lf 15704563818))) (node (node (node (lf 1433759) (lf 109963242962996) (lf 1433759) (lf 1433759)) (lf 99517816152213) (lf 1531274456747122756) (lf 208915598770236)) (node (node (lf 7969822190145161560200) (lf 131955623329876) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1548349) (lf 53332555767885) (lf 3408153)) (node (lf 15235063971) (lf 141300197744829) (lf 15772442787) (lf 3391845)) (node (lf 1053944579064430763) (lf 1663051) (lf 1135039063399170220) (lf 14228185172)))) (node (node (node (node (lf 1204359) (lf 14227767313) (lf 1204359) (lf 1204359)) (lf 11879702699) (lf 15906480331) (lf 13577312605488510992464)) (node (node (lf 7748434236364146507923) (lf 12214648886) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737953558569) (lf 48934106505241) (lf 140754602934462)) (node (node (lf 85837127663781805736280084) (lf 139652607492186) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139100906021021) (lf 9298167940976811344076) (lf 3424565)) (node (lf 810740302977712260) (lf 14161600707) (lf 62129453998121) (lf 3375485))) (node (node (node (lf 188423) (lf 116558433779736) (lf 188423) (lf 188423)) (lf 62126769446953) (lf 14966989007) (lf 9445818463007429755056)) (node (node (lf 7822122132367603810436) (lf 138550948364346) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 136902151184565) (lf 1117015867454455960) (lf 141304224686273)) (node (node (lf 14966595743) (lf 16643981414) (lf 14966595743) (lf 14966595743)) (lf 35738356244527) (lf 123710025195727) (lf 3227975)) (node (lf 89464347826477860678565896) (lf 117111747289283) (lf 131407411765419) (lf 12885991488))) (node (node (node (lf 9887797121271134814212) (lf 11274993704) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12282388643) (lf 132506252353737) (lf 141303956185305)) (node (node (lf 84628054252200188107210760) (lf 123158724870216) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 103916399648939) (lf 999920078253867210) (lf 3547567)) (node (lf 123708011454621) (lf 140200551833775) (lf 123710025212121) (lf 3359067)) (node (lf 10994736874783114616866) (lf 99135754527527676485877828) (lf 68727060930605) (lf 16912523388))) (node (node (node (lf 139273) (lf 123157382692916) (lf 139273) (lf 139273)) (lf 828761849185206420) (lf 121510599237781) (lf 1711436585126035516)) (node (node (lf 50031738707987) (lf 14630469718) (lf 50031738707987) (lf 50031738707987)) (lf 33539064504349) (lf 68725987057693) (lf 3490077)) (node (lf 15235113123) (lf 106115691323553) (lf 1603340847951945764) (lf 3539301)) (node (lf 4094009381) (lf 12175256455500821782594) (lf 62129856929871) (lf 1106020)))) (node (node (node (node (lf 1597587) (lf 15033573472) (lf 1597587) (lf 1597587)) (lf 11745452199) (lf 14832738501) (lf 13577312604388730732592)) (node (node (lf 46732801122323) (lf 138550679928886) (lf 46732801122323) (lf 46732801122323)) (lf 31339638497305) (lf 48933972287513) (lf 141304359002353)) (node (node (lf 14832345243) (lf 131956428636256) (lf 14832345243) (lf 14832345243)) (lf 139101174472877) (lf 9298167940976408625308) (lf 3359035)) (node (lf 88858040197222780681601030) (lf 8338874188302428700867) (lf 136355549880520) (lf 3473789))) (node (node (node (lf 1237127) (lf 10201366552) (lf 1237127) (lf 1237127)) (lf 132503030849705) (lf 14966972615) (lf 15168323762)) (node (node (lf 47830836387863) (lf 12885606464) (lf 47830836387863) (lf 47830836387863)) (lf 106115288604825) (lf 51133398212635) (lf 9482770506747171700928)) (node (node (lf 12819095703) (lf 136355146301546) (lf 12819095703) (lf 12819095703)) (lf 106115691405495) (lf 140202833862815) (lf 3162443)) (node (lf 128104984289445) (lf 954875284410613892) (lf 1071986469458493610) (lf 704517))) (node (node (node (lf 918828892453732484) (lf 11275124776) (lf 918828892453732484) (lf 918828892453732484)) (lf 6863008549520194945170) (lf 8855446076609772716176) (lf 140754200363224)) (node (node (lf 119307817394327) (lf 131954818023496) (lf 119307817394327) (lf 119307817394327)) (lf 105015911276699) (lf 999919527894007962) (lf 3178765)) (node (lf 8265006124671490523280) (lf 9371810785588483047582) (lf 123709890961569) (lf 3375457)) (node (lf 129204227498147) (lf 128107132035269) (lf 139104127639757) (lf 11275395112))) (node (node (node (lf 1319057) (lf 131953475846196) (lf 1319057) (lf 1319057)) (lf 105015777091763) (lf 990910679573217428) (lf 140754468831452)) (node (node (lf 102815008776339) (lf 15704342614) (lf 102815008776339) (lf 102815008776339)) (lf 35738221977629) (lf 139103322218715) (lf 3227941)) (node (lf 55528894275619) (lf 7121298999747529801888) (lf 61029808136231) (lf 3457387)) (node (lf 12684992683) (lf 129207314800843) (lf 62129856897071) (lf 15704580202)))) (node (node (node (node (lf 172037) (lf 16107044881) (lf 172037) (lf 172037)) (lf 16040452263) (lf 1695823) (lf 132507192074449)) (node (node (lf 117108257235091) (lf 116560715481146) (lf 117108257235091) (lf 117108257235091)) (lf 101717107974297) (lf 123709622493337) (lf 141304358969569)) (node (node (lf 12684861589) (lf 835684) (lf 12684861589) (lf 12684861589)) (lf 7084401006900703232156) (lf 69825498701915) (lf 3350935)) (node (lf 100617059360931) (lf 55531042021443) (lf 1925227) (lf 10201636888))) (node (node (node (lf 79791760605864921497911300) (lf 138548666662936) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8855234388183685070992) (lf 53331750412361) (lf 1040487)) (node (node (lf 100615985504407) (lf 12885737536) (lf 100615985504407) (lf 100615985504407)) (lf 7084382990303170461848) (lf 1558297154224209946) (lf 3187075)) (node (node (lf 1318945) (lf 138554572243056) (lf 1318945) (lf 1318945)) (lf 140200686117047) (lf 1144037465621381278) (lf 3211601)) (node (lf 6789194545579406164104) (lf 56630151028807) (lf 62129722712165) (lf 1089636))) (node (node (node (lf 9961593105864873607174) (lf 139649252048936) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1387139475112755220) (lf 14698569923) (lf 1153058409375531192)) (node (node (lf 6789122479188201341064) (lf 123159530176596) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 855787295844221082) (lf 53332555816989) (lf 3211535)) (node (lf 1306066984232058915) (lf 11806208975238779568160) (lf 9445746397716005126304) (lf 3490145)) (node (lf 129205167055019) (lf 8560226109437932765320) (lf 1135039063399416012) (lf 12483354682))) (node (node (node (lf 10134659219) (lf 102266795671606) (lf 10134659219) (lf 10134659219)) (lf 855785096552530070) (lf 1777753) (lf 139104060407996)) (node (node (lf 837756402579759250) (lf 17046683734) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115557187765) (lf 121510733455517) (lf 3424553)) (node (lf 55528894341157) (lf 9445602264933327044768) (lf 57731273498697) (lf 3457393)) (node (lf 15906250925) (lf 1679437) (lf 140203907735727) (lf 16912539772))))) (node (node (node (node (node (lf 1204357) (lf 12080783412) (lf 1204357) (lf 1204357)) (lf 1433647) (lf 14027432139) (lf 1080995317913600174)) (node (node (lf 14161207443) (lf 119858981978166) (lf 14161207443) (lf 14161207443)) (lf 35737953558581) (lf 53332287348809) (lf 140203773386943)) (node (node (lf 1946378261) (lf 131956025983066) (lf 1946378261) (lf 1946378261)) (lf 103916399665309) (lf 139103322218653) (lf 3457325)) (node (lf 99517413499043) (lf 13624713411) (lf 62129454227529) (lf 3473785))) (node (node (node (lf 1351813) (lf 102264782405656) (lf 1351813) (lf 1351813)) (lf 62126769446959) (lf 7449862223) (lf 9445818464107210014896)) (node (node (lf 117110136316053) (lf 12483084346) (lf 117110136316053) (lf 117110136316053)) (lf 136901614297257) (lf 136904298930329) (lf 141304224751857)) (node (node (lf 10805829787) (lf 17046683748) (lf 10805829787) (lf 10805829787)) (lf 9298023808193998979228) (lf 52232909938767) (lf 3522881)) (node (lf 57727112241161) (lf 97926090784102505085681668) (lf 130307900334283) (lf 12214902838))) (node (node (node (lf 237585) (lf 105564391079976) (lf 237585) (lf 237585)) (lf 12148170915) (lf 101553310987325458780586000) (lf 712759)) (node (node (lf 819742003734659206) (lf 139650862661696) (lf 819742003734659206) (lf 819742003734659206)) (lf 105016045559987) (lf 121510733373595) (lf 3449251)) (node (lf 53330676293657) (lf 140200551866551) (lf 12986944728738600452128) (lf 3473749)) (node (lf 58827831877675) (lf 113263121064070) (lf 68726792478765) (lf 16107044869))) (node (node (node (lf 1695903) (lf 116560312827956) (lf 1695903) (lf 1695903)) (lf 103916265447573) (lf 1531274456747122708) (lf 208915598639164)) (node (node (lf 1269787) (lf 136353669906516) (lf 1269787) (lf 1269787)) (lf 35738222026805) (lf 68725987057749) (lf 3424537)) (node (lf 11476983971) (lf 106115691389105) (lf 128658095751330) (lf 3424613)) (node (lf 1417261) (lf 58829979623499) (lf 1957999) (lf 704519)))) (node (node (node (node (lf 1335431) (lf 14228267092) (lf 1335431) (lf 1335431)) (lf 11879702695) (lf 14027432133) (lf 13577312605488510992432)) (node (node (lf 1220629) (lf 128655075131446) (lf 1220629) (lf 1220629)) (lf 35737953558553) (lf 53332287332425) (lf 1153061708313116862)) (node (node (lf 10805813403) (lf 15033204832) (lf 10805813403) (lf 10805813403)) (lf 106115557138605) (lf 8265136760400524181660) (lf 3473717)) (node (lf 810742502202318980) (lf 15235342531) (lf 136905372803273) (lf 3391869))) (node (node (node (lf 319495) (lf 10201251864) (lf 319495) (lf 319495)) (lf 97318524526761) (lf 16040730831) (lf 1859795)) (node (node (lf 7822230220957683957892) (lf 139650460008506) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 101716973658265) (lf 1794139) (lf 141303956250849)) (node (node (lf 10671579287) (lf 16912449638) (lf 10671579287) (lf 10671579287)) (lf 35738356244511) (lf 140202833862875) (lf 3424585)) (node (lf 128104447402149) (lf 117111747322053) (lf 129207851638955) (lf 13422362629))) (node (node (node (lf 1417373) (lf 119858042454056) (lf 1417373) (lf 1417373)) (lf 12282388627) (lf 8265082710607389065360) (lf 141303956185273)) (node (node (lf 84628054252200188107194376) (lf 13422592072) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 103916399648923) (lf 999920078253867162) (lf 3383707)) (node (lf 7084274890716363292816) (lf 140200551833759) (lf 141302345490649) (lf 3391835)) (node (lf 102816082665643) (lf 99135754527527676485877768) (lf 139104396091627) (lf 17046683653))) (node (node (node (lf 401425) (lf 12080414772) (lf 401425) (lf 401425)) (lf 846776247694688404) (lf 119311307415701) (lf 141304224653533)) (node (node (lf 10404368998033204142098) (lf 15033172054) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723570860085) (lf 68725718556749) (lf 3408159)) (node (lf 8338730055520019054755) (lf 141300197744801) (lf 1603338648727093284) (lf 3424615)) (node (lf 90673421238059478307651620) (lf 120410416455883) (lf 62129856929839) (lf 835591)))) (node (node (node (node (lf 1597603) (lf 835601) (lf 1597603) (lf 1597603)) (lf 12819226795) (lf 15906480325) (lf 132507192107241)) (node (node (lf 29139004497941) (lf 139650191573046) (lf 29139004497941) (lf 29139004497941)) (lf 35737953443865) (lf 53332287234073) (lf 141304359002337)) (node (node (lf 10805813397) (lf 136354475212896) (lf 10805813397) (lf 10805813397)) (lf 139101174472861) (lf 1826911) (lf 3391803)) (node (lf 96218610196643) (lf 1613893) (lf 136355549880488) (lf 3506557))) (node (node (node (lf 1368199) (lf 10201382936) (lf 1368199) (lf 1368199)) (lf 132504104607919) (lf 16040714439) (lf 1040505)) (node (node (lf 47832447000599) (lf 119859653066816) (lf 47832447000599) (lf 47832447000599)) (lf 136902151184553) (lf 52232909840411) (lf 9482770506746634698944)) (node (node (lf 14966579351) (lf 138554169589866) (lf 14966579351) (lf 14966579351)) (lf 140200686117051) (lf 140202699612367) (lf 3195211)) (node (lf 128105521160357) (lf 954875284611965060) (lf 1062978719843958954) (lf 1089622))) (node (node (node (lf 253969) (lf 128654135607336) (lf 253969) (lf 253969)) (lf 1482805) (lf 14698586323) (lf 140754200363192)) (node (node (lf 119307817394325) (lf 139651399532616) (lf 119307817394325) (lf 119307817394325)) (lf 105015911211163) (lf 1810525) (lf 3195149)) (node (lf 1335331) (lf 1581121) (lf 9445746397716005191888) (lf 3408225)) (node (lf 129205167038635) (lf 128107668906181) (lf 139104127639725) (lf 12080021511))) (node (node (node (lf 1450129) (lf 136351522422836) (lf 1450129) (lf 1450129)) (lf 105015777091735) (lf 972894631594852500) (lf 140754468831420)) (node (node (lf 120407194820755) (lf 16107044950) (lf 120407194820755) (lf 120407194820755)) (lf 68723839311925) (lf 123709890977949) (lf 3326245)) (node (lf 29140078370853) (lf 9445602264933595545776) (lf 13208364209916567142438) (lf 3375473)) (node (lf 15906218155) (lf 129207314768067) (lf 69826438324327) (lf 16107044871)))) (node (node (node (node (lf 303109) (lf 17046683665) (lf 303109) (lf 303109)) (lf 16040583343) (lf 6376005711) (lf 141303419347177)) (node (node (lf 99516339626131) (lf 12482953274) (lf 99516339626131) (lf 99516339626131)) (lf 136901614297269) (lf 136903762026697) (lf 141304358969537)) (node (node (lf 14832345237) (lf 15704342628) (lf 14832345237) (lf 14832345237)) (lf 9298023808194401697964) (lf 53332690034719) (lf 3408193)) (node (lf 783718705347707014) (lf 46734412161093) (lf 1630363545496281162) (lf 11274616837))) (node (node (node (lf 110512261243017) (lf 139648178307096) (lf 110512261243017) (lf 110512261243017)) (lf 8855301943827497320592) (lf 62127843434569) (lf 1040471)) (node (node (lf 100615985488019) (lf 128655746220096) (lf 100615985488019) (lf 100615985488019)) (lf 1531963) (lf 122610379350227) (lf 3195139)) (node (node (lf 35736342749209) (lf 139654083887216) (lf 35736342749209) (lf 35736342749209)) (lf 140200686117039) (lf 1843297) (lf 3342673)) (node (lf 8560118005452542083208) (lf 56630687899719) (lf 68727060930667) (lf 835589))) (node (node (node (lf 1302663) (lf 100067638165556) (lf 1302663) (lf 1302663)) (lf 11363464596172608667668) (lf 14698569875) (lf 1153058409375531192)) (node (node (lf 7969714099905612644488) (lf 14227898452) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 855787295844155546) (lf 51133398294605) (lf 3244303)) (node (lf 11208532131) (lf 11806208975238779502624) (lf 9445746397715736690848) (lf 3514795)) (node (lf 129205167022243) (lf 8560262138234951729288) (lf 1135039063399415980) (lf 12885426183))) (node (node (node (lf 10403094675) (lf 105565330604086) (lf 10403094675) (lf 10403094675)) (lf 828762948696850582) (lf 53332287348821) (lf 2089087)) (node (node (lf 981871590655615122) (lf 123159932829786) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115557187757) (lf 139103053766861) (lf 3457321)) (node (lf 88253503491431971867082756) (lf 9445602263833815416992) (lf 57731273498665) (lf 3482023)) (node (lf 12684992677) (lf 5167996997) (lf 140203773485263) (lf 17046683655))))) (node (node (node (node (node (lf 1335429) (lf 12215001142) (lf 1335429) (lf 1335429)) (lf 3288719403) (lf 13758980293) (lf 1144046262788145326)) (node (node (lf 12013756563) (lf 123157516910646) (lf 12013756563) (lf 12013756563)) (lf 31339772813353) (lf 66526963769431) (lf 140754603065566)) (node (node (lf 4093911069) (lf 136354072559706) (lf 4093911069) (lf 4093911069)) (lf 139100906021045) (lf 139103053717709) (lf 3375413)) (node (lf 99517413531813) (lf 14161584323) (lf 62129454227497) (lf 3187075))) (node (node (node (lf 1613957) (lf 105563317338136) (lf 1613957) (lf 1613957)) (lf 35737416605737) (lf 14027448523) (lf 9445818464107209818288)) (node (node (lf 117110136348821) (lf 128655343566906) (lf 117110136348821) (lf 117110136348821)) (lf 136901614297241) (lf 136903761928345) (lf 141304224751841)) (node (node (lf 10805829783) (lf 15704342630) (lf 10805829783) (lf 10805829783)) (lf 1564735) (lf 69825364451415) (lf 3547567)) (node (lf 89464347826474012186542088) (lf 112713432342723) (lf 131407411962059) (lf 12483338298))) (node (node (node (lf 368657) (lf 109962437656616) (lf 368657) (lf 368657)) (lf 12148170899) (lf 114912858317001) (lf 13798732086665336766518)) (node (node (lf 1253401) (lf 116561655005256) (lf 1253401) (lf 1253401)) (lf 105016045559979) (lf 122610245066907) (lf 3482023)) (node (lf 106113677910169) (lf 140200551866543) (lf 12986944728738332016672) (lf 3490133)) (node (lf 58827831861283) (lf 113263053914246) (lf 68727060930661) (lf 16107217008))) (node (node (node (lf 1695919) (lf 12080300084) (lf 1695919) (lf 1695919)) (lf 846777897163571364) (lf 1531272257522401300) (lf 1711436585126035516)) (node (node (lf 50031738724379) (lf 138552693194836) (lf 50031738724379) (lf 50031738724379)) (lf 68723839311931) (lf 53332555767837) (lf 3490073)) (node (lf 12013854883) (lf 106115691389089) (lf 59930162274341) (lf 3457381)) (node (lf 3288703019) (lf 58829979639883) (lf 62129856929895) (lf 1106006)))) (node (node (node (node (lf 1597575) (lf 704529) (lf 1597575) (lf 1597575)) (lf 12819243183) (lf 14832771277) (lf 13577312605488510795824)) (node (node (lf 29138736029715) (lf 131953610063926) (lf 29138736029715) (lf 29138736029715)) (lf 35737953542185) (lf 66526963769429) (lf 140203706269886)) (node (node (lf 10537361557) (lf 15033221216) (lf 10537361557) (lf 10537361557)) (lf 106115557138589) (lf 9298167940976811344028) (lf 3506485)) (node (lf 1368103) (lf 14161633475) (lf 136905372803241) (lf 3416479))) (node (node (node (lf 581639) (lf 119856968712216) (lf 581639) (lf 581639)) (lf 106114751783085) (lf 14966972619) (lf 1859763)) (node (node (lf 7822230220957885309060) (lf 109964048269376) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 136901614280873) (lf 52233044189259) (lf 141303956250817)) (node (node (lf 12819095707) (lf 17046683750) (lf 12819095707) (lf 12819095707)) (lf 69823350956091) (lf 123710025195679) (lf 3457353)) (node (lf 128104984289447) (lf 918844288368394372) (lf 1071986469458690250) (lf 13422862408))) (node (node (node (lf 1679517) (lf 123156577386536) (lf 1679517) (lf 1679517)) (lf 12550824099) (lf 8855378520966094717072) (lf 141303956054201)) (node (node (lf 101715094462613) (lf 13422608456) (lf 101715094462613) (lf 101715094462613)) (lf 103916399583387) (lf 999920078253801626) (lf 3178761)) (node (lf 8264866511433774596240) (lf 7084410014100092207262) (lf 123710025179297) (lf 3440987)) (node (lf 129204361732267) (lf 99135754527527676485861384) (lf 132507057873101) (lf 17046741118))) (node (node (node (lf 663569) (lf 12080431156) (lf 663569) (lf 663569)) (lf 846777897163456660) (lf 121510330671253) (lf 141304224522429)) (node (node (lf 120407194837147) (lf 819286) (lf 120407194837147) (lf 120407194837147)) (lf 68723570860061) (lf 123709890978005) (lf 3522847)) (node (lf 1351717) (lf 106115557171377) (lf 13134568226422339960868) (lf 3359083)) (node (lf 11879686315) (lf 129207314784459) (lf 69826572574823) (lf 1106022)))) (node (node (node (node (lf 873787397950718084) (lf 1187942) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040452267) (lf 15906611405) (lf 132507192107185)) (node (node (lf 46732801155093) (lf 105565599039546) (lf 46732801155093) (lf 46732801155093)) (lf 106115288719541) (lf 123709622493385) (lf 141304359002305)) (node (node (lf 12684894365) (lf 138553498501216) (lf 12684894365) (lf 12684894365)) (lf 139100905971885) (lf 53332690034775) (lf 3440955)) (node (lf 100616656707747) (lf 46734143692867) (lf 131957033337000) (lf 3539325))) (node (node (node (lf 1630343) (lf 128653061865496) (lf 1630343) (lf 1630343)) (lf 106114751766697) (lf 16040845519) (lf 991335)) (node (node (lf 84023517546408279781031942) (lf 123158187999296) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 136902151184537) (lf 1558297154291458122) (lf 9482770504547611443392)) (node (node (lf 14966841503) (lf 139653681234026) (lf 14966841503) (lf 14966841503)) (lf 106115691372719) (lf 140202699612319) (lf 3342667)) (node (lf 128104447385737) (lf 56629748359235) (lf 1071985919098699946) (lf 15033475168))) (node (node (node (lf 385041) (lf 131952670539816) (lf 385041) (lf 385041)) (lf 1387141674337476644) (lf 14295916739) (lf 140754200232120)) (node (node (lf 119307280490633) (lf 14227783764) (lf 119307280490633) (lf 119307280490633)) (lf 102816351084699) (lf 53332555817045) (lf 3326221)) (node (lf 2617548835) (lf 35737953509409) (lf 8302034753247350751392) (lf 3440993)) (node (lf 102816082649251) (lf 128106595131529) (lf 139104396091597) (lf 12080701492))) (node (node (node (lf 1712273) (lf 138550545711156) (lf 1712273) (lf 1712273)) (lf 101717107859607) (lf 990909030104334484) (lf 140754468700348)) (node (node (lf 120409073901723) (lf 16643981398) (lf 120409073901723) (lf 120409073901723)) (lf 68723839311917) (lf 121510733455565) (lf 3227943)) (node (lf 55528357437477) (lf 9445602264933595545760) (lf 1908841) (lf 3408241)) (node (lf 11879686309) (lf 981897982156300482) (lf 140203907735787) (lf 16107233392)))) (node (node (node (node (lf 565253) (lf 92369177608216) (lf 565253) (lf 565253)) (lf 8781505959783715651750) (lf 5302214727) (lf 132507057856721)) (node (node (lf 117110136283283) (lf 119859250413626) (lf 117110136283283) (lf 117110136283283)) (lf 106115288719529) (lf 119311307448473) (lf 141304358904033)) (node (node (lf 14832607389) (lf 16107044964) (lf 14832607389) (lf 14832607389)) (lf 9298023808194401697948) (lf 53332690001999) (lf 3440961)) (node (lf 819750800968704134) (lf 55530505183301) (lf 1630363545496281130) (lf 11275378728))) (node (node (node (lf 6198790635083801870468) (lf 98967321215016) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8855301943827497287824) (lf 62128917192783) (lf 1040439)) (node (node (lf 711652314142883974) (lf 131954281152576) (lf 711652314142883974) (lf 711652314142883974)) (lf 1414164371881812010) (lf 122610379350219) (lf 3219847)) (node (node (lf 53330676293663) (lf 138555109113976) (lf 53330676293663) (lf 53330676293663)) (lf 140200686117023) (lf 53332689952801) (lf 3375445)) (node (lf 8560118009301034123400) (lf 98530627489893313900199942) (lf 68726792478821) (lf 1089638))) (node (node (node (lf 1433735) (lf 102266661453876) (lf 1433735) (lf 1433735)) (lf 101716973740181) (lf 981901281160872082) (lf 2072701)) (node (node (lf 7969822186296669536392) (lf 14227914836) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 846779546229620890) (lf 68725718605909) (lf 3293455)) (node (lf 11476967587) (lf 11806208975238511067168) (lf 9445746396616225063072) (lf 3539297)) (node (lf 837765199746654370) (lf 8560262142083443769480) (lf 1080994218401956012) (lf 12886007872))) (node (node (node (lf 12013707411) (lf 109963377180726) (lf 12013707411) (lf 12013707411)) (lf 855785096552431766) (lf 48934106603593) (lf 141304358887647)) (node (node (lf 981886983818403986) (lf 14630551642) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115557187741) (lf 139103053766813) (lf 3195179)) (node (lf 88255274378863047984037892) (lf 4765294659) (lf 62129454243913) (lf 3162487)) (node (lf 15906218149) (lf 5436448837) (lf 140203773485231) (lf 17046757502))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x239447b847d1229 0x123c24088ec928b 0x235c24388da8903 0x11d2240c9450902) (w 0x60c1354487814a 0xe241c285ae891f 0x251e3628790928b 0x1b6c02d49498cc2)) (q (w 0x1af43c486da9297 0x198a4a6c00300b6 0x25462e3894f85ea 0x254e1f985350995) (w 0x174e2ea85d300a5 0x12c35c87870da5 0x16d24aac0030bab 0xa4abc56107ea))) (q (q (w 0x1afc36a46b98d72 0x1b5636d86bf8096 0x14a36dc6910d15 0x16c42db82010816) (w 0x256e18585d292b3 0x17524aec4fd00a5 0x1d9a2eac00302f6 0x3e4266495f8d8e)) (q (w 0x258e08f82da92c3 0x25962fc86930d0d 0x259e31882cd0999 0x243a4b4c40b0ce5) (w 0x1a64343496b8bce 0x25be10e806892db 0x1e2c3b7c7990edd 0x25ce2df859c92e3)))) (q (q (q (w 0x16da4bac5bb0b3d 0x10d44b7497783ba 0x72610381c892df 0x195a4b4c40912d1) (w 0x16d24bcc69b094a 0x47c2888409082e 0x25f61d0856c92f7 0x95a4bfc41300a5)) (q (w 0xa7413e498185da 0x1e0439549838482 0x1cc636487308e57 0x1c4a4c2c2a10cad) (w 0xa8432a46cd8d9a 0x1e0437b47138d52 0x261e26c86648def 0x15b44c4c95f0e19))) (q (q (w 0x263615786589317 0x1c3a4c7c78f0e81 0x96c3a389918eba 0x1d9c3be87449327) (w 0x1d1a4cac4670ecf 0xc4c02946c98d92 0x1c463658710932f 0x1ef24ccc4ef0999)) (q (w 0x11544cc499b8c82 0x267619d827e9333 0x267e120829704f5 0x119a4d0c2ab0ca9) (w 0x19924d1c01f0036 0x1e324d2c6c30f1a 0x141c33949a78f1e 0x26ae1f984d29353))))) (q (q (q (q (w 0x199237ec6c70df9 0xa7413d49ad85ce 0x92413d49af8482 0x171c2bc856a9363) (w 0x26d612182da9367 0x1b9a4c6c5911319 0x176402946e78eba 0x1d8e3c78762936f)) (q (w 0x195a384c78f0e11 0x1c2438e49b98556 0x26f614e86569377 0x1b8a4dfc21900d1) (w 0xbb44c349c18e12 0x15b43b186f89387 0x1f143dc822b0356 0x15dc2c6879d0f52))) (q (q (w 0x195c32982a50542 0x1e7600f801d0032 0x1ea6124834505b5 0x1d0a3e2c3331361) (w 0x251c38549b1928e 0x267e19d899e938b 0x15b24dbc5d7136d 0x19924e3c01f003a)) (q (w 0x1e0c37d49c9938a 0x272e18886768df7 0x1d524e6c29d0cb1 0x16c23a0c7410f1e) (w 0x110c2a349cf8c5e 0x274e17682c093a3 0x99a4cdc99b0f65 0x6aa4eac24305f6)))) (q (q (q (w 0xac432b49d78456 0x276e4c4825c93b3 0x25b237cc78f0df1 0xac432a49dd8bee) (w 0x1cbe3be872e93bf 0x25724f0c33b0d15 0x15f4423495d89fe 0x162442949e38af6)) (q (w 0x215a4f1c9e3119e 0x3324f2c8d30b12 0x25724f3c2930072 0xc4e33986750626) (w 0x14c4f4c3150ced 0xc4c2ec85d712ba 0x27964f2891e93d7 0x27b6477857911e1))) (q (q (w 0x162e2c5858510a1 0x162c42385871199 0x104c1d9458b93ca 0x232425188ec93cb) (w 0x14c28285e093df 0xcfc4b745e1882e 0x265a4f8c6870d16 0x14244db4997862a)) (q (w 0x26a24f9c6770cea 0x1aac4f989970bae 0x27d622a84cc9353 0x9de0ae827704d5) (w 0xc7618f804d0639 0xc7e1c284070765 0x96a399c7870e65 0x96e04b81790526)))))) (q (q (q (q (q (w 0x96c4fbc9890ad5 0xf944aa425b82f2 0x12dc07380eb07d2 0xfa60e281c70972) (w 0x15a44fcc76708c5 0x25243b249fb8742 0x25c12c49498ad2 0x27fe17a866493fb)) (q (w 0x1ae2500c5bf0cc1 0x26542b446b98d76 0x15a2501c0970d77 0x25c2324a058742) (w 0x1b4e369804a940f 0x119a408c6411021 0x25412c4a09812e 0x1b5636a805a9417))) (q (q (w 0x205a35ec7890d79 0x1a4433948119022 0x28362df8662902f 0x17062e083a30ad1) (w 0x184a507c4e708c9 0x110c3054a118886 0xa7412082669427 0x251e4a38764942b)) (q (w 0x19a250bc5690cd2 0x286627284651362 0x19ca365c6cb0e49 0x1a4c33a47258d26) (w 0x28761fc84d29437 0x19da4e8c14513a1 0xabc32a4a1f89e6 0x288e152827c9443)))) (q (q (q (w 0x18ca512c45d01f5 0x145c2a04a2782c6 0x28ae1d084629453 0x150a516c22b0c19) (w 0x8ac0d44a2f828a 0x4400985648353 0x95c4c4897c9463 0x1e0c3b64a3382f2)) (q (w 0x28d622185408edb 0x16e42b44a37891a 0x28ee0bc856a9473 0x1a2251eca310c65) (w 0xc9c3068a3f8bca 0x16e43bd8a109483 0xc9c34446c78d8e 0x29164d387549487))) (q (q (w 0x1982523c5430cca 0x1992361c6c30f1a 0xa841bd4a4985da 0x1be637c878c9497) (w 0x15aa3c6c16f0ad5 0x1c2c12c4a4d8b76 0x1b16362808d149f 0x1d6a528c5bd0cc1)) (q (w 0x1a5c4f0475b8eba 0x2956328837a94a7 0x117a36ec6dd00b5 0x96222fc011002a) (w 0x1dea3a3c7471322 0x121451a49918efa 0xfa61f4859e946b 0x18ca52bc9910e41))))) (q (q (q (q (w 0x20416d4a5984a6 0x29762e38a0494b7 0xb8252fc08701f5 0x1e0c3964a618b5a) (w 0x298e12086328e5b 0x293e3c88783149d 0x195a532c1630ac9 0x1e0c3724a678d3a)) (q (w 0x1d963c187648dcb 0x15a2534c2490c65 0x1b0c3bb4a6b8ece 0x1e0c3a146c38c16) (w 0x29b64d884628e87 0x171c1d08a6f8cc2 0x29ce2bc856894e3 0x1a1a309c22b0c25))) (q (q (w 0xd141404a758d22 0x118c3b3856c94ef 0x8c013847694f3 0x29f632088ee94f7) (w 0x29fe011811b136d 0x95a540c38507f1 0x1e1c36c4a839312 0x2a1608884d08db3)) (q (w 0x2202543c64111bd 0x1fe40344a898c86 0x5e45418a3a9517 0x2a3632188829507) (w 0x246c547c6431111 0x2a4e2468a2a9523 0x1a22544ca8911bd 0x26fa54ac5fb068e)))) (q (q (q (w 0x190c42e49bf806a 0x163c5104a9790de 0x229c17388bc9533 0x99c08d80aa9537) (w 0x11f42314a9d84d6 0x15fc2de860a953f 0x194a550c4430bce 0x14418d4aa38d32)) (q (w 0x14140294aa5809e 0x141c02945058a06 0x85c0f04aa78a12 0x4444b480529553) (w 0x27d4555c4cb0402 0x2ab622a84f90cee 0x2abe027804d0bbd 0x24bc558c63d11e1))) (q (q (w 0x220c31e88949567 0x18fc32288fa956b 0x161c5164ab5956a 0x2260448a3c956f) (w 0x176e2ed80510bb9 0xb8416c811112b1 0x28f64d387768bbb 0x2aee3068ab98cc6)) (q (w 0x1a255ec63711bd 0x1a243458437026a 0x2b0631d88e8957f 0x235a55fc69d157d) (w 0x6bc1bd4ac38c82 0x66455f8ac0958b 0x9e446f8abd11ca 0x203414f87c50492))))))) (q (q (q (q (q (q (w 0x171c55d429f8fc6 0x2af631d88de901b 0x2afe092810d029d 0x238252dc25114b5) (w 0x77416c4ac18b7a 0x18fe31f88e8958f 0x1982564c1f105b1 0x59416c4acb89b2)) (q (w 0x129c32d416782ce 0xc0433a4acd8b22 0x273e4e782d8959f 0xa568c4d914a1) (w 0x2ae430546bd8d7a 0xa7e14f8a889573 0x1dee3bd877d0eb1 0x198a569c4d911b1))) (q (q (w 0x7d40f04ad58b7a 0x1b6636c805a95af 0x173e2e785d100a5 0x1dc256cc10d06ed) (w 0x1e0c38547718f1e 0xf601e80e28e17 0x10e23b9c77d0ee5 0x10b4315478387e6)) (q (w 0x10ac31446258c4a 0xfcc2d74629886e 0x220419a863e95b7 0x16d214fc29f0666) (w 0x144192463f87e6 0x514148835a95bb 0x7be0f7823c95bf 0x2b860c1818703c1)))) (q (q (q (w 0x2a0218fc027063d 0x1cc55f4a81880e 0x62e012818a957f 0xed20c4c0250311) (w 0x9c1d743b5804e 0xece01383b2875f 0x6820cec0350339 0x1cc0a841a1806a)) (q (w 0x96012818c82a3 0x2ba0c6c0750479 0xcc06240af8046 0x67e01a819e818b) (w 0x30a060c0330181 0xcc05f40c38066 0x8f601b896e817f 0x7220a7c073029d))) (q (q (w 0xc402041c983ce 0x54e03981528083 0x53201fc031007d 0x1d411f407380e6) (w 0x79e03a8238829b 0x2b211cc0750475 0x8c05540ad8046 0x8e01180a88157)) (q (w 0x1142054c077089d 0x1dc226423b80ee 0x1de03b8452847f 0xec2021c0310085) (w 0xdc1e243b1804e 0xf0e01b83c2878b 0x27921e3c037078d 0x1d40f74027804e))))) (q (q (q (q (w 0x7be15589d480eb 0xea226c6a9159d 0x1bc22240198032 0xe9600f83a48077) (w 0x64a017c02f077d 0xac05b402d805a 0x2de00e817e8057 0x28ea0bec01d02f9)) (q (w 0xae4566417f8afa 0x9de12582768327 0x27c21dfc6ab13d5 0x15fc52e4445806e) (w 0x2260438088889f 0x28ca228c57b13f5 0x158c4bb44538b12 0xe36080028d57))) (q (q (w 0x16a025c6d70095 0x1bac085405b8dbe 0x1b0637681228217 0x56a091c6ef0245) (w 0x1c140f6415b8de2 0x191e3bf864683db 0x42a0f6c77d03d9 0x1c9c38c410b8eba)) (q (w 0x48e39381228daf 0x56a36fc7990e95 0x1e3c38a415b8f32 0x1bb63c7874c8dd7) (w 0x1bfa323c7870c8d 0x1e2439a46ef8f12 0x1b863c086e08de3 0xa379c7810de5)))) (q (q (q (w 0x1d4402d40038f02 0x1bd638d86f480b7 0x5a025c71b0095 0x18400b40338066) (w 0xc6018801680c3 0x5a01ac035002d 0x17400b4037806e 0x17e02f801680bb)) (q (w 0x5a37fc7db002d 0x1fac00b47058fa6 0x1c663f780168e2b 0x5a38dc7d1002d) (w 0x1f8400b47278fae 0x1d2e3f980168e6b 0x5a3a6c7ff002d 0x1fa400b47518ff2))) (q (q (w 0x1df63fd80168ebb 0x5a3bfc7d9002d 0x1f8c00b47818fbe 0x1e263f380168f0f) (w 0x1a200bc7f7002d 0x34034400b8016 0x3e0078068801b 0x6603580290031)) (q (w 0xfa014c0210081 0x84021403f8042 0x10e10580748083 0x1bfa010c0210061) (w 0x1e7c38240318f4e 0x1ae3dd871480d3 0x1c6a03ac7bf0e31 0x1e8c39346ff8f36)))))) (q (q (q (q (q (w 0x1c563d787348e0b 0x1d3238cc7c30e95 0x1f243a8471b8f9e 0x1cd63db875c8e4f) (w 0x1dfa3a5c7cb0ef9 0x1eac3c0474d8f4a 0x1d763d887868ea3 0x5a3bec7b50f11)) (q (w 0x11f450c40178f8e 0x1e062be8a828eff 0xd823c3c1770ad5 0x16da3c4c145052a) (w 0xe4a3c7c5af03ea 0xa2c1ac479987ea 0x5e412b479b8652 0xebc238479f851e))) (q (q (w 0x11541fa83ef097e 0x9a40fe81888f47 0x1e9e04f87a584d6 0x12fc27d878f00a5) (w 0x1ebe0bc89808f57 0x1ec62d7878f0bc5 0x9fa3dbc04f01f5 0x1eee1298033006a)) (q (w 0x1ebc3dfc9c50cc5 0x21b23e1c2ed0b8e 0x1f1e52486610b8e 0x1e9e00882470f4d) (w 0x1f261c283ab0f61 0x1eae40884f70f55 0x1f2e12384590c65 0x1f3e23a811d08e1)))) (q (q (q (w 0x1f463e7851108e1 0x1f4e44487af10b9 0x1f5e48684d911fd 0x1f662de85c71239) (w 0x1f6e14a828b1045 0x1f6c420828d103d 0x10603880408fb7 0x9a413782450311)) (q (w 0x18cc0b1826680e3 0x25ac48847df848a 0x1f8e09a80c48fc3 0x18ca3f3c135017d) (w 0x14ea3f4c4570ac2 0x18ca3f5c06100ba 0x181a3f7c563048a 0x16fc48f47f380c6))) (q (q (w 0x15a23ecc7d91262 0x15a449247f78b7e 0x1fee09880fa8ff3 0x24923ffc5e70b39) (w 0x1fe63fc89370b7e 0x25ae48884d91205 0x20a2219c433078d 0x25be41c88351542)) (q (w 0x10bc2db878f03bd 0x86c0b6478f80ce 0x4ac0a74977842e 0x29c187826893ab) (w 0x23c42f3859e93cb 0x1b524f5c8f311ea 0x17724f8c441087e 0x136448345dd83ba))))) (q (q (q (q (w 0x73c2d94907922a 0x23ec28b890a922b 0x1484475490b9232 0x149c476451b8a36) (w 0x146e485851b11fa 0x219a293c2e50f3d 0x6723cfc8690a2e 0xc542e948698496)) (q (w 0x1952485c6730cee 0x18f447749fb854e 0x2af44744a19924a 0x297631e88669467) (w 0xfa636f876f07d1 0x23fa541c2b70cad 0x2af648688ef0a2e 0x141c2e989970ce9))) (q (q (w 0x2a0a485c90b0a12 0x3ac4aa4a838942 0x2b3e1538656959b 0xa8445f4ae38942) (w 0x197615b865c95cb 0x2b9e23e8485118d 0x2b9c46d847f1195 0x2b9e08f850c9197)) (q (w 0x2342574c74108c5 0x21fa575c9310886 0x223a576c8af0542 0x2b96576844315ca) (w 0x95a577c22b0f11 0x8ac1ac4af182ea 0x2bd62c6893c95e7 0x2bde40a87ed0da9)))) (q (q (q (w 0x150257cc491140d 0x25f257dc443092a 0x264c57c497d8b12 0x138c35f4993812e) (w 0xe1454244e389ce 0x127420a83af00a6 0x13e453d847308ee 0x1fea542c20108aa)) (q (w 0x25a42688afd80fa 0x2ab4542811b00a6 0x19cc100845514f6 0x2a0253dc4f90cee) (w 0x174c33a4a85885e 0x19cc55584cc955b 0x2bf423b4aab8cee 0x265c4b4841509a2))) (q (q (w 0x11043054afd862a 0xe41e745c98b92 0x3c0058034879f 0xb9409f835a95ff) (w 0x158c0e985b09603 0x2b7c4dd82589607 0x13fc4f44b05812e 0x2c1e3a3846493d3)) (q (w 0xc4a584c2e51609 0x2be2585c9e90ba6 0x51441044e389c6 0x115457e8aaa961b) (w 0x2bf627c86730cee 0x151a587c4a11059 0x251c3314b118876 0x1e543ad85429627)))))))) (q (q (q (q (q (q (q (w 0x2c5e0068726962b 0x15b258cc00d00d1 0x1394569457d8afa 0x3c006870495a7) (w 0xd6a402c8050016 0x8fa58dc2e7028a 0xee41e64405880a 0xbac505443b8876)) (q (w 0x43c03e802285d7 0x2c760cd82789417 0x12e258fc13109a1 0x158c3194b2181ce) (w 0x2b7a592c24b1647 0x136c5904adf85ca 0x117412686329643 0x2c7e58f84ca964f))) (q (q (w 0x2ca61c183d1075d 0x1d4a595c7fb09a1 0x92c3a84b2d8dbe 0x2f413d4b2f849a) (w 0x2c261488b089663 0x15024f8c06f13e1 0x1364599ca49148a 0x2cde2bb8658966b)) (q (w 0x24324e2c9c51491 0x13e42394b398b8e 0xef41e54b3b88aa 0x2cf658a8a48877b) (w 0x1afa59fca0b08ed 0x101c1d747878f0e 0xd7a5a1c3851683 0x2c725a2c295028a)))) (q (q (q (w 0xb945794b1d8496 0x2d1e2dd856895e7 0x3ac07384dd12a9 0x1cf225dc4bb096e) (w 0x15aa025c03b0096 0x1b430844dd8eca 0x5e4526406d80de 0x293617182568e7b)) (q (w 0xc6a39ec5870e79 0xf4c0544b498402 0x1564215840d0ca6 0x1a9c28084790abe) (w 0x27f614889fc8857 0x292436bc6d70f2d 0x1e2c36f84b69697 0x2d3e2e38920969b))) (q (q (w 0x72a5a8c6b11309 0x15f20e5c15903d2 0x3c019457d9312 0x1c2c12b4b53801a) (w 0x9625aac2f50522 0x137c583408f811e 0xa7413c4b5785da 0x2d6e1a680be96b3)) (q (w 0x1cd22eac1730ba9 0x204e409800d0016 0xb621d2c3fd0749 0x46c2154b5d868a) (w 0x4ac039442b822e 0x10442aa855f06e2 0x19dc100842b00a6 0x12a1b8c5010ce6))))) (q (q (q (q (w 0x198417c82f70802 0x1e1c39d404b8cc6 0x1d8c3bb442b8076 0x13722afcab70a03) (w 0x85456b478782f2 0xb8256bc9b505be 0x281a5afc2db03e6 0xe0c1e34b618906)) (q (w 0x25c3a384668707 0x135c57c4b638906 0xc2c20a805296cb 0x13e433b86730612) (w 0xc644bf4b6794f6 0x25fe33a8673062e 0x2da618b831900a5 0x10a61c58429078d))) (q (q (w 0x9a25b5c58d07c1 0x2dbe1588b6d814a 0x1a2a095c12b02a1 0x54c039854f0252) (w 0x2dce21784d096e3 0x544092812b0999 0x164432c4b758c62 0x2de6320807496ef)) (q (w 0x160048007000a 0x1ed2003c5c7002d 0x1a743454005800a 0x1d042a14009866a) (w 0x11f43dac145140e 0x37c093815096f7 0x1c7c1ac4b7d81c6 0x5e42c3822b09ba)))) (q (q (q (w 0x2e061d086ba96ff 0x1e6a5c1c63b00e9 0x1efc12c479b8456 0x156c325855684b3) (w 0x2e1615c86568f7f 0x26e25c3c64300e9 0x14c44b24b898d62 0x1c9c31b80749717)) (q (w 0x2e3628b8a348e4f 0x118a5c7c52d0d15 0x1a1a200c3ff0802 0x41c1ac4b918d2a) (w 0xcb4580410786be 0x2e4e10882389603 0x1a225cac3670ab1 0xe041f54b978d3a))) (q (q (w 0xe845b144218842 0x2e6e22a84769733 0x19aa4bec17912f9 0x1d1c5034b9d8b8e) (w 0x2c423a3c0970906 0x1244583451f8a3e 0x281e17a809709ca 0xb82588c1270189)) (q (w 0x16c25cfc1db068e 0x76c1704ba18426 0x2bc61788af09747 0x11925d2c4430c21) (w 0x137c3324ba789be 0x1a8419d86889753 0x2eae4d3871c8d43 0x2aea5d6c3590cc6)))))) (q (q (q (q (q (w 0x6725d7c22b05ea 0x8640ce4bb18436 0x1a3c30c868a9767 0x17f429a868e8c33) (w 0x132c21b85ae976b 0x2ee62728462976f 0x195a5ddc6930d15 0x195a5dec4990d36)) (q (w 0x5140644bbf8952 0xe661cc856c9783 0xdea5d0c21b1741 0x2e840ce4bc3841a) (w 0x2f1610d86889743 0x2daa5e3c2e50f01 0xcb4091444b8896 0x5ec12e412381d2))) (q (q (w 0x26544be425d85e2 0x4b405f497d8742 0x2dae3498688932b 0x25f24c0c9c51301) (w 0x128c329497d812e 0x3225e4c58d138b 0xe6c2ea40b5816a 0xbd433540c98746)) (q (w 0x2f2e34a86728bab 0x9a413682af0311 0x2f3e5c3874c979b 0x53a5e8c11301f9) (w 0x4541bc4bd38232 0xc4408c867697ab 0x2de65bc877c97af 0x6325ecc11101f5)))) (q (q (q (w 0x127c06e4bdb83f2 0x2f7e20a83ae97bb 0x2f8608f811305b9 0x33427186d10031) (w 0x97604b814504ba 0x174a271c00512b5 0x144ac45d3800a 0x14e00280528da3)) (q (w 0xefa4acc00512b9 0x144cb43bf800a 0x257600289a892b7 0x17824cbc005136d) (w 0x144f945e1800a 0x26de0028a9c9353 0x14122e7c0050b9d 0x145534505800a))) (q (q (w 0xde002803693e7 0x18201ac0050069 0x143dd4061800a 0xce00280328f77) (w 0x1eaa02ec00500b9 0x143f547ab800a 0x17e002805e8fd7 0x2bf22eec0050bb9)) (q (w 0x1457f4a9d800a 0xc4e0028312954f 0x2aaa57ec0051615 0x141b84aab800a) (w 0x242e002890a86e3 0x2d4a556c0051559 0x145b44aff800a 0x2d4e0028b669617))))) (q (q (q (q (w 0x1b52002c00512fd 0x190c478497f8452 0xa025b4c64516cf 0x21c25f1c68b0fce) (w 0x19044334be58bce 0x2fa608d802297cf 0xf861f0842907b9 0x9e413e8133017d)) (q (w 0x139c2a144298c62 0x2c37f4beb8286 0x2006400800d001e 0x11925f6c0850fcd) (w 0x11f404c8beb0e82 0x11545b989f48e83 0x7c00e856e96e7 0x2c007874c97df))) (q (q (w 0x1a2a403c807001a 0xc6433b4bf1867e 0xc2c4cb4bf38ba6 0x14a5fac6770ce6) (w 0x28125fbc417023e 0x9443a64a058b76 0x8040294bf9849e 0xc0c182805297f7)) (q (w 0x2ff61218267060b 0x9ac133811b17f5 0x2ffe0ee85b497f7 0x300613e8bb304f5) (w 0x16725a0c9451681 0xa9432a4c038b76 0x149a603c58f180b 0x27de2c4817913ee)))) (q (q (q (w 0x312604c0a508e5 0x38607180e100f6 0x20e04280830c65 0x1e025efc38917bd) (w 0xe241d74c0b850e 0x13942468450981b 0x182c2808568981f 0x2942608c4430742)) (q (w 0x2a842728777134e 0x305607c84d09827 0xeca502c5851409 0x16f45374c178712) (w 0x25262e3894894df 0xb7a60cc5bf0ad5 0x6c413d4c1b81f2 0xe341e34c1d8502))) (q (q (w 0x9ac03d89b6871b 0xd5e1ab8a10878f 0x1aea60fc29316c5 0xd82610c3a10b0a) (w 0x29041ac4c238456 0x29061fa84ca86b3 0x309620e84250c15 0x275a613c2e70cc5)) (q (w 0x25824ebc039052a 0x21a413f496188ba 0x8a4306486984f6 0x8944bf45cb8b96) (w 0x30a6153865892ff 0xe76276839d08c5 0x19ca276c6070b61 0x5740c44c2b8b9a))))))) (q (q (q (q (q (q (w 0x30be1208b58985b 0x2842503c291140d 0x26440d583cf0ace 0x1d5c3ac86fb0e5a) (w 0x51411584430a8e 0xf3e2c48039052a 0x30c654189b90045 0x25220abc1570ad5)) (q (w 0x26da619c3a109ca 0x171c3304c3582ba 0x30e634b89ca986f 0x1a2261ac0111869) (w 0xcc41ad4c3b866a 0x30f60cb82788663 0x62261fc3070cf5 0x129c2cb4c4182be))) (q (q (w 0x311634e8a829887 0x198a32ec6af0cb9 0xab41354c4785da 0x1e6a625c0a51893) (w 0xbb412c479b85ce 0xf1c0088c0084b3 0x9e2626c241136e 0xfda627c249068a)) (q (w 0xa540d5438f871e 0xa1412b41ab8072 0x2a7a629c2f518a3 0xcec13c4c5589ca) (w 0xc0433b4c57852e 0x250c31e88f898b3 0x2a9e0068aa698b7 0x2fa4dfc811137d)))) (q (q (q (w 0xb6c140812d14b6 0x2044ca4a5b868a 0x18e4320892a932b 0x2c007875098bb) (w 0x1f0a62fc811001a 0xa3c2294c61851e 0x2c007807498c7 0x2d72632c811001a)) (q (w 0xe041d24b5d8492 0x2ffe2b18bfe874b 0x10ea3c7c4370f1d 0xa3c578443b890a) (w 0x147e242851e95e3 0x2bda5e3c28f178d 0xe243e44af78f7a 0x7600e80c88f93))) (q (q (w 0x2dfa064c5851865 0x16146084b7f851e 0x1be037842a9823 0x10ae285804f0a1d) (w 0x142e30080670c05 0x143e41a8a071175 0x2a9a300cad30cc1 0x281c41646039022)) (q (w 0x30ce10d8602954f 0xbd42e3828f0f01 0x23bc45988f51096 0x31a60b789b298cf) (w 0x34007800b0e95 0x8743024c6b9022 0x31be2ff868898db 0x31ba638c5fd0d0d))))) (q (q (q (q (w 0x26ec5794c738696 0x4d461949bb8a4e 0xb840b2819c95e7 0x46c1924c75854a) (w 0x25c1488bc098ef 0x31e60cc82789783 0x144a3dac4910f69 0x134c26581130826)) (q (w 0x75c16c4c7b863e 0x236c26f88fc98fb 0x2f9443748fd95a6 0x143c4874ad390e6) (w 0x2f9646f850f90de 0x31fe408800b15fd 0x32062bd857911a5 0x320e14683291635))) (q (q (w 0x962642c08101f5 0x171c4514c87812e 0x1342894c899152 0x132c08980fa9917) (w 0x4cc1a74c8d89a6 0x1f4e3e98840991f 0x210645181791085 0x3246452864310f5)) (q (w 0xfe2514c47d1451 0x11fc2284c938812 0xbbc29f810a992b 0xfac07580911642) (w 0x1bbc37886bd0392 0x10fc10389f11296 0x18341cd815903d2 0x25242e0856b0c16)))) (q (q (q (w 0x1e443b287950b7e 0x25cc3c586df1322 0x28043c9877312ea 0x2ba451b409189ca) (w 0x21ba085c3a1091a 0x2a42aa41c997ce 0x81e23f8a7083d3 0x2012177c5f90d0d)) (q (w 0x32122e0c34d0696 0x4c05f46bd825a 0x20445f986728ddf 0x13fc5858aac8de3) (w 0x77a4a5c81109fa 0x16bc2d98563042a 0x2c007803092e7 0x77a5f9c811001a))) (q (q (w 0x77e2da85af042e 0x1af2642c4f709a1 0x28f430546bd8226 0x325e31c88f0947b) (w 0x2c66408800f1631 0x326609f85231629 0x9ba64dc4e51401 0xc8264ec20103fe)) (q (w 0x32860fe8c9f823e 0x2a2182c8110609 0x2a62ac855d081e 0x15663448c330501) (w 0x204429a85371515 0x20440078b169517 0x19d40ff826c962f 0x23a651c8111616)))))) (q (q (q (q (q (w 0x18c4239408f8522 0x29408b811916da 0x13ec27b8052994b 0x4bc5e84ca79022) (w 0x138a5e8c2df05b2 0x20442e944e39022 0x1b4640886d08ba7 0x8f2029c81100a5)) (q (w 0x2044014423d9022 0xfe408803e8053 0xefa4acc81112b1 0x20444ad43bf9022) (w 0x1116408844492b7 0x265a4aec81112b9 0x20442f049979022 0x26a640889a88bc3))) (q (q (w 0x173a53fc81114fd 0x204428245cf9022 0x27ce40889f28a0b 0x2a007c811001d) (w 0x2044006400b9022 0x177640885dc801b 0xc4a54ec8111539 0x204457e43139022)) (q (w 0x29ee4088a7a95fb 0xdc2555c8111555 0x204448543719022 0x2ab64088aac9217) (w 0x2c2a57fc81115fd 0x20445a94b0b9022 0x16408800496a7 0x2ff25fac81117e9)))) (q (q (q (w 0x20445fd4bfd9022 0x20464088bf697f7 0xc245fbc1d105b1 0x32a607e8053025e) (w 0x23c2655c33304f1 0x1b52656c8f50bce 0xc2402943e587ca 0xbf402946d58616)) (q (w 0x7d433a42fd85fe 0x7660ec800c85ff 0x2c2a657c03f07b1 0x19dc33985d78bae) (w 0x32ce1158b449963 0x261a65ac5bb11e5 0x1aa44854987934e 0x78e0f981e29217))) (q (q (w 0x1ebe39e89890f5d 0x135c1d08ae91451 0x19cc2838b0a9453 0x1ea44524ae98cea) (w 0x2a8a65bc2e305ca 0x2ba265cc49d0b1a 0xd22ebc9a90bae 0x2fea65dc429032e)) (q (w 0x196265ec2990482 0x32fe2c8849d054a 0x330615382a5007d 0x310e4ef8c4313b1) (w 0x330e22d845d00e9 0x132c07883ef00a5 0xc3402943ef899a 0x1874101430d861e))))) (q (q (q (q (w 0x176c101430f8c42 0x3f41f9830f029a 0xc3e033806500a6 0x19c413480a1132d) (w 0x1a242fc8c7e8c3b 0x4640294621952a 0xad41ba8377046e 0x8e42e681e0998b)) (q (w 0x2f8416d820b049e 0x105c0fd80530226 0x94427980fc998f 0xb7416c8abf024a) (w 0x46415b805303ea 0x1aa4663837906ea 0x29f448d4cc7882e 0x332e1a2868e9993))) (q (q (w 0x325a666c1f70471 0x269c56546378c6e 0x2ac0268188992f 0xa6463c4ccf936e) (w 0x7dc0c64cd18482 0x1c720dec1bf037a 0x7de1738b1b130e 0x6636c86cf0031)) (q (w 0x1df2015c0790055 0x1b3e007800b001a 0x9f24c3c22b1575 0x90414b833718fe) (w 0x3219cc339137e 0x26fe21b8137043a 0x334e005800f0e35 0x26fc09b8437043a)))) (q (q (q (w 0xe5e1cb84ba937f 0x25c44b8b571185 0x11dc06884708977 0x11d43e7802296af) (w 0xd2c1a6800e8f9f 0x335e01481ba99ab 0x246a5b5c5fb16d5 0x92c02e4cd98f86)) (q (w 0x337636b82c099b7 0x157a66fc4df13fd 0x2eba670c73d0b76 0x39c5664ce38b7a) (w 0x33960c3826e959b 0x1342673c62f04d5 0x33a622a8b731502 0x24dc1ef85bb15e9))) (q (q (w 0xc7c1d985af081a 0x19d257ac5b9124a 0x334a675c3170bb2 0x116c5204cd3801a) (w 0x5e414781a69483 0x13c0288322834f 0x24b426f89008647 0x4b404080c499db)) (q (w 0x4cc09682e0818b 0x33c622a83b299df 0x16443198163061d 0xb24078867b0d66) (w 0x4467884cd05aa 0xc3e1f6824f002a 0x230417a85e71019 0x24cc4908939127e))))))))) (q (q (q (q (q (q (q (q (w 0x21d631b88751256 0xec420683d10871 0x230626584550766 0xb5413381b102d9) (w 0xc7c63d84cf0c5a 0x80a495c183049e 0x3c45fe80530372 0x24ac5b983ad05aa)) (q (w 0x191447b492b8306 0x22da448c6371122 0x1984458893389ca 0xd144484cf1929e) (w 0x222c550888699e7 0x33d643f888f111a 0x33de26782c90cf5 0x33dc1f686d50cf5))) (q (q (w 0x220c320888a99ef 0x13945374cf996d2 0x23b446b88f511e6 0x32cc365876a99f7) (w 0x235c248882c99fb 0x120c4184cff91da 0x122446d4d0188fa 0x33fe67f8d011056)) (q (w 0x2392680c34519f1 0x24fa472c8e90c6a 0x23d231ac9430c6a 0x2aa49fc93d0c7a) (w 0x340e133826d055a 0x18ec4a04d058022 0x257c3c2850f0c92 0x18e447746498ad2)))) (q (q (q (w 0xa0c15186491242 0x636199818d0376 0x2ad231cc4e51219 0x18ca324c7d9031a) (w 0x19c682864902d2 0x289c4728481049e 0x18d42ca824f0aee 0x1adc19988908c93)) (q (w 0x14ac16486490cf2 0x19265ff84cb09a2 0x22da33cc63d1279 0x182c03684e50096) (w 0x1e4c3bb84631346 0x1da44af87630d92 0x12c1998ab48097 0x1e1631e87f88097))) (q (q (w 0x1e14025863d11d1 0x12043ec8cfb0cf2 0xdb4359404b98b6 0x179402585550aae) (w 0x106c2bb8cf71182 0xf541e48bff081a 0xc7c00a83b10766 0x5b2025c3951a02)) (q (w 0xbec0c18353032e 0xb1c127806700ca 0x340c0c642c7864a 0x65c16382df02be) (w 0x1f642ca8ab50666 0x93c03380110aee 0x63631a848111ca 0x19ec33983010d6d))))) (q (q (q (q (w 0x12c263852b031a 0x2ffc1eb86490c5a 0xc7c1d8804f00a2 0x340400a83950766) (w 0x8dc5fe88748097 0x60410182210372 0xeb402985770b2a 0x3c416a8bff0b26)) (q (w 0x12c5b982c90cf6 0x88411b8874831b 0x165449581810406 0x14c1f9867b0aee) (w 0x541f683af01e2 0xb54164818d0992 0xc3a0dcc04b16e6 0x6e42aa855706da))) (q (q (w 0x132421383af07aa 0x12c5b9818d07da 0x10e2025cd01002a 0x2aca0c6cbff0a16) (w 0xb1e67d81b98c82 0xc3e19986b5159d 0x7bc15b80ad01bd 0x19418783530fc6)) (q (w 0x16ec501442780ce 0x24d449188e71076 0x9b416388771276 0x19ec21380ab19fe) (w 0xb24513824f0022 0x14ac5ff824f09a2 0x33fc1878ab4884f 0x2312163c65f058e)))) (q (q (q (w 0x249457a887916fe 0xc3e1d8893d10b6 0xc3c21cc63b1565 0x113461f867b05c6) (w 0x109c31682c718b6 0x1644285818d0a56 0x2ffc1ea83d707a2 0xc7c1d8804f081a)) (q (w 0xc9c1ca85770766 0x6360258d01002a 0x24ba0cfc19f02d9 0x25bc41b42c78c82) (w 0x109e3208928861f 0x1904496448191ea 0xb1c47d450b91f2 0x7bc0708022858f))) (q (q (w 0x5341b2836b0666 0x7be03380650406 0x24f447a85211225 0x24b4321889286d7) (w 0x7be51381ee8aaf 0xf541eb859108e6 0x132c1f683af00a6 0x3c416a80150022)) (q (w 0x63422a8b730592 0x2a822cac24f0096 0x24dc49787f90a02 0x24fc21c891911aa) (w 0x14a31ac5770a16 0x16441d6847303de 0x2ffc31a83d507ae 0xe542ca842f0a56)))))) (q (q (q (q (q (w 0x3c416a8d010022 0x11545b982c90cf6 0x12e127804b031a 0x63621c86371281) (w 0x17e446041ef8a6a 0x33cc0c645958a6a 0x192621c88fa8c6b 0x5e442a41b98372)) (q (w 0x19e62b687f710e2 0xebc20385950371 0x12c00a86350b1a 0x165629a84ce8097) (w 0x6e231ac63911b9 0xc7c02780fb0b2a 0x19400a80110766 0xa5c13346398096))) (q (q (w 0x282441c4297861a 0x20e2359c8e310e6 0x22fc43989131612 0x317447b46b59152) (w 0x2b7c41a46b78c6e 0x243c45288bb10de 0x1f8e00a83ae8f0b 0x1f8c3fcc3d508e5)) (q (w 0x2dcc1f680fb021e 0x19400885350996 0x12e31c84550096 0x6e231cc10f01f5) (w 0xd2c006404b8096 0x4bc26747e3869a 0x1f8c67c483b826e 0x16c2025c04b0372)))) (q (q (q (w 0x6e243ac21d042a 0x16ec49d4893868e 0xd2400648c1926a 0x1fe41d748e5868e) (w 0x248a490c04f11ef 0x22e2460c7d91182 0x4bc4fa492b8456 0x191447a493f826e)) (q (w 0x190447c4941911e 0x22e417a886c92df 0x13c02883209407 0x289e033853a9413) (w 0x24ea57ac7d90cc5 0x2d1e4918935168e 0x2dfe22d845d00bd 0x6e462ec34b19f1))) (q (q (w 0x18e603e863899ef 0xeca67dc6830ce5 0x1ede007800b0f6e 0x11f427289f90fed) (w 0x1df4409871900d6 0x2c635852d0eba 0x16562ca84cf001e 0x1c6622d845d00c1)) (q (w 0x16524fcc5350996 0xc7c4fc83950f6e 0xc7c41d85770372 0x1edc67d84ce8b2b) (w 0x33ee18f883b13f2 0xd440c686a90ce5 0x12c67b859519f6 0x224c2cac31f1076))))) (q (q (q (q (w 0x340e32286ce99f7 0x341e4fc8d05900e 0x342618f883b068a 0x1c6a58bc637162d) (w 0x12344764b839706 0x12c68481b8891b 0x1faa2caccfb0b2a 0x23da67dc4d101f2)) (q (w 0x11542658407070a 0x1654674812f0c72 0xf4c206823e91ef 0x227432088a49a13) (w 0x257c3c98c271a17 0x22ea3ecc7d90ad2 0x1f64686c8b30c82 0x189c3ecc50b1992))) (q (q (w 0xe542bb820f067a 0x2c49080fa9a1f 0x14b46848d0f001e 0x23dc29a86850d06) (w 0x1154674812f0c72 0x20405f48f78b2a 0x23de47b81b89243 0x132a687c6af1309)) (q (w 0x210442f4d1188aa 0x344e120826a9083 0x1a0c2a68a2706a1 0x2cec1ea8b430996) (w 0x33a4339863906c6 0x24fc22a88f70cf6 0xe1403043638b2a 0xe243f5454d9502)))) (q (q (q (w 0x1b3a47bc4550c66 0x14ac6698a278c7a 0x14ae1a0834511ee 0x18ca47bc3471a0d) (w 0xd4c02f838908aa 0xb4c49f852b11ee 0x33a407c854d0996 0x165422a83630096)) (q (w 0xccc19a8ab486a7 0xd4e1b183530667 0x38a1b1c067069d 0xb0213ac0dd04ea) (w 0x2a1c46b452b85ca 0x23de5b388828b2b 0x238a59dc3691729 0x199427288e115aa))) (q (q (w 0x2e5622e8c1496cf 0x132a60ac00b085e 0x25ca2a6c9610a9a 0x77a669c21d122a) (w 0x13441d9862d00a2 0x1ede18f87b7001e 0x305c4b9c05112e5 0x1c64265878f086e)) (q (w 0xc7c41d8cd30f6e 0x2d0c31c87f88f6f 0x341e22a84cb099a 0x25ce5a08973075d) (w 0x1b3c5a0c64118c9 0x24fc22a89531a2b 0x33dc02583530f6e 0x77e60681de9a2f))))))) (q (q (q (q (q (q (w 0x134407d804f009a 0x289c38d4d199686 0x115468c83a900c2 0xd4c3db893f1a2e) (w 0x25ca68bccf70096 0x2dcc21b86390ff2 0x341c68b80130016 0xd4c3db893f08aa)) (q (w 0x16d23dbccf70096 0x132c267862d05aa 0x8744a2805e8ff3 0x18b416a84d092e7) (w 0x181a67bc5af0b66 0x18458b8d178b1a 0x1a1421b800f0762 0x2e543fc897319ee))) (q (q (w 0xd4c025831f1076 0x34043db47f98f6e 0x25cc31e871a92e7 0x12c52089610efa) (w 0x1eda38dc7b706a6 0x289c4df48939126 0x24fc5a18cf7086e 0x26fc1d48b82937f)) (q (w 0x224c60a83530096 0x1fe449f87b70e36 0xc14136404b92e6 0x44c09780fa86a7) (w 0x269c3308b468e37 0x335467c47b78ec6 0x1c6c22d84d30a6a 0xc7c01381b90026)))) (q (q (q (w 0x2c2c52c47f98096 0x134c04480fa9127 0x19c0318a8112e7 0x12c3fc84fb08aa) (w 0x4bc54084d2937f 0x1c6c2694a2780ca 0x289c540800b14b3 0x33de5188a58962f)) (q (w 0x1823dbc8c10f6d 0xc7268cc24b049a 0x58c05f82031306 0x1594518816902d6) (w 0x53413a8d190c66 0x25ca13ac34f02a2 0x9d434e86870862 0x2c5c35b858d0b22))) (q (q (w 0x104c1d783d7137e 0x11a423784fb09de 0x289c0258ca709f2 0x296213ac7f908aa) (w 0x12c13a8013070a 0x224213ac7f908aa 0x18dc54549738696 0x37415d497392e6)) (q (w 0x247c3cd8850937f 0x15a445188891172 0x1edc3c8871d0eca 0x16442ab88c10cc2) (w 0x2a2e1ca8577075e 0x18cc12982af0b2d 0x4c00a83a90712 0xd2c19e86271516))))) (q (q (q (q (w 0x5a545c657041e 0xebc035858d1292 0x3c0058c6b001a 0x14d468489731516) (w 0x9d409b86830d0a 0x104c26a83950aee 0x13e423484ef08aa 0x296213ac04b0ff2)) (q (w 0x11545a183af0026 0x9d613a81b88d0b 0x1a1620986850769 0x1fe645189ad1171) (w 0x9d42fb896d0d6d 0x4c22d8a5892e7 0x1aa545c31f004e 0x31ac00580171292))) (q (q (w 0x34263c18b03162f 0x34242fe87e3162d 0x13542bb834d0696 0xbb417388609a33) (w 0x18bc262808a9a37 0x21d4669805f0186 0x30e0a8834f01c6 0xbb452486d7057d)) (q (w 0x70c2ab8a971922 0x22c3d3862f0b62 0x30c099812f00ba 0xc9c58186870c9a) (w 0x13ec277845509aa 0x172061cca709f2 0x134c3f785a70f96 0x4a409780dd0576)))) (q (q (q (w 0x1a041a78c8f0cae 0x22442c880c3043a 0x329c27c84551a32 0x17f40068b168187) (w 0x30c19f833d1a12 0x13541ca857712e6 0xf5c1ea84131652 0x329c27c846f07a6)) (q (w 0x9d43428a8b0752 0x158c31f40c38096 0x6e2262c1d3001a 0x1e3c00740c38186) (w 0x104c0138c17002a 0x1e3e2c686b68c7f 0x4dc26a8535162d 0xebc3c781b909f2))) (q (q (w 0x131420983950aee 0x334c09b863f194e 0x9d402580c3097e 0x1e3e21b800e8c7f) (w 0x12fc669863f128a 0x12c13a80c3026e 0x9d614d8d128187 0x17a31fc24104d9)) (q (w 0x90414b497382da 0xd9c1b4855c852f 0xda610e868686cf 0x344a545ca51114d) (w 0x47c1364b038532 0x29444384b17823a 0x34265248a5190e6 0x23cc4788c1311e9)))))) (q (q (q (q (q (w 0x14a68cc8c911da 0xfd452c4d1d89ea 0x91c02e4a598026 0x296268fc6330fde) (w 0x91c0554a5988b6 0x26e2690c26704de 0x347c1a78d238d3a 0x349601081ba9a3f)) (q (w 0xb1616882c50405 0xd4a168c5e7175d 0x17f43c143538486 0x33cc06147838a6a) (w 0x349e127818a99e7 0x289a679ccf30319 0xb4c3194a27826e 0x34a60ea85b485a7))) (q (q (w 0x3a169c2d309a5 0x1e3a695c3470a6a 0x251416a84d3026e 0xe1422d85b510ea) (w 0x16341d7478f8712 0x14d416484d290eb 0x15940e888e50406 0x349a162c2c50c66)) (q (w 0x299431949458486 0xcd40a682c5128a 0x1ffc48d42c5868e 0x1dcc2b4891d123e) (w 0x29963c887930eca 0xb142ab83e30cc2 0x164446081b9068a 0xebc22a84f9194e)))) (q (q (q (w 0x13541ca85770766 0x104c67988750186 0x33f440042c58096 0x1ac5ee85c70ad2) (w 0x31ac62f8b19002e 0x1314005881318fe 0xcd41a4878302a2 0x16440dc8327068e)) (q (w 0x13e465383d707a6 0xebc27784fb08de 0xe542bb8b290766 0x104c67988750186) (w 0xb4a025c2c50096 0x2ad2162c45b1a56 0x116c16282d394d2 0x116c5138389070a))) (q (q (w 0x12e061804b0f1e 0x30e49485f51261 0x30c2f785e9124d 0x19945008a9a8187) (w 0x19454042c58ff2 0x3ea2f4c4cb1a0e 0x104c26545ef8016 0x15b22facb43075e)) (q (w 0x37a3c7c8a31082 0x37e07187a71622 0x2c57f86030501 0x2c0c0d6827e8f4f) (w 0x18e2513c5990532 0x66c63f4aff8262 0x2c4613d82790066 0x2ca62658aff09a1))))) (q (q (q (q (w 0x2f762b181d30b69 0x18e2679c2ed0585 0x17a467484730a6e 0x349e2188a8099fb) (w 0x17a46748aff08e5 0x2bfe11883748bd3 0x2482695c18704cd 0x66413c82810546)) (q (w 0x15a44a38c468547 0xa8e15187a69a5b 0x1723d3c24d19b5 0x292443940f581ea) (w 0x6040b64cdb9152 0x24562ff89148303 0x34be2d782170b69 0x22c2698c4e5121d))) (q (q (w 0x1ec0194d338652 0x24ae49588509a6b 0x235a699cd331101 0x2f5269bc8ed09ca) (w 0x66c1404bd58236 0xef44454d398c62 0x19fc1bc43bd90fe 0x2b660888ad89a77)) (q (w 0x221c44184430779 0xbd444b43bd90fe 0x133c077805290ff 0x22ca0e9c5ab03a6) (w 0x34f642588f51846 0x308e45d8c2310a5 0x20ac4248aef1161 0x1a3c69384ce9a7f)))) (q (q (q (w 0x350e32288f09a83 0x133426885351501 0x351e619827e9a8b 0x16c461989730c0d) (w 0x90414c82668c0f 0x7660ec86068533 0x2eda117c22f0405 0x4942ad460787e6)) (q (w 0x133a297c52f099e 0x226a4b9c135025a 0x2ede45588a109ca 0x9fa6a4c0810065) (w 0x23826a5c60318fe 0x353649a89111772 0xa0224dc49b1811 0x22fa067c279019e))) (q (q (w 0x2a6c2de88a9135a 0x142c54dc6650cc2 0x346c43f885e9a9f 0x217c4ff889690ff) (w 0x2e3a6a8c6651a36 0x2c7c52f4b8f8d36 0x2aa52fc63109a2 0x354e13682670562)) (q (w 0x26dc06a8b9306f5 0xaac4dc868904d6 0x13c6a98a090d3a 0x34c449640d580a2) (w 0x24ec27289129a63 0x34de69b88f89aab 0x235a6abcd3111bd 0x123646588c9091a)))))))) (q (q (q (q (q (q (q (w 0xb9c465c22b1019 0x243442788b70fc2 0x1ddc3064d59922e 0x8ac2f387631ab7) (w 0x21644618935168e 0x34c46aa8d5909ca 0x251c5b34b479182 0x236c458856d05ce)) (q (w 0x16d45a388dd11ce 0x3540b7818902be 0x2edc028863308ba 0x58c5e64b67971e) (w 0x9b63168b2904da 0x13c52f805116ce 0x318445b4b679412 0x245c486884f10d6))) (q (q (w 0x5e44c585269ab3 0x248c42c88c310ee 0x35546ac84e51317 0x21942e38bc69abb) (w 0x238c6afc8491162 0x357446e88e711be 0x2d9e5c78bb716ce 0x33e26aec47d14f1)) (q (w 0x3540c4815d16b2 0x9b4028863308ba 0x28240278a5f00a2 0x9b66ac891281ab) (w 0x23bc6acc94911e9 0x35443c88743153e 0x35860bc8d5c953f 0x248c42c88f910ee)))) (q (q (q (w 0x238a136c26d153e 0x9b446e88e71292 0x226c6ae889c84db 0x9b445188411142) (w 0x2e3c5b380d504db 0xde415b814e81ab 0xc8c29b8b9306ea 0x1a744dc868b0d12)) (q (w 0xf542c6859101aa 0xec418f804f00a2 0xe542bb80270766 0x35602586b7171e) (w 0x80a191c6411139 0x17fc2d58a9f829a 0x16ae25f868f1a4e 0x201a5b3c64111d9))) (q (q (w 0x1d44d78d5d8c86 0x27c69a805f00ba 0x17a423987830fde 0xf4c1e883d508aa) (w 0x18cc0b187a487a3 0x358e120829d1a26 0x33e26b2c949151d 0x11541e8846f1ac6)) (q (w 0x2ca413443d18b22 0x104c50482af14be 0x2d0c1d78597009e 0x17ba1e8c45507a2) (w 0x1a2429b85350bf6 0x18645a1804f190a 0x11542c688750d32 0x34d43268c0094bf))))) (q (q (q (q (w 0x18cc2d385630d12 0x1c1414187c29acf 0x92c03587bb00d2 0x15a23ddcd6700fe) (w 0x171c6964d67928e 0x15dc3dd8a97151e 0x5e42be85268f77 0x247c42b88bf10e6)) (q (w 0x3184437457d8f76 0x24a448d88531176 0xa3c4ed457d8afa 0x217c44b89b305ea) (w 0x210c42088a51152 0x234594857d1146 0x11541ca85e908e6 0x16441ea8a5f07a2))) (q (q (w 0x169c0b086328afb 0x16ac347818b1a4e 0x19343444161897e 0x16ae31982790b52) (w 0x1ac03485270e09 0x80c2d58b2f049a 0x2f740a6819d0316 0xb4443645ab922a)) (q (w 0x19e448e88511172 0x15dc6b285ab1182 0x22ec293886e8b57 0x21ca3ddc91b10a6) (w 0x247c42b88bf0a4e 0x1d9438587bb0b56 0x16ae18e8d510f22 0x225c4d989470ba9)))) (q (q (q (w 0x22944548c8910be 0x5842d588a31082 0xe542be84d5194e 0x297c1e8831d08aa) (w 0x1adc2c8804b01aa 0x5844c588aa82c3 0xf441ca85770b22 0x12c35b80d514be)) (q (w 0x17fc325868882c3 0x1fec2f784730112 0x321429b85351652 0xebc2fa804f0826) (w 0x18ca1e8c4551686 0xa8467c457d8b4e 0x5844c5ca670b57 0x1adc06a83d107aa))) (q (q (w 0x9c33940d58096 0x35435b869114f6 0x2234321892681ab 0x2a04032863882c3) (w 0xf4622a8b2919d2 0x11ca446c0d50371 0x2fa4edc4551652 0x25cc5884a5f92e6)) (q (w 0x29ba4b9c9af053a 0x24a446f89271a62 0x1fdc4a38a0c94df 0x2a5e5c781b8928f) (w 0x171c23e8a6b1771 0x5c3a587350efa 0x3502535c75d00d6 0x356a597c0f70a6e)))))) (q (q (q (q (q (w 0x18d42f3822b0f6e 0x247c42888b9123a 0x2ee6460891b1246 0x354a630c4e511c1) (w 0x321612182d902be 0x24d446185e7156d 0x2bd442c892d1276 0x257c3b187930eee)) (q (w 0x349e4608bb90ad2 0x2ffc64282e305f6 0x16342c88a9714d6 0xecc1d8804f0d6e) (w 0x2e5461f83950aee 0x9c446804b063e 0xb6413281ba987f 0x340eb81950466))) (q (q (w 0x14a0cac2430306 0x75e393830517ee 0x8ce1218593075a 0x6520ebc24303ad) (w 0x166458f823303de 0x101c26583ad0052 0x11cc053809f03ae 0x30fc22a804b1812)) (q (w 0x11cc04f8727111a 0x22420cacc3f08aa 0x12c24d8a5f144e 0x22342368b43172a) (w 0x30fc22a819507aa 0x166462484aa83af 0x7bc0c1872683df 0x2e540eb82430b32)))) (q (q (q (w 0x6541ea846d1686 0x15920cac88d187e 0xb6431981d103aa 0x90c1d6830500a6) (w 0x25cc67c41d7814e 0x11cc04f82430a6a 0x17d45a181b908aa 0x1154025847303ae)) (q (w 0x75e0ca888d187e 0x1840f7cb410ef9 0x2c7c0b1805f0467 0x2d0c1358633172a) (w 0x75c1ea846d0ca2 0x11544468243032a 0x2b241a94195987e 0x104c2378ca7060a))) (q (q (w 0x12c1218c3f032a 0x7741704195911a 0x99617a8ad483af 0x1812182cd5511c5) (w 0x1a2c344853512ee 0x35344ba86b286a7 0x1a3c3b786c90bca 0x131c3b0876919fe)) (q (w 0xb6c2b480e30386 0xc945dc815105b2 0x29ac1a9864d0d3a 0x18c431685771182) (w 0x9422a845d015a 0xe545978817171e 0x13c44681950096 0xf5c1ea83b300a2))))) (q (q (q (q (w 0x11541d885910b1a 0x3572012c1b90d6e 0x18402e8cc30502 0x2ffc69780350066) (w 0x115422e831f004a 0x2234025862d0c62 0x101c0788052804b 0x5b21a9c4cb099a)) (q (w 0x5b60cb8279036a 0x249449b89471285 0x3e45cf8c14836b 0x75a236c53704a2) (w 0x17c27641d7849e 0x2b1a165c2510596 0x1324530449b849e 0x13240eb44ab8c5e))) (q (q (w 0x2e545c144c797fe 0x22342c68b4309db 0x9445c145938d6e 0x18ca2ccc4c905b6) (w 0x13b2359c5b505ae 0x12c446849b0b32 0x1ea43218bf88b33 0x1d32264c4c905b6)) (q (w 0x1acc31782810c86 0xd401984c909a2 0x942cc846d00ea 0x1326025888d0936) (w 0x1d722cccd171685 0x8c37f8473140e 0x2dd4325864d01c2 0x2434587350ea2)))) (q (q (q (w 0x273c1248599171e 0x1d2c07881d505b2 0x17c02e802100c2 0x132c26683ef0e0a) (w 0x126c33d84c912c2 0x9444681950096 0x17dc2c940e18d6e 0x2d0c26882cf0b66)) (q (w 0x1adc012888d0b1a 0xb2c31941d581c2 0x131c012842f0956 0x131c276804b111a) (w 0x15a2165c04b111a 0x1d2c03585c71626 0x15dc165846d002e 0x75407082e3072a))) (q (q (w 0x756025888d098e 0x1a44353840719f5 0xc2c184867300a6 0x223402584c703aa) (w 0x75607086b7004a 0xfcc5c1856303b1 0x1a3a0ecc40710ea 0x3dc0fe81d90afa)) (q (w 0x132c26683ef12ce 0x12c07081d512c2 0x38635b8025111a 0x2de41278c7d0019) (w 0x2e5458f81b90a6a 0x93c5fb41d5950a 0x12c0ea854d06a6 0x7560708025111a))))))) (q (q (q (q (q (q (w 0x7665428b9516f1 0x246a0cfca69033d 0x316c31d8927128e 0xb8c1ca8577036a) (w 0x2a520dac1d501c2 0xad466b42cb8d32 0x1441928c450462 0x33e21f7c3af0b2e)) (q (w 0xf542398be9019e 0x262c19243ef87de 0xecc1d8805107aa 0x58c0b482cb07de) (w 0x6d429a800d0c66 0x1adc0ca804b03b2 0xb340788b1f172a 0x940708a8509a2))) (q (q (w 0x2ad20dac88d03aa 0x18cc3f5816904f2 0x19cc348864d0d4e 0x2e5426882cd036a) (w 0x94446804b150a 0x6d60ea80e10d6e 0x33c2ab8a6515e9 0x11cc0cf8be902d2)) (q (w 0xc7c46083d50b22 0x7f443a80670bea 0x101c54082cf0612 0x15341a9896707c6) (w 0x6d44b084cb099a 0x15dc07081d505c6 0x22340ca804b072a 0x3a012c6b7004a)))) (q (q (q (w 0x116c58f86071a5e 0x38632088f2819f 0x80a0cac1cd045d 0x5e4424419f841a) (w 0x6c410f41b590ca 0x34ea0d8c23106e6 0x2a5a0d8c1b10462 0x20a20eac6b70096)) (q (w 0x30c20ecc47f0906 0xb2c007420d97aa 0x29a458f8ab50a6a 0xe1422d83890d6e) (w 0x2b643fd422f804a 0xed40278b2a863f 0x33c11785e886a7 0x9422d83850712))) (q (q (w 0x1a242fd800e86e7 0x6e41d8c5350a6e 0x9435b83730c96 0x116c00983530096) (w 0xe1411786b70b1a 0x654029422f804a 0x82c1ba419585fa 0x90c17d82ab05b2)) (q (w 0xbee63089108417 0xd4e44384e51101 0x165c17e8abf0361 0x85c1d483ab188a) (w 0x6520d8c69d0d12 0x540c58597074e 0x34643208a6e832b 0x164414f848d0a16))))) (q (q (q (q (w 0x3c10581b1032a 0xe540dc85350d3a 0xe2406786b70096 0x13440788b1f045e) (w 0x754012838508b6 0x116c1c482d2832b 0x314c68641b1804a 0x1c443bb81c919ea)) (q (w 0x33242b4876b0ec6 0x8b4101816f0a16 0x90c16682d70b2e 0x2304534863300a6) (w 0xe542bb83a90756 0x179c6a6420b8712 0x88467f89410c1a 0x155c10180dd17ca))) (q (q (w 0x1b243bb80c5015a 0x1d8c5ae8243128a 0x15a417182d90ed2 0x14c5dc8d27039a) (w 0x165c1ea83d7074e 0x230400983950aee 0x33e412482a2818b 0x14d4007820b018a)) (q (w 0x12c0ca812b0362 0x2c7c1178389019e 0xe1422d84d101e2 0x1f62062c1d5004a) (w 0x33f43258651063e 0x13c1ca8577076a 0x1a2206ecd450ff6 0x3c634e83791726)))) (q (q (q (w 0x21244328bc71161 0x9b45db8b470f76 0x2ee42b4876b0e22 0x3c467c863f1182) (w 0x3741d485910312 0x1fec5ec804d021a 0x2e3c6a285371652 0xe542bb80c50372)) (q (w 0x116c00a80130096 0xe141c480cf0d6e 0x2f62062c22f004a 0x134458f8633059a) (w 0x128460440cf8cf6 0x33c06284ca81bb 0x4c22d83850712 0x7441704025804a))) (q (q (w 0x1d6c51a40c5849e 0x4363c38790819f 0xec2095c213033d 0x12c43a81b90d32) (w 0x65635b80250826 0x33220cfc6a90625 0xb8c460850b142e 0x3c0e682dd0363)) (q (w 0x7561ca8577075e 0x34a40ea83a9179d 0x92406282510c5e 0x28d448f41d596be) (w 0x15a44f588cd121a 0x87c3b287730386 0x353c33f87910f26 0x6643aa865714ce)))))) (q (q (q (q (q (w 0x145412987b7054a 0x6c4137420b9182 0x8b410582af030e 0x3c3198597122a) (w 0x4c00a83890752 0xe542bb81d501aa 0x12fc25e841309aa 0x14d40258b8f0982)) (q (w 0x11bc23486b70a6e 0x6540dc8025194e 0xbd450088bc8363 0x924693855714a2) (w 0x257c3c982db0486 0x7565dc88c10ad2 0xac44738cff08c5 0x75413680711536))) (q (q (w 0x1da44af86c90f26 0x34bc5dc88c10ad2 0xecc2c8800f01e2 0x46408f8c17076a) (w 0x6c4289804d023a 0x104c26a83950aee 0x65401284c1097e 0x14d402586b7171e)) (q (w 0x21ca038c1b90a6e 0x238c48f89131ac2 0x338443240f190ae 0x212447088dd1162) (w 0x1e3c32087ba8363 0x1d143a4895f0e22 0x3c607881b108c6 0x23c443385bb0f01)))) (q (q (q (w 0x23cc47a88ef1096 0x2b3c1418cff01e2 0xed41ea85910cae 0x4c00a83891126) (w 0x7cc2f280d512ae 0x19d434482e30612 0x13e40cf8691000a 0x6e45c7807112b2)) (q (w 0x135402583950aee 0x1adc01284bd0826 0xa4c4c04005832a 0x22a4439883902f2) (w 0x1c642b893b123e 0x9aa078c1f30b69 0x29a467c4195830e 0x2e1c5fc41d5981a))) (q (q (w 0x3145af824904a2 0xb5c02f8a9e818b 0x82e4a2824f059a 0x2484105827b19f1) (w 0x3e407b815101c6 0xf5c1d48591018a 0x13ec234845503aa 0x18642778ca708de)) (q (w 0x12c345869d0c9a 0x1401284130372 0x1b5c67940c58d6e 0x21b445187f903ab) (w 0xbd40ea8b9c8417 0x24a445d886f114a 0x7543208d5883ab 0x7c4137850b0416))))) (q (q (q (q (w 0x18144ab81c303e6 0x39407d806500c6 0x354009838509a6 0x1a3c326869d018a) (w 0x1adc0dc868b0c32 0x13ec2378ca709f2 0x12c1ca857708aa 0x316002802509aa)) (q (w 0x231a06ac643110d 0x18120eac8db0886 0x4ac0ce420b80be 0x6e45c78c7a8257) (w 0x116c002804b0d6e 0x9420980c50766 0x1adc36d81b8804b 0x16002804b004a))) (q (q (w 0x116c00780f709a5 0x12e0288c8a804b 0x11c2062cb5f194d 0x89c57b422f89de) (w 0x9b62788d1c844f 0x144a14fc24917f1 0x329c136811f0812 0x25845af82db09a6)) (q (w 0x329c23b426d81f2 0xb4e1288c1a859b 0xbba16bc30912b1 0x329c4fa42dd8a6a) (w 0xc4e17682be85fb 0xb3622a80a70599 0xc7e17e8ca7167d 0x9ba1b9c455090d)))) (q (q (q (w 0x2e401940a18142 0xec624f83728173 0x182a1d9c2e7130d 0xed6498891115d6) (w 0x233c4948a13121d 0xfbe04f8b9a87ab 0x3102203c1791831 0x28e400241f183e2)) (q (w 0x8ba236c577072a 0x1e62117c455092e 0x2c58c447f8ac2 0x9b6128826c890f) (w 0x125e2b1824f0bb9 0x99a255c1170ab5 0xc0e18181870486 0x18ca25ec24b1879))) (q (q (w 0x6ea263ca3104a2 0x204a264c2a9030e 0x33a45cd44ed801e 0x19cc4cb8a7f0222) (w 0x153627c89a91856 0x133a0e6c1cd05b1 0x10622c9c4cb144a 0x12ac4cb4419800a)) (q (w 0x327400244ab8c3e 0x177624f8c088b33 0x101631384050b65 0x17a608a811704d1) (w 0x181e22d845d1975 0x329a181c303194d 0x177405283b10b32 0x327465343b188aa)))))))))) (q (q (q (q (q (w 0x17764a586f08b33 0x348230fc23b07b1 0x13e44ac84ff030e 0x80a31fc2a90622) (w 0x86410983750cda 0xa5c13382450342 0x25640c382370992 0x686154831109fa)) (q (w 0x8660fe81f90375 0x15a214bca0b08e5 0x19da154c56b003a 0x174c27f84c989c6) (w 0x1ace4c78af88cdb 0x10542058b291735 0x19dc33983071616 0x7220ac4f908aa))) (q (q (w 0x26b444e46d78126 0x1b6e47c8d371166 0x1a3223fc45b08fd 0xb32388c33f0a6e) (w 0x346c33142cd809a 0xd1c24b805e8e4f 0xace159837a8e8b 0x14b427a814b0ab5)) (q (w 0x2d60a280b48297 0x309c4588c9b116d 0x2edc31a82fb0b7e 0xd3463542fb858a) (w 0x156e1a5868889eb 0x1d2634386150e49 0x17be2f7800f1439 0x1682062c4c10189)))) (q (q (q (w 0x70c399859f0842 0x4240f582d90da6 0x306400f840305c6 0x28043fb8a0d0b7e) (w 0x7ae2f28cca8213 0x1086006800f00d5 0x13061a286210ab1 0x235c4768c9b11f1)) (q (w 0x130612484c08b3f 0x302a2d0c6391735 0x17dc343473385da 0x1dc408446938d26) (w 0x27d2084c763134e 0x44419045a18b42 0x17422e826c8e9b 0x341c2d0426d8692))) (q (q (w 0x246c6ab8c368ec3 0x1c03547639252 0x22fa003c00b001a 0x199464485c705ce) (w 0x1dc63fc876b8cc2 0x1e0636881f30641 0x17f43c7c3f30f61 0x1a2c10e84f48f33)) (q (w 0x34245458cda89eb 0x1ede2fe8ada8f63 0x3d62698bdd01e9 0x31b2351c6a317e1) (w 0x18c30247d98862 0x2be441147eb80ca 0x1fde443888110ba 0x31fc01981d302d9))))) (q (q (q (q (w 0x19ec3408aa5183a 0x5b62ff85fd0ce6 0x44415186810ced 0x174c2d184cf01de) (w 0x14a077c5fd02da 0x134a0b6c1fd0222 0x19400983f101f6 0xa8e1a5868e83a7)) (q (w 0x20921b1c06506c5 0x225c43d889d016a 0x31b434540b59142 0x82a33dc4cb0862) (w 0x82e22e845b0e32 0x19ea3fdc431099d 0x19ee5c884f30d2a 0x1a2c5ec87fb18d9))) (q (q (w 0x1fac33d845d143e 0x19ee34a84f31722 0x1fee4888145106d 0x225a1fcc43107f1) (w 0x179c4548843145a 0x205e45288a9114e 0x21d611285f31019 0xb9c613832919b9)) (q (w 0x1dbe3b7877490f7 0x1bd639b86f502f9 0x119436bc0990dad 0x6040f182fe8e6f) (w 0x1af42694181832e 0x1fac38841e38996 0x115427c8aaa85ff 0x1c461a68d148d7b)))) (q (q (q (w 0x17ec16e868b19f2 0x1adc34c8687111b 0x13c41f685929127 0x6e2278c065009e) (w 0x158469a48939126 0x9046b186331802 0xd248ac29d0fde 0x1294567492182ba)) (q (w 0x22cc63188669287 0x128406f49459096 0x6e206fc0a50562 0x234689494b93ba) (w 0x1a744f0496182de 0x26cc4b0846492cf 0x1dac3c887650e86 0x1e3a4b0c4e508fa))) (q (w 0x5bc3f182671412 0x1d942f289b30d1e 0x1df42e387910766 0x23d442586db1166) (w 0x117431682410c82 0xa7448a896708b6 0x1adc44981b90aee 0x77d99f2))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696116740),(2,129758010237125),(3,72543150109230114643353709),(4,1148554809076883643),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,1080970574069645424),(12,193140408490553001469529890822),(14,2048733840631423137338152290746374),(16,106663500726409),(17,810733705035423890),(18,67103463590368790980288686),(19,121510263562434),(20,13423018121),(21,10256777044239291965461),(22,10846928735012546469922),(23,12027664488512367419458),(24,873800593164091450),(25,106663500767378),(26,106663836401810),(27,109414427410578),(29,12396644407632502292552),(30,65289410679062857581273236),(31,11275534473),(32,13423149193),(33,131954281685163),(37,1135030266232471725),(41,13691617436),(45,14942214005766452543494),(46,106663500832914),(47,106664373272722),(48,113812473921682),(52,873790697559441448),(53,106663500726372),(54,1657386792662138897),(55,3969679664602973470892420365498727004916383748),(56,623994322212008072021699067996),(57,864779649745649816),(58,106663500726374),(59,1080987069898653896),(65,15167840403),(68,15704744083),(71,11363487116369768685587),(72,1393950400817067627923708945881330515504578564),(80,6936804533563037032601),(84,633897843965326329546490314912),(85,954848893111279762),(86,954862087519248530),(87,954862087519273109),(90,46527523587648470377305755468029165588),(91,10773348923201055662114),(92,873798943896707223),(95,86871620378770),(96,100065759912082),(97,131957099847791),(98,67405768890801585246396594),(100,4612194980717128228937),(103,129661463554730484422074441),(106,123157516968032),(110,9187469457737460916377),(111,75263491403740715653734536),(112,15704342631),(119,104913621848380914059676571901529437085920230152091692692030169234),(120,8707921672961711906989),(122,4787230565383721957163943314432159),(131,11806208975238511067165),(132,69289863401156810196364527574304112656),(133,34155881083317010591031369),(134,14056905430107817418793),(145,1072084487135500449676905406486),(149,71333560112249941819424930),(165,77380661308244185694347421),(166,1080969475564880040),(167,1008894837821505688),(168,1008911880453079196),(169,1008911880453062808),(171,13134568226422339723299),(173,1860009738398629923),(176,15704965226),(179,855787295844130979),(182,112162870960283),(190,10773132750418941878306),(191,13134568225872584024105),(192,348491185309051136925026974143960334016675),(196,94569275629730),(197,98967322140834),(198,2081016),(201,1153058407294771353),(202,6789217068525815144596),(206,95668787273890),(207,1139547610761879745),(208,76472712537900308336287880),(211,732891939054790169103742320648),(212,732894659248564768110910160904),(213,732891938021772498227228344345),(216,579420018538358008603005010004),(218,7822230227551531991077),(220,254),(222,594281343638898662748470952072),(228,1474612),(229,1342130966160039973),(230,7010609527555859275949),(233,67103463608385938268831900),(234,8265096218101628436561),(235,1058450378587398298),(236,900803494331211861),(239,4787230559942928534560860313845922),(241,8191340772507713486999),(243,864788446912544936),(244,5192891137763953309664745130393800),(245,1148539963321016431),(246,128452353101016640017219620),(247,7600932352364429688978),(248,11476992165),(251,309514329630070912962005499929),(259,37783101282031965806698569),(261,8855513644349085343906),(262,5192913417964245189371965295730834),(268,6973698017312745242760),(275,2068998921190587772674713715982364),(279,1013430326977437892),(281,873793996094423186),(284,1080961229026328744),(285,1080987069898670284),(286,131404995747998),(287,1008921229322191048),(300,4612172439626495467540),(301,32644834507272614469509145),(302,2084424434117214354401449467701789864547487597385570451460),(306,14020088508102268690485),(310,631425590553520425547173478559),(314,824258248618221716),(315,6752323574330410852500),(331,66498890031626628566835352),(332,846777347407683748),(335,106665178718262),(337,1148548761762848943),(340,59152836570188007409114765756538683398),(345,77378373754329416634466457),(354,14020579443897663463516),(355,2080894),(357,1148554810351902895),(358,986405429537317021),(360,2535581007550282500193285631811625),(361,986391685037899923),(363,1139532216457994427),(366,1153061708514418895),(373,11363460092572981239833),(375,1153061708514443471),(381,940910600817609879935061016701),(382,999919528095088794),(383,77380661375806427180310687),(385,66801232166982084002750633),(386,9298240000219713241181),(390,112163139592373),(391,911196413097193790069055168536),(393,11585118262331840045098),(398,1135012671898730676),(399,549711573990591582088763637912),(401,12483092538),(408,96716463916146683877261343),(409,12953575611),(412,927847638929694901),(425,8265096208206829166646),(427,7464206541237527701206335371026465),(428,500948818420381056964006116135963753644080),(433,932350688801276086),(435,68010268680583499793031353),(436,1153061707239121071),(437,1144046261780742239),(440,5192923331459193752544319706177688),(441,8080646798915438813337),(449,13826056389),(454,15235399879),(455,981900731069595851),(459,31606021166182012653198222890172974050588663791620),(460,13134550210372683980836),(462,12544348968460132917321),(466,1459212463790161989),(471,112163609419970),(472,70428009625833668108263577),(473,309519166034519324153791078441),(474,7464521016093097188125774514569320),(478,6653185007588353853956080645210166),(479,139104395944129),(481,13423403202),(482,13826064583),(483,64079857656643871470452887),(487,2292162378420493914619087646171161),(488,70730278001253668527489173),(490,911196412728258885503979159654),(496,8560262143732711194760),(498,145655974592827369775372087065332959723524),(500,562164749229097569010686127702842412154884),(503,8117553797861740028051),(508,1076488967493869762),(512,1531272257522507853),(514,42540184515162581979670905412962877610),(515,107599010113662765448470569),(522,1153060607526346933),(524,71335220530913798463791306),(528,927837191354335332),(531,16107044951),(532,7785354762053322211474),(533,1135030266232520916),(537,14966907074),(540,2080895),(541,99135754568063921825587208),(546,1153061707239186625),(549,75264524615082871033987208),(550,1139547610761666747),(551,107599010140683813457141833),(552,32644797613788317690273865),(553,30528513220557679190515753),(559,119860996235427),(566,1603409575146987621),(575,1058466322244468931),(576,1966192),(579,927837192025522216),(582,123159531028569),(583,6789217068525546659988),(587,1071985916682657955),(589,1058450378654703779),(597,5192923329041231468884364525011133),(605,41874576550409952040758813476614742041),(606,855785096552456355),(608,77380661380294631497326750),(610,71335294313361752313847966),(611,128656954843283),(612,9445872506752915439803),(622,1896074823731028004),(625,1139541013624758459),(630,1008919577906888800),(632,8302034752696990933178),(634,633902378433350628878411292796),(640,3023205),(642,139103322218668),(645,2064508),(647,67706930258875042451210325),(653,139653010899039),(655,12986944724889437282336),(659,11363649248705535975465),(661,11584848046354197815322),(663,77379554481081764984471711),(678,1153060609002791125),(683,16912924796),(684,633902376736029476273035395222),(685,1153061708312797359),(687,107900798860221651618373673),(702,1076489517652336818),(709,131954818482281),(713,67103500542403732950991004),(714,1736788),(716,71637009259452786955165844),(719,114857251031325793156112470),(720,67103500542409780936261790),(725,16711688377),(736,9408767324130752495668),(740,111225344864159682825822285),(741,111225787599531549473120301),(743,132507057873052),(745,139104127639708),(746,14020088505352482988085),(747,1153060609002741941),(749,138554573168874),(750,1153060608600137909),(752,1067481769648562348),(756,828761849185181853),(759,38884422113922013366774196199052525724),(762,8191340772507579359426),(768,14020507397294648033377),(769,113261375971486),(771,8080624264973510844568),(777,111225344855152482161532969),(780,1148550411768807614),(782,626470506403786288129927168153),(783,4868332967303595988703677077029000),(784,77380661380285835404099735),(786,9445818463007429746864),(788,9445818460807802511536),(794,1008922873152962653),(795,121),(796,102265185853589),(799,76472712537900308336287896),(803,14352134408876623314998),(804,2080854),(814,9187564043775398912153),(822,9445872506752915431611),(828,881484036773222751534190469188),(829,631425893449125686897201078458),(834,67103537435890781596934330),(841,1148557009375551710),(848,1148550412104114359),(849,1148541614937350303),(853,1071985917487964323),(857,15385021457220860551193),(858,4868332960049303093139618782683198),(859,248),(860,14351864145614343290884),(861,32644834507274265884655636),(862,1153060607727722709),(863,14499483139698522718212),(864,125731753507048062728749078),(865,37783101322573159686963280),(866,1896097360766238773),(867,128457112599709227147665456),(868,3514709),(869,3547457),(870,3383611),(871,113261375897686),(872,8781708649255677542556),(873,14315015698961427202052),(874,139101912670395),(875,250089580155203019694128889862),(876,14351918195407746891782),(877,114857251031325798861062230),(878,14610172612439680614406),(879,3383643),(880,3252503),(882,3449113),(883,3514649),(885,3416379),(886,3416411),(887,107212988154007),(888,1153060608600146101),(889,3252517),(890,12211978788168286904354),(891,3252519),(892,3121449),(893,3449129),(894,3481897),(895,873787398353469464),(898,873797294629208116),(900,3416373),(901,3449141),(904,1148531167496429742),(905,1139547610493231287),(906,900826588974825544),(908,120410684907682),(909,995400533492850834),(914,1148557009375559900),(915,14020390286112150356027),(917,3252551),(918,3449161),(919,3481929),(920,3514697),(921,309517654618958838898314616873),(922,1008912980031717472),(923,56494238572036460149923381202030559238),(926,13134590746069744132137),(928,240188780772717486579781115933),(929,3449173),(930,77077802709064273244840082),(931,27808503967444253914079257),(932,77380661434357071566586076),(933,1135013769598091388),(934,9298023808194401632411),(936,873803891698974784),(941,3514721),(942,954869784503271508),(944,70428120337833205308014750),(945,114857251103389991310434406),(946,3449189),(947,2924885),(949,114856808165338543607816284),(950,3449191),(951,3023211),(952,14020606465495427686492),(953,3481963),(957,3023201),(958,188590255658622461275021361006954158141566548007755835),(959,37782916796574081288208404),(960,623993719557086362710129983644),(961,9408897943914786971846),(962,792349332072929287970629664830),(963,15532644956004581548073),(964,96717644530287597978984473),(966,1603372184301797477),(972,631425591217675287389089161420),(973,96718677764131257345040425),(974,77380439906773007249899525),(975,981883681323606068),(977,71032620136623418419798216),(978,6789217068525479542932),(979,106664910282911),(980,1148521271623344282),(981,71939757254721205549359317),(983,309519165923807309774526521385),(984,114856808354489731648561244),(986,29319919527918514207105049),(987,9408902456311715422415),(989,11364059139500860555323),(991,75264229467180991491211424),(993,37783101282013821784203305),(994,869297544769233046),(995,14020336212679246708795),(996,76171182144862936817508547),(997,124259109609619),(999,65289853518029061671288978),(1000,623989487689483388551901577412),(1001,762626076966171254961583095862),(1003,1008926171687845981),(1004,1080995317913575615),(1005,819747501359243321),(1007,945859288190328995),(1008,1053965465691218016),(1009,1148531167496429731),(1011,122605748281490),(1012,129206912049330),(1013,131957436268703),(1015,129206710608035),(1017,1144046262788145311),(1019,841866934382196247516467134518),(1020,14020390289410685173852),(1021,8634085116382598930465),(1023,13355951675504417628234),(1024,927837191354384408),(1026,927840490963058740),(1027,927841590474686518),(1030,37783101322570960462118960),(1032,130306960498860),(1033,8265069193209423577184),(1035,7464521016091916533486548157268026),(1053,990912328102305951),(1056,837768498012176421),(1076,7010591510958058045590),(1082,309519165813135875621872173103),(1085,4612172442925231693850),(1087,864793395117137981),(1094,9445881516151461888219),(1096,2031798),(1097,16175055067),(1120,138554573144173),(1125,309519166034501308106014162985),(1138,1148531167496462499),(1147,1491030),(1150,1008926177526521949),(1155,9150593986731625611357),(1157,1139547610694721729),(1162,9187537010080792092840),(1168,106663836426386),(1173,864783495015989297),(1177,8265006104876052815936),(1183,990912328840503455),(1184,16107618416),(1185,1153058408905498777),(1186,475423382946029603487604088892),(1187,4612167960768899743804),(1188,4612194982366664163396),(1189,136905372819678),(1190,1582191371073917402547305542893572),(1191,1711436585125814325),(1192,14020088508101866037301),(1193,9408897944465281007823),(1194,1541626551262151142884897198227460),(1195,1062978719374139562),(1196,139103053766828),(1197,139101912703165),(1198,139104395894977),(1199,3481957),(1200,21924665684703259658087259347104201315139562692693),(1201,8154316667325106069658),(1202,1148557009375445199),(1203,1148554809076883639),(1204,140754468577483),(1205,8634085152667758051421),(1206,1148554810352320734),(1207,16912449639),(1208,3121515),(1210,13355951676603929239594),(1212,1148554809278136473),(1213,623992812530671267157087068330),(1214,30528623955072463600427033),(1215,18776927656597554358921924727409786884),(1216,4612100382032457539620),(1217,1121496924677259414),(1218,1153058408301600951),(1220,2924853),(1221,140204444418241),(1222,1121515067961417897),(1224,3481969),(1225,29319845709401078253256729),(1226,10403119255),(1227,139104396091548),(1228,1013431976647631002),(1229,5),(1230,9408708773487305867414),(1231,1148524020133961878),(1232,1153058409375342773),(1233,186922882998277),(1234,229256563753020),(1235,3416445),(1236,1153060609002741948),(1237,8670969634171383308442),(1238,1711436584052072507),(1239,1121500773102297238),(1240,3121493),(1241,13134644792563942072356),(1242,855787295844245658),(1243,64079857656643871470452882),(1244,1153058408301600949),(1245,279804976653797196712353636393),(1246,1153058408301519029),(1247,35893050566929456991091915083775901832),(1248,2531609),(1249,14020088499305101877301),(1250,1153058409375604937),(1251,195720049893381),(1252,169882935853116),(1253,1153060607593291957),(1254,1121523865061089461),(1256,871543943390403563851205845017),(1257,11585118262331840045082),(1258,1008928922883293336),(1259,732894659248600801855731433497),(1260,1153058408301502617),(1261,8117553799512148492474),(1262,1148554810352296158),(1263,1153058409375244441),(1264,1153061707239137463),(1265,109962437927013),(1266,7859182271295569412253),(1267,693273021061307823869334331412),(1268,1153060607526183069),(1270,7584161878),(1271,1121515610670022728),(1272,2292152470062705267505270049783812),(1273,139103053717676),(1274,999920078253891738),(1275,32644723700696387932299305),(1276,9408830389920309264546),(1277,1153058409375260825),(1278,11363577191111565156377),(1279,1711436584052072501),(1281,864790092891062333),(1282,13134590746069744394313),(1283,4612122914324849532953),(1284,1135019818925662394),(1285,98966449619093),(1287,12544222867670566150164),(1288,111225344855152483302449200),(1289,111225344864161882050404425),(1290,1121499673590669476),(1292,2080868),(1293,1148557009375559868),(1295,1153060607929049276),(1296,1153058409375244457),(1297,9187302805307043135638),(1300,250093207744476256303917432905),(1301,12544240884268300673097),(1302,111225344864161882050142249),(1303,106389051217826615440973849),(1304,15705333907),(1305,17047388244),(1307,106389641527148872808964169),(1309,13134568226422339837993),(1310,14056927951404959334480),(1311,140754602672239),(1312,1058467972988494019),(1313,140754603065407),(1314,3121505),(1315,37782510954696409776357408),(1316,1711436584052023349),(1317,77380439803184168507408544),(1318,1387212592837468196),(1319,1715904447135522836),(1320,114856808354486429422420020),(1321,1148557008100139191),(1322,633900564343545836997891719328),(1323,3023169),(1324,71032583252144118314819770),(1325,77075957818478072257888408),(1326,12080635956),(1329,124258908299445),(1332,124258908332215),(1334,1715922041469313092),(1336,37783101282031965873807433),(1337,13134590746619634556996),(1338,1148557009912447198),(1339,9408681751339450286230),(1340,31435797966662797806305316),(1341,9445872513348911407290),(1342,843876),(1345,1153058408100274329),(1347,14227791956),(1348,14228570196),(1350,12214657110),(1351,12214657124),(1352,1491044),(1353,12544240887017348177993),(1356,1153058409979224233),(1358,9445872496855834173626),(1360,111225787599529900138831945),(1361,1148554810352271576),(1362,923343489412317364),(1363,45943793268270784586457141),(1364,1076488965346123938),(1365,9445872498505571590354),(1366,1153060608599883932),(1367,131957302050973),(1368,1040486),(1369,2080870),(1370,2080950),(1371,111225344864161881848815657),(1372,37783101322573159686864956),(1373,37783101322573159686701104),(1374,123159932862559),(1376,8634031058344133632084),(1377,14227923028),(1378,633895727164406250445278077088),(1381,1711436585126076507),(1382,15121510078609214046209153087049875460),(1383,1153058408301519001),(1384,14020088508102268952667),(1385,1080992565509873716),(1387,586854307718535750471763902618),(1390,9298082356639026282652),(1391,96717644530288698228908057),(1392,8633891473697612832933),(1393,1153058408100192409),(1394,616566682492827103396880711734),(1395,8265136760400524181693),(1396,1153060608667197621),(1397,8855491107651666583633),(1398,9187379370342488735798),(1399,96718234970215894344867865),(1400,1387144422915153961),(1401,1076482920313839767),(1402,1711499815500619836),(1403,30830486434547406045691932),(1405,106389641527148872808865817),(1406,1153060608600137921),(1407,77378373754336014710988969),(1408,96717644530287048760139807),(1409,824258248953856148),(1410,240186059693386569948638650393),(1411,27808540860932401333182484),(1412,29319587364915352709799961),(1413,139101912670389),(1414,6641512467009475346465),(1415,1121515618521759768),(1416,510089936098419493731738828946),(1417,196271215050812),(1418,14056855885013754511392),(1419,995395035397914781),(1421,792319407653467451461401509913),(1422,855785096552505507),(1423,990912328639266975),(1424,12765583799854018551837),(1425,129206710583459),(1426,129206710624419),(1427,124259512279187),(1430,2892123),(1432,7010591510958326407315),(1433,309514329740872988889262284853),(1434,309514329740868485289634914357),(1435,136903694680169),(1436,1008875043591921760),(1437,68010268698602296349024441),(1438,309514329740872988887852949536),(1441,13624737989),(1442,96717644530288697490612249),(1444,8744621485983115149468),(1445,1418702608272941109),(1446,1715923141249425482),(1447,1116961435118608493),(1448,1121520016770474167),(1449,9445872513348911407301),(1450,15532721495754548740121),(1451,8117526774614708134039),(1452,9187334333254019203238),(1453,9408699765736214814866),(1454,1148521271623344298),(1455,855786745484386458),(1456,12544200349122673680409),(1457,26297272829388478942191641),(1458,12544222869319833788441),(1459,15033229408),(1460,55),(1461,1148557009375183023),(1462,7859159753297432559769),(1463,9187437918794227794073),(1464,77380661272200542113988760),(1465,990912328840634522),(1467,1121515067961442473),(1468,13020446866),(1469,240188780772717486579781115929),(1470,554662426678488025538321612936),(1471,120410684645538),(1472,32644834507274265884696596),(1474,1153058408301404313),(1475,106663500726327),(1476,1121520016770474165),(1477,1148557009375469775),(1478,106389641527147773230243913),(1479,1148554809278423230),(1480,1148557009174143198),(1483,1148554810150625470),(1484,250090185208498722006702137369),(1485,990912328840544404),(1486,14020088508101866258492),(1487,9408897926320587399322),(1488,8707921672959430025378),(1489,8670825501388973662362),(1490,111225344864159682557190192),(1491,12544348970109601751060),(1492,1711436583985127484),(1493,3121473),(1494,37782916652445147639250992),(1495,309519166034519324153791029289),(1496,131402915176610),(1497,105014636109986),(1498,1148547112294277310),(1501,1148557009375445182),(1502,1148554809278374072),(1503,77380439942807852724715672),(1504,693275741697948407379888644118),(1505,77378373754333815083688096),(1506,1153061705091506343),(1507,32644797613773472336879657),(1508,1153058409979584713),(1509,1148557009039925468),(1510,75262569062031781549850772),(1512,66801195160903945496641682),(1513,1008927823371681944),(1514,9445602264932790018197),(1515,9445872482560035266717),(1516,851282594758877330),(1517,1080969476370210990),(1519,130307363242181),(1520,995399983804268701),(1521,633902376145702137967353725074),(1522,67707668182696581336637542),(1523,12080439348),(1524,851279295821291666),(1525,106389051217824416216391709),(1526,122609707712663),(1527,1603340847951945733),(1528,1153061707239137439),(1529,927843789497942074),(1530,1153060609002799291),(1533,8744675526429528965284),(1534,918837140670292132),(1536,6789226075724734283926),(1537,13355951676603929239626),(1538,1153058409375260841),(1539,1153058409979240617),(1540,8117540287063797440665),(1542,124808261599429),(1543,37782916823603376439337033),(1544,34156213174253781890277449),(1545,37783101309059611555962953),(1548,13134644789265474297892),(1551,26297272829388478740766745),(1552,34156139355745142029492244),(1553,792339659780599849739247616032),(1554,13577312604388730855503),(1555,1711436585125814331),(1556,1121523865061089433),(1558,94569275646117),(1559,1121500773102297254),(1561,131405465313438),(1562,64079857656643871671869592),(1563,1711436585461653596),(1564,1148557007965921461),(1565,1153061708312879291),(1569,9445854494000049094809),(1570,1148554808472903833),(1571,1711436585125765173),(1573,7859128224800700661913),(1574,64079857665652720261169304),(1575,1148520721666203814),(1576,11363487116369903132708),(1578,12544348973408069525572),(1579,9408708772937415934118),(1580,1153060607593291963),(1582,17114325167),(1583,927847088032825408),(1585,30528513220560428238020649),(1586,113261375897702),(1587,72542633483275518738087989),(1588,13134824943146777763941),(1589,1135020367473262716),(1590,1080995317913600191),(1591,1153061708111528111),(1592,1153061708111790287),(1593,1153061708111470767),(1594,5050790465048302566615113711018138),(1595,9298023808193998979221),(1596,7010591510958326538409),(1599,113261375897751),(1600,1080973868778971237),(1601,96718677692073663307112473),(1603,37782916742515490650759193),(1606,67103463608383188885553298),(1607,7084410014100092207255),(1608,12483739706),(1609,1053963822665654466),(1610,32644797613788317623165001),(1611,1878069771338784859),(1612,115153763401023278612488223),(1614,1067454278904684692),(1615,9298154414233064259756),(1616,9298154414233064259749),(1617,77380587426671405947003028),(1618,65289853400927223747420313),(1619,121510733455532),(1620,5131989433243117727418520215707794),(1621,7121285486749557342374),(1622,131948845293654),(1623,65289669010057028514939032),(1624,1153060609002799285),(1625,96718234970215894479085593),(1626,1053904442527359062),(1627,77075773202374009654059061),(1628,1148554810352115913),(1630,8744675525879773077668),(1631,1121513418693992617),(1632,136901614297225),(1634,633900563900765432433706762409),(1635,5132066195500445878982106867523752),(1636,100),(1637,1148548761762881719),(1638,1080961229026295973),(1639,4300326452619072284963998948040850),(1640,855784546662473897),(1641,8707921659766834151599),(1642,1148531167764930743),(1644,37783101286517421411573801),(1645,114856808138313647308800092),(1647,14020088496006164389941),(1648,34156213169750180115161129),(1649,309519166034514820554163658793),(1650,6936804533563641110676),(1651,1022418282630906004),(1653,1153060609002479789),(1654,1135026959710658645),(1655,842270998262964375),(1656,114856217959603475984515125),(1657,11585118260682169860122),(1658,911196413097301902852216561718),(1659,4746645939135863877744740493942970),(1660,182),(1663,123159530635353),(1664,17114325179),(1665,113261375897655),(1666,113261912899742),(1669,1523770),(1670,1572928),(1671,1121528812863496375),(1672,999920078253891786),(1673,828762948898160788),(1674,13825851550),(1677,864790092890742843),(1679,2843683973100764440861315379947849790701084846),(1681,1148554808674230453),(1682,480376352324444933156156752018),(1685,6936804533563976687785),(1688,1135030258245541973),(1689,7822284278442500808763),(1690,106663500767381),(1691,1135030265627517014),(1692,7785381783651690504342),(1694,792354167776126630010814922784),(1695,6490896017779829669019916712968252),(1697,835639),(1699,72240918636317558076326038),(1700,106663500800151),(1701,7600914343464887763102),(1704,14020390289414376366172),(1705,616558219569349973360910762130),(1707,1135030265627590749),(1711,35228436556653365392027980175606710331),(1713,9187424405246566531220),(1715,1715930838636208196)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1851744,get4 s1851744 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1851744 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d642f187b70fc5 0x9a40ae81851412 0x1d0c232808d1a26 0x116c3fc806b0f22) (w 0x24544b3862d08ba 0x11f4547829d0482 0x2374486863511de 0x18ec35b877d124a)) (q (w 0x17f45f941859126 0x6160c283228efb 0x232446b85c7181d 0x19043c7c8f511da) (w 0x108600584208f6f 0x16444b9c7b714f9 0x61644986b7030a 0x244a4bbc96719f1))) (q (q (w 0x261e47a88e30efe 0x212445885e70765 0x1f841d9498f91c2 0xeca4e7c84f116e) (w 0x212c47988b3195a 0x261c4c789cf12c2 0x344c133808d05c6 0x33e44b0c29d0482)) (q (w 0x1e443b2856b02de 0x23042bb897705f6 0x224c35b81b9030a 0x224c3db42fb94fa) (w 0x261e35b82fb0b22 0x237448e8c131219 0x16444c388cd123e 0x61444986b705f6)))) (q (q (q (w 0x2ec62641858646 0x26bc5ac8b1102ba 0xbee120829d0fc6 0x22c20c2c18512dd) (w 0x33e24c3c8490766 0x31fc4c1498f937a 0x33e44e7c34d1866 0x1a6c34385ff0bfa)) (q (w 0x61435b81b9171e 0x310c2518cae93d7 0x33dc2654a018b2e 0x181e12086070c66) (w 0x164c11b855306f9 0xd8c186814b00a6 0xabc4bc86570c0e 0x13c421684311402))) (q (q (w 0x1a1c3f58c6d047a 0x52e35b8b8f0d36 0x6e211bc4a31379 0x27ac2ed80050296) (w 0x1e920c2c1851126 0x1264238430d9a6a 0x273a278c45509de 0x1a2c3438c730bfa)) (q (w 0x34d401a89828aa7 0x154c3258475013e 0x24543f485910bea 0x27ae12084550fde) (w 0x1a1c57187d90c0d 0x26ba303c29d0d16 0x74c1c88cd503c6 0x2fa3ecc2410c66))))) (q (q (q (q (w 0x2d64689834d014a 0x15940b481631306 0x28c400282cd0fb2 0x6e431989eb0bb6) (w 0xa740c284551126 0x24da0b1c2410d6e 0x187a0c2c0c30bce 0x1a3a01bc03700c2)) (q (w 0xd8c636461f8fd6 0x33e2500c68b0d0e 0x74c1e2416382c6 0x6546534a0d88fe) (w 0x6561f78247013e 0xeac2f1846f1939 0x2d0c2fa80050996 0x18bc2358d1e87df))) (q (q (w 0x1794695826f0d1e 0x329c36181870432 0x1684003844309aa 0xd438a87350042) (w 0x1d2c030805f002e 0xb340ca8a0d00ba 0x2ef42c888930aee 0x1adc22a87ef055e)) (q (w 0xfbe22a83ee88d7 0x16860958cd30501 0x23a447d87471079 0x1d2e20b85e28e6b) (w 0x234a3f7c0650fe5 0x23d4471891f192a 0x285e4b9896e8fe7 0x28764718d5f1135)))) (q (q (q (w 0x1904512cc6710cd 0x25bc51ac591144f 0x190447a4a17942e 0xe844a388f29473) (w 0x190436788c90bfa 0x29f456183231a36 0x297e4b7834d0696 0x13d45e385fd1181)) (q (w 0x248c42c88771186 0x297c2c88a271156 0x285c5c7869b0d0e 0x58c449857712ce) (w 0x298667c81b90d6e 0x13c43b08b43163d 0x28e2532c45509de 0x18e44d54a679126))) (q (q (w 0xd2c1a684750d9e 0x1794343868f0c96 0x11b4550860b11e6 0x1e443c987651322) (w 0x232447687270886 0x15dc4b38641113a 0x6e4532845502c6 0x299c2e386b714c2)) (q (w 0x24fe49f87608c73 0x2e7423a86c50f21 0x192c49f84d50d0a 0xbd422a86870d1e) (w 0x29f431c8cf88d0b 0x4943b0463992de 0x8bc1e987bf1332 0x259c51a412589de)))))) (q (q (q (q (q (w 0x58c31c81b90d6e 0x58e4b78cf91126 0x1a1c639834d0ef9 0x2b044c3422f8d16) (w 0x18e60b18ab287a7 0x1b163b28a3b10a5 0x116c17d8a090f31 0x1e94134862d08ba)) (q (w 0xa741208967122a 0x1d0c232808d19f2 0x246c2e386610f22 0x24b4487847d1252) (w 0x1d866ab88df11e2 0x33e414e82751899 0x1d844938c1902de 0x1d943a18465011a))) (q (q (w 0x355c23e86610f22 0x171c35b8577121e 0x24b444989291236 0x58c46f863911e2) (w 0x17941d988ba8ec3 0x1a6c25186871372 0x15dc2cb88530ec2 0x171c31c86b7114a)) (q (w 0x24b444989291236 0x355c103476182c6 0x33e23bec8df125a 0x140a545538aa6) (w 0x1df434d85530bb6 0x23c43b08591119e 0x58c44989291236 0x2aa0a5c6b70c72)))) (q (q (q (w 0xa1c445455380fe 0x214c3dd87c312ce 0x23c23b0c91b10de 0x1d842c888cf0efa) (w 0x355c52487910e16 0x229444989290d6e 0x52c4378639125a 0x22ea3bec1631236)) (q (w 0x15dc4298baf12ee 0x246c2e3814b10de 0x58c49688931252 0x1df434d86870bca) (w 0x20d23ccc6390d6e 0x2a414284a516c6 0x1a8c094888b1176 0x1a1c10e8c65069a))) (q (q (w 0x251c49342858d36 0xe8447882850bfa 0x1a1c3cc8591119e 0x246c3be8b8f0d36) (w 0x1adc46f88930aee 0x52c43782ed0c72 0x52e0b188a5125a 0xa3c44589671175)) (q (w 0x2d0c6884285850e 0x49627784f1024a 0xc9c65983b11069 0x1a1c34786cb0c9a) (w 0xecc61385e50f2e 0x214c24e8d231176 0x246c2e385770b2e 0x27ac23542879252))))) (q (q (q (q (w 0xa1c2c882af07de 0x22944968125121e 0x52c31c86b702c6 0x86465343b19126) (w 0xdcc23887df0052 0x18cc325807502d2 0x115412086070fb2 0xabc1f782cd032a)) (q (w 0x49448782870b22 0x1adc0b188a5125a 0xec40a588930c72 0x866322888a80eb) (w 0x1d60b188f100ea 0x135434283570a91 0x1a3c34e893f1176 0x182c24285e50d0e))) (q (q (w 0x1644467844311e2 0x1c2c4c8875b0ec2 0x311c3c887930f2a 0x171c487807510de) (w 0x22942bb891b024a 0x58c49688931252 0x1d631c86b70296 0x1a9467589591961)) (q (w 0x52e3538236824b 0x7fc64e855304cd 0x272c4ac8c4302c7 0x1aa415589e90622) (w 0x164a11bc125033e 0x35c64e42879076 0x18fc0d0895913b2 0xabc0cf86a91396)))) (q (q (q (w 0x6861728c6281af 0x2b3a1abc6a915f9 0xcbc58443b1894e 0x10442978592865f) (w 0x13cc4f4895b12d2 0x7fc33a43ef943e 0x104627e89591616 0x1a2c3398aaf050d)) (q (w 0xa7462642878d22 0x104462182371402 0x1a2c6368431050e 0x1a4409285dd14ea) (w 0x8de03a86b70372 0x8dc06b82991401 0xa1c27e84111616 0x4942ee8c6d0862))) (q (q (w 0x1adc348868b14ea 0x114a06bc1b900ea 0x1ac38a80690506 0x2c3ae86311802) (w 0x33543f185ef18fe 0x134a092c5c1069a 0x8de009845d07f2 0x36e32b80db0951)) (q (w 0x2b406d8651137d 0x323c094812f046e 0x13fc1718125069e 0x1043a48a1b09fa) (w 0x1a4c1df861512ca 0x1a44345821d0b1a 0x1d435b81b914ea 0x129c0a740ad81ae))))))) (q (q (q (q (q (q (w 0x74a06dc65706fa 0xf64013c02708b6 0x36c32882b7007e 0xa1c4ac867103f6) (w 0xcfc6368431085a 0x67c22289e915fa 0x1adc348868b14ea 0x2b42cb81b900ea)) (q (w 0x2004584875c81b7 0x1f8c409800b18be 0x8bc2fe85c119aa 0x1a2c1a6821d064e) (w 0x67e35a88e2824b 0x21c20e9c089046d 0x23ca117c86d0b76 0x219c459884b19c2))) (q (q (w 0xfe632083bf91de 0x22ec41a82851609 0xfe4429886f121e 0x1a2c193819f0362) (w 0x36c2cb83b1024a 0x179434880d7015a 0x1d435b81b914ea 0x21bc65b88ba8363)) (q (w 0x17940cf83f90362 0x13f40e9871b064e 0x4946368431050e 0x35c06d85970762) (w 0x1a4434580ad14ea 0x2b60dc80750d6e 0x36e07a862d0b69 0x29d433985a3099d)))) (q (q (q (w 0x2b467c40f58d22 0x219c64a8862815b 0x67e437886510da 0x6e403a8a5319f1) (w 0x2f6c0fe8d248363 0x2ab426286030016 0x8742fe8a590ba6 0x82a0fec95909fe)) (q (w 0x134c31686310302 0x31b40e984310e36 0x87427e895903fa 0x1a2c1a6858f14ea) (w 0x1adc15280750d22 0x80407785de8303 0x18c422e845b154a 0x2aac33986770c5a))) (q (q (w 0x1d43488a750302 0x2b7a077c6b70b1e 0x350c44541818d96 0x6c40778cf883a7) (w 0x2b606b81b9015a 0xc6c33d811101e9 0x2f2c10084ab07de 0x35c05684f3143e)) (q (w 0x1adc03a81b90d22 0x142e983d0815b 0x11cc4fa8471021e 0x115453d84f90c96) (w 0x1d635b8075015a 0x18aa056c58310a1 0x2c6a06bc417081e 0xae432c40ef851a))))) (q (q (q (q (w 0x1f408780aa8363 0x10a449089b683fb 0x82e120845d08b6 0x9a46b181870e99) (w 0x133431981fd19ce 0x28240b642858482 0x5b60fe826904d6 0x293a0fec4a70cb1)) (q (w 0x336c1768289012e 0xa26439888f1072 0x1b3a146c0750ca9 0xfbe67c8641069a) (w 0xfbc67c82a717c9 0x25b42fd80750caa 0x6e434c868b05ba 0xfe65b3890e87df))) (q (q (w 0xfbc214c29d19f1 0x6e434c80750caa 0xfbc27a8cf887df 0x6e434c82dd12da) (w 0x2a9a1f7c1b912ee 0x22cc433878f03fa 0x190447788d711da 0x233c253883483fb)) (q (w 0x22ec4378a71140e 0x237c48d8d57121e 0x196423d81fd1252 0x20aa0fec3ef00ea) (w 0xae43cb8d330302 0x238c50e8951054a 0x237446d88b110ca 0xae442941819136)))) (q (q (q (w 0x246c4378be50f86 0x111614188a51252 0x21ac41885c7190d 0x1fdc1528a2488d7) (w 0x1e443a186430c82 0x11140c084e51aa2 0x33e2255c3ef03fa 0x133e0fe84c5854e)) (q (w 0x12ac450846b1225 0x7f422281810506 0x21b2235c4cf07de 0x20cc45c890d140e) (w 0x11140c084cf08d6 0x22020c0c3ef03fa 0x3be4588d3301de 0x27422e85130509))) (q (q (w 0xa6458189b71412 0x34fc0b780ef0482 0x1e5c3b286cb1366 0xb9c2e386630f22) (w 0x237c45888e31056 0x2760c083ef1136 0x33e447a8c691a25 0x327c13440ef8c82)) (q (w 0x119404680ee83fb 0x1dac3c887650e86 0x1d432c847b07de 0x3be04e84e50302) (w 0x1334046804b03f9 0x23c4105877f03fb 0x320c445824102da 0x171c17387970d96)))))) (q (q (q (q (q (w 0x24a445d8763106a 0xfbc04e80ef114a 0x81c467409d8302 0x13943db892911e2) (w 0xfbc04e84a70b2a 0x27ba04ec0750cb2 0x1e443b2844f0c82 0x244c45b85c7184e)) (q (w 0x27446d88a1121e 0x27603a865907de 0x5b410581fd08c9 0x20cc64188890482) (w 0x2374451865908f6 0x1e443a1890d1172 0x18d43fc87970d96 0x3bc253897281df))) (q (q (w 0x1d432c809d1236 0x604214818107de 0x1a74146409d8a16 0x5b62e3863481df) (w 0x3be0dc80ef0139 0x219447187c31091 0x190c3e9418191ba 0x1f1c3c8870b0ec2)) (q (w 0x213a0fecc910512 0xd4c2e3886b0e66 0xc146ab863509ca 0xadc648818103fa) (w 0x3bc14182ab056a 0x6e404e896707de 0x6e404e89670aae 0x1d43568654813b)))) (q (q (q (w 0x25144f740ef813a 0x2742ca853d0c82 0x33e414e8d1b054a 0x1ab403a865301de) (w 0x112a0c0ca7d013a 0x307c46783950946 0x214c41a848312fa 0x60448d88f110de)) (q (w 0xa7404e85951a36 0x33e466082a7054a 0x271444c418181de 0x210c412848312fa) (w 0x604451889d10be 0x33e414e82a5054e 0x3bc2ca86ad00ea 0x25f44674181813a))) (q (q (w 0x7644378853106a 0x16ac0c041d991e2 0xa9451340ef81de 0x3bc03a865b137a) (w 0x7f634d81b88303 0x2742518cf90302 0x26f415287ba8303 0x191444581fd0cb6)) (q (w 0xb9c33187910e16 0x24a445d88f10b8e 0x128c07780750302 0xa7432a4181813a) (w 0x2e3c52f8686850b 0x6e403a8285013a 0x27467c8c8103fa 0x309a04ec18101de))))) (q (q (q (q (w 0x171c2c283a11ace 0x27449488bb119e 0x342c2ca80ef0302 0x259c0dc409d9992) (w 0x276285809d19f2 0x1952077c1250d0d 0x1a7432a41258572 0x29d4348888c8303)) (q (w 0x13fc01341fd813a 0xf6c53a8431050e 0x19ec63684a9085a 0x33044fd865303fa) (w 0xd3411e80750caa 0x1a443458a7519f2 0x2f6407a4027813a 0x17f42798a1f0016))) (q (q (w 0x27ec1a6802701de 0x87403a8cf914a6 0x27453a86910d16 0xaac14e8a00804f) (w 0x19540fe80270bba 0x9e04e80750d22 0x2763158625047d 0x3042013c0270371)) (q (w 0x1cd443c40ef8b76 0x148c09f854281eb 0x65c1a581bc83fb 0x8044084197897a) (w 0x8fe33e8438847b 0x2f5a143c6370c8d 0x14cc351428986da 0xa662ff8744851b)))) (q (q (q (w 0x25f215bc4911781 0x11bc1e843058926 0xdb610e89ce86a7 0x2b5a003c00f000d) (w 0x139c3a043d18486 0x10e60288ca287df 0x21d2222c671198d 0x12641b8444b8af2)) (q (w 0x113e65480fe86e3 0x36a010c021006d 0x2fbc037403792ae 0x36e148825c80df) (w 0x11320c2c6090309 0x1a9c1b8425d888a 0xf3e24a83ce86e3 0x28a2222c011089d))) (q (q (w 0x9c35b444f88fa 0x26604c8a0e88bb 0x1076212841d0c1d 0x92c3f18d390c65) (w 0x129c5514425801a 0x163c092446b8b1a 0x149c40f41258d4a 0x2512237c2e513fa)) (q (w 0x3012241c8c905ca 0xa945df84918b22 0x133e2f388e08957 0x13c64008c73106d) (w 0x13ce255871d1a79 0x232427ac5e701dd 0x220c63983b111e6 0x1b3c47688ef0c86)))))))) (q (q (q (q (q (q (q (w 0x17ec34444ff8d22 0x1a4427945138d32 0x5144fe88f90e12 0x235c4168291140e) (w 0x1962279c8ed1166 0x28dc46484a7142e 0x34dc36d87950eb6 0xa9c47688f511ae)) (q (w 0x144c47a84f309fe 0x22cc36782e50696 0x14d429b889d11ae 0x9540dc8cf90c82) (w 0x144a279c45d0a2a 0xcf463744ff867a 0x93406987e68a5f 0x84413c827f06f6))) (q (q (w 0x261436786891866 0x33e432082a10676 0x6e429a85370d3a 0x308a279c45d09e6) (w 0x1a4438484ab0e3a 0x24b4148814513fa 0x243c12a8be5106a 0x229445d82e511be)) (q (w 0x23401e88528957 0x233c2328af1094e 0x4fc3a1870b15ee 0x110421f84430276) (w 0x26b45998b3d0f22 0xfbc23e8d31125a 0x3bc48d403d921e 0xec449385e5119e)))) (q (q (q (w 0xf43488c730d12 0x144c49484ab054e 0x31941028cf90696 0x243c28a85350a6e) (w 0x22ec45288f111be 0x34c0a7403d8372 0x9fc1ba837b022e 0x84467c82a1130a)) (q (w 0x319419e86891866 0xf429a85370d3a 0xf622e84f30372 0x34e45c89fd1065) (w 0x4ee46289fd1079 0x117401e852d0371 0x334448a403d8d6e 0x309c499866087df))) (q (q (w 0x12ae1a5851288bb 0x12ac63f86031305 0x14dc289ccf909e7 0x144c5f345538a6a) (w 0x6e401385370a6a 0x164e0a28b148a27 0x5b622e816d1359 0x171c4d9816f12c1)) (q (w 0x212c2c088ef07de 0x1e446688b7f0eca 0x1b6c14e834b163a 0x190443386cf11ea) (w 0x144c29a853719f2 0x2aa1f7c96f004e 0x358c33b8a310236 0x313410584110c66))))) (q (q (q (q (w 0x1774120829d1886 0x82e1a58cd08157 0x1a4443386cf0156 0x14dc1f78cf90c82) (w 0x6e428980270a6a 0x12ac5f940ab807a 0xc8a1f7c5350a6e 0x154c0dc40ab8156)) (q (w 0x1e9222ec86f004e 0x1e443a18465011a 0x1a44698892d02da 0x2c74617821b0d12) (w 0xa74120834b19a2 0x14d429b8c6519f2 0x21bc45d88a5004e 0x23c446f890f08fa))) (q (q (w 0x2ac0dc845d1252 0x1a4437840ab807a 0x30bc5e28d4a82db 0x33e434e82ab0676) (w 0x9c22ec5350a6e 0x6e2289cbe70372 0x9c289886f08ba 0xf635b803d0156)) (q (w 0x9e42a78bc31a95 0x1ac45a882410672 0x340434540ab8556 0x345222ec6990673) (w 0xb7422e85138a6e 0x117601e82cb0d32 0x153e253858d0cb1 0xa0222ec45d0371)))) (q (q (q (w 0x154e124827b18ea 0x12c3a582d50b65 0x1aac38c89f909a6 0x14d45da83f30bfa) (w 0x15841fa85b68097 0xa662ff81db0532 0x6c2012c3f50049 0x20b40d8c4a70b22)) (q (w 0x281c320878f1096 0x2d9c2e3876502fe 0x11f4272873685ab 0x22cc45b87dd1012) (w 0x1d0c4d98a7305aa 0x9b216ac5c70eca 0x960318537004a 0x171c16a879119e1))) (q (q (w 0x1644362426d9472 0x222c15386590aee 0x1b5c4678c51094e 0x315428784650742) (w 0x19ac3c887430e16 0x24a423e82f50b8e 0x23c448788bb1aae 0x165413687ed102a)) (q (w 0x75c012426d88ba 0x3e45cf40f781ee 0x332207cc29904a2 0xd2407b426d84da) (w 0x9b6136850a8533 0x29445698c990121 0x1e843ea880310e2 0x21cc2bc84e508fa)))))) (q (q (q (q (q (w 0xa64402409190de 0x21e404880f90096 0x218443688770c76 0x21bc433886510d6) (w 0x24622e803d04da 0x9b633982d70ce9 0x1fcc14cc1931071 0xa6446942d596c2)) (q (w 0x15a415483a1011e 0x5fc42b881b0fea 0x320406d82988553 0x19dc17182a90af6) (w 0x5fc42b82d509aa 0x1b943b289291036 0x1d0c04c89a30e16 0x64c41a409988fa))) (q (q (w 0x281442988cf01b6 0x190440a89270e7a 0x1b9438589a30132 0x11f434887650e86) (w 0xa66112860c8133 0x86634884910431 0x1cc41a286450779 0x16142f287690d12)) (q (w 0x233c07783a1140a 0x3be23e86910432 0x19dc57b84d503f9 0x110417182f105e6) (w 0x184c1ac85ed0bd6 0xa3c1158ce10b0e 0x190449380ef10a6 0x1c7c3ab8779084e)))) (q (q (q (w 0x1654348847d0132 0x1b9438580da8133 0x48400c40db8e86 0x150c37182b7019a) (w 0x660a280970d66 0x19dc4f882e30661 0x10fc00c84d509ce 0x18343058229044a)) (q (w 0x36c38f87570ef2 0x20b467f8283028a 0x12440c986551106 0x23241df8ce10b22) (w 0x23cc2bc84f5195a 0x203c3f288f111ea 0x165434880990f66 0x28c4593401987f2))) (q (q (w 0x117400c8d0c8133 0x1a44136866d0b72 0x33240e48091007a 0x2462af817e8033) (w 0x6e206dc1410a85 0x14dc34540198032 0x13ac274897e81df 0x14dc1a4868a8243)) (q (w 0x8664bf86108283 0x862112c24904f1 0xbd457742198886 0x9b65af81e08453) (w 0x31fc403829f14ed 0x2e9214fc603001e 0x1dfc49642a98afe 0xb5e34885dc85ab))))) (q (q (q (q (w 0x3e400688e501ed 0xbc6322829e81ef 0xb5c02580f7004a 0xf400c81b901f2) (w 0xb7429b82f085e7 0x6e407c869913ba 0x354a179c03d05e6 0x256420881f505a6)) (q (w 0x1a4433a8677155e 0xb82169c243060e 0x129c1e3899515c2 0x26bc66888cf131a) (w 0x24a449683450192 0x190467c890f1236 0xbcc0dc82d30486 0xcc600c82af007a))) (q (q (w 0x16521acc3450979 0xb5448743318662 0x84c5ae82e30c82 0x90c3d2819d011a) (w 0xcc417982d31182 0xf40dc829d189e 0x10b420c42d58032 0x130c0688ccb0cb2)) (q (w 0x2ff4626853507da 0x9dc17d863305c2 0x540b2815d02d2 0x313c4d782d50022) (w 0x176c121829d068a 0xf400c81b905a6 0x2aea068c33105e6 0x24742c0822b0bce)))) (q (q (q (w 0x246c45c88511246 0x3460688cf884ef 0x22043bb83450211 0x15e42f38643156e) (w 0x238c47088e71092 0x237c40588b111ba 0xb4c460833101a2 0x6412184ad0372)) (q (w 0x2a62068c2f3007a 0x3bc27941098d32 0x33e434c82dd068a 0x64068803d0372) (w 0xb740a086ce81a3 0x1b3a077c2cb0d32 0xb5c02580f7004a 0x1bd207bc0ef01f2))) (q (q (w 0x1ffc4ba83eb02b2 0xe6c4d98ab70b96 0x10fc3b289910ee6 0x1e443c989490882) (w 0x34dc47c859f0d86 0x23cc16988c1195a 0x23d44f688ef01ee 0x23b445981b901de)) (q (w 0x95406888d711e2 0x6601e84ad0032 0xbc2068c2a1189d 0x12c07c80ef8282) (w 0xf41ab81b90d3a 0x331412e404b8032 0x1a741808c5909fa 0x34467c40f7866a))))))) (q (q (q (q (q (q (w 0xbfc34485351866 0x6e434e83350d16 0x12e00c803d0096 0x6e427f82dd01dd) (w 0x6402586af007a 0x53a077c6490097 0x9761bd8375022e 0x14d461980d11519)) (q (w 0xcd434581410d12 0x12c47880ef0d3a 0x9f200cc03d0032 0xc9201ec033006a) (w 0x8440df404b8402 0x3be4e082b681a3 0x31e20dfc22f10e5 0x151a100c2490682))) (q (q (w 0x8be48887fb15d6 0xade2698c930999 0x2dda057c11d015d 0x180c0de42d3854a) (w 0x8be11788bc837b 0x20c443582e513f9 0xb5645088db116e 0xf7c1ee840d0475)) (q (w 0xbc63528c0685af 0x79a179c24f1645 0xbee31586230422 0x8d611a833704b9) (w 0x9764608277123d 0x19040ecc1d91235 0x2e142cb865284ef 0xad457f42ff894a)))) (q (q (q (w 0xcd64ca82e08663 0x2b448d43378502 0x21f2056c9e3119a 0x21621abc8b30c8a) (w 0x24ec46188770122 0x28b2048c92d1246 0x4a42ae43bd8b02 0x8061528200877f)) (q (w 0xa7a1efc63b119d 0xac44bc43eb9a06 0x9c6808b8e87db 0x9e00c81b90a5a) (w 0x10361a4834707d5 0x216c41e83051249 0x104647488d510f2 0x2b720e8c1d105bd))) (q (q (w 0x34c46e4419809e 0x9b613682e081a7 0xb7a003c007175d 0x94413642df83e2) (w 0x8ea21fc06300ba 0x14d41f5423b881e 0x116c1fa8c8c87d7 0x110666787a487eb)) (q (w 0x229c4558ce310bd 0x116e44b88a91086 0x117634e853717e1 0x11f6007800d0ac9) (w 0x130e19d82a110d1 0x1a7416e84ff1a29 0x348c3e744cd88ba 0x139e62283a9093a))))) (q (q (q (q (w 0x110c39e85010c15 0x233c493890f10de 0x5fc2808cf489d3 0x13a62748be70c86) (w 0x13ae42986411095 0x162c66488c109d2 0x3dc274c50b1282 0x139c2cb89a104a6)) (q (w 0x17c5c786890bca 0x117434e8d05067a 0x94e22a8633099a 0x1a2c1bd811713a9) (w 0x1a7419e83310462 0x2ef468a8117856a 0x11746228253056a 0x1a243f38d468463))) (q (q (w 0x1a744b3833b0542 0x3c0f7425388ba 0x1a7412982310a5e 0x32320f7c45d188a) (w 0x14d403083f10012 0x18622e845503de 0x14bc00585351355 0x11d45e98a5483df)) (q (w 0x176c002423188ee 0x13a2118c4550462 0xcc61188653093a 0x1a2408b85e50422) (w 0x2c15b833d0a5a 0x1f2c00984cd188a 0x94453d807f164e 0x184319808703de)))) (q (q (q (w 0x1fe22a869d08ba 0x2dcc34384f7046d 0x21c0f7807f0a6a 0x18cc22e869d00c2) (w 0x14d4638406188aa 0x8a03fc52f001a 0x1794108833117aa 0xcf45c78689022e)) (q (w 0x92c00884cd188a 0x18cc1278a7b048a 0x1174030807f08aa 0x10c464640238d3a) (w 0x3429a807f8d0e 0x184008824f0046 0x117434e84550c66 0x2e3c59d8bbc8047))) (q (q (w 0x18627784990a5a 0x158c2b0852f0465 0x21e011845d0d3a 0x3de34e80f71539) (w 0x7be2cb89a109d1 0x127416b820d0461 0x1794108838d03de 0xcf408b8689007e)) (q (w 0x311434e825308fa 0x3dc03084cd08ba 0x1fa030c0870046 0x115403085350012) (w 0x28c2004c45d0d3a 0x117434e800b0a5e 0x33e2004c0090046 0x1a74004853513c2)))))) (q (q (q (q (q (w 0x28c45938cf88013 0x2d4c5f484768047 0x115427c84150cee 0x18bc5f18cf880c3) (w 0x18c10e8c330046 0x19e41ca8b9a80ff 0x9746538765011a 0x346c101879104b2)) (q (w 0x2440c587270392 0x162c22d88c10bb6 0x9fc18e8283054a 0x33e41248425135e) (w 0x8c030868b0fce 0x8746198211042e 0x18cc00480630bca 0x11d2043c45500fe))) (q (q (w 0x176c00287cf04be 0x21c24e86530cae 0x8c030807f0c66 0x2b8c67c402388aa) (w 0x317434440238046 0x1eec45240238046 0x2d458d80d480c3 0x1e443cb86e50d96)) (q (w 0x12ac67c407f8fb6 0x14dc1a740238046 0x1a2a043c96d0d12 0x8c67c87110a26) (w 0x7245a589d28047 0xa942c5845b0a16 0xa143298655093a 0x17941938a0100ea)))) (q (q (q (w 0x134c07284d50d16 0x115434384310996 0x14d435e800905ba 0x12845c240b58046) (w 0x1a2c68080b481ab 0x16da011c0230a6a 0x208205acb4317be 0x1fc3b2881f02fe)) (q (w 0x309c191407f8f22 0x142c0e98a9100fe 0x11ec04684a11a1a 0x2d4166847108ee) (w 0x16e42e885cf194e 0x21c10a820f080a 0xb742a6800908aa 0x32e42fb8689064e))) (q (q (w 0x1fe01189dd0a5a 0x2c6c0bc8b550e3d 0x121c21085c10522 0x13c46358c5f09da) (w 0xd2c48a8ae307de 0x166c004845500fe 0x14b429b82dd0a9a 0x17dc344832713ba)) (q (w 0x130467c407f8046 0x277429b82dd00fe 0x301c67c407f8046 0x108203fc07f010f) (w 0x200400b82950f86 0x121c00788050fc6 0x2fcc6358c5f0016 0x323205ac34d0a6a))))) (q (q (q (q (w 0x195400582730afa 0x2d434380750bfa 0x2d648a8c73069a 0x3400b8581000d) (w 0x2c243800f100a 0x17946358c5f18ca 0x1a2c3448bb50a6e 0x1fc0048a7b016a)) (q (w 0x33e448a8c7315c6 0xa7a003c4550046 0x1c0a08345176a 0x8c67c827118e6) (w 0x225c12c8860800f 0x1fe2e38ab8801b 0xa7c005800f170d 0x5041f586870bfa))) (q (q (w 0x8c22a82f301f2 0x1d429a8512816b 0x33e463982a50caa 0x1e0118007016a) (w 0x221a011c49d1319 0x196205ac8ed0c8a 0x12841588373000a 0x302405282b10b32)) (q (w 0x87a07bc4a108aa 0x34208bc1cf045a 0x3232068c1bd1866 0x2ed421884d30112) (w 0x346347807501a2 0x115417e8ca7052d 0x73e320882c8283 0x152450885230241)))) (q (q (q (w 0x1d543bb851f0a8e 0x9414f41218886 0x45408c8472804b 0x1d944d9415182a2) (w 0x836501825c83df 0x9044c18b5b04f1 0x1f9c3474211853a 0x67410d8bb31802)) (q (w 0x14d429b800e842b 0x1f6418184ca843f 0x6641c482cd043e 0x5a401a8391042a) (w 0xa743198a310422 0xd667c84550482 0x211c4298aa110a9 0x1e1c4c88857109e))) (q (q (w 0x253c2c587910f26 0x1f9a108c8c1041a 0x66413f8279049a 0x14d429b86831a96) (w 0x1c6c30f80fa842b 0x132c26984fb0112 0x226003869908aa 0x23443fd857f0241)) (q (w 0x1fc440c891111e6 0x269c51c87ff0f82 0x3ee4a787930ee6 0x20d42c281450241) (w 0x243c47888cf1236 0x1ef43f688151252 0x11ec04483e301f6 0x253c4d380750cb2))))))))) (q (q (q (q (q (q (q (q (w 0x84415282151182 0x1a6468680350392 0x33e4004869b0d22 0x2fc13d4089800e) (w 0xd1412484c70fd6 0xa9410a80891996 0x115401a81c90422 0x1a646868cf90d22)) (q (w 0x22600480070d36 0x17c13c862f0725 0xf146a584bd0332 0x14d429b8683097e) (w 0x23b455088c881f7 0xed41ea864111ea 0x3ec03a8ccb0bca 0x26c2ea87931322))) (q (q (w 0x14238847509aa 0x19640e485770b2e 0x22425080f7054e 0x1a4422a88c10bb6) (w 0x1a6c34c8d0d19f2 0xc7a044c009000e 0xa3c40f40fb88aa 0xbcc5da80248243)) (q (w 0x96138834501f2 0x276c0cc8117194d 0x1a0c33f87a31a96 0x165c03a85350a6e) (w 0x1a6425082a70cb2 0x1c3488cf9004a 0x85403a40f988aa 0xd2c0de41178b2e)))) (q (q (q (w 0x2cc402e4199869a 0x1e0c0cc80d10f4e 0x13403b8a0d0786 0x65c34d80fb00a2) (w 0x9407c81170052 0x1c34c84550d22 0x290202ec00919f2 0x34622a85f508d2)) (q (w 0x9040ca87e90079 0x19640688b2500ba 0x1a4401280f9022e 0x1c34c8cf908aa) (w 0x1d4414a87c2807b 0x1ac37f87050062 0x31fa00bc01700d2 0x78c05e85a70546))) (q (q (w 0x5c1268b271802 0x1dc50683c30f06 0x245407d8051009a 0x1a6c00480d1007a) (w 0x3e408b8659164a 0x11543488089004a 0xc6003869919f2 0x1c2c01eca270f75)) (q (w 0x226457d882480bb 0x1e543ad805d1142 0x4ac2dc86610f22 0x2e6c26a8ca700e2) (w 0x934600827900f6 0xc740c5847f002e 0x26541268c0080bb 0x11a43e484d1002e))))) (q (q (q (q (w 0xf1448a805d1686 0x14d4341867f042a 0x45c32c80310a2a 0x9434c869b0012) (w 0x33e459280070d22 0xc604480f908aa 0x1a3c101834b0299 0x134c2d385a50b5a)) (q (w 0x11d43e78a0b164e 0x33e4012831d0d32 0x2422a80070d22 0x29cc05b405d8282) (w 0x1c042dc86f3175e 0x70c0ac81cb006e 0x1eec2958cf30656 0x1c2c36682571082))) (q (q (w 0x19943c8878b0eca 0xde0f2859b05ea 0x1fa034c94910d9 0x22dc57288b91a36) (w 0x1c40348037112e 0xfd42f284d501ca 0x4c3e48a4109a6 0x1741ca85f51686)) (q (w 0x9c434d80090282 0x193c14180f9004a 0xa940c586990b16 0x33e414e8455164a) (w 0x210a01bc0070d22 0x9642ea88a3021a 0x218c1e7883e80d7 0x1ac435886d1042)))) (q (q (q (w 0x1ec2d085b9001a 0x5c23a800b011a 0x1c43178561181a 0x135465384f70f56) (w 0x14dc33f87a313b6 0xc7401b85150a6a 0x193c14e858b0316 0x3e40188283054a)) (q (w 0x9434c869b0012 0x22459280070d22 0x1a44285845519f2 0x5a45d8400b800e) (w 0x1d46658a69189e 0x5e12480c4801b 0x1e4438580f70079 0xb143c98991102e))) (q (q (w 0x176c002847109aa 0x19642bb8cbf08aa 0x1f3a018c8c1093a 0x2c24e8455006a) (w 0x24201accf90132 0x24b449d89350bce 0x5c01a80f70062 0x14238800d0d06)) (q (w 0x127400484550cb2 0x230467c800b197e 0x1c34c86910bb6 0x5ac0b48336802f) (w 0xd1453482490aca 0x15e438580608063 0x8343d889490f22 0x22ac5e38876806f)))))) (q (q (q (q (q (w 0x24b446188591246 0x13540388037007b 0xea4018835308e6 0xa9c14e8035072a) (w 0x2422a88c1002e 0x127400386990d22 0x5e67c800b197e 0x1eac04d85610041)) (q (w 0x1154238847509ee 0x17c04d80e28043 0x8601083a907ae 0x1f3c126807b04f5) (w 0x1e24428403188ea 0x11b4486892b1066 0x1e443cb87650d96 0x142dc82f50baa))) (q (q (w 0xd44a488b8806b 0xf41ca857700d2 0x16944ed84d500e2 0x1402f85b9164e) (w 0x352c01080310752 0x14dc341867f02a2 0x2432c800d0a6a 0x24545928025093a)) (q (w 0x2c22a8cbf002e 0x1a4434d869919f2 0x4c2194005800e 0x12743e7805d07ba) (w 0x5c48a8b250316 0xa9c0058cbf08aa 0x1466080070c9a 0xe0c16b400d99f2)))) (q (q (q (w 0x22840a288248043 0x1b3436589d306b6 0xbd4332878b0f2e 0x21b42bc80688063) (w 0x1f0c422403590de 0xd401888971172 0x22ac4dd88768063 0xd646188591246)) (q (w 0x14d426980e50061 0x13541938071006a 0x844a98bb507e6 0x1934660800d072a) (w 0x24540028283054e 0x127465f8017004a 0x1a6c00484550016 0x33e400386990d22))) (q (q (w 0x1e3b78c02800b 0x2629389890e79 0x2d22002c0050d6d 0xbb4496400b955e) (w 0x4bc347400d90de 0xa6c13d40178fd6 0x3600688a48043 0x962ce897115e9)) (q (w 0x22e2018c3470399 0x20cc428892b0f12 0xa0201ac91f121a 0xde1a5819b0496) (w 0x19ca01ec1e116b9 0x2272005c6770016 0x219c45988ef0906 0x17e0a2882880bb))))) (q (q (q (q (w 0x8612080bb0041 0x1834305840112fd 0xb0a034c06d1346 0x1ba40e282e901da) (w 0xe35c80030da6 0x354a035c6eb0a55 0xf4c473406d962e 0x1e6c5d5866680e3)) (q (w 0x2204471884905ce 0x9a03ac8e71136 0x156a002c6b7000a 0x51c15940778bf6) (w 0x22668d885e80ff 0xa8a048c3450d15 0x1c447140998bfe 0x19fc340813880e3))) (q (q (w 0x20f4077813a816f 0x140c58540bb918a 0x31635386750ce6 0x34618886a90ce9) (w 0xac42508ca501c5 0xaac4f240e3814e 0x10b421b855c81db 0x88c1958b4481df)) (q (w 0x171c58989b281f3 0x23f426b890881f7 0x45e22383da821b 0x1432086c10d08c9) (w 0x1429d412b882e 0xf0408b412f8a72 0x4ba007c3a7001e 0x1a440dc4117826a)))) (q (q (q (w 0x2c2c1d684788273 0x5065b780a50cde 0x239a0a6c23d15d1 0x23f4484891709ae) (w 0x36e26d80da82a3 0x5a61db83bb1299 0x5ae38589fd11d1 0x5e42c385c709b9)) (q (w 0x65612781d08317 0x65e5af8c7705b5 0x22ca0ccc2e70ccd 0x6f641688ed145e) (w 0x265c58b811305bd 0x1a945fa83070cea 0x1ec22041cd8486 0x1364475407b8f4a))) (q (q (w 0x1fe20e8c8ed11f2 0x78645c88330b26 0x14420f1c7fb1179 0x104c2884203809a) (w 0xf342b982a8841b 0x1bec39689910352 0x5142a487570eb2 0x8ac2bf84430072)) (q (w 0x225400288848353 0x14a108c5210a2e 0x1584209838501e2 0x1ca078c23d023e) (w 0x15542ae82158232 0x8b6557812a843f 0x1b02118cc3901a2 0xcb429480b300d6))))))) (q (q (q (q (q (q (w 0x33e2035c0e9027a 0x135c4c9413d854a 0x8de2f383bc8467 0x93646685bb11a1) (w 0x1522127c3170ce9 0x2b2a128c145092a 0x7ec11c42538b8e 0xcfc19e8bd306fa)) (q (w 0x1a2c08c89d484b3 0x310a12cc25906ee 0x128c2cb425d8d22 0x348c61c825d04b2) (w 0x1a4415580d10622 0x4740af8bcc84b3 0x7d44f9805300da 0x19dc20b824317a2))) (q (q (w 0x2f32036c3070cea 0x10e208ec04d023a 0x2ab402983d100fa 0x105c1218011023a) (w 0x1f618386750cee 0x1f403684f9004d 0x233a036c3070cee 0x20d4494890f13a2)) (q (w 0x1b609c806c80fb 0x1a2a08ec29d04d1 0x57e1b18689086e 0x6d20fac4cf11c5) (w 0xb9412b80d308de 0x1a6c32940d384aa 0x34542988c70836b 0x110c26c86c28487)))) (q (q (q (w 0x231400288b484bb 0x85610a855484bf 0x212c4ff8bab0451 0x23e40e8882d10ce) (w 0x235c18288ee8453 0x9ce416884b1192 0x268213fc00511d5 0x58c2ef42978d52)) (q (w 0x6cc1be429b955e 0xa7e5f787b88367 0x2b2a0ffc1ff0bc5 0x53a151c4d9169a) (w 0x67461742a98bd2 0xa7460080630266 0x26c45d342b38482 0xfe40868594856f))) (q (q (w 0x23ba086c743091a 0xccc66242c388a2 0xc0422686a9082e 0x942162c0270856) (w 0x9c28d42cd8886 0x19d216bc5150672 0x28dc47a42dd955e 0x1d0c54988ee85bf)) (q (w 0xb7e32082df0eae 0xb7c174c6411191 0xb7e2ca82d709aa 0x233c221844f1991) (w 0xb7c480892911e2 0x220a16fc595004e 0x208c43e885d16f6 0x135416f81930922))))) (q (q (q (q (w 0xb14013842b00da 0xfe45b4859505ae 0x21743da88228327 0x64c1788a8885bf) (w 0x64a179c0270856 0x496013842b024a 0x191443387b51059 0x9c215806d06ae)) (q (w 0x4941ab82df09aa 0xb1416b819305e2 0x9c26a842b00da 0x64c17880b505e6) (w 0x10ac09c80270856 0x1a445194125804e 0x233c085891a8327 0x140c14d42c59252))) (q (q (w 0x2abc5b887bf047a 0x1a2c1b685fd085a 0x31425289671722 0x14cc1058d14818b) (w 0x163c15780c50a62 0xa6e32089008417 0x2fd20b1c163049d 0xb5e36a86a50a0e)) (q (w 0x28e051811f08e5 0x2e3216fc3411745 0xbce56582f1948a 0x8e217ec5331a29) (w 0x8e61bb837d041e 0xb340a284af0a8d 0xa140a58596859b 0xc0621b812e8297)))) (q (q (q (w 0xc0e34586890fd6 0x14c417e43078d22 0x9141238b7885fb 0x19cc5738674848f) (w 0x17e02f88ae863f 0x1e7c290800510f1 0x14c468a432390ce 0x82e105814a865b)) (q (w 0x19d216ec31905b9 0x282095c6770256 0xa3419640a1855a 0xc04344428d93c2) (w 0xa3603b828c8633 0x8d2154c1270551 0x4640f4423580c6 0x30ea027c0a9009e))) (q (q (w 0x2a6418d41e98d3a 0x103c1b782fb024a 0x14406b85030a0e 0x35e3528655023e) (w 0x27424e8019063d 0x14c0fc862b0aa2 0x19d408f865301ae 0x195200cc6a50ce6)) (q (w 0xca029c6a50852 0x4dc3444033817a 0x2f63148964813b 0x17342f084c50951) (w 0x195400c85d913e6 0xde206bc6a50ca6 0xfa438341f9867e 0x240449388a500c2)))))) (q (q (q (q (q (w 0xbee3de88150fda 0x219c4258bc71165 0x2d92196c6410637 0x227c412817f0ece) (w 0xcb442f88431142 0x29f4196889b0663 0x1a2428a85e505f6 0xaec3d4834d1776)) (q (w 0x8f426a85b903f2 0x46408989590bc2 0x17644f985cd132e 0x4bc2fd896c83f3) (w 0x11ac0fc82fb9a2a 0x17840dc80bd01ae 0x195400c85cd0bb2 0x1a1a029c0530d4a))) (q (q (w 0x195205ec689026e 0x14e02986a5027a 0x79c0928c0702bd 0x19541b2820f025e) (w 0x6e43448687017a 0x17844f980530c2e 0x642ec85cd0d4a 0x2dac17e8bba80a7)) (q (w 0x7e6352808681af 0x233a045c08b16f1 0x15aa199cbc713ee 0x1c34457895f0b12) (w 0x5e468582570666 0x72433b82e317ea 0x190442943339962 0x332419984ea866f)))) (q (q (q (w 0x194c24e82830b72 0x644cb8677062a 0x7e435280530caa 0x218418288b08667) (w 0x2e6441f4305904e 0xcf640f88491096 0x297422989f71135 0xa0c1ef833d060a)) (q (w 0xc545fa85b91432 0x64199867d132e 0x19dc1718cb103f2 0xc16352865500a6) (w 0x19f418282a71569 0x1c42182c6a50caa 0x10445c580d700ee 0x131435282bb0952))) (q (q (w 0x19dc18a8cb1060a 0x7e400c899700a6 0xccc35286530caa 0x3340d2815a8577) (w 0xc373825b038e 0x2c4059839b0e2e 0x100c26b87070e1e 0x307c0b58097028a)) (q (w 0x3d409d81790176 0x20f4462885b11d2 0x246447d8937115a 0x1ff440e8879124a) (w 0x8cc46f40038f9a 0x5e44878901106a 0x2d9442440b1978e 0x2c440f884d109e))))) (q (q (q (q (w 0x2c6069870f0d92 0x2c6058832d10dd 0x2c444d83311149 0x22d40bc82328163) (w 0x22dc43088451162 0x1466480b1104e 0x4042e685b90006 0x11ec14182e317ea)) (q (w 0xaec2538bc90666 0x265c33b83150ca6 0x14c65886550032 0x22ca001c1f90d4a) (w 0x2274476882d065e 0x19f4519863d10ce 0xaec5e484a70006 0x19dc18a86530666))) (q (q (w 0x265c0298bf51962 0x20b2001c6a50032 0x9cc433401996ca 0x1a9416b89a880a7) (w 0x1a942a680268163 0x34e14d88ea8177 0xd1413d81350c41 0x3d604882a70492)) (q (w 0x17e417d836d0041 0x79c18f840f0c4e 0x163c12080770c3a 0xac41f680bb0006) (w 0x863528ceb1962 0x163409dc2e9119d 0x8467c415b8006 0x2292010c1b908c2)))) (q (q (q (w 0x246c45d88530342 0x2a9418f416b90de 0x190402e41a18cea 0x16342c7802102d6) (w 0x33e2010c15b0006 0x6e4352802101ea 0x73413b80528043 0x1184001858d0b1e)) (q (w 0x1904029405d8042 0xbf425489bd02d6 0x1184001858d0b1e 0x1dc02e802102b6) (w 0x1c42010c1b90d4a 0x1dc010861912ca 0x33e40dc80030d4a 0x130c2fc81168043))) (q (q (w 0x33e44b386a1051a 0xc2c786a509fe 0x175a010c1b90042 0x1c4406b40538d4a) (w 0x88c113405d9716 0x6ac21d8b21073e 0x1bf439786df0ada 0x1c34383851712be)) (q (w 0x243c01c817900d6 0x20d445d88f10f76 0x2544aa40d790a6 0x7941cf819100f2) (w 0xe640d389e70196 0x1bf437389f30ada 0x1c34387872512be 0x5e42dc8495028a)))))))) (q (q (q (q (q (q (w 0x23b414a80390a4e 0x1f94425882d0636 0x190445987b3101e 0x72466481b901ae) (w 0x15dc0dc807700ba 0x33e457180030b1e 0x34c0ad80530d4a 0x342c01085950176)) (q (w 0xc05885948007 0x842ca40038042 0xf2a001c00312ba 0x159c10c80218772) (w 0x1a242f2860b0b92 0x95c1758adf064e 0x1c2c39689910d96 0x1f43ab87590ebe))) (q (q (w 0x1ef41e4890f0886 0x24a42c287ed102a 0x22ec14882e50916 0xdc45de4053906a) (w 0x22ec035800300a6 0xaf453d8901106a 0x1761f383e480a7 0x1ae005822d0341)) (q (w 0x1de2fe85ff1a29 0x209c43084bb1169 0x209c45784931162 0x13c03940799162) (w 0xa5441f404f8152 0xa44422407390c2 0x2082039c0730526 0x1ce03988270242)))) (q (q (q (w 0x22441f88cb10d9 0x4a4054408990e6 0x10b410a404f809e 0x76446f409581de) (w 0x23f415b89fe8153 0x25440c587908163 0xc2c04080fc8177 0x156410b8b5d05c2)) (q (w 0x1a2421b87eb0c0a 0x20612483450122 0xb1a06bc185125d 0x123a07ac23f000a) (w 0x1455a4121855e 0xdd40948bd282b7 0x192c0b1416b86fa 0x220a0b1c3170ca2))) (q (q (w 0x15ba0c2c8870422 0x2945be418b9626 0x6964e482568323 0x195a0d3c6910ca5) (w 0x142455641ab8942 0x27cc33941cd8cee 0x7660e6830909c6 0x12dc082838112a9)) (q (w 0x14c461941058972 0x1a6c34586890a66 0x244a0f3cc4f068a 0x1434d890509b2) (w 0x846052827483f3 0x241206fc04101bd 0x83c6664215800a 0x145c10a836a841f))))) (q (q (q (q (w 0x83c1bb42158a7a 0x33b446f420f86fa 0x1a242ff82fc8447 0x22c2113c69b0d16) (w 0xd34121407580ea 0x20c060422d98e6 0x30634e89848107 0x1a2c2fe833f1a29)) (q (w 0x8ce34e852f0d0e 0x26211fc641119d 0x2660338063025e 0x90e34a80951721) (w 0x1c20d4c2950351 0x1c646f889b03ea 0x233c49489d71175 0x2fa12dc853106a))) (q (q (w 0x4407e40bf8022 0x3f600980fc8023 0x2de2009c01301fd 0x11645bc4085810a) (w 0x26e04d8b7881ff 0x2de2079c0f316f1 0x115c07f409f813e 0x9ce12482de81ff)) (q (w 0x10fa090c2450241 0x91c18640f381e6 0x9d62c082d0848b 0x96200bc131002d) (w 0xc18342598006 0x96e2c5825a84ef 0x92040c0050101 0x6c08240258b36)))) (q (q (q (w 0x41607f86328037 0x1a2a149c6910d11 0x128432c42b785fa 0xaf634d82fe8577) (w 0x5360e6814d0de1 0x19720e6c699180d 0x8b411342c78942 0xb460b78a14845b)) (q (w 0x1bba16bc133017d 0x90413c89830266 0x4b407e4133853a 0x4b400840fd9a92) (w 0x16fc47740fd81fa 0xb7e320812d91e6 0xba648d85bf124d 0x163c06f42df85be))) (q (q (w 0x37e3578ae3058e 0x259c3508437022d 0x1abc15082350986 0x128c2c881b4846b) (w 0x16f426f82c2858f 0x235c00288eb08f6 0x232411388f30932 0x30bc67c42eb8946)) (q (w 0xbac47c82930436 0xb7c16142eb91e2 0x23c4161c4df08f6 0xbac47a800311f2) (w 0x1447584a31192 0xbae113849911ae 0x16e404b8b8111dd 0x15fc175867310ce)))))) (q (q (q (q (w 0x1a2c47a82fd0a96 0x11ec34d88f90006 0x126446b84a31192 0xbae47884a5105a) (w 0xade34d82cb056d 0x235c47882c305d5 0x128c00288c911d6 0x1904165c2270932)) (q (w 0x1a6c1468cf885d7 0xe845368668851b 0xb9c174c91b05d2 0x24b4113828d1176) (w 0xc11188df119e 0x12642518d0b000a 0x24a2146c2eb08f6 0x246a146c28d05d6))) (q (q (w 0x30bc43780971842 0x19cc2dc86451116 0x1a2c17e854b0436 0x233c46f88350526) (w 0x129423d869b125a 0xa3416584990946 0x19a217fc2cb0c82 0x2ac171825b0df2)) (q (w 0x86c69a868d04d2 0xacc0ce86ef00ce 0xf1c0b781ad02ba 0xa1414e8241135e) (w 0x141118cf9185e 0x126425184a50d36 0xbfc32f828d0c12 0xbfc14685bd05d6)))) (q (w 0x2ae11382eb124e 0x237c111800d05d1 0x197c0558641119e 0x128c23d800505fe) (w 0x3616582270932 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16980582641),(2,2089179),(3,13614206093635862962250),(4,34156102462244348481675305),(5,633901773527696444696206721204),(6,9408960997608708882618),(7,70125261608049452212535432),(8,981874339568910491),(9,981891933634003099),(11,1148549862079586459),(12,102764302914341084959776821),(13,3858156880803727915336147895655687836254994438),(14,2048733840631423137338152290746374),(16,812120101089538254818597478468),(17,1121513418693976233),(18,72540161358351517690183740),(19,16711901396),(20,13423018121),(21,10256777044239291965461),(22,10846928735012546469922),(23,12027664488512367419458),(24,9408686257138100986029),(25,873798943896756375),(26,792354168956826382205434232892),(27,1148518522038804630),(29,12396644407632502292552),(30,631420149132809441467375648930),(31,11275534473),(32,13423149193),(33,131954281685163),(37,9298226471827102138524),(39,42540164200562305365154600222895628440),(41,191585238111964292806219318516577460918714481800339509),(45,14942214005766452543494),(46,17780270328602092265278209970992627716),(47,7379562404181669642273),(48,11364059142800201285734),(52,33618328939120426248582795625334703794142251810822),(53,42540427909028981088092318643611189428),(54,139104932552885),(55,484580037182980160021047407897793823842332),(56,5111761502069060661103112785559636),(57,864790095777169465),(58,41875550170474338356722951415113941076),(59,140203773485214),(60,41875103957465476092991803716981489720),(61,524942193923226597285644402839),(62,7140002459411470252413326398783553),(63,77378373754329416634458265),(64,77380661434356521877594295),(65,124257028997271),(66,116011497177239),(67,140754200436905),(68,39880734556759479782548749455943278644),(69,63475763668198435427893396),(71,11363487116369768685587),(72,1153061707239088311),(74,5192888661883874720884848080437400),(76,1148547112629625007),(77,959373384130699413),(78,1153061708313125023),(79,959373385405841557),(80,6936791016167085154457),(81,7969952822024561991833),(84,7822320306145646018662),(86,13423149161),(87,995412077962264725),(88,37222805972195599452026996823521927188),(90,15033876576),(91,77682892826165798889537686),(92,873798943896707223),(93,4612194980714980483113),(94,140754603065503),(95,89620802109591),(96,1148554808674230455),(97,131957099847791),(98,23386869886714391759423286603996098741028729053365),(100,4612194980717128228937),(103,129661463554730484422074441),(104,1139547610761666741),(105,1785946),(106,1153058408100077721),(107,1144042956669198447),(109,106389051217826065684865049),(110,9187469457737460916377),(111,75264524561030878875525273),(112,15704342631),(113,9187437914944326279304),(118,9187437921543006863517),(119,9445809449759787311264),(120,1058467421688979645),(121,8633950029289935356063),(122,219),(123,1121516718034165913),(124,96717644530287048156061721),(125,4612194981816908087332),(126,119857237680279),(127,14295916706),(130,124259109585058),(131,11806208975238511067165),(132,1148554810351853737),(133,34155881083317010591031369),(134,127248740682379047778975764),(139,123160269275287),(142,9187325326054764462228),(144,1121495824360300692),(145,1072084487135500449676905406486),(146,9187487476534151176361),(149,77380587516763741741351068),(150,128651249950806),(151,123160269275294),(153,9187356851252155957400),(156,17249050873),(157,1638472),(158,16711622825),(160,5213205741061959925201284885790873),(165,633901773859764862368917921960),(166,1153060608600088757),(167,1008894837821505688),(168,1135030266031145053),(169,1008911880453062808),(171,13134568226422339723299),(173,1794230),(175,9445881497456609804470),(176,15704965226),(177,5132066194291372570978332127232152),(179,855787295844130979),(180,17115291237433247915540746219387142148),(181,633893008114343298656281952408),(182,9408979025202566103221),(190,10773132750418941878306),(191,13134568225872584024105),(192,1148554809747972280),(194,123157516902454),(196,94569275629730),(197,37782916828106974120345636),(198,2081016),(200,4543794605697329732208096439378056),(201,1157564209166975060),(202,846779545894019226),(203,623979815249778180857485541525),(204,14020088505352482988091),(206,95668787273890),(207,7822320306141618995252),(208,5192923327529594511459018358603956),(210,4612100382582213353508),(211,1148557009912398040),(212,2292167330180577269163892404461593),(213,1153058408100200601),(216,136902687924377),(217,633895727164397243246023319712),(218,1148554809748234456),(220,254),(222,871577494587040455893816377430),(223,1080992565509857332),(228,1474612),(229,1342130966160039973),(230,1148554810351870121),(231,10201391128),(232,1135030266030170198),(233,1491046),(234,8265096218101628436561),(235,1058450378587398298),(236,1153060608600088763),(239,4787230559942928534560860313845922),(240,3894683203539528164647766107848792),(241,8634085138375918829601),(243,9408960997606695567543),(244,1148554810150625467),(245,1148539963321016431),(246,128452353101016640017219620),(247,15532721522146183782436),(248,11476992165),(250,8855491114249071943764),(251,309514329630070912962005499929),(252,77682892871245773346308189),(254,106389051208817217095868447),(255,1135039063399170213),(256,1121499123834806441),(257,9298167940976811278509),(259,37783101282031965806698569),(261,348491518001472827187527516541057955717301),(262,9298167940976811221148),(263,633897842784581568847011946656),(264,959367338091905177),(266,1080925489730412631),(268,275380615581335613240420343180608564062020228350001156),(271,633893310382795284248077254808),(273,1135026967092707421),(274,855786745887121574),(275,1148554809949561022),(276,41875225666772332959743962790685753409),(278,9445881520549239988407),(279,58490900172264820419688050061491290200),(280,42374274431840601068807516024854814901),(281,1148554809949536449),(282,631424684560154506824368062616),(283,111225344855154132972478505),(284,633897842784581568847280406688),(285,1080987070704001230),(286,15906611389),(287,13422485576),(289,5172640914601323041108598004629656),(290,7158165462447820128407),(291,13020602547),(294,1053952271551668296),(295,1153060608666935469),(296,106389051208812818109833241),(297,14020088508101866299483),(300,77078356174458320194019496),(302,309519166034519324155938824265),(303,105561572720704),(306,14020088508102268690485),(310,70729171052474814881349786),(313,1058448729051619482),(314,309519165960727843709569638441),(315,9408979025202499027134),(319,17113497686),(322,1153058409375260853),(323,1751969531125481526),(324,9334921801040624099485),(329,1148557009912447166),(331,1139547610493231285),(332,111225344864161882050142255),(333,14630469719),(335,195720318353413),(337,4612172460519766843466),(340,67706635115487758793244823),(345,9187302806956243435679),(347,9408961006405338775739),(349,1121523864859771033),(350,9408961005855583043737),(353,579421527223422001508076134473),(354,72542928333927728917741653),(355,1148554809278275753),(358,58488323967009384977272709015541391385),(360,1121499673590669349),(361,1121515067961434281),(362,762638771867976949219611312224),(363,105014300442775),(366,9445872508402115453085),(367,15704498285),(372,579393721080971096401182793788),(375,1153061708514443471),(376,115154353719353834746863689),(377,309519165960682801667727089737),(381,9408961006405271797918),(382,140202833862830),(384,131406673731742),(385,9445881515601370546366),(391,911196413097193790069055168536),(393,11585118262331840045098),(396,9445881506804539048094),(397,475423382946061138031918366779),(398,1135012671898730676),(401,98962556837940),(410,7010605019007892521111),(411,11275001896),(412,140754602934459),(428,9408681751889541669027),(433,932350688801276086),(435,68010268680583499793031353),(436,1153061707239121071),(455,981900731069595851),(459,31606021166182012653198222890172974050588663791620),(462,12544348968460132917321),(466,1459212463790161989),(471,112163609419970),(472,1153058407294886041),(473,309519166034519324153791078441),(478,111225344864161881983033385),(479,77379554490087314971680927),(483,64079857656643871470452887),(487,279804977834532940315026071577),(496,8560262143732711194760),(500,562164749229097569010686127702842412154884),(508,1835104),(515,107599010113662765448470569),(518,140201558532283),(524,1135019818925662388),(526,13577312604388126744624),(531,16107044951),(532,16711622837),(546,76472601789873624123146395),(549,37783101291044111387164719),(551,30528956023495086865776713),(552,32644797613788317690273865),(559,119860996235427),(576,1966192),(582,123159531028569),(584,1153058407294886057),(587,1071985916682657955),(589,1058450378654703779),(597,1148554810351870127),(608,77380661380294631497326750),(609,77078208348276662318989462),(612,9445872506752915439803),(629,1376296),(634,34156102471271341496115273),(642,139103322218668),(645,2064508),(653,139653010899039),(659,11363649248705535975465),(661,11584848046354197815322),(663,1153061708111552687),(679,1121528811856789657),(681,75262642876032423065501846),(683,16912924796),(684,633902376736029476273035395222),(685,1153061708312797359),(709,131954818482281),(714,1736788),(740,111225344864159682825822285),(741,111225787599531549473120301),(745,139104127639708),(768,14020507397294648033377),(777,111225344855152482161532969),(795,121),(804,2080854),(859,248),(861,32644834507274265884655636),(863,14499483139698522718212),(867,128457112599709227147665456),(868,3514709),(869,3547457),(870,3383611),(872,8781708649255677542556),(873,14315015698961427202052),(874,139101912670395),(875,250089580155203019694128889862),(876,14351918195407746891782),(878,14610172612439680614406),(879,3383643),(880,3252503),(882,3449113),(885,3416379),(886,3416411),(887,107212988154007),(888,1153060608600146101),(889,3252517),(891,3252519),(901,3449141),(904,1148531167496429742),(905,1139547610493231287),(917,3252551),(918,3449161),(929,3449173),(931,27808503967444253914079257),(933,1135039063399309484),(941,3514721),(946,3449189),(950,3449191),(952,14020606465495427686492),(957,3023201),(959,37782916796574081288208404),(960,623993719557086362710129983644),(962,792349332072929287970629664830),(964,96717644530287597978984473),(966,1603372184301797477),(974,77380439906773007249899525),(978,6789217068525479542932),(980,1148521271623344282),(983,309519165923807309774526521385),(986,29319919527918514207105049),(994,869297544769233046),(996,76171182144862936817508547),(1000,623989487689483388551901577412),(1003,1008926171687845981),(1008,1053965465691218016),(1012,129206912049330),(1013,131957436268703),(1015,139654084812959),(1030,37783101322570960462118960),(1076,7010591510958058045590),(1085,4612172442925231693850),(1087,864793395117137981),(1096,2031798),(1120,138554573144173),(1147,1491030),(1150,1008926177526521949),(1155,9150593986731625611357),(1157,1139547610694721729),(1162,9187537010080792092840),(1185,1153058408905498777),(1187,4612167960768899743804),(1188,4612194982366664163396),(1189,136905372819678),(1192,14020088508101866037301),(1201,8154316667325106069658),(1204,140754468577483),(1205,8634085152667758051421),(1211,140204444467393),(1213,623992812530671267157087068330),(1215,18776927656597554358921924727409786884),(1216,4612100382032457539620),(1217,1121496924677259414),(1221,140204444418241),(1223,140754200232117),(1224,3481969),(1226,10403119255),(1229,5),(1230,9408708773487305867414),(1231,1148524020133961878),(1234,229256563753020),(1235,3416445),(1238,1711436584052072507),(1239,1121500773102297238),(1241,13134644792563942072356),(1242,855787295844245658),(1245,279804976653797196712353636393),(1246,1153058408301519029),(1249,14020088499305101877301),(1251,195720049893381),(1253,1153060607593291957),(1254,1121523865061089461),(1256,871543943390403563851205845017),(1262,1148554810352296158),(1263,1153058409375244441),(1264,1153061707239137463),(1265,109962437927013),(1273,139103053717676),(1277,1153058409375260825),(1278,11363577191111565156377),(1279,1711436584052072501),(1281,864790092891062333),(1284,1135019818925662394),(1285,98966449619093),(1288,111225344855152483302449200),(1289,111225344864161882050404425),(1290,1121499673590669476),(1296,1153058409375244457),(1297,9187302805307043135638),(1299,8855301945476361724007),(1301,12544240884268300673097),(1308,16107044967),(1310,14056927951404959334480),(1311,140754602672239),(1313,140754603065407),(1315,37782510954696409776357408),(1316,1711436584052023349),(1317,77380439803184168507408544),(1318,1387212592837468196),(1321,1148557008100139191),(1323,3023169),(1325,77075957818478072257888408),(1329,124258908299445),(1337,13134590746619634556996),(1338,1148557009912447198),(1340,31435797966662797806305316),(1345,1153058408100274329),(1347,14227791956),(1350,12214657110),(1356,1153058409979224233),(1361,1148554810352271576),(1364,1076488965346123938),(1366,1153060608599883932),(1368,1040486),(1369,2080870),(1371,111225344864161881848815657),(1374,123159932862559),(1378,633895727164406250445278077088),(1381,1711436585126076507),(1382,15121510078609214046209153087049875460),(1383,1153058408301519001),(1384,14020088508102268952667),(1385,1080992565509873716),(1391,96717644530288698228908057),(1393,1153058408100192409),(1396,1153060608667197621),(1398,9187379370342488735798),(1399,96718234970215894344867865),(1401,1076482920313839767),(1403,30830486434547406045691932),(1408,96717644530287048760139807),(1409,824258248953856148),(1411,27808540860932401333182484),(1412,29319587364915352709799961),(1414,6641512467009475346465),(1415,1121515618521759768),(1424,12765583799854018551837),(1426,129206710624419),(1430,2892123),(1433,309514329740872988889262284853),(1434,309514329740868485289634914357),(1435,136903694680169),(1436,1008875043591921760),(1438,309514329740872988887852949536),(1441,13624737989),(1447,1116961435118608493),(1451,8117526774614708134039),(1454,1148521271623344298),(1455,855786745484386458),(1462,7859159753297432559769),(1476,1121520016770474165),(1478,106389641527147773230243913),(1483,1148554810150625470),(1488,8707921672959430025378),(1492,1711436583985127484),(1494,37782916652445147639250992),(1503,77380439942807852724715672),(1508,1153058409979584713),(1520,995399983804268701),(1525,106389051217824416216391709),(1526,122609707712663),(1527,1603340847951945733),(1533,8744675526429528965284),(1536,6789226075724734283926),(1538,1153058409375260841),(1539,1153058409979240617),(1540,8117540287063797440665),(1542,124808261599429),(1543,37782916823603376439337033),(1548,13134644789265474297892),(1554,13577312604388730855503),(1555,1711436585125814331),(1556,1121523865061089433),(1558,94569275646117),(1559,1121500773102297254),(1562,64079857656643871671869592),(1563,1711436585461653596),(1564,1148557007965921461),(1569,9445854494000049094809),(1570,1148554808472903833),(1571,1711436585125765173),(1573,7859128224800700661913),(1574,64079857665652720261169304),(1575,1148520721666203814),(1578,12544348973408069525572),(1579,9408708772937415934118),(1587,72542633483275518738087989),(1590,1080995317913600191),(1593,1153061708111470767),(1611,1878069771338784859),(1616,9298154414233064259749),(1621,7121285486749557342374),(1622,131948845293654),(1625,96718234970215894479085593),(1626,1053904442527359062),(1628,1148554810352115913),(1630,8744675525879773077668),(1631,1121513418693992617),(1632,136901614297225),(1636,100),(1637,1148548761762881719),(1644,37783101286517421411573801),(1647,14020088496006164389941),(1650,6936804533563641110676),(1655,842270998262964375),(1660,182),(1663,123159530635353),(1664,17114325179),(1669,1523770),(1670,1572928),(1671,1121528812863496375),(1673,828762948898160788),(1674,13825851550),(1681,1148554808674230453),(1690,106663500767381),(1700,106663500800151),(1704,14020390289414376366172)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1851744 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ae12483350ab1 0xbf4298821719f2 0x1a2415b868b0fd6 0x129434d8227001a) (w 0x20d2113cd01001b 0x161432086bb012e 0x88c174425b8742 0xb9c32088cf11be)) (q (w 0x342c0028d0d0a16 0x9a62cb82848447 0x1264251847b0445 0x1a6c116833b044e) (w 0x2a2111c00d19f2 0x88c001814b094a 0x1264251869b19f2 0xa443a340a98c82))) (q (q (w 0x20a4457886305ca 0x246c2dd825a8297 0x96e32089271252 0x52c12d81bf033d) (w 0x3140058a8709aa 0xc05482a50caa 0x8b41a582fd0446 0x11ec34d8cf90676)) (q (w 0x3424c84a3094a 0xe5a054c2271a16 0x12c425981c5038e 0x14ac15f846508ce) (w 0x1c3c36686df0d92 0x25c17289fd0e0e 0x1f943d9880f10ce 0xa14001820a818b)))) (q (q (q (w 0x22cc11688f3018a 0x235c252882d0676 0x128c464800511d6 0xc9c1138d0b0152) (w 0x1a6c23d8499001a 0x3416188f8801b 0x128c464869b045a 0x126446b800511d6)) (q (w 0x3667c80a911e2 0xbf429882170155 0x24434482a70a66 0x2a634d834503ce) (w 0x2264308ad30111 0x2ae343855b05f9 0x23cc47c85bf0635 0x1ebc42940c591e2))) (q (q (w 0x12043208927125a 0x52c04488768297 0x33e434d80aa8113 0x67e04480c48297) (w 0xd8a0dfc69b0d15 0x342c636819f137a 0x7161168cf8833f 0x52c0df8cc9033e)) (q (w 0x6d42bb82c71792 0x1a6c00686570506 0xe544a48556833f 0x36426a848107b2) (w 0x3bc21a8555043e 0xd1420683490892 0x6fc0a58cc9033e 0x15dc34d8bc90cae))))) (q (q (q (q (w 0x6fa06cc00d036a 0x250c12140ef9a02 0x1a6c63687eb06c6 0x36407781c5001a) (w 0x52c0df869b1792 0xd9c2248c6c81b3 0x8cc32b8bc90d16 0x52c006869b01b2)) (q (w 0x3be006898a81b3 0x19d20cfc2c709d5 0x15ac2dc88c1149a 0x13aa0dfc70b0eca) (w 0x17fc2fd81bf02f2 0xb1c0a580d905fa 0x195c14181b50aee 0x6fe664869b001a))) (q (q (w 0x249a054c0a919f1 0x19043f6881500ba 0x39c0748cf90f3a 0x141425c84b703ca) (w 0x342c044800b09aa 0x81428a8cc90152 0x36417e85ff0bf6 0x15dc16380ef0296)) (q (w 0x3432b8283036a 0x6fc3a782550d36 0x342a005c0050536 0x23cc47a80a90012) (w 0x17fc664800b1166 0x52c06c82fd0bf6 0x263a005c19f01de 0x2c0e4869b001a)))) (q (q (q (w 0x6d409e85968017 0x17ec34d800d0cae 0x176005814b05fa 0xad402780650129) (w 0x2c0a582bd0b2e 0x1a6c0068657036a 0x186c1df8d148017 0x1a2c10e800b0bf2)) (q (w 0x3434d81b500ba 0x16f413a400b8296 0x13e08780fc801b 0x97a02ec2410239) (w 0x65a044c5170a42 0x35c49e40959416 0x24ec2f389348153 0x12240fe40d9925a))) (q (q (w 0x348c41a86d91176 0xe9424e82110e52 0x145c3bf82a311be 0x13643f688150792) (w 0x285417180051202 0x90414e826b011a 0x94c3ca875b11e2 0x33e400289011236)) (q (w 0x101c60c8ad302de 0x94c4a487910eca 0x2c48087e109b2 0x24bc48d8853000a) (w 0x15dc2f385eb0bda 0x230406c80c30b22 0x23843bf88f281cf 0x8ac3c488370422)))))) (q (q (q (q (q (w 0xb8c2c88855117a 0xa74689808d142a 0x127425383c681d3 0xa7407480c1133e) (w 0x5bc43881610482 0x1d94365856b02fe 0x1f8412987910f2e 0x2154002800b1206)) (q (w 0x39c49b891d124e 0x36406185910aee 0xcec5cb40e79182 0x39e073848081d3) (w 0x3be46785e711a1 0x1e543ad8b8d11e1 0x2c3f08acb09b2 0x3bc460892f1202))) (q (q (w 0x382087c0c301b2 0x3d408780e18bce 0x6a2073c0e70902 0x38c0c8410f892a) (w 0x2e22071c2b10942 0x26f4035411d8932 0x1a4400580f50952 0x214c00488ba80d7)) (q (w 0x22f2004c4810bce 0x2449888551376 0x260a004cad300e6 0x31340c48c2d017e) (w 0x26f416e849d02c6 0x2f42cb8009053a 0x342c348833b064e 0x39c2f28293068a)))) (q (q (q (w 0x24742f3891e8013 0x26004813d9236 0x3bc070805311e1 0x29d4348833b0a2a) (w 0x179414983451a16 0xd140358ad30902 0x4f42f282930676 0x2fc2b28a6280a7)) (q (w 0x904511813317da 0x2ce05981228297 0x26445908a1112fe 0x1d543ac875f0dda) (w 0x23c441a814500fa 0x20543f689011176 0x3bc3f080e10f7a 0x6b465e83fb0902))) (q (q (w 0x14c57485b90296 0xa94035865708f6 0x3d42bb80090922 0x29d419d85150016) (w 0x106c14983451a16 0x1a4405e855b1a2a 0x237a004c5e501ce 0x110c48088f1089e)) (q (w 0x3bc3f080e11236 0x1204571800b01ea 0x39c34880090762 0x7ec0b540098152) (w 0x234a029c9f3047a 0x179c117406b81de 0x7d446f40a980fa 0x22f42f388ba81cf))))) (q (q (q (q (w 0x3540294123917e 0xabc1188c3901a2 0x1a4400580f504b2 0x30c0048cf880a7) (w 0x58615581808297 0x1f8407380c90279 0x9944b540e78016 0x179c480416393fe)) (q (w 0x5ae3f0896b09b2 0x120409180bb0279 0x33c035413d90a6 0x180425385170f2a) (w 0xac415d865911e2 0x5ac3f0814b15a6 0x35c00289010016 0x120449385bd0186))) (q (q (w 0x52c15d80e680d7 0x33e061848101ae 0xae406781b101dd 0x1ae240806b027a) (w 0xb8c07283451369 0x199c25c88a515a6 0x269c376819902c6 0x19142a1888b0eaa)) (q (w 0x51447884890a2e 0x24042de806b106a 0x1f84002816b124e 0x120406180d70016) (w 0x384240406b8246 0x222c3228cac819f 0x33c493806b01d2 0x120406180d70bca)))) (q (q (q (w 0x33e38981d280d7 0x237c3ad849d0151 0x342c3c28b090e46 0xa4c1938a750a2a) (w 0x48c41a865308f6 0x1ac06c8691019e 0x2c2f2814b0fc2 0x2b4c061848101ae)) (q (w 0x2a404081d28153 0x35c03580d90d22 0x4ba054c0c30902 0x2a4036829d02be) (w 0x195405e800b019e 0x36434885e514ea 0x120406b806b0296 0x27ec67c40a98186))) (q (q (w 0x3640a586910152 0x30c24080d700d6 0x179c479864100d7 0x22ca035c48100d6) (w 0x2a6464882d13a2 0xdf40948289029d 0x1aa4155831106ea 0x16d421883f68187)) (q (w 0x26c23940cf8b62 0x51414a80ca8137 0x94c0f787908197 0x36616e812a81af) (w 0x5600a8563019d 0xeba067c4c90ce5 0x386239847501e2 0xbc20f8423096d))))))) (q (q (q (q (q (q (w 0x3a63f4809e81cf 0x3be48989c31209 0x1a2426185fd022d 0x16cc21782fa81e3) (w 0xc9c09b83130386 0x1a644ee85f70d12 0x270c47f41238016 0x48c07785c7121a)) (q (w 0x3d400586eb0b72 0x6e44d38c4705be 0x199431b890681df 0x1407789a705da) (w 0x70c52182be8247 0x3bc44841298b66 0x48c34f85f70156 0x2ae4d38c4705be))) (q (q (w 0x3bc6238b4f1271 0x2ae31b89a70156 0x2ae05580ef0319 0x3dc23a80a30419) (w 0xae40528b6d1812 0x4de1d484748247 0x315a09ec641101d 0x924655414b8482)) (q (w 0x312c0c180fe82c7 0x12409e8af682d7 0x15c0238059008a 0xc8c435404580aa) (w 0x235c26b88ec808f 0x18c403d8c008093 0x19043f24055853a 0x29409b40578fda)))) (q (q (q (w 0xdf40fd823880b3 0x18c424f8058826f 0x145c46d4059848e 0x4dc127413d91b2) (w 0x36209bc3110472 0x36600283110d2e 0x260c617834d017d 0x9f416b827882ff)) (q (w 0x22dc04488b28313 0x63602286d28113 0x16a0c8c0450d7d 0x1b6202dc057008a) (w 0x1b720cbc04500ae 0x720cfc057008a 0xfa200ec057008a 0x2b320d4c057008a))) (q (q (w 0x1b5a0d6c057008a 0x25fa0dac04500ae 0x8620dfc057008a 0x1a20e1c057008a) (w 0x1140b4406980ae 0x11400d416980ae 0x170c0c6401b80ae 0x17cc14c40458b8a)) (q (w 0x71616f866080af 0x1c4209fc13f037d 0x160c47841bf8696 0xda434541c79192) (w 0x23d20e9c12f1a2a 0xab467241e7842a 0x272c0fd89f283df 0x14410140c38186))))) (q (q (q (q (w 0x7d622182cc80a3 0x2944f9866f03dd 0x74c63680bc83df 0x2c13b86910006) (w 0x1aa454180c2817b 0x310c02c81408187 0x506011849d0006 0x7ee03e877b1425)) (q (w 0x2324509877b03e9 0x23b44758b0f1166 0xd420fac49d08f6 0xa4c0dc42038fde) (w 0x1bba105c5e5040b 0x622106c09f0566 0x17f40df41898496 0x145c41842038406))) (q (q (w 0xac0664211905e 0xae0a282950196 0x32e5908b2d01b5 0xb60cf86f70059) (w 0x19e0338063025d 0x31cc34382030d15 0xc19d8302819b 0xcec07840db8016)) (q (w 0x332078c52f0016 0x154a066c09113ba 0x12ac26081350262 0x4be1a28689086e) (w 0x1a1a10ac00b0371 0xae415d42198bca 0x1bc408c812a843b 0x1aa41558311026e)))) (q (q (q (w 0x8ac5d641198006 0x46406c41378b8e 0x30e00580d10186 0x3461d8859713f5) (w 0x15648a845f00a9 0x9fa06cc6e1033d 0x23bc47a864904a6 0x11140ca411991f2)) (q (w 0x141c4f984f90daa 0x1fe19f807e832b 0x1a1c1a485f903a5 0x24454641d38d16) (w 0x34c28b851511e2 0x241d9421f800a 0x212c47b85c7019a 0x19f42bb859111de))) (q (q (w 0x28f40cc42239a16 0x6642e38abc8333 0x88c46484430432 0x145c2bb851503ce) (w 0x342c00280d309b2 0x66604483f9043e 0x3e4015c0d90055 0x190c41684950072)) (q (w 0x235c37286cb01c6 0x31460787910f2e 0x10447781c5025a 0x277447888c91096) (w 0x342c0cc858d0b1e 0x136428e8519043e 0x145400280d30a2e 0x6e41fc80890cbe)))))) (q (q (q (q (q (w 0x6e400280d2818b 0x171c47780d98a2e 0x2ce448940f983ce 0x36447940f981f2) (w 0xce428d412d9222 0x6120ccc0f50a2a 0x17fc10181c58c8a 0x23b40dc868b0d0e)) (q (w 0x61210cc1990a2a 0x33447b421f8c86 0x4b410c80d90a2a 0x4b410c80d90c92) (w 0x21ec25a80248433 0x212a012c18505ce 0x23c2111c84f01b2 0x11a113c90f01b2))) (q (q (w 0x360448481001a 0x3140068285043d 0x222006c2270432 0x66468580f9004a) (w 0x14069859b00d6 0x88c60282190372 0x1a2a006c0c5001a 0x20b2012c2ef037e)) (q (w 0x2d407cc0d903ee 0xca432a82830572 0x61406980c50112 0x1454006851b004a) (w 0x940e98d0a804b 0x56c00685150a36 0x235a012c00d180e 0xb5406c83230032)))) (q (q (q (w 0x1e443a1870b13f6 0x34c47e80911aa2 0xa1428a80270a36 0xe40154019818a) (w 0x3e458788c90656 0x11ec06c851d0a32 0x5e455e402b893a 0x65c02240398446)) (q (w 0x1e441608c270656 0x1c2c25884e10d9a 0xe412b81a50e0e 0xac47685290a4a) (w 0x224077899b0dc6 0x2b8c03982710446 0x34c00c8653004a 0x146c048887f1a16))) (q (q (w 0x3d406282850a2a 0x660628285008e 0x614012c643044d 0x14544a540198032) (w 0x3600c812d001a 0x7942e581eb0641 0xc9c15f40198cbe 0xae665868f1a16)) (q (w 0x179412e80e70ae9 0x40ab81590056 0xb8c08d801902fa 0x940c28a151606) (w 0x15c0cf86f30e56 0x1db44c886cd0dbe 0x1e443c9878b0eca 0x4642e3857901ae))))) (q (q (q (q (w 0x23d40e8851d0a32 0x22432f851511da 0x34c006851b0d32 0x95411381a301ea) (w 0x26ba000c2270c82 0x342c1a287a9009e 0x6617182e700ba 0xe647680d711e9)) (q (w 0xe428b80fb1225 0x5bc01281850032 0x146c34c80890002 0x89c07a80d3001a) (w 0xbc2b8825c8003 0x72c015402586fe 0xb42ba85e5195a 0x1c0c1138515030a))) (q (q (w 0x1cac012864300b6 0x1904476851d033e 0x29cc4d98c2502e6 0x1d943b689910d9a) (w 0x1e443c9878b0896 0x171c2bc895105ea 0x2240008481008e 0x34c006851b0d32)) (q (w 0x611381a301ea 0x2af2012c11101f9 0x244a000c0f50002 0x640e2402b83ce) (w 0x161c115880d005b 0xac04480bb008e 0x88c006851b0d32 0x3d432f81d10002)))) (q (q (q (w 0x146c0168088805f 0xf5c23c403981ea 0xaec07184a10b2e 0xa0c14a8211014a) (w 0x1a3c1938039026e 0x23f40e8802f0bca 0x11c32f851509aa 0xac0448abd0176)) (q (w 0x3d4006851b0d32 0x842017c0010446 0xf2414a804101c6 0x1d9401c806f026e) (w 0x8ac20e80bb008e 0x1a3c19385870c26 0x1e4c4c88ab70bca 0x171c044802f0cc2))) (q (q (w 0x3434c802b157a 0x146c28a80010446 0xe607a80d30a2e 0x82417b817703d9) (w 0x1ce439d81970322 0xe409e82070076 0x107455b876517de 0x1e4c4c886130456)) (q (w 0x88c2c3802f0cc2 0xac55e85c70002 0x224006851b0d32 0x3d406985290a2e) (w 0x184c1ff89488073 0x19843c989910b0e 0x2af42e38089005e 0x3d428d86990056)))))))) (q (q (q (q (q (q (q (w 0xee0008223001a 0x61466582c11a15 0x41c1ae828b0206 0x1b3401d803905f2) (w 0x8ac3cb86cb0f16 0x2adc2f2868f064e 0xbc33087931322 0xac55e85c70112)) (q (w 0x4111800d0d32 0xe607a851b0a2a 0xd7c00c828b0309 0xe4476853f06ba) (w 0x184c2f2868f064e 0x1e5c4c886cb156e 0x11c01786610f26 0x2af405d85c70b0e))) (q (q (w 0x1a64015822b0a2a 0x2240008223001a 0x2af2017c0f50a36 0x146c34c802b186e) (w 0xbc3c880f5001a 0x11c01686628073 0x74455e80bb0b8e 0xac01787910072)) (q (w 0x146c34c80010446 0x197c044800d01ea 0x3d44bb851a8003 0x9b2015c0010a2a) (w 0x1a3a016c0630692 0xd1424b403980ce 0x7cc1c785b48077 0x1e041908bfb0bfa)))) (q (q (q (w 0x2854135811b1412 0x1163168241000a 0x7fa023c15d0339 0x1a042db85b10816) (w 0x18b40f88047185e 0x3f40eb404f922a 0xd1462789af033a 0x285413580450236)) (q (w 0x141208915009e 0x1a740058302809f 0x3c411940578676 0x129c614405780ae) (w 0x176099824480b7 0x2bca031c11502a5 0x2440b187c5086e 0x1be0f4869d0542))) (q (q (w 0x672044c2ed1a16 0x6c23140b58426 0x1b7c0ba8171073a 0x207c41480930e86) (w 0x2c43c8878b034a 0x118466f82f50f6a 0x4bc048401b89ca 0x2c3452340938d32)) (q (w 0x22ea00dc4e50036 0x2c645f88b901ae 0x163467f801b00f1 0x7345518acf00e6) (w 0x34c1fc84610cbe 0x26f443f802b000a 0x6e404981b90d32 0x5bc058401b9a1e))))) (q (q (q (q (w 0x140698019142a 0x1e2c129407385c6 0x39425c86df0902 0x1cc43f8a030f52) (w 0x34c1fc84e505c6 0x30400d802b000a 0x29cc47840798372 0x2cda058c5c718aa)) (q (w 0x2604062c56b0506 0x13942e380b1003a 0x28542bb878c803b 0x3ac00e81c9139a) (w 0x1d943d48d0b1642 0x12e407287910e86 0x12042e3878b0dbe 0x1406980791752))) (q (q (w 0x1394015801b0372 0x264027401d87f2 0x22cc42583bd0012 0x4343bf82d311e2) (w 0x15ac0b78d13011a 0xa744e689bd0aee 0x1e443b2867d08c2 0x33242e387931322)) (q (w 0x34c03c8ba90902 0x6e4060865f000a 0x319a004c3f90036 0x4343bf828705a6) (w 0x11840bd81b5031a 0x7c2e382710cfa 0x1d0c24080b10746 0x4040e487910eca)))) (q (q (q (w 0x3941248b5f064a 0x2ea43c586df0972 0xac1fc84e50036 0xc741a2800501a6) (w 0x7432f81b90182 0x7600480791992 0x72400e80c50349 0x1d9466485c70012)) (q (w 0x1e45d484810f22 0x6c0dc800501a6 0x722004c3f909ca 0x278c1768a7905a2) (w 0x120404981cd1a16 0xfe427283a10192 0xb8c66481b908f6 0x129c09d8009094e))) (q (q (w 0xaa44cf401b8012 0x343419d869d06ee 0x14120829d0032 0x224686401985c6) (w 0x6c00c81c905ea 0x163402b40198372 0xa8434e81810922 0x760e788348037)) (q (w 0x6c6868a47028a 0xfe427284610952 0x6e4004847b0056 0x17dc094401f8032) (w 0x342c1f185b905be 0x1a6404984b70cd2 0x120436686df0f22 0x28ac064873f0e86)))))) (q (q (q (q (q (w 0x6400f84a70276 0x34c1fc84e51992 0x11ec01581b9000a 0xbea004ccf90012) (w 0x6634c815f013a 0x52004c2150011 0x7e0ee849b0832 0x104c288811312c5)) (q (w 0x15e04a847308ea 0xb1434883b119f1 0x135c0048227125a 0x243c002890111be) (w 0xc644f040798016 0x24bc00289008113 0xb640128280811b 0x92410b821b04e6))) (q (q (w 0xb8418580fc813b 0x9417040b185b2 0x10f42f8860a804b 0x267409a8088818b) (w 0xb2064c33b0d2e 0x14240ca402d8262 0x9f461a8c0081cb 0x12742c540e78482)) (q (w 0x15dc32a8653054a 0xc348808081d7 0x1652077c1b90103 0x3e628580f18012) (w 0x3ee34880cf0101 0x3e410a81250372 0x8940ed819c8203 0x40401382490162)))) (q (q (q (w 0x4e406886ee8207 0x21400181010686 0x8ea083c02708be 0x1bbc1ec80cf00ca) (w 0xa9c3288cc10c9a 0xe2c1c381070206 0x4042cb8215010a 0x196013845f0006)) (q (w 0x6742e981db17c1 0x41e12482811742 0x41c086c3450371 0x194600864d019e) (w 0x9c124863308be 0x2740ce40658202 0xb3c4b482810b66 0x174c556850d0592))) (q (q (w 0x33c124808b0226 0x16a434481b88117 0x2bc04582490162 0x1584036800301a2) (w 0x404032862d0ac6 0x4340678215004e 0x42c46440658272 0x23b447788d70092)) (q (w 0x193c048406d91ea 0xe1c00783e10fde 0x1b54319808517da 0x75c16d85a90206) (w 0xc12489950162 0x404032805b007e 0x2c92007c027013a 0x3c140403f88be))))) (q (q (q (q (w 0xfc0ce810d0492 0x272007c101004e 0x9c007805b8682 0x2143f786ee801f) (w 0x16a42548633034e 0xa0411280b1054e 0x16c0ce800f021a 0x85400181010492)) (q (w 0x3e013803f00ca 0x3e007810d0409 0x3ba02dc6910121 0x8dc46f400f801e) (w 0x16f456887931322 0x2446d88e101a6 0x238a032c00b004e 0x1bc45880650126))) (q (q (w 0x142c00488490372 0x2372032c101001e 0x67461788650176 0x404424803f0132) (w 0x19404988e3068a 0x2c004806f1162 0x6e4013800f0a16 0xfe093814e801f)) (q (w 0x19607f84a10135 0x960b2802502cd 0x2fc3f581351995 0x9240128c4f054e) (w 0x2160dc8093068a 0x154c08880170021 0x214140803702ce 0x6e404983450492)))) (q (q (q (w 0x1a240798300806f 0x11dc32783890122 0x9ec153809500ae 0xd14037800b135e) (w 0x92408280ff01f6 0xe2042c1b9001e 0xb845af826d1552 0x26541c48b568073)) (q (w 0x21407f80391a92 0x3c1248037020a 0xde0dc83450016 0x30340ce841914b5) (w 0x15c23b849d0132 0x4140328915012a 0xd14037800b01fe 0x92401b87e901f6))) (q (q (w 0x7a01cc00f0372 0x44467789af0096 0x126c0eb81dd00ee 0x3ec01b80390076) (w 0x6e41a2806f0492 0x158c0ee897a803f 0x944d740378936 0x6e41a28249185e)) (q (w 0xe608f8324804b 0x1ea400b81130021 0x14401b80250072 0x2c007824901ca) (w 0x6e4049834500de 0x2d41404011803e 0x2d743d4811301fa 0xb8200bc3450492))))))) (q (q (q (q (q (q (w 0x30bc4d780fd016a 0x14400b811f0072 0xd14037800b0492 0x5e008801f0372) (w 0xb418480311a29 0x16c4f981d9086e 0x4400b86910526 0xd140078249003e)) (q (w 0x76404040118372 0x5e0dc800f0d22 0x6f4686864100f9 0x7e33287950eb6) (w 0x1444209847508f6 0x9617184d5023e 0x243c2e385790315 0x7c26c81f90fae))) (q (q (w 0x11ec32581c102de 0x9423b8473072a 0x1dc02182e30d12 0x417087a90052) (w 0x352405c80331a6a 0x3fc65f800b0fd2 0xa9413d800f06b2 0x1bc1a282490022)) (q (w 0x5c28581b90126 0x44401e400181a6 0x413680fd009a 0xa94100835904f6) (w 0x9240dc83450022 0x10242d7400181ea 0x3e23887d1082e 0x464778b8d1199)))) (q (q (q (w 0x11cc23a83ab0a21 0x150c221805e802f 0x963aa801f8a82 0x83a016c16b0245) (w 0x467c40318366 0x27742fb80188003 0xa4a005c00b0002 0x285428580470436)) (q (w 0xb8c1738c2f0372 0x342c6598789064e 0x68200cc22b0002 0x2cf2019c2150002) (w 0x1a6428581d1001a 0x8540008d0b0006 0x1b1c339400d800a 0x2bbc34884d50e42))) (q (q (w 0x23d4114822b021e 0xb9424a8145001a 0x219c464882d038e 0x468586411096) (w 0x246a006c005042a 0x136459e4037879e 0xdc49480030a16 0x21bc41a8485028a)) (q (w 0x89c42988f1119e 0x8540008d0b001a 0x172006c00501a6 0x300201cc98302fe) (w 0xee12087a5041a 0x37201ec21507f1 0x35409081ef01fe 0x50c09f4043814a))))) (q (q (q (q (w 0x1e4320806c808f 0x854002800301a6 0x33e2025c1b901f2 0x1a440258515019a) (w 0x2452025c1b901f2 0x35c03a816f008a 0x54400488dd0b8e 0x310c34880790a16)) (q (w 0x12c2a781b10902 0xac401e82150002 0x12e0dc800501a6 0x2db41358ca108f1) (w 0x38c000805907ae 0x128415882bb042a 0x2824070404d814a 0x48413780ff00a3))) (q (q (w 0x1a440268041036e 0xaec25080a50356 0xac40dc804b01c6 0x142025c2150002) (w 0x146135826f0c62 0x2fec0f98015013d 0x282413083210fd2 0x5605380050002)) (q (w 0x3a02bc0b700ed 0x20c00980570f92 0x99c3178631048e 0x18c0538015142a) (w 0x12c10a800100a2 0x6f2007c699000a 0x1e543ad801f084e 0x11ec01580138ee2)))) (q (q (q (w 0x40258215001e 0x1406984d90d32 0x1202007c50b007a 0x1dc43ca875b003e) (w 0xac01e84d90002 0x12c23d850b042a 0x5634c800501a6 0x77a00fc26301d1)) (q (w 0x11cc5a184130e96 0x60c07f801f08ea 0x432c8597030e 0x10a434c800f002a) (w 0x11ec009400f8372 0x415781090cae 0x34c26c82150056 0x4e285803d000a))) (q (q (w 0x2c3c47a810f1095 0x136432088b31192 0xdc41a4015807a 0x22ec42988cf1252) (w 0x544c7401f807a 0x34c10a802b003e 0x56009850b000a 0xec01c815d0089)) (q (w 0x54005829d122a 0x12c00081b90026 0x4e40a6400b801e 0x8c48a400b8016) (w 0x1a44027400f8016 0x80c4d780bf0fde 0x344c50a80a70da2 0x6240ae81650336)))))) (q (q (q (q (q (w 0x3c01d858d0c5a 0x33e414e89bd139a 0x40058023093a 0xac2a1400b8096) (w 0xf4415814519fe 0x22c44d687950eb6 0x85400480011a16 0x4e2858151001f)) (q (w 0x9c02a4015842a 0x11609c8490806f 0x9c0258015006e 0x5b40a840378016) (w 0x1d6c128404f89aa 0x238c46381d50f2a 0x243b888b11056 0x13c5df86910a16))) (q (q (w 0x12c01e82150372 0xa74000800b004e 0xc0094037806e 0x9c0258215006e) (w 0x52005ccf90016 0x12b401184910326 0x295c00c401399f2 0x1ac47185bb156e)) (q (w 0x237442480150006 0xf447088b11056 0xff40d640158016 0x12e425b81550702) (w 0x1f440f280ff005e 0x28540538a090642 0x15a40b783951a26 0x1b2c14f80350ad6)))) (q (q (q (w 0x1e2c3cb87650dbe 0x136403986670f22 0x6e4348850b1182 0x26f44e685770b1a) (w 0xa740098015093a 0x468584ad19f2 0x4e005803d042a 0x5600480450a15)) (q (w 0x39c03d8c350311 0x33e414e8241002a 0x3d4069801308c2 0x4c00182688027) (w 0x20a200accf90272 0x43c41640198912 0x190468688c91096 0x142c01e84d90026))) (q (q (w 0x140698a39002a 0x8c113801e8047 0x7e0dc8013042a 0x12dc25c83810359) (w 0x15040f1894707fe 0xac685854303c2 0x29c19081e502aa 0x26943aa80011a26)) (q (w 0x1d9414f878b0dbe 0x285417186690f22 0xa7401d803902ba 0x1a644de847b001e) (w 0x1406984d9042a 0xb7c00980ad007a 0x54285801f0372 0x284a007ccf90016))))) (q (q (q (q (w 0x23cc47a81f5000e 0xf410a88c911de 0x7ec494400780d6 0x1c06c8641119e) (w 0x11ec2548ae90b72 0x1a4451086570aee 0x1468682af007a 0x42403582150026)) (q (w 0x232200ac00b001e 0x150c244801f892a 0x1d543bb830f028a 0xac26c88c1192e) (w 0x42468680150a16 0xf410a800501a6 0x6e400780130016 0x91c0518016801f))) (q (q (w 0x10c016826f01fe 0x3dc02081b70242 0x38c15d84a1014a 0x4e00782b1042a) (w 0x2304004825d118d 0x1a200ac06b0a16 0x1dd439f81fd17d6 0x106c06c81a90ea6)) (q (w 0x6e405e848d1192 0x1eb445788d1049a 0x8540008d0b118e 0x9c069801500d6) (w 0xf400584810026 0x23cc27a88ee802b 0xf403c85950c82 0x4c00784810016)))) (q (q (q (w 0x562bb80150372 0x5e00481390a15 0x3c00a89df0b2a 0x135c2ca40158026) (w 0x4c01380d3002a 0x4e40384015807a 0x6c4621800b0002 0x5425386590aee)) (q (w 0x310c00b800f0562 0x2e00780150362 0x5400581410099 0x4c078400b801e) (w 0x2c001854f0a16 0x3e2005c00f0562 0x2b8c006400f8006 0x33e4005803d1a1a))) (q (q (w 0x3c65c8aa30b1e 0x3468640138d32 0x1284043800b007a 0x3c65c86990026) (w 0x121400c400d8372 0x4c00f882c8027 0x1c2c29388ee8027 0x23d41728aef0e3e)) (q (w 0x219c41688b31096 0x2c01e80011a16 0x19040304015801a 0x2c577871f0e16) (w 0xf40008d0b05ca 0x54006801d0902 0x2c0e48015066e 0x3451340159a1a))))))))) (q (q (q (q (q (q (w 0x336200bc50b0016 0x5c4378853051e 0x34340dc86910a16 0x342c00a8ae30902) (w 0x56006800b0002 0x34c3488b350a15 0x5e0008d0b000a 0x233c22184850372)) (q (w 0x85406a822711e2 0x840e14019807a 0x95c50985c90ace 0x246c0758327147e) (w 0x1b2c00b80cb0f0a 0x2cc385872d1322 0x1d643af81b9011a 0x110c14881450eae))) (q (q (w 0x20d403e8ab105ca 0x1ef411388f1119e 0x85400c80131176 0x32fc006800b007a) (w 0x21bc0008d0b002a 0x5e006800b1252 0xac26c80ab0049 0x1406986910a16)) (q (w 0x4c10a80011a16 0x32d40034019807a 0x145406c8abd019a 0x32fc006803d042a) (w 0x19542bb8657000a 0x15d2003c015054a 0x6ec1058169031e 0x5cc193832b0442)))) (q (q (q (w 0x2b7c580836102de 0x1b2c04782570232 0x1d7c385876d134e 0xb940a287570eaa) (w 0x2a446488ef0522 0x190441688b30f66 0x6432a8577000e 0xf401480130372)) (q (w 0x5465f82a5001a 0x1e0008d0b002e 0xe7c22180470a89 0x25244648a11018a) (w 0x1d9432089c70b8e 0x1d543bb87910022 0x136468680ab1492 0x34c348850b0056))) (q (q (w 0x8540008d0b000a 0x35400b8cbf007a 0x54003821d0aee 0x5c0068a390372) (w 0x722003c00b0392 0xb9458340118016 0x5641688b3012e 0xf426b87b50039)) (q (w 0x1c008802701a6 0x1c01e80d9150e 0x1241488014802f 0x342c00b882d11ae) (w 0x9c06980110002 0x3434003821519fe 0x16e42288cc88023 0xec4019848d1192))))) (q (q (q (q (w 0x6e403c86910c82 0x85400484d70a16 0x9c069800b007a 0x16540068011000e) (w 0x14a003ccf9000e 0x3040dc400b9216 0x1c67c823f093a 0x262c003400d9192)) (q (w 0x3600681b9093a 0xa8413d803f1495 0x6c0034011800e 0x2efa00ac1b919f2) (w 0xd5457686a9042a 0x5446380090a16 0x21a200bc007001a 0x19c0648147158a))) (q (q (w 0x10dc00b8089022e 0xcec3898a530526 0x8541aa8cf915da 0x2428580070d52) (w 0x19140068015118e 0x360dc80151192 0x2242cb81af00fd 0x1c4c5298bbf0192)) (q (w 0xf2467c82a10676 0xc10a8461001a 0x2428580070d52 0x1d545c640038372) (w 0x21bc47889290156 0x136400680011a16 0x219a00ac0d3007a 0x73411a40179666)))) (q (q (q (w 0x190400b4019800e 0x6400a8a390886 0x4c0008d0b19f2 0xf2400381b9188a) (w 0x136429e802b001a 0x6069803d0a16 0x448580db19f1 0x165400381b90d3a)) (q (w 0x348a000c0f50006 0xf2400381b90952 0xe10a8001001a 0x14069815105e5) (w 0x23742e388d70372 0x34285800911b6 0x282004c481042a 0x30c09581490062))) (q (q (w 0x3d400182150556 0x2418882970d52 0x3c0dc80070002 0x47411a8cf88007) (w 0xf2406f86af1532 0x1c0008003001a 0x2c00140098372 0x400381610012)) (q (w 0x6bc07680108017 0x212c0a582410676 0x6e434e816119f2 0x4001811d0c82) (w 0x2c3a007c0c7000e 0x40018d230c82 0x3e00781b9000e 0x1c00081610371)))))) (q (q (w 0xf2400781a30b2e 0x2aca007c009001a 0x94a002c00f000a 0x243c00684d905e2) (w 0x1c0008003023a 0x246c47880091252 0x2c0dc4001801e 0x34a000c0010a16)) (w 0x35b8001000a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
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
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h58 h59 h64 h107 h114 h115 h122 h125
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1851744 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3980,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1103 70),(R u6 Z1920 6),(R Z2853 u115 115)⟩,⟨⟨(R u65 Z405 65),Z4066,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1374 u123 123),Z2226,Z3246⟩,⟨⟨Z633,(R Z4134 u115 115),Z633,Z633⟩,Z1511,Z2367,Z3521⟩,⟨Z872,(R u1 Z1647 1),Z2654,Z3854⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4016,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1163,(R u7 Z1974 7),Z2903⟩,⟨⟨Z459,Z4082,Z459,Z459⟩,Z1408,Z2265,Z3299⟩,⟨⟨(R u7 Z704 7),(R Z4150 u114 114),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1531,Z2388,Z3617⟩,⟨(R Z950 u115 115),Z1707,(R (R Z2725 u49 49) u61 61),Z3907⟩⟩,⟨⟨⟨Z189,Z4033,Z189,Z189⟩,(R u121 Z1246 121),Z2025,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨(R Z524 u107 107),Z4099,(R Z524 u107 107),(R Z524 u107 107)⟩,(R (R Z1451 u25 25) u61 61),Z2306,Z3321⟩,⟨⟨Z752,Z4166,Z752,Z752⟩,Z1571,(R Z2456 u64 64),Z3708⟩,⟨Z1003,Z1773,Z2759,Z3929⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4050,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1301,Z2117,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z578,Z4118,Z578,Z578⟩,(R Z1480 u125 125),Z2339,Z3425⟩,⟨(R u65 Z826 65),(R Z1613 u64 64),(R u121 Z2531 121),Z3775⟩,⟨(R Z1053 u69 69),Z1851,(R Z2804 u114 114),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3989,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1126 7),(R u70 Z1940 70),Z2859⟩,⟨⟨(R u65 Z412 65),(R Z4070 u114 114),(R u65 Z412 65),(R u65 Z412 65)⟩,Z1378,Z2230,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u6 Z653 6),Z4138,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1516,Z2374,Z3564⟩,⟨(R Z894 u114 114),(R u65 Z1676 65),Z2663,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4020,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1178,(R u71 Z1991 71),Z2910⟩,⟨⟨Z468,Z4086,Z468,Z468⟩,Z1412,(R Z2271 u107 107),Z3303⟩,⟨⟨(R u71 Z720 71),(R Z4154 u115 115),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1535,Z2395,Z3632⟩,⟨Z976,Z1721,Z2739,Z3913⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4037,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u121 Z1255 121),Z2042,(R (R Z3078 u58 58) u64 64)⟩,⟨⟨Z550,(R Z4103 u107 107),Z550,Z550⟩,Z1457,Z2317,Z3337⟩,⟨Z777,Z1576,(R Z2461 u64 64),Z3715⟩,⟨(R Z1025 u5 5),Z1799,Z2765,Z3934⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4054,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1318 u122 122),Z2154,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z596,Z4122,Z596,Z596⟩,Z1486,Z2343,Z3445⟩,⟨(R u65 Z834 65),Z1620,(R (R Z2562 u49 49) u58 58),Z3782⟩,⟨(R u6 Z1063 6),Z1869,Z2808,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3996 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1146 71),(R u70 Z1947 70),(R Z2884 u64 64)⟩,⟨⟨Z428,Z4074,Z428,Z428⟩,Z1387,Z2236,Z3291⟩,⟨⟨(R u70 Z667 70),Z4142,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1520,Z2379,Z3570⟩,⟨Z902,(R u65 Z1685 65),Z2693,Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4024,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1194,(R u71 Z2000 71),(R u121 Z2944 121)⟩,⟨⟨Z478,Z4091,Z478,Z478⟩,Z1417,Z2280,Z3309⟩,⟨⟨(R u71 Z727 71),Z4158,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1540,Z2416,Z3658⟩,⟨Z986,(R Z1743 u114 114),(R Z2748 u125 125),Z3918⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4041 u114 114),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u121 Z1261 121),Z2061,Z3098⟩,⟨⟨Z557,Z4108,Z557,Z557⟩,Z1465,(R Z2327 u125 125),Z3352⟩,⟨Z789,Z1584,Z2472,Z3756⟩,⟨Z1035,Z1828,Z2783,Z3944⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4058,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1322,(R Z2164 u122 122),Z3204⟩,⟨⟨Z616,(R (R Z4126 u107 107) u115 115),Z616,Z616⟩,Z1492,Z2357,Z3477⟩,⟨Z847,Z1625,(R u59 Z2611 59),Z3803⟩,⟨(R u70 Z1089 70),Z1889,Z2812,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4005,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1153 71),Z1952,Z2890⟩,⟨⟨Z440,Z4078,Z440,Z440⟩,Z1403,Z2261,Z3295⟩,⟨⟨(R u70 Z674 70),Z4146,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1526,Z2384,Z3596⟩,⟨Z929,Z1696,(R (R Z2697 u114 114) u115 115),Z3881⟩⟩,⟨⟨⟨Z161,Z4028,Z161,Z161⟩,Z1210,Z2005,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z503,(R Z4095 u114 114),Z503,Z503⟩,Z1421,(R (R Z2299 u41 41) u61 61),Z3317⟩,⟨⟨Z735,Z4162,Z735,Z735⟩,Z1566,(R Z2430 u107 107),Z3689⟩,⟨Z995,Z1751,Z2753,(R Z3925 u114 114)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4046,(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R Z1292 u25 25) u58 58),(R u121 Z2100 121),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z570,Z4114,Z570,Z570⟩,(R Z1476 u125 125),Z2332,Z3382⟩,⟨(R u1 Z798 1),(R Z1609 u64 64),Z2484,Z3761⟩,⟨Z1043,Z1847,Z2794,Z3950⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4062,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1370 u123 123),(R Z2169 u122 122),(R Z3208 u125 125)⟩,⟨⟨Z625,(R Z4130 u107 107),Z625,Z625⟩,Z1497,Z2361,Z3509⟩,⟨Z860,Z1637,Z2648,Z3828⟩,⟨(R u70 Z1097 70),(R Z1901 u69 69),Z2840,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3983,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1105,(R u6 Z1923 6),(R Z2854 u115 115)⟩,⟨⟨(R u65 Z408 65),(R Z4067 u107 107),(R u65 Z408 65),(R u65 Z408 65)⟩,Z1375,Z2227,Z3247⟩,⟨⟨(R u6 Z635 6),Z4135,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1512,Z2369,Z3524⟩,⟨Z873,(R u65 Z1670 65),Z2657,Z3861⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4017,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1168,(R u7 Z1976 7),Z2906⟩,⟨⟨Z460,(R Z4083 u114 114),Z460,Z460⟩,Z1409,Z2266,Z3300⟩,⟨⟨Z709,(R Z4151 u114 114),Z709,Z709⟩,Z1532,Z2389,Z3618⟩,⟨Z951,Z1710,Z2729,Z3908⟩⟩,⟨⟨⟨Z190,Z4034,Z190,Z190⟩,(R u121 Z1249 121),Z2028,(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨(R Z525 u107 107),Z4100,(R Z525 u107 107),(R Z525 u107 107)⟩,(R (R Z1453 u25 25) u61 61),Z2309,Z3331⟩,⟨⟨Z755,Z4167,Z755,Z755⟩,Z1572,(R Z2458 u64 64),Z3710⟩,⟨Z1004,(R (R Z1796 u107 107) u115 115),Z2761,Z3930⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4051,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1303,(R (R Z2138 u41 41) u58 58),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z579,Z4119,Z579,Z579⟩,Z1481,Z2340,Z3433⟩,⟨(R u65 Z828 65),Z1617,(R u121 Z2532 121),Z3776⟩,⟨(R Z1054 u69 69),Z1852,(R Z2805 u114 114),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3993,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1139 71),(R u70 Z1941 70),(R Z2880 u64 64)⟩,⟨⟨Z417,(R Z4071 u115 115),Z417,Z417⟩,Z1380,Z2232,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z656,Z4139,Z656,Z656⟩,Z1517,Z2376,Z3566⟩,⟨(R Z895 u114 114),(R u65 Z1681 65),Z2666,Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4021,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1181,(R u71 Z1993 71),Z2911⟩,⟨⟨Z469,Z4088,Z469,Z469⟩,Z1414,(R Z2274 u107 107),Z3305⟩,⟨⟨(R u71 Z721 71),(R Z4155 u115 115),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1536,Z2410,Z3645⟩,⟨Z977,Z1724,Z2742,Z3914⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4038 u107 107),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u121 Z1257 121),Z2054,Z3095⟩,⟨⟨Z552,Z4105,Z552,Z552⟩,Z1459,(R Z2323 u125 125),Z3339⟩,⟨Z781,Z1578,Z2462,Z3733⟩,⟨(R Z1027 u5 5),Z1820,Z2768,Z3936⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4055,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1319 u122 122),Z2156,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z599,(R Z4123 u107 107),Z599,Z599⟩,Z1487,Z2345,Z3456⟩,⟨(R u65 Z837 65),Z1621,(R (R Z2563 u49 49) u58 58),Z3783⟩,⟨(R u6 Z1074 6),(R Z1874 u5 5),Z2809,(R Z3966 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4000,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1148 71),(R u70 Z1949 70),(R Z2885 u64 64)⟩,⟨⟨Z431,Z4075,Z431,Z431⟩,Z1389,Z2238,Z3292⟩,⟨⟨(R u70 Z668 70),Z4143,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1522,Z2381,Z3589⟩,⟨Z919,Z1687,(R (R Z2694 u114 114) u115 115),Z3877⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4025 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1196,(R u71 Z2002 71),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z481,(R Z4092 u107 107),Z481,Z481⟩,Z1418,Z2285,Z3312⟩,⟨⟨(R u71 Z729 71),Z4159,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1561,Z2418,Z3661⟩,⟨Z990,(R Z1744 u114 114),(R Z2750 u125 125),(R Z3919 u107 107)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4042 u115 115),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1263,Z2063,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z560,Z4109,Z560,Z560⟩,Z1466,(R Z2328 u125 125),Z3372⟩,⟨Z791,Z1585,Z2474,Z3758⟩,⟨Z1037,Z1837,Z2787,Z3946⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4059,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1349,(R Z2166 u122 122),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z618,(R Z4127 u107 107),Z618,Z618⟩,Z1493,Z2358,Z3491⟩,⟨Z854,Z1634,Z2613,Z3806⟩,⟨(R u70 Z1091 70),Z1892,Z2813,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4007,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1155 71),Z1958,Z2891⟩,⟨⟨Z451,Z4079,Z451,Z451⟩,Z1404,Z2262,Z3296⟩,⟨⟨(R u70 Z676 70),(R (R Z4147 u114 114) u115 115),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1528,Z2385,Z3613⟩,⟨Z935,Z1701,Z2700,Z3904⟩⟩,⟨⟨⟨Z164,Z4030,Z164,Z164⟩,Z1212,Z2016,(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨Z506,(R Z4096 u115 115),Z506,Z506⟩,Z1422,(R (R Z2302 u41 41) u61 61),Z3318⟩,⟨⟨Z739,Z4163,Z739,Z739⟩,Z1567,(R Z2433 u107 107),Z3690⟩,⟨Z998,Z1752,Z2754,(R Z3926 u114 114)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4047,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R (R Z1293 u25 25) u58 58),(R u121 Z2107 121),(R Z3103 u123 123)⟩,⟨⟨Z574,Z4115,Z574,Z574⟩,(R Z1477 u125 125),Z2333,Z3384⟩,⟨(R (R Z814 u25 25) u49 49),(R Z1610 u64 64),Z2485,Z3762⟩,⟨Z1045,Z1848,(R Z2800 u114 114),Z3952⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4063,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1371 u123 123),Z2223,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R Z627 u69 69),(R Z4131 u107 107),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1508,Z2362,Z3510⟩,⟨Z863,Z1638,Z2650,Z3829⟩,⟨(R u70 Z1099 70),Z1905,Z2841,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3984,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1110,(R u70 Z1935 70),(R Z2855 u115 115)⟩,⟨⟨(R u65 Z409 65),Z4068,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1376,Z2228,Z3257⟩,⟨⟨(R u6 Z638 6),Z4136,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1513,Z2371,Z3531⟩,⟨Z876,(R u65 Z1673 65),Z2659,Z3862⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4018,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1172,(R u7 Z1978 7),Z2907⟩,⟨⟨Z463,(R Z4084 u115 115),Z463,Z463⟩,Z1410,Z2268,Z3301⟩,⟨⟨(R u71 Z714 71),(R Z4152 u114 114),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1533,Z2393,Z3619⟩,⟨Z961,Z1715,Z2732,Z3910⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4035,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u121 Z1251 121),Z2033,(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨(R Z526 u107 107),Z4101,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1455,Z2311,Z3333⟩,⟨Z758,Z1573,(R Z2459 u64 64),Z3712⟩,⟨Z1013,(R (R Z1797 u107 107) u115 115),Z2762,Z3931⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4052,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1307,(R (R Z2140 u41 41) u58 58),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z580,Z4120,Z580,Z580⟩,Z1482,Z2341,Z3434⟩,⟨(R u65 Z830 65),Z1618,(R (R Z2537 u114 114) u115 115),Z3778⟩,⟨Z1057,Z1860,Z2806,(R Z3959 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3994,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1142 71),(R u70 Z1944 70),(R Z2881 u64 64)⟩,⟨⟨Z421,Z4072,Z421,Z421⟩,Z1381,Z2234,(R Z3262 u123 123)⟩,⟨⟨(R u70 Z661 70),(R Z4140 u114 114),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1518,Z2377,Z3568⟩,⟨(R Z897 u114 114),(R u65 Z1682 65),Z2690,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4022 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1190,(R u71 Z1994 71),(R u121 Z2942 121)⟩,⟨⟨Z472,Z4089,Z472,Z472⟩,Z1415,Z2276,Z3307⟩,⟨⟨(R u71 Z723 71),(R Z4156 u115 115),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1537,Z2411,Z3654⟩,⟨Z981,Z1730,Z2745,Z3915⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4039,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u121 Z1258 121),Z2059,Z3096⟩,⟨⟨Z553,(R Z4106 u114 114),Z553,Z553⟩,Z1460,(R Z2325 u125 125),Z3341⟩,⟨Z786,Z1579,Z2467,Z3735⟩,⟨Z1032,Z1824,Z2781,Z3937⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4056 u114 114),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1320 u122 122),Z2158,Z3198⟩,⟨⟨(R Z602 u5 5),(R Z4124 u107 107),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1488,Z2346,Z3462⟩,⟨Z840,Z1623,(R (R Z2565 u49 49) u58 58),Z3787⟩,⟨Z1079,Z1880,Z2810,(R Z3967 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4003 u115 115),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1150 71),(R u70 Z1950 70),Z2886⟩,⟨⟨Z433,Z4076,Z433,Z433⟩,Z1392,Z2241,Z3293⟩,⟨⟨(R u70 Z670 70),Z4144,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1523,Z2382,Z3591⟩,⟨Z925,Z1693,(R (R Z2695 u114 114) u115 115),Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4026 u115 115),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1198,(R u71 Z2003 71),(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z484,Z4093,Z484,Z484⟩,Z1419,Z2291,Z3314⟩,⟨⟨(R u71 Z730 71),Z4160,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1564,Z2422,Z3663⟩,⟨Z992,(R Z1745 u114 114),(R Z2751 u125 125),(R Z3920 u107 107)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4043,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1269,(R u121 Z2096 121),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z566,Z4112,Z566,Z566⟩,Z1468,Z2329,Z3373⟩,⟨Z792,Z1587,Z2482,Z3759⟩,⟨Z1039,Z1839,Z2788,Z3947⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4060,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1354,(R Z2167 u122 122),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z619,(R Z4128 u107 107),Z619,Z619⟩,Z1494,Z2359,Z3496⟩,⟨Z856,Z1635,(R Z2617 u49 49),Z3826⟩,⟨(R u70 Z1093 70),Z1895,Z2817,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4013,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1156 71),(R u7 Z1967 7),Z2896⟩,⟨⟨Z453,(R Z4080 u107 107),Z453,Z453⟩,Z1405,Z2263,Z3297⟩,⟨⟨(R u70 Z677 70),(R Z4148 u114 114),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1529,Z2386,Z3615⟩,⟨(R Z947 u115 115),Z1704,(R (R Z2721 u49 49) u61 61),Z3905⟩⟩,⟨⟨⟨Z187,Z4031,Z187,Z187⟩,Z1213,Z2017,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z512,Z4097,Z512,Z512⟩,Z1428,Z2303,Z3319⟩,⟨⟨Z745,Z4164,Z745,Z745⟩,Z1569,Z2435,Z3696⟩,⟨Z1001,Z1754,Z2755,(R Z3927 u115 115)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4048,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1295 u58 58),(R u121 Z2109 121),(R Z3104 u122 122)⟩,⟨⟨Z575,(R Z4116 u114 114),Z575,Z575⟩,(R Z1478 u125 125),Z2334,Z3385⟩,⟨(R u65 Z821 65),(R Z1611 u64 64),Z2486,Z3763⟩,⟨Z1048,Z1849,(R Z2801 u114 114),Z3953⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4064,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1372 u123 123),Z2224,Z3211⟩,⟨⟨(R Z628 u69 69),Z4132,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1509,Z2363,Z3512⟩,⟨Z866,Z1639,Z2651,Z3830⟩,⟨(R u70 Z1100 70),(R u6 Z1912 6),Z2846,Z3977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3986,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1113 7),(R u70 Z1938 70),(R Z2857 u115 115)⟩,⟨⟨(R u65 Z411 65),Z4069,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1377,Z2229,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u6 Z647 6),Z4137,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1514,Z2372,Z3563⟩,⟨Z882,(R u65 Z1675 65),Z2660,Z3866⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4019,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1174,(R u71 Z1988 71),Z2909⟩,⟨⟨Z466,Z4085,Z466,Z466⟩,Z1411,Z2269,Z3302⟩,⟨⟨(R u71 Z717 71),(R Z4153 u115 115),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1534,Z2394,Z3620⟩,⟨Z975,Z1720,Z2738,Z3912⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4036,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u121 Z1252 121),Z2038,(R u59 Z3024 59)⟩,⟨⟨Z527,Z4102,Z527,Z527⟩,Z1456,Z2315,Z3335⟩,⟨Z771,Z1575,(R Z2460 u64 64),Z3713⟩,⟨Z1022,(R (R Z1798 u107 107) u115 115),Z2764,Z3932⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4053 u107 107),(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1317 u122 122),(R (R Z2141 u41 41) u58 58),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z590,Z4121,Z590,Z590⟩,Z1485,Z2342,Z3437⟩,⟨(R u65 Z832 65),Z1619,Z2560,Z3780⟩,⟨(R u6 Z1060 6),Z1866,Z2807,(R Z3960 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3995 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1144 71),(R u70 Z1946 70),(R Z2883 u64 64)⟩,⟨⟨Z424,Z4073,Z424,Z424⟩,Z1386,Z2235,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u70 Z664 70),(R Z4141 u115 115),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1519,Z2378,Z3569⟩,⟨Z898,(R u65 Z1684 65),Z2691,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4023,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1191,(R u71 Z1999 71),(R u121 Z2943 121)⟩,⟨⟨Z473,Z4090,Z473,Z473⟩,Z1416,Z2278,Z3308⟩,⟨⟨(R u71 Z726 71),(R Z4157 u115 115),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1538,Z2412,Z3656⟩,⟨Z984,(R Z1742 u114 114),(R Z2747 u125 125),Z3916⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4040,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u121 Z1260 121),Z2060,Z3097⟩,⟨⟨Z556,(R Z4107 u115 115),Z556,Z556⟩,Z1462,(R Z2326 u125 125),Z3351⟩,⟨Z787,Z1581,Z2468,Z3737⟩,⟨Z1034,Z1825,Z2782,Z3938⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4057 u115 115),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1321 u122 122),Z2161,Z3200⟩,⟨⟨Z610,(R (R Z4125 u107 107) u114 114),Z610,Z610⟩,Z1491,Z2356,Z3467⟩,⟨Z845,Z1624,(R Z2567 u58 58),Z3801⟩,⟨(R u70 Z1086 70),Z1886,Z2811,(R Z3968 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4004 u115 115),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1152 71),(R u70 Z1951 70),Z2889⟩,⟨⟨Z437,Z4077,Z437,Z437⟩,Z1402,Z2260,Z3294⟩,⟨⟨(R u70 Z673 70),Z4145,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1525,Z2383,Z3593⟩,⟨Z926,Z1695,(R (R Z2696 u114 114) u115 115),Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4027,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1200,(R u71 Z2004 71),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z500,Z4094,Z500,Z500⟩,Z1420,(R (R Z2297 u41 41) u61 61),Z3315⟩,⟨⟨(R u71 Z732 71),Z4161,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1565,Z2424,Z3670⟩,⟨Z993,Z1749,(R Z2752 u125 125),Z3924⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4044,(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R Z1291 u25 25) u58 58),(R u121 Z2098 121),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z568,(R Z4113 u107 107),Z568,Z568⟩,Z1471,Z2330,Z3380⟩,⟨(R u1 Z795 1),Z1604,Z2483,Z3760⟩,⟨Z1041,Z1841,Z2793,Z3948⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4061,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1356,(R Z2168 u122 122),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z622,(R Z4129 u107 107),Z622,Z622⟩,Z1496,Z2360,Z3501⟩,⟨Z858,Z1636,Z2647,Z3827⟩,⟨(R u70 Z1095 70),(R Z1900 u69 69),Z2834,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4015,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1158,(R u7 Z1971 7),Z2897⟩,⟨⟨Z457,Z4081,Z457,Z457⟩,Z1406,Z2264,Z3298⟩,⟨⟨(R u70 Z679 70),(R Z4149 u114 114),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1530,Z2387,Z3616⟩,⟨(R Z949 u115 115),Z1705,(R (R Z2722 u49 49) u61 61),Z3906⟩⟩,⟨⟨⟨Z188,Z4032,Z188,Z188⟩,Z1214,Z2019,(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨(R Z522 u107 107),Z4098,(R Z522 u107 107),(R Z522 u107 107)⟩,(R (R Z1450 u25 25) u61 61),Z2304,Z3320⟩,⟨⟨Z749,Z4165,Z749,Z749⟩,Z1570,Z2444,Z3707⟩,⟨Z1002,Z1768,Z2758,(R Z3928 u115 115)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4049,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1298,(R Z2112 u107 107),Z3158⟩,⟨⟨Z577,(R Z4117 u115 115),Z577,Z577⟩,(R Z1479 u125 125),Z2335,Z3388⟩,⟨(R u65 Z824 65),(R Z1612 u64 64),Z2487,Z3764⟩,⟨(R Z1051 u69 69),Z1850,(R Z2802 u114 114),Z3954⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4065,(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1373 u123 123),Z2225,Z3245⟩,⟨⟨(R Z631 u69 69),(R Z4133 u114 114),(R Z631 u69 69),(R Z631 u69 69)⟩,Z1510,Z2365,Z3519⟩,⟨Z868,(R u1 Z1644 1),Z2653,Z3850⟩,⟨(R u70 Z1102 70),(R u6 Z1918 6),Z2847,Z3978⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
