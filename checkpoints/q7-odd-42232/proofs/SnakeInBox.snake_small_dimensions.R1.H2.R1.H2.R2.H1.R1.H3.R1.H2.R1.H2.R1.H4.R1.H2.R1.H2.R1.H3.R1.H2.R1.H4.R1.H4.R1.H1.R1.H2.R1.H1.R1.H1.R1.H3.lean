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
private def s2464782 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195179) (lf 155653) (lf 155653)) (node (lf 89464347826477860678582308) (lf 139650191573046) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 11806208975238779568160) (lf 15772442819)) (node (node (lf 1695919) (lf 3539301) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 15704342630) (lf 12819226795) (lf 12819226795)) (lf 1663051) (lf 68726792478821)) (node (node (lf 10330428896601853558792) (lf 835589) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 855784546461073558) (lf 8265082710607389065360) (lf 141303419347121)) (node (node (lf 14966841503) (lf 16107044881) (lf 14966841503) (lf 14966841503)) (lf 68723839311931) (lf 999919527894007962) (lf 141304224686305))) (node (node (node (lf 565253) (lf 3277119) (lf 565253) (lf 565253)) (node (lf 32438747504683) (lf 123158187999296) (lf 32438747504683) (lf 32438747504683)) (lf 9445602264933327044768) (lf 66527500755045)) (node (node (lf 10403094675) (lf 3539313) (lf 10403094675) (lf 10403094675)) (lf 97318524526761) (lf 129207314768067) (lf 139104396091565)) (node (node (lf 120407060603027) (lf 11274616839) (lf 120407060603027) (lf 120407060603027)) (lf 35737953443865) (lf 1531274456545656852) (lf 1040439)) (node (node (lf 8265006124671624741008) (lf 10201366552) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 139101174472891) (lf 123709890978005) (lf 3416479))) (node (node (node (lf 79791760605864921497911300) (lf 3424585) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1053944579064430763) (lf 138551887888456) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 46734412128323) (lf 62129453998121)) (node (node (lf 46732801187861) (lf 3539325) (lf 46732801187861) (lf 46732801187861)) (lf 12550856883) (lf 15906513101) (lf 61030076833839)) (node (node (lf 6241361941) (lf 819207) (lf 6241361941) (lf 6241361941)) (lf 101716973658265) (lf 2040021) (lf 141304224653533)) (node (node (lf 29139809902627) (lf 11275124776) (lf 29139809902627) (lf 29139809902627)) (lf 1564735) (lf 9298167940976811344028) (lf 3244303))) (node (node (node (lf 1417373) (lf 3359067) (lf 1417373) (lf 1417373)) (node (lf 12684992677) (lf 136354072559706) (lf 12684992677) (lf 12684992677)) (lf 56630151012419) (lf 130307900334283)) (node (node (lf 100615582834835) (lf 12214255621) (lf 100615582834835) (lf 100615582834835)) (lf 103916265447573) (lf 14966972619) (lf 62129454063665)) (node (node (lf 4228128799) (lf 12215001142) (lf 4228128799) (lf 4228128799)) (lf 105016045559979) (lf 1794139) (lf 140754602934462)) (node (node (lf 1368103) (lf 131953475846196) (lf 1368103) (lf 1368103)) (lf 140200686117047) (lf 140202699612367) (lf 3162395)))) (node (node (node (node (lf 1597573) (lf 3309873) (lf 1597573) (lf 1597573)) (node (lf 92919941079177) (lf 119859250413626) (lf 92919941079177) (lf 92919941079177)) (lf 106115691421881) (lf 57731139018789)) (node (node (lf 270353) (lf 3391851) (lf 270353) (lf 270353)) (node (lf 16040583343) (lf 17046683750) (lf 16040583343) (lf 16040583343)) (lf 50033081278531) (lf 62129722662989)) (node (node (lf 6789122479188201341064) (lf 16107217008) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339772813337) (lf 1745107) (lf 8892402629997261095088)) (node (node (lf 53330676293663) (lf 16912621692) (lf 53330676293663) (lf 53330676293663)) (lf 68723570860077) (lf 68725987057755) (lf 9482770506746634698944))) (node (node (node (lf 1613957) (lf 3408193) (lf 1613957) (lf 1613957)) (node (lf 10994520702001000833058) (lf 131954281152576) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1450199766641705027) (lf 62129454243913)) (node (node (lf 12013723795) (lf 3449251) (lf 12013723795) (lf 12013723795)) (lf 132504104607919) (lf 1679437) (lf 1135037413930401964)) (node (node (lf 120409073901723) (lf 12214255623) (lf 120409073901723) (lf 120409073901723)) (lf 106115288719541) (lf 14832803989) (lf 206716307046456)) (node (node (lf 1306066984232058915) (lf 136349643374616) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 139100906021037) (lf 121510733455565) (lf 3547567))) (node (node (node (lf 7379454313395251101828) (lf 3195211) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3288703013) (lf 14227898452) (lf 3288703013) (lf 3288703013)) (lf 55530505183301) (lf 132506789159081)) (node (node (lf 99516339626131) (lf 1105925) (lf 99516339626131) (lf 99516339626131)) (lf 12550824083) (lf 8707854109071898132676) (lf 132507192090799)) (node (node (lf 10537361557) (lf 16107044871) (lf 10537361557) (lf 10537361557)) (lf 136902151184537) (lf 1843353) (lf 140754468831452)) (node (node (lf 29140078370853) (lf 138549740404776) (lf 29140078370853) (lf 29140078370853)) (lf 69823350956091) (lf 53332690034767) (lf 3358995))) (node (node (node (lf 253969) (lf 3375457) (lf 253969) (lf 253969)) (node (lf 1433647) (lf 15033221216) (lf 1433647) (lf 1433647)) (lf 927851487757353094) (lf 131407411962027)) (node (node (lf 12282175639) (lf 12885426181) (lf 12282175639) (lf 12282175639)) (lf 828761849185206420) (lf 8781650092566125297862) (lf 13577312605488510795824)) (node (node (lf 4228112407) (lf 13422960712) (lf 4228112407) (lf 4228112407)) (lf 105015911276699) (lf 12765570287955624935450) (lf 141304359002353)) (node (node (lf 56628003266595) (lf 102266795671606) (lf 56628003266595) (lf 56628003266595)) (lf 105015911309471) (lf 9371954918371161129118) (lf 3211553)))) (node (node (node (node (lf 1335443) (lf 3473717) (lf 1335443) (lf 1335443)) (node (lf 128104984289445) (lf 128655343566906) (lf 128104984289445) (lf 128104984289445)) (lf 141300197744801) (lf 1603338648727093284)) (node (node (lf 1319057) (lf 3285391) (lf 1319057) (lf 1319057)) (node (lf 35737416622121) (lf 139653681234026) (lf 35737416622121) (lf 35737416622121)) (lf 12175328513094859710530) (lf 68726792429645)) (node (node (lf 50031738740763) (lf 16912523388) (lf 50031738740763) (lf 50031738740763)) (lf 31339772715033) (lf 1728707) (lf 1859795)) (node (node (lf 53330676293657) (lf 98966247473176) (lf 53330676293657) (lf 53330676293657)) (lf 68723839311925) (lf 51133398294557) (lf 3187075))) (node (node (node (lf 581639) (lf 3522881) (lf 581639) (lf 581639)) (node (lf 129204227498147) (lf 116561655005256) (lf 129204227498147) (lf 129204227498147)) (lf 13624729795) (lf 66528037642341)) (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (lf 132504104607913) (lf 6241787981) (lf 69826572574827)) (node (node (lf 981886983952629915) (lf 13422362631) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115288719529) (lf 1728663) (lf 140754200363192)) (node (node (lf 15235063971) (lf 100066832859176) (lf 15235063971) (lf 15235063971)) (lf 139101174472885) (lf 139103053766813) (lf 3178765))) (node (node (node (lf 237573) (lf 3211601) (lf 237573) (lf 237573)) (node (lf 7315365933) (lf 136353669906516) (lf 7315365933) (lf 7315365933)) (lf 117111747289283) (lf 131957033337000)) (node (node (lf 117110136316053) (lf 1089553) (lf 117110136316053) (lf 117110136316053)) (lf 33538661720085) (lf 6376005711) (lf 140203773485231)) (node (node (lf 12684894365) (lf 16912449543) (lf 12684894365) (lf 12684894365)) (lf 9150449853405299277976) (lf 16711950549) (lf 1153060608667254972)) (node (node (lf 88253503491431971867082756) (lf 105565196386356) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 34638576148527) (lf 140202833862875) (lf 3211543))) (node (node (node (lf 1302673) (lf 3490145) (lf 1302673) (lf 1302673)) (node (lf 4228243499) (lf 138553498501216) (lf 4228243499) (lf 4228243499)) (lf 12101532530700077023300) (lf 1071986469458690218)) (node (node (lf 6715326495144419672198) (lf 14227767301) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717107957927) (lf 53331750395977) (lf 141303419363565)) (node (node (lf 10805829783) (lf 14630920282) (lf 10805829783) (lf 10805829783)) (lf 855787295844221082) (lf 121510733439131) (lf 141304358969569)) (node (node (lf 783718705347707014) (lf 119858981978166) (lf 783718705347707014) (lf 783718705347707014)) (lf 140200551833775) (lf 1585320401457348688) (lf 3227941)))) (node (node (node (node (lf 1089541) (lf 3391803) (lf 1089541) (lf 1089541)) (node (lf 8560118005452542083208) (lf 139650460008506) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 7121298999747529801888) (lf 61029808136231)) (node (node (lf 1543675923) (lf 3441009) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446957) (lf 138555109113976) (lf 62126769446957) (lf 62126769446957)) (lf 129207314784459) (lf 132507057873069)) (node (node (lf 87421711769747) (lf 1187847) (lf 87421711769747) (lf 87421711769747)) (lf 66524816023605) (lf 1744981) (lf 1040505)) (node (node (lf 123708011454617) (lf 109961363914776) (lf 123708011454617) (lf 123708011454617)) (lf 68723570810909) (lf 68725987057741) (lf 3252619))) (node (node (node (lf 1630343) (lf 3178821) (lf 1630343) (lf 1630343)) (node (lf 129205167055019) (lf 13422608456) (lf 129205167055019) (lf 129205167055019)) (lf 8338874188302428700867) (lf 66527500738601)) (node (node (lf 46732801122323) (lf 3416479) (lf 46732801122323) (lf 46732801122323)) (lf 12282405043) (lf 13758980293) (lf 69826572574799)) (node (node (lf 2214830107) (lf 14630469639) (lf 2214830107) (lf 2214830107)) (lf 136901614297257) (lf 14967005335) (lf 208915598770236)) (node (node (lf 12013887651) (lf 116559507521576) (lf 12013887651) (lf 12013887651)) (lf 139100905971869) (lf 139103053717709) (lf 3293453))) (node (node (node (lf 1679505) (lf 3424597) (lf 1679505) (lf 1679505)) (node (lf 15906218155) (lf 14630551642) (lf 15906218155) (lf 15906218155)) (lf 954875284611965060) (lf 1630363545496281130)) (node (node (lf 7822230220957885309060) (lf 11274616837) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1387141674136010772) (lf 14027448519) (lf 9372026984762365821102)) (node (node (lf 14832607389) (lf 10201735192) (lf 14832607389) (lf 14832607389)) (lf 1414164371881812010) (lf 15101141145) (lf 141304358887615)) (node (node (lf 99517413499043) (lf 123157382692916) (lf 99517413499043) (lf 99517413499043)) (lf 106115691405495) (lf 140202833862815) (lf 3424537))) (node (node (node (lf 1433735) (lf 3391845) (lf 1433735) (lf 1433735)) (node (lf 11879702695) (lf 16107044964) (lf 11879702695) (lf 11879702695)) (lf 15638012103) (lf 1941613)) (node (node (lf 31337759301641) (lf 15033171973) (lf 31337759301641) (lf 31337759301641)) (lf 855785096552530086) (lf 101553901283135817486237712) (lf 141303419363505)) (node (node (lf 12819095707) (lf 1187940) (lf 12819095707) (lf 12819095707)) (lf 1548349) (lf 8191345281055680184474) (lf 141304358772929)) (node (node (lf 31339370061861) (lf 128655075131446) (lf 31339370061861) (lf 31339370061861)) (lf 9371810785588483047582) (lf 15101305041) (lf 3424553))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3309867) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 89464347826474012186542088) (lf 105565599039546) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 11806208975238779502624) (lf 15772442787)) (node (node (lf 927837191354318982) (lf 3359079) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16040452267) (lf 16107044966) (lf 16040452267) (lf 16040452267)) (lf 50033081294923) (lf 59930565189709)) (node (node (lf 10330428900450345598984) (lf 1089638) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1515577) (lf 8855378520966094717072) (lf 141303419314385)) (node (node (lf 8191210140627843104918) (lf 16107315312) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504365) (lf 1810525) (lf 141304224686273))) (node (node (node (lf 1122437) (lf 3309887) (lf 1122437) (lf 1122437)) (node (lf 58827831877675) (lf 12885721152) (lf 58827831877675) (lf 58827831877675)) (lf 9445602263833815416992) (lf 57731273498697)) (node (node (lf 12013707411) (lf 3252619) (lf 12013707411) (lf 12013707411)) (lf 132503030849709) (lf 981897982156300482) (lf 1135039063399416012)) (node (node (lf 120409073885339) (lf 11275395112) (lf 120409073885339) (lf 120409073885339)) (lf 66524816023593) (lf 1531274456545656852) (lf 843831)) (node (node (lf 8265006124671490523280) (lf 10201382936) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 103916399665325) (lf 123709890977997) (lf 3449251))) (node (node (node (lf 110512261243017) (lf 3457353) (lf 110512261243017) (lf 110512261243017)) (node (lf 1417261) (lf 139651399532616) (lf 1417261) (lf 1417261)) (lf 55530505150531) (lf 66527500509225)) (node (node (lf 83418980840616371454885892) (lf 3359103) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12282388643) (lf 14832738501) (lf 110621361578709332299202606)) (node (node (lf 6241624093) (lf 1106020) (lf 6241624093) (lf 6241624093)) (lf 136901614280873) (lf 1745049) (lf 141304224653501)) (node (node (lf 55528088969251) (lf 128654135607336) (lf 55528088969251) (lf 55528088969251)) (lf 35738356244535) (lf 9298167940976811278492) (lf 3260687))) (node (node (node (lf 1679517) (lf 3391835) (lf 1679517) (lf 1679517)) (node (lf 15906218149) (lf 138553095848026) (lf 15906218149) (lf 15906218149)) (lf 13490512067) (lf 130307900334251)) (node (node (lf 10268893331) (lf 12214902838) (lf 10268893331) (lf 10268893331)) (lf 103915996881045) (lf 16040714443) (lf 13577312605488510992464)) (node (node (lf 6375612447) (lf 12483436602) (lf 6375612447) (lf 6375612447)) (lf 105016045559963) (lf 52233044189259) (lf 1153061708313116862)) (node (node (lf 56627600613411) (lf 136351522422836) (lf 56627600613411) (lf 56627600613411)) (lf 140200686117039) (lf 140202699612319) (lf 3195163)))) (node (node (node (node (lf 1204359) (lf 3375413) (lf 1204359) (lf 1204359)) (node (lf 128104447402149) (lf 123157785346106) (lf 128104447402149) (lf 128104447402149)) (lf 106115691421873) (lf 59930162274341)) (node (node (lf 401425) (lf 3441003) (lf 401425) (lf 401425)) (node (lf 8781505959783715651750) (lf 131957099724906) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 58829979639883) (lf 62129722662957)) (node (node (lf 1269787) (lf 16643981317) (lf 1269787) (lf 1269787)) (lf 35737953558569) (lf 14698586323) (lf 9445818464107209818288)) (node (node (lf 35736342732825) (lf 17046683665) (lf 35736342732825) (lf 35736342732825)) (lf 68723570860061) (lf 53332555816989) (lf 9482770504547611443392))) (node (node (node (lf 73735) (lf 3440961) (lf 73735) (lf 73735)) (node (lf 10994736874783114616866) (lf 136352327729216) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13356277955) (lf 62129454243881)) (node (node (lf 12013756563) (lf 3473785) (lf 12013756563) (lf 12013756563)) (lf 106114751766697) (lf 5167996997) (lf 1135039063399170220)) (node (node (lf 120409073868947) (lf 12214919222) (lf 120409073868947) (lf 120409073868947)) (lf 101717107974313) (lf 14295802005) (lf 17249018089)) (node (node (lf 11208532131) (lf 138548666662936) (lf 11208532131) (lf 11208532131)) (lf 139100906021021) (lf 139103053766869) (lf 3383707))) (node (node (node (lf 237585) (lf 3293515) (lf 237585) (lf 237585)) (node (lf 4094042157) (lf 14227914836) (lf 4094042157) (lf 4094042157)) (lf 55531042054213) (lf 136904835670185)) (node (node (lf 117108525670547) (lf 1106053) (lf 117108525670547) (lf 117108525670547)) (lf 6863008549520194945170) (lf 1695823) (lf 140203907735759)) (node (node (lf 12684861595) (lf 16107233392) (lf 12684861595) (lf 12684861595)) (lf 136901614182553) (lf 2040009) (lf 140754468831420)) (node (node (lf 55528357437477) (lf 139649252048936) (lf 55528357437477) (lf 55528357437477)) (lf 35738356211759) (lf 69825498701915) (lf 3522835))) (node (node (node (lf 385041) (lf 3408225) (lf 385041) (lf 385041)) (node (lf 3288719403) (lf 128657893703776) (lf 3288719403) (lf 3288719403)) (lf 1646665) (lf 131407411765419)) (node (node (lf 10671546515) (lf 12885991488) (lf 10671546515) (lf 10671546515)) (lf 846776247694688404) (lf 1712209) (lf 13577312605488242360368)) (node (node (lf 6375596055) (lf 14227767313) (lf 6375596055) (lf 6375596055)) (lf 105015911211163) (lf 1558296054712582170) (lf 141304359002337)) (node (node (lf 100616656707747) (lf 105565330604086) (lf 100616656707747) (lf 100616656707747)) (lf 140200551866551) (lf 1843297) (lf 3359011)))) (node (node (node (node (lf 1597587) (lf 3506485) (lf 1597587) (lf 1597587)) (node (lf 6789194545579406164104) (lf 131953878499386) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115557171377) (lf 1603340847750348836)) (node (node (lf 1450129) (lf 3309935) (lf 1450129) (lf 1450129)) (node (lf 62126769446959) (lf 136355548954736) (lf 62126769446959) (lf 62126769446959)) (lf 129206509478091) (lf 68726792429613)) (node (node (lf 50031738707987) (lf 17046683653) (lf 50031738707987) (lf 50031738707987)) (lf 66524279136281) (lf 1728659) (lf 1859763)) (node (node (lf 87046200935750735069642768) (lf 100065759117336) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723839311917) (lf 53332555767885) (lf 3195139))) (node (node (node (lf 1122439) (lf 3547567) (lf 1122439) (lf 1122439)) (node (lf 129205167038635) (lf 119860189937736) (lf 129205167038635) (lf 129205167038635)) (lf 15235342531) (lf 62129454227529)) (node (node (lf 29138736029715) (lf 3219847) (lf 29138736029715) (lf 29138736029715)) (lf 7084346957107568115856) (lf 7315529805) (lf 69826572574823)) (node (node (lf 981886983818403986) (lf 13422878792) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115288719513) (lf 1827015) (lf 2072701)) (node (node (lf 11476983971) (lf 102265856147496) (lf 11476983971) (lf 11476983971)) (lf 139101174472877) (lf 139103322218709) (lf 3195149))) (node (node (node (lf 9887797121271134814212) (lf 3342673) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11879686315) (lf 138552693194836) (lf 11879686315) (lf 11879686315)) (lf 918844288368394372) (lf 136355079848104)) (node (node (lf 117110136348821) (lf 1187973) (lf 117110136348821) (lf 117110136348821)) (lf 1387141674337476644) (lf 6375989319) (lf 1144046262788374734)) (node (node (lf 14832378013) (lf 16912539772) (lf 14832378013) (lf 14832378013)) (lf 1531963) (lf 16711852233) (lf 2089087)) (node (node (lf 88255274378863047984037892) (lf 109963242962996) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 34638576148511) (lf 123710025195679) (lf 3227927))) (node (node (node (lf 1433745) (lf 3514795) (lf 1433745) (lf 1433745)) (node (lf 4228243495) (lf 139653010145376) (lf 4228243495) (lf 4228243495)) (lf 12101532526851584983048) (lf 1071986469458493610)) (node (node (lf 1253401) (lf 14228168788) (lf 1253401) (lf 1253401)) (lf 105015777091735) (lf 62127843418185) (lf 132507192107217)) (node (node (lf 12819112095) (lf 15033171985) (lf 12819112095) (lf 12819112095)) (lf 855787295844155546) (lf 121510733373595) (lf 141304358969537)) (node (node (lf 819750800968704134) (lf 123157516910646) (lf 819750800968704134) (lf 819750800968704134)) (lf 140200551833759) (lf 1585320401457348640) (lf 3309861)))) (node (node (node (node (lf 73733) (lf 3440955) (lf 73733) (lf 73733)) (node (lf 8560118009301034123400) (lf 109964048269376) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9445602264933595545776) (lf 13208364209916567142438)) (node (node (lf 1812111379) (lf 3457393) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446953) (lf 139654620758136) (lf 62126769446953) (lf 62126769446953)) (lf 120410416439491) (lf 139104127639757)) (node (node (lf 102815008792731) (lf 1105937) (lf 102815008792731) (lf 102815008792731)) (lf 31339638497305) (lf 186923151433796) (lf 991335)) (node (node (lf 7084274890716363292816) (lf 116558433779736) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 95509714816837451367415836) (lf 68725987057693) (lf 3293443))) (node (node (node (lf 1122313) (lf 3342661) (lf 1122313) (lf 1122313)) (node (lf 129205167022243) (lf 128656283091016) (lf 129205167022243) (lf 129205167022243)) (lf 1613893) (lf 57731139051561)) (node (node (lf 29139004497941) (lf 3441021) (lf 29139004497941) (lf 29139004497941)) (lf 12550840499) (lf 14832738507) (lf 69826572574767)) (node (node (lf 1946378261) (lf 14630838362) (lf 1946378261) (lf 1946378261)) (lf 136901614297241) (lf 122059885166742) (lf 208915598639164)) (node (node (lf 15235113123) (lf 119858042454056) (lf 15235113123) (lf 15235113123)) (lf 7084401006900703232156) (lf 139103053717661) (lf 3326221))) (node (node (node (lf 1286277) (lf 3473749) (lf 1286277) (lf 1286277)) (node (lf 11879686309) (lf 14630568026) (lf 11879686309) (lf 11879686309)) (lf 1630279) (lf 13355938164705535279146)) (node (node (lf 1237015) (lf 11275378728) (lf 1237015) (lf 1237015)) (lf 11363464596172608667668) (lf 14966989007) (lf 1144046262788145326)) (node (node (lf 8117414157133615939732) (lf 11275477032) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1414164371881811994) (lf 16711950489) (lf 141304358756543)) (node (node (lf 99517413531813) (lf 12080414772) (lf 99517413531813) (lf 99517413531813)) (lf 140200686117051) (lf 14967070927) (lf 3473689))) (node (node (node (lf 1695879) (lf 3424613) (lf 1695879) (lf 1695879)) (node (lf 12819243183) (lf 16643981412) (lf 12819243183) (lf 12819243183)) (lf 15638012101) (lf 62129722712165)) (node (node (lf 31338296188937) (lf 15033475168) (lf 31338296188937) (lf 31338296188937)) (lf 855785096552530070) (lf 101553901350691461298487312) (lf 141303419347177)) (node (node (lf 14966579355) (lf 835601) (lf 14966579355) (lf 14966579355)) (lf 35738222026805) (lf 999920078253867162) (lf 141304224751857)) (node (node (lf 26940786647049) (lf 131953610063926) (lf 26940786647049) (lf 26940786647049)) (lf 1581121) (lf 17248821469) (lf 3457321))))) (node (node (node (node (node (lf 1204357) (lf 3178801) (lf 1204357) (lf 1204357)) (node (lf 89464347826477860678582280) (lf 109963645616186) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 11806208975238511067168) (lf 128658095751330)) (node (node (lf 1187857) (lf 3457383) (lf 1187857) (lf 1187857)) (node (lf 12819226791) (lf 16643981414) (lf 12819226791) (lf 12819226791)) (lf 50032947060803) (lf 59930565189677)) (node (node (lf 10330428900450345582600) (lf 15704342533) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 35737953558581) (lf 8855446076609906966672) (lf 9445818464107210014928)) (node (node (lf 1318945) (lf 16643981329) (lf 1318945) (lf 1318945)) (lf 33539064504349) (lf 53332555817045) (lf 141303956250817))) (node (node (node (lf 1220741) (lf 3350935) (lf 1220741) (lf 1220741)) (node (lf 58827831894059) (lf 12885737536) (lf 58827831894059) (lf 58827831894059)) (lf 1597507) (lf 57731273498665)) (node (node (lf 14161191059) (lf 3408249) (lf 14161191059) (lf 14161191059)) (lf 106114751783081) (lf 1053955576194228418) (lf 1135039063399415980)) (node (node (lf 102815008776339) (lf 12080021511) (lf 102815008776339) (lf 102815008776339)) (lf 66524816023577) (lf 14295916741) (lf 2039929)) (node (node (lf 1335331) (lf 128653061865496) (lf 1335331) (lf 1335331)) (lf 103916399665309) (lf 139103322218715) (lf 3482023))) (node (node (node (lf 6198790635083801870468) (lf 3539273) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288703019) (lf 119860995244116) (lf 3288703019) (lf 3288703019)) (lf 55531042021443) (lf 136905372803273)) (node (node (lf 86321931657363) (lf 3383707) (lf 86321931657363) (lf 86321931657363)) (lf 12282388627) (lf 15906480325) (lf 140203907735787)) (node (node (lf 85837127663781805736280084) (lf 835591) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136901614280857) (lf 1843401) (lf 141304224522429)) (node (node (lf 55528357404707) (lf 131952670539816) (lf 55528357404707) (lf 55528357404707)) (lf 35738356244527) (lf 9298167940976408625308) (lf 3293455))) (node (node (node (lf 1679533) (lf 3490139) (lf 1679533) (lf 1679533)) (node (lf 15906349229) (lf 139652607492186) (lf 15906349229) (lf 15906349229)) (lf 13893181639) (lf 130307900137643)) (node (node (lf 100615985504407) (lf 12482723845) (lf 100615985504407) (lf 100615985504407)) (lf 846777897163571364) (lf 16040714439) (lf 13577312605488510992432)) (node (node (lf 2080595991) (lf 12886089792) (lf 2080595991) (lf 2080595991)) (lf 103916399648923) (lf 1558297154291458122) (lf 140203706269886)) (node (node (lf 56628003282983) (lf 138550545711156) (lf 56628003282983) (lf 56628003282983)) (lf 140200686117023) (lf 17114587343) (lf 3440925)))) (node (node (node (node (lf 1335431) (lf 3391797) (lf 1335431) (lf 1335431)) (node (lf 128104984289447) (lf 12483067962) (lf 128104984289447) (lf 128104984289447)) (lf 141300197744829) (lf 1603340847951945796)) (node (node (lf 663569) (lf 3457387) (lf 663569) (lf 663569)) (node (lf 1450033) (lf 136355146301546) (lf 1450033) (lf 1450033)) (lf 58829979607107) (lf 68727060930637)) (node (node (lf 32437673631771) (lf 16644087928) (lf 32437673631771) (lf 32437673631771)) (lf 35737953558553) (lf 14295916739) (lf 9445818464106941382832)) (node (node (lf 53328528777241) (lf 17046839422) (lf 53328528777241) (lf 53328528777241)) (lf 35738221977645) (lf 51133398294605) (lf 9482761497348356702400))) (node (node (node (lf 188423) (lf 3473729) (lf 188423) (lf 188423)) (node (lf 102816082665643) (lf 138551351017536) (lf 102816082665643) (lf 102816082665643)) (lf 13624713411) (lf 66527500754985)) (node (node (lf 14161240211) (lf 3506553) (lf 14161240211) (lf 14161240211)) (lf 132503030833321) (lf 6241755211) (lf 1957999)) (node (node (lf 837756402579759250) (lf 12483354682) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107974297) (lf 990909030104334484) (lf 17249018041)) (node (node (lf 11476967587) (lf 139648178307096) (lf 11476967587) (lf 11476967587)) (lf 106115557138605) (lf 121510733455517) (lf 3178761))) (node (node (node (lf 368657) (lf 3342667) (lf 368657) (lf 368657)) (node (lf 7315267629) (lf 128657088397396) (lf 7315267629) (lf 7315267629)) (lf 55531042086981) (lf 136355549880520)) (node (node (lf 117110136283283) (lf 139269) (lf 117110136283283) (lf 117110136283283)) (lf 1482805) (lf 5436465227) (lf 140203907735727)) (node (node (lf 14832345243) (lf 16643981319) (lf 14832345243) (lf 14832345243)) (lf 7084382990303170461848) (lf 1646745) (lf 140754468700348)) (node (node (lf 55528894308389) (lf 100067638165556) (lf 55528894308389) (lf 55528894308389)) (lf 35738356211743) (lf 53332690034719) (lf 3178773))) (node (node (node (lf 647185) (lf 3440993) (lf 647185) (lf 647185)) (node (lf 4228259887) (lf 131956428636256) (lf 4228259887) (lf 4228259887)) (lf 44535120437257) (lf 129207851638955)) (node (node (lf 12282159251) (lf 13422362629) (lf 12282159251) (lf 12282159251)) (lf 846777897163456660) (lf 53331750412361) (lf 13577312604388730732592)) (node (node (lf 6375858207) (lf 14228267092) (lf 6375858207) (lf 6375858207)) (lf 102816351084699) (lf 122610379350219) (lf 141304359002305)) (node (node (lf 100617059377319) (lf 109963377180726) (lf 100617059377319) (lf 100617059377319)) (lf 140200551866543) (lf 53332689952801) (lf 3391779)))) (node (node (node (node (lf 1597603) (lf 3522869) (lf 1597603) (lf 1597603)) (node (lf 8560118009301034123428) (lf 136351925076026) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197728441) (lf 13134568226422339960868)) (node (node (lf 1712273) (lf 3375473) (lf 1712273) (lf 1712273)) (node (lf 35737416605737) (lf 138554572243056) (lf 35737416605737) (lf 35737416605737)) (lf 120410282221763) (lf 139104396091627)) (node (node (lf 10404224882845128286226) (lf 17046741118) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35737953542185) (lf 14698569923) (lf 1728691)) (node (node (lf 106113677910173) (lf 102264782405656) (lf 106113677910173) (lf 106113677910173)) (lf 68723839311901) (lf 68725987057749) (lf 3219847))) (node (node (node (lf 1237127) (lf 3391811) (lf 1237127) (lf 1237127)) (node (lf 102816082649251) (lf 123158724870216) (lf 102816082649251) (lf 102816082649251)) (lf 14161633475) (lf 62129454227497)) (node (node (lf 46730922074131) (lf 3375485) (lf 46730922074131) (lf 46730922074131)) (lf 8855234388183685070992) (lf 7315628109) (lf 62129856897103)) (node (node (lf 981886983952621714) (lf 14227767303) (lf 981886983952621714) (lf 981886983952621714)) (lf 136902151184567) (lf 1826967) (lf 68726792364093)) (node (node (lf 12013854883) (lf 105564391079976) (lf 12013854883) (lf 12013854883)) (lf 139101174472861) (lf 139103322218701) (lf 3244301))) (node (node (node (lf 1286289) (lf 3375445) (lf 1286289) (lf 1286289)) (node (lf 11611234469) (lf 139652204838996) (lf 11611234469) (lf 11611234469)) (lf 954873085387358340) (lf 1925227)) (node (node (lf 6641530511650192507012) (lf 10200743941) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1387141674337476628) (lf 7449862223) (lf 1144046262788374702)) (node (node (lf 12684861589) (lf 17046683655) (lf 12684861589) (lf 12684861589)) (lf 34638710399003) (lf 16711852185) (lf 1720444884026638398)) (node (node (lf 88255274414894044026257412) (lf 116560312827956) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 69823216705591) (lf 17114603743) (lf 3277079))) (node (node (node (lf 1695889) (lf 3539297) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 835684) (lf 7449600047) (lf 7449600047)) (lf 12101532530700077023240) (lf 1062978719843958954)) (node (node (lf 18143619768329) (lf 14630469637) (lf 18143619768329) (lf 18143619768329)) (lf 105015642841239) (lf 62128917192781) (lf 141303419363561)) (node (node (lf 14966595743) (lf 15033573472) (lf 14966595743) (lf 14966595743)) (lf 846779546229620890) (lf 122610245066955) (lf 141304358904033)) (node (node (lf 819750800901554310) (lf 12214632502) (lf 819750800901554310) (lf 819750800901554310)) (lf 7084410014100092207262) (lf 1585320401457250336) (lf 3326245)))) (node (node (node (node (lf 172037) (lf 3522875) (lf 172037) (lf 172037)) (node (lf 8560118009301034107016) (lf 116561118134336) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602264933595545760) (lf 1908841)) (node (node (lf 1234000593027235859) (lf 3482023) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 91880723694654925561987088) (lf 139654889193596) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 129206509461699) (lf 139104127639725)) (node (node (lf 120407194837147) (lf 1187975) (lf 120407194837147) (lf 120407194837147)) (lf 66524279119913) (lf 186923151433748) (lf 991287)) (node (node (lf 8264866511433774596240) (lf 119856968712216) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115557187765) (lf 68725718556749) (lf 3326211))) (node (node (node (lf 40134926082057) (lf 3375433) (lf 40134926082057) (lf 40134926082057)) (node (lf 837765199746654370) (lf 131954818023496) (lf 837765199746654370) (lf 837765199746654370)) (lf 46734143692867) (lf 66528037642313)) (node (node (lf 46731190542357) (lf 3473789) (lf 46731190542357) (lf 46731190542357)) (lf 12148170915) (lf 15906480331) (lf 69826438324327)) (node (node (lf 6241394717) (lf 15033171975) (lf 6241394717) (lf 6241394717)) (lf 106115288703145) (lf 1843413) (lf 1711436585126035516)) (node (node (lf 8338730055520019054755) (lf 123156577386536) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9298023808194401632412) (lf 9298167940976811344076) (lf 3162383))) (node (node (node (lf 1417349) (lf 3490133) (lf 1417349) (lf 1417349)) (node (lf 12685025453) (lf 128657491050586) (lf 12685025453) (lf 12685025453)) (lf 56629748359235) (lf 131407546245347)) (node (node (lf 30238247673875) (lf 12080021509) (lf 30238247673875) (lf 30238247673875)) (lf 103916265447603) (lf 16040730831) (lf 1144045712696787118)) (node (node (lf 1302559) (lf 12080021521) (lf 1302559) (lf 1302559)) (lf 1414163272302936090) (lf 16711753881) (lf 140754603065566)) (node (node (lf 774711505958748292) (lf 12080431156) (lf 774711505958748292) (lf 774711505958748292)) (lf 106115691372719) (lf 17114587355) (lf 3490073))) (node (node (node (lf 1433759) (lf 3457381) (lf 1433759) (lf 1433759)) (node (lf 16040468655) (lf 16912449636) (lf 16040468655) (lf 16040468655)) (lf 15638077641) (lf 68727060930667)) (node (node (lf 10330320810210796666888) (lf 819205) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 828762948696850582) (lf 132505178595533) (lf 132507057856721)) (node (node (lf 12819095703) (lf 1187942) (lf 12819095703) (lf 12819095703)) (lf 35738222026797) (lf 999920078253801626) (lf 141304224751841)) (node (node (lf 57727649128485) (lf 136351656640566) (lf 57727649128485) (lf 57727649128485)) (lf 35738356228145) (lf 17248821409) (lf 3522857))))) (node (node (node (node (node (lf 1335429) (lf 3211569) (lf 1335429) (lf 1335429)) (node (lf 89464347826477860678565896) (lf 116560715481146) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 11806208974138999439392) (lf 59930430971973)) (node (node (lf 139273) (lf 3359083) (lf 139273) (lf 139273)) (node (lf 16040452263) (lf 16912449638) (lf 16040452263) (lf 16040452263)) (lf 58829979623499) (lf 68727060930661)) (node (node (lf 10268893333) (lf 16107044869) (lf 10268893333) (lf 10268893333)) (lf 31339772813353) (lf 8855446076609906933904) (lf 9445818464107210014896)) (node (node (lf 53328528793625) (lf 16644186232) (lf 53328528793625) (lf 53328528793625)) (lf 68723570860085) (lf 53332555817037) (lf 141303956119745))) (node (node (node (lf 1351813) (lf 3375425) (lf 1351813) (lf 1351813)) (node (lf 58827831861283) (lf 128655746220096) (lf 58827831861283) (lf 58827831861283)) (lf 5033730115) (lf 66528037642343)) (node (node (lf 10403111059) (lf 3424633) (lf 10403111059) (lf 10403111059)) (lf 132503030849705) (lf 1053962173398212802) (lf 1080994218401956012)) (node (node (lf 120407194820755) (lf 12080701492) (lf 120407194820755) (lf 120407194820755)) (lf 66524279021593) (lf 14832804037) (lf 8121032761)) (node (node (lf 2885984291) (lf 131951596797976) (lf 2885984291) (lf 2885984291)) (lf 139100906021045) (lf 123709890977949) (lf 3514795))) (node (node (node (lf 7379382255801213173892) (lf 3162443) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3020251173) (lf 123159530176596) (lf 3020251173) (lf 3020251173)) (lf 46734412161093) (lf 136905372803241)) (node (node (lf 99516071190675) (lf 57349) (lf 99516071190675) (lf 99516071190675)) (lf 12550824099) (lf 15906611405) (lf 132507192090831)) (node (node (lf 10805813403) (lf 1106022) (lf 10805813403) (lf 10805813403)) (lf 136902151184553) (lf 2040033) (lf 139104127525053)) (node (node (lf 55528894275619) (lf 136350717116456) (lf 55528894275619) (lf 55528894275619)) (lf 35738356244511) (lf 1826911) (lf 3326223))) (node (node (node (lf 918828892453732484) (lf 3318163) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8707709976289488486564) (lf 15033204832) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 13893165251) (lf 131407411962059)) (node (node (lf 10671562903) (lf 12483338298) (lf 10671562903) (lf 10671562903)) (lf 846777897163571348) (lf 16040845519) (lf 111225344864161882050265136)) (node (node (lf 6375596059) (lf 13422362641) (lf 6375596059) (lf 6375596059)) (lf 103916399583387) (lf 1558297154291458074) (lf 141304359002361)) (node (node (lf 56628540153895) (lf 139650057355316) (lf 56628540153895) (lf 56628540153895)) (lf 105015911309487) (lf 17114587295) (lf 3490077)))) (node (node (node (node (lf 1597575) (lf 3424565) (lf 1597575) (lf 1597575)) (node (lf 128105521160359) (lf 12483084346) (lf 128105521160359) (lf 128105521160359)) (lf 141300197744825) (lf 1603340847951945764)) (node (node (lf 1187977) (lf 3539307) (lf 1187977) (lf 1187977)) (node (lf 35737416622125) (lf 138554169589866) (lf 35737416622125) (lf 35737416622125)) (lf 12175256455500821782594) (lf 68727060930605)) (node (node (lf 50031738724379) (lf 16912449541) (lf 50031738724379) (lf 50031738724379)) (lf 66524816023607) (lf 1794259) (lf 9445818463007429755056)) (node (node (lf 53330676293661) (lf 92369177608216) (lf 53330676293661) (lf 53330676293661)) (lf 35738221977629) (lf 68725718605909) (lf 3162371))) (node (node (node (lf 319495) (lf 3506497) (lf 319495) (lf 319495)) (node (lf 129204361732267) (lf 139650862661696) (lf 129204361732267) (lf 129204361732267)) (lf 15235326147) (lf 57731273269289)) (node (node (lf 7748434236364146507923) (lf 3539321) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132504104607917) (lf 5436448837) (lf 62129856929895)) (node (node (lf 981871590655615122) (lf 12886007872) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614297269) (lf 1827027) (lf 16712016057)) (node (node (lf 12013838499) (lf 98967321215016) (lf 12013838499) (lf 12013838499)) (lf 106115557138589) (lf 139103053766861) (lf 3227913))) (node (node (node (lf 630801) (lf 3178833) (lf 630801) (lf 630801)) (node (lf 4094009381) (lf 131955623329876) (lf 4094009381) (lf 4094009381)) (lf 97926090784102505085681668) (lf 136355549880488)) (node (node (lf 99516339658901) (lf 1187845) (lf 99516339658901) (lf 99516339658901)) (lf 33538930286629) (lf 5436465223) (lf 140203773485263)) (node (node (lf 10805813397) (lf 16644104312) (lf 10805813397) (lf 10805813397)) (lf 9150449853405433495704) (lf 2039961) (lf 139104060407996)) (node (node (lf 55528894341157) (lf 102266661453876) (lf 55528894341157) (lf 55528894341157)) (lf 69823350956087) (lf 15101321435) (lf 3162391))) (node (node (node (lf 9961593105864873607174) (lf 3473761) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7449485359) (lf 136354475212896) (lf 7449485359) (lf 7449485359)) (lf 57729796874249) (lf 1071986469458690250)) (node (node (lf 12282224791) (lf 13422862408) (lf 12282224791) (lf 12282224791)) (lf 1499191) (lf 62128917192783) (lf 132507192107241)) (node (node (lf 10805829787) (lf 14630469649) (lf 10805829787) (lf 10805829787)) (lf 855787295844221098) (lf 122610379350171) (lf 141304358969585)) (node (node (lf 100617059360931) (lf 116560447045686) (lf 100617059360931) (lf 100617059360931)) (lf 140200551866527) (lf 53332555735073) (lf 3195173)))) (node (node (node (node (lf 873787397950718084) (lf 3359035) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8560081976655523119240) (lf 138550948364346) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197695649) (lf 7449944167)) (node (node (lf 1204243) (lf 3408241) (lf 1204243) (lf 1204243)) (node (lf 62125695672361) (lf 139654083887216) (lf 62125695672361) (lf 62125695672361)) (lf 129206375243971) (lf 132507057873101)) (node (node (lf 10404368998033204142098) (lf 139271) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737953542169) (lf 14698569875) (lf 15168323762)) (node (node (lf 123708011454621) (lf 105563317338136) (lf 123708011454621) (lf 123708011454621)) (lf 68723570810925) (lf 53332555767837) (lf 3227907))) (node (node (node (lf 1368199) (lf 3490115) (lf 1368199) (lf 1368199)) (node (lf 129204361715875) (lf 13422592072) (lf 129204361715875) (lf 129204361715875)) (lf 15235375299) (lf 66527500738633)) (node (node (lf 46731190509587) (lf 3391869) (lf 46731190509587) (lf 46731190509587)) (lf 8855301943827497320592) (lf 14027432139) (lf 62129856897071)) (node (node (lf 1286173) (lf 14228185172) (lf 1286173) (lf 1286173)) (lf 101717107875993) (lf 1630359) (lf 208915598770268)) (node (node (lf 15235080355) (lf 109962437656616) (lf 15235080355) (lf 15235080355)) (lf 139100905971885) (lf 139103322218653) (lf 3260685))) (node (node (node (lf 1417361) (lf 3391829) (lf 1417361) (lf 1417361)) (node (lf 12684992683) (lf 123159932829786) (lf 12684992683) (lf 12684992683)) (lf 954875284410613892) (lf 1630363545496281162)) (node (node (lf 7822122132367603810436) (lf 10201636888) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1387139475112755220) (lf 14027448523) (lf 1080995317913600174)) (node (node (lf 14832345237) (lf 17046757502) (lf 14832345237) (lf 14832345237)) (lf 11584834534455803985946) (lf 16711950537) (lf 141304358887647)) (node (node (lf 99517145063587) (lf 119858847760436) (lf 99517145063587) (lf 99517145063587)) (lf 96114251522628260181950494) (lf 140202833862863) (lf 3408153))) (node (node (node (lf 1302663) (lf 3375461) (lf 1302663) (lf 1302663)) (node (lf 11879702699) (lf 15704342628) (lf 11879702699) (lf 11879702699)) (lf 12101532530700077006856) (lf 1071985919098699946)) (node (node (lf 31338296188951) (lf 14630821978) (lf 31338296188951) (lf 31338296188951)) (lf 105015642742935) (lf 62128917192777) (lf 141303419363537)) (node (node (lf 10671579287) (lf 819217) (lf 10671579287) (lf 10671579287)) (lf 855786745484361882) (lf 999920078253867210) (lf 141304358904001)) (node (node (lf 1384489) (lf 12214648886) (lf 1384489) (lf 1384489)) (lf 9371810785588751483038) (lf 1585320401323032608) (lf 3408169)))) (node (node (node (node (lf 303109) (lf 3277117) (lf 303109) (lf 303109)) (node (lf 1400875) (lf 119859653066816) (lf 1400875) (lf 1400875)) (lf 9445602264933595480224) (lf 62129454243941)) (node (node (lf 10134659219) (lf 3506545) (lf 10134659219) (lf 10134659219)) (lf 91882494582086001678942224) (lf 129207314800843) (lf 139104396091597)) (node (node (lf 102814874558611) (lf 10201653272) (lf 102814874558611) (lf 102814874558611)) (lf 66524279119897) (lf 186922681532436) (lf 1040487)) (node (node (lf 8265006124671624773776) (lf 123155503644696) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115557187741) (lf 68725718556701) (lf 3350935))) (node (node (node (lf 79790579942186610048679940) (lf 3408201) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1053937981860438178) (lf 136352864600136) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55530236715075) (lf 66528037642281)) (node (node (lf 46732801155093) (lf 3506557) (lf 46732801155093) (lf 46732801155093)) (lf 12148170899) (lf 14832771277) (lf 61030076833871)) (node (node (lf 4093878293) (lf 15033491552) (lf 4093878293) (lf 4093878293)) (lf 136902151184565) (lf 1745097) (lf 1711436585126035516)) (node (node (lf 1351717) (lf 11275108392) (lf 1351717) (lf 1351717)) (lf 9298023808193998979228) (lf 8265136760400524181660) (lf 3211535))) (node (node (node (lf 1679493) (lf 3539285) (lf 1679493) (lf 1679493)) (node (lf 15906250925) (lf 131956025983066) (lf 15906250925) (lf 15906250925)) (lf 56630151028807) (lf 131407546245291)) (node (node (lf 10256632915856606773254) (lf 12080685108) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 103915996995733) (lf 13893198023) (lf 1974385)) (node (node (lf 2214846491) (lf 12080783412) (lf 2214846491) (lf 2214846491)) (lf 105016045559987) (lf 1117015867118911640) (lf 140754603065534)) (node (node (lf 810742502000967812) (lf 128654940913716) (lf 810742502000967812) (lf 810742502000967812)) (lf 106115691372703) (lf 14967070879) (lf 3522841))) (node (node (node (lf 1695903) (lf 3506533) (lf 1695903) (lf 1695903)) (node (lf 11745452199) (lf 17046683748) (lf 11745452199) (lf 11745452199)) (lf 8560226109437932765320) (lf 62129722712141)) (node (node (lf 10330428900450345598996) (lf 1089636) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 855785096552431766) (lf 132506252353743) (lf 141303419347153)) (node (node (lf 14966579351) (lf 15704662122) (lf 14966579351) (lf 14966579351)) (lf 35738222026781) (lf 990912328639266970) (lf 141304224751809)) (node (node (lf 57727649128457) (lf 138550679928886) (lf 57727649128457) (lf 57727649128457)) (lf 11806208975238779568176) (lf 9445746397716005126304) (lf 3162411))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a7e096800500cd 0x2a8631086311505 0x2a8453a862714f1 0x2a1430f8a928c4f) (w 0x5a550c62714f6 0x22ea551c5110a26 0x2a9e39b8aa58f46 0x2aa608580b1015d)) (q (w 0x1efa555c7bf00dd 0xc03787931166 0x2abe2258a34955b 0x1a1c558c3910e71) (w 0xaec1ce83709567 0x127c2f08576956b 0x1a7434d8066956f 0x1ef4458884e9573))) (q (q (w 0x1e3c45887b09577 0x2afe0018abd80a6 0x2b063008603002d 0x2b0e30084a10ce9) (w 0x1eca562c78f0005 0x2b1e02987b38f2a 0x6fc0de47bf8f7e 0x99425e80669593)) (q (w 0x5a565c6710cee 0x2ae2566c2c70592 0x16bc0334acf8756 0xc0e78abc95a3) (w 0x1e8442b851c957b 0x178c2f0808295a7 0x2b5e3d2887c95ab 0x1d9256cc12b0af5)))) (q (q (q (w 0x221256dc3ef0bce 0x2fc4ec4885913a 0x22e44524add933e 0x1d72570c87915bf) (w 0x2b963658ae38ed2 0x2b9e1f783ed0105 0xd9638a83650af5 0x15fa574c4bd0e91)) (q (w 0x1abc5344aeb897a 0x12f412c806695db 0x2bc63b7875c95df 0x221a579c2890105) (w 0x2bd645a8887918a 0x196257bc6810cad 0x8ec33b4af98cf6 0x2bce2728af295f7))) (q (q (w 0x2ba2114c26b0451 0x112c3084ae98976 0x202c462888295fb 0x220e1c382d29017) (w 0x2bfe15c832f05f9 0x2032580c3b10845 0xfc40414adf95be 0xb5c46e4b0387e6)) (q (w 0x1c6c4804b05867e 0x7c00e82d6960f 0x205e3d588169613 0x1cc2584cb0911b9) (w 0xcd43984b05960a 0xb1416180169617 0x2c3e2c4873a961b 0xb92588c5dd0a75))))) (q (q (q (q (w 0x23144614b138e26 0x2c5e56b8810962b 0x20fc58cc8b910ad 0x2c7643988129637) (w 0x2c8616b8b1f90ba 0x2c8e43e889d10b5 0x1e9c42e4b258a3e 0xae419582fc964f)) (q (w 0x2cae40682d69653 0x19a596c71f1225 0x1b340414b2f8766 0x17743b04b318bce) (w 0xd1c158821a9667 0x2cde3d48814966b 0x2ce628585a10af5 0xcc459dc3e105fd))) (q (q (w 0xae419482fa967b 0x2d0619f8730967f 0x1cc25a1c7231201 0xf8417f8421041a) (w 0x23e40c888e90ee6 0x2d1619c81850a8e 0x2d1e010801d0a3d 0x1084161827903e1)) (q (w 0x1dcc1f082fb05fe 0x23e40c888e9066a 0x2d260c288c90a8e 0xba41d7854101ad) (w 0x7c400881ab05ca 0xae457f8b3f050a 0x2d2e19a88c90032 0x244c5a2cb451691)))) (q (q (q (w 0x2d0c47089010e3e 0x2d26583890b01b6 0x22945a6c8b9116d 0x2d462dc8748969f) (w 0x148a5a9c33105fd 0x127c2c04b558b2a 0x1e943fd4b578bb6 0x2d661c0873a8ff7)) (q (w 0x2d6e15c832f05f5 0xdc25aec2c105f5 0xca420e4b5f874e 0x191c4834b618762) (w 0x1a1c30f860e96c7 0x2d9e15d837096cb 0x2da628785dd0af5 0x23625a1cb4311c1))) (q (q (w 0x2dae323890103ce 0x2db645388a91055 0x229a3f0c8b10fc1 0x21cc3ee4b6f8f46) (w 0x19a5b9c8ad16e3 0x22e443c4b758d42 0x241a5bcc83f16ef 0x18745b5847709ee)) (q (w 0x2c125b5c0210036 0x2032582c01f003a 0x2dee414880d9172 0x244c5bec71f1201) (w 0x23c42c2852296ff 0x215c2a3854111f2 0x6c08287d70f42 0x22fa5c0c021003a)))))) (q (q (q (q (q (w 0x148c42e873b0f4e 0x15041c0858911e2 0x1d9c3b8890f11f2 0x744748b7d1226) (w 0x1aec0374b838042 0x1eac46187550d72 0x172c2c485f310d2 0x23e44878913120e)) (q (w 0x1e1c3bf87730f0a 0x1ae646688c71706 0x17dc35dc7a310d9 0x148c27b878790b2) (w 0x23b448385850f57 0x152c32388f911e2 0x236439885470a82 0xc0c010801d0642))) (q (q (w 0x233614280829187 0x106a5c1c5cb0be5 0x1cc446c8379041a 0xbfc46e831b05b2) (w 0x2e0c48983e116b6 0x1e843d3886b1026 0x1614291885710ba 0x151c2a088f911e2)) (q (w 0xc0c35c88c311d2 0x8400f801d1702 0x1e643e08b4901b6 0x1f8c08b81150fa6) (w 0xbbc06f87d10f2a 0x59400088c71686 0x1d8208bc90b00a2 0x1f5a106c75f1662)))) (q (q (q (w 0x41416d82d9901a 0x1ae600f801d0036 0x2cb2461cb1510d1 0x2c6c23b4b2d8ee6) (w 0x23e447884f7168e 0x151c2a088ed120e 0x1cc430e864b0c8e 0x23644748901165a)) (q (w 0x1ae4181831b062e 0xf041aa8b5b11ba 0x8400d890b022e 0x1f8c08a8b4901b6) (w 0xbbc06f87d10f2a 0x59400088c71686 0x2372000cb0700a2 0xfac1b840518d72))) (q (q (w 0xf645ae41178582 0xd56552885882cb 0x2cfa35ccaa5101d 0x1a7c5ba479587c2) (w 0x8400f86108fc7 0x2cb65928afc918f 0x1fe2598c6b90e75 0x1dcc5bf47f99152)) (q (w 0x1ff63d487fc967f 0xdda5a1c3b10e99 0x10ac2344b498256 0x2dd62e385f496bb) (w 0x23c259fcb3f11d1 0x1e8442b854116aa 0x243c0c881050fae 0x244c3b8876711f2))))) (q (q (q (q (w 0x8400e801b16fa 0x1d344874b3f967e 0x10042c1859506f2 0x1e8c42b882b0a46) (w 0x4143eb87d90f42 0x8400e801b0322 0x2e061bc837096ab 0x148c2c28b3311e9)) (q (w 0x2cce3eb87a110ae 0x1d341bc83b100a1 0x148c2c18595121e 0x4143eb87a110ae) (w 0x146010801d0036 0x203c1ad87a31035 0xe8446e88e505b6 0x243c3a683790762))) (q (q (w 0x7c00e85830b2a 0x236427b8b6291cb 0x18745b5820308ee 0x1fdc010801f0036) (w 0x2382582cb05107e 0x1e9c4098b05168a 0x148c42b885d0f42 0x8400e805111ca)) (q (w 0x2df44898b5511d2 0x1504478854711f2 0x2372028c54b11da 0x1f5c5ad87a11656) (w 0x6441e7810511c2 0xf0400f801d0036 0x23845ad8b0891cb 0x1e843d38813160a)))) (q (q (q (w 0x2c165a3885710ba 0x23940828b331225 0xf0458288e90322 0x23e447888ed00a2) (w 0x2cfc2a385410a96 0x36c010801d0036 0x22e443540018002 0x1e1c291405190ae)) (q (w 0x241c2ca87aa8f0f 0x743b3876f121e 0x152c4768b7f0042 0x151c47c854111e2) (w 0x231c5bc84768f57 0x191c48388fd09ee 0x2364398861d118f 0xc0c010801b0642))) (q (q (w 0x152c476854711f2 0x16545a1890e91cb 0xc44470490f8b06 0x241c32388d91696) (w 0x1e8441f847709ee 0x6c487852310ae 0x23e40798021003a 0x23b42a088f10a8e)) (q (w 0x187447288e90a96 0x2362470c3030e62 0x238446e831b118e 0x8400d87310c3a) (w 0x23b42a388f90606 0x407b87ab0a96 0x1c4c338400181b6 0x1eae27b85f481ef))))))) (q (q (q (q (q (q (w 0x1e7e037879f0f8d 0x1f1e15d839d05c9 0x242a463c69f00cd 0x231a000c001160e) (w 0x81a463c3b9076e 0x1b1457848d98536 0x23961a2873091c3 0x23a6482868111f9)) (q (w 0x1002421c89d1085 0xf843b049058786 0xf8c3668762921f 0x2b462d88ad0960b) (w 0x14ec05385b10259 0x2c1e28785810aee 0x2c263118625136d 0x2c2451c863b1381))) (q (q (w 0x28f431d89c49657 0x2cfe2a08a549667 0x2d1618d803d0209 0x1d243a583b315a1) (w 0x2d2e1da874c968f 0x1a8434f8ad100ce 0x18ec47f4b55968e 0x2ccc53c4b6391de)) (q (w 0x290c31d8a7e9667 0x254354870e96d7 0x14ea5bec05700b2 0x25f25bfc0350072) (w 0x256c2a589690c5e 0x152c31789329707 0x1b2c0418923128e 0x151c4ba4b839706)))) (q (q (q (w 0x190431989be970b 0x26dc31a8a36970f 0x28d24dbcb33170e 0x299a599c54b0a8e) (w 0x16dc3544b878a8e 0x2bca5c4c4c700ce 0x2e2e3ae876107ca 0xbe25c6cae90945)) (q (w 0xed45974b8f8662 0x2a605480f0965f 0x1d343a585bb0fc5 0x2cbc34f8b509723) (w 0x15ea5a8c7831722 0x12e422b4b938a16 0x22c44234457885a 0x73418d82d6908f))) (q (q (w 0xf243aa4b95817e 0x2e5e58b860e8eab 0x2afa5cac1cd172a 0x43c089848d090e) (w 0x88c11385670aca 0x2d5e2878b569733 0x18345cdcb230a35 0x21ea5cfc44b173b)) (q (w 0xb52553c60d154e 0xe4439d4ba1817e 0x22fc593851c9747 0x2e9e3878982974b) (w 0x2b125d4c6810e6d 0x2c943064ac58f22 0x2eb6225860c9757 0x1c6c4be4baf8c6e))))) (q (q (q (q (w 0x2ece38c898c9763 0x14725dac62112f9 0xf6c20f4bb7817e 0x2eee5d889869773) (w 0x14a5dec71d12c1 0x161428d4bbf8f62 0xc641bd82d29783 0x1c6c2a589869787)) (q (w 0x2f1e38d8986978b 0x112c4b68bc98a82 0x21e43068bc512d2 0x2f2e05f851e978b) (w 0x15744af896d12b2 0x261c4b483430aa6 0x18843118609043a 0x6fc049808f0c3a))) (q (q (w 0x2f3605d82d48c13 0x1c3c5e7c647178d 0x24c3048bc50cf2 0x2f1a304c857012a) (w 0x24c047821d0e56 0x2f443968bc697a3 0x25b2304c1bf0c12 0x152c4b4844b0a82)) (q (w 0x19ec30f8bc497a3 0x18264bf86091306 0x93e1278249080d 0x1e4a3dfc7bf00dd) (w 0x2ec07f47939166 0x1c844c64bc58316 0x1826304897c97a7 0x1cda5eac77b0e91)))) (q (q (q (w 0x6dc0f84bd78b36 0x2d405e8abe97b3 0x2f6e48c88cf010a 0x2e9a5eec6810e71) (w 0x25404986790cf6 0x2f542c1851a974f 0x1a0433d89891306 0x25b431d860d0cf2)) (q (w 0x2f442a5854112d2 0x256c43c885712fe 0xafc06b4bdf8c12 0x15446982e505da) (w 0x101c0fd810497c3 0x1e8c3d3882b0fba 0x64439488a7115a 0x112c28f4be3864e))) (q (q (w 0x25d42a2896917cb 0x18325f3c63917c6 0x5a341c683089a 0xba421282bd057e) (w 0x247446980b117b6 0x25943418be717b7 0x25b45f083790762 0x257c0e181cb037e)) (q (w 0x2f9e0798639039a 0xde41d88be312c9 0x2fa615c8bbc97c7 0x20ac2004beb85ca) (w 0x229c4b087a30786 0x64417487290572 0x2f8c4b289630162 0x2fac1bc83b1074e)))))) (q (q (q (q (q (w 0xc9c5f3853d12ea 0x21e442b81bf12fe 0x261c31c81cd12be 0x2f9e304895b17be) (w 0x23c08480e91779 0x2c428f4beb8122 0x25a44b6844b17d6 0x2f9c4ac854d0a86)) (q (w 0x2f9e5ef898710ae 0x150c4b48baf12d9 0x16544ba4beb8a9a 0xde44b4873d0a8a) (w 0x2fac4b68be1175e 0x258406e800297db 0x2c415c878f0202 0x14b417287910fba))) (q (q (w 0x160c1bc87b10f4e 0x1cdc39c8053115a 0x112421f8bd70e52 0x14244b48975007a) (w 0xc9c5f6853f0a7a 0x183421d8beb12b2 0x2145f389890d02 0x6fc4bf8919119e)) (q (w 0x70c0e588b710f2 0x261c31c81cd12be 0x376304895b17be 0xf242e387611319) (w 0x64420085f30782 0xe9c3a2896512c6 0x2fa417583790762 0x229c3d1882b10da)))) (q (q (q (w 0x160c4ac8303130e 0x2f9e181872897af 0x1bc0a084ed0bed 0x1e643e687c10186) (w 0x37c3e787d30f22 0x100420381690522 0x2c404c82eb06f2 0x25940c881050206)) (q (w 0x21417783290572 0xc0c4af8919119e 0x21b43ee8bbd007a 0x22b43d187a71056) (w 0x25a44ba8be7114e 0x18e428c853f0a7a 0x30e4ac895b130e 0x3745f381bf17ad))) (q (q (w 0x257c5ef89870c72 0x506304895b039a 0x1d3c1a787830d4d 0x15c17582b90e9a) (w 0x1f3c06f416980b2 0xf1c0fd87910206 0x14c20084070f62 0x2f44b1819105de)) (q (w 0xe9c4b2834f016a 0x5a41bc83b117c6 0x1e9c41587dd0282 0x2f9c45388ad0f46) (w 0x257c48c88cf010a 0x25b434189590606 0x7340e580dd0186 0x18244ad8639037e))))) (q (q (q (q (w 0x25fc43c8bdf130e 0x1e043298ba68283 0x25a45d7867b1306 0x5a64c3897f0a8a) (w 0x25b40b4814112e9 0x6fc0e680dd0186 0x21e45ef860912b6 0x19e42c1874e8283)) (q (w 0x1e66306851b02d3 0x1ec402985970a39 0x1114001878f0f22 0x246446780850f32) (w 0x1e043a8478f8d06 0x19ec28d89830b06 0x25a45d7844b0cf2 0x25c3c789750a8a))) (q (q (w 0x50405882e101ae 0x215c4bf805511a6 0x25b44c3863912be 0x70c5ef80dd0186) (w 0x18244ad81cd0396 0x1cda0a0c1bf10f2 0x15144ba87518b2a 0x26243408baf12d2)) (q (w 0x25fc061896d0282 0x73445b8879037e 0x2f7c4c3860912b6 0xcb45de40c381ba) (w 0x7344af80dd0186 0x18244ad8bdf130e 0x37619484228187 0x152c4b4862312f9)))) (q (q (q (w 0x25f20a0cbb1130e 0xce410e46098e46 0x2f6a3c7c093011e 0x414197879189e2) (w 0xf4190895f08ee 0x256c0e681cb0386 0x6fc30489610f1e 0x30c3d0883f0fae)) (q (w 0x152c4b48bd10282 0x25d40c8854112da 0x261c2a789590a8e 0x1e4408246099762) (w 0xf4190895f08ee 0x256c0e681cb0386 0x64430486470e5e 0x25d44b4895912da))) (q (q (w 0x152c2a7854117a2 0x20fc3eb81bf0a8e 0x2ec44c380c30f42 0x13dc37646098282) (w 0x1e4627b86e28f1f 0x25f4357854712ea 0x1e6633d854b12d2 0x1ec619782b905c9)) (q (w 0x25fc30487991305 0x261c06187a1112e 0x21ea061c1411762 0x183439e8609954a) (w 0xec44c486810b2a 0x25d45f0896d06f2 0x151c2a7854117a2 0xf844b04799867e)))))))) (q (q (q (q (q (q (q (w 0x25f438f8723131a 0xd1c10e872b0842 0x1e644af81cd12b6 0x23c0a080c312ca) (w 0x6fc4bf80930122 0x1cf2061cbb1130e 0x2c94309414186aa 0x15444b4896d0896)) (q (w 0x1b74386473d8aae 0x1e663d488308dbb 0x2943d4c6050e2d 0x35c16f80110026) (w 0x154469854101b2 0x112c59242df81e6 0xb7c5dd47cd975e 0x1f763b4874885bf))) (q (q (w 0x2622418c7690e95 0x19e44bf86810e96 0x12942c04aa585be 0x1dec38c898697af) (w 0x20c44c68aa517b7 0x1a0433d89891306 0x2a9616f897f0cf2 0x171c2f988c30ea9)) (q (w 0x12941ba858112c6 0x29415f80a1047e 0x36406b80110026 0x1d3c0c885830a52) (w 0x260c35389650d62 0x2ecc4c3877b0efe 0x15c02a88d312ea 0x3cc03a807300b2)))) (q (q (q (w 0x230e4bf898d05be 0x2f7e3c086a70e9d 0x16402b88c30b4a 0x17ec5ef48c385be) (w 0x16fa5efc05900ae 0x2f6c353874f0a52 0x15c02a88c317be 0x230e4c682df00b2)) (q (w 0x1d323d5c1910f55 0x2c8c2914bdb8b4a 0x2f445f0c61317bf 0x14a44b68bb3130e) (w 0x230c058874d0b06 0x230e06182df154a 0x4c05282bf0f51 0x14a406c80d70022))) (q (q (w 0x234c3b38be38e9a 0x234c5f14be780aa 0x2f8e07982df00aa 0x18c43948ae10c1d) (w 0x1da44b28983064a 0x2f9c4c38be30eda 0xb7c07980c31186 0xf8420c48c3954a)) (q (w 0xc0c192896112ca 0x1e8445287290e3a 0x24c048860f10f2 0x2f7a570cbb3176a) (w 0x2f444b686130b2a 0x30c39e89750a82 0x2ed61a187309767 0x26245708bb3130d))))) (q (q (q (q (w 0x30c16f8aa51186 0x112c5f042df8162 0x15744ba89690b2a 0x2e9439b473d8e7a) (w 0x1f344b448c38b2a 0x261c46189750ab2 0x150c4b645598e7a 0x2cb22acc6810ab2)) (q (w 0x15344b486370896 0x25642a1896d0162 0x1cf64c380c305be 0x18744c1877b174d) (w 0x21f43098afd0cf6 0x112c28f885b0f4a 0x25b439e855d12d2 0x25642ac89890a86))) (q (q (w 0x30c4bf80b105be 0x2e9c3bd898885bf 0xce417e45598d02 0x1e9628b812c8e7b) (w 0x1b923e6c44b0a35 0x15644c148c38536 0x1a5438545598cf6 0x2a9604a80930d8a)) (q (w 0x1c402a80ad025d 0x2e96197896095c3 0x8125d3c1910be5 0x1aec45342058536) (w 0x4400986048d77 0x1e3c3d3889e914f 0xb4c58b8afc8f4f 0x1c7c4be4bb3839a)))) (q (q (q (w 0x17c25f1c98d17c3 0x2fc16b4be789ee 0x17542ee85be97d3 0x2f8e02c805517c6) (w 0x183a5f5c43308d1 0x229c38b4bed839a 0x2f265e4897c97df 0x2f8a5f8c72312c1)) (q (w 0xbaa5f1cbbb0a82 0x1e9c4384bf3819a 0x2fd608585668f4f 0x1cec5fbcb4d10d5) (w 0x6441c88bf98be6 0x2ff636d866e97f7 0x2ffe4608b3705a5 0x1e863d088b70e6d))) (q (q (w 0x22de4bf86c50e15 0x1cea5bec09316f9 0x1d6c2114c01870e 0x300e04980910832) (w 0x2441f083350841 0x300a602c7730126 0x19a411f4c03867e 0x2b040538376980f)) (q (w 0x1dbc5ad86d70cd2 0x1d4039891d11a6 0x2f8c3b287171776 0x1d142e285c30a16) (w 0x261a604c05500b2 0x30244b08c0b8e3a 0x234c56086d69813 0x303603a8073123a)))))) (q (q (q (q (q (w 0x16041bb866b0949 0x1c5c60680130256 0x30243b78c0f8eca 0x1542e285c30a16) (w 0x1d145f1807500b2 0x3046343860c9813 0x303a604c5fb1811 0x1de42e285c30a16)) (q (w 0x15460483bf0eee 0x2f8c03a805900ae 0x1dcc6054c098e8a 0xb0415d8961077e) (w 0x15c02a87451812 0x2b0c1b685809813 0x2ef21b6c7150942 0x302e4c38bbd8582))) (q (q (w 0x15c40958c0d0e2d 0x4460387168ae3 0xdc42b8812f15c2 0x1543b28c0b06de) (w 0x2f8c039807100ae 0x2bd432c4ae19812 0x302e33d860e980f 0x8fc0dd81b90e2d)) (q (w 0xb52606c07300ae 0x2ef41b74c0f901e 0x1b143b24bbd981a 0x170c2e2850b177a) (w 0x261c57087690eea 0x30245f1805900aa 0x1c5c1b68acc95c3 0x247446986690cbe)))) (q (q (q (w 0x2b34355836c8cbf 0x15c469865f06de 0x142c5f1891d00b2 0xb4c06189788cbf) (w 0x1cfc45d87a3101e 0x25844af83050722 0x160c38b82c10576 0x1e8e4bf867d0a16)) (q (w 0x1e8c389857106e1 0x25942e185c50cbe 0x1dc44c489830eca 0x2b843b3876f0ee6) (w 0x2f8c02c80551812 0x170e33e87368ae3 0x1d8232fc87310e1 0x1db448745718ae2))) (q (q (w 0x17cc35d87288f47 0x190c39446bb8322 0x1645e485be90e3 0x1f040374acd80aa) (w 0x24419f8b008f83 0x2c7416a4ae18126 0x1ca258ec85d1603 0x2e145dd4bbd914a)) (q (w 0x2b365668bc98bd6 0x226a604c4f708e1 0xf41014c0d913a 0x2d3c39441e783ce) (w 0x304e5b78728969f 0x196260ac61f12f9 0x30344164b999732 0x25946028bf0982f))))) (q (q (q (q (w 0x306e1d383f49833 0x5421982cb0e2d 0x148a60ec4690026 0x1a1c5d64c1f8896) (w 0x2c1c25080169843 0x14ec07682c10586 0xb140964c238a1e 0x309603880550582)) (q (w 0x2c36469891d1619 0x154613c0ab0259 0x2f8c2b84c2980e2 0x4c0538bd68ae3) (w 0x2106454884097af 0x1712615c2b90e2d 0x261c02a80590a82 0x22a46074c2d9762))) (q (q (w 0x151c6164c0f9176 0x1602616cbb1130e 0x10c42c04c2f8cda 0x1f62586cc25161a) (w 0x10c423447d99152 0x261c2a5891d00ea 0x15c45e94c259762 0x30942c08c2906d2)) (q (w 0x2f8c38b8b0d12c2 0x1d45f58acd0a1e 0x2ec44c3854b123a 0xcbc1d382e686d3) (w 0x216c29180bf12be 0x30c308887d113a 0x2c1c4bc8bd10c46 0x129407880d70ae3)))) (q (q (q (w 0x247403a805917ae 0x25b4038805511a6 0x152c4b4854f12b2 0x143c29d897d0e26) (w 0x2b040768bf0961b 0x14ec4be88d3123a 0x2f8c566850f06d2 0x35c21b85709583)) (q (w 0x2b045eb8b0d01e2 0x1642c1871312fa 0x154469891d00ea 0x30b42d5896d00e2) (w 0x152c4b4854f12b2 0x2b3428783690a76 0x15c65f18bb1130e 0x2f443118bdf0c21))) (q (q (w 0x25e4061854b12d2 0x2fc4698c230b06 0x1c405482b912be 0x24745f183690a76) (w 0x256428785710e2e 0x25b45d889870a9e 0x25f45668c2d0b56 0xda6454887a8153)) (q (w 0x1c5a2b8c6090c1d 0x1e8444b487b8582 0x22a442c47a18dc6 0x1cdc1aa851a90b3) (w 0xc02560c6870896 0x187c3064acd8582 0x1bb614d86ec961b 0x146a5e9c7670eb9))))))) (q (q (q (q (q (q (w 0x112c2388bdf9636 0xfac18044718c3e 0x146c591861097c7 0x1d741ed878c97d7) (w 0x23cc4634c238eca 0x15044f148c793aa 0xa42964c258772 0x30943f18c2d804a)) (q (w 0x1f743a688c70a12 0x1da43b78a98918f 0x940aa87e2984b 0x30ce21684a49863) (w 0x1ef261acb1705a5 0x52c2bf47bd9162 0x15f421a84a4986f 0x2b5656a8c398af6))) (q (q (w 0x27ba60ecc1d0a75 0x1d841f98c3b8e46 0x24dc52580830bce 0x14ea61ec6cd0d96) (w 0x2d743b08c3f82fa 0x2d7603b853f0bce 0x14b2620c94f0105 0x253c041850916ba)) (q (w 0x73461a8bec96bb 0x30c42a08b5c9887 0x1b343658c3d0fba 0x217c28e4b5d984a) (w 0x205451988330b0a 0x2fc0a582d515aa 0x2ccc49989990fc6 0x1b3436586c511de)))) (q (q (q (w 0x20563ee869f06f2 0xce456ac7231325 0x204416a80bf131e 0x2ecc306887d113a) (w 0xde440a86230896 0x1bbc39883030cf2 0x1d82612c7690fba 0x30f61f98c318bce)) (q (w 0x2b9c6184c458106 0xc146214c318106 0x1874323896112b6 0x1dbc3af870d07d6) (w 0x311e4bc80950126 0x2fc4408b3705a9 0x30c4b689590c26 0xc0c2a0854f17a2))) (q (q (w 0x257c62386ef0e62 0x2a941d083a712ca 0xde43ee867912f2 0x311e3b780a90e9a) (w 0xcbc4ad81e712c1 0x2044169895f0686 0x21f445c889d0fee 0x25a4311861310f2)) (q (w 0x152c5e880c312b2 0x25f439883030a9e 0x79e33c876f0dde 0xae417e8bd90e2d) (w 0xfd439785350a5e 0x1cc038891d15c2 0x310c183896090f3 0x21e44af83bb180a))))) (q (q (q (q (w 0x1c3430e864712b6 0x311c0f3875d0ebe 0x1d344bc867906f2 0x2540548aa50fba) (w 0x1dbc02a80570126 0x1d2425f870a83cf 0x20c46587e300ce 0xf8c1d983b50816)) (q (w 0x140425f874890f3 0x270237ec6fd15c3 0x27aa5ecc9b10e46 0x2f646218315060e) (w 0x312639189f4988f 0x31366238c4b94ea 0xfd413d870b0cf2 0x150449b4c4f86f2))) (q (q (w 0x314649183151766 0x20c49789331286 0x191c37e8c4f07e2 0x17541bc861d0c8a) (w 0x1d742f285e710f2 0x313e3b781e70ebe 0x2fc08282d905a9 0x24dc48f803d0322)) (q (w 0x24bc499893f1246 0xb341a683f10106 0x1a7c2804c538606 0x9ec62ac7070e1a) (w 0x152c629833907ea 0x313c39885410a9e 0x17542f285e710f2 0x79c3b7875d0ebe)))) (q (q (q (w 0x1bcc570487986f2 0x56412e83ba8de7 0x27da570c7490e1e 0x1ccc5ae89f5184a) (w 0x2c7428d4c4f8e4a 0x268c2c280bf18a7 0x112c6128a5b14d2 0x1c8c53a4c2586f2)) (q (w 0x20546278c2518af 0x313e392873316ba 0x1d1c1dd814b16d2 0x151c3798ae104ca) (w 0xd1c19c834b0a96 0xb3432387310606 0x1dbc0f388790d96 0x5e40a58a9e95c3))) (q (q (w 0x177428787610af6 0x30944a18c44953f 0x151c40a8a9f189e 0x2d7439883030a9e) (w 0x1f74132869f0dde 0x1b2c36687330e4a 0x20563b781e710f2 0x24dc4a183071765)) (q (w 0x1504499892b1246 0x1e8c1f280831706 0x1b2c36683790ec2 0x2faa54fc76f03ce) (w 0x2da60e68b5d8896 0x2d4431789371286 0x232c4a389331246 0xeec54f85e70106)))))) (q (q (q (q (q (w 0x1b3436582cd03ce 0x5642c18ae110f2 0x31444994a9f902a 0x15042df4ae1925e) (w 0x2c245704b518a8e 0x2a7c0328b5095c3 0x129254fc81502b2 0x160429d8b098862)) (q (w 0x2dfc041817902fa 0x177428785af0ec2 0x79c3b78815153e 0x21e436686cb0d8a) (w 0x288c1bd8c4c902b 0x1f345024879941a 0x1f3450d4a9f940e 0x216c54f837b143a))) (q (q (w 0x734307887d113a 0x21e443ecbd9188e 0x247a43cc3e307e2 0x20c4918937172a) (w 0x179c2f28b2b153f 0x1b3443c875e96a3 0xf941f9887c90f3 0x1d845728a9f1656)) (q (w 0x79c595887916a2 0x20c433c874d0b06 0x15043b7854b102a 0x1b3438648798a9e) (w 0x1c8c495487d854e 0x27b25a8c947153f 0x309651c8b838e46 0x311e5ce8c458896)))) (q (q (q (w 0x2c02626cc3b1495 0x289442e80bf06f6 0x188c28d8a0f1346 0x31346238c250896) (w 0x2c062f28ae490bb 0xc0c1a3833910b9 0x1d3432385830e62 0x152c40a88790a9e)) (q (w 0x2d44618485d8ede 0x1b341f6875e90f3 0xdc1f58acc96a3 0x2d446188879006a) (w 0x2c043b781e710ba 0x1cc419c8a9e90bb 0x30c44a38ae10c8e 0xde440a83a116a2))) (q (q (w 0x79c42e86791062 0x1504580876f0a96 0x217601b88cc902b 0x29d43918b0313e9) (w 0x83440a8b0103ce 0x250c58081e70ede 0x16bc5844815902a 0x5f42bd85810a76)) (q (w 0x2dfc366808302f2 0x143c3b0875d11c2 0x2c040f3876f0bba 0x18345bc847290f3) (w 0x264c466c44b007a 0x268a566c9ef13da 0x1c8c5258a39119a 0x312c5958bd9159a))))) (q (q (q (q (w 0x19e437787310686 0x146c58d8472919b 0x2704566c44b007a 0x2b865258a391346) (w 0x215e45c88570a35 0x2b545c18acd1875 0x2b3439189b0959b 0x312c3a4858315c2)) (q (w 0xb74398861d0c8e 0x10cc38b88cd1062 0x14ec2a7845b08d2 0x2c04573854b183a) (w 0x5f42a083f303ce 0xb763b785e70eba 0x1f8c47d858511ed 0x1bbc398834d0772))) (q (q (w 0x160c3ee874d118e 0x238a463c76f0e4a 0x2b3648188cd8e46 0x1cc41a683b90fc6) (w 0x1dbc3ee874d0dde 0x6fc6228bea8fbb 0x16fc0ab82eb15ab 0xaca570c7470d3e)) (q (w 0x2b84418870f076e 0x2cac3b78731069a 0x90456a81bc95c3 0x16fc02f80651546) (w 0x2b84377883102b2 0x7cc38a87110de6 0x23843ee88c71656 0x2c0404185e70eba)))) (q (q (q (w 0x1dbc2a5881510f2 0xf945738c4d03ce 0x153c2a0854707e6 0x2c040f3808305ba) (w 0x277439189cc8483 0x191c398834305bb 0x1dbc1f988150482 0x312c58081e70106)) (q (w 0x79c580808307e6 0x160c5cf89ee8483 0x1f8c1dc874d1722 0x1c8c4e688e313da) (w 0x1bf438586790c3a 0x1d742ea8c551896 0x904366827b07e2 0x79c2a58b01102a))) (q (q (w 0x2e7c52546f38ede 0xee43a68b910b06 0x240c4ee8a390fc6 0xfc440a8c4b0de6) (w 0x1bf438586790c3a 0x1754580854b18aa 0x1b343b781e70eba 0x1dbc106824104f6)) (q (w 0x2ed20f3cb0103ce 0x2bfc54f420d8c8e 0xd401b8815124e 0x306a0f3c1e7128e) (w 0xe0451342418762 0x55406b46f39422 0x1b8a37ec2e905ca 0x13dc35786290cfa))))))))) (q (q (q (q (q (q (q (q (w 0x18c03283ba8fbb 0x105420682f8902b 0x16d42db8066882b 0x16ec2dc806690f3) (w 0x52c5748066918f 0x2e4c54fc57704ca 0x2a8e28585ab0e9a 0x2b5603180610d4d)) (q (w 0x2012570c6351185 0x201614e806f0f7a 0x1a92573c0ad17dd 0x2b2a351c6a300ca) (w 0x1a961bb836f0296 0x1ce4580cb4d112d 0x1c6c5254b038dca 0x2de63438a489613))) (q (q (w 0x1d84273817f0105 0x127421c4b7f8ebe 0x2f6638f8a549707 0x7b45ec877316fd) (w 0xbe45258b0914a2 0x25b419881650582 0x1a1c5814b09926e 0x2fbe38f8a4a96ff)) (q (w 0x306e0b781470339 0x1d9260ec50f0e2d 0x19f45264c258bba 0x311e11d836e988b) (w 0x2aee27c8abb00dd 0x106c210839f0339 0x179c2ea8c31054a 0xe7e3af876109ce)))) (q (q (q (w 0x2952618c71d14a1 0x162439b4c4b8e42 0x6d40d9836e989f 0x10e021810898a3) (w 0x293262ac1ad03bd 0xe843a54c598cf6 0x317611c836e98b7 0x201a07bc0f706dd)) (q (w 0x1ece14e80530f66 0x15da62fc5890b85 0x1e4c0014c618b06 0x27bc3b98c4a8f27) (w 0x153c1cf4c639612 0x318c1a3893712da 0xe7e58489ef1896 0x21ba631c6470e61))) (q (q (w 0x17d444dc89b113a 0x319e146821c98cb 0x1ce2634c5891489 0x219c3dc4c6b8cfa) (w 0xe6416a47b980a6 0xe6439d4c6d8176 0xe7c61843998b36 0x1d821cfcb0913de)) (q (w 0x96411f4b098baa 0x1ef63de806e9863 0x19a637c23306dd 0xdc234bc6970d32) (w 0x51c20e4c7182f6 0x31d639089ee98e7 0x203a444c8b91111 0x19942bf480f9152))))) (q (q (q (q (w 0x22a63918a4a8ccb 0x1c3a446c89d1119 0x312a383c70709ba 0xe7c1ec89ef07b6) (w 0x227603283be873f 0x1002625c1590b8a 0xada63bc191062e 0x76c11f4c7984a6)) (q (w 0xa422b4c7b83ae 0x30ce25c8c3288af 0x77260dc0911835 0x9c0ef41dd804e) (w 0x1166014845883bf 0x7c2229c02908a5 0xdc0fa41f1806e 0x67e048819e83eb))) (q (q (w 0x36215bc093056d 0xdc0f940d9804a 0x3c601a80f083e7 0x672579c03915e5) (w 0x914114419d8122 0x11e01980468453 0x1120d1c0910345 0x2440d040458066)) (q (w 0x66e048819a8343 0xad2159c0930565 0x9406b42b58126 0x35601280d481af) (w 0x1412281c0950a05 0x2542804505812a 0xce01980488a03 0x11a2014c02908a9)))) (q (q (q (w 0x25428340498072 0x11a63b48aa488ab 0x1f1a283c09318f1 0x1dfc62d47c7867e) (w 0x315612a8c54954b 0x13e2020c01b0081 0x23427d44f9811a 0xfe00d803e89f7)) (q (w 0x37a227c021089d 0x7c0e940df805a 0x74600f81d083a7 0xa720eac01f03a9) (w 0x2240c9429d8116 0x22e045829e8327 0x2fb214fc7771609 0xaec5af4b058c4a))) (q (q (w 0x2f1618b8bc496bf 0x2e2a3c1c78316a9 0x18a46104b558072 0x2f5e28b8bd69717) (w 0x2e7a573c0ab15cd 0x18ec5d94b9f8c46 0x2bee3018afa9767 0xa3cbc7970005)) (q (w 0x1e74001479b8f36 0x1e763db80528007 0x14a3dac7b500a5 0x1f0c03740538f76) (w 0x1be3e2806e8f6f 0x2723ddc7c90139 0x1f940a2409d8f96 0x5163f381448f87)))))) (q (q (q (q (q (w 0x6a23e2c7eb0351 0x20dc21441a98fda 0x10a641a84288f93 0x5123e5c87310c9) (w 0x21cc3e4414590e6 0x1f7e41987de8f93 0x2723f2c8331039 0x2314430409d9066)) (q (w 0x1eee46287ba8fcf 0x20623e2c8c50f89 0x22e443147eb9172 0x6a645c81a88fdb) (w 0x1f3a214c8b90851 0x22c43ff47cf9162 0x1fbe45987ee8fff 0x2122400c8b31001))) (q (q (w 0x228c3d748199166 0x1f4e45187d28f5f 0x1e5a3f8c8a30fe1 0x22443ce47979146) (w 0x1ede44887b68f3b 0x1e6a40ec8671095 0x219c037479b90ce 0x1fd641287f480df)) (q (w 0x14a001c8250005 0xd400b4053904a 0x1ee03d8016806b 0x5a412c8c9002d) (w 0xe400b4037806e 0x1de03b80168073 0x5a03cc079002d 0x247400b48339236)))) (q (q (q (w 0x20de49d8016906b 0x5a424c92d002d 0x250c00b484b9246 0x218e4a3801690c3) (w 0x5a432c91f002d 0x24cc00b4867924e 0x22464ab801690e7 0x5a451c94f002d)) (q (w 0x254c00b48b1927e 0x22e649580169167 0x5a462c92f002d 0x252c00b48c9926e) (w 0x2e0058082802f 0x20a006c00d0105 0x232c041400f801e 0x10601580408107))) (q (q (w 0x10201fc02b007d 0x21c01f4041810e 0x11e0118046807f 0xca022c0230089) (w 0x9dc28340338046 0x232e0138c548a0f 0x20ca00cc0191049 0x234c41a482591a2)) (q (w 0x20e46980829067 0x212241ac8f7106d 0x236c425483791ce 0x212e47f88609093) (w 0x2192430c90310c5 0x237c433486391ae 0x219e477887290cb 0x228a439c9151121))))) (q (q (q (q (w 0x23ec4584891921a 0x22c648888b29147 0x2312459c8e31171 0x23cc46448b991d6) (w 0x5e4848016918b 0x310a464c0a917a9 0x72c30748d18c4a 0x644190840691ef)) (q (w 0x19bc12c86769223 0x247625084389237 0x247e1e1830b07fd 0x248e18a81cd05a5) (w 0xba4173826103b9 0x24ae0e68882924f 0x269c4fd81911209 0x24161818345065e))) (q (q (w 0xbfa496c0630259 0x24be1658035006e 0x24ac499c6b90e71 0x276a49bc3870d0e) (w 0x24ee60087370d0e 0x273249fc0ed05f5 0x29da495c9f51256 0x264a4a1c67d0d0e)) (q (w 0x263a4a3c3210616 0x251e4a389b1061a 0x772019c08f0065 0x252e17382ed057a) (w 0x253e31a863f14f5 0x1c5a4a9caed14d5 0x143628689578c02 0xaf630182bd0e2d)))) (q (q (q (w 0x2bb654487231401 0x250c545868114f1 0x2f56306884a9287 0x25e2610c6810c19) (w 0x5ec09642df85be 0x315635786569887 0x316e548868114fd 0xf561e483d513d5)) (q (w 0x31e6390871f13ed 0x31f6535858914b9 0x269c4d187dd1331 0x19dc48d823c98ff) (w 0xa0c14381bc9903 0x5d60ba819c9907 0x3216539858914c9 0x321e4fc868113e9))) (q (q (w 0x322627a84ef0f7d 0x3a352c23b0d49 0x2982645c5e50bce 0x19ca646ca6f0b12) (w 0xdec4914c8f845e 0x324e226851a9923 0xb0c0f84c958b26 0x1d341da8ab8992f)) (q (w 0xcec3984c998e92 0x1f9c4438b989937 0x2c00688349733 0x1d2a4b8c971001e) (w 0x16ec2dc8ab9165e 0x13dc23a4c9d9932 0x32860898abe993f 0x2a32651c61d0c1d))))))) (q (q (q (q (q (q (w 0x32964868987193a 0xffa653c71305f5 0x1472654c29b062a 0x5642df4cab8b0a) (w 0x32be028851a995b 0x32c654584f71475 0xb4a659c29b1221 0xe0e1c181c98392)) (q (w 0xffa65ac0e905f5 0x7f41ff4cb78536 0x32e627885f083fb 0x78e0f281e31559) (w 0x7964bd89450f7d 0x2eda65dc63b15f9 0xc6c590c0bf1642 0x112c42c851a997b))) (q (q (w 0x33062258a7a997f 0x164e2cb8593158d 0x114c033842d186d 0x30b42968553098a) (w 0x30de132850b0b56 0x2ba42bf80a11885 0x2a8c61b815500ce 0x1d24132850b185a)) (q (w 0x30ca551c5ab0e9a 0x2ae43a54c2d89c2 0x1d2454f857a986f 0x13d43714a9f8e9a) (w 0xf423b4c438d12 0x3c00580369987 0xe1406082d4998b 0xdec0c48400998f)))) (q (q (q (w 0x180c11886709993 0x31dc5bd82d49997 0x153c46b4b7b817e 0x2b44667c0bf199b) (w 0xde41d980a905aa 0x2d2a668c74b0e92 0xf245114b4b8b62 0x335605f8c1e99a7)) (q (w 0x153c2a588d710ce 0x2c9c00280070012 0xecc2c1881315a2 0x33463a5874919a2) (w 0x256266bc44b0c29 0x110428d4cd98a9e 0x336e085857a8883 0x337616182c510e5))) (q (q (w 0x280258ecb1d0a39 0x2dea66fca2f0786 0x2ae45a34ce186f6 0x2ecc53f4ce39696) (w 0x2efc2c9844099cb 0x1ef455587c10f2e 0x2d142f784768883 0x2fc01e844b0f9a)) (q (w 0x2dc459388111086 0x112c23945939026 0x160c1bc874c99cf 0x33ae05e810499d3) (w 0x2afa676c0b90a39 0x33be16983830382 0x7400d80010201 0x33c630487388003))))) (q (q (q (q (w 0x17ca65cc5991971 0x2242679c8bf0cbe 0x344244cf5801a 0x33e6312861099ef) (w 0x213402989170005 0x165463440038922 0x3c0068864922f 0x1002634c95f0016)) (q (w 0x33f61c08cfb8322 0x2f3267fc4b70a01 0x327c4984385870a 0x20a25e6c0310056) (w 0x28406a4c9f8fd6 0x7bc17c4d018292 0x17d425885f29a07 0x34160bd857e8963))) (q (q (w 0x159a683c631137d 0x180c38b4d09821e 0x1b8a686c2c31a17 0x31da279c4f30cfe) (w 0x343e1e4867f86f6 0x1c5a684c58b1a11 0x15da688c517058a 0xdec6544d059a0a)) (q (w 0x344e3a085769953 0x322268ac31719c1 0x1a3c3724c89811a 0x153c4d34297852e) (w 0x346618d8ba09a2f 0x1b8a35cc6b91801 0xf143df4d1b8d1a 0x347e3cc88749a3b)))) (q (q (q (w 0x33ea3d7c7af0f69 0x12e42294cfb8792 0x6442024d21885a 0x1a3c39c4d238642) (w 0x340a1c4c3890d1f 0xe2c39d4d038586 0x1a3439b4d258b36 0xe246928bbf0b32)) (q (w 0x32de1bd8cb68713 0x183a2c6c58d0a35 0x7346054d2586d2 0x34a61bc82d29a4f) (w 0xeea693c6351a4d 0xc5c5d04d2b84ca 0x34b614983fe9743 0x29ea697c7e51181))) (q (q (w 0x11dc4b34d318d0e 0x29f2043c08d010e 0x3c01a4d338896 0x1c4c6404d35801a) (w 0x34de05982d49903 0x134c0b6c16d1555 0x34ee0bb80f09a73 0x147269ec7791611)) (q (w 0x163c58e4d3f963e 0x2b1c69c4d41870e 0xcbc17c4d398062 0xe5c34987389a87) (w 0x2af60e38abc9a8b 0x25d4006800b1145 0x113e255844e9147 0x101a6a3c3eb06dd)))))) (q (q (q (q (q (w 0x225a6a4c3950316 0x35365708d4b96ee 0x1baa6a7c1cd1a49 0x30c26a8c29b0c7e) (w 0x30c65b383750502 0x354e1b8825706ed 0x15fa6aac14d06e9 0x16145db4d578246)) (q (w 0xeac26280669ab3 0x16ac3a687490752 0xee40334d5b9546 0x3441734d5d876e) (w 0x35860e7860e9abf 0x10026b1c0490a75 0x111455f4d1f9a3e 0x1dcc3b04d65889a))) (q (q (w 0x1cfa6b4c3db1acf 0x35ae1c885f717ee 0x2edc6b6c0510be5 0x112c5d54d6f8322) (w 0x35ce38f88609ae3 0xa6c48f4d75922a 0x35de45d8738923f 0x1e3a499c93305a9)) (q (w 0x1a1c319885b181a 0xac42ca80170a46 0xd1c10e88fb051a 0x73445c88db0a8e) (w 0x9c16a82d70722 0x8c0048007000a 0x23fc2a088f30896 0x35e62a088f3199e)))) (q (q (q (w 0x333e2a08ccf11e5 0x112c0e68b630c21 0x151c47d4b6391de 0x333c29185951af7) (w 0x112c6bc8813164e 0x23fc2a088f311de 0x22ec49d4ccf8a96 0x1e1442c88e7002e)) (q (w 0x22cc45c85230582 0xc2418b80bf0b2a 0x23bc43188fb0896 0x1cc42a5854f0a8e) (w 0x1447f8ccf0606 0x23cc1668009000e 0x182439d4ccf8a82 0x5c43083871716))) (q (q (w 0xb0432388e711fe 0xc6c2ca88b311b6 0x151c43188fb0612 0x2400380050a9e) (w 0x23bc667854111e6 0x2e2c4304d798a96 0x73446d8647002e 0x217c56b8b3705ae)) (q (w 0x14225852310b6 0x165447f8009000e 0x23bc43188fb017e 0x142a5854f0a8e) (w 0x15044798009000e 0x240a667cd79199e 0x33a42914d798e3e 0x22045938b3705aa))))) (q (q (q (q (w 0xde46294ce990fe 0x19e43a4874b0b06 0x218c05f8ce90c1a 0x2466788b10a9e) (w 0x112c30e8005000e 0x152c477854111e6 0x1d2466885be98a7 0x3ec2fb4cd18cf2)) (q (w 0x2c64421886b08ee 0x35f627b852310b6 0x160c3a486791755 0x191c47d80171afa) (w 0x314c18d88db0a8e 0x23cc2258ccd017e 0x2466788b10a82 0x23bc30e8005000e))) (q (q (w 0x22825d5c8ff0a96 0xde437182d5166e 0x160c3a4874d0cf2 0x2f52629c4f70f0e) (w 0x2dec1bc874b0cf2 0x23ec0f38915079e 0x238c1a388eb0a8e 0x33a45b188db0672)) (q (w 0x333c45888ef0896 0x1c2a78863017e 0x152c1818009000a 0x1cc42a088f311fe) (w 0xf3c48a4bd59756 0xde41af8b7b0ebe 0x1e1c35685830e9a 0x2f5400b84f718a6)))) (q (q (q (w 0xb3419c82cb11c6 0x236c1a388eb0322 0x23bc2258ce916c6 0xc0c05f8ccf1162) (w 0x150447988ff0a96 0x1c2a788630e62 0x151c47d8009000a 0x1f7c08242cb9756)) (q (w 0x148c3c3885f08de 0x2dec1bc874d0b06 0x24240f38915079e 0x238c0c882cb0c66) (w 0x236c1a3833911d6 0x112c05f8ce916c6 0xc0c477886311f6 0x23fc2a5854f0a8e))) (q (q (w 0x15044798bab0e62 0x1c0048ccf1162 0x164c16b42cb800a 0x1d9c6ba42d7839a) (w 0x2466788b10596 0x2332165c005000e 0x240c16588df0572 0x1b3436580828597)) (q (w 0x164e158821c86bf 0x164a466c5d715c9 0x21822c9c023004e 0xb2c471c8910e36) (w 0xb2e0028009000e 0x240a5b1c7191229 0x2eae4488b7b8e36 0x2f560f683dd05fd)))))))) (q (q (q (q (q (q (q (w 0x3322629c76b0eb9 0x171c3b24cc9878e 0x33a613e82b4999f 0x15da6a0c0bf1a81) (w 0x1dcc3af4d7d8bc6 0x3606213848e9aff 0x1026174840905d5 0x1023cec79d103d)) (q (w 0x207e2fb810509ee 0x1a3a6c1c50b0a59 0x191c2c94397872e 0x1a3e0e68cba8b27) (w 0x2c7216bc0bf05ad 0x32ee1c880bf0b2a 0x361611c83ed06ed 0x19c26c3c28907f1))) (q (q (w 0x1ebc01f4d8984fe 0x362e38d8890807f 0x1e326c6c23906ed 0x2e404e4d8f8d8a) (w 0xb4c12483fe813b 0xfb41b74d91871a 0x7261c681c89b27 0xa6c6cac4f70dd5)) (q (w 0x36662c7851c9b2f 0xbaa6cdc58f0e75 0x10f455f4d9d874e 0x2ebe3438bae9b3f) (w 0x36862fb84d109f1 0x1d7a267c4cf09f5 0xc0227dc77707c2 0x15d42514da383e2)))) (q (q (q (w 0x36965a688288aeb 0x369e14d83911605 0x7c26d4c28703e1 0x1bd43b04dab850a) (w 0x9ec15b4dad8eca 0x1b3c2f087649b5f 0x15dc273866e9b63 0x36d61f08b629b67)) (q (w 0xb2c012802705d1 0x36e62e387609b6f 0xc5c2f28d671171 0x3a407788630106) (w 0x140048db710ca 0xbe40f682fb000e 0x359e56683030596 0x67a6ddc77f0e61))) (q (q (w 0x1c6d44dbd8ab6 0xc6c6b388da9b7f 0x246db886510c6 0xc0c1f08007000a) (w 0xf8417d80e9159a 0x2dec4868acd0596 0xb2c65a4d678606 0x191c6d74dc1959a)) (q (w 0x8c01382130432 0x36f40844daf80ba 0x8c1f98daf05ee 0x3704566805b004a) (w 0xc5418b88db11ae 0x36dc4328d6711d6 0x241818b7b121a 0x146ba8007000a))))) (q (q (q (q (w 0x2452011c009000e 0x236e3b988d78e3e 0x2eaa6b3c7690ec1 0x15040048005000e) (w 0xfac68a88e69757 0x1d826bacacd0782 0x32ec45887670a6a 0x8c1658d7505f6)) (q (w 0x2b345d588f311d6 0x140048db710ca 0x33346bc8915000e 0x1c00288e31af6) (w 0x64407f48e38012 0x218446d87309757 0x33360048007000a 0x238a6bac5951581))) (q (q (w 0x33365bd890d199a 0x2c9c2a78bcb10c5 0x246db886510fe 0x23fc2258007000a) (w 0x183466888b09af3 0x5c46d8d791716 0x16c02f859310c2 0x246db886511a6)) (q (w 0x112c28c8007000a 0x1a3c47f405f91fe 0x1dfc694874c8b27 0x146c2c185951162) (w 0x21fc4408b27166e 0x17c42481cd0b26 0x36dc432861d0896 0x23fc00380050012)))) (q (q (q (w 0x1504462405f91f6 0x1c002854700be 0x23bc47180230012 0x1ddc326405f999a) (w 0xbec29a8b630ec2 0x1c4488acd0596 0x2b346da8009000a 0x1402f889111c6)) (q (w 0x17e6668009000e 0x34f22c9c2871b11 0x164c0f848d387c2 0x2dec2a5890c8b27) (w 0x3bc180405f80be 0x1c0028d8a91b7 0x3bc6d148e38012 0x2b34165800700fa))) (q (q (w 0x1419a8d8a91df 0x17c5668009000e 0x2fc5c082da96c7 0xcec2a0886311e6) (w 0x2b3416581cd11c6 0x212402f802311fe 0xb6e0048007000a 0x2b34471c32f1b15)) (q (w 0x14004800700be 0x1d243be88fa96f7 0x147445885830b0a 0x218c47980bf1b32) (w 0x1ca4486833b0a82 0x204c4068b27114a 0x19e45bd886505b6 0x189402f8023159a)))))) (q (q (q (q (q (w 0x1c41a88ff1092 0x16c477812f0012 0x2c5c5824b7b800a 0x1442488ff05b6) (w 0x237a16dc009000e 0x2dec16d88e391c6 0x2b3402d88ef025e 0x14004800700be)) (q (w 0xb6c1f588d685b7 0xdec46842db959a 0x9c1bc82ea96f7 0x238a012c2cb004a) (w 0x24003800516f6 0x23ac02f8023159a 0x1d2a013c8ff16c6 0x23cc6a088b10ece))) (q (q (w 0x150443283bb10c6 0x243448a832f0676 0x1c002871b0e3e 0x2b3402e805b0012) (w 0x237a02dc67911ce 0x9a012c37b004a 0x20d416d88e700b6 0x21245b1805f0046)) (q (w 0x9e0048007000a 0x23cc5d9854b10cd 0x2294394890d0a82 0x1c0028c91101a) (w 0x23fc31280230012 0x2d8c47588e7004a 0x23bc1af8764804b 0x100414d83c11212)))) (q (q (q (w 0x1442481911222 0x238a02dc009000e 0x14424805f004a 0x965668009000e) (w 0x1c00287711b15 0x1d9c45842db8012 0x1ca4570890d0d0e 0x20ac4168b6f181a)) (q (w 0x23fc0048007000a 0x36c411f48358046 0xde46a382830106 0xb6c47d883500b6) (w 0x5c18080e910c6 0x1d94356835f1b7e 0xfac2ee88ef0ec2 0x23ac01182cb00ba))) (q (q (w 0x14424862516c6 0x2b3447f8009000e 0x8e46b8027004a 0x9614a81cb0401) (w 0x17c01183391b15 0x240038005159a 0x112c592868e800b 0x263188728800f)) (q (w 0x240a011c7690ebd 0x1ae44414005800a 0x16e05f8006804f 0x183c47b81c3157d) (w 0x11342228abc80bb 0x20e1c8873e80bf 0x772165c76b0e91 0xb6e17382eb0686))))) (q (q (q (q (w 0x4ba0b6c4d102d9 0x54c0ce435f829a 0xec40a9874c89a3 0x1ae612a823c8c63) (w 0xada41ac14b0259 0x12e4251484984ba 0x220e25e84a490cb 0xdca46bc4c508a5)) (q (w 0x2b3a46fc159029a 0x1455c48e3800a 0x23ae0028aca91cf 0x2bba033c00500cd) (w 0x1456848ef800a 0x1e0e002878291e7 0x1f8a47dc005165d 0x145c447e3800a))) (q (q (w 0x240e0028b9091ff 0x1a5a37ec0050df9 0x1443c4697800a 0x231e00288c690f3) (w 0xda01cc0050071 0x1403d4037800a 0x2426002892e80f7 0x1da01ac0050069)) (q (w 0x1403c4077800a 0x1a9600286a480f3 0x3312486c0051931 0x145a34915800a) (w 0x2ae60028ce2925f 0x327254fc005153d 0x1461b4abd800a 0x2b360028d349597)))) (q (q (q (w 0x356a567c0051ab9 0xa643df4005800a 0x2b86297871695a3 0x25841f582c10ec2) (w 0x15416683bb0e46 0x1bf2577c3fb00ae 0x1c5c592c2e9014a 0x25842a782b90a82)) (q (w 0x2bbc4af8b2f8e46 0x35c44b6465d8cba 0x2b843008833019a 0x7ac15c82e90162) (w 0x19e403980710482 0xf841f583ba95c3 0x1c5a577c05700aa 0x180c0d986770aea))) (q (q (w 0x2bbc0fa8015036a 0x1d45e9875f15c2 0x25a4397861d00e6 0x1d3410589790c96) (w 0x15c02c86a70d56 0x15d6054872b0c8e 0x1d342ba865d1831 0x15c02c86ab0d4e)) (q (w 0x191c397872b0152 0x277a2bac20b12fa 0x55406a465d8d5e 0x3c005886295c3) (w 0x1852431c959001a 0x22ca30ac021003e 0x2584006800b001e 0x2d1e1f1875e95df))))))) (q (q (q (q (q (q (w 0x179c5b1c3e50ec1 0x2e26157841a9703 0x6540334b918f0a 0x6563c28b91083a) (w 0x2e4647383b90e99 0x1d343a483ab0fc5 0x131c0ac80669833 0x177c093857a986f)) (q (w 0x19ec5d64c998a2e 0xb1c16488b2993b 0x331613280669167 0xe961d183a500cd) (w 0xba417281551989 0x333611d8674998b 0xbea668c01301ad 0x2862671c2fd1b56))) (q (q (w 0xaec1b74d298e3e 0xce43984d35874e 0x32426adc6471a7b 0x2e5e31d81cd172e) (w 0x24ca6aec38113d1 0x10bc46b4d798722 0x362618388d09af7 0x24604980911771)) (q (w 0x22da5dcc42f08a5 0x25404986790d02 0x362e2ca8b9e916f 0x112c3718d4b0c19) (w 0x2d342e14daf89ee 0x36d63ee8595112e 0x32726dbc12b0afd 0x1d9c4c64c9d8c66)))) (q (q (q (w 0x362c6d789890d66 0x1c7c4c64dbd8c66 0x36f44ba87711b7f 0x37062ca85c29b7b) (w 0x3626e1cda50801 0x25b26e2c55d0aa6 0x37144b480b117ca 0x2c9c2a08055059a)) (q (w 0x2ee4296405590fe 0x2f2a5dcc7110aa6 0x25b4225887f164e 0x16405480551772) (w 0x152c4b4405599b2 0x302a02ac0551773 0x8725f2c97f0186 0x256c3a4872d0e56))) (q (q (w 0x2e2c33c81cd1312 0x25a44b6860d0c22 0x77c2a5854117a2 0x1545f2860312fa) (w 0x24c0478057059a 0x1d9c6df40558152 0x19e45f2c9890e92 0x2f44054860d1716)) (q (w 0x15044b6854b12d2 0x19e43438be49817 0x6445ba4be58152 0x2d0c4c689650eba) (w 0x36bc4c486ad0d66 0x197c5f28dbd1b16 0x257c0548c0b10fe 0x25b42a7895900aa))))) (q (q (q (q (w 0x151c4ba84f70a82 0x30544be854b12d2 0x1dec0f386dc80ab 0x25fc2ac8d8b1312) (w 0x254049807300ea 0x25d44be80551306 0x1b146df45598a8e 0x1b764be80551306)) (q (w 0x19e434a8d8b1311 0x25d42ac86dd0e12 0x260c04a80930a8e 0x2e122acc97d00aa) (w 0x19e434a89891b16 0x25404986dd0e16 0x260c2ac872b12fa 0x79c6df455980aa))) (q (q (w 0x260c02b80590d52 0x362a02bc97d00aa 0x15c46489890d02 0x15644bf854712ea) (w 0x2ee44be80551306 0x1564bc854112da 0x25d202bc687154d 0x17742ea89710b12)) (q (w 0x166039807100ea 0x13e202ac0551775 0x112c4b444f990a2 0x1b76340860e8ab3) (w 0xbea428c12b06e9 0x1d32107c301041e 0x10cc02448c98ed6 0xba404f86fc954f)))) (q (q (q (w 0x2e1614d840696eb 0xffa5dcc4a10aed 0x35c1754be58726 0x1ce2605c7150a26) (w 0xb1c4194c158702 0x80a055c0ab1852 0xaec6144203837e 0x20ce02a857b0e2e)) (q (w 0x236601e832111b1 0x145c56c4c298c82 0x336628a871695b3 0xbfa6decaff07f1) (w 0x2b4264bc2fb192e 0x111c28d4ad18526 0x167c39d44478b3a 0x1a543a44395872a))) (q (q (w 0x36fe21880488b3f 0x7726e2c68b177d 0x143c43d4dc78356 0x350e15c8d429b93) (w 0x32ea6e5c50b12e1 0x12cc2fb4cbb862e 0x94420344b3896a 0x182c3c74dcd849a)) (q (w 0x210460682071986 0x17d4436886f0ff2 0xc840c8829b09ee 0xbea6e7c63b007a) (w 0xf845c74dd18e5a 0xb7e16f852c9ba7 0x1cda6eac1ab0df9 0x1db45a14dd78d0e)))))) (q (q (q (q (w 0x25841848c689bb3 0x1c403a8c050762 0x14c438b4c0580e6 0x15d457f82b91bb7) (w 0xc344af895b12c2 0x30144b283170642 0x1d9c02a83030e62 0x30160088dd492bf)) (q (w 0x15d43288ce30aa6 0x1c5c398853115fe 0x3cc02a82b9065e 0x1b7c5f88be1131a) (w 0x2a43b3874912fa 0x84a6eacbe1131a 0x24c04787310aea 0x15d65e8860c811f))) (q (q (w 0x261c3b387490cf2 0x2f844c680a91762 0x2cba5d8c97d0c3e 0x6fc4be8055067e) (w 0x34dc1cc8abe965f 0x21446783170722 0xe665e489751232 0x2624343861f0ae9)) (q (w 0x258a2bac97d1762 0x15d45e340918122 0x1b145be457592fa 0x263404a80930e1a) (w 0x1564306409397c2 0x22dc049861d0c8a 0x26344c48bbb0ede 0x25b42ba898317c2)))) (w 0x2f840f3898c812b 0x260c04a897d178e 0x958aea 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,153935386189829),(1,17613853160288775911932482322849480708),(2,77380587629354282248609936),(3,3726625148993387438100),(4,1693419987928916024),(5,927837191354343568),(6,927837191689978000),(7,927848737300267152),(11,1080970574069645424),(12,106663500726277),(17,1148557009375576254),(18,732891939054790170753278222374),(19,4612100382032457539620),(20,116561655931074),(25,13423149193),(26,106663500767378),(27,106663836401810),(28,109414427410578),(31,188180185631259202587132502020),(32,145140367032329),(33,60755311598650549368701076),(34,92369178460297),(35,109961364504713),(36,113263121064130),(40,2892117),(41,15089778950057228369924),(42,1859729),(43,4612194982366664163396),(44,1148540510257782877),(45,3726625148993387438105),(46,3969679664602973421370283956984697224433811460),(47,16783227622452618341074143565794295812),(51,112161730035856),(55,14942214005766452543494),(59,106663500832914),(60,106664373272722),(61,113812473921682),(65,14020088505352482988085),(67,1477290635920179217),(69,11216124826914795126824),(71,633902378322661136343695130769),(72,9445881489759759638586),(73,1153060059247083665),(74,195727298011237),(78,15975263202939601338387),(84,1810577),(85,106664641650833),(97,128652592062501),(106,810733705035423890),(107,954848893111279762),(108,954862087519273109),(110,77378373745326066475860128),(111,1252030385236402194),(120,819742003801809042),(123,71939794188723605458084010),(139,1148521271623344282),(160,1535796199658586172),(162,129660688624812113319378964),(178,869297544769233046),(180,139100838273117),(182,118478235568433871456436230),(186,1008928922883293336),(201,10625756950164884652056),(202,5050916740070539588201202387771536),(205,864779649745649816),(206,1008894837821505688),(207,1008911880453079196),(208,1008911880453079192),(209,1008911880453062808),(212,1878024136908111907),(228,11363487114170745593897),(232,10773132750418941878306),(233,10773348923201055662114),(234,10773348927599370608674),(238,94569275629730),(239,98967590576290),(241,17115392637100354808231985657279463428),(242,252563344871812350326308306948),(243,140204713124081),(248,95668787273890),(249,100067236446375),(250,100067236438178),(254,792313361843764245699521486885),(257,89466598545432033404174344),(258,732894659248564768110910160904),(262,1153058409979224233),(263,8597038522895112151190),(276,1342104578082299938),(288,76471605598141849628164254),(295,11806208971939237896224),(331,111225787599531549472956457),(334,11215908654132681343016),(335,1148550411030372527),(345,864788446912544936),(346,1080961229026328744),(347,1080969475564880044),(350,129206710608035),(357,1148557009039925468),(363,2109620691987296771846894547968025),(364,2531609),(365,75262569062031781549850772),(366,12215287860),(367,8634067135526174490769),(426,3121493),(431,995415375020777618),(434,8191345281054270775475),(436,3449189),(438,71335294326897291684176051),(449,11363460092572981370921),(450,11363460092572981239833),(452,960756323050513461608871755780),(458,1711436583582310429),(459,1711436585461260333),(460,517280375938923084236775592067984462725145),(463,954869236425367636),(466,918838240383246480),(490,864791192536604731),(516,7121303499498463723668),(522,9482495752530923241638),(532,1878041731241902147),(544,31057991495132781406228438453275766704082016845828),(547,1531292598487588937),(551,11953868503369007013954),(553,112163609419970),(554,1080987069898670280),(555,14228742341),(556,116561924391109),(564,1148557009375551633),(568,279805582445007699618111758406),(600,1585320401457225760),(601,1585326998728319008),(615,12396716473473078755399),(616,1008927823371681944),(633,111225344864161332294426697),(636,14462751801482010001480),(637,1148550412104114359),(640,1008921229322191048),(641,1080978823360118984),(642,1080987069898670284),(643,131954281685163),(646,129206912049330),(696,1715930838636208164),(698,195722801455205),(710,1531273906789916740),(713,8707921672959430025378),(719,1153060609002922204),(737,1711436585461702748),(772,3121509),(778,1603340847951945733),(787,16107118697),(792,9445872482560035266717),(814,8633886936558853742644),(815,3514721),(818,71637525772793750729613466),(831,96717644530288698228908057),(833,13134563722822712729677),(839,13134536690777708732457),(843,1085497818096042128),(849,138554573168874),(850,589330491430527478378198753424),(860,837765199679496354),(861,299612925157463746130653675545),(878,13134644789265474297892),(886,111225344855152482161532969),(889,8633941019887496151101),(894,64079857656643871470452882),(899,9445818463007429746864),(926,9187302805307043135638),(936,1711436585126076501),(938,14093884489946221781051),(961,1139543211574304912),(963,29319845709414273399390228),(967,111225344855152483302449200),(968,111225344864161882050404425),(969,14499438098204019703812),(970,1148524020133961878),(971,14647012050793696116740),(972,3547457),(973,14942159955973048942596),(974,11695578040494670872580),(975,15089787958356128956422),(976,37783101322573159686963280),(977,1148557008100139191),(978,8080624266071344644251),(979,106691873031597623897301040),(980,1053957774546190498),(981,106389641527148871533731865),(983,9777116656828877504516),(984,1121499673590669476),(985,1541621601013594069809542570573828),(986,14610163604140780027908),(987,14794640053176776130566),(988,14942204997467551956996),(989,1860000941231734803),(990,14351918195407746891782),(991,1582216129875072045039775274549252),(992,14610172612439680614406),(993,126940605530679197676290068),(994,1860009738398629923),(995,1121502422638174372),(996,1932084926770348099),(997,3514715),(998,1531279404817883209),(999,3186967),(1001,3252503),(1004,3449113),(1006,111225787599529900138831945),(1007,3547417),(1008,3186971),(1009,1139543212781961360),(1010,3547451),(1011,3383643),(1013,3416379),(1014,3416411),(1015,3219749),(1016,3252517),(1018,3350821),(1020,3449129),(1021,3481897),(1022,3547433),(1023,3186987),(1024,3219755),(1026,1582186420220897410657437207363590),(1029,2941237),(1030,3416373),(1031,3449141),(1034,923343489412317364),(1035,3383611),(1036,3219787),(1038,3318091),(1039,479164100959369767744748147163132552486932),(1042,106663500726289),(1048,1148557009375559868),(1049,8191345281055680012433),(1050,851282594758877330),(1051,873800593164091450),(1056,3449161),(1057,3481929),(1059,3187019),(1060,1080969476370210990),(1061,106663500726372),(1064,8080520683831013228691),(1067,229254349103172),(1068,3449173),(1070,927846537807249552),(1072,106663500726374),(1073,927837191354384408),(1074,981897982089142466),(1075,900826588974825544),(1080,1693419985244192809),(1081,1144020968852832382),(1084,1139534415615328400),(1085,124258908332215),(1086,77380661380308926557708457),(1089,1067481768373346498),(1090,3481959),(1091,3383659),(1092,3416427),(1094,3481963),(1096,1116999371088609400),(1101,3023201),(1102,9298082356639026282652),(1105,8265069193209423577184),(1107,15705333907),(1108,14227767351),(1112,1135013769598091388),(1113,873801144262352950),(1115,77380661380261092231323749),(1116,873803891698974784),(1121,111225344864161882050142249),(1122,954869784503271508),(1123,1139532216055201936),(1124,1148557008301686972),(1125,12080996517),(1126,1148557009375469775),(1128,32644797613770723356483625),(1129,140202833617079),(1131,130305551278274),(1132,732894659248600801855731433497),(1133,855784546461073567),(1135,995399983804268701),(1136,1148554810352296158),(1137,9335119983614021296272),(1138,1153058409375244441),(1139,1139541013624488080),(1140,128651249950725),(1141,71939757254702510428618896),(1143,1067464723593920656),(1145,1139532216457855120),(1147,13134568226422339772457),(1149,1139522868864327824),(1151,8744810656961022754960),(1153,9445872508950462038160),(1154,53174170745655082536453364999493484603),(1156,480378166082176798266108428434),(1158,9445872505652396957840),(1159,1153061707239137463),(1160,96717644530287597978984473),(1162,7600842276523591581840),(1163,981901275388715101),(1165,1071985919098699949),(1166,71032730817084561135534275),(1167,96718234826097957422948393),(1169,11363649248705603084329),(1171,6789217068525479542932),(1173,762626076965977563893521104937),(1174,923340188796805266),(1175,9445872506202085662864),(1177,4612172440176251281428),(1179,37783101282013821784203305),(1181,14020336212679246708795),(1183,855785096552530067),(1185,131957099831405),(1187,819747501359243321),(1189,6936804533563573993620),(1191,136347026006057),(1193,1053965465691218016),(1195,129206710722738),(1199,631425893781180571226477109273),(1208,981897980142665818),(1243,131954818482281),(1359,77380587507757642468180112),(1360,16644964457),(1361,77380587629354282248519824),(1362,1139547610761666747),(1363,124808395817159),(1364,7748434234164920934421),(1365,14462598659850004201478),(1366,1582191371073917402547305542893572),(1367,8265042120479133573189),(1368,1711436585125814325),(1369,14020088508101866037301),(1370,869299194237984922),(1371,9408897944465281007823),(1372,9445872505652329848976),(1373,2271830445472209030955562512285702),(1374,9445872505651927195792),(1375,1541626551262151142884897198227460),(1376,4612194980716792684617),(1377,1062978719374139562),(1378,14351864145614343290884),(1379,14499483139698522718212),(1380,8338730055520019046437),(1381,9445872505650249171088),(1382,7600842271575050961040),(1383,1139522868595826832),(1384,18776927656597554358921924727409786884),(1385,229254349103124),(1386,131957302050973),(1387,3481957),(1388,999920078253678739),(1389,140203705983135),(1390,8264952076524132671509),(1391,3088693),(1392,851279295821291666),(1393,1148557009375576286),(1394,1148557009375445199),(1395,15704744083),(1396,140754468577483),(1397,8744747603266966757530),(1398,17047142526),(1399,927841590474686518),(1400,1148554810352320734),(1401,1076469725167599760),(1402,3121515),(1403,13356005719799457685578),(1404,13355951676603929239594),(1405,1071985917487964323),(1406,13134550210373489336356),(1407,1121496924677259414),(1408,3121521),(1409,37783101322573159686701104),(1410,13134568225872584024105),(1411,76472749431393404698706078),(1412,140754602959038),(1413,1153058409375342775),(1414,13134590746619634556996),(1415,1711436584387829820),(1416,1148538315597201558),(1417,1022420481855627428),(1418,3383679),(1419,2924853),(1420,3416405),(1421,2793801),(1422,3394583748519991353364),(1423,2793781),(1424,3394583746320766631961),(1425,2924885),(1426,64080853794336300875415704),(1427,3514709),(1428,824258248953872534),(1429,109962437927013),(1430,31435797935129352936390676),(1431,1121502422235226149),(1432,169882935853116),(1433,16710893640),(1434,75264524646595421894131848),(1435,3547445),(1436,1013431976647631002),(1437,9408708773487305867414),(1438,9408708772936610529430),(1439,139654687866964),(1440,1153058409375342773),(1441,1153060607593291957),(1442,84627500836372126210662420),(1443,1153061708312879279),(1444,8080529691030267969683),(1445,1153060607526183069),(1446,3416445),(1447,209465086115896),(1448,1153061708514156719),(1449,7121298996997744017558),(1450,9445881505703416832144),(1451,129207314800794),(1452,1711436584052072507),(1453,1121500773102297238),(1454,3837377681477190885412),(1455,1139515171880214682),(1456,77380587377136758183862432),(1457,1153061707239137439),(1458,13134644792563942072356),(1459,855787295844245658),(1460,31435797966661147733434409),(1461,1144024264971460649),(1462,3088705),(1463,3449209),(1464,3514649),(1465,3088665),(1466,64079857656643871470452887),(1467,3416421),(1468,954831848063475796),(1469,267426182052032285383919575081),(1471,37783101322570960462118960),(1472,140754602696863),(1473,71032730776550515221758147),(1474,96718234826097957221507104),(1475,16710926432),(1476,77380144655278989490192557),(1477,107599010140683813457141833),(1478,9445872496305608679618),(1479,7121298996998348021926),(1480,77380587575319883282817168),(1481,999920078253891738),(1482,32644834507272614469509145),(1483,32644723700696387932299305),(1484,562164749229097569010686127702842412154884),(1485,196269000269892),(1486,3984965149814021595204),(1487,3984960646214394224713),(1488,11363577191111565156377),(1489,1711436584052072501),(1490,1121498024188715062),(1491,12986944728738600329241),(1492,1711436585059000412),(1493,84628386334139105665007636),(1494,13134568226422340100169),(1495,107599010176718108034244681),(1497,30528513220557679190515753),(1498,1153058409375244457),(1499,1531274456545533977),(1500,8670969634721743126723),(1501,2031761),(1502,228706539601976),(1503,14315015698961427202052),(1504,1531277205727518788),(1505,11363739320698083385380),(1506,10330469444392132485142),(1507,16644186215),(1508,1843345),(1509,1531270607113986073),(1510,12101964894408327045127),(1511,1085495614643511399),(1513,1148557009912447198),(1514,7121271975400382472342),(1515,70730351788226115544473747),(1516,139652204650580),(1517,1153060607929049276),(1518,1711436585059000380),(1519,180875837481028),(1520,1187967),(1521,9408681751339450286230),(1522,96718677547956825762431021),(1523,12987016787982040137801),(1524,11363577186163292930073),(1525,3837377681477190844452),(1526,13134568226422339837993),(1527,14228119636),(1528,12215001191),(1529,7859159751647963676819),(1530,1558330689530331227),(1531,3121505),(1532,4612122919274463854624),(1533,37782510954696408232796185),(1534,628946084214071730361217925294),(1535,1715904447135522852),(1536,1711436584052023349),(1537,77078208483390149637873809),(1538,64079857656643871671869592),(1539,1715931938416320554),(1540,99136086640987943144570948),(1541,64080853812350698445308056),(1542,3481969),(1543,1715904447135522836),(1544,13134644792564009181252),(1545,231455318671416),(1546,1711436585125814331),(1547,3023169),(1548,9445872508950931792016),(1549,123156108107928),(1550,15168397490),(1551,12544240884268099248148),(1552,13134644789265474297924),(1553,631425591512845717163984273595),(1554,140203706245310),(1555,837767947586076827),(1556,89464679944441726964629529),(1557,124258908299445),(1558,128657827389637),(1559,71032767724088456044175514),(1560,586854307718535750471763902618),(1561,128656686538949),(1562,1607818056078630948),(1563,1067474620406661264),(1564,70730351792736862132076698),(1565,116560447201364),(1566,140754602614943),(1567,999914579286286495),(1568,9150512897751291920504),(1569,111225344864159682825822285),(1570,8634031058344133632084),(1571,8670825501939333480611),(1572,12214657124),(1573,76170591772478738653487284),(1574,14228570196),(1575,1711436585126076507),(1576,855787295844130979),(1577,1148557009174143198),(1578,13355951675504417628234),(1579,819255),(1580,8634031051746795364436),(1581,1144042956669296749),(1582,8670825501939333480623),(1583,14020088508102268952667),(1584,999919527894007901),(1585,1153058409979248809),(1586,1661881595122548768),(1587,8560118005452407636017),(1588,927840490963058740),(1589,1711436585461702716),(1590,11363757330148387692569),(1591,8670825501939333480621),(1592,8228103644170304241823),(1593,77378373754336014710841499),(1594,116560447397972),(1595,96717644530288698296016921),(1596,1491071),(1597,8633891473697612832933),(1598,8634085152667758051421),(1599,911196411842599005430076940312),(1600,71939757146614470708412578),(1601,8818561578617231671459),(1602,9371954915616207380573),(1603,1053942376752324662),(1604,2292152470062705267505270049783812),(1605,1148540513613627536),(1606,9150593986731625611357),(1607,8781713157803979694253),(1608,11363649248705535975465),(1609,1531279404817883213),(1610,1531279405153427533),(1611,7010591510958058045590),(1612,120960977199251),(1613,1153058409375260825),(1614,13134590746069744394313),(1615,2629947),(1616,123875410563966681466545386598760192196612),(1617,1603409567697117220),(1618,77380587624847382743548010),(1619,1022421581367271574),(1620,96718234826099056934559785),(1621,1531277205727518740),(1622,8265136760400524181693),(1623,194069977014340),(1624,8855491107651666583633),(1625,96718234970215894344867865),(1626,855785096552530073),(1627,792315779695403474408115183657),(1628,12987070831177568460873),(1629,4612122914324849532953),(1630,3394583744670693883929),(1631,1896070974634893385),(1632,1116958683990401093),(1633,99135754491495030840434713),(1634,71636381912510701283606672),(1635,11363577187812761837597),(1636,96717644530287048760139807),(1637,1071986469458256035),(1638,8707921672961711890595),(1639,140203706007647),(1640,954870333856481429),(1641,864760954154901563),(1642,102762421323924269041098777),(1643,107598382910851810100584484),(1644,124259512377522),(1645,999920078253867035),(1646,1144020970262388862),(1647,9371810780636921716795),(1648,240186059693386569398882836505),(1649,6789226075724734283926),(1650,628911624256566328760287535145),(1651,99135754586077220420763656),(1652,1080995314088116392),(1653,84627943571735746118361096),(1654,1531274456545533971),(1655,28134754036781940612997284530088870303296359809028),(1656,196271215050812),(1657,1715924790651093024),(1658,614080526323379183558149144696),(1659,510089935508051612032952303656),(1660,13134545706772720853028),(1661,792320012116377257676477235225),(1662,792319407653467451461401509913),(1663,1008921229322182856),(1664,98966449619093),(1665,855785096552505507),(1666,990912328639266975),(1667,756671265435885608),(1668,12765583799854018551837),(1669,129206710583459),(1670,129206710624419),(1671,96718751479049958145302553),(1672,124259512279187),(1673,77682819030216393684041930),(1674,29319587364915352709799961),(1675,136905304703000),(1676,11363577188362316226585),(1677,111225787599531549473243213),(1678,106180727463805379816953287074642793644036),(1679,13023694084103609974816),(1680,13624737989),(1681,96717644530288697490612249),(1682,1896074823731028004),(1683,13134590746069744132137),(1684,139650459820090),(1685,8744621485983115149468),(1686,96718234826099057001693231),(1687,3121467),(1688,1116961435118608493),(1689,1134975281523138629),(1690,1139515171880214698),(1691,11363464596172608577555),(1692,1927017100693637863179502787624964),(1693,819740354534367378),(1694,1153058409375260841),(1695,169880721203220),(1696,37782289553216984526004249),(1697,1121500773102297254),(1698,1711436584655953965),(1699,9408686257138436554922),(1700,96718677547953526690521113),(1701,3023205),(1702,107900798860221651618373673),(1703,15532644956004581548073),(1704,111225640025578958186094633),(1705,855786745484386458),(1706,8154307660125851435165),(1707,8117553796212875288733),(1708,12544222869319833788441),(1709,1153058409979240617),(1710,6863008519275973943350),(1711,7859159753297432559769),(1712,13134568226422339837997),(1713,8191300237911909744790),(1714,16783227622449898147299546207893897220),(1715,1148557009375445182),(1716,1148554809076883643),(1717,309517654397557389162696843296),(1718,1535780805556273184),(1719,29319919527918514207105049),(1720,3984965149813551734804),(1721,106663500726399),(1722,4612194980717128228937),(1723,230905831325756),(1724,4612172442925030350868),(1725,130307363242181),(1726,9408830389920510591135),(1727,1148554810150625470),(1728,12175256455500821782597),(1729,990912328840544404),(1730,9408897926320587399322),(1731,9372022455321329320094),(1732,32644797613770723289374761),(1733,37782916823603376439337033),(1734,8670825501388973662362),(1735,636378258511961931172651204800),(1736,96725429056287803458363437),(1737,9408686257138100986026),(1738,111225344864159682557190192),(1739,911158025127196119508502192169),(1740,1531292598890307604),(1741,1711436583985127484),(1742,9334894773945100435604),(1743,115708633899865784369771796588578694283268),(1744,7140240110045289810226628444880928),(1745,57430728741762265953616022),(1746,3121473),(1747,309519166034519324153791029289),(1748,131402915176610),(1749,105014636109986),(1750,1148550411768807614),(1751,279807698323500494243863633993),(1752,1148547112294277310),(1753,584378731273521082861757259978),(1754,37783101309059611555962953),(1755,8117553796212875288723),(1756,140754602672223),(1757,1139547610493231288),(1758,5152348591502575220045060232167574),(1759,113263322398919),(1760,14020088508102268952661),(1761,14056711752231344865312),(1762,960675626661704320010273554436),(1763,94569275646117),(1764,124259512311991),(1765,7859263348183020060762),(1766,11806407135271382786080),(1767,279804977834532940315026071577),(1768,9482747954659811803286),(1769,9408708772937214533798),(1770,9335173997119782395929),(1771,1711436585461653596),(1772,1148557007965921461),(1773,15168061591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2464782,get4 s2464782 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2464782 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x154c4c386210c1d 0x19e4234897d0186 0x26343b480a90e92 0x142416f40c397c2) (w 0xb7e311860d0876 0x1d2433c80c312d2 0x263405484690ed2 0x15d44c1897d17c2)) (q (w 0xb7c4be40c3812a 0x26244bf8681012a 0x1dbc5e342df8186 0xb7c29f896888d3) (w 0x1d7a16fc0a9012a 0x9b4045455987b6 0x22da045c401080e 0x2634061898908d2))) (q (q (w 0x25f42ba898317c2 0xf0c6e1873884db 0x258c4b08381061a 0x25d40c882bb0572) (w 0x333c2f949199792 0x197c3cc84010782 0x162455888bf1182 0x1cc038807512e2)) (q (w 0x25861c88bc912ea 0x1e6420083c11849 0xe4436280831182 0x2ac02c857a8107) (w 0x203c5a68399084a 0x201c045882b1052 0x160c2cc859b158e 0xc5c1c889610106)))) (q (q (q (w 0x31a40e681cf038e 0x1d413687171232 0x2140398071119e 0x25d40c886c500aa) (w 0x262416f85091792 0x15d44c180950186 0x2f1a02ccbe1131a 0x1644b2897d165e)) (q (w 0x7345e7895a8107 0x1ddc049808318d2 0x1c403a805912ca 0x25f45f0898d00e6) (w 0x16606185751306 0x263445b8ca30125 0x164234898917c2 0x26342ba89830186))) (q (q (w 0x25b202cc97d17c2 0x1d42ca85891b96 0x2f244ba807300e2 0x246438b87370107) (w 0x2163b9896500aa 0x1a1c0428ab318d1 0x1dbc3b9898312ca 0x1d44c4871b130e)) (q (w 0x2f844c6807300e2 0x16456b88bd12fa 0x2143b38bc6810b 0x2164be8be1131a) (w 0x6fc4ad8347011d 0xec463482d311a2 0x25f4039807100ea 0x19e402c8881166e))))) (q (q (q (q (w 0x1d243a6895f06f2 0x2f844c680850152 0x23c19c8bf08127 0x25f45f0898d037e) (w 0xb4c0e6895b010a 0x1cc038807518d2 0x1d344af8379166e 0x261c44080a90e92)) (q (w 0x26344be80590e36 0x1cc2047c08517c2 0x258c37783c3174a 0x23c6ea83a71306) (w 0x64420083c10ebe 0xde44af809312ca 0x1c6c4c387490e9a 0x1e644be8bc912ea))) (q (q (w 0x2a404280591102 0x260a047cbe1131a 0x2f844c68687116e 0x24c67880588127) (w 0x256042808f1312 0x24644198c0312c9 0x15602a87170152 0xe441c3809112c9)) (q (w 0x20c4b8805518d2 0x2541bc87370b12 0x2634039807100ea 0x1c6c4c388bd17c2) (w 0x25d44be805915ae 0x23c4c480931792 0x7ac17c4055810a 0xe446a78d7680b3)))) (q (q (q (w 0x1ce2878b1080e3 0xe6a03ac23b0ce1 0xe9c3a740838f3a 0x23e0d681dc810b) (w 0x1544ac854f1775 0x2462ae865080ab 0x2ffa049c3870e71 0xe0448f40958722)) (q (w 0x2fc18482d48153 0x30e1c389328157 0x1bf45ba801119c5 0xcb417e426d8572) (w 0xbe216fc2b901d2 0x128a1ccc2c107d6 0x142438b439b886a 0x11a618282d2886b))) (q (q (w 0x15d61bc80b105cd 0x166619483e105f1 0x217a2cdc3a10e99 0x1544bc46ef8fbe) (w 0x1e76006891480ab 0x22e2403c05510b9 0x154006800b001e 0x217656089ec9067)) (q (w 0x218245bc3151765 0x154006800b001e 0x233e0538d3a9173 0x36fa35cc1ad0d71) (w 0xb046a348d189be 0x113e213844e922b 0x333248cc33117a9 0x2340b6491f8c06)))))) (q (q (q (q (q (w 0x23de31288f682db 0x2dea0e4c3150391 0xc9435d4959862a 0x79648081e48d77) (w 0x17a017c02f03c5 0x18ec16b401f803e 0x78e3198dae80bf 0xb5e2de80630b81)) (q (w 0x16f636980810da9 0x35822e0c2c5127d 0x142460546858d0a 0x17e18d805e8da7) (w 0x1b564d18cbb1449 0x1e7249fc9170e6d 0x256e143879d80aa 0x22c24afcdb514ed))) (q (q (w 0x154006800f0016 0x258e14486d692c3 0x1d724b2c6d10ebd 0x25b62f289698d9e) (w 0x256a4bac3f112c9 0x6cc0f8497982fe 0x2eaa4bec33906ee 0xbe24bfc0bf062e)) (q (w 0x130c2e2498383da 0x115c2c08577029a 0x135c25b8504930f 0x291c2c78a568a0b) (w 0x19744ee4989922e 0x1b54534465d93c2 0x2b3236aca4b13ba 0x274a4c6c0550016)))) (q (q (q (w 0x27844ea89dd1716 0x188c30f8a3c9623 0x2dee2258c08965f 0xf0c67e4b7d8c66) (w 0x29c0964ba5861a 0x2ec605f80c29757 0x2eee50986871419 0x4b25e3c0610b89)) (q (w 0x2f262c08577029a 0x26c25e7c17d07e9 0x1c8c4f4492b9256 0x12ec2524bd1941e) (w 0xe2c2f6814497ab 0x123c08980b71a12 0x200440c87930452 0x13bc1358c891556))) (q (q (w 0x1b9422281a7048e 0x15c341860f0dc6 0x22ec1b488bf0d02 0x2bdc45a87e7181a) (w 0x2ea445e888d15f2 0x1c7c4ee40b78b2a 0x152c468411393ce 0xe2e3198056828b)) (q (w 0x123e2258caf17cd 0x279a400c1ed171d 0x303437248198e3e 0x2f860be80ae971f) (w 0x1d725f8c0eb00ed 0x300e2eb8bff8d96 0x30264f1871b13b9 0x15ea605c12306e9))))) (q (q (q (q (w 0x66a651c18102f2 0x5dc5d54caf829e 0x333607683009757 0x19c2d3811d0af5) (w 0x8fa667c0550932 0xb9a678c015093a 0x2e443a44d3b82ae 0x2b3c5654b9180aa)) (q (w 0x351e02a85af0b62 0x19cc30182810479 0x3c41b4d4f8cde 0x35de02a800d0016) (w 0x19d433782830479 0x117c27684749b5f 0x31c60c08c709b97 0xfb41b782830ec9))) (q (q (w 0x37760a68baa9bab 0x143c2c080730aee 0x1ca26f0c4e31bbf 0x28e44d1863d064a) (w 0x33da6f1c5450a92 0x3c267bc055001e 0x19c26f2c53b0a9a 0x2ea26f3c05511ce)) (q (w 0x98c1764de98b2a 0x5641de4deb84ca 0xe9602a83a49bdb 0x37be3af895b0601) (w 0x17940068c8b1121 0x2e7a6f8c0550bce 0x17940054df38d02 0x37c602a8df10bce)))) (q (q (q (w 0x1542f085e31881 0x1540078cf49883 0x37d613182ea99eb 0x37de02a8acf0e96) (w 0x34da6fcc7751611 0xcdc65a4dfb862e 0x37fe0a5812e9bfb 0x38063da810d0f81)) (q (w 0x1542d685a900cd 0x381634a86729c07 0xdd41b7817906bd 0x238e02a88e286bf) (w 0x23aa473c05511cd 0x15403348eb80aa 0x2bce02a8af280cf 0x112023c055008d))) (q (q (w 0x154477404580aa 0x23ce02a88f291df 0x23ea3c1c0550f05 0x1545aa48fb80aa) (w 0x1f8e02a87e296ab 0x240a47fc05511fd 0x15434b490380aa 0x21e602a88788d2f)) (q (w 0x322a463c055118d 0x1540074c8b80aa 0x2e02a800a801f 0x1a92006c0550019) (w 0x15448646a580aa 0x24be02a892e921b 0x2a8a55cc0551571 0x15454f4aa380aa))))))) (q (q (q (q (q (q (w 0x2af602a8abc953f 0x2b32565c0551595 0x1545674acd80aa 0x1602a8004959f) (w 0x331260cc0551831 0x15461b4cc580aa 0x15602a8194986f 0x65631086391381)) (q (w 0x6544df862d14e9 0x18861ec82f8832b 0x18b65ee8681180d 0x231a703c7691831) (w 0x121c3df4e098752 0xeac1d480669c17 0x7641db82ea9c1b 0x8dc0064e0f8e2a))) (q (q (w 0x1a7e34f8ace846f 0x348a708c74d0e92 0x2d345874e138536 0x1d242dc8ace9c2b) (w 0x45c5074e178e96 0x385a70cc37906f6 0x27aa34fc9030d3e 0x264a189c3250626)) (q (w 0xc3e1898997061e 0xc4e38d871d13ed 0x232270dc76b1611 0xea463748c98b66) (w 0x24604888e498df 0x15dc091849900cd 0x38762858b9311cb 0x19a472c8e50af5)))) (q (q (q (w 0x263270fc3af075a 0x38865a8875f0d96 0x19a711c33302c9 0x106c20e82ab02a6) (w 0x1a5411f4e25868e 0xdc413b82c7056a 0x97c033814d11be 0x16940974277898e)) (q (w 0xdbc60d816f0592 0xd24033825906e6 0x9dc20f841b02a6 0x85a13bc4c70efe) (w 0x333a0d7c1b5035e 0xfac3b241b58ba6 0xae41f58cb491bf 0x1c6c38c8a89065a))) (q (q (w 0x1c6c38c8a88999f 0x67c2fe875c9c4f 0xba20a3c109028e 0x14ec27281470412) (w 0x338c28985e5015e 0xbf417d83f3100e 0x4407080c70f2a 0x51e713832d0572)) (q (w 0xbb40848151033d 0x16142bc8a5a8213 0x33c28e812d0b06 0x229458c81090162) (w 0xcc19186430e52 0xdc0f581ab1382 0x119c4688a3914d2 0x333c29d854d0a92))))) (q (q (q (q (w 0x289407482df028e 0x17942a18a4b07c2 0x32d41f983f11172 0x1c6c713832d0572) (w 0x28e445288708067 0x161428e854d1632 0x1c6c512832314d2 0x8265b687288213)) (q (w 0x143c52d85490211 0x270417480b10e36 0x144401b81eb0356 0xf842a18a4b0066) (w 0xae438d8cb505be 0xce0a38e27065a 0x42664585110a75 0xad20a3c78d0eb9))) (q (q (w 0x2dcc080432384b6 0x17f6193803d0e52 0x772321cb4d189d 0x21c637e80d700c2) (w 0x260a5b6c9890e75 0x1d92667c2b90656 0x96c15b4e298d9e 0xbb2715c21b0432)) (q (w 0xffc05881bf06f2 0xf414d85fd040e 0x22bc3cc88ab0ff6 0x81e31e83250e52) (w 0x81c4e0864d1c55 0xf8417982f7144a 0x36c39283c107e2 0x11c51c8a831346)))) (q (q (q (w 0x296c24d8576840f 0x29d456085830b1e 0xbe456681eb006a 0x175415c832b199e) (w 0x2a1c5258a390a62 0x151429e82071c36 0x1c6c541803301da 0x2ddc5d78a748bfb)) (q (w 0x27041938729114a 0x81c70d8a870bfa 0x14f451c8a4b0c7a 0x1c6c4d18a830a8a) (w 0x133c23b42078066 0x1b2c56644cf88e6 0x55c06b45fd8d9a 0x2ebe65785ff0a7a))) (q (q (w 0x81c3ba85fd0eb9 0x20a2103c0ed0baa 0x32be1c08cfd1c2a 0x187431f821b1381) (w 0x2dbc08187290076 0x2124200882b0fb2 0x2a0c512832506f2 0x189e31387289c2b)) (q (w 0x3fc716cb71115a 0xc9470a82e70162 0x38565348a250322 0x2d641ad858319b5) (w 0x296c5a687eb0a1e 0xe0467e8caf1052 0xc9470a8ae5150e 0x283c5668a250bca)))))) (q (q (q (q (q (w 0xfc41f082f305ee 0x36c15c83c107d6 0x29a401989a301da 0x1d9266dc71b040e) (w 0x2dbc3134e158bfa 0x3fc5b980089c5f 0xde417380b114ea 0x644717882b0802)) (q (w 0x8247094b739506 0xcac5b94e318c7e 0x38545418e311382 0x3b406d82b90bca) (w 0x81c53480331346 0x2a1a5b9ccdb0e36 0x309452d8caf0046 0x27047188a830bfa))) (q (q (w 0x3b45b9898d199e 0x81c53480331346 0x2dce38d8a0f19b6 0x3856587858919e5) (w 0x171c3b48a870702 0x38ce50787650ebe 0x1c6c2fe8c2514b6 0x7443074e358322)) (q (w 0x2be4452822716ee 0x29d455080090cf6 0x1d9454087ef0d5a 0x132c2f28e291556) (w 0xa644e08ccf159a 0x3b416687250536 0x2a0c66d897b128a 0x2638d8e2f1116)))) (q (q (q (w 0x17dc2e4858703c9 0xdf41bf8c890bea 0x20ac4368009080e 0x2a0c4a289011c5e) (w 0x2dcc1e383c51c6a 0x6440768cdb141e 0x81c53480331346 0x5a437447ef8e36)) (q (w 0xdf41bf8c890bee 0x21b444c840706f2 0x1e3471780091056 0x177461287610d5a) (w 0x38d454187ef14b6 0x6445b983c7078a 0x2404076872507f6 0x268c1038a69128a))) (q (q (w 0x1c6c5078cdb0066 0x1db4268841c8013 0x296a0b4c3b11bb2 0x38a46ef8a8118be) (w 0x1d944ad84e509c6 0x133421284908dd3 0xd42e185f10d1a 0x7bc2c48c4f0aca)) (q (w 0x17942ee898d14b6 0xe2442386e90b8e 0x22b45a687ed0cbe 0x25ec48080ed114a) (w 0x29a45418627141e 0x5a454382b905f2 0x336c0048a250652 0xe2638d8033040e))))) (q (q (q (q (w 0x106c21083af0339 0x1d8c2f2898d04f2 0xbe41c487770bfa 0x1c6c0048a250652) (w 0x81c07680330572 0x17f43b1400999b6 0x173440243898eee 0x19645cc826b0446)) (q (w 0x303444685890dca 0x377c45e88b514b6 0x1d9435684e30dd2 0x2a041c48a830cfa) (w 0x132c2f28e2908ce 0x7ac5438acd006a 0x28944e08169199e 0x1c9c192832705f2))) (q (q (w 0x3b415c80090606 0x251448080331346 0x336c1038a6912f6 0x38a2004c71b141e) (w 0xd4566823f1916 0x314420c827f04a6 0xe7417c8c1b06de 0x3b415c8329156a)) (q (w 0x6b463d81f082d3 0x38a469a83a705ca 0x17f44ad82870f1a 0xae417c876111be) (w 0xddc6ff8914875f 0x17942ee898d04fe 0x3b415c82f9075e 0xe9c70a8a86875f)))) (q (q (q (w 0x3734041449186f2 0x1b9407f813f0966 0x21b444c8b71080e 0x1ca471788ad1056) (w 0x1e3431f829b0e66 0x237c35685fd1506 0xcac4e085350ec2 0x28941928191075e)) (q (w 0x336c004835302d2 0x24044bd820714d2 0x1c9406d80ed1346 0x2601982cd0e36) (w 0x3734041c37f1911 0x354420383c7078a 0x30343cc8a0f0dca 0x6cc45588af1a6a))) (q (q (w 0x18fc14d81f10e52 0x2a0c35682871c62 0x25144808d670eca 0x256a09fc1911382) (w 0x1d843b2878d0d96 0x81e04c80de82d3 0x1f0408181050fa6 0x17cc20385c903fe)) (q (w 0x2dbc32f87990e52 0x22ec45f88c10fb2 0x32bc58783c7078a 0x25ec4a28a0f0702) (w 0x5a20ffc5890322 0x268c5128a69027e 0x1e54019871b0e4a 0xbec19583030602)))))))) (q (q (q (q (q (q (q (w 0x32220b4c2b90012 0x1e6410085f5049e 0x22bc2c587fb0cbe 0x1aec1d7c8ab115a) (w 0x18fc14d83c70e52 0x34d45418a0f1c62 0x6444a289010ed2 0x7fc248836e8c4f)) (q (w 0x1c743af8627150e 0x9a413f81910e36 0x17743ce895b14b6 0x28944e08a690bca) (w 0x1c6c0b485c71346 0xc040f087950066 0x2417d832b0606 0x19f45c741698572))) (q (q (w 0x38a43948a811156 0x1ab44ad863f0536 0x2a1c6fc87651506 0x28944e085d51c36) (w 0xc043ca81690e36 0x2417d832b0606 0x144c43041698572 0xb9a248c1090a76)) (q (w 0x1e64066840106f2 0x18f439488af0abe 0x11942338a3910c2 0xcac59481eb0922) (w 0x2b945418e311382 0xc940c882b90e4a 0x1e545128a691346 0x137c63044018bca)))) (q (q (q (w 0x2d34287807316b2 0x33f4657882914b6 0xc942f28401150e 0x28945348a0f1172) (w 0x1e54019871b1346 0xfc41f583c10012 0x42c2bc440182d2 0x366c1ad858314b6)) (q (w 0xe045a687eb16b2 0x2a0c3ba870c8af3 0x1ca46f1828d0c3a 0x15e441488a507fe) (w 0x292c2ea871b0702 0x17546298a870a7a 0x18f460945798e36 0x1dd46cd8a831176))) (q (q (w 0x15e4287875d14b6 0x28e46298a870702 0x2bcc23284d909be 0x14f452585d50782) (w 0x91455f45798e36 0xffc05e80b5087a 0x111c6cc851b06b2 0x230442c88170f32)) (q (w 0x163c6cd88bb116a 0x66a122c3250702 0x21e42ff874d02a2 0x314c26e8baf1c1e) (w 0x28e41228a870ed6 0x296c2a28513034a 0x15e4039853b0922 0x283c45c8a4b064a))))) (q (q (q (q (w 0x24044a2897b144a 0x17541e0871b1346 0xa6c58142458a7a 0x1e540198244864b) (w 0x5a41f883eb0012 0xfcc3b240098802 0x9162508dae82d3 0x1aec39483c5075d)) (q (w 0xc9c31f829b1c62 0x1c740ff43af8322 0xc0c38d8a870e36 0x359c15c80ef05f6) (w 0x7fe00483f30bce 0x29d40ca8b4f17b9 0x1b145438a810702 0x7fc52d4401984a))) (q (q (w 0xcac2f38d670802 0xae407782fb0606 0x268c38d800907e6 0x1c6c50780330e36) (w 0x4a45a78b6c83ff 0xde41bb8435032a 0x2a1c0db8c510366 0xc0403e871b03e2)) (q (w 0x3bc17d832b0606 0xfcc2f38d670572 0x7fc53444018012 0xfcc6fc871b0802) (w 0xcac38d89c10012 0xfcc15c80ef05f6 0x4fc53441ff8012 0xc042f38e1b1346)))) (q (q (q (w 0x3bc17d832b0606 0x1ed209fc2b907e6 0x1a3434381d50fe2 0xe5414b86e50402) (w 0x22ac5a68c0d0ff6 0xa6c0d28729114a 0x7c45418a4b0c7e 0x14f4480897b1382)) (q (w 0x1d843b2878d0d5a 0x1c940ff813f150e 0x1f401982cd0e36 0xc040f087950bce) (w 0x3bc17d832b0606 0x289415c800907e6 0x1c6c00480ef0f2a 0xf744c682fc8013))) (q (q (w 0xf7c40382b90652 0x3b4289853a8067 0x62e0c58cea827f 0x756005800f10e5) (w 0x2a220ffcd6d0a39 0x2638d87190012 0xdc214bc27b0e15 0x2aa41ad439587b2)) (q (w 0x339452a440185aa 0x189e1f988da8af3 0x1a3609f85e50015 0x35e235dc0bf1265) (w 0x16146b746e98cfa 0x268c5348a250e33 0x15142e3891914b6 0x14ec08480730a9a)))))) (q (q (q (q (q (w 0x1c6c713851108c6 0xfc40f68ccc8e4f 0x119434647b5858a 0x1f3c3d647ef8016) (w 0x21ac07f881f01be 0x2edc42f8b190fbe 0x326452d47ad817e 0x2a0c3d685830b0a)) (q (w 0x64465d8a871ace 0x17044d18331144a 0x25c0fb871d1bfa 0x389c2f3815d058a) (w 0x151453483f30e36 0x1c6c71387b50fde 0x2c9c6558a68812f 0x1cc409854514b6))) (q (q (w 0xdec23280bf05aa 0xcdc507800d1346 0xbf451283eb07e2 0x7ac59e86270602) (w 0x1c9c04b88610586 0x268a04bc71b1c4e 0xfac19b8a0f1a2a 0xc0417e8a250782)) (q (w 0x1c7616181eb167a 0x1eb600784670211 0x7b417f83370abd 0x1c7443087ad07e2) (w 0x1464713872514d2 0x1ba4540471d8e36 0x37e43b28a830da2 0x28944d18a87017e)))) (q (q (q (w 0xfc448c85491c36 0x1c6c71385d50f5a 0x1fbe2258a748f9f 0xb544098b270a3e) (w 0x283c4d1837b017e 0xbf451283eb066e 0xb0c0f58b3d0602 0x389c38e87cf10c2)) (q (w 0x1c7638d80971472 0x1f3e16181eb0c4d 0x268c6be8d4114b5 0x386c2a485fb150e) (w 0x21643f7851a900b 0x1c6c2ca8c011176 0x210c5bd8a748fdf 0x2a0c31e87291156))) (q (q (w 0x29a43f78a871ace 0xb043b08a0f100a 0x1c6c71385e707e6 0x29d431b87288fdf) (w 0xe4416a880d114a 0x289405f8e1b150e 0x37f419889a30abe 0x116c46887ef05f6)) (q (w 0x1f3c43084910a22 0x1c7403e83f30bce 0x28e428c8e270e4a 0x1d7238ec71b012e) (w 0x350452d85770bf6 0x314c46f8a87141e 0x23442a484e51346 0x4c2ea813f0092))))) (q (q (q (q (w 0x9ac0f247ef8a26 0x36441ac8cc907fe 0x205c3cc8447198e 0x23045128859101e) (w 0xf041f088bb116a 0x283c6fe83871802 0x179427288df0abe 0x146439280490996)) (q (w 0x29a42ca82c50026 0x25c51c871d0fde 0x1a32135c71b1c4e 0x1002346c13f0bce) (w 0x1ca4452880d0fd6 0x2a0c1e0837b0c7a 0x2b945078765144a 0x139454388df0f46))) (q (q (w 0x1a34024826b0bca 0x4c16285130f6a 0x389c04b8a390e3a 0x38b44bf40978e36) (w 0xfac70d8d6714d2 0x1c6c71387a3144a 0x17fc26e898c84d7 0x386c629876b07e2)) (q (w 0x3fc2c18a69030a 0x2c9c5b8851d12fe 0x283c1bd82d51026 0x389c3d18a2504d6) (w 0x268c05f80ef01b6 0x84a07fc71b01d2 0x289401d8331054a 0x6fc3ef897f0202)))) (q (q (q (w 0x161428e8b2110be 0x29a445c8a5b03da 0x2fc2ea85e50bba 0x864714895a830b) (w 0xec30e8a810eca 0x22ec08087290b86 0x21640df87df114a 0x1474590885f1632)) (q (w 0x9ae05f871b0b2a 0x147c394860714e9 0x204c4068b27114a 0x28941c882d51266) (w 0x3fc54380bf11a6 0x268c06d80ef030a 0x1c6c713809701d2 0xe241358a828803))) (q (q (w 0x32ec51283e10662 0x3fc543840114d2 0x3bc07689a3030a 0x1c6c04b80db01d2) (w 0x35d453a40979c4e 0x1e8c3bb8a871506 0x322c5348a3916aa 0x242446987270212)) (q (w 0x17046fe89190586 0x268c1f080e91c46 0x389c004871b144a 0x25c18f83190606) (w 0x25e004871b13ba 0x28920c2c1ed05fd 0x17dc54381910eda 0x22b45a6865f1802))))))) (q (q (q (q (q (q (w 0x18f427b8729114a 0x6fc013426b863e 0x1da410e8389950e 0x9ac54186f50df2) (w 0x322c53487650ec2 0x283c0f682f10a7a 0x150c4d1831f0582 0x1da41c4821685e3)) (q (w 0x2a0a1c4c6f50df2 0x14f4534838904d6 0x283c51c858305e2 0xc7c23180470582) (w 0x1d843b289dd1346 0x1ca2135c5430a66 0xdec31e82d515be 0x24643668a251506))) (q (q (w 0x3540a781831172 0x9ac29680b11a02 0xc7c29b85330eca 0x277471385431346) (w 0x25c52585090012 0x28e421584670026 0x1c6c1608a0f08c6 0xfc41f9800e81ab)) (q (w 0x142406a871684d7 0x292c233826b0866 0x35638d8e27012e 0x1e32135c1ed0601) (w 0x1d84077853d0bfa 0x3852178c53b0eca 0x17745348a5b0322 0xe4417885c70baa)))) (q (q (q (w 0x244ee8725150e 0x268c06a80130a12 0x389c04b8a4b0a86 0x22a1c4c3fb0e36) (w 0x2ec3dc86e11012 0x12c42fa824f080e 0x1e6416a82d30e52 0x23044078b6f0cbe)) (q (w 0x64418f88bb117e 0x2b140e38a748803 0x25144808d3705a6 0x10ae18f84250e36) (w 0x101c04586e11779 0x2024215880d1052 0x25ec4808bbf0f72 0x21f2045c31f0e36))) (q (q (w 0xa6430e8a830ed2 0x20a445284070e52 0xb4c0e78a748a67 0x13ac0458533101a) (w 0x12c42f985f50b16 0x171c0c8831f03ee 0x1c6c2ee8a5b1916 0x85c29f80468117)) (q (w 0x101c0df861d051a 0x2dbc3cc82d30e52 0x22c4368875101e 0x1c6c4d18191063e) (w 0x16ec217852c8117 0x340409a812f10f6 0x322c0f6808b1c32 0x277471385e70bba))))) (q (q (q (q (w 0x292c00985090012 0x10aa045c71b012e 0x160c5df874f06f2 0x17dc14c86790966) (w 0x197c37586e3178a 0x22b44068c0d16e2 0x13dc39488a51156 0x14fc5418a390c7a)) (q (w 0x1d946b380db0d5a 0x29a40c8808b0a76 0x25ec48083891c36 0x268c18f80d50a12) (w 0x389c04b8a4b0a86 0x22e004871b13ba 0x1d3420e85e709a1 0x4d6469876d0f46))) (q (q (w 0x1d9436782ab047d 0x306c645800f0832 0x5941b881ed01de 0x283c1608399122a) (w 0xde409a8a87070e 0x234c1988543002a 0x10ae3438a748713 0x22945a684b18e72)) (q (w 0x2a0c51c863d0e52 0x1d9407785fd0a7e 0x35400985090a76 0xe242a189a3063e) (w 0x25c525808b144a 0x1c6c713800913ba 0x14ce29a89188713 0x22c51283891916)))) (q (q (q (w 0x10821c4c71b1c4e 0x322c1da82a5033a 0x1db43d181350bce 0xcc44698389150e) (w 0x292c2a1808b144a 0x22e713871b012e 0x1ca40df861d0431 0x20ac4078b6f05a6)) (q (w 0x14fc53480470cfe 0xbdc18c89a30a7a 0x28941bd854305e6 0xfc41f08a0f0212) (w 0x35404583c107d6 0x292c00489dd1c4e 0x2ac2045c71b012e 0x1fcc54387b90966))) (q (q (w 0x18dc54181d315ca 0x1c6c4bd89010c7a 0x1ca41ac81a7048e 0x1fac32f82d3070a) (w 0x20bc4078b6f169a 0x64433f882b1052 0x14fc51c853d14d2 0x283c45c8a2506f6)) (q (w 0xfac1f883e107e6 0xc7c0fb8e270782 0x25c52585431346 0x356004871b13ba) (w 0x17dc12784f103c9 0x1e642e683c5070a 0x644657880f0cbe 0x22ec45f88c10802)))))) (q (q (q (q (q (w 0x16245878a25004e 0x2a1c52d8777070e 0x1b2c5728c250ec6 0xc7c38d897b1202) (w 0x1ab427941358996 0x93c1e2876503ca 0x6445e1867f1992 0x1c6c7148a810996)) (q (w 0x22bc3cc88ab181a 0x1ca4452880d070a 0x31aa0d3c31f0c7a 0x28943d18a87070e) (w 0x1ca44528b4d034e 0x7dc09a8a830c7a 0x292c2a189a3063e 0x2a0400489dd012e))) (q (q (w 0x1c6c71380d51c52 0x1b8c33d8a74826b 0x13dc39488ab181a 0x1ab43658a830c7a) (w 0xc7c09a8a0f11be 0x25c52585431346 0x38a4540800913ba 0x1c6c5348e2701aa)) (q (w 0x1c6c04b8a4b0a7a 0x389c39282f0826b 0x292c284813f01aa 0x85a0d3c71b012e) (w 0x1d940d8864d04fa 0x374c0d38d670e2e 0x4fc0f688610586 0x1c9409a80491172)))) (q (q (q (w 0x35404585091c4e 0x292c2a1846b008e 0x124206ac71b012e 0x1f407787cf0092) (w 0x389c23580d500fe 0x28e206ac08b0e36 0x25c52580d50a7e 0x14d418040978e36)) (q (w 0x7b43da88610586 0x179c2f288b907e2 0x389c38d808b012e 0x25e29a82fa8117) (w 0x2a0c71883c7075d 0xbfc0f082871c66 0x25c1608a0f0a6a 0x270418e89451202))) (q (q (w 0x171c00489dd0116 0x29a40c885dd14b6 0x179c45c83f10baa 0xd44713871b0bca) (w 0x22c004872501e6 0x1ca204bc71b144a 0x1b3401140d5832a 0x4e40af8c888047)) (q (w 0x7242b385f30be2 0x22b440687ed0cbe 0x18fc18e8729114a 0x4e64918a74826b) (w 0x4d20d3c27f0601 0x296c2e389451202 0x175453482690bba 0x22c4e080231506))))) (q (q (q (q (w 0x179c45c83f1144a 0x244ee8e270bca 0x150c52541358e36 0x25c4d181350b0a) (w 0x177452d85d514d2 0xbfa04bc71b1c4e 0x29d209ac0e90666 0x1ca44528b771a4e)) (q (w 0x25c3b689751502 0xc740118a830c7e 0x244ee808b1382 0x17942f388b907e2) (w 0x45a04bce270e36 0x159c1bc8a0f0216 0x2d343f6873b1802 0x1ddc154870c83a7))) (q (q (w 0x18fc5128a830d9a 0x1ca40c884eb0c3a 0x1f0210bc5f30be2 0x44467787970906) (w 0x159c2b28d090136 0x109440787e705aa 0x242445d88b50382 0x340c1c38c01004e)) (q (w 0xccc5078cb50b82 0x251448089dd1c46 0x3a42c4826912f6 0x794242879685e3) (w 0x25ec4a289010f82 0x12242418cee8633 0x25144808cc90632 0x69c1bb431992f6)))) (q (q (q (w 0x42c18c8a0f0582 0x159404d813b0382 0x72416a82d30ace 0x22ec45a880f0fce) (w 0xbc451283911746 0x229410b89a301d2 0x16240e9882910d6 0x9a41f88097150e)) (q (w 0x177453488b914b6 0x171c2ea85e70bca 0x22c4e0831d1c4e 0x25e004871b13ba) (w 0x33bc5df87e10229 0x1e8c5128e190392 0x12bc085815f084e 0x2a1c2f985f10276))) (q (q (w 0x33b428d85670aca 0x1fb40e9865f0a3a 0x22944568b19101a 0x150c52581950e52) (w 0x25ec4a289011c4e 0x277404589c1063a 0x45638d80970012 0x17cc3d181911449)) (q (w 0x22b40e9865f150e 0xfcc45c415f914a 0x3520cacd6715ca 0x389c08a89a302be) (w 0x277404589c1063a 0x45638d80970012 0xb4428e853f1495 0xe3c64482730402))))))))) (q (q (q (q (q (q (q (q (w 0x13dc20384051472 0x24043568d510bda 0x303458c829b128a 0x22bc3cc88ab0ff6) (w 0x1ca4452880d0392 0xc7438d8a830c7e 0xf046548a0e82bf 0x1e640af876511be)) (q (w 0x2a0c31f8729115e 0x22c4e0831d032a 0x1e8c512800913ba 0x1c6c04b8e27150e) (w 0x17b41c7840682bf 0x1e640e48d511912 0x22ac457880d181a 0x18fc14d8729114a))) (q (q (w 0x359c3b28a830d5a 0x28940af826907e2 0x25144808a870f46 0x277404589c1063a) (w 0x1c6c71380970012 0x22ec5b780d482bf 0x22c4e0831d1746 0x69e38d800913ba)) (q (w 0x243c3bb842b1505 0x69c5128b4d189e 0x25c08a85cd02be 0x35208ac71b1c4e) (w 0x270418e8115114a 0x2438d89dd0116 0x203c68c8a4a81ab 0x4e64078138822b)))) (q (q (q (w 0x7061c88ba31176 0x270471388d3144a 0x2438d89dd0116 0x72638d80d514d2) (w 0x32dc415853d0229 0x6544d1837b1506 0xfc42a48a25141e 0x386c3d183c107d6)) (q (w 0xc7471381c9150e 0x244ee808b1382 0x1c6c06a8a69012e 0x15dc27188b881ab) (w 0x16946298ca307e2 0x2a1a08ac50f1c36 0x234c51281150382 0x244ee808b1382))) (q (q (w 0x1c6c06a8a5b012e 0x4a445c41159c4e 0xb041b88dd51c52 0x170c50783791502) (w 0x22945a68c010e76 0x1ddc541863f0e52 0x69c51283e1121e 0x277404589c1063a)) (q (w 0x25c06a8a5b0012 0x292a0d3c71b1c4e 0x14ec2bb80ff0b56 0x4a445c84e509c6) (w 0x283c16088df1baa 0xc741bc8e1906f6 0x244ee808b1382 0x289406a8a5b0a1e))))) (q (q (q (q (w 0x389c0d38a870f46 0x28e206ac71b012e 0x5840af854d17ce 0x24441ff84071346) (w 0x22b4457865f0f32 0xc7431f829b0e52 0x244ee808b1382 0x1e8c512811514d2)) (q (w 0x25c71381a7150e 0x65206ac0d50e36 0x2a0c07fcd6707e2 0x1c6c0d38a8701aa) (w 0x1d3a06ac0971c4e 0x17bc33c840706f2 0x30343cc8d510dca 0x1ab439488ab115e))) (q (q (w 0xc7470d876514d2 0x3542c1800913ba 0x3fc541829b0c7e 0x1e8c512808b1382) (w 0x45638d80971c4e 0xfac50782091951 0x2a0c31f81150782 0x389c3d18a2501fe)) (q (w 0x277404589c1063a 0x3fe04b80090e36 0xfac507893714e9 0x22c09c89c0822b) (w 0x277407f8a870722 0xd4209cc0090e36 0x3bc0c98c9701e6 0x1b443c688b90bd6)))) (q (q (q (w 0x2b1c3b287610fd2 0x4f454084b51c52 0x31ac558839702c2 0x20ac45d83ff080e) (w 0xfec1c8829b0272 0x25c4bd89010e4a 0x2a1c08a86df01aa 0x22c4e0831d01fe)) (q (w 0x1c6c713800913ba 0x4f616180768273 0x195c48a866b1501 0xde41c38735141e) (w 0x222424086ad0962 0x143c2bb8c25169a 0x16243948a5b114a 0x4e451288d314d2))) (q (q (w 0xc74713863f022a 0x244ee808b1382 0x2a1c06a8583012e 0x2ada08ac71b01fe) (w 0x29a42c48a5b0a1e 0xfc41f987751172 0x160c36287650eba 0x57e697835a8273)) (q (w 0x283c0b0c3870126 0x2ac20c9c3c107d6 0x195c512888d117a 0x1d943b086ad0eee) (w 0x15ec240810b0326 0x292a0c9c50f0aee 0x16242c78a690a7a 0xb4c0fe8728832b)))))) (q (q (q (q (q (w 0x1fac4078b6f1052 0x283c512835b1036 0xc741e083eb07c2 0x64c39a808b1382) (w 0x244ee81391502 0x296c287857b0216 0x2a1c08a8a83032a 0x160c38d8e2701fe)) (q (w 0x325a09cc09701aa 0x292c077854306a2 0x1b2c3bb85951172 0x1d943b08a690d9a) (w 0x2439281391bf2 0x35404b808b1c4e 0x45454180ff150e 0x19ec6a640098e36))) (q (q (w 0x17643b2408b9a4e 0x17943ce409787e6 0x3fe3b4869e81ab 0x35208ac7750eb9) (w 0x115c23f40d58bce 0x2600483128273 0x1d720c9c14b0261 0x43c65041958baa)) (q (w 0x70641183d6834f 0xfe0c78191007d 0x14ea0e4c1db05d9 0xba2075c51301d6) (w 0xaec6ce41d38e26 0xedc350874a83fb 0xa941ee84208403 0x75600681d48413)))) (q (q (q (w 0x61c2f9816b0205 0xf441e98aaa830f 0xb4628a8bb8842f 0xdda178c28507f1) (w 0x302a189c17d02ee 0xeac0334319874a 0xc7e2ca8a20863b 0xe265588737143a)) (q (w 0x22021cbc0091531 0x165453343af8f32 0xf4e65d89a087a3 0x2a1a1ffc71f1505) (w 0x1c5a200ca9d0e3e 0x1c8c4ff4427858e 0x2a6a22bca870857 0x1c7c54244838012))) (q (q (w 0x124638f8a74890b 0x2922258c5e10af9 0xca417243d187a2 0x51a275ce1f096b) (w 0x34544d3414787c2 0x284c51489e114da 0x277433f89a28bdb 0x17be5348a0f144a)) (q (w 0x4b2303c4e30e15 0xfc400646378292 0x1e64709463d87e6 0x12162428a9a8c7f) (w 0x31e4576466b8012 0xa2414086708d3f 0x2a3c33d8a948dc3 0xfb41f7800c8df3))))) (q (q (q (q (w 0x1c7623d84528e1b 0x1be64a186f914f9 0x276a393c29b1445 0xef2394ca230722) (w 0x24b239ac06300ca 0x1e5e01484590026 0x2a2462d8d8b14e5 0x29fc52a8a43153a)) (q (w 0x29a402f89a28f6b 0x270453a8a3913ba 0x1ce23dcc71f1496 0x11ec3cb47cf9286) (w 0x18da3cbc57f00fa 0x52c5d546378142 0x2a5c6ba8a728fc3 0x29fc52a8a43153a))) (q (q (w 0x1fbe5cd8c208fd3 0x1fce28a851700f5 0x33d23fdc5e10aee 0x21ca402c00b0012) (w 0x10b438e481b9ae6 0x1c7628585770972 0x30e50a80c313c5 0x24a40fc4670071)) (q (w 0x2a6454989e30cf6 0x208e53d8a15151a 0x15da423c2b905d1 0x1c8457748618bba) (w 0x229604083f490fb 0x2752455c71f1449 0x274c4ec89df1b6a 0xd6a456c9e113ba)))) (q (q (q (w 0x446a48af86f6 0x23561ad8a148003 0x236e29d854f119d 0x2a5c5448db514e5) (w 0x2a4454e8a551486 0x248e15f8bf29203 0x353a496c5171b6d 0x22e2499c289191e)) (q (w 0x22e24bdcaef0e46 0xe9417548b98e3e 0x5340bc812c9553 0x2ad62ee866a9563) (w 0x29ec54c80571525 0x2b365588580957f 0x2b7e16182c500f5 0xa5a587cbab0b01))) (q (q (w 0x2d6451142978512 0xe044e84b3d941a 0x34bc1ac4b4f870e 0xb140574b559802) (w 0x2db60be817900ee 0x13aa5b7c32d108d 0xa243ae44eb8572 0x2dee195884696e7)) (q (w 0x2e3e0ab815905d5 0xbac172832d01ad 0x2ebe5f78a549737 0x26b22d3c5a700cd) (w 0x29544f38a2f1ade 0x12845664bb994e6 0xafc03b4acd8026 0x2b325dec717057a))))))) (q (q (q (q (q (q (w 0x30044f14acd8a2a 0x2d3c5aa4bc3942a 0x19bc27386da96ab 0x1abc6d34bc58ada) (w 0x5f44c64bf38cfa 0x2aa615d8aa89817 0x752609c2330ce9 0xfa41f388b99172)) (q (w 0x31865f38a1a98bf 0x1af654186bd1515 0x1af435986b11501 0x1cec5d486f28d7b) (w 0x130c4304c79967a 0x218623d8d2108a6 0x218263dc00b0259 0xf2451648618a1e))) (q (q (w 0x130c2bb4c8b942e 0x2832229cd2108a6 0x1c844ff4c9999a6 0x2186430866a9943) (w 0xbaa651c17b0c6d 0x332c03b4ca98c6e 0x15dc651857e9957 0x49c65580669947)) (q (w 0x8c433a4cab823a 0x8dc3384cb78c06 0xf3c4f44cd38c06 0x95c17543cf9406) (w 0x33962718c3299b7 0x4f2675c6090125 0x49c03b413d858a 0x1b44117867099df)))) (q (q (q (w 0x284c60089e0845f 0x19cc040823c9a33 0x19bc1418674847b 0x35462ca8a689a5f) (w 0xd26b9c3c31439 0x1c9c4df4d79813e 0x35ce6b989ee8e4f 0x35f638a81ef0601)) (q (w 0x280a639c14b18e5 0x9c41154d918722 0x2872115c35d06b6 0xd764cd89b91966) (w 0x936375824d0dc5 0xd5e1ab88171079 0xc043ce8d7d006d 0xcac172483d8e2a))) (q (q (w 0xdc5a94d7d8572 0x127c6d94b53806a 0x15f40b785fe9b3b 0xf2451245d38ba6) (w 0x16545034da7941e 0x28626d9ca171416 0x29c01a4cdf99be 0x374e33e86e49b6f)) (q (w 0x37563ce898d05fd 0x378e50283c91435 0x173e28785cf0aed 0x19f45098b591451) (w 0x1bce39d87370de6 0x36465a78d91139d 0x2d3c4e78ba31405 0x5d44874df98e76))))) (q (q (q (q (w 0x34146134dff8666 0x35a707c7150afe 0x385617582e5068a 0x29b26a8cd51150d) (w 0x292a70cca950b2a 0x1a1c4ac4d519aa2 0x26e450e89d512b3 0x389e23d80289c47)) (q (w 0x38b651283c313ed 0x211c38b81b1124d 0x1832717c2b9065e 0x32444ee4e318c12) (w 0x38ce53a89c1144a 0x2ff66978d9d17f9 0x27e471ac7231501 0x279c4ac8a2e9c6f))) (q (q (w 0x150471349599396 0x34bc36d486190c2 0x18245ee4e278cde 0x16545264c219842) (w 0x288c3408a269c73 0x38f611d83769c77 0x31aa70cce19149d 0x29ea603c67d180e)) (q (w 0x38fe5468a991842 0x19d271ec2c71c79 0xb1c6234e4186ce 0xd401c853a988f) (w 0x39163b78b509c87 0x34146ce8d2f001d 0x139c3854d058a2a 0x7b414544db89b6)))) (q (q (q (w 0x391e1d2836e9b3b 0x289c535897f1349 0x32a2724c9df149a 0x2ad42bb4ca9906a) (w 0x2ad6430842d0a2a 0x10be2178dc90d3d 0x27ba71cce3914d5 0x2182725c9f30b2a)) (q (w 0x1a7a217c5dd085e 0x26aa726c36f0582 0x272453e8a7100be 0x1b62727ca4114a6) (w 0x177c00746d989ce 0xe1c4ee4e518bb6 0x394e200871f141e 0x145472885410f2d))) (q (q (w 0x10bc430842d156a 0x1e5e72789e4885f 0x1454216842f0aed 0x1dfc497442f90c2) (w 0x149e293842e90c3 0x149c21784c308b1 0x954723442f88f6 0x289a22ccaa90576)) (q (w 0x27ca23dc9df1746 0x17ec58445278e46 0x291c27b8a30925f 0x2ad639189fc9553) (w 0x337a723c009150a 0x2b3c5cd43d587aa 0x28ac1c889e29737 0x3c09485809c9f)))))) (q (q (q (q (q (w 0xa0411f4e558a2a 0xe945b3cb6706ea 0x2f1a72bc5810976 0x126c03d4bc780ca) (w 0x127c363866e9cb3 0x3c4c68d629cb7 0x3976468853a9ac7 0x22ca2d1c5a30b4d)) (q (w 0x2c67a45a78582 0x11f623e85fe9167 0x168c0ac84bb0b89 0x354c1b885811c06) (w 0x15da67ac12b15b2 0x19a72fc5830902 0x15ec2bb8123092a 0x118c21c44958a2a))) (q (q (w 0x4ac72b8ad89cc3 0xa1c36d4e578576 0x19bc2728e269cc7 0x2142713c4a10872) (w 0xea447948518592 0x399e2f08bfe9ccb 0x28d272cce590ff5 0x39a65208a310b2a)) (q (w 0x23521cac2c10729 0x202c16a4e6b8216 0x5ac0b181029017 0x11e623c853a82c7) (w 0x1b8a192c3810649 0x39b65458a6b1962 0x2bda737c0cd1b05 0x22245a68ba91cbe)))) (q (q (q (w 0x39c60e686dc9cbf 0x2f92047c255011d 0x12642644295852a 0x239647988e497cb) (w 0x2472739c23300cd 0x48c739491d8c02 0x1d3a73ac37106de 0x31bc18e4e77959e)) (q (w 0x2c67b431d9cea 0x18042508e6099ef 0x38767018e1c9cc3 0x1a9273ac2c919e9) (w 0x2a352c603058e 0xddc73cc5df0472 0x4ac1648cf516ae 0xc640334e7b8a1e))) (q (q (w 0x2f8400543198576 0x286a5f0c2c919ea 0x289267aca0516b2 0x334a73eca0f16b2) (w 0x180412246c98d92 0x1b240064245802a 0x2842364c6031cb6 0x351272dc9df070e)) (q (w 0x1e72342c6850c12 0xb0c02c4d4583da 0x23404485f680b3 0x1642e08b52811b) (w 0x1c4c1ba4e7f8662 0x15bc1d482331826 0x1c5a2b6c8f30ada 0x3a06453856f8592))))) (q (q (q (q (w 0x228a741c01101ad 0x8b41b748a3801e 0x15dc3d2857c9d0b 0x3a1e14083708f4b) (w 0x754439823910a1 0x7562ed85df0d92 0x1c2e3858cff0ce5 0x53e0a7815105cd)) (q (w 0x3a262e080591035 0x2e42745c91b1c39 0x199418c4d479a8e 0x138c36d43198246) (w 0x141c1508de70cea 0x97410942a18d3a 0x4ac03d466584c2 0x1d04155841a8db7))) (q (q (w 0x8cc4284e8d91e6 0x11e405388349d1f 0x1832748c50f0af6 0x1d32749c60f003e) (w 0x239c2d888e391c6 0x3a5e58c8bb69d2b 0x3a666fd8597003d 0x20266c0881d1011)) (q (w 0x131425e8ca31b05 0x1d343a483a7159e 0x7a262c5ab0a16 0xde416a40b98172) (w 0x38e0718034903b 0x1c34007800b1189 0x145448e4ca387de 0x3a6e2ee875c923b)))) (q (q (q (w 0x1c440958c2f10a1 0x18042508d04985f 0xfb435280789a0b 0x3a7623c8e5c8d4b) (w 0x305450e8de91441 0x36cc1e88e390d02 0x3a742c04c7998f2 0x36ce2ee817d02f2)) (q (w 0x1d7a4b0c3f312c1 0x15146b14e3987e2 0x3a6c6d98e670d9a 0x3a762e8850f1612) (w 0x36b43668db31ac5 0x143c2ee8e9b1cce 0x36b43668c0a9d3f 0x143c74d84791cce))) (q (q (w 0x36b2605c5dd1d3e 0x3c4254e9f87d6 0x38846f7484b801a 0x39aa710c2c107d6) (w 0x17746128b930782 0x2d343f58b590b06 0x285454c8a2b0702 0x18dc6c14e6b8d8a)) (q (w 0x2f945c98cab1b07 0xfc44594ea19a0a 0x1fc63f88e009d47 0x1fcc6a78bc70aed) (w 0x278a364c6c9093e 0x18dc12a867f16f6 0x2d5c70188290ce6 0x28547508e6b093e)))))))) (q (q (q (q (q (q (w 0x1bd43818a6f1456 0x22cc37d842f0782 0x150c4d483f307e2 0x1fc40e84e018bba) (w 0x19fc1238225044e 0x1e6436e835b06b2 0x22d44608369102e 0x38fc5ee84491176)) (q (w 0x26a40fb8e01151a 0x14fc2a18653147e 0x26144a6890b0c3a 0x2a64515838114f6) (w 0xf046058a6f142a 0xfcc1f888b30996 0x19ac72385dd1b5a 0x4ec02e42478012))) (q (q (w 0x14741ad89c70136 0xda442c88170c92 0x22d4222844d147e 0x38fc3408df31176) (w 0x1b242ca8a8d18f2 0xfc4459824714a2 0x1bec37a83c107e6 0x391c2ee8c0b1b5a)) (q (w 0x242c335861d14de 0x29ec5428985129a 0x285454c8a2b0702 0x1dd474e405d8012) (w 0x362202ec66b00ba 0x1ddc605409b870e 0x1d7202ec66b00ba 0x302a09dc7690d8a)))) (q (q (q (w 0x176335805d0ed2 0x391a123c49f1d15 0x177402e866b1d3e 0x360c5c9405d8cd6) (w 0x11260a583bc86b3 0x1dc265c5171ce9 0x131c3d2464987de 0x1c741ac46c980c6)) (q (w 0x29d46a88dd68deb 0x5dc23c46fb9506 0x28a238ec50f0af6 0x1cec5dd86870702) (w 0x2e4e59e87f18e6e 0x360e47582570779 0x11e45798de11319 0x3626144850f1b66))) (q (q (w 0x25863b0828912c1 0x1d926d6cd890ec1 0x127c48d4147828e 0x38062408c549237) (w 0x15da6f0c4e51bc1 0x33ba0dac5a3036a 0x2d8a2d1c581196e 0x1f436b4cb78ef2)) (q (w 0x10e403d4e6b80fe 0x32aa21cc4e509c6 0x15dc08e849911ce 0x16ac2bd86f505a2) (w 0x76c6be4e758a16 0x3a7647987451d17 0xfcc403898d1651 0x3a743b28ab707e2))))) (q (q (q (q (w 0x1db43ae4b299a8e 0x27345db89929d43 0x2c3c1074ea593de 0x2472587c7130cce) (w 0x199c2d14ea788b6 0x52c03345a3977a 0x1602755c2611d53 0x1fc009849b025a)) (q (w 0x3abe6d98c249d5b 0x3c2758c3f10ec9 0x3c623c854d17ae 0x1d3a452c07f1149) (w 0x3abc5d58e9115aa 0x12925ebc57b08f2 0x29c0318de508c6 0x269a748c4791756))) (q (q (w 0x293c51489e112fe 0x37840784eb394da 0x894404829c9d6b 0x258c3b0429d899a) (w 0x15f2404c57709c6 0x138c3d24eb789c6 0x1dac4044eb992c6 0x258a404cc530b4a)) (q (w 0x2f6c3b088351d6e 0x314c73588090a2e 0xd62404c76b0b4a 0x6444d24eb78b56) (w 0x25fc4c74ebb94d6 0x26e44de89af136a 0x19ac0a38e469d7b 0x1adc5bf4ebf80ba)))) (q (q (q (w 0x151475f4ec18526 0x1d9275fc05d0c9a 0x51c04b8ea39d46 0x30541e1815e812f) (w 0xf9445941478702 0x18dc021415f87c6 0x26a42c0833701c2 0x22cc0cf8d15093e)) (q (w 0x2ca40b48eb113c6 0x28ac6298a6f142a 0x1d9444883c11c8e 0x174326864f0c02) (w 0x243358e7514a2 0x23cc34e8ccb0b62 0x5a472340439d7e 0x10c48d822f1166))) (q (q (w 0x23cc34e80090cd6 0x5a475140439d7e 0x10c55b8e4701c3 0x3a8428780090cd6) (w 0x582021c66b1d7e 0x1e7c0e883c7021a 0x360442687f500a6 0x1b8c62a84af099a)) (q (w 0x3034446822716ca 0x301c760829906d2 0x2dfc45d88bd1c7e 0x242c54c8c150702) (w 0x2a143578985129a 0x43653d8a8d0cf6 0x1b940b4c8871129 0x12041468c55033f)))))) (q (q (q (q (q (w 0x1d043a2858104ce 0x1d9455881bb0362 0x1abc45386050eba 0xbd460e41d191e6) (w 0x7446128479114a 0x2a14326866b1d5a 0x16c453d8a8d0cf6 0x7dc0218a2b021a)) (q (w 0x1745498a150c9e 0x74600485610c3a 0x7440708eaf01e1 0x28ac086864d0b5e) (w 0x285432781f70086 0x158430e805d1526 0x391a070c0090cd6 0x3c61db81db1afa))) (q (q (w 0x43432680e117ad 0x193c0fb80431456 0x28542b0861d1526 0x386335805d0012) (w 0x147405cc0c10171 0x38628780e083a3 0x315457c82490539 0x22f41b4888d16ca)) (q (w 0x2afc2e184af1176 0x19ec37286e31532 0x2a4c54686af14f6 0xf940b78418845f) (w 0xcf41bc82ed0c6e 0x2d944118c6b037e 0x222c4468369117a 0x15ec2bb848115ee)))) (q (q (q (w 0x1b94146822f0b06 0x7dc2b08e5f112e 0x2a3433d86af142a 0x2a641fd8a7b1526) (w 0x3a84542850f02df 0x19ac30e804301c2 0x10e004805d0c9e 0x2c3c38b8e610279)) (q (w 0xfcc21781b500c2 0x19ac36886cf1166 0xfcc3b0878d0a1e 0x174326864f1c8e) (w 0x19ac36886cf1166 0x3452070c0090086 0x29444fe81b58786 0x16ac07789a914de))) (q (q (w 0x1c7423c80e71c36 0x2450a866b1b12 0x278c021805d0c9a 0x1b4436788b301c2) (w 0x2451580430cd6 0xb44677857a84cf 0x168c2178e60853b 0xaf414e88f30e82)) (q (w 0x17432682671a8e 0x19ac36886cf1166 0x143c07080090086 0x3a5c3eb897e81c3) (w 0x36c07489a904cf 0x160c537864d08f2 0x7dc08685ab14a2 0x187402e8a930c9e))))) (q (q (w 0x19344f18eb50ac2 0x19ac40480431cd6 0x28ac070810d0b5e 0x2a4c50a864f03ee) (w 0x158430e800900ba 0x28ac08688f301e2 0x2a4c50a864f03ee 0x3842b0861d0012)) (w 0xf180ba 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,153941828894725),(1,17613853160288775911932482322849480708),(2,9445872513348911407301),(3,3726625148993387438100),(4,121),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,1080970574069645424),(12,106663500726277),(15,2048733840631423137338152290746374),(17,1148557009375183023),(18,732891939054790170753278222374),(19,4612100382032457539620),(20,116561655931074),(23,2089281327771039405301756061679620),(25,927847638929694901),(26,106663500767378),(27,106663836401810),(28,109414427410578),(31,1967581918086851471303006681636868),(32,145140367032329),(33,9150657045379256377530),(34,11275534473),(35,13423018121),(36,113263121064130),(40,2892117),(41,15089778950057228369924),(42,616566984871892039575342088351),(43,4612194982366664163396),(44,855785096552456355),(45,3726625148993387438105),(46,136355616989403),(47,30528955996465790372356121),(51,13691617436),(55,14942214005766452543494),(56,37782916828106973918961705),(57,140202431004822),(58,8781713157805590405283),(59,106663500832914),(60,106664373272722),(61,113812473921682),(65,153823748380749206129592357108796140601348),(66,1139540462862295221),(67,1477290635920179217),(69,34156213169750180115161129),(70,193520556802065),(71,11476992165),(72,9445854494000049094809),(73,1711436585125765173),(74,14056981969857986076708),(75,5172638445673232115006258583887992),(77,309517654618958838898314616873),(78,15975263202939601338387),(84,96718677764131257345040425),(85,11363577188362450542617),(91,1393950400817067627923708945881330515504578564),(92,250089580155203019694128889862),(97,614074481177551579073395228692),(106,140202699243687),(107,954848893111279762),(108,954862087519273109),(110,77378373745326066475860128),(111,1252030385236402194),(112,74962071835282425987465402),(113,106663500783767),(117,122059079540883),(120,614088687605890953154699722938),(123,71939794188723605458084010),(127,1148557009375371445),(132,1148526769718280342),(134,41875712484198765940314053347172114472),(137,17047126068),(138,1148550412104376542),(139,1148521271623344282),(154,869299193969426585),(156,70125519893996081396629640),(157,1148557009375551710),(158,106664910282911),(159,122059079737491),(160,1535796199658586172),(162,16711770311),(163,4612172442925231693850),(167,828761849185181853),(175,9408956483562110443640),(176,4612172441275964235802),(177,10330604554030355259400),(178,869297544769233046),(180,3023211),(182,14462675240287337824262),(183,190836675186329761296098284192919985013145597811425383),(186,1008928922883293336),(194,7010591510958125162646),(195,871594416043363449824990142472),(197,84627943612281336904228872),(201,981888635099136155),(202,140754603065569),(205,864779649745649816),(206,1008894837821505688),(207,13392845164751415476272),(208,1008911880453079192),(209,1008911880453062808),(211,15121510078609214046209153087049875460),(212,1878024136908111907),(215,8560095491302897246344),(218,29319587364913703173922841),(224,122106156644342787438133278),(228,6936804533563641110676),(232,6896269356937933699364110532214790),(233,1022418282630906004),(234,42207877511264290180104146525961543806),(238,94569275629730),(239,98967590576290),(241,34156213174253781890277449),(242,30830486434547406045691932),(243,140204713124081),(248,95668787273890),(249,100067236446375),(250,100067236438178),(254,1139513522209980564),(255,3579091739247865233428),(256,1153060609002479789),(257,89466598545432033404174344),(258,732894659248564768110910160904),(259,1252030385236402197),(260,77378373727311667563667616),(262,1153058409979224233),(263,8597038522895112151190),(267,118477608298068373619736582),(276,1342104578082299938),(277,777516413555760094552778883098),(279,33617347890105771549026072184622712039582015643688),(283,1058459173606678686),(286,589330793994100344802803810466),(288,76471605598141849628164254),(290,8707921669112951423148),(291,589330491430671611160809824443),(294,13577312605488242360365),(295,11806208971939237896224),(307,29319845709406026055491606),(309,7010587004609718722710),(310,64079857665652720261169304),(315,5132066195500445878982106867523752),(330,96718677547956825762406441),(331,9445818463005819003055),(334,71032583247640519693844639),(335,1148550411030372527),(336,42208120910083054424991133997632659612),(345,864788446912544936),(346,1080961229026328744),(347,1080969475564880044),(350,129206710608035),(357,1148557009039925468),(360,1058467972988494019),(363,1135030266232520916),(364,2531609),(365,75262569062031781549850772),(366,12215287860),(367,100617462005913),(376,9371810785588482990238),(391,864791194214801465),(393,842270998262964375),(396,39383146286144804600067481766267814045),(398,76473229046740420121813170),(399,8265006104876052815936),(401,1080961229026295973),(402,309519166034519324153791078441),(426,3121493),(427,12138236856667090534426),(428,67103500542409780936261790),(430,6490896017779829669019916712968252),(431,66801195160903945496641682),(434,8191345281054270775475),(436,3449189),(438,71335294326897291684176051),(449,11363460092572981370921),(450,11363460092572981239833),(452,114856217959603475984515125),(453,4612194980716792586308),(458,869298094726373530),(459,16913465468),(460,1148520721666203814),(461,981900731069595851),(463,954869236425367636),(466,112162871140533),(471,2924865),(487,7084387493899240202298),(488,1008922873152962653),(489,45943793281787630782521397),(490,9371810782839703068731),(511,16107167856),(512,17047715964),(516,7121303499498463723668),(522,9482495752530923241638),(531,124258908332195),(532,1878041731241902147),(533,138550679928935),(538,15168348338),(540,72241656596165144261968018),(544,31057991495132781406228438453275766704082016845828),(547,1531292598487588937),(548,9298023808194401632411),(551,1459212463790161989),(553,8191340772507579359426),(554,1080987069898670280),(555,16912924796),(556,7527127368819182772372),(564,11363487116369903132708),(568,279805582445007699618111758406),(572,1049460773062516886),(573,114856586804406360558354524),(574,77379849651506592546889888),(577,17047683198),(578,17047683192),(583,34155881083317010591031369),(584,1040484),(586,8191345281054673428652),(600,9408830389920309264538),(601,1585326998728319008),(602,7121289989799294681252),(610,1153060607526346933),(613,9298158932676165722259),(615,6815701749346492776270909305028616),(616,1008927823371681944),(621,9445818463006825767088),(629,918840439138066596),(633,111225344864161332294426697),(636,14462751801482010001480),(637,1148550412104114359),(640,1008921229322191048),(641,1080978823360118984),(642,131956429430987),(643,131954281685163),(646,129206912049330),(659,123157516968032),(665,1004408832058056873),(684,1153061708312879291),(694,76473266012296609019945147),(695,124258908332179),(696,1715930838636208164),(698,828761849184362517),(700,628937617674321057331726950441),(710,1531273906789916740),(713,8707921672959430025378),(716,9408708772937415934118),(717,1153060607593291963),(719,1153060609002922204),(723,106665178718262),(734,139654084813034),(736,104465954168979),(737,1711436585461702748),(743,123709823869130),(745,77379554481081764984471711),(758,4868332960049303093139618782683198),(759,792349332072929287970629664830),(766,9408924976504311570578),(771,77380144848943670346997936),(772,3121509),(778,1603340847951945733),(784,7121285486749557342374),(787,1148518522240155807),(790,4612181473217049231402),(792,9445872482560035266717),(795,102265185853589),(798,1148531167496429731),(799,130870389374329168664535065),(801,1878069771338784859),(804,631425590553520425547173478559),(814,1080992565509873716),(815,3514721),(818,6973698017312745242760),(821,2081016),(831,96717644530288698228908057),(833,13134563722822712729677),(834,4612167960768899620909),(838,1148526768912973971),(839,13134536690777708732457),(843,132507057873052),(847,2080950),(849,138554573168874),(850,77077802709064273244840082),(860,102266259726501),(861,37782916742516040406573081),(862,131957099847791),(868,71637046152936537535758494),(873,7785372775352185880728),(874,67707668182696581336637542),(876,9372026984762365960366),(877,8080606256072827879579),(878,13134644789265474297892),(880,1062978719843868847),(884,37783101309038718083309588),(886,111225344855152482161532969),(887,2793753),(889,114856808354493030586097756),(890,70428120337833205308014750),(892,138554573144173),(893,114857251103389991310434406),(894,64079857656643871470452882),(899,9445818463007429746864),(901,42540184515162581979670905412962877610),(902,1148531167496462499),(908,29319919523414914579734553),(915,864783495015989297),(916,864790092891062333),(922,1135019818925662394),(926,9187302805307043135638),(936,1711436585126076501),(938,14093884489946221781051),(961,139104395944129),(963,29319845709414273399390228),(967,111225344855152483302449200),(968,111225344864161882050404425),(969,14499438098204019703812),(970,1148524020133961878),(971,623989487468050383928588173436),(972,3547457),(973,14942159955973048942596),(974,113261375971486),(976,37783101322573159686963280),(977,1148557008100139191),(978,67103500542403732950991004),(979,106691873031597623897301040),(980,1053957774546190498),(981,106389641527148871533731865),(982,1148525119041421462),(983,9777116656828877504516),(984,1121499673590669476),(985,1541621601013594069809542570573828),(986,76776087758507574543581310),(987,14794640053176776130566),(988,67707668218725379429564543),(989,1860000941231734803),(990,14351918195407746891782),(991,1582216129875072045039775274549252),(992,14610172612439680614406),(993,126940605530679197676290068),(994,1860009738398629923),(995,1121502422638174372),(996,1932084926770348099),(997,3514715),(998,1531279404817883209),(999,1711499815500619836),(1001,3252503),(1004,3449113),(1006,111225787599529900138831945),(1007,3547417),(1008,103916332343447),(1009,139104396091548),(1010,3547451),(1011,3383643),(1012,76776087785529172307804286),(1013,3416379),(1014,3416411),(1015,37782879934618828312059972),(1016,114856808165338543607816284),(1017,120410684907682),(1020,3449129),(1021,9408830389920309264546),(1022,3547433),(1023,3186987),(1024,7121298996998348071081),(1026,136353267695774),(1027,113262516822174),(1028,631425893449125686897201078458),(1029,1616825255333371924),(1030,3416373),(1031,3449141),(1034,923343489412317364),(1035,3383611),(1036,139650057166900),(1037,139650997174418),(1038,1387212592837468180),(1039,113812809466002),(1042,106663500726289),(1048,1148557009375559868),(1049,927847088032825408),(1050,851282594758877330),(1051,873800593164091450),(1054,522472963416333114554352582802),(1056,3449161),(1057,3481929),(1059,828762948898160788),(1060,1080969476370210990),(1061,927837191354335332),(1064,986391685037899923),(1067,229254349103172),(1068,3449173),(1070,495231026451139556303891505206),(1072,1139547610761879745),(1073,927837191354384408),(1074,981897982089142466),(1075,900826588974825544),(1080,4300326452619072284963998948040850),(1081,1144020968852832382),(1084,139103322218668),(1085,124258908332215),(1086,927841590474686591),(1089,1067481768373346498),(1090,3481959),(1091,3383659),(1092,3416427),(1094,3481963),(1096,1116999371088609400),(1101,3023201),(1102,9298082356639026282652),(1105,1008919577906888800),(1106,932350688801276086),(1107,15705333907),(1108,14227767351),(1109,12885942336),(1110,594281949282526205864425005108),(1111,11584848046354197815322),(1112,1135013769598091388),(1113,1117005968963780728),(1115,30528513220560428238020649),(1116,139651802579102),(1121,111225344864161882050142249),(1122,954869784503271508),(1123,139103053717676),(1124,1148557008301629628),(1125,12080996517),(1126,1148557009375469775),(1127,100065961246871),(1128,13624737991),(1129,140202833617079),(1130,94909827262544455701856282),(1131,130305551278274),(1132,732894659248600801855731433497),(1133,9187478463286642917531),(1135,1148548761762881719),(1136,1148554810352296158),(1137,9445872506752915439803),(1138,76473229060259466683310252),(1139,139104127639708),(1140,128651249950725),(1141,8781708649255677542556),(1143,130305752391836),(1145,139103053766828),(1147,13134568225872583958569),(1149,139101912703165),(1151,1067481769648562348),(1152,628949711139100022139682095230),(1153,1153060609002741948),(1154,53174170745655082536453364999493484603),(1156,480378166082176798266108428434),(1158,1153060608600146113),(1159,1153061707239137463),(1160,96717644530287597978984473),(1162,1148521271623344298),(1163,981901275388715101),(1164,869295345141883030),(1165,8781708649257691111597),(1166,1058466322244468931),(1167,1062978718233223331),(1169,959370086870974611),(1171,6789217068525479542932),(1173,762626076966171254961583095862),(1174,990912328102273171),(1175,140202833846462),(1177,8707921659766834151599),(1179,37783101282013821784203305),(1181,14020336212679246708795),(1183,14020507397294648033377),(1185,131957099831405),(1187,819747501359243321),(1189,6936804533563573993620),(1191,136347026006057),(1193,1053965465691218016),(1195,129206710722738),(1196,42206883534524173761720504082718564411),(1197,131405465313438),(1199,579393721486849012216569176137),(1200,633902378433350628878411292796),(1201,1080995317913600191),(1202,1153061708111528111),(1204,1153061708111790287),(1206,140754603040975),(1208,981897980142665818),(1210,1153061708111470767),(1212,1076482920313839767),(1213,113261912899742),(1214,5050790465048302566615113711018138),(1215,84628386424216047893815318),(1217,7010591510958326538409),(1219,76170591776986187913904325),(1220,1008926177526521949),(1222,113261375897751),(1243,131954818482281),(1359,9445872498505571590354),(1360,16644964457),(1361,9445872513348911407290),(1362,1139547610761666747),(1363,124808395817159),(1364,8265096218101628436561),(1365,14462598659850004201478),(1366,1582191371073917402547305542893572),(1367,8265042120479133573189),(1369,14020088508101866037301),(1370,136351656640615),(1371,9408897944465281007823),(1372,1153060608600137921),(1373,2271830445472209030955562512285702),(1374,1153060608600088769),(1376,4612194980716792684617),(1377,1062978719374139562),(1378,14351864145614343290884),(1379,14499483139698522718212),(1380,8338730055520019046437),(1381,1153060608599883932),(1382,71032583252144118314819770),(1383,139101912670389),(1384,18776927656597554358921924727409786884),(1385,229254349103124),(1386,131957302050973),(1387,3481957),(1388,999920078253678739),(1389,140203705983135),(1390,8264952076524132671509),(1391,113812474093747),(1392,851279295821291666),(1393,1148557009375576286),(1394,1148557009375445199),(1395,15704744083),(1396,140754468577483),(1397,8744747603266966757530),(1398,17047142526),(1399,927841590474686518),(1400,1148554810352320734),(1401,131404995747998),(1402,3121515),(1403,13356005719799457685578),(1404,13355951676603929239594),(1405,1071985917487964323),(1406,13134550210373489336356),(1407,1121496924677259414),(1408,3121521),(1409,37783101322573159686701104),(1410,13134568225872584024105),(1411,76472749431393404698706078),(1412,140754602959038),(1413,1153058409375342775),(1414,13134590746619634556996),(1416,881485851342687939621418737716),(1417,1022420481855627428),(1418,3383679),(1419,2924853),(1420,3416405),(1421,2793801),(1422,3394583748519991353364),(1423,2793781),(1424,3394583746320766631961),(1425,2924885),(1426,64080853794336300875415704),(1427,3514709),(1429,109962437927013),(1430,31435797935129352936390676),(1431,1080973868778971237),(1432,169882935853116),(1433,16710893640),(1434,75264524646595421894131848),(1435,3547445),(1436,1013431976647631002),(1437,9408708773487305867414),(1438,14020390289410685173852),(1439,139654687866964),(1440,1153058409375342773),(1441,1153060607593291957),(1442,84627500836372126210662420),(1443,1153061708312879279),(1444,8080529691030267969683),(1445,1153060607526183069),(1446,3416445),(1447,864790092890742843),(1448,1153061708514156719),(1449,58640023550306512717234322),(1450,475423381359569067556051787818),(1451,129207314800794),(1452,1711436584052072507),(1453,1121500773102297238),(1454,3837377681477190885412),(1455,1139515171880214682),(1456,77380587377136758183862432),(1457,1153061707239137439),(1458,13134644792563942072356),(1459,579412764798977389192006615194),(1460,31435797966661147733434409),(1461,1144024264971460649),(1462,63475763726756775992746132),(1463,824258248618221716),(1464,3514649),(1465,1153061707239121071),(1466,64079857656643871470452887),(1467,3416421),(1468,954831848063475796),(1469,824258248953856148),(1470,99136086627477145067790406),(1472,140754602696863),(1473,71032730776550515221758147),(1474,96718234826097957221507104),(1475,16710926432),(1476,77380144655278989490192557),(1477,107599010140683813457141833),(1478,9445872496305608679618),(1479,995395035397914781),(1480,1153060608600146101),(1481,14020606465495427686492),(1482,32644834507272614469509145),(1483,32644723700696387932299305),(1484,562164749229097569010686127702842412154884),(1485,5131974577962498742421677506003090),(1486,3984965149814021595204),(1487,3984960646214394224713),(1488,11363577191111565156377),(1489,1711436584052072501),(1490,96718677692073663307112473),(1491,12986944728738600329241),(1492,1711436585059000412),(1493,102265051635863),(1494,13134568226422340100169),(1495,17047388244),(1496,37782916742515490650759193),(1497,30528513220557679190515753),(1498,1153058409375244457),(1499,1531274456545533977),(1500,5152286700545276938076911628435548),(1501,1080966173539803194),(1502,8670987643621016510623),(1503,14315015698961427202052),(1504,1531277205727518788),(1505,114857103286218826661691484),(1506,5152326321881675615128444368281774),(1507,1135030266232471725),(1508,67103463608383188885553298),(1509,1531270607113986073),(1510,12101964894408327045127),(1511,7084410014100092207255),(1512,12483739706),(1513,1148557009912447198),(1514,1053963822665654466),(1516,139652204650580),(1517,1153060607929049276),(1518,1711436585059000380),(1519,180875837481028),(1520,41875185104438074080731194292605976723),(1521,9408681751339450286230),(1522,71335294317890093301997764),(1523,12987016787982040137801),(1524,11363577186163292930073),(1525,3837377681477190844452),(1526,13134568226422339837993),(1527,14228119636),(1528,106663500832919),(1529,309519165923820844763268423721),(1530,1558330689530331227),(1531,3121505),(1532,4612122919274463854624),(1533,37782510954696408232796185),(1534,5152326321881675615126794966548682),(1535,1153061708514443471),(1536,1711436584052023349),(1537,1153061708514468047),(1538,64079857656643871671869592),(1540,16644472884),(1541,1153061708514533595),(1542,3481969),(1543,1715904447135522836),(1544,13134644792564009181252),(1545,8707921672961711890605),(1546,1711436585125814331),(1547,3023169),(1548,1153060609002799291),(1549,123156108107928),(1550,15168397490),(1551,12544240884268099248148),(1552,4612167960768899743804),(1553,631425591512845717163984273595),(1554,140203706245310),(1555,837767947586076827),(1556,89464679944441726964629529),(1557,124258908299445),(1558,128657827389637),(1559,71032767724088454567911571),(1560,586854307718535750471763902618),(1561,128656686538949),(1562,1607818056078630948),(1563,130306960498860),(1564,70730351792736862132076698),(1565,116560447201364),(1566,140754602614943),(1567,999914579286286495),(1568,9408956492909703970936),(1569,111225344864159682825822285),(1570,8634031058344133632084),(1571,1058450378654703779),(1572,12214657124),(1573,76170591772478738653487284),(1574,14228570196),(1575,1711436585126076507),(1576,855787295844130979),(1578,13355951675504417628234),(1579,819255),(1580,8634031051746795364436),(1581,1144042956669296749),(1582,8670825501939333480623),(1583,1144027567869092023),(1584,871570241031947129382702383168),(1585,1153058409979248809),(1586,1661881595122548768),(1587,8560118005452407636017),(1588,927840490963058740),(1589,1711436585461702716),(1590,11363757330148387692569),(1591,9335110951675620638893),(1592,1004406083547447455),(1593,9445602264933326889115),(1594,116560447397972),(1595,96717644530288698296016921),(1596,940910600817609879935061016701),(1597,7600896323567142273179),(1598,8634085152667758051421),(1599,911196411842599005430076940312),(1600,71939757146614470708412578),(1601,8818561578617231671459),(1602,9371954915616207380573),(1603,1053942376752324662),(1604,2292152470062705267505270049783812),(1605,9298023806541174374463),(1606,9150593986731625611357),(1607,8781713157803979694253),(1608,11363649248705535975465),(1609,1531279404817883213),(1610,1531279405153427533),(1611,7010591510958058045590),(1612,864793391560163391),(1613,1153058409375260825),(1614,13134590746069744394313),(1615,2629947),(1616,138550679953532),(1617,77076843347766401886961748),(1618,77380587624847382743548010),(1619,1022421581367271574),(1620,56221729135165843711418514),(1621,589330793994154389098380648603),(1622,8265136760400524181693),(1623,309514329630070912962005499929),(1624,8855491107651666583633),(1625,96718234970215894344867865),(1626,855785096552530073),(1627,1148541614937350303),(1628,12987070831177568460873),(1629,4612122914324849532953),(1630,3394583744670693883929),(1631,1896070974634893385),(1632,1116958683990401093),(1633,99135754491495030840434713),(1634,8744675526429528965284),(1635,11363577187812761837597),(1636,96717644530287048760139807),(1637,1071986469458256035),(1638,855784546461073555),(1639,855784546662473897),(1640,954870333856481429),(1641,8781713157804248031390),(1642,102762421323924269041098777),(1643,107598382910851810100584484),(1644,124259512377522),(1645,6678523090535762395284),(1646,1144020970262388862),(1647,9371810782839703584831),(1648,240186059693386569398882836505),(1649,6789226075724734283926),(1650,131407344656581),(1651,99135754586077220420763656),(1652,1080995314088116392),(1653,1607853793696243765),(1654,1531274456545533971),(1656,7637866384454172639403),(1657,1715924790651093024),(1658,114855332425812646843613256),(1659,927837192025522216),(1660,13134545706772720853028),(1661,792320012116377257676477235225),(1662,792319407653467451461401509913),(1663,1008921229322182856),(1664,98966449619093),(1665,855785096552505507),(1666,1062978719441445059),(1667,756671265435885608),(1668,12765583799854018551837),(1669,129206710583459),(1670,129206710624419),(1671,96718751479049958145302553),(1672,124259512279187),(1673,77682819030216393684041930),(1674,29319587364915352709799961),(1675,136905304703000),(1676,114856808138313647308800092),(1677,111225787599531549473243213),(1678,106180727463805379816953287074642793644036),(1679,13023694084103609974816),(1680,13624737989),(1681,96717644530288697490612249),(1682,1896074823731028004),(1683,13134590746069744132137),(1684,139650459820090),(1685,8744621485983115149468),(1686,96718234826099057001693231),(1687,1062978719843958959),(1688,1116961435118608493),(1689,1134975281523138629),(1690,1139515171880214698),(1691,11363464596172608577555),(1692,1927017100693637863179502787624964),(1693,8154307658476785385629),(1694,1153058409375260841),(1695,169880721203220),(1696,37782289553216984526004249),(1697,1121500773102297254),(1698,927842139895029918),(1699,1153060608600137909),(1700,96718677547953526690521113),(1701,3023205),(1702,107900798860221651618373673),(1703,71939794188730202729169068),(1704,1135030265627590749),(1705,855786745484386458),(1706,8154307660125851435165),(1707,8117553796212875288733),(1708,12544222869319833788441),(1709,1153058409979240617),(1710,6863008519275973943350),(1711,7859159753297432559769),(1712,13134568226422339837997),(1713,8191300237911909580958),(1714,16783227622449898147299546207893897220),(1715,1148557009375445182),(1716,1148554809076883643),(1717,309517654397557389162696843296),(1718,1535780805556273184),(1719,29319919527918514207105049),(1720,3984965149813551734804),(1721,7822284278442500808763),(1722,4612194980717128228937),(1723,927843789497942074),(1724,106663500767381),(1725,130307363242181),(1726,846777347407683748),(1727,1148554810150625470),(1729,623993719557086362710129983644),(1730,9408897926320587399322),(1731,9372022455321329320094),(1733,37782916823603376439337033),(1734,8670825501388973662362),(1735,636378258511961931172651204800),(1736,864793395117137981),(1737,9408686257138100986026),(1738,111225344864159682557190192),(1739,911158025127196119508502192169),(1740,1531292598890307604),(1741,1711436583985127484),(1742,71938096854073946102120617),(1743,115708633899865784369771796588578694283268),(1744,7140240110045289810226628444880928),(1745,57430728741762265953616022),(1746,3121473),(1747,864793391560179775),(1748,131402915176610),(1749,105014636109986),(1750,633902377953708261365071290554),(1751,71335294344902343740719266),(1752,1148547112294277310),(1753,9408888936715666317471),(1754,37783101309059611555962953),(1755,106663500800151),(1756,140754602672223),(1757,1139547610493231288),(1758,5152348591502575220045060232167574),(1759,113263322398919),(1760,14020088508102268952661),(1761,14056711752231344865312),(1762,960675626661704320010273554436),(1763,94569275646117),(1764,124259512311991),(1765,99135754595091017147949064),(1766,11806407135271382786080),(1767,279804977834532940315026071577),(1768,9482747954659811803286),(1769,111225787599531549674766384),(1770,7600914343464887763102),(1771,1711436585461653596),(1772,1148557007965921461),(1773,15168061591),(1774,121508518387863),(1775,9408839397119228428474),(1776,9408915959963302092986),(1777,7379562422875380580415),(1778,67103131526455266175598738),(1779,9335124487216131555484),(1780,14020088504803331416149),(1781,1067454278904684692),(1782,9298154414233064259756),(1783,633902376736029476273035395222),(1784,1148554259388022904),(1785,37782879930115228684689481),(1786,8744603467186022228116),(1787,77380587426671405947003028),(1788,14020390289414376366172),(1789,11363487116369768685587),(1790,855784546461098137),(1791,633902377400125774825308561564),(1792,13356357002219727183975),(1793,121510733455532),(1794,9335137999664885350570),(1795,1148557009375428795),(1796,1139532216055341243),(1797,145655974592827369775372087065332959723524),(1798,139101912670395),(1799,8117553791813754970268),(1800,1153060609002799285),(1801,96718234970215894479085593),(1802,616558219569349973360910762130),(1803,1153060608667197621),(1804,9298240000219713241181),(1805,140204712927422),(1806,8670969634171584471212),(1807,112163139592373),(1808,77380661380294631497326750),(1809,35228436556653365392027980175606710331),(1810,633900563900765432433706762409),(1811,5152326321881675615126244606640323),(1812,1148547112495603902),(1813,594281343638898662748470952072),(1814,864791190858883131),(1815,9187424405246566531220),(1816,1715930838636208196),(1817,11364059139500860555323),(1818,15704342583),(1819,15704965226),(1820,1153061708312797359),(1821,1053947874310463552),(1822,1058450378587398298),(1823,76171477274690488426332220),(1824,71335294344902343942168731),(1825,999914579017613458),(1826,1148554810351902895),(1827,2031798),(1828,5679654112668521459370464486703126),(1829,8265096208206829166646),(1830,1144018771574743210),(1831,9150449850652828827709),(1832,122610244935854),(1833,9372080998817211605053),(1834,67103463590368790980288686),(1835,4746633558828370686730265003573395),(1836,9408830389920308936850),(1837,8633913994991197044797),(1838,999914579621904534),(1839,1032509096227615490118456795237),(1841,1144046262788145319),(1842,1139532216457994427),(1843,1153061708514418895),(1844,9298167936027800084552),(1845,131957436268703),(1846,7464521016093097188125774514569320),(1847,8117553797861740028051),(1848,107599010113662765448470569),(1849,1058458075168858268),(1851,1139540462862434485),(1852,71032620136617919116566675),(1853,9298217479471321538707),(1854,14020390289410685190236),(1855,873804443334140073),(1856,128656954843283),(1857,954852741670437013),(1858,7010609527555859275949),(1859,6936818042713390014618),(1860,9371819792238116266153),(1861,846777347407716521),(1862,5132036480103725964420697751486633),(1863,8670956106328527184019),(1864,318543013706590566570857643341633601912987),(1865,59152836570188007409114765756538683398),(1866,9445872506752915431611),(1867,1878051627853062169),(1868,28135032838297419336840375737444856562379145740294),(1869,140754603065563),(1870,77682818958157147962515625),(1871,9408924973210071949495),(1872,1148557009174118593),(1874,102766516906484831129141302),(1875,1058466322110242887),(1876,112162871017627),(1877,112162870960283),(1878,67103463608385938268831900),(1880,1148548761762848943),(1881,5679668967948992883933763276242966),(1883,76472749431399451878441118),(1884,39881687948865790822445901539894870172),(1885,8634085116382598930465),(1886,5679629350240220369108337999282198)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2464782 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf1c1fe8cc71911 0x2dec748433d915e 0x6fc124833d13c6 0x225c30786e50dc6) (w 0x9a41b4880f0fca 0x1b5c445888f1112 0x12042718a5118aa 0x15dc37a810b0c6e)) (q (w 0x253448580f10af6 0x39ac3568a850c9a 0x29ec546867b0086 0x28ac086880914de) (w 0x2a4c50a864f03ee 0x17407085610c3a 0x38628780090cd6 0x193423c80ef1c8d))) (q (q (w 0x19ac36786d11166 0x3c6004805d0086 0x3c2086c76d0ec1 0x1e8c72340f18a1e) (w 0x8ba124c0e10cd6 0x2a3454985c31602 0x65c75c422f9532 0x29bc3bc847d0ec2)) (q (w 0x294411785830b2a 0x92454c816f0a16 0x3841fd80f11cd6 0x193c32681f70086) (w 0x174335861d0ac2 0x10e0048a15150a 0x1762bb8ddd0b01 0x258a070c5fb0b9d)))) (q (q (q (w 0x2b9445940f19bc2 0x1d74078876082df 0x142c2d58a9e81e3 0x10c3b78c0a832f) (w 0x9262a38042845f 0x29fa19ec71f1485 0x1c7c3da43fd8e3e 0x9b2117c22f0c8a)) (q (w 0x92411744198a9e 0x38c46f4422f8086 0x2a1c340844b085f 0x29a45408a4b1472) (w 0x191430e822f14ea 0x10a117c2490086 0x8be117847d8a82 0x1c5c67186011af1))) (q (q (w 0x12be15e82b91c5e 0x2f1c2e281591295 0x1742bd8d790932 0x261c29d88db123a) (w 0x74a2d1c50f057a 0x9146d780390142 0x5345e3869703ba 0x168c46885810aee)) (q (w 0x143c19f82bd095e 0x12be19784ae8073 0xef40ee8b131b5d 0x15dc0a68bc70d2e) (w 0x12bc2d188d10b02 0xda2d1c50f057a 0x6fc596464f8356 0x112c17382e50162))))) (q (q (q (q (w 0x168e39785a28deb 0x8bc32286470071 0x32fc53f471d8086 0x295453985950f3f) (w 0x1f9445d8b588fcb 0x1914521871d145e 0x2a7453985951432 0x8bc470871f14aa)) (q (w 0x153c4d6471d8086 0x29cc38e89e700be 0x290c52a86471396 0x238438f8a7f0c8a) (w 0x10c2a38043045e 0x168a38ec0430a82 0x10c32386450072 0xe60218547045e))) (q (q (w 0x151c2d1c54f0f71 0x2a2432386450072 0x1c74021822f11c2 0x211a01cc0430a82) (w 0x243a117c1bf0162 0x1a1c6c5471d8ee6 0x1fd6005884a8fcb 0xc964dc83251439)) (q (w 0x2026328854b0085 0x2022411c54b0ca1 0x18dc5bd484b8072 0x2bfc2c0807f0416) (w 0x4fc07688d10092 0xae438b86011036 0x10c28782bd0c96 0x21362258a428417)))) (q (q (q (w 0x82e425820b0d3d 0x2a5a445c71f1201 0x151c445488f8e3e 0x10c425864b0416) (w 0xa246b148958072 0x3c43ae8db312da 0x192c480c72b0ec2 0x143c02180391096)) (q (w 0x106244ac8951097 0x150444a4419865e 0x154c32848958086 0x1af43578a90921f) (w 0x1a1c5ca89ac9297 0x29fc4e589e70a9e 0x100438f8a9714aa 0x225401c80430c3a))) (q (q (w 0x2ac639189fa912b 0x276a55fc4c70d55 0x2b7c6b14b019622 0x2c3e38b86e1027a) (w 0x234455384e51a9d 0x2c3c301881b027e 0x2afc28782451d12 0xb1440d4b0f978e)) (q (w 0x151c5874b118586 0x225432580390672 0x139411e4b0f8086 0x143c02e853b154e) (w 0x2c3c34f423d8c06 0x222c3258894961f 0x1942589c0390086 0x9245894b298aae)))))) (q (q (q (q (q (w 0x256453f4249961e 0x1c7c2008a971432 0x14ec09f803492b3 0x15dc38b88d10c06) (w 0x2c44587c2d10a1e 0x2c4616880430c96 0x15ec2bb88d111b5 0x21642914b138a1e)) (q (w 0x346422580bf1176 0x28f470c8d1713c2 0x2c42596ca4f14f2 0x2254325888b0492) (w 0x10c2a380390086 0x388c50342498d3e 0x24040214895949e 0x9242a589018a1e))) (q (q (w 0x10c2a080390086 0xc9662283248493 0x192c0df841913ed 0x29d451c86dd0e42) (w 0x1e8445d84f706d2 0x18745348d510ea2 0x151c543867d1496 0x2a241058a810d7a)) (q (w 0x10c12480391506 0xda45f689c08417 0x2a0c34380931176 0x192c5d68a388833) (w 0x24c45d83690832 0x2a0c021861d0d0e 0x9245438a0f0072 0x82c4ee824914ea)))) (q (q (q (w 0xe642582491496 0x27da051c0a301ad 0x38cc49b871d060e 0x82e53a89dd1382) (w 0xe2124cdad0ca1 0x23cc708403988fa 0x27ca20cc77b0402 0x202223eca730e42)) (q (w 0x1d4602180390832 0x98c6f580a305c9 0x23cc0ed8b9a8147 0x2a7c45385af0b62) (w 0x143c60e872b1a8e 0x1d4415c80430072 0x13042e986c88ea3 0x2f6c3a48acf097a))) (q (q (w 0x1a7a425c77d0b4a 0x218451447518ea2 0xc845d94b118cf2 0x272c52a8a2f135a) (w 0xff440c871f1486 0x16c43f1874b06f2 0x19443bd8783153e 0x153c28787510072)) (q (w 0x191444743fd8086 0x22da1fec04307fa 0x28e4512888f86f6 0x27044ee86450f06) (w 0x283c5418a4b14ea 0x1d44021803907fa 0x18346878b1087fb 0x216c42f8ad70f32))))) (q (q (q (q (w 0x2fc54f8583183e 0x29b42878d170e56 0x112c02180390c3a 0x151c5098a97147a) (w 0x191c5278a7913c2 0x1d4402183fd0c96 0x22de3bf8ab887fb 0x20261fe86df1011)) (q (w 0x3a3421183df0339 0xce443088fb0556 0xaae47985b10b5e 0x13dc05f81910f0d) (w 0x29cc4d68b118896 0x279c5218a55145e 0x28946d38d1496ff 0x292c4ee8a691346))) (q (q (w 0x2dfc38f8a0f1737 0x2ece1e48d14975b 0x29fc5248a671342 0x2f5e5118a0d13b6) (w 0x2a7c2c182ab175a 0xe4287854f0e56 0x202432583fd0ea2 0x1a7c02185470086)) (q (w 0x272c02f89ac87fb 0x220a3a8c9e71486 0x2026430877f1572 0x2ba426085d30f49) (w 0x2f6c2d28b4b11f6 0x174e0768ce28983 0x30e42be84d70bfd 0xff23d2c14b02a2)))) (q (q (q (w 0x218601c804303ce 0x9222f6c5ed149d 0xff45e9876710c2 0x19fa124c0390086) (w 0x191c48048618f32 0x10c1fe82490c96 0x9243958aa28493 0x26fa01cc0430072)) (q (w 0x12fc38740438c5e 0x2c2c34f4249898e 0xc3467e43fd8072 0x39f46d28cfc9107) (w 0x29a45128da71346 0x24065078a871512 0x26b41978cbb1031 0x1a7c52a8a2f14e6))) (q (q (w 0x153c480871f0802 0xe41fe87310606 0x33544cb43fd8b06 0x32ec4d648199436) (w 0xfda55cca731547 0x12457f828500fe 0x4c09f80ed0b82 0xae4173815701ae)) (q (w 0x2eb631286dc827f 0x4fe197854b027d 0x29544d68bb713cd 0x22ec42c86d50e3e) (w 0x1a7c2a7813f1bf2 0xff43c28ded0802 0x35a1fec583178e 0x1c12603c0a10292))))))) (q (q (q (q (q (q (w 0x127c27184d70d52 0x18463983dd131a 0x14ec0778bab00c6 0x15ec2bb8b1311a2) (w 0xe43c2850f0a96 0xcd434f46a987fa 0x1122354c6a91817 0x74c1738e2f03b6)) (q (w 0xae42bd8717180e 0x152c2878b1303a7 0x1cd475544498a9e 0x311660382e705d2) (w 0xff635483fd0891 0x314e5178aa313cd 0x33562a78cc794aa 0xff435484010e3e))) (q (q (w 0x343e2a789a299df 0x292c51289dd1976 0x1aa41fe8cef150e 0x33be38f8a7287fb) (w 0xff61fe8d8194d2 0x362668a834b1355 0x1c7c2a7832f198d 0xff435484010d3e)) (q (w 0x35442a789009b4f 0x369c67749018606 0xff635483fd1202 0x12ec2e28e1f1a75) (w 0x206c15f8717047a 0xff45e38abf048a 0x8f628782bd0a96 0x8f458982b9161d)))) (q (q (q (w 0x8f61fe854b1116 0xe1c18480bf181d 0x27844fd89a71a32 0x2edc1aa893a848b) (w 0x2a5c4f389ad0b2a 0x8f4694854f14aa 0x8f61fe84010e3e 0x152c15fcd751471)) (q (w 0x292c354ca751506 0x8f61fe823d150e 0x1e2469dc0390e61 0x8f61fe8d81047a) (w 0x331a3c4c32f0d3d 0x1e244ac834b0e3e 0x3282663cc0b1b02 0x36244f24ca1865e))) (q (q (w 0x28b46458ca112b2 0x331c50b8a53153a 0x302c4808c0b1b02 0x160211ec3fd047a) (w 0x358c0bc817d1cba 0x1b341fec50f0a96 0x1dbc57887611cce 0x26624acc23d1203)) (q (w 0x206465d89a71716 0x16541b488591602 0x34643f28cf49033 0x1f962ca88191176) (w 0x1f9451183d313b5 0x1a1c18b86ba87a7 0x1aee4ec899f169e 0x30340df8c670f1d))))) (q (q (q (q (w 0x2acc45d88bd1a4a 0x225451886870c3e 0x29245238a1d13aa 0x1aec51047e5808e) (w 0x1f941e98a671416 0x152c2a786d5165a 0x266a35dc9590072 0xd2c4608d7310c2)) (q (w 0x293c44a8ab30672 0x29245238a1d13aa 0xd2c4e047e5940e 0x29d44ee86d5126e) (w 0x20661818a0f1506 0x27644cf86871761 0x1f942a583d290c3 0xf4e4ac86bb1032))) (q (q (w 0xf4c505886114d9 0x1aec40c87e50606 0x276a1e9c54f12b2 0x26845118a671976) (w 0x20643f2854f07a6 0x27ba1e9c9590d76 0x1aee50e8d731106 0x32428b85c503a5)) (q (w 0x35f45bd86fd0e6a 0xd740df86bb0572 0x23041b4879916ca 0xe0434387391176) (w 0x292c50e8a4f1336 0x74e1e98959140e 0x2f1c15c8ded05cd 0x2c42a5844913da)))) (q (q (q (w 0x22ec42c87cd0a3a 0xf4c4ac87230fe2 0x28e228bc1d30b2a 0x17dc27b86bb8a96) (w 0x268c0c888bf0cbe 0x145c5418a250df6 0x153c4ac81d30b2a 0xda45c58b3283a7)) (q (w 0x28843438c151176 0x291c5058a6914da 0x28da0e9c95903a6 0x6442fb84f70a96) (w 0x299c5118a791342 0xf4459e88bf0cbe 0x74e4ac81d30a9e 0x145e51483811209))) (q (q (w 0x26644f68ba51435 0x23043cc85171aea 0x16541a2832f0fe2 0x28145dd8d8a8a2f) (w 0xcbc626854b0a2e 0x149c4ac83d303a6 0x145e1e981d3065e 0x27dc46087991749)) (q (w 0x29a451286fb1346 0x145c62446fb941e 0x74c19783450df6 0x1b5a0e9c95907a6) (w 0x10e4484861b1d4e 0xb140f081ed130e 0x27243898715035e 0xa3414d82fb05fe)))))) (q (q (q (q (q (w 0x41420380db0076 0x22145b8882912fe 0x2044409880d0d5a 0xf0c16a876513fe) (w 0x2fc0c883170782 0x29c452980391a2a 0x29f45438a950c3e 0xee50b89e506f6)) (q (w 0xda417681bf15f9 0x17dc3c3886d0162 0x2f1c27b844b1bda 0x152c2248a410b06) (w 0x6445438a950c3e 0x153c4d5803b14e2 0x74c5168a5314fa 0x272201dc23d12b2))) (q (q (w 0x203419c8829170a 0x2fc1e182d513fe 0xdec18181911a2a 0x26ac19d8456835f) (w 0x28b45388a17035e 0xcbc21541af952a 0x294c01d81af13ca 0xee4ac81d3150e)) (q (w 0x8f401d87731a75 0x293c49b89b8835f 0x24aa0e9ca4913aa 0x22ec407820b0e46) (w 0x82e5e882451276 0x1a1c4ec809b1379 0x35441e885951c96 0x2f440e9820b1c32)))) (q (q (q (w 0x82e5588a828137 0xcfc1a383490135 0x1c744ac81af0606 0x1c7422b823d0076) (w 0x265a01dc23d0076 0x1cc204dc3050612 0x151c01d41af865e 0x8f61a587308077)) (q (w 0x91604d830d1321 0x2a7219dc7730e61 0xd2651789e71572 0x29521a5c71f0da9) (w 0xff21a4c34b0692 0x3c43b0896d0da2 0x2fc374434b8eba 0x27cc670899287a3))) (q (q (w 0xea1e9c9ef139a 0xec3b3834b03ce 0x1c3c38385008697 0x1f8c3a5825d07fb) (w 0x10e62d785b111e6 0xe4287854b153e 0x30e2224c03b0ef6 0x5440a585ff09fe)) (q (w 0x2f6c3a488150fc6 0x10643bd84490b4a 0x10e220cc03b0f06 0x10642cf85a50a96) (w 0x106601d80390ef6 0x78a224c34b0d3d 0x284450284ff8cf6 0x1b563a88a7e8a2f))))) (q (q (q (q (w 0x28ba374cc7514a9 0x1bee4d689e71a2a 0x130440a87a50775 0x212c5ed874904ca) (w 0x2dfc54b44c18b4a 0x2f5c2a587b90dfb 0x143c54f47078b06 0x326c39883390e0e)) (q (w 0x13042248b0b035e 0xd2c20c803b0072 0x28a41e485ec8893 0x289c27f8a1a8983) (w 0x1c7c5cd47079442 0x282c28b8a128ea3 0x1bf435e8751140e 0x2f5c2c184190a96))) (q (q (w 0xec224877d0efe 0x1a7a28bc54f0696 0x1d143bf834b027e 0x4fe28b84490076) (w 0xb9c0ec810719c5 0x23cc74e82b905ca 0x4fc34f83450e8a 0xec224834b0a2e)) (q (w 0x4fe25e86a6820f 0x4fc3a7814b0775 0x1fc2a58dbe827f 0x1845d5812d0a76) (w 0x15ec2bb8ae7027e 0x11243bf84190a1e 0x2c4a096c1070076 0x10dc302413f8a96)))) (q (q (q (w 0x38bc4238c1d03ae 0x301c09f832f0572 0x4b4287857b0aee 0x51429d4107820e) (w 0x2a0427f8a38825b 0x292c09fca691506 0x153c083414594ea 0x10de2608a12820f)) (q (w 0x17fc2ab849f0a05 0x239c0a581510afa 0x212c5ed8749102a 0x112645b877d0b4a) (w 0x337c1688cdd161d 0x2a5c5bf86fb0b06 0x2f5c52a8a1914e6 0x11242a588b70a9e))) (q (q (w 0xd2c01d8419020e 0x274c68a89988983 0x140e6f18a351436 0x22dc5cd871f0981) (w 0x106408384490a9e 0x4b228bc4c10076 0x15dc2bd874f0fc2 0x78c3c386790b06)) (q (w 0x13dc0c880bf0896 0x26544e78a050d66 0x283c5038a0b1406 0x2f5c26084370a2e) (w 0xd2c45b854b0a9e 0x106408384490a1e 0x3a7458744198076 0x351c28782b9095e)))))))) (q (q (q (q (q (q (q (w 0x41c20c854b0d3e 0x2aaa01dc03b0696 0x6242f941078d6a 0x7ac1f88e2a8697) (w 0x99461b441980b2 0x10b62168864886f 0x912224c08119e1 0xd4c1ea424587f6)) (q (w 0x1046208863087ab 0xb42104c3310411 0x176465b44c1959a 0x155e36886a48a2f) (w 0x1162302c5dd1bbd 0xaec618445980ca 0x1a960328df68c63 0xfa13bc74704ed))) (q (q (w 0x105c6ff403f8036 0x1ace15d8b66882f 0x10e22e9c2c50ba5 0x1dfc15544398b4a) (w 0x1ad60958be08557 0x75218cc31900cd 0x21e470841d58bba 0x333237dc7810402)) (q (w 0x1b7c4a546fd858a 0x9de13b8aa48e8f 0x174a01fc089007d 0xb345aa40898022) (w 0xaae2d282aa8ba7 0x35822d2c7531ca5 0x30428e47518d16 0x1e0e1e388ae8f03)))) (q (q (q (w 0x8f23c3cced1d25 0x263a11ec77b0c8e 0x1e961bd8ba11922 0x29323f0c64b1a79) (w 0x3446247e58d5e 0x204618b89928fe3 0x2c007800d10cd 0x206635784fe9027)) (q (w 0x1dbc425c6cd0ebd 0x2c00787f090c3 0x21961f188608fe3 0x26b2433c3e312c9) (w 0x612441ca2f1742 0xc7c39b4185866e 0xfc4430431f982a 0x22163b38b9090c3))) (q (q (w 0x87410c827903e9 0x1d84733815e83eb 0x57c42542198eee 0x1ddc10c8e671882) (w 0x128411d807682bf 0x129400a823e8433 0xdd40ab86b50432 0x12ec6258bc70b8a)) (q (w 0x1f4094857b0b02 0x1ad63008cd88433 0xb0417d897d0601 0x1ad457d807a9097) (w 0x2afa363c49f0d8e 0xfb46514895978e 0x2afc1b58672915f 0x1fcc3fd8581178e))))) (q (q (q (q (w 0x36c424f86cf15f6 0x128433b49058bc2 0x8e42ab86011213 0x128472a45578da2) (w 0x1f42f186491257 0x361249bc1291c7a 0x155e2ab82c90256 0x1d2a49dc3ef126d)) (q (w 0x34424a5c7491cca 0x35345824959914e 0x1cf6160873c92cb 0x25f63728c17080d) (w 0x178c54fc3ef0ec1 0x2ae656886ea9563 0x3062566c2c105f1 0x13dc55c44398872))) (q (q (w 0xf2c14984049573 0x2bc61c78c8895cf 0x8fa551caa31539 0x169c5f14b019aa6) (w 0x1e74007898d15de 0x2c163148d9495df 0x19222b9c57306e5 0x2f144c346498bc6)) (q (w 0x12845fe8e271a5e 0x2afc57549878a2a 0x12641d24abf8d56 0x21434d831895d7) (w 0xd46de431991e6 0x31bc01b807900ee 0xaec1d383191d1e 0x30bc57585808633)))) (q (q (q (w 0xdd2575c12b0e22 0x257c51b4b0f85c6 0x29e453a8a6714fa 0xa6c3578b0292bf) (w 0x26fc53e8a770c56 0x2442581ca751446 0x2c8c28e4b139b4a 0x2cce3b7820c965b)) (q (w 0x1cea37ac6230de9 0x5440ce4b3d981e 0x2d56210841b02a3 0xdb22b9c5731825) (w 0x355a1b6cd050ada 0x12841b688e70e82 0xd401b82fc86db 0x2d5c40382fc8adb))) (q (q (w 0x170409580ed07d2 0xce435a86030ada 0x86a5b3c2c11b92 0xa846f3849f1cc6) (w 0x77c030869d1826 0x152c02381f51196 0x1c5c163872b0e5a 0x38aa150cb670a1e)) (q (w 0x2dc601b80790e56 0x1d14706874317c9 0x177c178821296ff 0x30bc1b888cb0a0e) (w 0x2d5c22a8b7f10a2 0x1c4c5b38b710256 0xa439686030c02 0xa61508601008e)))))) (q (q (q (q (q (w 0x1d1470684991259 0xa62a580288543 0xa4178ce951295 0x169a014c54f0802) (w 0x11f436a836d0e42 0xbc4287871710f6 0xbf443e436d8a9e 0xd403c80770e5a)) (q (w 0x1c4c01b887300f6 0x30ba01bc6030c02 0xa845ab83751cf2 0xbc438980370256) (w 0xdc2a5836c806f 0xefa014c0290802 0x19dc1448e4d04ca 0x15fc72881230472))) (q (q (w 0x12844c3889505a2 0x206a01bc7330a1e 0x86a150c50f0ade 0x109c150421b84fa) (w 0xde014850f006e 0x1a7a150caa3145d 0x39ec0958b5718be 0xdc30086031036)) (q (w 0xa65d780290e66 0xe8c24c8abf0ce5 0x361c11c8851074a 0x2d5c2ef8c5f0016) (w 0x206c73d812b15d6 0xaf438b86b50632 0xa628780290576 0x25fa01bc8cf0b01)))) (q (q (q (w 0x206454842d985b2 0x29fc5398a971486 0x19ec4fd436d9512 0x288a1d1c9f513f2) (w 0x27b21dfca290e0e 0x27dc4f989fb1032 0x4fa213c9f913ea 0x115635e84910e3e)) (q (w 0x15be16083e71305 0x11565d7845506d9 0x277c54589651385 0x7ac03d45a79502) (w 0x14dc55384330e7a 0x1e7439e44338a96 0x14de2ed85df0a6a 0x28a2213c42713dd))) (q (q (w 0x17d2383ca1d0e0e 0x21f65358ebb1962 0xa6014854b08a9 0x257c44586bd027d) (w 0x15ea09fcbaf0fd2 0xdca3f4c58117aa 0x36d4513488b847e 0x152c09f49659436)) (q (w 0x2a4638f8a689307 0xa04144890900f1 0x1c4c16182c507ee 0x14d46a282fd05fe) (w 0xec2ef85db0672 0x1b5453940298052 0x24263dc86d594aa 0xa42578aa38a9e))))) (q (q (q (q (w 0xa622a854b0a1e 0x2d6a22ac79d1c55 0x152c0144abf900e 0x2afe55f8afe8053) (w 0x29b451a8c9d14d5 0x21f45134b7194ce 0x140e2818a0490fb 0x28744cd830d13dd)) (q (w 0x2e1667d899096ff 0x356a014c0290d3d 0x1a044ed4b8b8ef6 0x2e6e39b8ba308f6) (w 0x14de19c856f0a6d 0x268c4ee8cbb150d 0x1c7c5258a69144a 0x2ec60148b8b0a9e))) (q (q (w 0x1a045d486090c25 0x28e45438a810896 0x160c38f8a4b14ea 0x76c0eb8035092a) (w 0x14ec5d88b75037e 0x2d9c45384330a6e 0xce4160850f1b92 0xd60148b8b0a9e)) (q (w 0xfa4403812b103d 0x4b417d81eb0b02 0xb04287873d0a76 0x10e2096c5370672) (w 0xb1c68544338ef6 0x37a45cd8a22858f 0x1dc6b1443988f6 0x1c5c57586c700f2)))) (q (q (q (w 0xaec35a850f057a 0x143c46d858088f7 0xd601a869e8c13 0xd454e8cd514e5) (w 0x184e01486470866 0x7d409582e3015d 0x14d4023887303aa 0x153c5b3847b0d6a)) (q (w 0x184c15d8343057a 0x29fc5218d8b0cf2 0x29545398a9d0f6a 0x143c21980351512) (w 0x263201ac0290c8e 0x1a044ef41d581de 0xd62a5803483eb 0x26d4511805f13a1))) (q (q (w 0x168a171ca1b132e 0x16c43f14433806a 0x11ee3bd894b1832 0xe4452183150af1) (w 0x28bc4e589e7153a 0xa423d80350866 0x23c6038b0e8867 0x153c197826d1c5e)) (q (w 0x1a7c23dc50f0576 0xaca01ac0350866 0x9f6387870504fa 0xdd201ac54b0069) (w 0x165421c44339d0e 0x10042a783488873 0x2e2c2a58aa28693 0xa634f83490052))))))) (q (q (q (q (q (q (w 0x177c2ed8535157d 0x1a7c01480350076 0xd61fb8dd48053 0x1e1415886470e1d) (w 0x131c274891d0b7a 0xaac2e284bf0986 0x119c2c085770246 0x1643ce8b530936)) (q (w 0x32d428785370ade 0xf642e08acd0582 0xa419a816501de 0x1dfc13b859a8693) (w 0x26b438f89a284ef 0x10843c2898287ef 0x9e413f83771836 0x6dc2b681f10d6a))) (q (q (w 0x2b342e0850f10f6 0x9dc1608335196a 0x9de01483d90692 0x29f454a81e31481) (w 0xd1c3c28c6284f3 0x9de13b869e8693 0x23f44a089770f7d 0x18c03086aa8987)) (q (w 0x12844c388951c1e 0x340c40d86b50c02 0x128645c83dd0b82 0x218c634805f0fe9) (w 0x204c45187f119ee 0xaa41ee8b548a6f 0x153c25785370553 0xcd425087850692)))) (q (q (q (w 0xec2ef85db0a1e 0x1a7c01488b704ee 0x20242bf44a18a96 0x24641558e5118f6) (w 0x143c58585350ca2 0x153c5a585df0bb6 0xa409f869f0efe 0x4fe25082770076)) (q (w 0x176c19a82a91171 0x153c13b803b0bbe 0x1a7c014813f0f0a 0x138c304413f8a96) (w 0x2ac41f5896315e6 0x1d9c5e982f10ec2 0x257c52442778bba 0x294c13c8a708553))) (q (q (w 0x183c56b88bd0e6e 0x8740df82a9165e 0x160c5e3872b056e 0x263437c81451cb2) (w 0x2d9c02c856f01de 0x132c3b08339025a 0x237c356827707d6 0x177401d854f008e)) (q (w 0x1fc10c412d827e 0x256c39683988433 0x17741f5876111be 0x245410f862c84f3) (w 0x1c1c62585a70722 0x1be415488ad0aee 0x86413c890509c6 0x1ab4096847b0f2e))))) (q (q (q (q (w 0x143c16088df0a9e 0x4fc2ee803b04ee 0xfbc49b8e6a825b 0x51210cc07f15b6) (w 0x309421386ad0e46 0x143c6b183ed0aae 0xec13b8219025a 0x2a1a0a2c13f0bba)) (q (w 0x292c5348a83057e 0xaa409684270e46 0xec13b8145120a 0x1d82096c13f0bba) (w 0x2404096414587b6 0x4fc2ee803b1ad2 0x1be45818a788077 0xee2a5803a825b))) (q (q (w 0x4fe03e807f1255 0x4a42658e3d00ed 0xc1459e4277827e 0x8b424a807884f3) (w 0x77a116cad9046a 0x1c8c4f5423584c6 0x10c53a42a9944a 0x2d22021cb2b146e)) (q (w 0x2c8c58642ab8592 0xb2631588c2857f 0x28e201dc5470075 0x91440842f18e3e) (w 0x1cfc2b8812c860b 0xaa41c8812d8df2 0xd9434e874e88f7 0x15f21b2c71711ca)))) (q (q (q (w 0x1a6c24c874f1c82 0xc761b28715063a 0x16c447382330ae5 0xd962d78e0d11e6) (w 0x29fa171c2e31441 0x279c4e589ad00b6 0x28ea24aca551486 0x3472144a199ae)) (q (w 0x18c44e44cb801e 0x128229bcc4b1872 0x16c51e44a18dba 0x15be53c89a7138a) (w 0x290a2b8cb0106ed 0x15ce54b8a7f0c66 0x312a2bccae91259 0x1e14585457d91e6))) (q (q (w 0x291c1ae8a4e8aff 0x32746a586ec86bb 0x2f1c44545a38cf6 0x145415d857b0a6e) (w 0x1f403f86490ae2 0x145609483ef0bc6 0x16042bb814d1d59 0x169e43889268a6f)) (q (w 0x1d340028ae10a59 0x1628585ab098a 0x86a262ce33141d 0x29a210dc45512b6) (w 0x180436d44558a4e 0x1b3c24f82470b02 0xda45b242478bc2 0x91e28582468b5f)))))) (q (q (q (q (q (w 0x27ec4f0839104f1 0x1fa40318baa84f3 0x29ba02ec05d094a 0x2454944a58012) (w 0x142c2d5852c8b63 0x29ec3408a988b7b 0x140438445db951a 0x65e3b581968bbf)) (q (w 0x28fc549863314f5 0x2b5469545e18012 0x18261f881848bc7 0x184e4ee8387150d) (w 0x2452151c2a30bbd 0x1d3a20ac2c1082a 0x3ada2efc36711de 0x4a4577462b9a42))) (q (q (w 0x237c6a986cd0d96 0x872324c2ef0582 0xda0edc2ad03b6 0x2bcc271853b0a86) (w 0x8643b083eb12c6 0x1504285878d1846 0x19261f586488433 0x16f234dc78d01e1)) (q (w 0xfac69a8ce51a02 0x15ec09185df11be 0x18ac28585ab0aee 0x14ec2a188cf02ee) (w 0x16ac2bd857711a2 0x237a2dec5dd0a16 0x150c29d88cf0bfa 0x15ec56c88d10252)))) (q (q (q (w 0x391a2efc50b0aee 0x8642ef8e030c92 0x8662a085bd0bba 0x278c46a8c9f18ed) (w 0xf0417982f505ce 0x18dc2fe8835184a 0x14ec4678177014e 0x15dc2bd88d10216)) (q (w 0x15042a189a90a16 0x13b42788d1c85eb 0x2ec2fb867f1992 0x230459e865f0f32) (w 0x278c5e18317117e 0xe044c2894d1216 0x2ab22efc191142a 0x41414881c30132))) (q (q (w 0x271c20381630206 0x11b41748b7b0606 0x17dc2f981bf09da 0x197c3cc843f0dba) (w 0x230471f83690fb2 0x1cec31188bb117e 0x26144a6890b14f6 0x6445468a99150a)) (q (w 0x90c2ef8e470572 0xbd42c18e030a52 0x1a6c2a183811352 0x17745158219142a) (w 0x16f454c8a6f147e 0x29ea10cc5410012 0x1abc3ee88971cbe 0x2a6410c815f1526))))) (q (q (q (q (w 0x2a345378a850b7a 0x15042858009147e 0x5e43b242198bba 0x14f410c42439cd6) (w 0xbd619682fa8433 0x114a21fc76d1579 0x142c2d58eb705a2 0x30941f1878d0b7b)) (q (w 0x1b4403e85411d36 0x177e2ee82190aae 0x16ac34e83a90e9d 0x1240bb80728753) (w 0x91a2fec2d10af6 0x91e367849f15f6 0x16f2093c1270b01 0xa7628585ab053a))) (q (q (w 0x309c206840f05cd 0x36c43c685ad0a52 0x358c4b68ab716ae 0x142c15e829d0a82) (w 0x1e3214ec2190bba 0x1036612875d07ca 0x142c168845306b1 0x47434b8caa86b3)) (q (w 0xb442bb857b0932 0x33435c8cda881f 0x14dc03d86731902 0x332c2858081093e) (w 0x2b0c491807688a7 0x1c24129825d04b6 0x16a434b8ccb0a02 0x1fc20785ad1c06)))) (q (q (q (w 0x24ec459425b8a16 0x155c12383a90933 0x177410c85411c3a 0x177c45942478012) (w 0x5821d4c5410012 0x42c4f183c10d0e 0x160414e8c251532 0x2adc367849f0b56)) (q (w 0x142c53d83a90102 0x91c50a85dd0432 0x58600485411526 0x177410c850b0bf9) (w 0x103214ec16100fe 0x2a6434387a10d5a 0x29ec14e85830b56 0x13dc54286290bba))) (q (q (w 0x2451f8a9314de 0x28aa0b0c1610a82 0x1a1c3ae81470ef2 0x2a4c1238a1514f6) (w 0x27f454c8b390216 0x2adc2ee8197012e 0x142c10c81610b42 0x22cc36885410012)) (q (w 0x168455b85410012 0x17f40b082190a16 0x86428585a1156e 0xd6204bc5dd02c2) (w 0x58610c85dd048e 0x174a0cbc2a31165 0x87c0af8db10782 0x127c229867313c6))))))))) (q (q (q (q (q (q (q (q (w 0x380c2d48697032e 0xe40b085830b5a 0x2a643628247142a 0x8642ee80970276) (w 0x271a0b0c5410012 0xab451581979922 0x1c14384880f0eee 0x2f0c34b85011176)) (q (w 0x16b470185a913c6 0x1fc207825b0b06 0xe42858a7b02c2 0x2a643628247142a) (w 0x8642ee80970276 0x4520b0c5410012 0x86404b86c50bba 0x2b3c6fa409782c2))) (q (q (w 0x184c50741159cee 0x22f44468c5482c3 0x2bd43e742198cfa 0x8b46c942478cae) (w 0x96e1f68e84845b 0x1fa204bc53f012d 0x9aa14ec4df0862 0x127c5e4426b87e2)) (q (w 0x10dc6fa42a380fe 0x2a146758b0c855b 0x278c50a8a7b1532 0x29ec54c86871526) (w 0x244451143599526 0x299c4d089bf0e4e 0x18e44e243a994f2 0xa9e1538d9c881b)))) (q (q (q (w 0xfc40f782c30601 0x103e1f7876483df 0x1602229c23f1229 0x369433f429d853a) (w 0x2a6451589a91786 0x140653789e3142a 0x1d2229bcb71148d 0x293a2d0c74d0bc6)) (q (w 0x13dc2d145a99552 0x16b60048a148b47 0x176c225842f1519 0x10be5378a3f1532) (w 0x23ca2dec37d158d 0x4e212dc22d04b6 0x13cc55c41398a0a 0xaec1d3825a89e7))) (q (q (w 0x174e3668ae284b7 0x37922efc3ed0219 0x327450645e388c6 0x19846894613940a) (w 0x1740f780788c57 0x3a64307405d8102 0x2ddc4068e970c1a 0x29ec55087d70cf6)) (q (w 0x36c07489a912fe 0xb0448a830106f2 0x28ac4ad82831c8e 0x177c546876513c6) (w 0x2042ab83ed04b6 0x29bc4c2894d00fa 0x174c549809714a2 0x178a12dc0090bba))))) (q (q (q (q (w 0xb645d045578026 0x11466789e306f6 0x3a44d4855f08fe 0x30cc218807301b6) (w 0x1bf45e4805d0a0a 0xfc4368895b0072 0x2045158e471d62 0x25c5288a6f00fa)) (q (w 0x28542ee85d30a1e 0x43202ec00904b6 0x1762ee805d07c6 0x1d843b286cd0f19) (w 0x4341f88e46821b 0x2f22086c05d0bba 0x120472384150dfa 0x19f445e888d18aa))) (q (q (w 0x256c1418a8d1b82 0x1d945498a850da2 0x4341f1815f0ec2 0x2944287805d1532) (w 0x177404b800914de 0x25c01d807d0102 0x291c5578a6680bb 0x96e6608a3e821b)) (q (w 0xb664a78d07138d 0xb64549840d14f1 0xfe01f847685b3 0xbd2206c6131421) (w 0x2c8c34142f581ca 0xae417a4415992a 0x10c605e851c85eb 0x11fe36b840f1165)))) (q (q (q (w 0x5be3b48ab102dd 0xfac282cd670dad 0x212410a45d391be 0x39640eb81eb1afa) (w 0x5122efc32b1d3a 0x8cc33941458eda 0x1fcc3fd88e50e82 0xc722f1c49f15f6)) (q (w 0x19a4155431d86ca 0x4a471e831d00ee 0x1b3c2f1875c8557 0x36c413b8aee863b) (w 0x103a13bc2ef07d6 0x22cc09f83ef0556 0x19fc4cd413f863a 0xaae5238a1d13aa))) (q (q (w 0x23cc35c8ca90961 0x1fc48d86771a22 0xbaa18ec49f0d9e 0x19cc3a286370d72) (w 0x1c443158ab70b02 0x130456f807f063a 0x127c3b288a50eba 0x1d8218ec6cf1d42)) (q (w 0x1fa21b2c7651b1e 0x103e0948515002a 0x1ca258c00b0995 0x143c0be8179053a) (w 0x199c0938e42853b 0x49e2878bbd057a 0x2772260c0970abd 0x3792265ca871802)))))) (q (q (q (q (q (w 0x25645e445159d02 0x28e46cb89c08bc7 0x22946124613944a 0x15f4428462b9bc2) (w 0x2b645e3823f1cae 0x1742ee809700f6 0x18de34b8ac28afb 0x11fc40c8465147d)) (q (w 0x2a3404b8a51150a 0x196a23fca93027e 0x25fc10f87d71112 0x12043a289e306e6) (w 0x16042bd8b5f1352 0x4a455880e70d5a 0x294428783ef15b6 0x36c0a28a2b012e))) (q (q (w 0x99e13389e281cf 0x2a1440c8515147d 0x19ec23f807301ce 0x25c528850f1526) (w 0x5bc09f8a8d14f6 0x24537805d0bba 0x22cc2728de481cf 0x12042c081290256)) (q (w 0x35d43568a3f15ee 0x1742ee8a931846 0x37a445e888d0a1e 0x29440738a9914de) (w 0x22ca094c0970012 0x1742ee8097081e 0x10ba0b7c0090a1e 0x11945428a3f0c46)))) (q (q (q (w 0x442be437394f6 0x2e7c51f85571bca 0x5bc03f8373150a 0x2a342ed812902be) (w 0x2a642ca850f0bba 0x29bc04b8a5101ce 0x2242094c00914f6 0x48c095836b0c6e)) (q (w 0x2d5c6d8890515f6 0x4a424c86cf093e 0x39c004805d012e 0x308c02e86d681cf) (w 0x116413341238bba 0x36c07489a9180e 0x1604039858311e6 0x174c27184e50aee))) (q (q (w 0x143c09f81451456 0xfac46f809714a2 0x5bc0af81228253 0x24537812904ee) (w 0x48e2ee805d01ce 0x24541ce8bb713c5 0x21644468659043e 0x3a445d88bd1352)) (q (w 0x1e340398dc10cfa 0x48c36584e51526 0x2a6413b8595151a 0x237c3b086ad0252) (w 0x1742ee80e707d6 0x25c0048a5114de 0xa742828c2481cf 0x2402e85dd1166))))) (q (q (q (q (w 0x143c26f85e28247 0x1d743b6862b00fe 0x177c02241299bc2 0x130468a813913c6) (w 0x2c1c34680e91352 0x18ac01c812900e6 0x1d741e0876d1456 0x1fc5728de1184a)) (q (w 0x29bc02e85dd0246 0x39c50a809714a2 0x160c23840458012 0x2a4c51f85fd09ee) (w 0x29bc04b8a510276 0x3bc039845b150a 0x202c30d41238a1e 0x784181837b017e))) (q (q (w 0x49c31382fb13c6 0x153423189a9027a 0x294453d8aa10246 0x28ac09d8a15012e) (w 0x1cc22d8a850f46 0xfcc61286ad01de 0x1742ee88b31c8e 0x48e02280e70012)) (q (w 0x28fc10f835716f9 0x1194339837b14f6 0x1d044f18a2b08b6 0xf0475086050216) (w 0x25b45ab8ab7063a 0x48c6d886cf093e 0x1774022813b1526 0x2944537850f00ba)))) (q (q (q (w 0x240738a15012e 0x12a42668aba808b 0x4740c880670bee 0x15dc2c089a9178e) (w 0x28fc11284810a9a 0x17746f9862d15ee 0x5744c2894d0a1e 0x197c45e888d0702)) (q (w 0x39c50a8b59117e 0x29bc5288a990b2a 0x29ec04b80450012 0x1b5c36f815f1456) (w 0xa7461286ad150a 0x2a3402e85dd1166 0x37cc53d411d8012 0x16542328a3f150a))) (q (q (w 0x25c52880451532 0x4740048a8d14de 0x49e10c8dc08247 0xa344e381d70429) (w 0x64467e84030642 0x22444d485010f32 0x3a417982f71182 0x18ac5ac83810d1a)) (q (w 0x49c549815f1456 0x120424d8a850072 0xf0409180730c0a 0x2a3408e8de1184a) (w 0x39c50a805d0bba 0x29440228a990b2a 0xe60048a6f012e 0x29ec1ac81d116c9))))))) (q (q (q (q (q (q (w 0x2a4c5428985129a 0xda44f18c250d8a 0x1e545e188bb10b2 0x177401c83f306ca) (w 0x391c02e88b301de 0x11454c859501ce 0x24537809714a2 0x17143648d4e80bb)) (q (w 0x2adc1518121178e 0x36c4367849f16ae 0x174287809700fe 0x1774022803901ce) (w 0x28c431987a08073 0x294c5278a490b52 0x1765c78e14808b 0x281a073c32514a5))) (q (q (w 0x25c01d411d83a6 0x38e201cc0390243 0xde411641238d9a 0x17442e18c6b0b06) (w 0x2d3c4e741278072 0x31ac15d8e4e8253 0x17ec2bd4127824e 0x4ae28780390ba2)) (q (w 0x271c66783d113c5 0x26a417c82c90606 0xb043568287181a 0x309454288bd0a92) (w 0x29441f681271c8e 0x19f43bc8a2b012e 0x2a643ba8a93151a 0x25e01c876b0012)))) (q (q (q (w 0x1bf462a84811791 0xfc47588287150a 0x51c45e89fd111a 0x42c04b8a15182a) (w 0x2a4c515867d0256 0x143c0048a8d1532 0x17443ba87790ed6 0x2c2204bc07d0072)) (q (w 0x174404b812796e6 0x24bc2e740978072 0x17441f588df09c6 0xfac3b041398072) (w 0x1cc2a480368277 0x265405589ce806f 0x1dd4121812a827b 0x2445980390ba2))) (q (q (w 0xa74584412b812e 0xe42e888b30256 0x173a04bc009012e 0x22f42fd888d1c02) (w 0x4e450a8c15150a 0x28ac54c867d1c8e 0x1dd43bc876b1526 0x25c0048a8d0072)) (q (w 0x139409d80368257 0x143c3ae80f109c6 0x4ac01c85d10dbe 0x399c5494037812e) (w 0x4ac04b8009006e 0x17ec1688048806f 0xe42e880730a8a 0x3c63688eb0812f))))) (q (q (q (q (w 0x143c04b80ef0961 0x25e01c85d101e2 0x2342070c0e10071 0x5e403985810a8a) (w 0x2c2409384b102fa 0x1ce01c85d10a1e 0x49e12f8265083d 0x391a095c30d1351)) (q (w 0x1ce0398037012e 0x1b3c24f80e10eb9 0xe42e8803700e6 0xe60738a4e806f) (w 0x294201bc121006d 0x213453f407384b6 0x1b3c024409794aa 0x1d5c3ac81828093))) (q (q (w 0x39e2da8ace81c3 0x4863be874b0e92 0x4e61d8877f0e95 0x4fe14883c51a45) (w 0x313a0a2c4c70b7d 0x10dc70b414799e6 0x296438c8a6682bf 0x1614529416f93b6)) (q (w 0x5f64c48a6314e2 0x292452c858514cd 0x18d43438d248307 0x2f2c4d641d1839a) (w 0x25c52a88590ab6 0x19e458641d388d6 0x146c2c187491512 0x11ac04b88590efa)))) (q (q (q (w 0x8561b48a5514fe 0x216401d8bc114c9 0x304454e421994aa 0x15cc10c8a73042a) (w 0x25c53f8369152e 0x8f454e421588d6 0x146c05f8595135a 0x8b64e582198a3e)) (q (w 0x29cc1b48afd16d6 0x11ac04b821503a6 0x96e42c8a7f14aa 0x29cc12d81cd0459) (w 0x29fc42c821503a6 0x74e235809714aa 0x120a10ac6891b89 0x172c4f841d383a6))) (q (q (w 0x2db2116c72113e6 0x41212dc5250a56 0x34cc52042678dde 0xa466cc851f04ef) (w 0x2964531868114b9 0xa8e62d8a9c853b 0xf3a164cc8713fd 0x27fa168ccdf07aa)) (q (w 0x28ba179c9eb1aba 0x146a18ec9eb0e42 0xd5e5238325821a 0x169a1acc853099d) (w 0x2a7204fc927013e 0x8bc0824365990a 0xdae65f886c845f 0xdce54e85cb14c5)))))) (q (q (q (q (q (w 0x16f21e7c0970a35 0xdac2fb43d186fe 0x11d430c8b0486d7 0x1fe44208c0d040a) (w 0x6442fb886d10de 0xa6c31484f7007a 0x103e64e89f487ab 0x10be4b780371315)) (q (w 0x116e24586bf0cad 0x298a1b5c4f706d5 0x118e5228a571aea 0x51223fcb2d0c1d) (w 0x376409c848395aa 0x16142e58d6e8933 0x14644cc803b1466 0x126e52189d31436))) (q (q (w 0x39a46ac83551745 0xdc3b38a331482 0x14642f589990936 0x146a24fca1b13a6) (w 0x165454e427784ee 0x141c10944c194aa 0xb0401a44cd9196 0x3c006800b0ada)) (q (w 0x35040f388b0806b 0x1dbc7108971106e 0x3c006800b006e 0x20cc2a78863062e) (w 0x26343ce8aff18d2 0x204c00387f4899f 0x26343ce8aff18d2 0x3c00588c519ee)))) (q (q (q (w 0x218c05f854b001a 0x1e7457f8c690a9e 0x133c01a8339131a 0x34007800b118a) (w 0xf8445c40078a82 0x1e74003833505fe 0x191c59a4007931a 0x1e003897a806b)) (q (w 0x94413a838f1a71 0x244470985f50966 0x21b43c78d9708ea 0x1f6460688431056) (w 0xf43208b450fb6 0x20cc67b81910536 0x209400c83350672 0x5c2a5881309ee))) (q (q (w 0x2fc2a388a3000e 0x26343ce8aff18d2 0x3c0058541118a 0x1e2a78863001a) (w 0x20cc1f0803b0bd1 0xf0425888371a2a 0x15b417f87150582 0x2c2a088c5000e)) (q (w 0x153c431800d001e 0x2bfc63485471146 0x2cea003c98d0f3a 0x21646ac400b866a) (w 0x1c4bd400d90da 0x2c82007c805000f 0x239c3a740178b0a 0x94612f82b68033))))) (q (q (q (q (w 0x1dac16580e70e95 0xbfe62c8a488597 0x11d651b867b1475 0x17da258c3b70e95) (w 0x1a1c62744cf8322 0x14065c0800689cb 0x14163b9886712da 0x1344211825f0569)) (q (w 0x5d2283c3e507c6 0x141c20e876102a6 0x2463b3809082eb 0x37640488b2902e9) (w 0x1d9c19f81390762 0x5d620789f88123 0x28ba207c585091d 0x141e3bf87671156))) (q (q (w 0x1ec03c8077000d 0x55c0d682da8a2b 0x964463806700ba 0x1d3426382bb06be) (w 0xb6a292c3a70e96 0x1a920abc06102ae 0x2b2c03386310142 0x131c15d801102ae)) (q (w 0x155e1d3874b0e9a 0x14942adc5ab0075 0x14961d3874d0aae 0x9540ab80d705b5) (w 0xb9202ec05d035a 0x17446382550f12 0xaec1d3855b06be 0x17629287670a9e)))) (q (q (q (w 0x2a0c53487ab1471 0x1d9c3c441579346 0x144443d41ad8a4a 0x198c11d85150d3e) (w 0x35c6038ad506ea 0x2142a081ad05ce 0x153c15d83a700ba 0x176292877b0ece)) (q (w 0x2d7c050845905b5 0x17400882bb074e 0x39bc18c8c2c81af 0x142c2ad8ad9125a) (w 0x14943b3877f0076 0x6b602e80130022 0x45212ac32f05cd 0xb6c03280610b7e))) (q (q (w 0x14943be82bb074e 0x4560d6805d0022 0x19412c85bf0109 0x6442e581fe85b7) (w 0x292c5348a5b0b06 0x239c04289a31512 0x3241ba82db0d66 0x150408a80b1180e)) (q (w 0x1df42a783a70a0e 0x6b400885250ece 0xb6a0ffc2bb00ba 0xe9c1ba86b300c2) (w 0x112c4cc42db8576 0xd7e0c8836a8633 0x2cfc2b9809717d5 0x152c0df871f14fe)))))))) (q (q (q (q (q (q (w 0x160c15d832f05ca 0xb6c06488e7010a 0x7fc08a8011180e 0x1d9c3bd805d035a) (w 0xe9c2a785250efa 0x6b62a58aa6810b 0xfe403f8c7101d6 0x2942198717010a)) (q (w 0xaec1d38115180e 0x1743b3877f0a9e 0x1762a080d70a4a 0x22943af84e70ec1) (w 0x2963f28a4e810b 0x35e3a685b71595 0x28e2075c3f3001d 0x1c8c51241158e46))) (q (q (w 0x3c2eb896883ff 0x13dc2c487a085b7 0x179c2f2800e86d7 0x141e3f388b488b3) (w 0x1d9228ac32d1969 0x51c54a45259a9e 0x28a43b381910df2 0xdc52f833b0e62)) (q (w 0x155e3b98b0a828f 0x19e43438aa51539 0x2fa458b868e8adb 0x3a2bec1cd060e) (w 0x1de03b807b00f2 0x2d0203cc6b11525 0x60461f407b8efe 0x27c42c289f28303)))) (q (q (q (w 0x9de42c82768b03 0x5022dec5a90be1 0x29620a0cd990b1e 0x16fe53f8a670b96) (w 0x1aaa2e1c5cb148d 0x1c5459245c584c6 0x98e13181dc8b9f 0x1746715807d0435)) (q (w 0x3a2e9c7751805 0x367a2eec3e507c6 0x146c22380bd016a 0x53c0ce44479b32) (w 0xd561aa8d98829f 0x2f9a065c0cb00ed 0xf6c34f45df8cbe 0x1dfc2638e2507b2))) (q (q (w 0xec16b83a1154a 0x267458885be87b7 0x8b46ad854f14be 0x275c50f8a571466) (w 0x172c54845e38a96 0xf6c02e85830bc6 0x2a222f1c03b05ae 0x152c5218a7f173e)) (q (w 0x13dc26745e98cf2 0x29cc5178a970bf7 0xde42f4874a8bfb 0x17f45c58a010156) (w 0x152c5218583135a 0x2c64435885f166e 0x153c4d68d590bd3 0x178c5328a7313ce))))) (q (q (q (q (w 0xf6c01d82d700ba 0x181639189a28bc7 0x1c8c4ee4619976e 0x274a30ccea50c32) (w 0x26444ec89d10bf6 0x1c8c541461b93c2 0x2b9c1258af08c57 0x27b42028c770bee)) (q (w 0x17ec000802d02d6 0xaa4182897f0322 0xb630289928003 0x11520b5c72314d1) (w 0x186c105802d0002 0x2c643ef879910d6 0x152c2a7861910be 0xf041f7800f15ca))) (q (q (w 0x1d7409d87610512 0xb5c02e85830bc6 0x62e383db0076 0x1e64279838f18ed) (w 0x17ec4378875181a 0x293c5258a4d0c52 0x1ab41e08a311336 0x152c2a781e712da)) (q (w 0x29543ae8761115e 0x29142e485cb0b9a 0x25ac4788a1d148e 0x171c000893513aa) (w 0xec16b805d0b06 0x226c2f8400187b6 0xbfc31486e3005b 0x291c3f08a310b52)))) (q (q (q (w 0x160c61d80a5149e 0x21ea125c0011496 0x170429880770c02 0xbfe160805905f6) (w 0xce417f83eb17b1 0x14c6368845885ff 0x25b445787610ebe 0xbfc4f7872114aa)) (q (w 0x2672125ca4b0496 0x275c50f8a571ade 0x178e3908bb885ff 0x1e1a30ccad50e95) (w 0x3182318cb771632 0x2edc58c886b1ade 0x1d2c1bc8ba08c6b 0x29a45cf8b370cf2))) (q (q (w 0x267c1928a6710be 0x160c51089d9146a 0x92c2a583db00ba 0xc9601d82d70a9e) (w 0x2fc0c88d6d0a45 0x18e624789a68c6f 0x18dc50f840f1451 0x275a31bc44b0c72)) (q (w 0x18de31b89e1081e 0x5be4d0816f1445 0x18e60b786370935 0x28f44e986351331) (w 0x1742c1816f0c6e 0x92c2a5800107b6 0xc9401d82d70a9e 0x27346b789928497)))))) (q (q (q (q (q (w 0x2e2c23e831d0bc6 0x79c37481e70a9e 0x4125831d9716 0xec16b805d0b06) (w 0x5e41fc400187b6 0x2eba125c37506de 0xec16b80010ece 0x28f43e68a78864b)) (q (w 0x28e42478a7488fb 0x178e38f848f9506 0x2eda31ac71f14b5 0x18de2fd886d10b2) (w 0x18dc324c54b1465 0x297c4ce85cb143e 0x152c24f46378b96 0x356458c886b0bf6))) (q (q (w 0x28bc5328a97135a 0x18dc2a58638893f 0xc942a78767093e 0x1741ed80010ef6) (w 0x360401d858305ae 0xec16b80010ece 0x17400087670226 0x366a000c03b05ae)) (q (w 0x21645a682910aea 0x28e2148c86d10d6 0x28c2584325867a 0xcf62de8a468147) (w 0x28ba1edc58514c9 0xf9c6c6449f9b2e 0x16f619881648aeb 0x18de289851100ed)))) (q (q (q (w 0x301a32dc05b148d 0xb9c1ba86678a82 0xe7419f8669811e 0x25b21cec2bb0f8e) (w 0x5e4007867f8e5a 0x92e1b783750496 0xfe603f867f07f1 0xfe400781ad0301)) (q (w 0x180403b80a106e2 0x8ec17586370e2e 0xaec197824b011e 0x19a417241ad873a) (w 0x10ca0d6c2bb035a 0x128a125c2bb0cce 0x143c3388677097a 0x128a1cec7110a22))) (q (q (w 0x15040328c8f0076 0x1c5c0ee82630c02 0x92c175839d058e 0x20411c836f0512) (w 0x19d20d6c1ad0576 0x92e388867109c6 0x2b1a131c2bb06e9 0x3a1bac7930886)) (q (w 0x347c2fd43f98bb2 0x108c13d82b48867 0x158c2fa4443883a 0xfe22b1c5fb0322) (w 0x32403b43f98bae 0x33c19682e68193 0x176615987088baf 0x199e3a48cad0e95))))) (q (q (q (w 0x3a334c72314b5 0x25b44ba867f987a 0x18661dc86188d07 0x5163a681450e95) (w 0x10ce0c8830d0865 0x20a346c7a70bf5 0x20e1e283c706fa 0x26fa18cc3191335)) (q (w 0x53a1bec9c30d02 0xae417d8b6102e2 0x15663b9855882e3 0x1a3e4ec8ba713a1) (w 0x9f4000820d0775 0x16d42dc84bf0826 0x1cc40ac80650492 0xdc01442498ef6))) (w 0x17e41fe85530cce 0x19c47d825d0e1e 0x1d243a581590492 0x2498ef6))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9187487476534151176361),(1,17613853160288775911932482322849480708),(2,77380587629354282248241298),(3,136903023509662),(4,121),(5,9408960980014240940182),(6,13023838215236282130457),(7,13825851550),(11,29319808815912930834153497),(12,1139539913106489500),(15,2048733840631423137338152290746374),(17,1148557009375183023),(18,732891939054790170753278222374),(19,4612100382032457539620),(20,9372067508911668363456),(22,1661881595122647120),(23,2089281327771039405301756061679620),(25,927847638929694901),(26,9187564022331767832712),(27,2089179),(28,41875550224949744935675603260174663739),(29,16711901396),(31,446467747331808292903077030002358428696609),(32,145140367032329),(33,13423149161),(34,5111761499046746148053551399272532),(35,13423018121),(36,9408915967108852539586),(40,2892117),(41,15089778950057228369924),(42,616566984871892039575342088351),(43,4612194982366664163396),(44,855785096552456355),(45,3726625148993387438105),(46,139104932552885),(47,30528955996465790372356121),(51,13691617436),(55,14942214005766452543494),(56,37782916828106973918961705),(57,1117009269243183173),(58,8781713157805590405283),(59,13020446866),(60,9150665994297548857451),(61,1139547610493231285),(65,2292152470063406329365508443389956),(66,9445881497456609804470),(67,1477290635920179217),(68,101167352053907),(69,34156213169750180115161129),(70,193520556802065),(71,11476992165),(72,631425893781194106217837273256),(73,1711436585125765173),(74,14056981969857986076708),(75,1144030867007455301),(77,864774695164502069),(78,15975263202939601338387),(79,524942193923226597285644402839),(81,5192923320274711275058505186508952),(82,8855491114249071943764),(84,96718677764131257345040425),(85,11363577188362450542617),(91,1393950400817067627923708945881330515504578564),(92,250089580155203019694128889862),(97,614074481177551579073395228692),(100,873797844385112213),(101,959373384130732181),(106,140202699243687),(107,1153060608600187068),(108,954862087519273109),(110,77378373745326066475860128),(111,1252030385236402194),(112,77682892826165798889537686),(113,106663500783767),(115,1139534415615467701),(117,1148531167496429742),(120,1148547112495407279),(123,71939794188723605458084010),(127,1148557009375371445),(131,970579147049783329211019296774),(132,1148526769718280342),(134,1008922878186094661),(137,17047126068),(138,13422362679),(139,1148521271623344282),(142,594275298788421643018084974648),(144,1139547610761928885),(145,1153061708514123951),(147,9445800424966601416864),(148,7084387492799594340404),(149,9150269673678358126647),(150,41875550224943699420940156492925337636),(154,869299193969426585),(156,1139547610761666741),(157,1153061707239088311),(158,762627285891918790006554443831),(159,96717644530287048156061721),(160,4612172457220627726356),(162,77380587516763741741351068),(163,347129391349083769178459134215256036573209),(167,67706635115487758793293976),(168,1008910231185637528),(171,871582331471126739796548632641),(175,9445872497955345768629),(176,1135009372759179325),(177,10330604554030355259400),(178,869297544769233046),(180,3023211),(181,15033172023),(182,14462675240287337824262),(183,554663031141379816251819016277),(184,5192923323901673228366377509101720),(186,107603031841645752912257078),(190,1135030266031145053),(192,115462010036383),(193,1008926177526317149),(194,7010587002960048496790),(195,871594416043363449824990142472),(197,84627943612281336904228872),(201,981888635099136155),(202,140754603065569),(203,762646023799256852598085869621),(205,864779649745649816),(206,1008894837821505688),(207,13392845164751415476272),(208,1008911880453079192),(209,1008911880453062808),(211,15121510078609214046209153087049875460),(212,1878024136908111907),(214,75264303087504856045650072),(215,1153058409375260853),(218,29319587364913703173922841),(224,122106156644342787438133278),(228,6936804533563641110676),(232,15532721522146049171497),(233,15533302540925483425845),(234,113261980008599),(237,72846340749793457857699976),(238,94569275629730),(239,98967590576290),(241,34156213174253781890277449),(242,30830486434547406045691932),(243,140204713124081),(247,1148518522038804630),(248,95668787273890),(249,100067236446375),(250,8633886943155789275188),(254,1139513522209980564),(255,12885426231),(256,1153060609002479789),(257,89466598545432033404174344),(258,732894659248564768110910160904),(259,1252030385236402197),(260,9445602261084432310432),(261,16107618416),(262,1153058409979224233),(263,8597038522895112151190),(266,117269973957727574904930308),(267,118477608298068373619736582),(268,56497342169465235703017644770177089589),(269,4868370110340477774517897425830024),(276,1342104578082299938),(277,777516413555760094552778883098),(278,1008926175513272415),(279,5679530306271958959592283083841544),(282,130304208838818),(283,1058459173606678686),(286,1139547611097014425),(288,76471605598141849628164254),(289,9408920470160200163483),(290,810731500172943415),(291,594281945629611461525507751996),(292,1139547611097563368),(293,1062978718837366954),(294,13577312605488242360365),(295,11806208971939237896224),(296,1080994215583162542),(298,9187325326054764462228),(301,64382568785447388469018783),(305,846779546430947482),(307,12580931677442910879752),(309,9408663734191960432790),(310,64079857665652720261169304),(315,15533293527129024856149),(316,594266231623165875646714355732),(328,7160314572321919689111910191161429),(330,96718677547956825762406441),(331,9445818463005819003055),(334,1135035763588440154),(335,1148550411030372527),(336,628949709367843242010332536885),(337,1144052859521712237),(339,72846562137745039782396073),(340,12886392896),(341,6490925734386287186057427394478139),(342,8744752085973725454484),(345,864788446912544936),(346,1080961229026328744),(347,1080969475564880044),(350,129206710608035),(351,12581188424408348008516),(355,129206710657187),(356,1135035761172521014),(357,1148557009039925429),(360,1144019870952112191),(363,1135030266232520916),(364,136355549347945),(365,9445881512851987087518),(366,12215287860),(367,100617462005913),(369,554657590975191559220115447872),(376,13422813256),(377,9298023806544864845878),(378,855784546662342809),(383,4543799551110183454731602712281173),(386,6715425574330449731637),(391,864791194214801465),(393,842270998262964375),(396,7822320290747986255896),(398,42041886283444080350254450230791225436),(399,114856217869494648656535611),(401,1080961229026295973),(402,17047289928),(413,1148554809747972280),(414,871582331471180809379819257940),(420,136905372475561),(421,12986944728738600329247),(426,1715940183612497940),(427,12544794893000681193564),(428,8276035240809413046795111397621768),(430,6490965352095059700885056257687612),(431,279804977834523939713378164761),(434,9372081019710482661469),(436,3449189),(437,309519166034519324155938824265),(438,76775645036649804708429909),(441,9372081016405639307359),(442,65300373987152985935015287064147050500),(446,1053934680170930216),(449,11363460092572981370921),(450,11363460092572981239833),(452,114856217959603475984515125),(453,4612194980716792586308),(458,869298094726373530),(459,16913465468),(460,1148520721666203814),(461,981900731069595851),(462,1071985918092099754),(463,954869236425367636),(465,1080992565644075062),(466,112162871140533),(468,792354168956826382205434232892),(471,2924865),(479,594281949282472158266152099904),(487,102768066568106004924039253),(488,118779765975004035110010884),(489,37222684203478200165300519353568395318),(490,2292167330180577201605499343413273),(493,9371927843438961860693),(507,17046896664),(508,140202833862830),(510,633898146602654643219580125360),(511,16107167856),(512,17047715964),(516,7121303499498463723668),(518,107603031922750680258486330),(519,34155881083317010523922505),(520,9334921801040624099485),(522,3948071661666938036301),(523,77077286011074076956958876),(524,5172608730274814856774245351186568),(531,72544183262027124739326006),(532,1878041731241902147),(533,138550679928935),(534,119860593516741),(535,8456454161),(536,1531274456545337369),(537,2292152473388247490218667104722969),(538,15168348338),(539,15906611389),(540,114856586804406360558280789),(543,1148557008972718273),(544,31057991495132781406228438453275766704082016845828),(545,633897842784581568847280406688),(547,3791296840221634264565139832245526067243171844),(548,932356736383549611),(551,1459212463790161989),(553,631420149132809441467375648930),(554,15033876576),(555,16912924796),(556,17114587310),(557,13355929156956256428111),(561,623989487689465319170494906441),(564,11363487116369903132708),(568,279805582445007699618111758406),(570,1053952271551668296),(572,1049460773062516886),(573,343044507442738789889168645213776890994724),(574,12544866943991743742037),(575,32644834507276464907649044),(577,72544293987534161749688532),(578,17047683192),(583,72542928333927728917741653),(584,1040484),(586,76774611865835098239860862),(588,42374274431840601068807516024854814901),(589,5152348593920463748246767114297416),(591,61149640013552518096226307553473667113),(592,7221117235289283382089701510520868),(594,16644833376),(599,9187537010080792092840),(600,1153060608666935469),(601,1585326998728319008),(602,7121289989799294681252),(608,9372081013107238641757),(609,30226023524740091458338844),(610,11364059142800201285734),(613,14020660502088248950843),(614,594269254085536595229594140808),(615,12986944727638283395097),(616,1008927823371681944),(621,9445818463006825767088),(626,14020088508101866299483),(629,918840439138066596),(633,275380615581339697792283261488201052227716684684771332),(636,14462751801482010001480),(637,1148550412104114359),(639,34156213169750182262906953),(640,9445881520547293569198),(641,4543754985268990668103268610777160),(642,140204444573889),(643,3121499),(646,129206912049330),(650,855784546662498457),(651,140202833617055),(658,631421359829732681397136998572),(659,123157516968032),(664,140203773485279),(665,1004408832058056873),(667,107603253436822849469349984),(683,1148554809747972279),(684,1148554810150625467),(685,139104932831451),(689,7139687984254075278576939054931993),(694,628948802710529645173902516325),(695,72542928631195542101860405),(696,70729171052474814881349786),(697,1144046260170244201),(698,8670811988391068295322),(700,77380587498749892517912723),(702,30528513220554930210021401),(703,1121528813937238199),(704,8265123229802445840438),(710,1531273906789916740),(713,8707921672959430025378),(716,9408708772937415934118),(717,1153060607593291963),(719,1153060609002922204),(720,633901773527696444696206721204),(721,2292177235816843818464013678288937),(722,1135009372759384125),(723,524942193923226597285644402834),(724,8855446078258770772049),(726,16644522042),(727,15532721522146183782436),(728,16644964464),(734,869297544702009494),(735,1144037465284968543),(736,104465954168979),(737,8265096177968246120532),(738,1135039063399170213),(743,7822369847941442863256),(744,4868370110340477774517897425895560),(745,140203907621071),(747,6936800029964349186201),(748,4888650045273935996549749370355880),(749,1135043461243666541),(750,140201558548671),(751,15827815375333311086665),(752,136355549610089),(753,72542928446517719602004053),(756,31151108486769207041892981659575495446142810497077),(758,4868332966094153579178642782421054),(759,792349332072929287970629664830),(765,106389641527147772022104089),(766,7140037126569159145392257431576601),(770,10200997912),(771,77380144848943670346997936),(772,9408663732542290206870),(777,7464421968194166824600752930734177),(778,1603340847951945733),(780,9445872508402115453085),(781,7140002459411470432600196339433524),(784,7121285486749557342374),(787,1148518522240155807),(789,16107044919),(790,4612181473217049231402),(792,69288200038047991198404840555752325126),(794,14630772826),(795,1728674),(796,23204115262113595939108048132436025889902994096213),(798,1148531167496429731),(799,130870389374329168664535065),(801,1878069771338784859),(804,136903828127816),(807,106663836426386),(813,554661214394964627090355593241),(814,1080992565509873716),(815,3514721),(818,6973698017312745242760),(819,77380587570810236207530188),(820,14630469687),(821,2081016),(831,1153061706165313710),(833,140754603040951),(834,4612167960768899620909),(838,2292179711696774792747378056495129),(839,871577494587166556683382456345),(843,132507057873052),(847,2080950),(849,138554573168874),(852,9187559481344248258645),(860,102266259726501),(861,16710942792),(862,131957099847791),(873,7785372775352185880728),(874,628941247625191905028184670334),(876,9372026984762365960366),(878,13134644789265474297892),(880,1062978719843868847),(886,111225344855152482161532969),(889,114856808354493030586097756),(890,465521072037528308352264347721),(892,138554573144173),(893,139104395993269),(901,42540184515162581979670905412962877610),(902,1148531167496462499),(908,29319919523414914579734553),(910,1148554809076883639),(916,864790092891062333),(922,1135019818925662394),(931,1144042955796766823),(936,13134590744420476690477),(938,14093884489946221781051),(960,1531274456545533981),(961,11584848044704527540250),(967,111225344855152483302449200),(968,111225344864161882050404425),(969,14499438098204019703812),(970,1148524020133961878),(971,623989487468050383928588173436),(972,3547457),(973,14942159955973048942596),(975,15533302493644201828425),(977,1148557008100139191),(978,762621844692483172466873032757),(980,1053957774546190498),(982,1148525119041421462),(983,9777116656828877504516),(984,1121499673590669476),(985,1541621601013594069809542570573828),(987,14794640053176776130566),(988,67707668218725379429564543),(989,1860000941231734803),(990,14351918195407746891782),(992,14610172612439680614406),(993,126940605530679197676290068),(994,1860009738398629923),(996,1932084926770348099),(997,3514715),(998,1531279404817883209),(1001,3252503),(1004,3449113),(1006,111225787599529900138831945),(1007,3547417),(1008,1153058407294886057),(1009,139104396091548),(1011,3383643),(1013,3416379),(1014,3416411),(1015,37782879934618828312059972),(1020,3449129),(1022,3547433),(1023,3186987),(1024,7121298996998348071081),(1030,3416373),(1031,3449141),(1034,923343489412317364),(1035,3383611),(1036,34156102471271341496115273),(1038,1387212592837468180),(1041,136905305694376),(1048,1148557009375559868),(1054,522472963416333114554352582802),(1056,3449161),(1057,3481929),(1059,828762948898160788),(1061,75262642876032423065501846),(1067,229254349103172),(1068,3449173),(1070,495231026451139556303891505206),(1072,1148554810351870127),(1074,1148554810351952047),(1075,1153061708111552687),(1084,139103322218668),(1085,124258908332215),(1086,7140002462434670461387701423521886),(1089,762647838073574119013219794997),(1090,9408979025202566103221),(1091,3383659),(1092,3416427),(1094,3481963),(1095,30528513220560428170911785),(1101,3023201),(1106,932350688801276086),(1108,14227767351),(1109,12885942336),(1110,594281949282526205864425005108),(1121,111225344864161882050142249),(1123,139103053717676),(1124,1148557008301629628),(1126,1148557009375469775),(1129,140202833617079),(1131,130305551278274),(1132,732894659248600801855731433497),(1135,1148548761762881719),(1136,1148554810352296158),(1137,9445872506752915439803),(1139,139104127639708),(1140,128651249950725),(1141,8781708649255677542556),(1145,139103053766828),(1147,13134568225872583958569),(1149,139101912703165),(1151,1067481769648562348),(1153,1153060609002741948),(1156,76775054641747058719260824),(1158,1153060608600146113),(1159,1121528264248697000),(1160,96717644530287597978984473),(1162,1148521271623344298),(1163,981901275388715101),(1167,1062978718233223331),(1177,8707921659766834151599),(1183,14020507397294648033377),(1185,131957099831405),(1187,819747501359243321),(1193,1053965465691218016),(1195,129206710722738),(1197,131405465313438),(1200,633902378433350628878411292796),(1201,1080995317913600191),(1202,4746579081303256567797633476370496),(1206,140754603040975),(1210,1153061708111470767),(1212,1076482920313839767),(1214,2292184664666115886695801392857120),(1220,1008926177526521949),(1243,131954818482281),(1352,15033426016),(1359,1153061707239088287),(1360,16644964457),(1364,8265096218101628436561),(1365,14462598659850004201478),(1366,1582191371073917402547305542893572),(1369,14020088508101866037301),(1370,136351656640615),(1372,275380615581335613240420343180608564062020228350001156),(1376,4612194980716792684617),(1378,14351864145614343290884),(1379,14499483139698522718212),(1380,8338730055520019046437),(1381,1153060608599883932),(1383,139101912670389),(1384,18776927656597554358921924727409786884),(1385,229254349103124),(1386,131957302050973),(1387,3481957),(1390,8264952076524132671509),(1394,1148557009375445199),(1396,140754468577483),(1398,17047142526),(1403,13356005719799457685578),(1404,13355951676603929239594),(1406,13134550210373489336356),(1407,1121496924677259414),(1410,111225344864159132801376304),(1414,13134590746619634556996),(1417,115153763279410692893253657),(1418,3383679),(1420,3416405),(1421,2793801),(1422,3394583748519991353364),(1423,2793781),(1427,3514709),(1431,1080973868778971237),(1432,169882935853116),(1433,1148554810351853737),(1435,3547445),(1438,4612100382582213353492),(1439,139654687866964),(1441,1153060607593291957),(1443,1153061708312879279),(1446,3416445),(1448,1153061708514156719),(1452,1711436584052072507),(1453,1121500773102297238),(1454,3837377681477190885412),(1455,1139515171880214682),(1457,1153061707239137439),(1458,13134644792563942072356),(1460,31435797966661147733434409),(1461,1144024264971460649),(1463,824258248618221716),(1466,64079857656643871470452887),(1467,3416421),(1468,954831848063475796),(1469,824258248953856148),(1470,99136086627477145067790406),(1471,7822284278447064383545),(1473,71032730776550515221758147),(1474,53172771041497451133318078226816761908),(1475,16710926432),(1476,77380144655278989490192557),(1478,9445872496305608679618),(1479,995395035397914781),(1480,1153060608600146101),(1481,14020606465495427686492),(1482,32644834507272614469509145),(1483,32644723700696387932299305),(1484,562164749229097569010686127702842412154884),(1486,3984965149814021595204),(1487,3984960646214394224713),(1488,11363577191111565156377),(1489,1711436584052072501),(1490,96718677692073663307112473),(1491,12986944728738600329241),(1492,1711436585059000412),(1494,107599010113662215692558372),(1495,17047388244),(1497,38386973823956482364186649),(1498,1153058409375244457),(1499,1531274456545533977),(1501,1080966173539803194),(1503,14315015698961427202052),(1510,12101964894408327045127),(1511,7084410014100092207255),(1513,1148557009912447198),(1515,628941247625155879530505896036),(1516,139652204650580),(1518,1711436585059000380),(1519,180875837481028),(1523,12987016787982040137801),(1525,3837377681477190844452),(1526,13134568226422339837993),(1527,14228119636),(1528,106663500832919),(1529,309519165923820844763268423721),(1530,1558330689530331227),(1531,3121505),(1532,4612122919274463854624),(1533,37782510954696408232796185),(1535,1153061708514443471),(1536,1711436584052023349),(1538,64079857656643871671869592),(1539,116558635663509),(1540,16644472884),(1542,3481969),(1546,1711436585125814331),(1548,1153060609002799291),(1551,12544240884268099248148),(1552,4612167960768899743804),(1556,89464679944441726964629529),(1557,124258908299445),(1562,1607818056078630948),(1565,116560447201364),(1569,111225344864159682825822285),(1570,5111692164732180307130734076977304),(1571,1058450378654703779),(1575,1711436585126076507),(1576,855787295844130979),(1577,628931575037827164805561851989),(1578,13355951675504417628234),(1579,819255),(1582,8670825501939333480623),(1586,1661881595122548768),(1590,11363757330148387692569),(1593,9445602264933326889115),(1594,116560447397972),(1595,96717644530288698296016921),(1596,940910600817609879935061016701),(1598,8634085152667758051421),(1599,911196411842599005430076940312),(1601,8818561578617231671459),(1604,2292152470062705267505270049783812),(1606,9150593986731625611357),(1608,11363649248705535975465),(1609,1531279404817883213),(1611,7010591510958058045590),(1612,864793391560163391),(1613,1153058409375260825),(1614,13134590746069744394313),(1618,77380587624847382743548010),(1619,1022421581367271574),(1623,309514329630070912962005499929),(1625,96718234970215894344867865),(1626,855785096552530073),(1628,12987070831177568460873),(1629,4612122914324849532953),(1630,3394583744670693883929),(1633,99135754491495030840434713),(1634,8744675526429528965284),(1636,96717644530287048760139807),(1639,855784546662473897),(1640,954870333856481429),(1641,8781713157804248031390),(1643,107598382910851810100584484),(1649,6789226075724734283926),(1651,99135754586077220420763656),(1652,1080995314088116392),(1654,1531274456545533971),(1655,139653009956960),(1660,13134545706772720853028),(1661,792320012116377257676477235225),(1663,1008921229322182856),(1664,98966449619093),(1668,12765583799854018551837),(1670,129206710624419),(1671,16710942744),(1674,29319587364915352709799961),(1675,136905304703000),(1677,111225787599531549473243213),(1681,96717644530288697490612249),(1682,1896074823731028004),(1683,13134590746069744132137),(1684,139650459820090),(1686,96718234826099057001693231),(1688,1116961435118608493),(1690,1139515171880214698),(1691,11363464596172608577555),(1695,169880721203220),(1696,37782289553216984526004249),(1697,1121500773102297254),(1700,96718677547953526690521113),(1703,71939794188730202729169068),(1706,8154307660125851435165),(1708,12544222869319833788441),(1709,1153058409979240617),(1711,7859159753297432559769),(1714,16783227622449898147299546207893897220),(1715,1148557009375445182),(1717,309517654397557389162696843296),(1719,29319919527918514207105049),(1720,3984965149813551734804),(1721,7822284278442500808763),(1722,4612194980717128228937),(1723,927843789497942074),(1724,106663500767381),(1725,130307363242181),(1726,846777347407683748),(1727,1148554810150625470),(1729,623993719557086362710129983644),(1730,9408897926320587399322),(1733,37782916823603376439337033),(1736,864793395117137981),(1740,1531292598890307604),(1741,1711436583985127484),(1744,7140240110045289810226628444880928),(1745,57430728741762265953616022),(1748,131402915176610),(1749,105014636109986),(1755,106663500800151),(1756,140754602672223),(1757,1139547610493231288),(1761,14056711752231344865312),(1763,94569275646117),(1765,99135754595091017147949064),(1766,11806407135271382786080),(1767,279804977834532940315026071577),(1768,9482747954659811803286),(1769,111225787599531549674766384),(1771,1711436585461653596),(1772,1148557007965921461),(1773,15168061591),(1777,7379562422875380580415),(1779,9335124487216131555484),(1783,633902376736029476273035395222),(1784,1148554259388022904),(1785,37782879930115228684689481),(1788,14020390289414376366172),(1789,11363487116369768685587),(1790,855784546461098137),(1794,9335137999664885350570),(1795,1148557009375428795),(1796,1139532216055341243),(1797,145655974592827369775372087065332959723524),(1798,139101912670395),(1800,1153060609002799285),(1801,96718234970215894479085593),(1805,140204712927422),(1808,77380661380294631497326750),(1812,1148547112495603902),(1813,594281343638898662748470952072),(1814,864791190858883131),(1818,15704342583),(1819,15704965226),(1820,1153061708312797359),(1821,1053947874310463552),(1822,1058450378587398298),(1826,1148554810351902895),(1827,2031798),(1828,5679654112668521459370464486703126),(1831,9150449850652828827709),(1837,8633913994991197044797),(1845,131957436268703),(1846,7464521016093097188125774514569320),(1848,107599010113662765448470569),(1849,1058458075168858268),(1851,1139540462862434485),(1855,873804443334140073),(1857,954852741670437013),(1861,846777347407716521),(1871,9408924973210071949495),(1874,102766516906484831129141302),(1876,112162871017627),(1881,5679668967948992883933763276242966),(1886,5679629350240220369108337999282198)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2464782 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc419781e70d3d 0x2e5c505427d8ef6 0x26f451a8b871442 0x26e2209c54b13b2) (w 0x26bc4d9898f1766 0x2e7c50344bf936a 0x29222daca0f140a 0x24220b7c5bf02de)) (q (w 0x231c47f8c9b0a96 0x1a5413e877b0d42 0x16e60f3869f0492 0x295404b85e90431) (w 0xc7411689e714e6 0xce41a481e70a96 0x1cc413e85b9047a 0x1a5447f85830ef6))) (q (q (w 0x92435088c711e6 0x27a409e8a06845b 0x8c1fc8d66827b 0x220c58f82188047) (w 0x279c5398a55012e 0x27ac1e989e88433 0xde42a082190e42 0x1cc4181823d1c22)) (q (w 0x30646ad81e705a2 0x1dec116874d076a 0x151c2a582490fc6 0x2be05780768433) (w 0x27644e78b8513a1 0x287c1e48a08847b 0x281c38c899484fb 0xc762e583c9139e)))) (q (q (q (w 0x265c4e8805b1439 0xa413e431d863a 0x1d4c20984bf063a 0x326c2a38c991bc6) (w 0x384460c867905a2 0x1f8c116874d076a 0x15043bd82190492 0x2e5c50340298ea6)) (q (w 0xb462818a3084fb 0x8f463b87a51329 0x18344408b370f32 0x9f44ea423d8896) (w 0x8f625f863b047a 0x265c4e8805f1439 0xb445eb84bf047a 0xa42a384130a9e))) (q (q (w 0x384460c86790ea6 0x8b43a683b506f2 0xc0c10c82490fc6 0xa62a0877b0e62) (w 0x17e2a381e70da9 0x2334011812301d5 0xa42a7805e8047 0x1dec10c822d1c22)) (q (w 0x2912014c54b0a82 0x26ec4eb899d0afa 0x27c202fca591466 0x17c4f842198cd2) (w 0x264c02d89ec80bf 0x8b64e689b113de 0x125211ec5c31489 0x191c28c854f0e3e))))) (q (q (q (q (w 0x268a124c0290c8a 0x9f64ee89c100b6 0x153c01486470492 0x191c2a784950922) (w 0x92628c80290c8a 0x6ac168cddb15fd 0x9b404485a70362 0x153c34f832f0572)) (q (w 0x146412480290c8e 0xa60148645064a 0x28944e0888f141d 0x199a044c9dd14ea) (w 0xa2124c74b102a 0xf7c64b402983ce 0x28e2072c00f01ca 0x264213eca7504fa))) (q (q (w 0x26844c789971922 0xa42a08bd8863b 0x150452541e783ce 0xa601481e7064b) (w 0x15040f3cbef167d 0x104e2458e0a876b 0x273a06ac0d50db1 0x282450389951ab2)) (q (w 0x29a46ac89dc897f 0x277a281c9a314b6 0x15f64d28a5d1ab2 0x26e122809b13a1) (w 0x16142d3c0510bf5 0x292c5348a390a06 0x28944d18a5b1506 0x126e24d8a308b73)))) (q (q (q (w 0x1c721edc3db14a9 0x29a429385bf8a5e 0x15f62be8a4c8a4f 0x216c56b8c9d14e9) (w 0x292c5408a390a06 0x151c28787231506 0x25b43ae86cb0a12 0x1d841f283e3001e)) (q (w 0x2b5c0ba45c38ee6 0x27344f68d5910b6 0x27ec4f789f11326 0x3c365896d0b86) (w 0x1d743b083e507c6 0x149c2df87730a1e 0x3a920bac5090a8e 0x14bc0ba45278e46))) (q (q (w 0x1684241824882eb 0x4746a0831c8b7f 0xd5c30d809b097e 0x2164407865f1d4a) (w 0x17c6fc88bb117e 0x256c0778dd080bf 0x2fcc75e409b8e2a 0x22ec3ec8e491d66)) (q (w 0x2594510411d9746 0x287218ec11d1452 0x16e4456831d023a 0xc5c1ea411d936e) (w 0x279453889c91482 0x47454a8a2d1356 0x1b3c39682fb01b6 0x18dc38a81eb0136)))))) (q (q (q (q (q (w 0x16e43b3817d0eca 0x14240ba850f0ee2 0x3a04dc7610ede 0x47418ec6cf0da2) (w 0x189c06d83390f2e 0x5f404d830105f2 0x1d943b3876f0ee2 0x142428787150ec2)) (q (w 0x14e441e409b82ea 0x144404d85e70bca 0x8dc1ce409b8a26 0x19f41b5411d8c6e) (w 0x5f423d88ac846f 0x86c0df8797136e 0x11c03e86d11906 0x1cb43b887670ede))) (q (q (w 0x11a4752421b8e56 0x2e8c45d8859101e 0xf544e944698722 0x27844d7899113b2) (w 0x6f411d805e88f7 0x1e5c23d8469037e 0x17e2dc817d128e 0x7cc02f82e31439)) (q (w 0x19d403284a280bf 0x6cc10e8251056e 0x1b5c02f85d10c9e 0x11c396872b0436) (w 0x17e3b8876f0ece 0x29c452981b5142d 0x28b44d589ff13ca 0x22ec42c8526836b)))) (q (q (q (w 0x1d920f9c1b51bf2 0x1c44297876100be 0x144c28886370e2a 0x26c0ba85090a1e) (w 0x7ce0be81f280bf 0x16e210dc57d14d5 0x17ec52042518e46 0x2a5451689ab14e2)) (q (w 0xadc5d182a8856f 0x5f443688bb0c36 0x21641288ea485c7 0x1dc4128c17d05c6) (w 0x17943b087670ede 0x1424287809b00be 0x2cbc51b405f82ea 0x2edc4cb409b8c52))) (q (q (w 0x2edc5294469943a 0x5f4293447b9356 0x2fdc6cd44bf90b2 0x275430d89e50252) (w 0x2682094c17d13ae 0x147428d80bf0632 0x14441558a068a23 0x11ec6fc88c10f32)) (q (w 0x216425f83eb0252 0x16e43b3817d0782 0xb8a155c7710ede 0x22ec15b8df911be) (w 0x1d6c0be82ab10da 0x1d9c3b787710eb2 0x142428782508557 0x22ec6fc82b684a3))))) (q (q (q (q (w 0x345463f42e390da 0x1141ab8c0d081a 0x11ec5d1867d117a 0xda442c84690436) (w 0x4a43ae86ad05c6 0xfac34185e50bda 0xaac1e082510c7a 0x5f431b817500be)) (q (w 0x2ffa022c50f0a12 0x22451c421b8bca 0x283a044c1f31496 0x296c52589dd1a82) (w 0xc0c0da81f31346 0x1c3404486470e62 0xaac022821b0c7a 0x143c284817500be))) (q (q (w 0x16145cf40458c6e 0x28245058a0d140a 0x22439183d28113 0x2732044c5b90552) (w 0x2241548245060a 0xf0412486791876 0xa42dc805f0556 0x14240ba850f008a)) (q (w 0x25b439184268113 0x17c15580890e1a 0x143c01485b90c6e 0x226022850902ea) (w 0x2e820dac4830b41 0x282c1bd80bf1a7e 0x16fa0f9ca21133e 0xa404483eb0d06)))) (q (q (q (w 0x5d402f82ab008a 0x1162a3850f0a12 0x2ebc24a871f04f9 0x164456987d680bf) (w 0x142402f40898316 0x196c533405f808a 0x5d64cf8a35137a 0x9164de805b14cd)) (q (w 0x1cea02fc34900bd 0x21645a684470726 0x172c347886d10d6 0x27544e989e713ca) (w 0x27444c889d713b2 0x5f44ae892511ba 0x19e448f843884a3 0x15946fc83890902))) (q (q (w 0x215442c87e71176 0xbfc288802902fa 0xa40d2825102fa 0x287c65d899c8553) (w 0xa412882a90b96 0xdcc6b742a9834a 0xa841548a2d1356 0x694014825102fa)) (q (w 0x8f45fd8a528543 0xa8450e899b14aa 0x694014825102fa 0x2e8c05f8354847b) (w 0x267c5238a5714e2 0x17c128823d1442 0x694287802902fa 0x151c02285090c6e))))))) (q (q (q (q (q (q (w 0x26241aa8ba280bf 0x14242a38174847b 0x184411d8ac882eb 0x43429b81eb0c66) (w 0x5d439089f302de 0x14740f9885b15ae 0x28d431b87150e22 0x29cc4cf80bf14da)) (q (w 0x142402f8045148e 0x6f20bac5470a1e 0xce40f581bf099a 0x1c8456b89f30c22) (w 0x434319851f10b6 0x18dc38a87110306 0x2fc5368a35008e 0x1145238a73133e))) (q (q (w 0x151c287850900be 0x16c0b7417582ea 0x291c51a8175137a 0x114284850f133e) (w 0x172c31c405b8a8e 0x342fe416f8b0a 0x295453289ad07b6 0x3438f85b8801b)) (q (w 0x1424287805b0936 0x3602f8547008a 0x27644ea816f13cd 0x1424287800d13ae) (w 0x3602f8547008a 0x279c2e5840f13b5 0x27844eb89d513a6 0x172c2c285e280b7)))) (q (q (q (w 0x143c31a416f80be 0x5be2848bef02de 0x1ef453f8215173d 0x25544898a890d6e) (w 0x17c42e685c91316 0x2a5c27b85f7031a 0x356458c886b1486 0x295402f805b14ca)) (q (w 0x26b4287850907b6 0x2720bac04502de 0x117456280f5034e 0x2df410a84771432) (w 0x29fc04b856d1886 0x69404d86e3049a 0x13dc4c589551226 0x303442f8a43152e))) (q (q (w 0x29546ac885b1086 0x17dc0ba8a89031a 0x2a5c27b83db001a 0x356458c886b1486) (w 0x17c02d8a65135a 0x5bc52a86370a1e 0x33ba006c0450a12 0x29a42a3800d008a)) (q (w 0x362a78547001a 0x11655981d11175 0x29c097405b94ce 0xa0c48a83770756) (w 0x139c73586d71bde 0xb041f5813b0ebe 0x26e1f7800e80bf 0x155470685790009))))) (q (q (q (q (w 0x162ad803b0e9a 0x2a2204ec519167d 0x171c6e740a78e8e 0x5be2a0803a81eb) (w 0x108c20d817309a1 0x1cbc39580a282eb 0x1941fe40a3876e 0x34220c6c23503be)) (q (w 0x1ef402982290b9a 0x6f641c883b0ffe 0x2e720e8c3ff152d 0x77e2c2844b0c76) (w 0x7ce004854b1525 0xb4a04ac0951745 0x73404a42299662 0x1d342dd8aca812b))) (q (q (w 0x2561858094846b 0xc8a126c0d116dd 0x97c033425184f6 0x131c20e841b02a6) (w 0x170402c80768543 0xaa62608a7280b3 0x94621182510839 0x266c50e8caf148d)) (q (w 0xaae5298a45140e 0x265c4da831113d5 0xfcc16d42ff928e 0xf9400342db92ea) (w 0x219c3ae87610d9e 0x2a7c00343058ee6 0x16141a5430b88b2 0xd2e19083d48647)))) (q (q (q (w 0x292c50380a50071 0x2a0c46c8a248073 0xd564e089a31472 0x4ca1b9c011025d) (w 0x4c09740118022 0x4be16280768027 0x1da050c0a100ed 0x31c03b40ad815a)) (q (w 0x3160628076818f 0x1da076c0ed00ed 0x46403b4125824a 0x47e08f80768233) (w 0x4ba03bc0cd00ed 0xae428a40cd8586 0x4ce1608574825f 0x1d42161c2b90bad))) (q (q (w 0x5ec12142c58c3e 0x24601480908487 0x31e21aac9b706a9 0x2f404443898e66) (w 0x17e01b805e8113 0x4b2123c655048d 0xbc101412d8e66 0x2c405a843d05d2)) (q (w 0x197c6cc851b030e 0x22fc42c87d90ff2 0x1472017c03d1176 0x1d9c3af420384ce) (w 0x292c6ba8a6884cf 0xf4e53a8a39150e 0x183c30681c706e9 0xf561fc876086eb)))))) (q (q (q (q (q (w 0xf963b582db12ea 0xff61f083310835 0xffe2f285e71aed 0x18cc34581cb19ad) (w 0x215c44b878e8397 0x18cc225868b0532 0x10362a385ac8533 0x103e0cc83330841)) (q (w 0x1594240893307fd 0x238436285c70ebe 0x1a0442a8a110fce 0x283c5cf851b0cf2) (w 0x163c3b78a050896 0x28245038029142e 0x16d21ffca0d0076 0x281c5068bbb0b1e))) (q (q (w 0xf94090813c8843 0x17ec2828a028243 0x21ac1bc81211416 0x2c643a58a11166e) (w 0x146c33c867b10be 0x1d9c503844b173e 0x10345054121932a 0x285c2a781210b0a)) (q (w 0x28141ff8a130842 0x28245038a0d141e 0x283c694854b0076 0x57c5c841218a82) (w 0x2fdc2fd413d846a 0x8d632086ec82bf 0x1da1ffcc351a4d 0x2fc11e440d857a)))) (q (q (q (w 0x109e09085ac8843 0x10e66db81770025 0x5de21c817706e5 0x1d8a21cc0090bb5) (w 0x1a044d0443d87f2 0xdf41888447934a 0x272418889aa88d3 0x15045ba431188d2)) (q (w 0x350c18182b91b8e 0x176c18d89e516b6 0xb244e489ab064e 0xeb45c444698622) (w 0xc6c4f2830308d2 0x1be419385db0f0a 0x26ac4e48321145a 0x338c2a8809e88d3))) (q (q (w 0x13ac06e81d9029e 0xae403283ad055e 0x6c4168409f8f0a 0x37615c81dd1b8e) (w 0x14a429586070991 0x13ac136840b09fa 0x27c06e87b10812 0x11a401983df01bb)) (q (w 0x28b42ed82b90f0a 0xc6c190832713ca 0x1be433c89c91356 0xce18882c90606) (w 0x3c3c282b901b9 0x276a06ec3dd07be 0x150413641b183ea 0x3746a18dc703b3))))) (q (q (q (q (w 0xb2418181b10cf2 0x176c37c831b0622 0xcc1be8447064e 0xeb402a809e83bb) (w 0x19e406e81dd00ca 0xc9c2ed83030df2 0x111c1be831b0362 0x38ec18882c90066)) (q (w 0xcc1be84470642 0x28ec3408a368067 0x29343408a4880ab 0x10e42a7803280cb) (w 0x299c3408a6a8067 0x37639182c8813f 0x77653a86811501 0xdc15181f58e3e))) (q (q (w 0xfe43ae42af8e66 0xb463ba8b510593 0x1e14432821b0a01 0x7d415189430623) (w 0x7d639980090bb6 0xe22193c1bf04d9 0xcc0218e9f005e 0x1dbc59981af06fa)) (q (w 0x171c2e585c90546 0xcbc14885f3011a 0x64421081b10572 0x194223809f1312) (w 0x250c2a0854f0a8e 0x7d471d81dd11d2 0x1ccc157829d08d6 0xbe0ee873301ba)))) (q (q (q (w 0x1dbc722821b0615 0x1966e1873a8067 0x10e2046c32d1abd 0x152017c733005e) (w 0x242ed802f0a96 0x26c3b040558e66 0x27e05687a88137 0x27c2056c651035d)) (q (w 0x1a1c60a40dd8e46 0x41e35b81068363 0x15a0a4c14902ed 0x255c06341dd8b1e) (w 0xfe404d41f58c6e 0x1d7c1f684588547 0xae412a42af8eba 0xc2e0df8cf884ab))) (q (q (w 0x9461d8825105c9 0x97415a8ce91c71 0xccc0cc840f083a 0xde412a419987c2) (w 0xe262fe8a4286fb 0xdf20e8cbe703a1 0x29c54b437d8162 0x2a543578a8e875b)) (q (w 0xf846bf43f9950e 0x102e2a08a4e8813 0x29b42c48a791be6 0x2a0c01b854714be) (w 0x152c5458a97147a 0x28ea207c3f90d7a 0xf4a210ca390d5e 0x2921e9c5470a82)))))))) (q (q (q (q (q (q (q (w 0x151c4a98d750a82 0xfe41e986af14ee 0xf4e2a5840f0842 0x297c53681df0815) (w 0x103e51e89c514f2 0x1cdc2e585df117d 0xf7c0a744398b12 0x53e15c817104a2)) (q (w 0x29d453b86af14f1 0x287c2d18a4482e3 0x297451989bb14b2 0xf7e71c845884a3) (w 0x231c21b825f02e9 0x151c0b785be82eb 0x104c2b244478ece 0x11ee2108a3c88d3))) (q (q (w 0x120e0ab86af10f9 0x29b423ec58508f9 0x2c9c32f848314be 0x11ec0b88afd10fe) (w 0x2960528a4a892b 0xd0c10981bf092a 0x11c3288541088e 0x171c2a3816f0c3a)) (q (w 0xa141f18767055e 0x99c5e9845904f6 0x84e1e986ad075a 0x84a223c6af1c6d) (w 0x1abc51242138a96 0x84a24aca29144e 0x11641f184950a9e 0xf4c356826717a6)))) (q (q (q (w 0x15540ba4213875a 0xd0c24c8dd90272 0x1d9c2a3816f0122 0x84e35e82128123) (w 0x11642a083e30bd9 0x1d9c2a3854f055e 0xeb613383c117a6 0x1d9c1d681af0415)) (q (w 0xcee19f833a875b 0xf4e5a68ba914f1 0xdc52f85891052 0x1ab410983ad152a) (w 0x1af454b854714da 0xd0c20744999516 0x16240f986f9028e 0x1ab410983ad152a))) (q (q (w 0xdc52f854714da 0x51e68b86bd152e 0x1bc44987230d85 0x25240a385c90b9a) (w 0x9bc01b8a5f1302 0x27ec1868499080a 0x345c2a38a6d0322 0x1af454b833b1452)) (q (w 0x2e9c51441478426 0x151c536833b03e7 0xf4c435426f9a2e 0xf043b285c704de) (w 0x151c5368589028e 0xeb454a803714be 0x1af454b86ad1516 0x14d45ad41478426))))) (q (q (q (q (w 0x11f2137c8df07d6 0x9bc37988bb10b2 0x16242a0854b149e 0xeb454a803714be) (w 0x151c536833b0d5a 0x84c0a386bd152e 0x15046a08a4e828f 0x297c68b85590242)) (q (w 0x171c234426f806e 0x1f9c3cc8765049e 0x23041e083cb079a 0x2ec1148065116a) (w 0x9e41c881911746 0x27ec184826f1452 0x345c4c089071292 0x297c2a38a6d0b12))) (q (q (w 0xeb454a89e1006e 0x1af454b81470d5a 0x102a05dc2131516 0x2ec2048a291976) (w 0xeb454a814713c2 0x345c54b854714da 0x2ee35e82130d5a 0x254c0528d7502e1)) (q (w 0x1abc52d41478a8e 0x9be4a98c7d0b12 0x152c49f815f08f5 0x254c2a789a30a82) (w 0x29c01b854704de 0x2ec33e86af0d7a 0x13940b8415f892a 0x2ec2aa814682e3)))) (q (q (q (w 0x51c2ae8420828f 0x57e0af8a80828f 0x29744358b4d02e1 0x151c4a980370d5e) (w 0x5c605d86bd014e 0x2cf405f85410149 0x396c32e89f90612 0x1ab42ac833b0812)) (q (w 0xdc2a3826f0426 0x29635e80bb014e 0x12542fd854b1475 0x9bc0b88953014a) (w 0x1af405380370a8e 0x153c05d86af134a 0x51e0a380ba814b 0x51c4d180ab0649))) (q (q (w 0x27dc26588bb101e 0x1024090865d02c2 0x2940af85590676 0x84c356873304de) (w 0x1af40538547006e 0xf8c22c40a58176 0x120a055c26717a6 0x20bc525865f0aa6)) (q (w 0x171c09085ef1a2a 0x268c13383c117a6 0x2941fc80ab092a 0x29c2a386ad12a6) (w 0xabc32e86bd0176 0x1ab405283f90ece 0x51e35e80bb014e 0x152c417865f02ad)))))) (q (q (q (q (q (w 0x51c1a189c11c26 0x254c4d180ab092a 0x2f4c2e387310a8e 0x1d9c35682670782) (w 0x29c052821307f2 0x2ae2a786bd0176 0x2ac22c8e39088d 0x2941fc876717a6)) (q (w 0x2ec35e86ad014e 0x29e05f8d70814b 0x21ac45d8737056d 0xdb2055cb1910b2) (w 0x67205dc5470a96 0x106c21181730822 0x51e3bf833f0762 0x48205dc0bb167d))) (q (q (w 0xf9c00740a98152 0x128a0afc36f07d2 0x586338867509c6 0x40a0b8c2570ce5) (w 0x3662081c1910642 0xec5328d9b06fa 0x2c645a68cbb13ce 0x5ce0148a9d14aa)) (q (w 0x1edc01282730529 0x13c43e887d5158e 0x17cc04c80df09a6 0x4140c384731986) (w 0x20fc435818b0206 0xf43eb87f71052 0x1102012c3210322 0x26413981c309aa)))) (q (q (q (w 0x8146148e13093e 0x62c081810502c6 0x1ff43cc88990396 0x21045bb8b190fbe) (w 0x373c661883f108a 0x190427b8a7f012e 0x262c4898955152e 0x64452a8a43007a)) (q (w 0x26b4517832114e6 0x25c0b980248133 0x2bb41778a7f16d6 0x2640148a9d0552) (w 0x262c4898955145e 0x29cc52189ad1396 0x2662a08a550a8e 0x2a241368ad70615))) (q (q (w 0x272c28d885b14fe 0x15042a382a914aa 0x48206fc099066a 0x21640b288bb1802) (w 0x2fc080852301b6 0x279a080c3350636 0x215c3eb810101be 0x272c52189ad007a)) (q (w 0xaa454e809914aa 0x150404b85410a8e 0x2c6c66140998d3e 0x13dc53f80970f9a) (w 0x5bc54b83db0c82 0x150452a80990052 0x151c53989cb135a 0x22ea04cc54f1486))))) (q (q (q (q (w 0x152c04c40df8b5e 0x37e06f84e48133 0x2a72080c6190289 0x1d220b1c3650e76) (w 0x1734191417391c6 0x13bc2e485f08317 0xb7c6d58cb4833b 0x366c52d41cb8572)) (q (w 0x2d341c3871f1496 0x9be0be8c00840b 0x2742a0803b0409 0x9ba102c0370076) (w 0x8145a687330a8e 0x2464642058a82 0x8145a683870e76 0x24530426f806e))) (q (q (w 0x1d7c1f182c884e7 0x25344858aac84f3 0x1dd436281948553 0x24c02a826f0593) (w 0x1b3c007426f969a 0x219c3bc82790a2e 0x34c454942798ef2 0x2d3413782050126)) (q (w 0x81433540938012 0x36dc29d40938126 0xec1ed8388840b 0x29cc6298a9d0052) (w 0x9be4d68a55059a 0x279c1a186f514fd 0x1e7c45d430b8132 0xa4185837902c6)))) (q (q (q (w 0x2a2401d83db0bfa 0x279c52a8a730572 0x290c34f854f135a 0x9bc0e9886c82c7) (w 0xf3a0e9c54f1486 0x2954539803b07b6 0x74c0b1886d10b2 0x8740d5818c82c7)) (q (w 0xac43238035041a 0x2a5a01ac3470f0a 0x26453f80351aea 0x295454e8a4314e6) (w 0xa0c6c04702c6 0x3e43dd856b0f86 0x71c16a81a701f6 0x1d2c4f38379017e))) (q (q (w 0x1a2434584770272 0x2cdc50c8beb0cf2 0x117422f87e71086 0x21640008b9f08e2) (w 0x2a2442a885b10be 0x1f3427b8655121a 0xf6c54b80bb0ae6 0x1dfc53f809714ca)) (q (w 0x26b40c6816f0052 0x26448989551316 0x58c5218a5514e6 0x151c04e854b0a9e) (w 0x25e6d085f28007 0x5da04cc77d01ad 0x1c7c0f2409d98e6 0x134036804b009e))))))) (q (q (q (q (q (q (w 0x166205dc06900d6 0xec425a40d78572 0xb0431040f98572 0x47e08f806681f7) (w 0xb445a886cb0545 0x2f7c04341638eea 0x15044b5844b0b0a 0x130c2a589670c46)) (q (w 0x2ec217854712e6 0x13c0f28009130a 0x1ac026806d0096 0x1ebc020404b80d2) (w 0x324a00dc04b0036 0x21744fa40418b3a 0xa4530404d93fe 0x125c033404f94be))) (q (q (w 0x8ec11981250236 0x180431b871680d3 0xfbc1b88c47024a 0x1b638f895480d7) (w 0x2f32043c0091299 0x360a05dc93d0a96 0x2ea08dc8eb0476 0x187c27288bb1082)) (q (w 0x24e44a8893d1292 0xdc3b385470ede 0x2532036c06d1282 0x1d7a036c06d0e36) (w 0x2ee362896d0bba 0x762092c12308b1 0x24d20c6c54f065e 0xac018854119ce)))) (q (q (q (w 0x1614238402b810e 0x150449884f7126a 0xc46ad87e11292 0x24e403687231252) (w 0x25542a3893d006e 0xaa018c0870e3e 0x161449887cd1636 0x24e42a089350a96)) (q (w 0x25542a3893d006e 0x248431280870e3e 0xae4a289410062 0x110a018c29f001d) (w 0x110c258842304be 0x86c018406d8762 0x1db408040318eee 0x1cc2043c0370762))) (q (q (w 0x77c4f641019046 0x27c44fa89f31362 0x25d416d843c834f 0x18a451d41d38d8a) (w 0x2efa0ecce6d1502 0x12c563420d8096 0x14e025805284df 0x1be015804b00dd)) (q (w 0xa7e015804b0f6d 0xa8e025802b0f79 0xac6015804b0f81 0xb46015804b1555) (w 0x1e4a16ac02b1589 0xac3cd42db8056 0xc8e0158c888617 0x7a0b6c02b02d9))))) (q (q (q (q (w 0x2e6200fc02b0096 0x2da1b2c02b0096 0x85a05bc04b0056 0x2e210bc04b0056) (w 0x2b4205cc04b0056 0x1eca1b6c02b0096 0x12c55c43718096 0x12c279437d8056)) (q (w 0x12c6b243898056 0x12c31843918056 0x12c10a43ad8056 0x20e0158082842b) (w 0xdd21e5c04b07a1 0x104a1bac04b0056 0x6f21e6c04b0056 0x41a0dec02b0096))) (q (q (w 0x92083c02b0096 0xaa2012c04b0056 0xb54106402b8096 0x3a43048df08097) (w 0x2a645ee8a7a8553 0x1e603c8a8c879f 0x1e21e8c0550e6d 0xcac0f84079814a)) (q (w 0xf4e6158ca70602 0x1e42075c3f101d5 0x722016c4f7005a 0xae404641c98682) (w 0x75e0eb8b7a811b 0x51c5a1825f118d 0xd0644d85fa84bf 0xf6e04086cb0bb1)))) (q (q (q (w 0x97a1f1c4f70ac5 0x1e4212fc77f0aaa 0x5c46a743e99136 0x3340768ce282e3) (w 0x51c108814e87f3 0xa419780f90efe 0x89411183cc81f3 0x40c1038104828f)) (q (w 0x2b2a082c1910642 0xad2073cb9101ce 0x107c72389750662 0xf84723414f883a) (w 0x1a740a9814f040f 0x1db43a6874b1596 0x49c20b8ab4829f 0x131c5428ad50d4e))) (q (q (w 0x81c70d876d0542 0x1db43a5874d029e 0x14d4143800a824f 0xf843d1826708b2) (w 0x5fc0bd884a8017 0x1d7c27388611c42 0x375c52f414f87d6 0x2e8c50f417f94b2)) (q (w 0x216445d817f0692 0x81e38f800282ff 0x327452e8a5b0a0a 0x216c56b834914be) (w 0x2fc2a58a33183e 0x207404c421194b2 0x32742fd8a5d14ae 0xc5c0bf8a63009e)))))) (q (q (q (q (q (w 0x2cdc4358211143e 0x216c42f8b1915ae 0x1c942a58a33183e 0xa04cc0bf14b2) (w 0x151c52b417f8c6a 0x14642a384628423 0x5fa133ca590e66 0x275c1338a5f1666)) (q (w 0x287a133c6490132 0xde44f882170866 0xbb4423826f0272 0x117c33c86890d16) (w 0x2c340df80b1017a 0x112c57e8c1f16fa 0x2164420854b1466 0x4841a188f506d2))) (q (q (w 0x187c04c89d700ba 0x99c531804f14b2 0x2f9c51942178e4a 0x298c392804f0a96) (w 0x296c10b886d04ce 0x29641af8a1e842f 0xa8418280908543 0x1c940278767176a)) (q (w 0x171c1338a630052 0x275c2a58a33042e 0x84452d82070132 0x2642a7899c8133) (w 0x2642a08a448133 0x8463b382068133 0x150404c854702f9 0x99e5d0899c842f)))) (q (q (q (w 0x13dc2cb83710dcd 0x295c25682250446 0x225c2a3865715f2 0x19ec43b8b77110e) (w 0x29741098a33193a 0x243430e864b0242 0xd1c3bf8dbb0b36 0x7dc52c88f507f6)) (q (w 0x150452280990b06 0x85c0148725009e 0x153c59b826683ef 0x19e41bc8b0d1102) (w 0x2e444eb87490e9a 0x2642c1881914ba 0x2914225804f143e 0x85c3928a590a82))) (q (q (w 0x85c52d821103ee 0x13e2a38a570c92 0x1b45c881530289 0xa43bf833f0762) (w 0x29643128a5a80db 0xe5204cc04f1376 0xcd40b283d9013a 0x4ce0a58132813b)) (q (w 0x5fc3b781af01b9 0xcc0bf415394b6 0x2d645a6802483ef 0x1504522817d0896) (w 0x484334854f133a 0x54c3228a3303ee 0x13c4dd88f5143e 0x298c04c854714ae))))) (q (q (q (q (w 0x5fc1888a590052 0x54e188817e804b 0x7340138541122d 0xfac10c4027862a) (w 0x1b143af80270242 0x5fc3b7854714ae 0x287c52c802914c6 0x26ec01289d702a6)) (q (w 0xa740384027809e 0x275c0a98a1f004e 0x29640148a63004a 0x9604c804f1376) (w 0x26740fc81fb030d 0x197c2ae86dd1ba6 0x28cc1b487d9181a 0x2dc45d88bd117e))) (q (q (w 0x29140be893f09fe 0x13c4dd88f50a82 0x151c399809914ae 0x297452f8a590d0e) (w 0x1ce2013c025014a 0x6b409041539626 0x26740a983790702 0x9c343854714ae)) (q (w 0x297c02289d70536 0x13c4dd8a59004a 0x46a0d6ca1f0aaa 0xba406781f50c06) (w 0x303446186ad004e 0x2d940df8099117a 0x275c1a2873314b6 0x13c4dd8a1f008a)))) (q (q (q (w 0x6b449f88bb06d2 0x9452f8a590d0e 0x372067c54714ae 0x275c52d80cf0572) (w 0x287c0128a5f008a 0x33e02789bb14b2 0xb944f882bb0151 0x2d940df80cf0f62)) (q (w 0x1144eb834514b6 0xda402789bb143e 0x24fc46087991176 0x297c52c8687035a) (w 0x2a62a38a57004a 0xe4c137827502d9 0x2e9c0a98d491a46 0x2a44ce40cf8642))) (q (q (w 0x230c37684f5019e 0x2304606865f0f32 0x5f449f88bd117e 0x26452b88f5035a) (w 0x296434385470e66 0x13c4dd8a1f0536 0x5fc282802514be 0x1b40434027804e)) (q (w 0x1b62a3813904be 0xb4c183800b13e1 0x349c4408b37039a 0x1b44eb89bb14ba) (w 0x13c0bf802714c6 0x2a652c802514be 0x33e3a58ad50289 0x151c05480dd86f2))))))))) (q (q (q (q (q (q (q (q (w 0x9c5318767004a 0xcd410c40a982fe 0xde43a5874d02ea 0x15544ce831b05a6) (w 0x349c4408b370152 0x151c3b38a5f14ba 0x298c03689d7039a 0x29640bf8025004e)) (q (w 0x5fc282804f1376 0x1c8c34189f080db 0x9c531876714b6 0x243c0d740a982fe) (w 0x22c4eb87670432 0x1b450f817f014a 0x297c52c804f1376 0x298c0548a5d004a))) (q (q (w 0x15744ce411b804e 0x9440a283791222 0x228430c87990236 0x19ec04586e513ae) (w 0xa6c0548a5d014a 0x298c3b3806d143e 0x2640128a5f004e 0x26ec0bf854714ae)) (q (w 0x9cc012ca59009e 0x1b940de844e804f 0x1abc62a86591886 0x1b63e982b0809f) (w 0x41204cc4671705 0x1b601e813f00da 0x2a65ff80eb0ec1 0xfac08b814916b5)))) (q (q (q (w 0xde41c082550242 0x4e60a581768237 0x294c15b827710d9 0x151c2a7854102fa) (w 0x2e7c5294149806e 0x141437c854102fa 0xdc53e8a870292 0x10aa0a4ca410a8e)) (q (w 0x1dbc10d875f01d6 0x115a0a9c149150e 0x1b2c366845912c2 0x5260a4876f02a6) (w 0x522081c03d0205 0xe6c33a41498a96 0xef466286cf04ae 0xba40aa87351b06))) (q (q (w 0x1c4415c80370f62 0x5b60d581f082a7 0x19dc33884bd0b89 0x23c0b68d430eb2) (w 0x38f20bac4af0e22 0xe645ad81f102ee 0xba40a9815507d6 0xae425781750f62)) (q (w 0x5242004153806e 0x3a0c66887a88293 0x2dec3d881550b9e 0x12a0bac2b90672) (w 0x123424382270446 0x141d0809c8097 0x2762c2835e800b 0x26444e989d513b6))))) (q (q (q (q (w 0x315a0bfc9d913c2 0x17ec43688590f9a 0x18aa0d5c1150b0a 0xf0c65781490052) (w 0x299a0d5c1ab061a 0xec012858f1582 0xe2a0d6ca350a32 0x28d428c8a67021a)) (q (w 0x14c1ac41bd8b1e 0x22434886931086 0xf41908b9f10b6 0x26f42a7899f06ae) (w 0x146408688f91666 0x28d45338a6d0c46 0x944c481bd040e 0x288428c803b14d2))) (q (q (w 0x146411e802480a7 0x27642a78add0076 0x14e28c8a2100a6 0x267c51a80350489) (w 0x6b45364035808e 0x59427389788113 0x1dcc19a813b01f6 0xd404440fb8ab2)) (q (w 0x2ec34f403580a6 0x2e7c0df802f031a 0xec534898917d6 0xd24533810d0086) (w 0x276428c8a350f0a 0x29b2017c053006a 0x92017c02f037a 0x153c28c802f0076)))) (q (q (q (w 0x2e8c4f5402f8a96 0x1f344fa4035939a 0x1c7c281404393da 0xe543f38bf480a7) (w 0x2e8c6ac88ab10aa 0x172c08983f70b4a 0xde434f803b004a 0x165439985190e76)) (q (w 0x2262a7802f0006 0x146401d854f00a5 0x22445d88590006 0x274c05f899880a7) (w 0x172c2a585e28113 0x14642ca803b004a 0x2da205dc02f0006 0xc9c4ee41138c76))) (q (q (w 0x112c089854f17d6 0x191453a89c11472 0x15fc19a83490c3a 0x2e9a0b2c71f0a32) (w 0x153c2a589a30522 0x289419782b90e66 0x296c2e5859502ca 0x146434f80bb0076)) (q (w 0x14c01780030e3e 0x1dbc0a7813a80a7 0x216445d893e8177 0xbc2ca85190a22) (w 0x11620a7c053006e 0x155c38e86510a66 0x183c51b41658a96 0x30340df861d0f22)))))) (q (q (q (q (q (w 0xcbc42381af06d2 0x22b405888bb117a 0x2ac23e851d07a2 0x1ccc052814f02ca) (w 0x9401785950a32 0x1542a5854f006e 0x19fa0b2c0530d06 0x14c0b288610436)) (q (w 0x28e459784a082cb 0x91c63f83e3146e 0x46c5ba81d9037e 0x11f41b48c0d0cbe) (w 0x22f445f83bf115a 0x2940a780ab1176 0x3c714805507a2 0xbe4077853503da))) (q (q (w 0x165428c873305f6 0x153c01b8025005e 0x14c3b9876f0a96 0x2ba055c1650e5a) (w 0x147430d80b1188a 0x216432f87ad0a22 0x38ac45d88bf05ee 0xfac1f883f31726)) (q (w 0x165428c87330156 0x1cac20c8637005e 0x1dcc2a7854b008e 0x14c0b2872d0ede) (w 0xb8c42c85108157 0x146415c82c10252 0x1e6439483a88253 0x53c2b7885f0d0e)))) (q (q (q (w 0xbc2ca85190a22 0x53c0bf89d0829f 0x14c01b80250a32 0x288c6ba8a1a829f) (w 0x14bc078417f9452 0x46c09684af02a6 0x53c13681bf02fe 0x1cb409480ab136e)) (q (w 0x152c0b2876f0ee6 0xbc2ca85190e66 0x2ae2a78053006e 0xb72094c1f31a2d) (w 0x116404d412d8156 0x144204dcb510436 0xd20a7c5190a9e 0x216445d8ba303fe))) (q (q (w 0x1654055854b029e 0x69a01ac12d005e 0xd2402a827d0e46 0x152c01a854f0a0a) (w 0xd60558053006e 0x35d4096c54b13d9 0xbc39189f513f6 0xd401786a90156)) (q (w 0x1f643cc806c806b 0x22ec46083c70b92 0xc7c0c88caf17f2 0x26c44c989ed05e6) (w 0xbc2ca873313d6 0x4840298037004a 0x28920a7c0ab05fe 0x77c51c4153995e))))) (q (q (q (q (w 0x69c3918a751382 0xdc012802f00aa 0xd40298b330156 0x1c8c0a989a282cb) (w 0xa043858679029e 0x11643af83c104f6 0x2384362896d05fe 0x153c09081650a0a)) (q (w 0xdc012802f0066 0xd4599876f0156 0x1482012c54b00a6 0x45200ec021003a) (w 0xce51b89ed1aea 0xcc6ba8c570099 0xbc2ca87330a96 0x2ac012820b0156))) (q (q (w 0xc5f780258a8e 0xce09789d4805f 0x138433983610e95 0x3c365869515ca) (w 0x381a01ac3ef07da 0x136c572404d9c12 0x13e22d804e80a7 0x27b45cf85050745)) (q (w 0x36ec4fa864b0d3e 0x27fc01489f7068e 0x942a3803b0b02 0x169c02140ab93de) (w 0x153c4c9864b13da 0xa44fd854713e6 0x3a92021c02513fe 0x1d9c4368bb510b2)))) (q (q (q (w 0x153c4c9869f0bf6 0x27fc01489fb13e6 0x160405589eb0086 0x27bc01d80250a8e) (w 0x27aa055c541025a 0x1944116834b00f6 0x26c42a7899313da 0x16044f989f70156)) (q (w 0xa44fd803b0a8e 0x27d44f7802513fe 0x240a055c5410a96 0x1bc0e0404d809a) (w 0x2a2401b8a5a80df 0x4b601b8026822b 0x53e6b38ae501d5 0x1ce20a9c13906dd))) (q (q (w 0x47a0b2c60f059e 0x1a400784930892 0xc02034c2390466 0x39cc0b0411f9b6e) (w 0x57c09c837682c3 0x301c0fe41398582 0xdca0afc32d16be 0x8e422c417f8296)) (q (w 0xc20c6c91511be 0x2d1a018c77716c6 0x1ddc01884590d9a 0x137c10282628063) (w 0x180c300866d09c2 0x6b627a8d1a834f 0x1b143b480350ebd 0x1363b4804c806b))))))) (q (q (q (q (q (q (w 0xb0c08b817705f5 0x6be15d832d07d6 0x13e203ac60300e9 0x301467141bd84de) (w 0x2a6a0e0c2b905fa 0x48450a41d98006 0xa43b3805e83bf 0x163bf800480bf)) (q (w 0x524014855d091d 0x29a42c28d6f1346 0x27742e580250a8e 0x7ce2a38a69144a) (w 0x2764535808b1379 0x22e5368a2114ce 0x1402e871f03e5 0xc5f78003004e))) (q (q (w 0x28c42fd831883e7 0x292c586854b1bfa 0xe7c50e82c107d6 0xec0be8a490d0e) (w 0x2ebc0a48025148e 0x22ec45f83690cbe 0x1a1c01d817d0e6e 0x5240128a49149e)) (q (w 0x2ec0f341f58a8e 0x79e0a4802503ea 0x5ce3b3817300bd 0x79c2a3800103e6) (w 0x18041fc40018076 0x16e20f9c2c703cf 0x17401d8173040e 0x153c0148547000a)))) (q (q (q (w 0x5143318d54800b 0x143a08437019e 0x151c014803b0582 0x1602e800d10f6) (w 0xd9c1808da90ce5 0x2ba406c80af06c6 0x3b43a586670756 0xb1c30081f30e5a)) (q (w 0x151c2a7803b0582 0x174006887b0002 0x17c3dc8002801b 0x42a3854f00ba) (w 0x174002800c80bb 0xbc0a440058a96 0x2752017c005001b 0x945d1873b0236))) (q (q (w 0x26e40228a4880bb 0xd72022c025143a 0x1144ea80330236 0x293c02e88c10f32) (w 0xfac0be8a1d0176 0xec000854701f6 0xbc0028149004a 0x143416380ec8003)) (q (w 0x2002c5090582 0x52c22940018a82 0x1c84055402f80c2 0x11600180010067) (w 0x1e1f783ed000d 0x128c21684bb0a59 0x17e2a18d0080bb 0x1a05dc0330005))))) (q (q (q (q (w 0x1c8c05540078d9e 0x288207dc00101b3 0x1d8208dca1d0b0a 0x1d9c15780070a62) (w 0x22a40554007808a 0x940a2c001008b 0x1e2a080070292 0x29d454184ff0d75)) (q (w 0xa405280fb14d2 0x940a48547000e 0x1c00080ab1c6a 0x40a000c541028a) (w 0xcbc0e0899b01b6 0x1c8c4ea80ab0a9e 0x22ec3ec880f1922 0x28c4524891716b2))) (q (q (w 0x291c4dc803b1496 0x40908541143a 0xa40a480250a8e 0x372c0c3806c800f) (w 0x153c4cd8321007a 0x210432f87990e46 0x22ec45f88c10fb2 0x28c448b862f16b2)) (q (w 0x287452389b90076 0x942a380010242 0xa6c6918d0e80db 0x268c07a8bd281f7) (w 0x184c2a781490d5a 0x20b45a68c0d0362 0x76453a80fb1052 0x4843928e2d0066)))) (q (q (q (w 0x29a451289b70002 0x151c0038a831382 0xf411740339472 0x268c1aa83210322) (w 0x2894003854f065e 0x28e44e0854714d2 0xce3fc87d90066 0x4415880f098a)) (q (w 0xdec6598d0e807b 0x29a451280010242 0x79207ac5471382 0x55c0a181150b92) (w 0xf1c1e48dcd0966 0x133c488813f046a 0x22641908e130322 0x153c01989a310da))) (q (q (w 0xa6c01e80f513ba 0x27045418a3909ee 0x40908a2514d2 0x402019c0070a8e) (w 0x4124403d8ece 0x2a4400140f58a8e 0x151c2a7899e81f7 0xce40b580aa8203)) (q (w 0x1c8c02141038a8e 0x1d2453585830d06 0x29b43b386790cf6 0x10e2a08a470052) (w 0x29432c804b18a9 0x21dc5c8888714d6 0x2b7405a80bd0b06 0x10c6b88b9f161a)))))) (q (q (q (q (q (w 0x28d40868a690c3a 0x152c5368a470e62 0x23e401485410ece 0xdc0138a6701e6) (w 0x291a021c0010242 0x524012804b8a82 0x151c51080430a8e 0x151c07d81030202)) (q (w 0x16e02d81488087 0x940a480290079 0x15042a38043148e 0x1a01ec54701f6) (w 0x5240128a470aa6 0x3ee2a380430052 0xf4197854708a9 0x1a0c052808a8207))) (q (q (w 0x29a438f81d90ece 0xd342a380fb0e4a 0x10c08080f30206 0x3ec536805b007a) (w 0x40c4ec8043137a 0x2aa201ec5471442 0x10e2fa85f30b0a 0x40908d730555)) (q (w 0x16e0a480250a8e 0x22e32c81470cad 0x2fba070c0e10639 0x9c00185cb0bc6) (w 0x2fba079c03d0076 0xf400180f30b0a 0x5f2079c03b004e 0x133a07dc583110a)))) (q (q (q (w 0x293c55488bf0cbe 0x945c98a1d1336 0x3ec34187670292 0x153c01e854701e6) (w 0x152c00085410076 0x2fe42e5800281f7 0x1b41c081911666 0x945258a1d1336)) (q (w 0x3ec014814902fa 0x153c01e85470a96 0x4842a0803b004e 0x945bf406d8002) (w 0x11202dc14900b6 0xca022c54100da 0x6ac01e40fb8e46 0x11405580010242))) (q (q (w 0x9c03680ab0c0a 0x7fc2a785410076 0x1162a5806d0156 0x8442a580290159) (w 0x2aa019c54b0066 0xce2a5803301f6 0x152c4db85410071 0x5240008025008a)) (q (w 0x1e2a580070066 0xa459985410019 0x1504079400d800e 0x190c435833c8067) (w 0x52437c817d004a 0xe6013803d0a8e 0x2924527867b0059 0x29e2036ca31149a))))) (q (q (q (q (w 0x21a2016cb9f005a 0x23b451d8ba706ca 0x28f2016c02d1332 0x122c1b640ad88ea) (w 0x34243758a770222 0x743e685670aca 0x21bc42c87ed181a 0x13dc5f3886d10d6)) (q (w 0x4a4028847c803b 0x123c01680ad003a 0x12a401380010242 0x1b430c80a300ce) (w 0xe43b38bb50c3a 0x294003803302de 0xf4022854b001a 0x227c32f8042803b))) (q (q (w 0x293c33c86e30322 0x16143a485a91336 0x2942a3801d0b06 0x1d9c5da861d004e) (w 0x1140b7803d0072 0x1c2a5800d0066 0x28a433d8b9e803b 0x287408d8a271446)) (q (w 0xb60138a251436 0x78c3c883411341 0x2c9c218808a8073 0x183c43b887f110e) (w 0x26644768a3b146e 0x2f41be40398072 0x21bc42c8c0d0a3a 0x268447e85fb10da)))) (q (q (q (w 0xe601c80ad16ba 0xe451e8b5d14f1 0x9042548175037e 0xa2405180670c3a) (w 0x18645da80cf1cd6 0x5243b38bd31b72 0x2940008121004a 0x17342e485c70066)) (q (w 0x151c2a5802d003a 0x114006816f004e 0xfa2003c03d000e 0x293c26786230cf6) (w 0x16a4526899b1492 0x2940038a4b1462 0x340b7803d005a 0x1e2a380450a96))) (q (q (w 0x19ec1c481690115 0x29344788a4f0c46 0x60c2c58a4b1462 0x17242e680070b0a) (w 0x4090802d003a 0x2942a5803d0a8e 0x114006816f004e 0x2a2003c54f0a82)) (q (w 0x1dbc6c88bf90b8e 0x153c4cd819100b6 0x1c94525871f03b2 0x1c01d817d0002) (w 0x9450e803d0a8e 0x362a080290292 0x762a585411461 0x5240be86871ad5)))))))) (q (q (q (q (q (w 0x6d2016c03d0a8e 0xb401cc0f50d06 0x342a380011492 0x266c0c884f7006e) (w 0x7400382070a9e 0x21ac267402d807a 0x1d9c0a4817d0126 0x4090899b005a)) (q (w 0x81c2a780370a8e 0x287401e801d09ee 0x102c003854113aa 0x1d7200ec325001a) (w 0x1d9c01c402d87be 0x1c2a380010066 0x52428c803b001a 0x3642a5801d004a))) (q (q (w 0xec2a785b8803b 0x152c00680070a8e 0xa003c01d0a82 0x2c055400d85e2) (w 0x152c51880250292 0x2c7200ec0070a82 0x274c044830901ba 0x28d42c280290efe)) (q (w 0x740a4816f004e 0x942a3854f1332 0x14142a585411462 0x151c2828087000e) (w 0x28c401281490052 0x3400385410a96 0x21ac0e8400d8a96 0x52401487cd1632)))) (q (q (q (w 0x172c0068585004a 0x9c00184910006 0x2fc1848b1c8007 0xde4391860513ba) (w 0x153c00580cf0156 0xa42a385190a0a 0x9c2c280070efe 0xe01281490006)) (q (w 0x29a4005c00b01b1 0x942a380070292 0x151c0018a69040e 0xc2a3804a8007) (w 0x1c0058a4a803b 0xed2005ca4b040e 0xc452740338006 0xcc2828a4d0fba))) (q (q (w 0x2c0a48093112e 0x3400380010242 0x742a089d51496 0x10e2000c16f0006) (w 0x291c01d802716f2 0xe2a3800d149e 0x52403d80f918e9 0x151c00080070006)) (q (w 0x8dc04881488007 0x187428280a5149a 0x76401b80270676 0x1c3928a4f0006) (w 0x151c5238001001a 0xc01880068007 0x2ea001ca4b040e 0x940a4807b01f2))))) (q (q (q (q (w 0x42a380070006 0x2c28280868017 0xc01281490052 0x153c2a380070002) (w 0xc5c65740018a82 0x28ac4d489e31532 0x24001c00114de 0xe5a003c427004e)) (q (w 0xf9c153400b8002 0x5fc1bb400d8472 0x96189801d86de 0x15c411f806102ed) (w 0xe9416b84c88053 0x10ec73889e30a12 0x189445d8c2106d2 0x29ec54289c7079e))) (q (q (w 0x1bdc0048a99151a 0x129c0b188df0276 0xde403f824302f6 0x6cc628801d06ee) (w 0xc0401b81f1002a 0xce00082c107d6 0xcc38b81b703e1 0xce16083eb0602)) (q (w 0xe616083eb1b45 0x5ec46f86f10275 0xe40d9801d06ee 0xc0401b80330d46) (w 0x1ba00ec2c107d6 0x194446827108b6 0x1ce43168191117a 0x28ac5378c8d1352)))) (q (q (q (w 0x2a3453d85db150a 0xdc01387531532 0x2c0048e4f0002 0x1ab4365800f02ba) (w 0xc0c1a982ef11be 0xfac17d83370656 0x42de81630582 0xbc009403388b2)) (q (w 0x15c40198243013e 0xdc180801d03d6 0x54a00ec3eb0582 0x376a014c5710052) (w 0x7401480250376 0x76160803707d6 0x4e4141853511bd 0x7401b808107d6))) (q (q (w 0x27c0a58012804b 0x7bc13f836f06ee 0x7403e80250602 0x761f582c1006e) (w 0xf0450a87750005 0x9c3b288df0eba 0xe00084fb006e 0x77c0b18c8d0e75)) (w 0x401b8b4d0126 0xa63ba81d2804b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,249),(1,5172638443557538071625326430191736),(2,1058463022971281559),(3,623989487689375287315424018494),(4,121),(5,2064508),(6,72846562340409222574235817),(7,13825851550),(8,981886984288174235),(9,981891931754954907),(11,29319808815912930834153497),(12,1139539913106489500),(13,2804229382568962916361),(14,1148556459149582519),(15,30528513202539431115063314),(17,9445881522748665897143),(18,126039925619738921061023797),(19,1785946),(20,1148550411903049911),(21,614054530138126393590352691218),(22,140754603065527),(24,17114734785),(26,1148557009375551675),(27,2089179),(31,446467747331808292903077030002358428696609),(32,1531292599561396301),(35,13423018121),(36,9408915967108852539586),(38,1148557009375371451),(39,1240306482227077372061270944603589167994441666152014461757699307880452),(41,77380661434357071767789744),(42,15704498285),(43,4612194982366664163396),(44,873802793664045225),(46,65894316427841875360628884),(47,117110069223573),(50,37782326356634788933599264),(51,13691617436),(52,8670884048183659610267),(53,9408897926870947217567),(56,37782916828106973918961705),(57,1117009269243183173),(58,1071986469458370723),(59,959373385405841557),(60,1080992561953177711),(65,279803768318286905440125542404),(66,9445881497456609804470),(69,7342504655975492619816148031209476),(70,959370087005331609),(71,11476992165),(74,37782658519626954576404521),(75,871611341558262914637089013792),(76,8670987643621889048771),(77,140754603090107),(78,279804977834519436113750794265),(80,106663500800149),(83,32644834507272615811784729),(87,63475763668198435427893396),(91,20771479618803674398715927390476025860),(92,3726625146794364149781),(97,614074481177551579073395228692),(98,873787398689071253),(99,873797844385079445),(100,873797844385112213),(101,959373384130732181),(102,13020618931),(106,8855513644349353476263),(107,1148524020133961894),(111,37783101291044113534902308),(112,77682892826207030642688150),(113,106663500783767),(114,62266800982128802812723353),(115,9445872505652732403868),(117,140201558532279),(118,106664910143639),(120,1148547112495407279),(123,71939794188723605458084010),(127,1148557009375371445),(130,5679763013003159835739335881334792),(131,1765473183786131486),(132,1148526769718280342),(137,3726656680789191073833),(139,1148521271623344282),(140,873787398823321755),(142,1071985918092099742),(143,58639912838314124087935131),(145,1153061708514123951),(146,1153061708514451639),(147,77078356169958568857403512),(149,9150269673678358126647),(150,2089050),(151,104465887043737),(153,8670820997789681836189),(154,869299193969426585),(158,1153060608600088757),(159,96717644530287048156061721),(160,4612172457220627726356),(167,1148557009375445175),(168,1008910231185637528),(175,626461739957447017302272155812),(176,584378731273512067415091404956),(178,940942028867007175288410284085),(182,95668787273893),(184,71939794188730202729193658),(190,1135030266031145053),(192,115462010036383),(194,7010587002960048496790),(197,12986944727088863125535),(198,9408911463508419764407),(201,981888635099136155),(202,140754603065569),(203,762646023799256852598085869621),(204,633902377990565704770136637593),(205,864779649745649816),(206,12987016787981905911887),(207,13392845164751415476272),(208,1008911880453079192),(209,1008911880453062808),(211,581900432752956727102178549941),(212,1878024136908111907),(214,111225787599531549473382477),(215,77077064627628293817278617),(222,277323052425806766473933455364),(228,6936791018366443921556),(229,6789226077374001725593),(234,113261980008599),(235,824258248953847956),(236,17046683768),(237,72846340749793457857699976),(238,37783101295547712759570500),(239,12483231802),(243,8670992132926254416034),(248,95668787273890),(256,1153060609002479789),(257,27808430049848174638694408),(260,9445602261084432310432),(262,1747438439814627332),(263,8597038522895112151190),(266,14315182367886666858500),(276,4612100382582213353508),(277,777516413555760094552778883098),(283,309519166034514820556311453769),(293,1062978718837366954),(294,959367338091905177),(295,11806208971939237896224),(301,64382568785447388469018783),(305,846779546430947482),(309,9408663734191960432790),(311,1769956437951479812),(316,140203504967873),(330,96718677547956825762406441),(331,9445818463005819003055),(332,279804977834523939713378164781),(335,220457316237342),(337,213860246470686),(339,72846562137745039782396073),(340,77078171589896503385333880),(342,8744752085973725454484),(344,217708537167902),(345,864788446912544936),(350,129206710608035),(351,12581188424408348008516),(353,846777347407585433),(354,13134590743870720876589),(355,129206710657187),(356,140203907703009),(357,1148557009039925429),(360,215509513912350),(362,1751936541212688388),(363,1135030266232520916),(364,136355549347945),(365,1769950939722170372),(367,100617462005913),(378,855784546662342809),(389,1823994135250616324),(391,864791194214801465),(398,140203773485214),(401,279803768318201326599764410372),(434,8376907545761727824966402764660740),(436,3449189),(437,309519166034519324155938824265),(438,279798025736176287515788148740),(441,981874339568910491),(442,65305546098179376534503584655198011396),(449,11363460092572981370921),(450,11363460092572981239833),(456,250089580155162485648684892164),(459,16913465468),(462,1071985918092099754),(470,1032474637598514425730777391132),(471,2924865),(485,14499483151245609754628),(488,208922913775708),(489,519992247228614990721893810326),(490,1153061707440439470),(493,5172611207365295094774907828273320),(497,871543943390390045905498152985),(498,1148557008972816567),(508,873799495061930146),(510,77380661164111953510400169),(511,279806791370683183114479804452),(518,8670929096825860694165),(522,3948071661666938036301),(524,5172608730274814856774245351186568),(532,1878041731241902147),(536,1531274456545337369),(538,15168348338),(543,1148557008972718273),(556,17114587310),(557,13355929156956256428111),(572,1049460773062516886),(575,32644834507276464907649044),(578,17047683192),(594,16644833376),(615,12986944727638283395097),(626,14020088508101866299483),(637,1148550412104114359),(643,3121499),(646,129206912049330),(658,631421359829732681397136998572),(710,1531273906789916740),(713,8707921672959430025378),(719,1153060609002922204),(728,16644964464),(734,869297544702009494),(745,140203907621071),(749,1135043461243666541),(752,136355549610089),(765,106389641527147772022104089),(778,1603340847951945733),(780,9445872508402115453085),(787,1148518522240155807),(795,1728674),(799,130870389374329168664535065),(815,3514721),(818,6973698017312745242760),(821,2081016),(833,140754603040951),(834,4612167960768899620909),(838,2292179711696774792747378056495129),(843,132507057873052),(860,102266259726501),(873,7785372775352185880728),(878,13134644789265474297892),(880,1062978719843868847),(892,138554573144173),(893,139104395993269),(922,1135019818925662394),(938,14093884489946221781051),(960,1531274456545533981),(961,11584848044704527540250),(967,111225344855152483302449200),(968,111225344864161882050404425),(970,1148524020133961878),(972,3547457),(977,1148557008100139191),(993,126940605530679197676290068),(994,1860009738398629923),(996,1932084926770348099),(997,3514715),(998,1531279404817883209),(1001,3252503),(1004,3449113),(1011,3383643),(1013,3416379),(1015,37782879934618828312059972),(1024,7121298996998348071081),(1030,3416373),(1031,3449141),(1035,3383611),(1048,1148557009375559868),(1059,828762948898160788),(1067,229254349103172),(1068,3449173),(1084,139103322218668),(1085,124258908332215),(1092,3416427),(1094,3481963),(1106,932350688801276086),(1121,111225344864161882050142249),(1123,139103053717676),(1124,1148557008301629628),(1129,140202833617079),(1131,130305551278274),(1135,1148548761762881719),(1139,139104127639708),(1147,13134568225872583958569),(1149,139101912703165),(1160,96717644530287597978984473),(1162,1148521271623344298),(1177,8707921659766834151599),(1187,819747501359243321),(1201,1080995317913600191),(1210,1153061708111470767),(1214,2292184664666115886695801392857120),(1360,16644964457),(1383,139101912670389),(1396,140754468577483),(1403,13356005719799457685578),(1410,111225344864159132801376304),(1418,3383679),(1420,3416405),(1422,3394583748519991353364),(1446,3416445),(1452,1711436584052072507),(1455,1139515171880214682),(1458,13134644792563942072356),(1467,3416421),(1478,9445872496305608679618),(1479,995395035397914781),(1480,1153060608600146101),(1482,32644834507272614469509145),(1487,3984960646214394224713),(1489,1711436584052072501),(1490,96718677692073663307112473),(1491,12986944728738600329241),(1494,107599010113662215692558372),(1511,7084410014100092207255),(1526,13134568226422339837993),(1528,106663500832919),(1532,4612122919274463854624),(1539,116558635663509),(1540,16644472884),(1542,3481969),(1546,1711436585125814331),(1557,124258908299445),(1562,1607818056078630948),(1575,1711436585126076507),(1578,13355951675504417628234),(1582,8670825501939333480623),(1586,1661881595122548768),(1590,11363757330148387692569),(1606,9150593986731625611357),(1618,77380587624847382743548010),(1619,1022421581367271574),(1623,309514329630070912962005499929),(1625,96718234970215894344867865),(1628,12987070831177568460873),(1629,4612122914324849532953),(1630,3394583744670693883929),(1636,96717644530287048760139807),(1639,855784546662473897),(1641,8781713157804248031390),(1654,1531274456545533971),(1661,792320012116377257676477235225),(1663,1008921229322182856),(1670,129206710624419),(1682,1896074823731028004),(1686,96718234826099057001693231),(1690,1139515171880214698),(1691,11363464596172608577555),(1703,71939794188730202729169068),(1724,106663500767381),(1725,130307363242181),(1726,846777347407683748),(1730,9408897926320587399322),(1733,37782916823603376439337033),(1740,1531292598890307604),(1755,106663500800151),(1763,94569275646117),(1779,9335124487216131555484),(1788,14020390289414376366172),(1789,11363487116369768685587),(1794,9335137999664885350570),(1805,140204712927422),(1827,2031798),(1831,9150449850652828827709),(1845,131957436268703),(1851,1139540462862434485),(1855,873804443334140073),(1861,846777347407716521),(1876,112162871017627)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2464782 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x26a400185c7174d 0x944358a2b14de 0x393c01b8029191a 0x1da436284fb1532) (w 0xa52001c00113c6 0x834410838307ae 0x17c427682a3053e 0x20a4435880f1972)) (q (w 0x9445d818f0312 0x393c39d8bf9062a 0x9a409789c713c6 0x171c22c875b0552) (w 0xc451587531216 0x1a0c3b48a9905de 0x1cc28d40258002 0xe0439d88bb10b2))) (q (q (w 0x237c2a18a1514a2 0x1da454c8c8d004a 0xdc51f8a6f0d06 0x40188a2b0d8a) (w 0xa60ad8160804b 0xc3c4fe812b1455 0x12ec6a7402f8002 0x2e4456780338ebe)) (q (w 0xd436282010e96 0x381201cc6950ed2 0x14c6f38601171a 0x5641dd825d04ae) (w 0x1a5401a86c5006e 0xe63b4859f0072 0xe41d9803311f5 0x1da434a859f1062)))) (q (q (q (w 0x28aa019c6c5006a 0xd600080090062 0x237c0c6813308b1 0x11643ad8c5c8073) (w 0x1b1401c8e468077 0x282a01cc0010d2e 0x391a01ecc15189e 0x52c05740438002)) (q (w 0x1c44f180c905d6 0x29ec54289c70c4a 0xa9c1458dc70012 0x1b1402183f101da) (w 0x1a6434b8679006a 0x180430187130e22 0x400787010cc6 0x1160008033072e))) (q (q (w 0xf0406280c9000d 0x179c08c8765015e 0x157a025c03717e2 0x14600080cb018a) (w 0x14b42af80090049 0x35ec02880af029a 0x13a4452846501da 0x1bfc02285e50eca)) (q (w 0x180c300804b0cc2 0x1a5c01c87110e26 0xb24019803507f6 0x391a022c0010d8a) (w 0x11600080450d06 0x2a6450a8caf1351 0x24025c00114de 0x14b429f88d680a3))))) (q (q (q (q (w 0x24615800280a7 0x4740218683008a 0xf043b285e70bca 0x4252405b8d8a) (w 0x213c14782a280db 0x1042e48097037a 0x17cc2fb8d8b0316 0xae4201843514a2)) (q (w 0x26a400183810322 0x242c53d8a15150a 0x216432f87990012 0x162445d88bf1182) (w 0x1a5c09b86df007a 0x16c0218683008a 0xd433c803900da 0x401b80270592))) (q (q (w 0xe60008033072e 0x391c164854d0049 0xe600080390012 0x278c1bc81a70051) (w 0x27f40c8809500ca 0x2a6453d89c71352 0x251c24e849314de 0x35e41fa80090002)) (q (w 0x13a424e80ed1b6e 0x684007817d05ae 0x11e40c0854d0a7e 0xf041fd80370c6e) (w 0x432984590eca 0x1cd43698006801f 0x604251854d00c6 0xf0401b83f5114a)))) (q (q (q (w 0x142014c4590eca 0x9c2a682fd0606 0xf601b87650782 0x271c4d483210095) (w 0x11607480090002 0x6e40d98029007a 0x1d4338866f0d72 0x194c00780150c06)) (q (w 0xfec01b80270e06 0xe401982c9006a 0x11643b283c10eba 0x112007c0010d8a) (w 0x135c1ed403d8782 0x18dc125866f0462 0xd41fd86c50e22 0xf429d40458072))) (q (q (w 0xdc01380eb008a 0x1d9401982c9006a 0x33fc384403d8d8a 0x8c433782b30052) (w 0xe743888637011e 0x2f3c45281810212 0xcc164803d07ea 0x1d9401c803507f6)) (q (w 0x3e00786c508b2 0x3c014c8df1c8d 0x3e00086c508b2 0x19cc384825307b5) (w 0x119426f84d90ca6 0xe401a83fb0d8a 0x3ac021403d8002 0x11643b2800f007a)))))) (q (q (q (q (q (w 0xb9c003400f8d8a 0x11e40718d79069e 0xa5c384875b0ca6 0x18042518735096e) (w 0xfc413d89330e26 0xdc1e083ed0dc2 0xd41fd80330592 0x1b1403e8cd3023a)) (q (w 0x400780810072 0x1b42c48396800f 0xdc01382c90066 0x65c50a403d8002) (w 0x22ec407800914f6 0x41fd800b1bf2 0x2fe2022c0011812 0x28544d483810322))) (q (q (w 0x11409780091532 0x1d942e38043007a 0x1c3628033006a 0x416484a50002) (w 0x2439d8a98807b 0x5f42b487cb117e 0x361408580a100ba 0xde438986010902)) (q (w 0x8e407b86710ce6 0x1c3b285c7007a 0x20403e811d19a6 0x1b1401b8027001e) (w 0x401c80330592 0x12042838568800f 0xde4339810b0e76 0x116401d82391b0a)))) (q (q (q (w 0x32340148037004e 0xdc16480331532 0x1b1401c82bb0136 0x171c014400f8002) (w 0x3e00086c5001e 0x8840e281e90f89 0x213c0de82a305aa 0x2d404b85f70b92)) (q (w 0x6445d38445017a 0x62c020851b1b32 0x242c528854d1352 0x22ec42c88b5150a) (w 0x28545ac88bf0cbe 0xa6000846b14de 0x454c8c8d0a7e 0xb9c0bc81928073))) (q (q (w 0x3b420680af05f6 0xdc19582b90a1a 0x26a201dc509057a 0xec4fe8ba50a86) (w 0xe451f87cd14a2 0x22ec46088590f32 0x1b7c0078a1516b2 0x29bc0038035004e)) (q (w 0xcc54c8c8d14f6 0x3e00080370592 0x10c34185430005 0x3422c4039801e) (w 0x1e00386c511be 0xe400180290049 0x3c0218683000e 0x1b7c54c8a7b191a))))) (q (q (q (q (w 0xb2401a8037004e 0xe00480010066 0x2a82003c0010cd6 0x453d400d8002) (w 0x96000864c801f 0x26a2014c0011509 0x44f140338002 0xe60008a50806b)) (q (w 0x28fa01dc0010abd 0x43c6403d8002 0x1460008a98808b 0x2a3202dc0011525) (w 0x43c5405d8002 0x1b60008a2a80cb 0x29ba037c0011215 0x44e340718002))) (q (q (w 0x1ee000835080eb 0x302203fc0011949 0x424240878002 0x246000866a8113) (w 0x176a049c0011c9d 0x42d840958002 0x1ce00080728137 0x178204fc0010185)) (q (w 0x401540a38002 0x29600081268057 0x612000c00105b1 0x2c1401e40a981d2) (w 0x2ae02d80710052 0x1ba011c7690045 0x8ec03440ad8012 0x2ee2c287cc80d3)))) (q (q (q (w 0x262061c28701a9 0xf7440040998c02 0x860108390818b 0x72a064c7790331) (w 0xdc0d740cb865a 0x33e004800e806f 0xdd206ac33301c9 0x4b404840d98c2a)) (q (w 0x18a4357823701bb 0x396285802681c7 0x9a074c5ab004d 0x15dc01340f38af6) (w 0x3d62b08130804f 0x4a07bc5610945 0x15841b940138ac2 0x462b0801081f3))) (q (q (w 0x3ee16f8285025d 0xd6a080c58b06d9 0x53a081c3c70222 0x402084c769024a) (w 0x19f402d41018b0e 0x154005410b80ba 0x16c33d800e80ab 0x456004810d80ba)) (q (w 0x156001810900a9 0x149406580c70391 0x119426f803b02e2 0x1c5c30080ed0a76) (w 0x3ac46f82b91a1a 0x2e3c73b403b8eca 0x1ae4118849300ce 0x1c4412586370cde))))))) (q (q (q (q (q (q (w 0x1d9446f80eb0076 0xee1f284590572 0x18c0d1801101c1 0x180c0d9867501ee) (w 0x5b40f8815f002a 0xbd407782fb0656 0x1b3c18e87590c4e 0x1e8c15c812d0076)) (q (w 0x461f2868308b2 0x137c07a80610a49 0x5e407583eb0eb2 0x3b405783d30a76) (w 0x14242868d0d081a 0xae409686830022 0x19e408a801188b2 0x33c343809a802b))) (q (q (w 0x15404380150016 0xca40f38592802b 0x334c2ea804501ae 0x1be4368868301e2) (w 0x333c03e80810cf2 0xb84057403b87e2 0x18c25d80f50e9e 0x9fc69a867301ee)) (q (w 0x180407683f90602 0x1b44669811d0e2e 0x1f404082b9025a 0x454030c3f1199e) (w 0x8201dc6790076 0xec00a4063816a 0x10a00ac055010e 0x254086803b8212)))) (q (q (q (w 0x19e2cb843080ab 0x23a02ac0550121 0x301c17382eb0656 0x1f61d38d3516be) (w 0xf8401680c30269 0x14ea016c76d0f46 0x334076826b08b2 0x4e00980a08103)) (q (w 0x174c09180eb07a9 0x151401e408f8eea 0x2860758e1a812b 0x2d65bb8b4d02c9) (w 0x9c0798ae91d51 0x30e3a4874d04ca 0x23ec25c805f0a59 0x3cc06180650762))) (q (q (w 0x17ac3a985c7004e 0x3152013c0e901ca 0x227c444865f07c6 0xf43578791112e) (w 0x17402a80290066 0x17e038806d00b6 0x2ba017c543005d 0x164076825b01ea)) (q (w 0x1144190807503ae 0x231c2a1852d0066 0x9841d38acf0772 0xae4181884705ce) (w 0xcc06880598a12 0x4b4036802f0642 0x143429e805e815f 0x164012841900ee))))) (q (q (q (q (w 0x1b415c8303008e 0x1d407f80a3025a 0x150c0178089015e 0x9410e402f8a7e) (w 0x232402f4025808e 0x240174059825a 0x2be051805e805f 0x28c27b8c650f21)) (q (w 0x30e038805b007a 0x222057c0af0259 0x142402940c781fe 0x31c032874c80a7) (w 0x194051805880cb 0x172c0134059818e 0x33ec4138b150eaa 0x9e0ef837900f2))) (q (q (w 0xe9c01380af03b1 0x1c4036802f00b2 0x150c29f80c70066 0x3fc04840278a7a) (w 0x1a3429f803c805f 0xbc02d80010536 0x3a2c04680750066 0x16cc4638071076e)) (q (w 0x1b402a80270b06 0x34c02940278086 0xae4286874f0032 0x4603080108033) (w 0x4f404880190e82 0x24200cc043004e 0x4f400c87430022 0x660048043004e)))) (q (q (q (w 0x9e27685c90be9 0xbe237846d0c19 0x20422c804911bd 0x329c180807b03da) (w 0xb0416380050a1a 0x17a002c3eb10f6 0x28c29e812d0a86 0x1260048091009a)) (q (w 0x12400c80050085 0x142429f85430122 0x12606c82d0800b 0x30a026c3c51a59) (w 0x41c16885c90a7e 0x3c162807101b2 0x1224214405380b6 0x8541b682d508c2))) (q (q (w 0x101c02986890c16 0x2ddc0378cc9009a 0x3c16981c700b6 0xdec69b80710322) (w 0x1364068033070a 0xb5423084890f91 0x14c30582150546 0x3c0e3805b00de)) (q (w 0x166088878280a7 0x1adc149853f0155 0x20bc606805900a6 0x34dc1c2804d105a) (w 0xb4c2a180330322 0x1c45bb880d0fd6 0x3402d802906f6 0x24036800503be)))))) (q (q (q (q (q (w 0x14f400c812d010e 0x404203404d8122 0xf401381910bf6 0x1c4019819100de) (w 0x21ac664853f0a86 0x1c4096804d1052 0x140ef837b0a7a 0x64048808700da)) (q (w 0xca002c00900b6 0x14013c3170a86 0x2400c808700da 0x1604880430212) (w 0x1e0200cc44d0b19 0x3e4009404d8b22 0xab469a826307de 0xaec3a6887904b2))) (q (q (w 0xb2c3b5812d074e 0x39c2db8b908027 0x17e033806280a7 0xe9c1f5803700f9) (w 0xde15c8091000a 0x1864009808512c5 0x1dac37d8e1b032a 0x1dac02940138122)) (q (w 0x2c40df847e80a7 0x244029801280c3 0x160c5cf803c8027 0x13740cd85ff0a8a) (w 0x152405083f30052 0x14c30c86790026 0xb2c2ea8e1b032a 0x1401c876b0df6)))) (q (q (q (w 0x4e004800f0122 0xae417380611af9 0xdb40cf40538656 0x21643e140618116) (w 0x16140878067017a 0x62c0ce806080c7 0x173404540618b0a 0x21ac434888906ca)) (q (w 0xca030c58500c2 0x63c1bf80630a9a 0x174357841500c2 0xf402d806d00de) (w 0x1c42c28029173e 0xebc6594061825a 0x41c19183cb11ee 0x18fa031c4f50d6e))) (q (q (w 0x230c4be88a10106 0x16140c585f700c6 0x18e190829b0322 0x183c28e81c300bd) (w 0xda442c885711ee 0x1d4031886d10d6 0x4dc16180530066 0x1a0c00888e70e86)) (q (w 0x3401481df00c2 0x42400a803700b6 0x4c03885850086 0x1b403782cd001e) (w 0x4b400280090072 0x29c04a40118122 0x4404385490066 0xf9402a80050072))))) (q (q (q (q (w 0x10c011800d0122 0x4e0488009001e 0x44c27b8299007d 0xe3c58e40158896) (w 0x78408f40238182 0xc7433781a90c02 0x24540358069043e 0x77c16083eb022e)) (q (w 0xb4c0d2837906f6 0x7c010867900aa 0x134676851b075a 0x2ddc58c880d058a) (w 0x10c01480390b0a 0x4c038805b001a 0x21c004806d001e 0x244002812d0022))) (q (q (w 0x93c0e6801a803f 0x2fc00b809d0406 0x30d200dc5850322 0x8616281cf071a) (w 0x1a2422682bf0031 0x41c2a680aa8033 0x8400d826f0066 0xa400c806f06da)) (q (w 0x16140ce806d0316 0x8c038805b025a 0x7c414886b112e 0x4c03880390b0a) (w 0x21c004806d001e 0x14048812d0022 0x7e2a6803c8037 0x1c401c8b190176)))) (q (q (q (w 0x14096800f0026 0x1b400d83170066 0x240488011010e 0x13dc00a85f68043) (w 0x20fc435854d007a 0x6c18b80330042 0x21c02d800d0032 0xe42c2806d0022)) (q (w 0x4b40098071000a 0x2400780290122 0xb7a002c0910076 0x12008c0fb02da) (w 0x1db4341401384f2 0x5441fe4015800a 0x1b5c05482a50412 0x1d7c27380151cd6))) (q (q (w 0x143d1876d07c2 0x664698042802b 0x10a00dc0050122 0x5600d8091002a) (w 0x5400dc03b0121 0x141d880a4802b 0x161465e40218012 0x10fc06a80390066)) (q (w 0x1c400a807512ea 0xf843af84e7025a 0x8e00287a30eda 0xc6c038801701b9) (w 0x2401a801500ea 0x5c0098090802f 0x6c0008b9500aa 0x5403a800f039a)))))))) (q (q (q (q (q (q (w 0xffa000c009006a 0x1db4052807f06f2 0x73400d805b000a 0x24400a800900ea) (w 0x1d418d80010072 0x240078035002a 0x324011802c8003 0x5400280910086)) (q (w 0x4019801b0012 0x5403a800f039a 0x242000c009006a 0x6000801b0042) (w 0x50405f85490065 0x10c00e81df070e 0x244096800300aa 0x2401c803500a2))) (q (q (w 0xc404840058002 0xa46c5801e8027 0xcc0038055001e 0x14401a80391976) (w 0x24036800500e2 0x3492002c0130002 0x366401c4007839e 0x2e40008051025a)) (q (w 0x22ec1b4885916ca 0x1a1c01a80570e6e 0xe4096858f0052 0x3402d800100a2) (w 0x14004800f0112 0x5600083bc800b 0x14200bc0010089 0x4005401b8002)))) (q (q (q (w 0x76000801c8017 0x752000c0010095 0x7e16085bd018a 0x8ac08381670ac9) (w 0x83440181ad0956 0x2cc16a82db0616 0x7c0ef809f070e 0xcc212809918da)) (q (w 0x10c2a183e11cfe 0x162401a806f0052 0x16c32a801b025a 0x71c284843b0006) (w 0x1f9c5f6860f00ea 0x203c0038c0d102e 0x22ec45e88b506d2 0x16c34384e500ae))) (q (q (w 0x4b42c480350006 0x8940ef40078036 0x1abc00e804f0cb2 0x1bc014804301c6) (w 0x17402a812d0036 0x1a1428c803100b6 0x71c306801b00ba 0xd400380550c1e)) (q (w 0xda4606888d0fce 0xf4445d88bd116a 0x16240078005000e 0x1c400d8091025a) (w 0x1a0c02140078012 0x12200fc003002e 0x37ec63683c5078e 0x74019800103be))))) (q (q (q (q (w 0xa4021845b0a86 0x223445d880f06d2 0x4b42c48ba3117a 0x17402a801b00e2) (w 0x4b42c48229039e 0x24c00f801b00e2 0x3c002800700da 0x2400d8091006a)) (q (w 0x1e001800c8003 0xaa00fc0310019 0x89424680591bf6 0x196457b81df0066) (w 0x116c30b801d0a86 0x4b400d80290086 0x8a40e3805d00aa 0x205c00f806d0126))) (q (q (w 0x22f445a880f111a 0x400383d11176 0x162401a800f000a 0x1c400d8091025a) (w 0x1e29e80018012 0x9c036401f800a 0x7c00280130012 0x150c002401f810e)) (q (w 0x1cdc2c78a468043 0xa343c74023989e 0x24400c80008057 0xf401580248003) (w 0x418180210a7e 0x6fc343800d000a 0xa406f81cd00ea 0x7c02d812d0036)))) (q (q (q (w 0x225c0048035001e 0x3c0068687016a 0x7c000805b006a 0x24038801b0122) (w 0x429e80048003 0x21c01380068003 0x14000800900da 0x4008824c8003)) (q (w 0x1e1958000800b 0x2008c2e90001 0x1e5400040198572 0x7e6be80008037) (w 0x2010c1db0001 0x14021400180ee 0x423380ea800b 0x36c0f5820f0a76))) (q (q (w 0x5407e80210cca 0x7c00881550162 0x1b7401785c7037e 0x11c31184cf17f2) (w 0xcc0c8853f007a 0x1740148543000e 0x22ec3ec8369001e 0x162439b88bf0cbe)) (q (w 0x6402a812d00e2 0xc00e81df0702 0x1424009806d0122 0x412000c0090016) (w 0x40c15881fb0fa6 0x2eb4019813f1222 0x3c0008075000a 0x205c45d87d906d2)))))) (q (q (q (q (w 0x116c4608799116a 0x162439b88bd111a 0x4b4014805d00e2 0x77c1c082ef00aa) (w 0x1b40488003003a 0x10c004800b0026 0x213c36082a28003 0x1040c580970116)) (q (w 0x1b7c019819100ce 0x197c45d885900da 0x22f4446845b117e 0x4b402e85890e6e) (w 0x4c00080391b16 0x154014800f00e2 0x2c05680910006 0x740ef854d0012))) (q (q (w 0x401c8d8b007a 0x154014800f00e2 0x2400580910006 0x23c02140018086) (w 0x1fba000c0910002 0x26a001c00b0b1e 0x14d43b240058002 0xf8400d80ef063a)) (q (w 0xd92003c0430122 0x8c05b88b50b9a 0xe42a2858f00e2 0x4b400e853f03be) (w 0x14056805d0216 0x10c00480010016 0x1c02e86af0122 0x24006800f0052)))) (q (q (q (w 0xa008c0050002 0x244096803900e6 0x34007800700ba 0x1c429e80010012) (w 0x4b4008803d06d6 0x1c02e86af0216 0x4048800d0052 0xe00580050012)) (q (w 0xe400e806103bd 0x34044853f0d06 0xc00b800f0d0e 0x2c00280010012) (w 0x1a0c02e40078a8a 0xa4038801701c6 0x1c01e80890006 0x400580050012))) (q (w 0x1cc0ee40038a7a 0x2c002800f0072 0x4b400380030012 0x4004800d0112) (w 0x86 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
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
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h58 h59 h64 h107 h108 h114 h115 h122 h125
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2464782 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3519,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z973,Z4076,Z973,Z973⟩,(R Z1610 u64 64),(R u121 Z2531 121)⟩,⟨⟨(R u71 Z313 71),Z3783,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1150 71),(R Z4153 u115 115),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1852,Z2758⟩,⟨⟨(R Z551 u44 44),(R Z3927 u115 115),(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1374 u123 123),Z2059,Z2900⟩,⟨⟨(R u71 Z732 71),Z4007,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1485,(R Z2328 u125 125),Z3304⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3610,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1006,Z4094,Z1006,Z1006⟩,Z1638,Z2649⟩,⟨⟨(R u65 Z399 65),Z3832,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1190,Z1895,Z2794⟩,⟨⟨Z613,Z3945,Z613,Z613⟩,Z1392,(R (R Z2142 u41 41) u58 58),(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z790,(R Z4025 u114 114),Z790,Z790⟩,Z1511,Z2356,Z3331⟩⟩,⟨⟨⟨Z164,Z3654,Z164,Z164⟩,⟨(R Z1054 u69 69),Z4111,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1698,Z2666⟩,⟨⟨Z440,Z3879,Z440,Z440⟩,(R u121 Z1255 121),(R u70 Z1947 70),Z2819⟩,⟨⟨(R u6 Z651 6),(R Z3965 u114 114),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1415,(R u108 (R u107 Z2252 107) 108),Z3198⟩,⟨⟨Z847,(R Z4042 u115 115),Z847,Z847⟩,Z1534,Z2378,Z3385⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3733,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1100 70),Z4137,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1758,Z2732⟩,⟨⟨Z503,Z3909,Z503,Z503⟩,Z1307,(R u71 Z1999 71),Z2878⟩,⟨⟨(R u7 Z694 7),Z3986,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1456,Z2276,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z898,Z4059,Z898,Z898⟩,Z1567,Z2422,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3550,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z980,Z4081,Z980,Z980⟩,Z1614,Z2557⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3803,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1156 71),(R Z4157 u115 115),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1863,Z2765⟩,⟨⟨Z574,Z3932,Z574,Z574⟩,Z1378,(R u121 (R u107 Z2093 107) 121),Z2908⟩,⟨⟨Z749,Z4012,Z749,Z749⟩,Z1490,Z2332,Z3314⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3615,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1025 u5 5),Z4098,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R Z1661 u41 41) u49 49),Z2653⟩,⟨⟨(R u65 Z408 65),Z3861,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1198,Z1905,(R Z2804 u114 114)⟩,⟨⟨Z622,Z3949,Z622,Z622⟩,Z1402,(R u108 Z2156 108),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4029,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1516,Z2360,Z3339⟩⟩,⟨⟨⟨Z190,Z3663,Z190,Z190⟩,⟨(R u6 Z1069 6),(R Z4116 u114 114),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1705,Z2692⟩,⟨⟨Z453,Z3896,Z453,Z453⟩,(R u121 Z1261 121),Z1952,Z2836⟩,⟨⟨(R u70 Z664 70),Z3971,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1420,(R u108 (R u107 Z2256 107) 108),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z856,Z4046,Z856,Z856⟩,Z1538,Z2384,Z3401⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3758,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1110,(R Z4141 u115 115),Z1110,Z1110⟩,(R Z1795 u115 115),Z2739⟩,⟨⟨(R u107 Z510 107),Z3913,(R u107 Z510 107),(R u107 Z510 107)⟩,(R Z1319 u122 122),Z2005,(R Z2883 u64 64)⟩,⟨⟨(R u7 Z703 7),Z3992,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1466,(R Z2300 u61 61),Z3292⟩,⟨⟨Z911,Z4063,Z911,Z911⟩,Z1572,Z2432,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3568,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z990,Z4085,Z990,Z990⟩,Z1623,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3823,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1168,Z4161,Z1168,Z1168⟩,(R Z1875 u5 5),Z2770⟩,⟨⟨Z596,Z3936,Z596,Z596⟩,Z1383,(R u121 (R u107 Z2104 107) 121),(R u121 Z2942 121)⟩,⟨⟨Z758,Z4016,Z758,Z758⟩,Z1494,Z2336,Z3318⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3619,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1037,Z4102,Z1037,Z1037⟩,(R u65 Z1679 65),Z2658⟩,⟨⟨Z421,Z3866,Z421,Z421⟩,Z1207,(R u6 Z1920 6),Z2808⟩,⟨⟨(R Z630 u69 69),Z3955,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1406,(R u108 (R u107 Z2200 107) 108),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u65 Z828 65),Z4033,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1520,Z2365,Z3372⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3690,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u6 Z1077 6),Z4120,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1724,(R (R Z2696 u114 114) u115 115)⟩,⟨⟨Z463,Z3901,Z463,Z463⟩,Z1286,(R u7 Z1967 7),Z2847⟩,⟨⟨(R u70 Z673 70),Z3975,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1427,(R u108 Z2261 108),(R Z3210 u122 122)⟩,⟨⟨Z866,Z4050,Z866,Z866⟩,Z1545,Z2411,Z3424⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3762,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1124 7),Z4145,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1820 u44 44),(R Z2748 u125 125)⟩,⟨⟨Z521,Z3917,Z521,Z521⟩,Z1350,Z2022,Z2887⟩,⟨⟨(R u71 Z717 71),Z3998,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1477 u125 125),Z2309,Z3296⟩,⟨⟨(R Z947 u115 115),Z4068,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1578,(R (R Z2456 u44 44) u64 64),Z3491⟩⟩⟩,⟨⟨⟨⟨Z35,Z3591,Z35,Z35⟩,⟨Z1001,Z4089,Z1001,Z1001⟩,Z1634,Z2613⟩,⟨⟨(R u1 Z370 1),Z3828,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1178,Z4165,Z1178,Z1178⟩,Z1886,Z2783⟩,⟨⟨Z607,Z3940,Z607,Z607⟩,Z1388,Z2117,(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z784,Z4020,Z784,Z784⟩,Z1500,Z2343,Z3322⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3632,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1045,(R Z4107 u115 115),Z1045,Z1045⟩,Z1687,Z2662⟩,⟨⟨Z431,Z3875,Z431,Z431⟩,(R u121 Z1246 121),(R u70 Z1938 70),Z2814⟩,⟨⟨(R u6 Z635 6),Z3961,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1410,(R u107 Z2209 107),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z835 65),Z4037,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1526,Z2372,Z3378⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3710,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1093 70),(R Z4133 u114 114),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1745 u114 114),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z473,Z3905,Z473,Z473⟩,(R (R Z1294 u25 25) u58 58),(R u71 Z1991 71),Z2856⟩,⟨⟨(R u70 Z679 70),Z3980,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1450 u25 25) u61 61),(R u108 Z2267 108),Z3246⟩,⟨⟨Z876,Z4055,Z876,Z876⟩,Z1561,Z2418,Z3434⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3776,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1142 71),(R Z4149 u114 114),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u108 Z1833 108),Z2753⟩,⟨⟨Z535,Z3923,Z535,Z535⟩,(R Z1370 u123 123),Z2034,Z2894⟩,⟨⟨(R u71 Z726 71),(R Z4002 u114 114),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1481,Z2324,Z3300⟩,⟨⟨Z962,Z4072,Z962,Z962⟩,Z1585,(R u108 Z2472 108),Z3510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3524,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z975,Z4077,Z975,Z975⟩,(R Z1611 u64 64),(R u121 Z2532 121)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3784,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1152 71),(R Z4154 u115 115),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1854,Z2759⟩,⟨⟨(R Z552 u44 44),(R Z3928 u115 115),(R Z552 u44 44),(R Z552 u44 44)⟩,Z1375,Z2060,Z2902⟩,⟨⟨Z735,Z4008,Z735,Z735⟩,Z1486,Z2329,Z3305⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3611,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1013,(R Z4095 u114 114),Z1013,Z1013⟩,Z1639,Z2650⟩,⟨⟨(R u65 Z402 65),Z3854,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1193,(R Z1900 u69 69),(R Z2800 u114 114)⟩,⟨⟨Z616,Z3946,Z616,Z616⟩,Z1393,(R (R Z2143 u44 44) u58 58),(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨Z791,(R Z4026 u115 115),Z791,Z791⟩,Z1512,Z2357,Z3333⟩⟩,⟨⟨⟨Z187,Z3656,Z187,Z187⟩,⟨Z1057,Z4112,Z1057,Z1057⟩,Z1699,Z2667⟩,⟨⟨Z446,Z3880,Z446,Z446⟩,(R u121 Z1257 121),(R u70 Z1949 70),Z2831⟩,⟨⟨(R u6 Z653 6),(R Z3966 u114 114),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1416,(R u108 (R u107 Z2253 107) 108),Z3199⟩,⟨⟨Z849,Z4043,Z849,Z849⟩,Z1535,Z2379,Z3386⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3735,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1102 70),Z4138,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u107 Z1774 107),Z2733⟩,⟨⟨(R u107 Z504 107),Z3910,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1312,(R u71 Z2000 71),(R Z2880 u64 64)⟩,⟨⟨(R u7 Z695 7),Z3988,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1457,Z2278,(R Z3262 u123 123)⟩,⟨⟨Z902,Z4060,Z902,Z902⟩,Z1569,Z2424,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3563,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z981,Z4082,Z981,Z981⟩,Z1615,Z2560⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3805,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1158,Z4158,Z1158,Z1158⟩,Z1866,Z2766⟩,⟨⟨Z580,Z3933,Z580,Z580⟩,Z1380,(R u121 Z2096 121),Z2909⟩,⟨⟨Z751,Z4013,Z751,Z751⟩,Z1491,Z2333,Z3315⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3616,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1027 u5 5),Z4099,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1670 65),Z2654⟩,⟨⟨(R u65 Z411 65),Z3862,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1200,(R u6 Z1912 6),(R Z2805 u114 114)⟩,⟨⟨Z625,Z3950,Z625,Z625⟩,Z1403,(R u108 Z2158 108),(R u108 Z3095 108)⟩,⟨⟨(R u65 Z821 65),Z4030,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1517,Z2361,Z3341⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3668,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u6 Z1071 6),(R Z4117 u115 115),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1707,Z2693⟩,⟨⟨Z454,Z3898,Z454,Z454⟩,Z1263,Z1958,Z2840⟩,⟨⟨(R u70 Z667 70),Z3972,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1421,(R u108 (R u107 Z2257 107) 108),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z858,Z4047,Z858,Z858⟩,Z1539,Z2385,Z3410⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3759,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u7 Z1113 7),Z4142,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1799,Z2742⟩,⟨⟨(R u107 Z513 107),Z3914,(R u107 Z513 107),(R u107 Z513 107)⟩,(R Z1320 u122 122),Z2011,(R Z2884 u64 64)⟩,⟨⟨(R u7 Z704 7),Z3993,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1468,(R (R Z2301 u41 41) u61 61),Z3293⟩,⟨⟨Z926,Z4064,Z926,Z926⟩,Z1573,Z2435,Z3477⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3569,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z998,Z4086,Z998,Z998⟩,Z1624,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3824,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1172,Z4162,Z1172,Z1172⟩,Z1881,Z2771⟩,⟨⟨Z599,Z3937,Z599,Z599⟩,Z1385,(R u121 (R u107 Z2106 107) 121),(R u121 Z2943 121)⟩,⟨⟨Z761,Z4017,Z761,Z761⟩,Z1496,Z2340,Z3319⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3620,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1039,Z4104,Z1039,Z1039⟩,(R u65 Z1682 65),Z2659⟩,⟨⟨Z424,Z3868,Z424,Z424⟩,Z1210,(R u6 Z1921 6),Z2811⟩,⟨⟨(R Z631 u69 69),Z3956,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1407,(R u108 (R u107 Z2201 107) 108),Z3158⟩,⟨⟨(R u65 Z830 65),Z4034,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1522,Z2367,Z3373⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3696,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1086 70),Z4121,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1742 u114 114),(R (R Z2697 u114 114) u115 115)⟩,⟨⟨Z466,Z3902,Z466,Z466⟩,(R (R Z1291 u25 25) u58 58),(R u7 Z1976 7),(R Z2853 u115 115)⟩,⟨⟨(R u70 Z674 70),Z3976,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1428,(R u108 Z2263 108),Z3211⟩,⟨⟨Z868,Z4051,Z868,Z868⟩,Z1546,Z2412,Z3425⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3763,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1127 7),Z4146,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1823 u44 44),(R Z2750 u125 125)⟩,⟨⟨Z527,Z3918,Z527,Z527⟩,Z1354,Z2023,Z2888⟩,⟨⟨(R u71 Z720 71),Z3999,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1478 u125 125),Z2311,Z3297⟩,⟨⟨(R Z949 u115 115),Z4069,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1579,(R (R Z2458 u44 44) u64 64),Z3495⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3593,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1002,Z4090,Z1002,Z1002⟩,Z1635,(R Z2617 u49 49)⟩,⟨⟨(R u1 Z373 1),Z3829,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1181,Z4166,Z1181,Z1181⟩,Z1889,Z2787⟩,⟨⟨Z609,Z3941,Z609,Z609⟩,Z1389,(R (R (R Z2138 u41 41) u44 44) u58 58),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z786,Z4021,Z786,Z786⟩,Z1506,Z2345,Z3325⟩⟩,⟨⟨⟨Z141,Z3641,Z141,Z141⟩,⟨Z1048,Z4108,Z1048,Z1048⟩,Z1693,Z2663⟩,⟨⟨Z433,Z3876,Z433,Z433⟩,(R u121 Z1249 121),(R u70 Z1940 70),Z2815⟩,⟨⟨(R u6 Z638 6),Z3962,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1411,(R (R u107 Z2222 107) u123 123),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z837 65),Z4039,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1528,Z2374,Z3380⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3712,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1095 70),(R Z4134 u115 115),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1746,(R Z2724 u61 61)⟩,⟨⟨Z474,Z3906,Z474,Z474⟩,(R Z1295 u58 58),(R u71 Z1993 71),(R Z2857 u115 115)⟩,⟨⟨Z682,Z3982,Z682,Z682⟩,(R (R Z1451 u25 25) u61 61),(R u108 Z2268 108),Z3247⟩,⟨⟨Z882,(R Z4056 u114 114),Z882,Z882⟩,Z1564,(R u107 Z2419 107),Z3436⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3778,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1144 71),(R Z4150 u114 114),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u108 Z1839 108),Z2754⟩,⟨⟨Z544,Z3924,Z544,Z544⟩,(R Z1371 u123 123),Z2035,Z2896⟩,⟨⟨(R u71 Z727 71),(R Z4003 u115 115),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1482,(R Z2325 u125 125),Z3301⟩,⟨⟨Z963,Z4073,Z963,Z963⟩,Z1587,(R u108 Z2473 108),Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3545,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z976,Z4078,Z976,Z976⟩,(R Z1612 u64 64),(R (R Z2537 u114 114) u115 115)⟩,⟨⟨Z315,Z3789,Z315,Z315⟩,⟨(R u71 Z1153 71),(R Z4155 u115 115),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1857,Z2760⟩,⟨⟨(R Z553 u44 44),Z3929,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1376,Z2061,Z2906⟩,⟨⟨Z739,Z4009,Z739,Z739⟩,Z1487,Z2330,Z3308⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3613,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1019,(R Z4096 u115 115),Z1019,Z1019⟩,Z1640,Z2651⟩,⟨⟨(R u65 Z403 65),Z3859,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1194,(R Z1901 u69 69),(R Z2801 u114 114)⟩,⟨⟨Z618,Z3947,Z618,Z618⟩,Z1394,(R u108 Z2145 108),Z3052⟩,⟨⟨Z792,Z4027,Z792,Z792⟩,Z1513,Z2358,Z3335⟩⟩,⟨⟨⟨Z188,Z3660,Z188,Z188⟩,⟨(R u6 Z1060 6),Z4114,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1701,Z2690⟩,⟨⟨Z448,Z3881,Z448,Z448⟩,(R u121 Z1258 121),(R u70 Z1950 70),Z2834⟩,⟨⟨Z656,(R Z3967 u115 115),Z656,Z656⟩,Z1417,(R u108 (R u107 Z2254 107) 108),Z3200⟩,⟨⟨Z852,Z4044,Z852,Z852⟩,Z1536,Z2381,Z3388⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3739,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1103 70),Z4139,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u107 Z1777 107),Z2736⟩,⟨⟨Z506,Z3911,Z506,Z506⟩,(R Z1317 u122 122),(R u71 Z2003 71),(R Z2881 u64 64)⟩,⟨⟨(R u7 Z697 7),Z3990,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1460,(R (R Z2297 u41 41) u61 61),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z905,Z4061,Z905,Z905⟩,Z1570,(R u107 Z2425 107),Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3564,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z984,(R Z4083 u114 114),Z984,Z984⟩,Z1617,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3806,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1163,Z4159,Z1163,Z1163⟩,Z1869,Z2767⟩,⟨⟨Z583,Z3934,Z583,Z583⟩,Z1381,(R u121 Z2098 121),Z2910⟩,⟨⟨Z752,Z4014,Z752,Z752⟩,Z1492,Z2334,Z3316⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3617,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,Z4100,Z1032,Z1032⟩,(R u65 Z1673 65),Z2656⟩,⟨⟨(R u65 Z412 65),Z3863,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1202,(R u6 Z1914 6),Z2806⟩,⟨⟨(R Z627 u69 69),Z3952,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1404,(R Z2168 u122 122),(R u108 Z3097 108)⟩,⟨⟨(R u65 Z824 65),Z4031,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1518,Z2362,Z3351⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3670,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1073 6),Z4118,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1710,(R (R Z2694 u114 114) u115 115)⟩,⟨⟨Z457,Z3899,Z457,Z457⟩,Z1269,(R u7 Z1962 7),Z2841⟩,⟨⟨(R u70 Z668 70),Z3973,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1422,(R u108 (R u107 Z2258 107) 108),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z860,Z4048,Z860,Z860⟩,Z1540,Z2386,Z3412⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3760,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u7 Z1118 7),Z4143,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1812,Z2745⟩,⟨⟨(R u107 Z516 107),Z3915,(R u107 Z516 107),(R u107 Z516 107)⟩,(R Z1321 u122 122),Z2016,(R Z2885 u64 64)⟩,⟨⟨(R u7 Z706 7),Z3994,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1471,Z2304,Z3294⟩,⟨⟨Z929,Z4065,Z929,Z929⟩,Z1575,Z2444,Z3479⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3570,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z999,Z4087,Z999,Z999⟩,Z1626,(R Z2567 u58 58)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3826,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1174,Z4163,Z1174,Z1174⟩,Z1883,Z2781⟩,⟨⟨(R Z601 u5 5),Z3938,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1386,(R u121 Z2107 121),(R u121 Z2944 121)⟩,⟨⟨Z768,Z4018,Z768,Z768⟩,Z1497,Z2341,Z3320⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3623,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1041,Z4105,Z1041,Z1041⟩,(R u65 Z1684 65),Z2660⟩,⟨⟨Z425,Z3873,Z425,Z425⟩,Z1212,(R u6 Z1925 6),Z2812⟩,⟨⟨(R Z632 u69 69),Z3957,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1408,(R u108 (R u107 Z2203 107) 108),Z3178⟩,⟨⟨(R u65 Z832 65),Z4035,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1523,Z2369,Z3375⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3707,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1089 70),Z4122,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1743 u114 114),Z2700⟩,⟨⟨Z468,Z3903,Z468,Z468⟩,(R (R Z1292 u25 25) u58 58),(R u7 Z1978 7),(R Z2854 u115 115)⟩,⟨⟨(R u70 Z676 70),Z3977,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1431,(R u108 Z2265 108),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z870,Z4052,Z870,Z870⟩,Z1547,(R u107 Z2414 107),Z3427⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3764,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1130 7),(R (R Z4147 u114 114) u115 115),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1824 u44 44),(R Z2751 u125 125)⟩,⟨⟨Z532,Z3921,Z532,Z532⟩,Z1360,Z2025,Z2890⟩,⟨⟨(R u71 Z721 71),Z4000,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1479 u125 125),Z2313,Z3298⟩,⟨⟨(R Z950 u115 115),(R Z4070 u114 114),(R Z950 u115 115),(R Z950 u115 115)⟩,Z1581,(R (R Z2460 u44 44) u64 64),Z3496⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3596,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1003,Z4091,Z1003,Z1003⟩,Z1636,Z2647⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3830,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1184,Z4167,Z1184,Z1184⟩,Z1890,Z2788⟩,⟨⟨Z610,Z3942,Z610,Z610⟩,Z1390,(R (R (R Z2140 u41 41) u44 44) u58 58),(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z787,Z4023,Z787,Z787⟩,Z1508,Z2346,Z3327⟩⟩,⟨⟨⟨Z161,Z3652,Z161,Z161⟩,⟨(R Z1051 u69 69),Z4109,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1695,Z2664⟩,⟨⟨Z434,Z3877,Z434,Z434⟩,(R u121 Z1251 121),(R u70 Z1941 70),Z2817⟩,⟨⟨(R u6 Z648 6),Z3963,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1412,(R u108 (R u107 Z2250 107) 108),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z840,Z4040,Z840,Z840⟩,Z1531,Z2376,Z3382⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3713,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1097 70),Z4135,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1749,Z2727⟩,⟨⟨Z477,Z3907,Z477,Z477⟩,Z1296,(R u71 Z1994 71),(R Z2858 u115 115)⟩,⟨⟨Z686,Z3983,Z686,Z686⟩,(R (R Z1453 u25 25) u61 61),(R u108 Z2269 108),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R Z894 u114 114),(R Z4057 u115 115),(R Z894 u114 114),(R Z894 u114 114)⟩,Z1565,(R u107 Z2420 107),Z3437⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3780,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1146 71),(R Z4151 u114 114),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u108 Z1842 108),Z2755⟩,⟨⟨(R Z549 u44 44),(R Z3925 u114 114),(R Z549 u44 44),(R Z549 u44 44)⟩,(R Z1372 u123 123),Z2040,Z2897⟩,⟨⟨(R u71 Z729 71),(R Z4004 u115 115),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1483,(R Z2326 u125 125),Z3302⟩,⟨⟨Z964,Z4074,Z964,Z964⟩,Z1592,(R u108 Z2480 108),Z3515⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3546,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z977,Z4079,Z977,Z977⟩,(R Z1613 u64 64),Z2553⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3801,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1155 71),(R Z4156 u115 115),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1860,Z2764⟩,⟨⟨(R u108 Z557 108),Z3931,(R u108 Z557 108),(R u108 Z557 108)⟩,Z1377,Z2062,Z2907⟩,⟨⟨Z746,Z4010,Z746,Z746⟩,Z1488,Z2331,Z3309⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3614,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1022,Z4097,Z1022,Z1022⟩,(R u1 Z1647 1),Z2652⟩,⟨⟨(R u65 Z405 65),Z3860,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1196,(R Z1904 u69 69),(R Z2802 u114 114)⟩,⟨⟨Z619,Z3948,Z619,Z619⟩,Z1395,(R u108 Z2154 108),(R u59 Z3061 59)⟩,⟨⟨(R u1 Z798 1),Z4028,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1514,Z2359,Z3337⟩⟩,⟨⟨⟨Z189,Z3661,Z189,Z189⟩,⟨(R u6 Z1063 6),Z4115,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1704,Z2691⟩,⟨⟨Z450,Z3895,Z450,Z450⟩,(R u121 Z1260 121),(R u70 Z1951 70),Z2835⟩,⟨⟨(R u70 Z661 70),(R Z3968 u115 115),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1419,(R u108 (R u107 Z2255 107) 108),Z3204⟩,⟨⟨Z854,Z4045,Z854,Z854⟩,Z1537,Z2382,Z3390⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3756,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1105,(R Z4140 u114 114),Z1105,Z1105⟩,(R u107 Z1783 107),Z2738⟩,⟨⟨(R u107 Z507 107),Z3912,(R u107 Z507 107),(R u107 Z507 107)⟩,(R Z1318 u122 122),(R u71 Z2004 71),Z2882⟩,⟨⟨(R u7 Z701 7),Z3991,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1462,(R (R Z2299 u41 41) u61 61),Z3291⟩,⟨⟨Z907,Z4062,Z907,Z907⟩,Z1571,(R u107 Z2427 107),Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3566,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z986,(R Z4084 u115 115),Z986,Z986⟩,Z1620,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3809,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1165,Z4160,Z1165,Z1165⟩,(R Z1874 u5 5),Z2768⟩,⟨⟨Z590,Z3935,Z590,Z590⟩,Z1382,(R u121 (R u107 Z2102 107) 121),Z2911⟩,⟨⟨Z755,Z4015,Z755,Z755⟩,Z1493,Z2335,Z3317⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3618,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1034,Z4101,Z1034,Z1034⟩,(R u65 Z1676 65),Z2657⟩,⟨⟨Z417,Z3864,Z417,Z417⟩,Z1204,(R u6 Z1918 6),Z2807⟩,⟨⟨(R Z628 u69 69),Z3954,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1405,(R u108 (R u107 Z2197 107) 108),(R u108 Z3098 108)⟩,⟨⟨(R u65 Z826 65),Z4032,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1519,Z2363,Z3353⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3689,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1074 6),Z4119,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1715,(R (R Z2695 u114 114) u115 115)⟩,⟨⟨Z459,Z3900,Z459,Z459⟩,Z1280,(R u7 Z1965 7),Z2846⟩,⟨⟨(R u70 Z670 70),Z3974,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1426,(R u108 (R u107 Z2259 107) 108),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z863,Z4049,Z863,Z863⟩,Z1541,(R u107 Z2409 107),Z3422⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3761,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1120 7),Z4144,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1818,(R Z2747 u125 125)⟩,⟨⟨(R u107 Z519 107),Z3916,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1322,Z2019,Z2886⟩,⟨⟨(R u71 Z714 71),Z3997,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1476 u125 125),Z2306,Z3295⟩,⟨⟨Z935,Z4066,Z935,Z935⟩,Z1576,Z2450,Z3489⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3589,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1000,Z4088,Z1000,Z1000⟩,Z1632,(R u59 Z2599 59)⟩,⟨⟨Z368,Z3827,Z368,Z368⟩,⟨Z1176,Z4164,Z1176,Z1176⟩,Z1884,Z2782⟩,⟨⟨(R Z602 u5 5),Z3939,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1387,(R u121 Z2109 121),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z781,Z4019,Z781,Z781⟩,Z1499,Z2342,Z3321⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3629,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1043,(R Z4106 u114 114),Z1043,Z1043⟩,(R u65 Z1685 65),Z2661⟩,⟨⟨Z428,Z3874,Z428,Z428⟩,Z1213,(R u70 Z1935 70),Z2813⟩,⟨⟨Z633,Z3958,Z633,Z633⟩,Z1409,(R u108 (R u107 Z2205 107) 108),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z834 65),Z4036,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1525,Z2371,Z3376⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3708,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1091 70),Z4132,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1744 u114 114),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z469,Z3904,Z469,Z469⟩,(R (R Z1293 u25 25) u58 58),(R u71 Z1988 71),(R Z2855 u115 115)⟩,⟨⟨(R u70 Z677 70),Z3978,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1449 u25 25),(R u108 Z2266 108),Z3245⟩,⟨⟨Z873,Z4054,Z873,Z873⟩,Z1560,Z2416,Z3433⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3775,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1139 71),(R Z4148 u114 114),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1825 u44 44),(R Z2752 u125 125)⟩,⟨⟨Z533,Z3922,Z533,Z533⟩,Z1365,Z2028,Z2893⟩,⟨⟨(R u71 Z723 71),(R Z4001 u114 114),(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1480 u125 125),(R Z2323 u125 125),Z3299⟩,⟨⟨Z951,(R Z4071 u115 115),Z951,Z951⟩,Z1584,(R (R Z2461 u44 44) u64 64),Z3509⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3602,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1004,Z4093,Z1004,Z1004⟩,Z1637,Z2648⟩,⟨⟨(R u65 Z396 65),Z3831,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1186,Z1892,Z2793⟩,⟨⟨Z612,Z3944,Z612,Z612⟩,Z1391,(R (R (R Z2141 u41 41) u44 44) u58 58),(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨Z789,Z4024,Z789,Z789⟩,Z1510,Z2348,Z3328⟩⟩,⟨⟨⟨Z162,Z3653,Z162,Z162⟩,⟨(R Z1053 u69 69),Z4110,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1696,Z2665⟩,⟨⟨Z437,Z3878,Z437,Z437⟩,(R u121 Z1252 121),(R u70 Z1946 70),Z2818⟩,⟨⟨(R u6 Z650 6),Z3964,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1414,(R u108 (R u107 Z2251 107) 108),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z845,(R Z4041 u114 114),Z845,Z845⟩,Z1533,Z2377,Z3384⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3715,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1099 70),Z4136,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1752,Z2730⟩,⟨⟨(R Z500 u43 43),Z3908,(R Z500 u43 43),(R Z500 u43 43)⟩,Z1301,(R u71 Z1997 71),Z2859⟩,⟨⟨(R u7 Z688 7),Z3984,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1455,(R u108 Z2275 108),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R Z896 u114 114),Z4058,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1566,(R u107 Z2421 107),Z3439⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3782,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1148 71),(R Z4152 u114 114),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1848,Z2756⟩,⟨⟨(R Z550 u44 44),(R Z3926 u114 114),(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1373 u123 123),Z2045,Z2899⟩,⟨⟨(R u71 Z730 71),Z4006,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1484,(R Z2327 u125 125),Z3303⟩,⟨⟨Z970,Z4075,Z970,Z970⟩,(R Z1609 u64 64),Z2485,Z3517⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
