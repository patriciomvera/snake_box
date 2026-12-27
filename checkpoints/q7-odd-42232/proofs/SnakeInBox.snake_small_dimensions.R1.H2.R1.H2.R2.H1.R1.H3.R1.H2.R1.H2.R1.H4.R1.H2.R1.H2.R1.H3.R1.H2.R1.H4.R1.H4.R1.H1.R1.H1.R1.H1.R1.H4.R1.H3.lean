import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 131953610063926) (lf 286739) (lf 286739)) (lf 1080961229026328744) (lf 16040845519) (lf 13577312605488510795824)) (node (node (lf 50031738707987) (lf 1917034) (lf 50031738707987) (lf 50031738707987)) (lf 136902151184567) (lf 991329) (lf 141304224555201)) (node (lf 29139809902627) (lf 105015911309487) (lf 1004422578034032798) (lf 3408183)) (node (lf 129204227498147) (lf 118211393151171) (lf 1117024664621465768) (lf 3424627))) (node (node (node (lf 647199) (lf 116561118134336) (lf 647199) (lf 647199)) (lf 103916265447573) (lf 132506252353737) (lf 9445818464107209818288)) (node (lf 10805813403) (lf 11584825526706189451290) (lf 14967070875) (lf 3416479)) (node (lf 30239724216359) (lf 106115691389089) (lf 9445746397716005126304) (lf 3547567)) (node (lf 90673421238059478307651620) (lf 1044945627757707400) (lf 62129722712109) (lf 3473789))) (node (node (node (lf 3556941843) (lf 128656283091016) (lf 3556941843) (lf 3556941843)) (lf 105015777091735) (lf 14765695172) (lf 2072811)) (node (lf 10805829783) (lf 106115557187765) (lf 121510733455565) (lf 3326223)) (node (lf 127005875364007) (lf 5033730115) (lf 131407277777095) (lf 3359067)) (node (lf 4228243499) (lf 5436448843) (lf 1135037413930401964) (lf 119858042454056))) (node (node (node (lf 100615985488019) (lf 128657222615126) (lf 100615985488019) (lf 100615985488019)) (lf 66524279136297) (lf 8120885333) (lf 17249050813)) (node (lf 123708011454621) (lf 4362592315) (lf 6510338079) (lf 3162411)) (node (lf 101716705222823) (lf 112163609419970) (lf 57731273269289) (lf 3441003)) (node (lf 1450033) (lf 6376005711) (lf 132507192058063) (lf 1474612)))) (node (node (node (node (lf 1597587) (lf 109963645616186) (lf 1597587) (lf 1597587)) (lf 3959857203) (lf 62127843418185) (lf 141303419363537)) (node (node (lf 120407194837147) (lf 128658296356966) (lf 120407194837147) (lf 120407194837147)) (lf 136901614280873) (lf 52233044189211) (lf 141303419248833)) (node (lf 1315079681447600162) (lf 864796144299262110) (lf 6510338129) (lf 3359035)) (node (lf 1053944578930204834) (lf 963883583378350274) (lf 1925227) (lf 3375481))) (node (node (node (lf 1695903) (lf 1572928) (lf 1695903) (lf 1695903)) (lf 103366442524820) (lf 1080987069898653896) (lf 811059)) (node (lf 12684894365) (lf 68723839311931) (lf 68725987057755) (lf 3383707)) (node (lf 56628540203047) (lf 141300197744801) (lf 6913024067) (lf 3342661)) (node (lf 11879686309) (lf 50032947060803) (lf 68727060930605) (lf 3383707))) (node (node (node (lf 46732801187861) (lf 117661971955796) (lf 46732801187861) (lf 46732801187861)) (lf 104465954168982) (lf 120960574849172) (lf 1925307)) (node (lf 12819095707) (lf 103916399665309) (lf 139103322218709) (lf 3277083)) (node (lf 1035927981531652258) (lf 97322144410151951708749891) (lf 130857454854342) (lf 3318163)) (node (lf 7449600047) (lf 7315529805) (lf 7584211047) (lf 128654135607336))) (node (node (node (lf 100066162565266) (lf 123159932829786) (lf 100066162565266) (lf 100066162565266)) (lf 66524816023605) (lf 794711) (lf 7449862207)) (node (lf 1335331) (lf 4362592287) (lf 6376054863) (lf 3309867)) (node (lf 6789194545579406164104) (lf 1630279) (lf 66527500509225) (lf 3309933)) (node (lf 62126769446953) (lf 7449731147) (lf 1080995317913796814) (lf 136351522422836)))) (node (node (node (node (lf 1376393) (lf 123157785346106) (lf 1376393) (lf 1376393)) (lf 3691405347) (lf 12396716465226540220488) (lf 132507057856721)) (node (node (lf 981871590655615122) (lf 138554169589866) (lf 981871590655615122) (lf 981871590655615122)) (lf 1116998273120764072) (lf 12765570287955625001034) (lf 1157563658807279808)) (node (lf 99517413531813) (lf 35738222010417) (lf 123710025212065) (lf 3277117)) (node (lf 4094009387) (lf 5436416071) (lf 13355938164705535475754) (lf 3473785))) (node (node (node (lf 1812111379) (lf 136352327729216) (lf 1812111379) (lf 1812111379)) (lf 1499191) (lf 5839151171) (lf 8121032761)) (node (lf 14832607389) (lf 68723570860077) (lf 68725718605853) (lf 3260685)) (node (lf 100616656707747) (lf 106115288670369) (lf 1892455) (lf 3195211)) (node (lf 15906218149) (lf 58829174300739) (lf 132507057873069) (lf 3539327))) (node (node (node (lf 117110136348821) (lf 126458065109076) (lf 117110136348821) (lf 117110136348821)) (lf 35737953558581) (lf 122609976533143) (lf 68726792364093)) (node (lf 14966841503) (lf 139101174472877) (lf 139103053717709) (lf 3195173)) (node (lf 57727649128485) (lf 111063963566275) (lf 1071984270166769830) (lf 3490145)) (node (lf 16040468655) (lf 14832738507) (lf 61030076833839) (lf 100067638165556))) (node (node (node (lf 270359) (lf 136354072559706) (lf 270359) (lf 270359)) (lf 4362543145) (lf 6510256201) (lf 210014103650366)) (node (lf 2886000675) (lf 4228309039) (lf 123710025195727) (lf 3244337)) (node (lf 58827831877675) (lf 56630687883331) (lf 136904835915977) (lf 3342703)) (node (lf 106114751783085) (lf 14027448523) (lf 1076488969238724782) (lf 109963377180726)))) (node (node (node (node (lf 1679517) (lf 131953878499386) (lf 1679517) (lf 1679517)) (lf 11363464596172608782356) (lf 132505178595529) (lf 132506789224625)) (node (lf 6241361947) (lf 33539064487963) (lf 12765570287405265141786) (lf 3195139)) (node (lf 98967590600869) (lf 11806208974138999439392) (lf 123709890896033) (lf 3375425)) (node (lf 7315267629) (lf 128107132035269) (lf 1071986469458493610) (lf 3375485))) (node (node (node (lf 10403094675) (lf 119860189937736) (lf 10403094675) (lf 10403094675)) (lf 11437233557518980268054) (lf 1744981) (lf 140754200363192)) (node (lf 6375596059) (lf 68723839311901) (lf 68725718556749) (lf 3211535)) (node (lf 127005875314855) (lf 9445602264933595545760) (lf 13208364209916567371846) (lf 3342673)) (node (lf 3288719399) (lf 120410416455883) (lf 139104396091565) (lf 105564391079976))) (node (node (node (lf 3691175955) (lf 138552693194836) (lf 3691175955) (lf 3691175955)) (lf 35737953558569) (lf 122060220711062) (lf 1711436585126035516)) (node (lf 53330676293663) (lf 9298023808194401632412) (lf 1826911) (lf 3227943)) (node (lf 89464347826477860678565896) (lf 117111478853827) (lf 62129454243913) (lf 3424615)) (node (lf 12819226791) (lf 15906480325) (lf 7449927727) (lf 116560312827956))) (node (node (node (lf 1269787) (lf 131956428636256) (lf 1269787) (lf 1269787)) (lf 106115288719541) (lf 696393) (lf 141304224751841)) (node (lf 11476967587) (lf 106115691405487) (lf 122610245099727) (lf 3424565)) (node (lf 96218878664867) (lf 127007083520195) (lf 136905372803241) (lf 3457393)) (node (lf 132504104607919) (lf 13893198023) (lf 62129722695761) (lf 123157516910646))))) (node (node (node (node (node (lf 548883) (lf 136351656640566) (lf 548883) (lf 548883)) (lf 1080969475564880044) (lf 8781650092566125297862) (lf 13577312605488242360368)) (node (node (lf 10404224882845128286226) (lf 1966192) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614297257) (lf 991305) (lf 141303956250849)) (node (lf 29140078338083) (lf 105015911309471) (lf 1843297) (lf 3424567)) (node (lf 102816082649251) (lf 127007486173379) (lf 1080992019110232232) (lf 3473779))) (node (node (node (lf 647215) (lf 117660629778496) (lf 647215) (lf 647215)) (lf 101716973625493) (lf 1008921229322191048) (lf 9445818464106941382832)) (node (lf 10537361557) (lf 855787295844155546) (lf 999920078253801626) (lf 3449251)) (node (lf 56628003282983) (lf 141300197744825) (lf 1153045214564843680) (lf 3490115)) (node (lf 11879686315) (lf 1044949476249747592) (lf 68726792478797) (lf 3506557))) (node (node (node (lf 46732801122323) (lf 131954818023496) (lf 46732801122323) (lf 46732801122323)) (lf 101717107859607) (lf 120960574849172) (lf 2072795)) (node (lf 12819112095) (lf 106115557187757) (lf 139103053766869) (lf 3424537)) (node (lf 819750800968704162) (lf 5033746499) (lf 131407277777063) (lf 3391835)) (node (lf 7449468971) (lf 6241755211) (lf 1957999) (lf 123156577386536))) (node (node (node (lf 118208171532435) (lf 131955757547606) (lf 118208171532435) (lf 118208171532435)) (lf 8120639543) (lf 712789) (lf 16980484285)) (node (lf 105563922088092) (lf 35738356211743) (lf 6376087639) (lf 3195179)) (node (lf 101716168335497) (lf 116561655931074) (lf 66528037642313) (lf 3457387)) (node (lf 62125695688745) (lf 7449747535) (lf 132507192058031) (lf 126455917625396)))) (node (node (node (node (lf 1597603) (lf 116560715481146) (lf 1597603) (lf 1597603)) (lf 3557187619) (lf 62128917192781) (lf 141303419363505)) (node (node (lf 102815008776339) (lf 131956831289446) (lf 102815008776339) (lf 102815008776339)) (lf 136902151184553) (lf 51133398278219) (lf 1157563659344281824)) (node (lf 95119098552483) (lf 864796144030826654) (lf 6510321745) (lf 3391803)) (node (lf 1053944579064422562) (lf 1035941177416278210) (lf 61030211084363) (lf 3408249))) (node (node (node (lf 1695919) (lf 126456722931776) (lf 1695919) (lf 1695919)) (lf 101167217803412) (lf 5839167571) (lf 679987)) (node (lf 14832378013) (lf 33539064504365) (lf 51133398294605) (lf 3178765)) (node (lf 10846928735012546469922) (lf 106115557171361) (lf 6913024035) (lf 3162439)) (node (lf 12685025453) (lf 58829040083011) (lf 13429734148749316948012) (lf 3408255))) (node (node (node (lf 99516339626131) (lf 119860995244116) (lf 99516339626131) (lf 99516339626131)) (lf 101167352037526) (lf 1761367) (lf 1794235)) (node (lf 14966579355) (lf 106115557138605) (lf 123709890928797) (lf 3359011)) (node (lf 1384489) (lf 13356277955) (lf 130857454854310) (lf 3342687)) (node (lf 11879702699) (lf 7315628109) (lf 7584211023) (lf 131952670539816))) (node (node (node (lf 117658348609682) (lf 1785946) (lf 117658348609682) (lf 117658348609682)) (lf 3825639465) (lf 8120885321) (lf 25636487262)) (node (lf 2617548835) (lf 4228341815) (lf 6376054815) (lf 3522861)) (node (lf 8560118009301034123428) (lf 56630151028807) (lf 136905372803303) (lf 3162479)) (node (lf 11215908654132681343016) (lf 6375989319) (lf 1080995317913796782) (lf 138550545711156)))) (node (node (node (node (lf 1638537) (lf 1523770) (lf 1638537) (lf 1638537)) (lf 3959840787) (lf 114912858317001) (lf 132507057660081)) (node (node (lf 1286173) (lf 136355548954736) (lf 1286173) (lf 1286173)) (lf 1531963) (lf 12765570287955625000986) (lf 1157561459784024256)) (node (lf 94569275629730) (lf 11806208975238779568176) (lf 123710025113761) (lf 3162431)) (node (lf 7315234859) (lf 114912455614661) (lf 13355929156955920744490) (lf 3539321))) (node (node (node (lf 5570207763) (lf 138551351017536) (lf 5570207763) (lf 5570207763)) (lf 34638441930791) (lf 5839151123) (lf 206716307046456)) (node (lf 4228128799) (lf 68723570860061) (lf 68725987057749) (lf 3293453)) (node (lf 127004935774371) (lf 141300197695649) (lf 61029942616163) (lf 3457359)) (node (lf 15906349229) (lf 58829979639883) (lf 139104127639757) (lf 98967321215016))) (node (node (node (lf 98966516703378) (lf 128657088397396) (lf 98966516703378) (lf 98966516703378)) (lf 31339772813353) (lf 14899929286) (lf 208915598770268)) (node (lf 8191210140627843104918) (lf 139101174472861) (lf 139103053717661) (lf 3227941)) (node (lf 89464347826477860678582308) (lf 1613893) (lf 130857387475110) (lf 3514795)) (node (lf 11745452199) (lf 14027432133) (lf 7449960527) (lf 102266661453876))) (node (node (node (lf 270357) (lf 1835104) (lf 270357) (lf 270357)) (lf 66524816023593) (lf 8120967253) (lf 210014103650366)) (node (lf 6644129827) (lf 4228309023) (lf 123710025195679) (lf 3326257)) (node (lf 58827831861283) (lf 56630687948871) (lf 136904835915945) (lf 3375473)) (node (lf 132503030849709) (lf 14027448519) (lf 1974385) (lf 116560447045686)))) (node (node (node (node (lf 1679533) (lf 136351925076026) (lf 1679533) (lf 1679533)) (lf 11363446580124630417428) (lf 132506252353743) (lf 9445818464107210014928)) (node (lf 6241394717) (lf 34638576050203) (lf 14967087323) (lf 3219847)) (node (lf 1368103) (lf 106115691421881) (lf 1153045214564942032) (lf 3408193)) (node (lf 4094009381) (lf 114912455598217) (lf 1941613) (lf 3391869))) (node (node (node (lf 10403111059) (lf 123158724870216) (lf 10403111059) (lf 10403111059)) (lf 11437260579666835849238) (lf 51132995624981) (lf 17181909176)) (node (lf 6375596055) (lf 68723570810925) (lf 68725718556701) (lf 3244303)) (node (lf 100617059360931) (lf 9445602264933595480224) (lf 13208364209916567371814) (lf 3375445)) (node (lf 4228259887) (lf 981897982156300482) (lf 1135039063399416012) (lf 109962437656616))) (node (node (node (lf 3691241495) (lf 123159664394326) (lf 3691241495) (lf 3691241495)) (lf 4362543159) (lf 122060220711062) (lf 1711436585126035516)) (node (lf 4362346525) (lf 9298023808193998979228) (lf 6510338139) (lf 3375401)) (node (lf 97318121824421) (lf 117111747289283) (lf 62129454243881) (lf 3457383)) (node (lf 16040452263) (lf 15906611405) (lf 110620845065368920025317422) (lf 117659824472116))) (node (node (node (lf 50029725442067) (lf 136354475212896) (lf 50029725442067) (lf 50029725442067)) (lf 101717107974313) (lf 991317) (lf 141304224751809)) (node (lf 11476983971) (lf 106115691405471) (lf 122610245099679) (lf 3473717)) (node (lf 102816082665643) (lf 118211393167559) (lf 132506789159081) (lf 3482023)) (node (lf 132503030833321) (lf 16040714443) (lf 62129722499121) (lf 1490998))))) (node (node (node (node (node (lf 141841429446674) (lf 138550679928886) (lf 141841429446674) (lf 141841429446674)) (lf 1080969475564880040) (lf 1712209) (lf 13577312604388730732592)) (node (node (lf 10404368998033204142098) (lf 2031736) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115288703145) (lf 1794139) (lf 141303956250817)) (node (lf 29140078370853) (lf 864796144299327662) (lf 6510338141) (lf 3473719)) (node (lf 837765199746654370) (lf 127008023044291) (lf 1117020816129196200) (lf 3539315))) (node (node (node (lf 148439304618014) (lf 119859653066816) (lf 148439304618014) (lf 148439304618014)) (lf 103915996881045) (lf 1080978823360118984) (lf 9445818463007429755056)) (node (lf 12684861595) (lf 1548349) (lf 1810525) (lf 3482023)) (node (lf 56628540153895) (lf 106115691323553) (lf 1153045214430625952) (lf 3539267)) (node (lf 11611234469) (lf 1044949476249731208) (lf 68726792478765) (lf 3539325))) (node (node (node (lf 3557007381) (lf 136352864600136) (lf 3557007381) (lf 3557007381)) (lf 105015642742935) (lf 14765695124) (lf 2072763)) (node (lf 14966595743) (lf 106115557187741) (lf 121510733455517) (lf 3162395)) (node (lf 1035923583082487970) (lf 6644359235) (lf 128108608413863) (lf 3440987)) (node (lf 4228243495) (lf 7315497035) (lf 62129856929895) (lf 1376296))) (node (node (node (lf 118209782145171) (lf 136353804124246) (lf 118209782145171) (lf 118209782145171)) (lf 35737953542185) (lf 6510272585) (lf 141304224522429)) (node (lf 123156108132508) (lf 4362592311) (lf 6376087631) (lf 3244331)) (node (lf 128105521160359) (lf 116561924366530) (lf 66528037642281) (lf 3506539)) (node (lf 35737416605737) (lf 5302214727) (lf 131407411994831) (lf 128654940913716)))) (node (node (node (node (lf 13020446866) (lf 117660227125306) (lf 13020446866) (lf 13020446866)) (lf 3557187603) (lf 62128917192777) (lf 132507191877809)) (node (node (lf 120407194820755) (lf 138553901154406) (lf 120407194820755) (lf 120407194820755)) (lf 864792845495992488) (lf 51133398278171) (lf 1157563659344281792)) (node (lf 99517145063587) (lf 860289795624386718) (lf 12986944728738600452128) (lf 3440955)) (node (lf 1417261) (lf 1035945575865442498) (lf 59930565173291) (lf 3424633))) (node (node (node (lf 13825851550) (lf 128655746220096) (lf 13825851550) (lf 13825851550)) (lf 103366241058964) (lf 6107603027) (lf 203416228479026)) (node (lf 12684861589) (lf 33539064504349) (lf 68725718605909) (lf 3195149)) (node (lf 10847144912193109418018) (lf 141300197728441) (lf 7181459523) (lf 3227975)) (node (lf 15906250925) (lf 58829979623499) (lf 139104396091627) (lf 3441023))) (node (node (node (lf 117108525670547) (lf 123159530176596) (lf 117108525670547) (lf 117108525670547)) (lf 104465886920854) (lf 52232641470487) (lf 138554170359994)) (node (lf 12819095703) (lf 106115557138589) (lf 139103322218701) (lf 3457315)) (node (lf 26940786663461) (lf 13624713411) (lf 1071984270166769830) (lf 3375457)) (node (lf 11879702695) (lf 14027432139) (lf 7584210991) (lf 136350717116456))) (node (node (node (lf 2214780949) (lf 126458467762266) (lf 2214780949) (lf 2214780949)) (lf 66524279119913) (lf 712777) (lf 25636487230)) (node (lf 2885984291) (lf 4228341807) (lf 105784551419033653416149022) (lf 3178801)) (node (lf 8560081976655523119240) (lf 56630687899719) (lf 132506789404873) (lf 3285391)) (node (lf 11216124826914795126824) (lf 7449862223) (lf 1080995317913600174) (lf 102266795671606)))) (node (node (node (node (lf 147339658756124) (lf 126456320278586) (lf 147339658756124) (lf 147339658756124)) (lf 1482805) (lf 132505178595533) (lf 141303419314385)) (node (node (lf 1946378261) (lf 138554572243056) (lf 1946378261) (lf 1946378261)) (lf 34638710399019) (lf 12765570287955624935450) (lf 3162371)) (node (lf 98967322140834) (lf 11806208975238779568160) (lf 141302345490593) (lf 3277119)) (node (lf 3288703013) (lf 128106595147973) (lf 13355938164155175485482) (lf 3187075))) (node (node (node (lf 5570256915) (lf 116561655005256) (lf 5570256915) (lf 5570256915)) (lf 11437260579666835947558) (lf 6107586627) (lf 141303956185273)) (node (lf 6375612447) (lf 68723839311925) (lf 68725987057741) (lf 3326221)) (node (lf 100617059377319) (lf 7121298999747529801888) (lf 61029942616103) (lf 3178833)) (node (lf 8707709976289488486564) (lf 58829979607107) (lf 139104127639725) (lf 100066832859176))) (node (node (node (lf 116558702747794) (lf 131955623329876) (lf 116558702747794) (lf 116558702747794)) (lf 3825655861) (lf 14899929238) (lf 208915598770236)) (node (lf 1318945) (lf 139100905971885) (lf 9298167940976811278492) (lf 3309861)) (node (lf 89464347826474012186542088) (lf 1459212463857270853) (lf 1908841) (lf 3195235)) (node (lf 12819226795) (lf 14832771277) (lf 7449960495) (lf 105565196386356))) (node (node (node (lf 172041) (lf 126458870415456) (lf 172041) (lf 172041)) (lf 8120705081) (lf 794709) (lf 210014103650366)) (node (lf 87650737709102135901454371) (lf 96111964126363120197550110) (lf 123710025162959) (lf 3375413)) (node (lf 10994520702001000833058) (lf 12027664488512367419458) (lf 128108608430249) (lf 3408241)) (node (lf 106114751783081) (lf 14966989007) (lf 62129856946281) (lf 117659958689846)))) (node (node (node (node (lf 13691617436) (lf 138550948364346) (lf 13691617436) (lf 13691617436)) (lf 11363464594523139899412) (lf 123709085556937) (lf 9445818464107210014896)) (node (lf 6241361941) (lf 11584834534455804051498) (lf 14832853195) (lf 3227907)) (node (lf 30239321546787) (lf 106115691421857) (lf 1013431976714698912) (lf 3440961)) (node (lf 7315234853) (lf 1044949476249747652) (lf 68727060930667) (lf 3416479))) (node (node (node (lf 84672462880915) (lf 1638472) (lf 84672462880915) (lf 84672462880915)) (lf 11437260579116744491030) (lf 12544200348022960848916) (lf 16712007864)) (node (lf 6375858207) (lf 68723570810909) (lf 105180088500219139439820828) (lf 3260687)) (node (lf 127005338427555) (lf 9445602264933327044768) (lf 13208337187768711561254) (lf 3424597)) (node (lf 7449485359) (lf 1053955576194228418) (lf 1135039063399415980) (lf 116559507521576))) (node (node (node (lf 5838921751) (lf 1753174) (lf 5838921751) (lf 5838921751)) (lf 66524816023607) (lf 6510272597) (lf 17249050861)) (node (lf 6510092321) (lf 1564735) (lf 6510338135) (lf 3424553)) (node (lf 101716168335525) (lf 117111747322053) (lf 66527500755017) (lf 3539303)) (node (lf 16040583343) (lf 8707854109071898132676) (lf 132507192090855) (lf 119858847760436))) (node (node (node (lf 50031738724379) (lf 138553498501216) (lf 50031738724379) (lf 50031738724379)) (lf 136901614297269) (lf 8120967241) (lf 141304224686305)) (node (lf 93469629776035) (lf 106115691372719) (lf 1008928926708908190) (lf 3522869)) (node (lf 129204361732267) (lf 127007486189767) (lf 136904835670185) (lf 3359091)) (node (lf 132504104607917) (lf 14966972615) (lf 13577312605488510992464) (lf 126456051843126))))) (node (node (node (node (node (lf 1335443) (lf 105565599039546) (lf 1335443) (lf 1335443)) (lf 3691421747) (lf 62128917192783) (lf 141303419363561)) (node (node (lf 87421711769747) (lf 2064508) (lf 87421711769747) (lf 87421711769747)) (lf 136902151184565) (lf 52233044189259) (lf 141303956119745)) (node (lf 1315075283132653602) (lf 864796144299327646) (lf 53332690051153) (lf 3522871)) (node (lf 1053937981860438178) (lf 127008023109831) (lf 1117024664621220008) (lf 3252619))) (node (node (node (lf 1433759) (lf 123158187999296) (lf 1433759) (lf 1433759)) (lf 103366442524836) (lf 1080987069898670284) (lf 811091)) (node (lf 10805813397) (lf 35738222026805) (lf 53332555817045) (lf 3547567)) (node (lf 56628540137507) (lf 141300197744817) (lf 7181492323) (lf 3293509)) (node (lf 15906218155) (lf 1663051) (lf 68727060930637) (lf 3359103))) (node (node (node (lf 5704687637) (lf 138551887888456) (lf 5704687637) (lf 5704687637)) (lf 104465954168998) (lf 14295793812) (lf 1925339)) (node (lf 10671579287) (lf 103916399665325) (lf 123709890928845) (lf 3195163)) (node (lf 1035927981128999074) (lf 5570650179) (lf 131407143297191) (lf 3277149)) (node (lf 7449468967) (lf 6241787981) (lf 7584211051) (lf 126455112319016))) (node (node (node (lf 118209782210711) (lf 138552827412566) (lf 118209782210711) (lf 118209782210711)) (lf 4362543157) (lf 8120967255) (lf 1153060608667254972)) (node (lf 123158188531868) (lf 4362592303) (lf 6376087583) (lf 3260715)) (node (lf 128104984289445) (lf 116561924391109) (lf 62129453998121) (lf 3178861)) (node (lf 62125695672361) (lf 6375989323) (lf 131407411994799) (lf 131953475846196)))) (node (node (node (node (lf 4899282953) (lf 119859250413626) (lf 4899282953) (lf 4899282953)) (lf 3959873587) (lf 12396644407632502292552) (lf 141303419347177)) (node (node (lf 837756402579759250) (lf 131957099724906) (lf 837756402579759250) (lf 837756402579759250)) (lf 1116998273120780456) (lf 52232909905995) (lf 1157563659344150720)) (node (lf 99517413499043) (lf 1581121) (lf 141302345490653) (lf 3522875)) (node (lf 3020251173) (lf 1646665) (lf 13355938164705535475786) (lf 3449251))) (node (node (node (lf 1204243) (lf 131954281152576) (lf 1204243) (lf 1204243)) (lf 846777897163456660) (lf 6107619411) (lf 2039929)) (node (lf 14832345237) (lf 68723570860085) (lf 68725718605901) (lf 3244301)) (node (lf 96218610196643) (lf 141300197728417) (lf 13060772241828601151522) (lf 3162443)) (node (lf 12684992677) (lf 50033081278531) (lf 132507057873101) (lf 3473791))) (node (node (node (lf 117110136283283) (lf 1736788) (lf 117110136283283) (lf 117110136283283)) (lf 1515577) (lf 12617996332616565440534) (lf 2072701)) (node (lf 14966579351) (lf 139101174472885) (lf 139103322218653) (lf 3178789)) (node (lf 31339370061863) (lf 13624729795) (lf 127558852591782) (lf 3408225)) (node (lf 12819243183) (lf 13758980293) (lf 7449960551) (lf 138549740404776))) (node (node (node (lf 188437) (lf 131956025983066) (lf 188437) (lf 188437)) (lf 8120639541) (lf 991319) (lf 25636356158)) (node (lf 6644080675) (lf 4228341791) (lf 123710025195735) (lf 3211569)) (node (lf 8560118005452542083208) (lf 56630151012419) (lf 132506789404841) (lf 3309935)) (node (lf 11216124835161333678124) (lf 100949364644900102929465414) (lf 1080995317645164718) (lf 105565330604086)))) (node (node (node (node (lf 1417373) (lf 128655343566906) (lf 1417373) (lf 1417373)) (lf 11363464596172608782372) (lf 123709085573321) (lf 141303419314353)) (node (node (lf 4093878299) (lf 138555109113976) (lf 4093878299) (lf 4093878299)) (lf 34638710399003) (lf 12765561280206010400794) (lf 3187075)) (node (lf 98967590576290) (lf 11806208975238511067168) (lf 141302345474257) (lf 3350935)) (node (lf 4094042157) (lf 110514274869385) (lf 131407411765419) (lf 3219847))) (node (node (node (lf 10134659219) (lf 117661166649416) (lf 10134659219) (lf 10134659219)) (lf 11437260579666835947542) (lf 6107586579) (lf 17181909224)) (node (lf 4228112411) (lf 68723839311917) (lf 68725987057693) (lf 3162383)) (node (lf 127005338443943) (lf 9445602264933595545776) (lf 61029808365607) (lf 3211601)) (node (lf 1433647) (lf 12175328513094859710530) (lf 139104396091597) (lf 102265856147496))) (node (node (node (lf 1237015) (lf 136353669906516) (lf 1237015) (lf 1237015)) (lf 66524279136309) (lf 14430027926) (lf 208915598639164)) (node (lf 4362346527) (lf 139100905971869) (lf 9298154428528259072156) (lf 3211559)) (node (lf 89464347826477860678582280) (lf 112713432342723) (lf 66528037642343) (lf 3408231)) (node (lf 16040452267) (lf 14832738501) (lf 7449927759) (lf 109963242962996))) (node (node (node (lf 10330428900450144256008) (lf 128657893703776) (lf 10330428900450144256008) (lf 10330428900450144256008)) (lf 8120639529) (lf 8120868937) (lf 141304224751857)) (node (lf 11208532131) (lf 106115691405495) (lf 123710025162911) (lf 3391797)) (node (lf 10994736874783114616866) (lf 118210990497987) (lf 136905372803273) (lf 3441009)) (node (lf 132503030849705) (lf 16040730831) (lf 62129856946225) (lf 119858981978166)))) (node (node (node (node (lf 385055) (lf 109964048269376) (lf 385055) (lf 385055)) (lf 11363464596172608667668) (lf 132506252353741) (lf 8892402629997261095088)) (node (lf 6241624093) (lf 11584834534455804051482) (lf 14967070923) (lf 3350935)) (node (lf 56627600613411) (lf 141300197744829) (lf 1153045214564941984) (lf 3522881)) (node (lf 7315365933) (lf 936859236700815496) (lf 62129722712141) (lf 3441021))) (node (node (node (lf 1220629) (lf 126457259802696) (lf 1220629) (lf 1220629)) (lf 105015777091751) (lf 121510330671253) (lf 140754200363192)) (node (lf 10805829787) (lf 95507501207548606221221916) (lf 123709890978005) (lf 3293455)) (node (lf 127005875298467) (lf 9445602263833815416992) (lf 13208364209366475784230) (lf 3424599)) (node (lf 3154468903) (lf 1679437) (lf 1080994218401956012) (lf 117659019165736))) (node (node (node (lf 47832446984211) (lf 126458199326806) (lf 47832446984211) (lf 47832446984211)) (lf 3825655849) (lf 5839167561) (lf 17249050845)) (node (lf 123708011454623) (lf 35738356244535) (lf 6510338127) (lf 3457321)) (node (lf 128104447402149) (lf 954875284611965122) (lf 66527500754985) (lf 3391851)) (node (lf 8781505959783715651750) (lf 5436465227) (lf 132507192090799) (lf 123157382692916))) (node (node (node (lf 50031738740763) (lf 1884262) (lf 50031738740763) (lf 50031738740763)) (lf 106115288719529) (lf 794697) (lf 141304224686273)) (node (lf 1351717) (lf 106115691372703) (lf 1008928926440472734) (lf 3359031)) (node (lf 102815948431523) (lf 127008023060679) (lf 1117024664621465800) (lf 3391859)) (node (lf 132504104607913) (lf 16040714439) (lf 13577312605488510992432) (lf 128655075131446))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x215c432845d10f5 0x11cc230885a9133 0x2124233884c9137 0x21ca44cc8991136) (w 0x220a44dc85d08ce 0x2276442887f0aae 0x227e3f8846b0fe9 0x2286233846b1075)) (q (w 0x228442d847d106d 0x228e2ab86329143 0x194c452c6a30f3d 0x22a635c8024914f) (w 0x9434c87970d71 0x49c09488ab800a 0x22b61bf84528253 0x19b2457c2b50ca9))) (q (q (w 0x16cc00e48b185d6 0x1e5439a45b38b6a 0x1ea437f45b58d6e 0x1a543ca86aa9167) (w 0x1245ac005002a 0x171429d48b78d2a 0x5434d86ac9173 0x8d245dc6b90d37)) (q (w 0x17411b48bd824a 0x1d6e3bd875a917f 0x8d429d88c18e0a 0x23163ce878a9187) (w 0xb2463c1dd0059 0xffc46348c98bc2 0xc5403682369197 0x1bd438c87030432)))) (q (q (q (w 0x1e9c3d686a90d46 0xb2c00e48cd840e 0x23460278444919f 0x234e10482af042d) (w 0x92a373c76d0dcd 0x231437b48d584fa 0x1cb63c3872c918b 0x18e246bc37f0a9d)) (q (w 0x1eb246cc2870d0a 0xda422b48db8f1e 0x237e1bf845691bb 0x1c22470c2810c75) (w 0x238e14e87098d52 0x1b62472c2810c71 0x12a432b46d98f0e 0x1e343c7877691cf))) (q (q (w 0x23ae3d487a691d3 0x23be33688ed8f12 0x18ea478c2890c79 0xb4400e48f38cf6) (w 0x1bf635386fc91eb 0xcfa47bc5c30a95 0x13ec22d48f983fe 0x23ee13c824888b7)) (q (w 0x1d5a47ec4db0cdd 0x22cc37a46a18d42 0x2406143863891ff 0x1e6a481c6870c6d) (w 0x24163c5879b8f3a 0x3e40c349078cae 0x15cc14586389213 0x24361ad84409217))))) (q (q (q (q (w 0x18b437a87a90ef9 0x1a9635286de921f 0x92236fc2a90cad 0x1d6c29d491184fa) (w 0x7fc19e49138f22 0x1aa43d3866e922b 0x1e5c36346a98dea 0x9404286b90d8f)) (q (w 0x19bc1f6866c922f 0x246e068830a9233 0x1b1248ec57d11e1 0x1a8c3c646c58f2a) (w 0x1bfc3d487188d47 0x247e1ae84408dff 0x18da29fc5cf0a7d 0x236c33649218aee))) (q (q (w 0x228c2e488ee91b7 0x1b6e45986da9247 0x1152492c5b90039 0x1e7437b492789de) (w 0x24a6143863a8def 0x1c6a1f1c3e30cd5 0x9f431d492b8dee 0x24be2b58636925b)) (q (w 0xb2498c71b0629 0xdfc2a4493383b2 0x24de26e866e926b 0x92249cc1390a95) (w 0x229437c493b85ee 0x24962db8924914b 0x16dc2dc80a70039 0x24fe4528656927b)))) (q (q (q (w 0x19aa36ec78f0db9 0x9f431e49418bae 0x25161a5838a9287 0x1b024a3c2af053d) (w 0x1d2c34fc0250d3e 0xa140ff83348d83 0x252616082268e97 0x245247cc28511f1)) (q (w 0xf841f14915850a 0x252e1b6853887c7 0xbd435e876d0e29 0x1e3c39f4715804a) (w 0x2536172866e8e7f 0x23ac3cc494f89ba 0x19b24a9c65312a3 0xbac49b495585ca))) (q (q (w 0x25662f0854892af 0x146a464c5e31191 0xdf42a4495b89ea 0x257e167822892bb) (w 0x258606080cd0675 0x220c41e85670f89 0x25961eb836492c7 0xd7a4b3c0670059)) (q (w 0x224251435f87ae 0x7426785c092d3 0xe1c4ac496b87b6 0x384267851e92b3) (w 0x25b613f8246899f 0x25be2f1813d0a95 0x249247ac2d311e9 0xf3c1b2497189a6)))))) (q (q (q (q (q (w 0x1e543974973869a 0x19c617086708e5f 0x176c35f87490edd 0x11c10c476f804a) (w 0x25de15a865692eb 0x1e3234bc697116d 0x1aac00a478d914e 0x229e2ba85488d57)) (q (w 0x9a410482a7042d 0x25e608d853a916f 0x25524bdc0450431 0x81c11b49558b9e) (w 0x22ee45d802492fb 0x1c0a34cc7970d31 0xb9446dc23511b6 0x260616f823692ff))) (q (q (w 0x17f24c1c5cf0a75 0x9f41134985881a 0x262626e866a930f 0x1c7a4c5c5cf0a71) (w 0x1c7e18a86a78d4e 0x4fc2a7498d8f62 0x264609f8552931f 0x19aa4c9c5c30cd5)) (q (w 0x7a42ff49958b8e 0x26660f48156932f 0x1eb43acc78f0eb1 0x1c0e3c787029337) (w 0x267e11a899d8f5a 0x18b429d86a10efd 0x49429d46a1824a 0xdfc2b883a29343)))) (q (q (q (w 0x237602b88dc9347 0x17144d2c5270a71 0x1e363c68632934f 0x194c4d4c9510cd5) (w 0x26b64a886569357 0x1e9e3d387a90ee5 0xabc32b49af8bfa 0x26ce2ce86529363)) (q (w 0x8da3a8c7530ea1 0x1aec01249b5933a 0x26de170866c8d77 0x18ca3bcc77b0ef1) (w 0x4cc2a549b991da 0x26f64cd866a9377 0x19aa4dfc9b90cdd 0x1d6c29c49c191da))) (q (q (w 0x1c1e39087069387 0x24ba4e2c6851251 0x270c3d749c78d0a 0x1b0e3c786c29387) (w 0x8d239ec78f0e79 0x82410b49c99182 0x1dae3ca876a9397 0x1ada4e6c34d0779)) (q (w 0x81c3f646b78f2a 0x272429c49cf8412 0x149c46149c9824a 0x1dfc31648c3824a) (w 0x83c16f82348eff 0xaa441649d184b2 0x2b402a49d3902e 0x17f24eac22b044e))))) (q (q (q (q (w 0x10342e285590b3a 0x2766068830893af 0x134e26984d10039 0x187a4edc8c5042d) (w 0x27761c483f307fe 0x18a44efc9c30cd9 0x278e4d788b093c3 0xc1618380270609)) (q (w 0xc1e06680d108a9 0x16fe00c80170b7d 0x1fba4f2c13f0499 0x22c433689e785c2) (w 0x83c175829e93d3 0x27b609c824693d7 0x16f2395c7950e55 0x1dd22ddc5bb0036))) (q (q (w 0x16f62ff86550f36 0x27be34484210c45 0xcf419b80a901c9 0x27ce152865493e3) (w 0x27d605f80a101c9 0x19aa2dac5b50049 0x31407249f78b9e 0x27ee254865293f3)) (q (w 0x1c9a4fec7a70bfd 0x1a6400247278e92 0x27fe4a889b28d33 0x26bc4c44a01932a) (w 0x12a442549af881a 0x28162ce86549407 0x18ca045c08b0019 0x1d243594a078d46)))) (q (q (q (w 0x27410c46b3802a 0x11415e82189413 0x2836270866e9417 0x283e0e481c70469) (w 0xaf415d84b50029 0x195a508c6550ca6 0x285625b8a13857a 0x924d2c36d1349)) (q (w 0x16c400e46b78d6e 0x168c00a45b18b5e 0x1e5c3568a110b4a 0x28542e980250d72) (w 0x1ae63ce875e8d5b 0x1d8a37cc78f0df1 0xd2c2a7475f8ef6 0x284612a88be8ec7))) (q (q (w 0x285e30e83f70c49 0xb6a50cc7a70cd9 0x99c18a42db8036 0x68c1014a1b81ba) (w 0x1a543ca86ce943b 0x273234ac005020e 0x1a0426749cd879e 0x14fe293853e899f)) (q (w 0x12466c2551199 0x1ac400a40058d3a 0x1abe35780148d3b 0x9200ac6b50029) (w 0x1afc01246b18d7a 0x1ad636580f4804b 0x68207ac6cd01e9 0x1c8c1a441a18dd6))))))) (q (q (q (q (q (q (w 0xd2639283488d7b 0x14ba1f7c73307dd 0x1e0c316452f8eaa 0x1b2e3be862c8d7f) (w 0x18b2366c7810c59 0x1dec07a462d8f0a 0xfbe3bd83ee81eb 0x1c3a35ec7530d79)) (q (w 0x1c840d046eb8e42 0x1c3e3d487408343 0x1b2a35ac7a90d69 0x1e7438546cb8f52) (w 0x1c863ce87428e17 0x1b32391c79d0efd 0x1e5437046cd8f1e 0x1c4e3ca87128dc3))) (q (q (w 0x1b8a368c7970da1 0x1e5c39846e38f2e 0x14be3cb852e8e4b 0x12369c7870da5) (w 0x1db434e40058f0e 0x1ac63b686b08d3b 0x1bca012c7490049 0x1c5c00a46f38e2e)) (q (w 0x1c5e0e58a1c802b 0x1cc640884a9101d 0x49411a86ff0625 0x1cce10782df04b2) (w 0x1d0606e82710631 0x1d0e16f82590625 0x194a3a4c5710c79 0x6bc08947318e62)))) (q (q (q (w 0x13c3a9c22b0452 0x1db62b286328eab 0x21923bdc019011d 0x1f823bec87b08d2) (w 0x1c3aa477f9362 0x1f7c25487dc8eab 0x1e063bf8655055e 0x11023c1c0650491)) (q (w 0x1cc23c2c447015e 0x11bc42d47318f02 0x21cc254886a8f03 0x21ca3bfc77f0f0f) (w 0x1674440478f8902 0x9c412d87b48f2b 0x1e762b288848f2f 0xe7a3bec89b0ef9))) (q (q (w 0xd741cf47a986b2 0x21ec23f88448fbb 0x120c240883a943b 0x1aa50eca1d143f) (w 0x9c27f4a21819e 0x2896175866e9447 0x1fb23cac7951105 0x163a513c807129a)) (q (w 0x26543ff4a298b8a 0x279a515ca251002 0x1fba4f3c66f144a 0x289a516c2e105d6) (w 0x149c4c14a2793ce 0x28be06e850c9307 0x3f2518c13d0aa5 0x1ed2519c1d703b6))))) (q (q (q (q (w 0x8a251ac26304ee 0x22ea51bc051059a 0xc4a203c40b080e 0xe8a51cc2df0552) (w 0x115a51dc3f507fa 0x8d251ec4470696 0x28943fd4a3f841e 0x1ecc12b87b49483)) (q (w 0x98413687d09487 0xb844144a439486 0x1ee413687d4948b 0x9cc13487b2948f) (w 0x1c941db4a47948e 0x117442e47259152 0x1cca524c84f10e6 0x15c431b473383d2))) (q (q (w 0x20604088b49497 0x22ea526c56b0c71 0x21fa527c2ef05da 0x173c4418a518ad6) (w 0x190431c8881132a 0xb843fd88290502 0x294e3378a250cd6 0xb8452ac2a71435)) (q (w 0x2966234885c94af 0xffc1c44a5b90e6 0x1c8c3d5866a94bb 0x8da52fc5270b9e) (w 0x9941894a6185d6 0x267451f4a6383d2 0x28941758253024a 0x299e35387b094cb)))) (q (q (q (w 0x117622e84651069 0x1174426845f1075 0xedc39786aa88bb 0x14a41e083df00fa) (w 0x1b34248849314be 0x223c2068840876f 0x207c14087f08e5f 0x10d403f88aa94d3)) (q (w 0x4944c14a6b886e 0xa9c0f4874094db 0x55c075812c8e83 0x41410b40eb82b2) (w 0x7a41894a6f8556 0x1f34531889294e3 0x100406784fc94e7 0x29d645688df126a))) (q (q (w 0x8624e0c9c10c65 0x47c4554a77854e 0x40407a4a798246 0x174435d800502e6) (w 0x10dc21a8a790a76 0x1d6c10485270e46 0x5ce21a872281eb 0x11f441e4a7b8a5a)) (q (w 0x29fe2b4883c94fb 0x220c43f856d14e9 0x23ac33589950b9e 0x2a0613686330f12) (w 0x15542af8a7510fd 0x21aa540ca7d1502 0x2a065408a8389b6 0x1fec14087411051)))))) (q (q (q (q (q (w 0x15c4441887f14ca 0x1a9c23f883d0aee 0x294c31b863b0f62 0x22123a0ca81110a) (w 0x171c2fe4a538c6e 0x2a0c3a04a81881a 0x1d063e28a5b110e 0x221c542c6411101)) (q (w 0x26fa3a0c741150f 0x124dfc2e104e6 0x1d043f04a89886e 0x136402b84548e83) (w 0x1d063a088729517 0x22c2537c20914dd 0x17742a44a8d8b8e 0x245e0e18916951f))) (q (q (w 0x2a463d886a714ad 0x1d04549c643110d 0x86401f84448e83 0x221254bc6f9152b) (w 0xc40424a9984da 0x1b1c37181770542 0x16441e285949537 0x86404a829e953b)) (q (w 0x2a86062833a953f 0x862551c6d3020d 0x12610482ad0092 0x11c50d892b0431) (w 0x17f40f184069437 0x171c4174aa58bfe 0x171c4404aa7905a 0x17244154aa99106)))) (q (q (q (w 0x2ab615388289557 0xb2557c3770019 0x13e40164ab1870e 0x286e1538a1a9567) (w 0x13e455ac2fd0059 0x8dc545866e956f 0x61255cc7010f56 0x173c43b418581f6)) (q (w 0x2af62b689349577 0x2afe3f285c70fcd 0x1afa560c1770541 0x10c0424ac38eb6) (w 0x2b1610480490432 0x1e6437c8709053e 0x1bd2563c2090f3e 0x238e537819311c6))) (q (q (w 0x195425c84bb0d56 0x1adc3648ac71362 0x2b1e10482af0d62 0x12e456286c50d55) (w 0x12453789b1053e 0x1eac37c879b0e16 0xabc56389190f5a 0x11d44394ac58412)) (q (w 0xc436480849593 0x82453782190d3a 0x22d608088b49597 0x137c0bb86ad0cd5) (w 0x1acc15088a90dd2 0x29bc56581010d36 0xbbc10482af1396 0x26c425a8a1505da))))) (q (q (q (q (w 0x2212566c7ad0e1a 0x1e7c5664acf8902 0x14cc29b8152959b 0x400186cb0a5e) (w 0x6641508085006a 0x1a6c35681050326 0x285417682ef0412 0x26c425a82af0caa)) (q (w 0xbbc35888a90d92 0x1da42d5452f85da 0x16340bb45338d66 0x168c296858e8a6f) (w 0x1434d8a9b0756 0x137c33486bb1152 0xbb41778209055e 0x200449787fc8757))) (q (q (w 0x29a4490882e8b1b 0x16362c6863b0502 0x121429789410b96 0x11fc33582e105d6) (w 0x1bec37a85050d4a 0x1e7c3d68acd1362 0x2a6a297c4850e1a 0x101c454858d0b9e)) (q (w 0xeac286866b07c6 0x1d7c38488eb0ea2 0x26c43d087990f46 0x1044278445094a) (w 0xfc505847f00e6 0x272c53782190202 0x824157852f0df2 0xbb417582ef090a)))) (q (q (q (w 0x1892297cacf05c2 0x9ac2974a6983fa 0x14be3e28ac90e82 0x16aa471c20911c5) (w 0xa7a566c5d50b9a 0x1eac37c870b1596 0x1da4566866d0f5a 0x238c34d86b31152)) (q (w 0xabc4d88655096a 0x2b3626f84e10412 0xa743368041122d 0x1c244758219053e) (w 0x245e3cf87990df2 0x138410482af159a 0x22945054ad189be 0x1e6c55c4ad3942a))) (q (q (w 0x1be43848a9e95ab 0x2a7e50a879f0f32 0x1e644758ad10cdd 0x8241578a9e95af) (w 0x1eb2566cacd153f 0x1294566866f152e 0x2b5c10482af1362 0x2a5e4278485153e)) (q (w 0x93c136863b1109 0x14144d84a97952e 0xabc27084df122e 0x5da48bca9f0412) (w 0x2a8c3574ad7803e 0x63c07684b515b3 0x1c2c4e589b1053a 0x1eb43d586f90f36)))))))) (q (q (q (q (q (q (q (w 0xabc54f89170cde 0x18ec3e649178412 0x245c1278a9f84de 0x12143a0852f152e) (w 0x1a743a3452f9592 0x1be438644bd897a 0x26404e829f0432 0x19541e588e3097a)) (q (w 0x27610482af1362 0x14da297c52f10e5 0xcc15087230382 0x2dc56540338062) (w 0x1d1e4a8866e8e1b 0x238e25484db1362 0x245e3fb88e11049 0xeda54bc2e105d6))) (q (q (w 0x22a42c68699086a 0x1cc28683e3080e 0x1d44569804108fe 0x1e643d1870f11d6) (w 0x12a426d89b10f3e 0x29bc10c8101152e 0xbbc10482af1396 0x2b3c17082ed05d6)) (q (w 0x26c42548916876f 0x2b3c1db86fd0f4a 0x21aa1dbc2eb05c2 0x14bc3a083b711c6) (w 0xce3858032876f 0x23ac14f84890cdd 0xf8e3c587890e16 0x1f0a1dbc3b710e5)))) (q (q (q (w 0x23843e644078902 0xb843da87b9080e 0x1f0c3e088e305d6 0xede2978741076e) (w 0xeda203c4b31405 0xedc1278a9f04d6 0xea61d48490876f 0x14be15480dd0629)) (q (w 0x14ba1dbc3b70fc1 0x83c530458d85c2 0xbbc17688a88e83 0x19540c9829c922f) (w 0xff40164a038562 0x286e1048a1a94c3 0x25ee10482ad12f5 0x5da54bc475109d))) (q (q (w 0x2b6e4548a9f8dc6 0x282256ec3cb0d35 0x21aa504c209055a 0xe40294adf8c86) (w 0x4ec1234ae18146 0x2b960a0855295c7 0x2b9e24983c30931 0x17962f285e70059)) (q (w 0x167e204859f0bf9 0x1bf42b487930c65 0x2bae17588be95d3 0x32576c6e102ed) (w 0xbf45584aef870a 0x2b3e567887295e3 0xef2482c9051361 0x643238af387f2))))) (q (q (q (q (w 0x2b84029834b0946 0xd8257ac4450882 0x20a257bc34b072a 0xfcc2134af99522) (w 0x2bf6170866e95f7 0x1a6a531c2a714c5 0x2bfe135897b14de 0x17342e38a9b1151)) (q (w 0x25408080b909b6 0xa7c337866d1232 0x23ac10c89cb14de 0x1c6c38c86f90e16) (w 0x9940f483130e3a 0x220c41482e1054e 0x221c104867b0cee 0x2c063e28acf076e))) (q (q (w 0x21fa50dc2671435 0x1d244418b038b92 0x2c1e23f883c960b 0x2654584c6471101) (w 0x5da585c6851106 0x2c22586c2a10202 0x220c15786550b3a 0x2c0458587ab0f36)) (q (w 0x2c2656783b70d0a 0x1dfa585c47f1085 0xa0452087ab0f36 0x19ac5828b068eff) (w 0xfc25284449483 0x1be43cd82191362 0x1dfc52087ad0f56 0x1a14157820904d6)))) (q (q (q (w 0x12d42d48a4e8eff 0xa4c4d88a150e62 0x2c243bf83b68e63 0x2c2a3bfcacf1602) (w 0x13140298447072a 0xa04032863d15ea 0x114c22a82eb1002 0x136c26c886315a2)) (q (w 0x8241358ad309ba 0x111401b8af49483 0x4041d54af588aa 0x1de43004b058082) (w 0x2bfc0f385a90df6 0x141c584c917149e 0x9ac56984df096a 0xeaa585c6690412))) (q (q (w 0x29bc020810109b6 0x1d7c384821911a6 0x1e7c3d087990df2 0x2b4c1578b0b1362) (w 0x5da1d5c26b0412 0x23ac33685cd0b8e 0x40404286c90dce 0x29bc14f829d0082)) (q (w 0x1be4384821911a6 0xeac566879f0f32 0x8241358ad31482 0x138426d8685055e) (w 0x1b9e2aa863c8757 0x29060f385a90bfd 0x2bfc53785a71549 0xa0437c87790dce)))))) (q (q (q (q (q (w 0x245c3fb879f0f42 0x2b4417586690e62 0x1384104826b15a6 0xeac43784db09be) (w 0xedc342877f09b6 0x25021d5cacf1602 0xdae2eb836b1386 0x13865228af90cdd)) (q (w 0x9ac56984db15a1 0x138452287318412 0x2c321d5cb010756 0x1c2c270c8d30e1a) (w 0x19ac3d687ab0df2 0x293c35985cb0dd2 0x12a442a859d0b52 0x26c432a84b50966))) (q (q (w 0x9ac56982ed055e 0x11c427470d8412 0x1e7c37c82190eff 0xabc104826b0e1a) (w 0x141c58488548e1b 0x19a426f84b50966 0x141e104826b15a6 0x234c10c8a6f1609)) (q (w 0x1e6437c875f0e12 0x141c4d8879f0f42 0x9ac56984db055e 0x229410c45078412) (w 0x1a14283870c8cd3 0x1c3613589748a0f 0x12cc4d8879f0df2 0xb84283882110df)))) (q (q (q (w 0x2b5a283c2af0412 0x16743598acb0dd2 0xa7442a8101096a 0x29bc4d88655053e) (w 0x1e6c385870d11a6 0xabc3d687ab0df2 0x270e135820915a6 0x19ba552c8a51361)) (q (w 0x238e47189c30e62 0x20843988a910cdd 0x1a14157820910de 0xedc1d5850711c6) (w 0xeae3e28b01159e 0xede45485c7153d 0x19b408080b90386 0xeac43945079232))) (q (q (w 0x1cc62d385fc8757 0x1ba4157820909c1 0x1be410c44e18d66 0x3ce079853690df) (w 0x1c8424c86270b29 0x130c22244998d72 0x238e1d587e08a6f 0x270e1a683cf06c1)) (q (w 0x47e295811f0a75 0x2ad2295c125147d 0x6540f74a9185fe 0x320f7c15702aa) (w 0x16a432a4a9f80ca 0x32566c2b1156b 0x195a568c02d15c6 0x12de25b8ad38566))))) (q (q (q (q (w 0x18f256bc2710b19 0xa9c5394af98ad6 0xa9c5384a739062 0xa7c283829c94e3) (w 0x1c2c4758a6f1396 0x1c7438d87190df2 0x2bfe3b688848a0f 0x20c2580c4e315bd)) (q (w 0x225a582c26d04ca 0x26fa584c8470906 0x224c41788430ad2 0x2c36241881e9617) (w 0x19ba4dfc565137e 0x2c3e1708a7114ce 0x2c2c58789bf1061 0x29ec04249bf960a))) (q (q (w 0x1a6437486c902ee 0x70c01286b11152 0x40405c8031012a 0xa7c14e89190cda) (w 0x23ac53788b70432 0x1e2c3c486f70e16 0xb8415385690c66 0x824449882f1086)) (q (w 0xb845864025960a 0x1ac45388b0c8d63 0x1ac63b687930d4e 0x71c1dbc0b9076d) (w 0xa7448c866d0202 0x5640ab8a6f053e 0x1b7437c870b11d6 0x29cc38e871b0e32)))) (q (q (q (w 0xa9c0f48567001e 0x1ac4418884505c2 0x26fc0128b050412 0x23ac4ca8a84804b) (w 0x71e136876d0f12 0x79c0b885a10341 0x1ce20b8c2ab020a 0x22120d0c40f002a)) (q (w 0x220c44381c7838e 0x16862e3866c83cf 0x21fc27284e701e9 0x21744568adf150a) (w 0x132422240f589b2 0x1e2c2b280f48d63 0x2c04136876d0f22 0x79c4418885110e))) (q (q (w 0x79e053852481eb 0xbb42b2c5cd0cd9 0x11de23b884e9087 0x1ac422a806500a5) (w 0x11dc41e4893899e 0x21743fd889308ef 0x2c0454285c71162 0x9b43b6878911d6)) (q (w 0xa54336489389b2 0x71c4498884937f 0x3d44418b0911c6 0x141e2838a70838f) (w 0x9607a81c70049 0x3d627b84f50059 0x2222012c0250f89 0x71e33589950b92))))))) (q (q (q (q (q (q (w 0x238443f8a650ff5 0x2202449c6871496 0x94c45f4a65932a 0x238410487fb05d6) (w 0x249c53d886a94e7 0x15c02c811d0d2e 0xbac11b8a3f0d56 0x1fec2cf826b12f6)) (q (w 0x171c0b8883d10ba 0x8244708a731102 0x1de432088930d0e 0x1ebc3d886f90e06) (w 0x190453287ad0f56 0x220c443889312c6 0x2c3a0b8c02511c6 0x220c414889384ca))) (q (q (w 0x190c3fb417182e2 0x22c42e38a8494cb 0x2a1429688aa94e7 0x17c090811d0d9a) (w 0x1c0c11b8a3f089a 0x29941758a730f5a 0x82427584e909c6 0x48636084ec80bf)) (q (w 0x1a1c4708a730ff5 0x13a623c884e889b 0x15c26c845510b9 0x11343d68703046e) (w 0x23843fd82eb00be 0x1fec12982090d0e 0x17e441868711c2 0xd82226c4bf0889)))) (q (q (q (w 0x131c57b44ed8696 0x221a296c445088e 0xfc358405f80be 0x82441482a70432) (w 0x20a4153870c8d83 0x1b0610486c1109e 0x29c2532c24f0c75 0x1bdc38d882905c2)) (q (w 0x220c33c8a650d82 0xa9c13285068d83 0x1b0444a883305c2 0x824471817100be) (w 0x2bfa012c7c5004a 0x124202fc6fd0f26 0x293a0b8c7990e1e 0x293a283c4af0962))) (q (q (w 0x26c432a8a090b4e 0xabc3b6878b0f36 0x2bfa360c5cb14de 0x19bc3d686a31532) (w 0x23ac360866a94e3 0x17c442876d0f12 0x944418a711532 0x1b842448ac080bf)) (q (w 0x82415786ab09c2 0x2e456546c19412 0x404360829f07c6 0x210c50485a70b3a) (w 0x26c432a8acd042e 0x1e6c37b870b11d6 0x9b43b6878b0f12 0x220c44282af0412))))) (q (q (q (q (w 0x246405c8ac687c7 0x1c24475829f1086 0x210a05cc2af0412 0x1a6c37588a90f62) (w 0x122425784b1053e 0xabc10489b1159a 0x17a360c4e709ca 0x54a02fc02507c6)) (q (w 0x17d456d810101e2 0xa8433585cb0bee 0x1bd4352870911d6 0x82450480990df6) (w 0x23820a9c2ed05de 0x1d40ab43e38d0e 0xfbc09685f90bf6 0xebc36683450a52))) (q (q (w 0x4040198005086a 0x1c2c469821909c2 0x1eac3d786dd0df2 0x1b64374866b0f5a) (w 0x293c35786b30b96 0xbac176820902a6 0x16742d389b1159a 0xea2019c2af0caa)) (q (w 0x2a6c34c84af14d6 0xa8404a80310d36 0x172c45486e302ee 0x29bc33589950202) (w 0x1c3c47588d30432 0x1e7c3cc86f90e12 0xbbc15782090066 0x1a1c414403385da)))) (q (q (q (w 0x4b64498a6500eb 0x18da019c8830066 0x3c207407580ea 0x1d42aa860302ae) (w 0x8c2e681e3037e 0x1a6c374873702ee 0x26436e85030d66 0x4b437c88d30202)) (q (w 0xa7414f85a70b3a 0x1de44d88655159a 0x1eac3d7879b0e16 0x224c019866f0f5a) (w 0xce15782091106 0x1d641083e30fe5 0x4b641283e30fed 0x291434388e10ff5))) (q (q (w 0x254404e415385d6 0x2720f1c4e51232 0x4041db409d8d82 0xa7414f88430cda) (w 0x1c2447588d314de 0xd163cf87990df2 0x82428181e3013a 0x1394562409d855e)) (q (w 0x1c320f1c0210046 0xea604e82af0412 0x2e64d884ad0171 0x27405c86f50751) (w 0xabc10481e3068a 0x220c0a9826b013a 0x94471805f0066 0xce0778106804b)))))) (q (q (q (q (q (w 0x17e076818f02ed 0x1f1204ec8c50431 0x2b7c44340b9804a 0x54e2e98a8681df) (w 0x12520bbc7ad0cd6 0x176c1d685930796 0x40435a8a7903c7 0x189c21b84350d32)) (q (w 0x293c34f877115ce 0x1e240778177122e 0xbb417785f30412 0xa5414b82ab055a) (w 0x1eb433587610e8a 0x1dc431381e282ef 0x54c527869f15ce 0x5dc319855f01de))) (q (q (w 0x9b417682ef0be6 0xa5414b82ab055a 0x1eb433587610e8a 0xcec309852482a7) (w 0x24d442e4177814e 0x12620f1c87f107a 0x177444843458766 0x293a1d4ca85111a)) (q (w 0xea424c8345075a 0xd162e1866b0f56 0x3bc1a2846f03c5 0x18cc2aa85690abe) (w 0xa5c14a81530d46 0x3be13682ad0556 0x221a0a9c1fd0c41 0xa5610c803f0d62)))) (q (q (q (w 0x9b4104878b0dee 0x1eb437c8294852f 0x157c0f185c30cd6 0x18cc23784830aaa) (w 0x238c1368209052e 0xa5620085f083c7 0x2e407781e3109d 0x78e3c5863281df)) (q (w 0x1ac428f893d0ccd 0x1364443867d0992 0x862155c2a5052f 0x23d401f881f15d2) (w 0x146c210841f088a 0x221c136867d0992 0xb8410482ab052e 0x238c077884f09b2))) (q (q (w 0x5dc49240ef8172 0x14a0bbc67d0cce 0xcac1248297806e 0x23d4169841f0a4a) (w 0x19f4264844502ee 0x225c42b88031062 0xb7405c88e301de 0x124a077c2e105d6)) (q (w 0x107c2924177885a 0xab623d88848557 0x138c42e40ef81de 0x133447a8820868b) (w 0x139433543a98992 0xece3088524875f 0x199c4928637014e 0x1a0c03a86b10992))))) (q (q (q (q (w 0x2a7414d849680eb 0x12434d84ab075a 0x1d8448b8a6514de 0x1b3427286f50e8a) (w 0x149c2e78a5f0d96 0x190409687ff085a 0x82447087fd0c86 0x1a0c49782e105d6)) (q (w 0x1d4024c2e11052 0x18ea03ac2e105d6 0x23d420f85250656 0xb841d488290d06) (w 0x3bc443804900ea 0x2512024c0b911c6 0x256a03ac45707fa 0x15a431940ef8836))) (q (q (w 0xa6e1048a94825b 0x22121d4c26b055e 0x186c2aa83ad8c66 0x19ac32a85c30b36) (w 0x1bf447587a50f26 0x146c26c83a90dea 0x10841358689055e 0x21fc1bf885c8753)) (q (w 0x15542af846f0746 0x9ac35188850c66 0x12943cf89b0876f 0xea621083a9076e) (w 0xabc135829b109d 0xede096883c8537 0x9ac37e8793110a 0x129448283b687df)))) (q (q (q (w 0xea41f7829b110a 0x1241358011109e 0x1f72024c8e30172 0x20f214dc01d14c2) (w 0x12441443a98906 0x17742a5404985c2 0x1261568048876f 0x22e2156c4e51281)) (q (w 0x28dc46743ef8a4e 0xfac05e88a8892f 0x12ae06380688933 0x91a24cc69b0931) (w 0x31407144cd84fa 0xae406d8318818b 0x6fc078817489c3 0x17f447486328ad3))) (q (q (w 0xe361a5838c8b27 0x18b22fac4210745 0xb5c00e45f78e0e 0xdcc45545f985aa) (w 0x15dc1d2437386e2 0x6400b85c08bf7 0x18b636587988b83 0xe9234fc57d0c79)) (q (w 0x269a35ac3a115f6 0x7a43a146c186da 0x1bae2e485bc8dc7 0x2af237dc6871251) (w 0xb9411a46fd8bba 0xbc4507866c8e1b 0x1d0e2e1867285e3 0x1a862e285270d41))))))))) (q (q (q (q (q (q (q (q (w 0x1d162fe83910a71 0x49413089130ed9 0x1a7438882be8edb 0x1c1e3838238857f) (w 0x8da388c4b90ca5 0x2ad202dc2f300b6 0x2ec33747718576 0x1ada05dc2f3046e)) (q (w 0x50c2a942f38ba6 0x22e633486549127 0x231634285770c7d 0x146a474c5730c79) (w 0x22d2482c4d9080a 0xad418948b5820a 0x85c11a814d1227 0x1ec437c87030d4e))) (q (q (w 0xb9410382510f5a 0x129428f414d856a 0x24f60ee830a922f 0x26c24adc3eb0a71) (w 0x65418949a78966 0x26c6341892e832b 0xc4a507c4ad0cad 0x1c6a0e2c1c50372)) (q (w 0xad42de4a4f8f36 0x7640a24a6183d2 0x29ae0e7820294cb 0x2d605980b50cdd) (w 0x22ea537c4e30cdd 0x106c30d4a7185d2 0x29e62e7866c94e7 0x11615e8045043d)))) (q (q (q (w 0x2652543c0670499 0x2a944694a9589c6 0x2a6e2bc863e9533 0x278a54ec0670491) (w 0xa24089440d881a 0x18ca4f1c229045a 0x276e12b820713b6 0x8a2552c0a70675)) (q (w 0x2ad61678321014e 0x19aa052c0a5011d 0xf641b04ac189c6 0x217c295880c958b) (w 0x14a563c8bf0a57 0x94411a4acb815a 0x1440484adb840e 0x1a242924ae7809e))) (q (q (w 0x6f44544ae98842 0x6f63368919016a 0x1a257dc1ff0c49 0x2bfe45688df019e) (w 0xaec17a87130d55 0x7f419b42f5855e 0x4dc2a547138d0a 0x2c16210851a9603)) (q (w 0x152422985e301e9 0x187a584c56d06fe 0x23a2a8c551039a 0x128c32580bf0142) (w 0x10d621a8a889617 0x2c61ed80b10039 0x77418680290bd9 0x2c3614480109513))))) (q (q (q (q (w 0x195c2d382b30d55 0x15cc47842b38ca6 0x15960dd8564961f 0x72588c1b30039) (w 0x2c42589c2c70592 0x2c461158227015a 0x2bc1af800900a9 0x92c532824886bf)) (q (w 0x2c5e3538312962b 0x2c663f68a6d102d 0x18e62bc82830c71 0x1fb258dc1ff0c39) (w 0x9e41144b1d8552 0x72c4848226963f 0x29c15183350c92 0x9e400b8b1f0146))) (q (q (w 0xe341d241cb85ee 0x1c0445f438d8746 0x2c7e1078ac29213 0x26ca590c99b0cd9) (w 0x275c25987750f36 0x1d6c3d789889647 0x9340b28248964b 0x2ca60cc8312964f)) (q (w 0x2cae115803713a9 0x17f24c9c8eb1325 0x19521f0c3e107da 0x9fc4f643ed8552) (w 0x2cbe25d8656965b 0x3c4cc4b318572 0x12c4257869a9333 0xad410382189667)))) (q (q (q (w 0x2cde04d8314966b 0x25324a7c7ad129d 0x3dc0894b3989b6 0x2c5259ec2471677) (w 0x26b43364b3f80d6 0x2d0e00480529683 0x28425a2c92900a5 0x1b6c0aa4a11840e)) (q (w 0x81c11c41558472 0x2d1e00583648db7 0x2d2600380f713a9 0xc5418c81bb03d9) (w 0x2d2e09882468377 0x1d7207cc0f90225 0x46c47b47078e0e 0x111401b84548ebb))) (q (q (w 0x2d36157865491ef 0x253226fc4df1281 0x1b8a5a7c2e5119a 0x95410c46e38552) (w 0xabc45c4b51808e 0x2a062b38a8096a7 0x275459580071629 0x2d5600380529657)) (q (w 0x28fa5abc4dd1329 0x25740164b5985d6 0x12ae01d84aa92bb 0x3ca0c2c1d30309) (w 0x156436040f38326 0x1566293898a8327 0x1db205cc2150171 0x52c02446c18abe)))))) (q (q (q (q (q (w 0xbd615e82f48093 0x17a62f4802b0bd5 0x921d5c2150755 0x156c35040258296) (w 0x12610a80488bd7 0x115217ac2b505e9 0x76c01646a180ce 0x262e06688ca8edb)) (q (w 0x91a5adcb231101 0xf342134b5d826a 0x12b44344b5f87e2 0x14ba203c407109a) (w 0x1f443e9825b05be 0xec04748698faa 0x18b6316865296c3 0x1f424c0c2511301))) (q (q (w 0x91a5b1c7d3041e 0x1dba5b2c1410502 0x19ac24881c907d2 0x2d9e475870f0cde) (w 0x2da61f6895115f9 0x19d25b5c4f10059 0x152a5b6c7230f56 0x25441f64b6f8282)) (q (w 0x2dce3e98b71936e 0x18825bac13512d9 0x144e28980e10b62 0x8f6175820f0479) (w 0x18925bbc0630019 0x3c45764b798af6 0x2642ce86ab038a 0x28fc14f829d0796)))) (q (q (q (w 0x83c36f83ed159a 0x1e2c385879b0552 0x1e4c35387891166 0x2bb62e787e4838b) (w 0x38a5bdc37b08a5 0x31c5b04b7d814e 0x2dfe004806a96c3 0x235a5c0c0650499)) (q (w 0x15cc2a548d78aea 0xfe41a783ba9707 0xa2c3428a9a970b 0x4942b0853c9537) (w 0x1ebc2e489888a7b 0x132c00e4b878eb6 0xdc0344b89898e 0x152a5c6c4551717))) (q (q (w 0x262e125854f1316 0x18ca5c7c6831241 0xf5421241c5838a 0x7125c8c51f0a46) (w 0xb9441741c584ba 0xff420089909727 0x2e5e0d8822c972b 0x131626284c10039)) (q (w 0x15b42f0837d0a99 0x2e6e0cf82be9733 0x2e763e2855f10fd 0x964108811d0e19) (w 0x6560cd81948423 0x89a0cdc19f1651 0xb0c00e419f851e 0x185428f42c3858a))))) (q (q (q (q (w 0x71616f81c4858b 0x1adc4548b330565 0x2b34337891909ce 0x23ac421878b0f36) (w 0x1adc15946158f12 0x141e1778acd0a0e 0x185428385cb075d 0x1e243cd88eb1086)) (q (w 0x1a6c0de45078f16 0xc4c25784b10336 0x1b7c1f6819b862a 0x153a30ac2a905c2) (w 0x89a421c54b14ba 0x1e6c4734a5d821a 0x2cce3cd86de9653 0x260a5cfc4cb0b61))) (q (q (w 0x91a4dec5cf137a 0x4c40064ba18282 0x1494062851a9747 0x9d413187ee818b) (w 0x2e9e141863c974b 0xa0c0084ba98afa 0x2eb634289209757 0x2ebe189892b042d)) (q (w 0xc544bb80d5122d 0x245e15a871d0f3e 0x6640de809b15b9 0x244c18a88af12ee) (w 0xad438e879f0f5a 0x6f616688ce8333 0xbca166c1390495 0x7dc30f42f38baa)))) (q (q (q (w 0x15d42a648cf8bbe 0x2ec60d4820095bb 0x25762a5814112b9 0x44a5d9c79b13f5) (w 0x27564ea8055002e 0x6405384250a39 0x2ede13d8b5c976b 0xaa42978b290e35)) (q (w 0x2ee613d82cc9653 0x27b25ddc0a901c5 0x2c5c3d24bbd84f6 0x2efe36986ae962f) (w 0x6560ca81e502b1 0x79645683f50f51 0x9fc2b7898b1659 0x9fc1664bc18272))) (q (q (w 0x149427a8424859b 0x2bc617f8af09787 0x11025e2c2b50629 0x1e140294bc78a1e) (w 0x5045c04bc9888e 0x29fc3e24bcb805a 0x2f362ce8a6094ff 0x20256ec37f15b9)) (q (w 0xf4c212407d80fa 0xf4c1eb85248103 0xaae34482aa979f 0x174609185d10a75) (w 0x14725e8c4fb0059 0x1a242268bd396fa 0x2f5625f8b050842 0x194c2fe83c70979))))))) (q (q (q (q (q (q (w 0x65e0cb84bc97af 0x21ca5ecc4b310e5 0x171c4d74bdb89ba 0x2f7e47581c697bb) (w 0x21fa5f0cbdb10b9 0x21fa5f1c8810a4e 0x223a5f2c881137a 0x64a5f3c88b137a)) (q (w 0x224443e888d170e 0x137443c4be990ce 0x137442f4beb90c6 0x64c41e4bed90ea) (w 0x1d64440885d10fe 0x71e44181c70f5a 0x2fa64238be91129 0x21fa52ec28914b9))) (q (q (w 0x19b45f7c8810b9e 0x1e245f9c8eb17e3 0x290c3194bf58c66 0x2fde1b685589487) (w 0x220442e887f107a 0x1eb45fdc75917f3 0x22625ffc66f17fb 0x128c600c4f909e2)) (q (w 0x2c1b28019011e 0x192c0148973000e 0x2f665ec884e9807 0x1eac3cd8c058ca6) (w 0x301e44387950cde 0x2384251868709b2 0x30262bb86470c86 0x23c18683091806)))) (q (q (q (w 0xd944b983630032 0xa4005800705ba 0x114a601c64b0056 0x10ac4054c0b872a) (w 0x9e41134c0d901a 0x1b02608c1bd181f 0x14ea360c5c50a4e 0xca428e4c138a4e)) (q (w 0x64c3eb43298a36 0x30563f187db0fca 0x251a60bc00b06c1 0x15545ff49478412) (w 0x22444de888c9833 0x13e45ca8c189837 0x23c251864709b2 0xb741b08019079e))) (q (q (w 0xac186800b000e 0x114a60cc0290c96 0x119443d4af595ea 0x2116450884510ca) (w 0x305243dc8e31039 0x1f6c3ef87e7170e 0x28c04748a18fc6 0x2e541fd84a28147)) (q (w 0x43c00e4b879322 0x20425cacc1100a2 0x2214471880d08ce 0x119c3448b0488cf) (w 0x1ac1254c158af6 0x3076003813104fe 0x204a60acc150b01 0x30541f18c1f91c6))))) (q (q (q (q (w 0x11145ca8453183a 0x13c460e8c1e982b 0x2e1c5ca8c1509f2 0xa400384450146) (w 0xa4015830d0612 0x300c60c839506ba 0x75407e4b878c96 0x128a601c02d1266)) (q (w 0x300c60ac0d10192 0x306600583629807 0x213c42e84611109 0x1a3c610c4ef183b) (w 0x2da2611c5810c42 0x221c41488830b3a 0x308c2bb88131102 0x2da632184d9021a))) (q (q (w 0x3074611c4ef159d 0x2da408c857d184b 0x77451881cf05fa 0x309e239887296d3) (w 0x1882614c84f110a 0x1541144c2b8d12 0x4641438929063e 0x2da41828c250afa)) (q (w 0x28125b4c02d000e 0x221c41488830552 0x1eac3cd88131102 0x309616e82fd0cde) (w 0x23c251864716d1 0x64601801b000e 0x2c1b28973182a 0x2e1c60c8399072a)))) (q (q (q (w 0x305601287e896d3 0x1fec53c899b14d9 0x30663e2887f1102 0x2e943194c2d8afa) (w 0x2da63258b68985f 0x276a0c1c18301f9 0xabc3f049db855e 0x221c3ca86551026)) (q (w 0x30c633787ab0f36 0x171c2064c33821a 0x2204439883d081b 0x30d640988830ff6) (w 0x30d461bc795110d 0x15ac2b9811911aa 0xe242778451143a 0x23c25186431462))) (q (q (w 0xd8400c801b1806 0x9c00580070aaa 0x2e1c4e681d903ba 0x30e41ca8a309873) (w 0x276c3f04c3983ba 0xbf440987fb110e 0x22145ff84ef0d1e 0x15fc2c28621021a)) (q (w 0x73c0ee82dd0aaa 0x276e07f84d90c86 0x30ee423847f10f9 0x29e461eca6715ad) (w 0x20a444088730f8a 0x30ec409887f187f 0x190c2c186210d0a 0x31042bc8c329883)))))) (q (q (q (q (q (w 0x2ffc26c864309de 0x73c0ee82dd0aaa 0x128c60189db09b2 0xd8400c83d3011e) (w 0x2734013800b000e 0x11124edcc39170e 0x2172601c4a30146 0x22146118c3388de)) (q (w 0x1c5c389cd1806 0x18ea611cb69004e 0xbf41208c418d22 0x31160f488289887) (w 0x30643ca85ff05fa 0x221c5f788830f8a 0xb7433787af0ef2 0x15f42bb864309b2))) (q (q (w 0x30e44ed8c031846 0x2e1c0038555139a 0x276e323802716d2 0x32425186471399) (w 0x276c0164b6981a2 0x6d24edcb8716d2 0xad43f04b87821e 0x1e6c32a8c039052)) (q (w 0x308e3ca866f0f56 0x192c4ed4c39910e 0xe541a5836293b7 0x6400d82d8988f) (w 0x3126585851c85b3 0x312e1cc83d306cd 0xd8c1b380090ef5 0x22145238bf48ef7)))) (q (q (q (w 0x313e2778bfe989b 0x309a628c4531839 0x314460e884f09de 0x2042613cc47110a) (w 0x89c471880b08ea 0x18d400d82d90226 0x18841b386850d06 0x312c4ed85770af2)) (q (w 0x309c32181dd039e 0x13646278c4298a7 0x1dec14184a30496 0x9c4b982dd0b06) (w 0x311c0ec81dd0aa6 0x310e2aa8643060a 0x313e348892d183d 0x18d4585803b0495))) (q (q (w 0x128c627851b0a3a 0x315e3ca865498ab 0x15f462a84d91849 0x190c62589731886) (w 0x1dea612c30503b2 0x25cc2aa84a3185a 0x301c343863a985b 0x30b426c8c190516)) (q (w 0xc842924c2d8aaa 0x309417e8c2c8643 0x190c2a98c2718a6 0x7740138c4705ba) (w 0xec0354c2583b2 0x83c21585ea984f 0x28e01c80a2985b 0x119a190c3230641))))) (q (q (q (q (w 0x300401644678af6 0x15ac5ff4c4381a2 0x301c16e855518a7 0xb7401684f909e2) (w 0x128c0688c4309b2 0x310c6048c2512e6 0x128c068830d0612 0x3026612897305ba)) (q (w 0x119c621c2790ea5 0xb420186070a36 0x114c184830d0af6 0x3166190889898ab) (w 0x150c62c8c270495 0xc340518c550bd2 0x128422980c90612 0x15dc2b885e8984f))) (q (q (w 0x1dec0168403184e 0x276c60480c90942 0x30946258c4712e6 0x1a8c1d644a18c86) (w 0xfba1d6c66f0f5a 0x11c442d43ef824a 0x224e2b988929813 0x128208ac1150369)) (q (w 0xf4c21144a18c96 0x11b442e44238732 0x2232613c83d184b 0xe2262ac8910b9e) (w 0x316e2a98c598696 0x317625180a30889 0x12840158027139a 0x2da60148b6898bf)))) (q (q (q (w 0x21cc61ecc3d15f9 0x318640988290f8a 0x1a3c2bb85791876 0x30ee26c84230c42) (w 0x2ffa62dc56d18b5 0x92c01b800d06b2 0xeb412784450aaa 0x276c015855518b6)) (q (w 0x30ec27784d903b2 0x317c16e83050056 0x2da418481dd039e 0x15dc6294c638942) (w 0x155461d84ef18c6 0x73c0ee802b05ba 0x2da41848c5f09b2 0x318e12783ac98a7))) (q (q (w 0x13642a984510496 0x31844434c658aaa 0x319626c8c650ae6 0xe541ac8a9f08ad) (w 0x31a6141863a98cf 0x3194633857f0b06 0x3196015869109fe 0x32633c39518b1)) (q (w 0x31b62228c6b809e 0x154c2bf8c2306b2 0x308e0158c67110e 0x111446a804f00d5) (w 0x31942778c231872 0x76462f84d918a6 0xb74184830503ba 0x308e2508b6913b6)))))))) (q (q (q (q (q (q (q (w 0xb403283810019 0xbf4629c45508a6 0x34027846698cb 0x28c251834d1386) (w 0x119e5b48c65088a 0x119c632c68511c1 0x2acc632877c88cf 0x2da44ed82fd08ce)) (q (w 0x1fea233cc230942 0x32637c7e104ae 0x31ce22b8c71806e 0x287c63ac39506b2) (w 0xac27f8885088a 0x18843428b69061a 0x7740e78c5f0846 0x276c233830d0056))) (q (q (w 0x119e61184a116d2 0x270c25180a30899 0x119c3448b69160a 0xbf45b584a11846) (w 0x287e2338c2316d2 0x1f8a63bcc670aa5 0x31dc5ff4aed95da 0x188426c84ef0732)) (q (w 0x7740ec81cf18be 0x1a2450f830d0056 0x2da416e855508ce 0x9e460f44679846) (w 0x287c3aa88e2943f 0xd344e1800d0aea 0x287e5b4881318ba 0x342be80371629)))) (q (q (q (w 0x11141a689c317ff 0x314c3be828118ba 0x287e17e8b69143e 0x31744e683f10651) (w 0x220a194ca1f16d2 0x22043e288731502 0x287e3d78779107a 0xb742b885730cde)) (q (w 0xd645ff4a81986e 0xa042228a81038e 0x2da455b84d90efa 0xbf41948b6b0652) (w 0x2bbc22b432996d2 0x2a062228b8b009e 0x31d461b85551869 0xc3401584ff088a))) (q (q (w 0x7255bcb690652 0x5a4006811106b6 0x1114009804f00a2 0x13642c38c631862) (w 0x23446184bff8aaa 0x13645ff8359001a 0xc841cc858291a3 0x1a1c2a9863b0516)) (q (w 0x2adc2778c6711a2 0xac0ec81cf18be 0x119c194830d1512 0x2da44ed82dd1846) (w 0x2112190c6430942 0x192c190432986b2 0x20b453c882a8643 0x203405c87da88cf))))) (q (q (q (q (w 0x1fe41f787c28943 0xfbe43c887510ee 0x14ae3fa852b0f7d 0x20743e780250fd5) (w 0x8ac05184a291a3 0xf3e6088279079e 0x276e40a85c91031 0x2ade40d8c150f99)) (q (w 0x2c6640a8b190f6d 0x1f643d98c2d0fc5 0x1f9c3e987d10fca 0x1edc2f5881896d3) (w 0x205c60687ed102a 0x1f6a2f5c9cf0172 0x1f3a2f5c5eb16d2 0x2244402888d14da))) (q (q (w 0x9e424b822696d3 0x111401b845697ff 0x30564cd8a78981b 0xc82611c2630ff5) (w 0x97431943218c8e 0x30b6589822c84bb 0x30c63cd8653110d 0x1e6261acc4718a1)) (q (w 0x30dc5f9c65317e6 0x219c230889698a3 0xb745f9489790b2 0x15dc62fc887186e) (w 0x7740ec8553186a 0xf5c1b38c47094a 0x93c5fa4c358642 0x2fd616e8305162a)))) (q (q (q (w 0x22145fa82ff1831 0x100c01680cd05ba 0x93c59f4bf58016 0x19b43d686a30c66) (w 0x17c4014830d110a 0x15b42bd8bf50b86 0x2c00482dd0aaa 0x1a34291887297eb)) (q (w 0xb40a180c305fe 0x13742e184030aa6 0x23ac42e866f0cda 0x194c5f987990aea) (w 0x2c16e8bf5186e 0x225e22984a5112e 0x2fd62bb857118bd 0xd9c2528c35112e))) (q (q (w 0x25cc6238c4b12ca 0x28d244bc32107ae 0x15ec310868f05fa 0x2fcc44283ad0f2a) (w 0xb742aa84ef0aa6 0x7640ee84d9094a 0x1d1c329468f839e 0x13fc2878621186e)) (q (w 0x136425282dd0d1e 0x73c0ee802b01a2 0x1a3e2528bf5110e 0x15dc2b88c51110d) (w 0x344347802d1802 0x311c25282dd112e 0xc841eb83671896 0x1d1e33d88e08d1f)))))) (q (q (q (q (q (w 0x30c2347c6430d1d 0x1b8c3e24897986e 0x1fec414888317eb 0x300644b871b1026) (w 0x313a186c02b0619 0x1d540064c3185fa 0xc8c0da8c1f021e 0xc140e781d5063e)) (q (w 0xc8e4948c1e83ab 0x15f4618830503aa 0x130c1b0877d0aee 0xf5c57b8453098a) (w 0x756190868f097e 0x15e43108635167d 0x160c3488c68967f 0x54a59fc305167e))) (q (q (w 0x2fcc5f44c318d0a 0x2cfc6188be9986e 0x2c1ac8553108a 0x73c21181d50012) (w 0xac01381dd03b2 0x131425f84a505ba 0x2bdc34784530986 0x320eac32107ae)) (q (w 0x43c00641d9807a 0x2cfe25f877c8847 0xf5c57b868f08a6 0x235460f4bf38642) (w 0x30c61848305019a 0x18ec494831b0229 0x299461881fd0d0a 0xc6e0c585790ad6)))) (q (q (q (w 0x8fc14185530b05 0x1a44014863b0bda 0x452532c309060a 0x23846218327063e) (w 0x4545448892822b 0x29945f4818b0ae6 0xb741b0800b0636 0x131421f84bf094a)) (q (w 0x2bdc34784530986 0x2fcc0ea832107ae 0x756348892c822b 0x108c117431b860a) (w 0xa1c0de8755064f 0x15dc2be8c1f0636 0xf5c5f9811506b2 0x1314261843f097e))) (q (q (w 0xc8424d83210d1e 0x204c36f8828822b 0xabc15487d48637 0x45632381148643) (w 0x8aa211c05d1019 0xa4186468f84f6 0x29962e18552861b 0x2fa640580b90fb1)) (q (w 0x20325f9c4610941 0x30c6408880908ca 0x201261ac0cd0059 0x311e43387eb1422) (w 0x313e3518c6f0c65 0x114a628c57706c1 0x13c42014ab39566 0x318e143822898bf))))) (q (q (q (q (w 0x223a08ac64b0229 0x2222634c88b0b9e 0x31a663485c90b8e 0x1faa63ac8690fbd) (w 0x207443e883314aa 0x31de516881294ab 0x31e6427846110b9 0x259263dc0291399)) (q (w 0x2d8422a4c7d897e 0x641eb8c7f8946 0x320660589c306c2 0x320e40b82e11059) (w 0x20ca642c5cf136d 0x1df2643c81d05c2 0x2340164c819902 0x150c0a0800d0806))) (q (q (w 0x5942c289e50a8a 0xf4c5b0824d0492 0x270c1b084a30032 0x128c05f80e282cb) (w 0x32261b289730032 0x13c5858c7b17a9 0x29144094bd5888a 0x31365ea8c4d148b)) (q (w 0x15b42bd851d1912 0x5962aa81650732 0x128c28e80bf18b9 0xd841b183d318f7) (w 0x322e63e8c899386 0xb40a3818903bd 0x2c2c20180bf000e 0xd944b9801b0946)))) (q (q (q (w 0x146c3038617189a 0xe642b6857b0a3a 0x15540b28c8b072a 0x51e08a8c8118fa) (w 0x645b084551089 0x173c45841658946 0x20744468891100a 0x270c0b283608807)) (q (w 0x3136605877c82cb 0xe6428d416582ca 0x5943448c891903 0x114c3be4147828e) (w 0x51c1eb8c7d15ee 0x1fec1758812828f 0x28d4644c3ad02cb 0xbac12f83ac9917))) (q (q (w 0x322c40d87cd1006 0x206e5f7866a8f9b 0xeb460f82791489 0xb40068ae3049e) (w 0x13e427d845700ca 0x19ba645c77d09b2 0xbac3ff4c8d948a 0x15ec64587cc991f)) (q (w 0x4542aa8a1d072a 0x2b42645c14709b2 0x13e427d8c918f06 0x178c0a08c5a9927) (w 0x264c0ef45e3805a 0x1c31981890f12 0x91c1278a21110a 0x2c9c01681f7026a))))))) (q (q (q (q (q (q (w 0x178c2c284d90aaa 0x62627784f109e6 0x22146448263113d 0x227e4cd86748bc7) (w 0xd8400d81890bc5 0x13bc26c81150aaa 0xeb20c4c1471916 0x2cf459543ad948a)) (q (w 0x178e1d6824f148e 0x281a4c9c1f90059 0x19ac12387ad049e 0x1884503c5c30eda) (w 0x6c2f186891326 0x13cc27884d906ca 0x1d5403582488bc7 0x2cae1d6824f148e))) (q (q (w 0x38400e8a0702a5 0xd74595868915d2 0x13c427784d90bc6 0x1f344428c7d09e6) (w 0x6241cc856d0af6 0x15540a384d91916 0x320c49b4147822a 0x30620c4c86110ee)) (q (w 0x273c5b145e3948a 0x74026800c939f 0x208c4c48826940f 0x2cac4db88129657) (w 0x2cf615782a09657 0x6f400e8b870019 0x2ba25b1c051009e 0xb943f64b8781be)))) (q (q (q (w 0x191c0a34c5b900e 0x128c27c8898828f 0x340478a31005a 0x302c26c8c889917) (w 0x93c16c8c431132 0x15540898753045a 0x302a64ac01b0b0e 0x1c645889909f6)) (q (w 0x644b98965192a 0x16042c3839506ca 0x325e6058c1c9917 0x32661b2801900a9) (w 0x32640038c731131 0x22662c383951916 0xb64196832b0a49 0x2daa115c22b045a))) (q (q (w 0x28c4624832d89e6 0x5043e64a31801a 0x136427984f1005a 0x28c401c84a316d7) (w 0xe642aa88990456 0x154c59d897312ca 0x6c2c08587072a 0x11ec5f4422b86ca)) (q (w 0x161a115c22b156e 0x27044424899992e 0x15540348ad1049e 0xe5427f845709b2) (w 0xdc64a4c8b8b0e 0x13fc22b8c8b000e 0x226420085ed004e 0x170c1b28587072a))))) (q (q (q (q (w 0xe43a948998456 0x31243468333000e 0xe6464084a30a3a 0x25942c388991842) (w 0x2e043e6489992e6 0x13640168a33001a 0x155460584fb09f2 0x2e062c085430b0e)) (q (w 0x2e0455b8bf317d1 0x6c11588990232 0x2644006422b86ca 0x2ade62685869133) (w 0x28ca5c0caff0ef9 0x91c2f6800d0446 0x2e0444c85430802 0x2adc24d8445009e))) (q (q (w 0x8ac2c383950b02 0xccc19782269133 0x127c640851d0d1a 0xe540068a31021e) (w 0xfec4e64ab78732 0x3408780fc9703 0x31ec27885ed03ae 0x7455b85431702)) (q (w 0x31f42268051009e 0xd741cc85811132 0x307c2a1c5870456 0xdc12481429133) (w 0xccc0158053000e 0x14744e6868d01c2 0x2dac1cc8c7b1902 0x2ade2c085870aaa)))) (q (q (q (w 0x1f3412680371441 0x2e0463d84d909de 0x31f42268ab70aa6 0x16042aa85431132) (w 0x8ac2c38399072a 0x221a115c147022a 0xdc347454397b2 0x91c0af8131001a)) (q (w 0x213a0afcb2704f6 0x226644287cd88f6 0x342f681330aa5 0xe4014802718ce) (w 0x128c2228c5d08aa 0x2ade19088128073 0xe25b5cb4d0fbd 0x270c44c84a316c2))) (q (q (w 0xe61b080190afe 0x2f2e5de8bcb00a5 0x27e45d281f50679 0x2f2c4428c89049e) (w 0x155427d84f9005a 0x211426c80190d16 0xd8401c857f088a 0xdc5d140399132)) (q (w 0xeb25d1cb2712da 0x1364649896d049e 0x25b60bc80fc875b 0xb409783ad1715) (w 0x115c27d84f918e6 0xe54222877d08a6 0xe644c85550072 0xeb6596868d0189)))))) (q (q (q (q (q (w 0xeb44428c231911 0x270c2aa8c7b09b2 0xd8400c83d30afe 0x32042778a20875b) (w 0x2c9c5d180370d1a 0x2f2e0888226965b 0x163c3368c8f102d 0x221462787610f5a)) (q (w 0xcbc00e8bcb18d2 0xe9c34680e10666 0x155463d8c810a3a 0x2f8c1ae8399186e) (w 0xac45eb432f8aea 0x19544098883013e 0x1ebc3cd88970ef2 0x221c634866b0f56))) (q (q (w 0x1114596832f09b2 0xe428183ad0aea 0x10e461b8555090a 0x136422940399132) (w 0x225c3d5866b0563 0xd842ba8c690efa 0x12941eb8c7d15ee 0x51c08a822b0072)) (q (w 0x220c0e288288073 0x3f20a3c8130ff6 0x28943fe41c58216 0x289440c422b902a) (w 0xcbe11585c91002 0xcce40988b10ff5 0xe21d3c4b310e9 0xa3c3a940398c8e)))) (q (q (q (w 0x1df65158812875b 0x18ca515c2df1041 0x31143e2409d813a 0x1fca5ebc5ff165b) (w 0x190c01c4a2b9456 0x2a960568aa48073 0x14aa5f9c3990a39 0x20343fa882305be)) (q (w 0x30861b6853c8a57 0x212622c2b5100d 0x89a624c29d016e 0x2aac4174c4d84f6) (w 0x2aae06384a2905f 0x2aaa627c2e5100d 0xb844154aab819e 0x12cc4054c81902a))) (q (q (w 0x32644c81d1022 0x1364251403b8076 0x205c05c87e49917 0x27c1e381968fcb) (w 0x26cc2e385ff0bfa 0x1f9a0cbc59d140a 0x147a4d9c8190172 0x13bc6054c8f96fa)) (q (w 0x32662ce85fe992b 0x320264dc3fd0715 0x320e3378c830b9e 0x21dc4168ad70f91) (w 0x209a64ec8171122 0x321643a8811190a 0x100e5b4899b0805 0x20be57e882f0cd5))))) (q (q (q (q (w 0x201a4cdca67136d 0x195c19087d312ee 0x274609289d094cf 0x26da64fc5c9136d) (w 0x8b2650c6df12a2 0xe9c4464ca380aa 0x302442443a790a2 0x31222ec45d106e)) (q (w 0x26f464048518c6a 0xa41fa8c5c9813 0xe2c22b4ca5884a 0x329e27d84f91716) (w 0xfc45e94ca998fe 0x127e4e6849f0052 0x201c40b85c91799 0x1edc40a88190fa6))) (q (q (w 0x1f5439987d08fa7 0xc843f387e30f66 0x2732399c7d30172 0xfc6251851b07e2) (w 0x128a3e9c4ef18f5 0x22c25e6cae1194e 0x172412f82eb133e 0x1f8c3d987d1024a)) (q (w 0x89a3f3c0b90fce 0x133437d8b3b05b2 0x30624cfc01b04fa 0x267c3238bd382ca) (w 0x15f408a855506ca 0x329e01c83630ae2 0x30646008a2d1911 0x1a4449686470806)))) (q (w 0x315c5ef8798945b 0xa94323888717ce 0x2cec1e7822709b2 0x24442668aab0236) (w 0x1e7c28712e6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,218257487577106),(10,224855228514332),(18,1080962870575276073),(25,1315105519970877477),(28,74962108728768922662748346),(29,106663500800151),(34,11363757330148387749917),(36,1116927346164015145),(45,1396146674501828639),(47,1342130966160039973),(58,8486506694834220736662),(62,27505866598602031528951835),(64,1080978823360086213),(69,873801142920011931),(78,36573843236356631646584852),(81,102265185853589),(82,851282594758877330),(88,130306960498860),(90,25635856415),(92,131952670105653),(93,14094708618988599263263),(98,9445746396615688061084),(117,49187399129987718734583328971937882120),(119,9445818456959310553295),(121,1342132618984276011),(122,123710025162926),(124,94569476980901),(138,1062977619862528191),(143,13208364209916566904867),(144,29017724957496355705962526),(148,31132717844420014532444178),(150,1693419985244192809),(163,72542633564371649588830312),(166,14130768946152757174313),(169,77380144857966262831554733),(170,2109509264688748565458302802247688),(175,8597056541142247973033),(178,12483739711),(184,14056842373115293614154),(185,1878054926790713394),(187,12765570287955625025562),(193,842269348727128227),(194,102266125508775),(196,115461049858347559416184938),(201,13208377722364716834889),(202,6491103965106261146749767719919624),(203,7708226811039650110042442488823892),(204,15495828007607733780533),(205,63477127479320857947126278632946237496),(207,74960485212608110951465124),(208,29017208394613598349262876),(221,6491123774564741343056225133461536),(222,112163139592373),(226,779216205366214819),(227,8855491124151589601374),(229,7121289991998452179101),(234,76171514195257414120825013),(236,873787398487720084),(241,228706539601976),(242,571993285771895304358878273672),(243,9445746396615687774357),(247,50516667710399487297460786918454509576),(264,1396151622304079907),(277,14094348402495188680798),(286,1396148323769171990),(302,1693419987324641335),(330,1076488969238864046),(331,98966516719765),(333,4523504766942617071336596155105416),(341,8892344074404200194208),(342,210013633863759),(344,14430027871),(345,117279824591127131208507436),(351,22971952030670855738851356),(353,112163139592379),(354,72846377827951733141807264),(358,1040437629076971670),(364,1135019818925662394),(365,9298082356639026282652),(376,14094708618988599263279),(377,213862461562910),(378,309507981736482249234144673822),(386,105565935583414),(387,14429970591),(390,113812272791734),(397,1711473424000327772),(400,864790092890742843),(401,9445854485204761526440),(403,58639839055843078614188178),(404,9150593984538508566723),(406,123710025195694),(407,115461271246282647860535390),(409,210019204644974),(418,14362075227),(420,130567604449554254013169731),(431,995412079304810645),(437,3837386691975584538697),(441,31133049908326391303356434),(454,70126184003807081819349128),(467,9298194964223439454301),(468,1638521),(469,123156577083445),(470,74960485185585962558963860),(471,210014103625807),(473,77380144853461015077814432),(475,1085496718383702182),(487,12656163643708583579833953129472955973855327637303099869429864),(496,13577312604388730855503),(497,136904298733751),(502,1711436585125814331),(503,7261696920056801952941164018335840),(504,633896030576596909802623901850),(513,623992510446619157859797008488),(515,1008926177526521949),(518,279807093823697196581223096375),(529,963872578731434007),(538,218259165700130),(550,123709756711060),(557,986406529182982294),(558,123159665344712),(563,14094366441083624751166),(571,14228717689),(587,7859231815839809732789),(588,28714792440736857998065692),(591,579423948580465083908116447381),(592,8855401027967504416854),(597,12215083159),(603,1711436584387567645),(606,29017651170518961221894172),(610,121510733455532),(614,1121500773102297254),(615,1139534415682609309),(617,139103053717676),(623,210013633912911),(624,11806479192865420738589),(628,1736777),(630,112163609436357),(643,1697925786579460155),(649,5192893617573520432040601749684385),(661,6288116494234704843226664334442552),(662,1049462422531268756),(663,96718677692073663508471864),(665,4132561623149539852316),(667,139102919499924),(670,108202661326181395658629161),(671,1612347497383510054),(673,138553499222109),(680,596759038729728527849284485295),(684,1612347497450889286),(690,210014304608303),(692,1342104577746755623),(710,11806479210458210852920),(713,36574175502958530512158776),(719,111225344864161332294426697),(720,210014305083454),(728,132507057873052),(729,139104127639708),(730,185272944148510),(733,138554573168874),(734,37783101322573159686701104),(735,131957302050973),(736,138554371817629),(744,108202808927172077652664361),(753,70730646814523108365762664),(754,131407411994782),(756,131957436268774),(757,4868357730335917248886106131693736),(762,8892375602350102462600),(763,170980635459634),(764,139101912670389),(765,9187564030580252770440),(778,945901049773373126954203963448),(790,4612172461069388365874),(796,1153058409979240617),(820,14056689230934203318292),(824,1720435537103822907),(839,824258248953856148),(842,2435168398105980977170),(843,213859441066002),(844,216058464321554),(845,216059135492124),(846,220457182003228),(847,136902688047273),(848,122060220588191),(849,3449209),(850,3481897),(851,3547457),(852,20737409086),(853,213310356422684),(854,940872212884411088938564173854),(855,217708402933788),(856,139103322153108),(857,222656205258780),(858,72544109475046431921832072),(859,213860246470686),(860,3416427),(861,217708537167902),(862,129660910084843282132140099),(863,233103042428978),(864,4464621031426389106729),(865,3449113),(866,3186971),(867,3219739),(869,227055728476210),(870,231453774987314),(872,3219749),(873,3252517),(876,3252519),(877,11437233557519181594646),(878,3449129),(879,1711436584052072507),(880,3186987),(881,96718677764131257345040425),(883,16711614569),(885,37783101313563761341595696),(889,3350833),(891,3416373),(892,3449141),(893,136904298733749),(894,1085496718316462281),(895,2629943),(897,3449143),(899,13245014476742516326422),(900,3383611),(901,3416379),(902,11437274090465718059046),(903,3383643),(904,1711436585125978189),(905,75264524470953388434456749),(906,23576414949485369715179550),(907,131954281685163),(911,15975173135897138233376),(912,3416411),(913,229254751731762),(914,32039412254177979615526942),(915,3318085),(917,3187015),(918,3252551),(919,8855491107651666583633),(920,111225787599531549473243213),(921,39881586526905184051618393638650749032),(926,3449173),(927,3449175),(928,1396148323836420118),(929,210022760693822),(930,7464813133368156222544847806677065),(931,139104932602039),(932,136904701452472),(933,72844901930781155104465056),(936,3514721),(937,828761848514101396),(938,959367887847751827),(940,3449191),(941,3481959),(942,127558851878951),(943,3481963),(945,1044962120365007014),(949,3187055),(950,131405465313438),(951,33854018603831621241389086),(952,1711436585461260333),(956,3481969),(957,7822320315492702863515),(958,14094393464880010543198),(959,14227513365),(960,123159664599136),(961,968378385838825619),(962,14295793821),(963,123159933067357),(966,4612231013362907709496),(967,1835129),(970,131957099831405),(971,100066832949305),(973,3416445),(974,136347026006057),(979,3137905),(980,7859249834636969795720),(998,1736825),(1001,557139516679142223625831661754),(1006,7859249836836194402440),(1010,8855491099960051826794),(1011,72544035498905756378816562),(1037,210022426263646),(1047,14094393462681389219899),(1057,8560329699376322068646),(1058,136354475983048),(1064,616564567795137668498605940892),(1076,792339660444993427652395933748),(1079,15532428756830967447572),(1085,9298167921732807360636),(1097,616566079247609626062098907298),(1099,1878139599186640988),(1100,2031828),(1101,15034138745),(1102,136355549855849),(1103,197369719930942),(1104,594281949503941185642392092724),(1105,1693419987928932408),(1106,3121461),(1107,1071983718397690025),(1108,215509513912350),(1109,2877989338365145890834),(1110,127008492937417),(1111,1711436585125814325),(1112,210014103363639),(1113,3383607),(1114,22972025781609006702493714),(1115,11363739320698083385380),(1116,37782916629923850497703956),(1117,2878034374362090684444),(1118,93695551328666912121307177),(1119,11437373172956122243122),(1120,2941239),(1121,2231330007005962436526535677984809),(1122,1121528811856863416),(1123,131405465510046),(1124,132507192058014),(1125,131404995747998),(1126,14130498728526183063605),(1127,72846488553457668425375913),(1128,9298239979326845288572),(1129,11363757331797856657444),(1130,1121496924677259414),(1131,1040449724912836774),(1132,1121528813937238197),(1133,4058562950183015301158),(1134,14428987415),(1135,127008023060630),(1136,140754200043703),(1137,123157383282747),(1138,1153058409375342775),(1139,1711436584387829820),(1140,136904701313193),(1141,3383679),(1142,3137913),(1143,25300942910),(1144,136904768397481),(1145,139104932602040),(1146,139101912703165),(1147,999920077985456275),(1148,77380144655277889508679840),(1149,869299193969549462),(1150,210013231210558),(1151,2548021),(1152,1153058409375342773),(1153,136904768757953),(1154,1153045214429700177),(1155,207266331197500),(1156,15348082916582547185714),(1157,1153058409308233897),(1158,120960574922947),(1159,169881123831858),(1160,1121500773102297238),(1161,96718677547956825762471984),(1162,77380144655278989020307616),(1163,8519245926844083963435903720292405),(1164,25636233278),(1165,1004408282839171246),(1166,136902688022697),(1167,120960574922953),(1168,140754200436937),(1169,544997684231520312),(1170,139104396091548),(1171,123709756727446),(1172,140754200043701),(1173,2629941),(1174,140754199961781),(1175,140754200436967),(1176,15347983837391013478432),(1177,113262516822174),(1178,1071984270166909129),(1179,210013231177790),(1180,1071984270166646953),(1181,869297544769233046),(1182,1076465876877099166),(1183,169882935853116),(1184,210013633888335),(1185,136904768413877),(1186,1035941177416278213),(1187,11585118262331840045082),(1188,869297544769216676),(1189,108202919607636519910301769),(1190,210013029670967),(1191,1891565175648559159),(1192,3137917),(1193,210564866211932),(1194,1720433888440361015),(1195,1720428389808431159),(1196,1085495069049020623),(1197,108202919607636519910367311),(1198,8781695141206379913374),(1199,1139516820946329748),(1200,9445602263833278406807),(1201,131954818482281),(1202,121510263562434),(1203,968387181864665239),(1204,8191345281055142961309),(1205,1067481769648562348),(1206,788225053687054499),(1207,1085495069048692899),(1208,1139543212782493909),(1209,14228742341),(1210,11363577188362517651506),(1211,1711436584052072501),(1212,13208620918393929523298),(1213,1387141124581662749),(1214,11437260579666835972118),(1215,4058576460981897412646),(1216,93694149362605961423241238),(1217,1612347497450889254),(1218,111225344864161882050404425),(1219,1121499673590669476),(1220,210014103674967),(1221,8560329686730864517286),(1222,14130498728526183071776),(1223,1044962120432017571),(1224,1071983718196240547),(1225,1085480772847411358),(1226,210014305083486),(1227,111225344864161882050142249),(1228,732894659248600801856738107430),(1229,176478998765627),(1230,3137847),(1231,5111783782269426440390915145506984),(1232,108202919607636519910039593),(1233,9187518998432739565704),(1234,108202919621147868883771465),(1235,14020088499304699224117),(1236,25569378398),(1237,563010433809367132),(1238,210564866080828),(1239,34156213174255431157735497),(1240,136905372786913),(1241,1080966177231274096),(1242,14130485214428430483478),(1243,210014103412795),(1244,210564597743672),(1245,1071984270166532259),(1246,481942341646270502),(1247,1720435534889181227),(1248,544996035031449656),(1249,13624737989),(1250,136905372475573),(1251,136905372786881),(1252,18278994567686642384343756923239546921),(1253,11363464597822077575204),(1254,128656686538949),(1255,102266796671027),(1256,11437445232199628939305),(1257,8633941019887496151101),(1258,64079857656638373778071698),(1259,111225787599529900138831945),(1260,1004408282839204014),(1261,1080990366889271354),(1262,596758434119163686108693807280),(1263,4058752127208773959742),(1264,4058752127206894846003),(1265,9187325324954648723604),(1266,1040435979809480854),(1267,1720480622986379323),(1268,1720480622986510395),(1269,1414163272303042586),(1270,1040435979876753577),(1271,72846562326919315621159088),(1272,77379517465980483096936606),(1273,208919893876844),(1274,15033704603),(1275,210013902397534),(1276,123160268906652),(1277,1711436585126076507),(1278,14130714927699797540912),(1279,1724947384343814236),(1280,563012083009699932),(1281,114859537981652103437107245),(1282,1711436585461702716),(1283,7859231816388424515733),(1284,11363613216609780801565),(1285,11363757330148387864605),(1286,210013230972959),(1287,1711436583985127484),(1288,1396163717401862197),(1289,1711436584051974173),(1290,1711436584387518493),(1291,9445818463007429746864),(1292,24764071998),(1293,3579051192006268641333),(1294,16644833480),(1295,115763502719221595593048172),(1296,122609909031058),(1297,1008928926440472751),(1298,210013029621815),(1299,1720480623255535710),(1300,109411956125732189210689610),(1301,7822284278442500808763),(1302,2810232856133817152962760205532960017255563368),(1303,12986944728738600452161),(1304,39549218668359207433866884238842282130),(1305,131403384914083),(1306,100066833408057),(1307,959372835851509917),(1308,96718677547955176495046704),(1309,1044957722989633672),(1310,968391030960472212),(1311,11437260581316170539046),(1312,111225787599531549472956457),(1313,13872771297529086025832),(1314,12886425663),(1315,864790095776915513),(1316,15034138836),(1317,140754200355017),(1318,1153058409979633848),(1319,3121473),(1320,136905372803174),(1321,17181769848),(1322,792357795734285235990442246206),(1323,1441205211435065397),(1324,1753185),(1325,1835222),(1326,1121499673456353443),(1327,481941791286378546),(1328,309519166034519324153791029289),(1329,96718234826099056934559785),(1330,127006881923183),(1331,14020390289414376366172),(1332,77380144848956864553558189),(1333,1080969476504428716),(1334,13208350699117684908073),(1335,210012828524606),(1336,23576857680353086241341468),(1337,77380144857966264442429647),(1338,8560329704875088339145),(1339,93089686452799196591702036),(1340,210013902397502),(1341,1878059874593038386),(1342,13422764129),(1343,109962438058089),(1344,571994797002983810091447500958),(1345,14630527071),(1346,2072682),(1347,968378385771577503),(1348,8855513644347206090934),(1349,14429184023),(1350,1720437187243630647),(1351,1085496718383702214),(1352,113262651236535),(1353,1794172),(1354,1720437187243892823),(1355,1736801),(1356,4612100382032457539620),(1357,136905372475561),(1358,968378385838825631),(1359,968380584794800279),(1360,77379480572492335946268831),(1361,1787953244006555682),(1362,9445602264932790018197),(1363,1080992566315180096),(1364,16108044399),(1365,990912328102043799),(1366,105557210390581),(1367,968384434159239314),(1368,1040449724778659998),(1369,986406529183105182),(1370,9334921801040624099485),(1371,864793395117137981),(1372,15348659377334850609202),(1373,1053965465556934752),(1374,1085498367583903945),(1375,1080992565509873716),(1376,210014103625815),(1377,197368914526258),(1378,130305551278274),(1379,6288116494234482923782149209735209),(1380,1835093),(1381,103915929641106),(1382,1711436585461309485),(1383,2031840),(1384,62266837902639098355761298),(1385,1711436584052023325),(1386,14057387292175181996082),(1387,11806479210458210852905),(1388,2804103279580172009500),(1389,11437274093764252966950),(1390,8781690628810659405990),(1391,2072666),(1392,12080865429),(1393,855785096552505507),(1394,1071983718196240559),(1395,8043739782374401204373),(1396,8892344074403931758752),(1397,11437373171306854801458),(1398,1053968768722395188),(1399,1040449724778561682),(1400,8523364145388058042551),(1401,1053954476615459010),(1402,8191345281056015818932),(1403,128106796474565),(1404,136905372786872),(1405,77380144848956864553558185),(1406,210013029670971),(1407,1040449724912943250),(1408,1071984270166581417),(1409,15435964527),(1410,9445818456959444811977),(1411,1638497),(1412,1085494518890553545),(1413,8191345281055142977682),(1414,136901614280841),(1415,136904701288617),(1416,1067465274222354596),(1417,112162871140533),(1418,8486331036854419472534),(1419,14056711752231344865328),(1420,886435798775119776138411180090),(1421,77380144857966264442167465),(1422,6863008519275973943350),(1423,1616846147799179319),(1424,24092983358),(1425,37783101309059611555962953),(1426,197369719955543),(1427,1049443179064270998),(1428,37782510941170765742432312),(1429,14094321396291259023470),(1430,105564391481393),(1431,1711436583582269469),(1432,1711436583582310429),(1433,1878069770264780859),(1434,93091900089109639636361236),(1435,96717496956336108619628573),(1436,1720428390076915767),(1437,94569275646117),(1438,94905288791508336031121434),(1439,1117014218321346773),(1440,563010432735363132),(1441,107214464581781),(1442,9445854468159847964818),(1443,116561924366499),(1444,954864288220373155),(1445,855785096552456355),(1446,1711436585125765173),(1447,423374103127711797),(1448,11363577188362450542642),(1449,37782916625420250870333460),(1450,98966986522773),(1451,1720437187243941975),(1452,1396148323836420134),(1453,70726772642437623360168009),(1454,855785096552505513),(1455,131956429430987),(1456,102265051635863),(1457,4787176090580904798389591243833493),(1458,9187518986336903553199),(1459,8376912496917237589239450678476830),(1460,886441239089080152942978236520),(1461,114856217815451453128179771),(1462,4058725100662133604402),(1463,1071984270166646959),(1464,563010433809129531),(1465,56221692002957225871548468),(1466,869299193969500329),(1467,968380583385489559),(1468,77380144848943669944123561),(1469,122060220784841),(1470,105563922088085),(1471,117660831694999),(1472,131407344656581),(1473,1121527164602491046),(1474,119860459299015),(1475,8892344074403931758751),(1476,123709890928812),(1477,100066162565269),(1478,999917326991343765),(1479,136905372737737),(1480,77380107905923623541080224),(1481,1080969471201894455),(1482,64382827035356422594650261),(1483,1067456477927940244),(1484,1085494517682479270),(1485,32946032777861764011687964),(1486,126455112474729),(1487,8892398125847408255189),(1488,1040435979876753583),(1489,70427087198551942702112917),(1490,105565331071033),(1491,136904768413865),(1492,136902688039081),(1493,136901614297225),(1494,136905372541121),(1495,160950945671164982053787009060),(1496,1080961229026295973),(1497,1878069771338784859),(1498,594279229125681128750839996565),(1499,855784546662473897),(1500,1040432131384615062),(1501,105565801160862),(1502,1040435979809628329),(1503,161083554103324),(1504,1085494516742807721),(1505,5192891137763990203152342659432608),(1506,96718677547956825762471968),(1507,1157548814259364036),(1508,117111143170194),(1509,846777897163530409),(1510,38219767551211859136664000471275831445),(1511,1153045213423902880),(1512,1004423127856955566),(1513,8634112156677161943144),(1514,328071086194753260266044824237048669315233),(1515,111228259710937055728861288),(1516,123159530414173),(1517,15033163863),(1518,34156139382775536692158537),(1520,15034138719),(1521,15705358435),(1522,1053968763621982246),(1524,8855392020768249675860),(1525,1080987070233444447),(1526,1035951073959657567),(1527,15705358447),(1528,210022426263614),(1529,70428231027305395770663072),(1530,96720264238191180576677943),(1531,13208350699117685170249),(1532,13208922725547043782760),(1533,15533212478834447286376),(1534,14131259929232521363560),(1535,7859231815839407055012),(1537,105565196886077),(1538,1711491017931202668),(1539,76171182126842490926121022),(1540,569510453373287166414978277414),(1541,1049460773398061253),(1542,990910129817305235),(1543,869298094457921700),(1544,918840439138066596),(1545,13208364211565901963302),(1546,197369518678078),(1547,112163609419939),(1548,8634112154477198639166),(1549,76170960747844225072873510),(1550,16644751572),(1551,123157786034344),(1552,108202661326189092441350185),(1553,12214804537),(1554,1753161),(1555,1753288),(1556,16644833492),(1557,72846562344933714600403120),(1558,918837140468826260),(1559,1693459025222377576),(1560,1008923977698459706),(1561,1753209),(1562,113262516879511),(1563,138554573144173),(1564,76171182126824896592592958),(1565,2810221966765890400727754589644903418208665776),(1566,4612122919272651907113),(1567,579423645315762785654829203515),(1568,9298280541413258559672),(1569,7121267470700773654676),(1570,7084387462558729584693),(1571,93701049143017298549768254),(1572,52177918696913520918137652931048202258),(1573,128107333427397),(1574,846777347407683748),(1575,864793387264852023),(1576,9187564044324349452482),(1577,8191322743263917785246),(1578,1135035764393869423),(1579,1711499815500619836),(1580,963883583378350277),(1581,864793395250847802),(1582,67103500542409781338914974),(1583,71939388288306286689861830),(1584,8265006138416190955614),(1585,1121502422705283220),(1586,136905372475575),(1587,1049456374747553989),(1588,131957100691567),(1589,959373385405841557),(1590,990909029030469794),(1591,100067638714425),(1592,106663500767381),(1593,968382784556253333),(1594,792349332072929289072020529204),(1595,105565600006207),(1596,14363033721),(1597,557140121178963533486347600058),(1598,1013431426891686082),(1599,67103500542410880850542748),(1600,1035933479894564927),(1601,115461049885357062149234782),(1602,115460902284382874708566112),(1603,1135012671696896063),(1605,990912328102002783),(1606,210019607330910),(1607,77379554490089512920924309),(1608,64987363736647480139767966),(1609,67405695085800446538219703),(1610,8597196168675762708677),(1611,9150634521333134336197),(1612,111225787599531549674766384),(1613,1035950523265114306),(1614,792357796103364235951647031402),(1615,1720437186975244347),(1616,563010432735387707),(1617,7822266263499604983954),(1618,4868323064690234347309129371549882),(1619,41875469092839380255659280664905597109),(1620,313096335779527550047551491862890768728213)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23ac3fd88b11631 0x2f7e3cf87990eb2 0x2f9e3fd82eb1831 0x100c6348bdf1809) (w 0x28b41e78647186e 0x4542aa8ca70036 0x15f42bb836512ca 0x28b601c83630ae2)) (q (w 0x13643f28c091871 0x92408d8b610946 0x15544288647048e 0x2f7c399840297bf) (w 0x45432384038aaa 0x644b98c4b12ca 0x15c42be857706ca 0xd96516803906c6))) (q (q (w 0x273c399c7e71025 0xd944b2c3e30fcf 0xd8c2b8857d0aee 0x28b460f8a2d0072) (w 0xd8e01c83630afa 0x1eb43ac8be71631 0x13cc3358ad106cb 0x127c62f8c7b09b2)) (q (w 0x18d432385e918d2 0xe5408a8555018a 0x14463e857d0732 0xe41b1844d009e) (w 0x100a1cac0390df6 0x31f408a8647093e 0xe541cc8363089a 0x1f9a201c0390afa)))) (q (q (q (w 0x13cc016800d15c6 0x149428e863509e2 0x454201804d014e 0xe641b1844d18fa) (w 0x25941ca80390afa 0x13601c857d072a 0x1bec00682d914b9 0x291461c4395809e)) (q (w 0xa2c31d44038c8e 0xe542018687093f 0x160c1e98c7b09b2 0x31f402689c306c2) (w 0x13601c8363089a 0x2fec3d681650ce9 0xf8c1988c2b0b86 0x1364323863b018a))) (q (q (w 0xf4c28d85250fa6 0x314434189c30032 0x31f42aa804d0aee 0x220a026c03906c6) (w 0x289c3d7877917ae 0x13c37d8a310b86 0x31ec26c8c37133e 0x2e82198c44d0c8e)) (q (w 0x2e43f0439590a2 0x15cc4b2c81310a3 0x319c19889738ad6 0xf4c63d87d309e2) (w 0x15ac2b989c306c2 0x155463e804d0ae2 0x13601c8363022a 0x2cac51384d91815))))) (q (q (q (q (w 0x15543238c6906ca 0xe42be8691125a 0x15f40268c1f009a 0x6a45b143318072) (w 0x14400e8227034a 0x6f401c8287088a 0x1f4e198836306ba 0x1f4c21f83270989)) (q (w 0x15f414381bd0eaa 0xcc41b1835d0072 0x13401c857d183e 0x57c6548c26864f) (w 0x641eb8583088a 0x100a0afc9c306c2 0xcc62228ae11916 0x2f340e3cbe1038d))) (q (q (w 0x160c22286471746 0xd841eb815f0662 0xd8c08a83271386 0x173c5f6415f809a) (w 0xd945958189144e 0x89c59d84cd064f 0xcc632385550c6a 0x1554198892d064d)) (q (w 0x9f464943318c8e 0x13e41c5845700d2 0x13c1988c7f09f6 0x644e182d9088a) (w 0x15e44e283d70036 0x288a198c57718a2 0x9340a283658056 0x2b8400380370946)))) (q (q (q (w 0x253c406440380a6 0x2fec40888070fda 0x100e323840311c6 0x13e41c58c0d00a5) (w 0x100e222840318fe 0x2f343e9c8e31861 0x1114201868511c2 0x270c00c83d70662)) (q (w 0x57c2bb857918a2 0xe41b181150aaa 0x2f84630415f809a 0x2aac0354331910e) (w 0x27ac2e388168807 0x1c243fd81650cda 0xa9432a879911d6 0x1e40138201066a))) (q (q (w 0x2fac2518c5d1616 0x287c3be420189b2 0x21f2100c2010e13 0x22544028891081a) (w 0x2444100881d108e 0x13c19882870806 0x8062228647186e 0xb409e84cd0e11)) (q (w 0x13ec27c800d09b2 0x191c61b820118fe 0x15cc2aa8445009e 0x641eb801b0ad6) (w 0x307c2b889c306c2 0xd8c026815f0ae6 0x1363218039022a 0x20a20afc1830059)))))) (q (q (q (q (q (w 0x30620c1c7fb05ca 0x8063fd882905ca 0x28121b1c64b0099 0x1ae42c84403856a) (w 0x20ac17287fc881b 0x267e5c98800929f 0x26a250fc2070ff5 0x5fc07e4a2398d2)) (q (w 0xff42008552945b 0x26542e389fc9463 0x1ffc172882c93fb 0x2b46634866a94bb) (w 0x1f1258cca470c65 0x19aa59dc7fb1342 0x1ffa5b1cc6917fa 0x18825c9c82d129a))) (q (q (w 0x21725d1c3f50802 0x1fea5e6c83d08d6 0x267a5ebc829129a 0x267e3378b93132a) (w 0x22125efcc830cd5 0x30725f5c4ef179a 0x2fae2778beb06b2 0x2fac50e83591851)) (q (w 0xb1428e4a1d86c6 0xd3450e8b0b058b 0x1dea5f5c3630012 0x21125f6c0a3088a) (w 0x128c5f68aab08b6 0x2ff61a6864b0696 0x2ff4600c359192d 0x2fae1b18a1d17d6)))) (q (q (q (w 0x2fb401480810a39 0x128c32580091616 0xd345858bf3069a 0x114c42240818012) (w 0x2fac60080810696 0x2e4a040c363143a 0x20f2422c66b0b9e 0x2a945a24a1d89d2)) (q (w 0x15dc2b58bfa954b 0x15ac5ef87ad0aaa 0x11142928619154a 0x312c29246198d06) (w 0x13bc34184d90c32 0x29c5a280e28c33 0x2874552c009088a 0x13cc2bb80090c32))) (q (q (w 0x227c4d246198d06 0x22344338c870b9e 0x186244fc891108e 0x191c08a80810c96) (w 0x15545e9461986c6 0x15e43428322934b 0x21ee630887a8647 0x185c0a2802b1875)) (q (w 0x21ec49684cd0c0e 0x15e426c85550bc6 0x186432583230ad6 0x4541b1800b0c8e) (w 0x328c60f43238102 0x1c4c08982268c0f 0xc8a30bc1bd050e 0x100c41443238c86))))) (q (q (q (q (w 0x221c44188810fc2 0x267a30cc7ab0f36 0x2d8a1cacad1072a 0x30dc60247138ae6) (w 0x1eac3ac879b16d2 0x224c2aa8ad10f5a 0x71a43dc34b0016 0xa0c5ae4b458ae6)) (q (w 0x2da620085ec96c7 0x2042559c4fb1565 0x1f944d9880917ba 0x128661b88e30942) (w 0x28845c9c911183d 0x1c4c5b485831126 0x242aa83591566 0xcb426c834b0016))) (q (q (w 0x2f4627c8bd09567 0x15c40a284cd183d 0x21ee005887b08ba 0x2f4443d857d08b9) (w 0x13641968b691566 0x2a96552852488bb 0x315c4e981971105 0x1de44438555032f)) (q (w 0xe543d587af0f36 0x12142c1897300a2 0xe56281843909b2 0x1ebc3cd8779032d) (w 0x15cc568889f0f56 0x11145528687072a 0x1554242850309de 0x109421c802709b2)))) (q (q (q (w 0x1174015835906b6 0xe565408964832f 0xa042e186190cd5 0x5045d08553099a) (w 0xe560138583072a 0x227e0138b7500d1 0x2a0631d828300d1 0xe54540889f0d21)) (q (w 0xd640cb84ff08ae 0x13641a5800b0012 0x65e22e80270056 0x25ca1cac6fb12c9) (w 0x641ca82d91946 0x1c4c00d85830226 0x133227fc55506ce 0x1eb430c875912f2))) (q (q (w 0x80443f8c6915a2 0x2f8c26c8555072a 0x13bc27f857d0ae2 0x65c26c800b0012) (w 0x30dc5b28708872b 0x13fc16c860689ff 0x6c00c85830226 0x13fe0b28c0685b3)) (q (w 0xb661b382d916c6 0xf3c00b80550ea5 0x307c49686910502 0xb642be857117a6) (w 0x155422e8197072a 0x2040058009022a 0xc8c26c83630c8e 0x2b8422241978c96))))))) (q (q (q (q (q (q (w 0xc9a16cc5790c2e 0x9c5558145049a 0xd6c16282d918ba 0x2c2c1a5855508a6) (w 0x2c32584a30012 0xb162b58579069a 0x15542bc856b17a5 0x9c5558145049a)) (q (w 0x15e42b582c50ef6 0x2c32584a30aee 0x329428e42c5869a 0x17b45c9889285b3) (w 0x317401480271556 0x5c4f143238b06 0x23e04780a3014a 0xd6c16c8b450645))) (q (q (w 0x2c2c1a5835908a6 0xd34005864b0012 0x312c28e40a5858a 0x244444942d99616) (w 0xc8e2aa85830942 0xc8c5938be109fd 0x9c55585ed08b6 0x21ea191c77b0052)) (q (w 0x307c5f0808f004e 0x15f42b88c0b0bd2 0xb1405282d90646 0x190c0cb84a30c96) (w 0xd341a580810c8e 0x4541b180090016 0x154a047c49b0103 0x207a052c1d703a6)))) (q (q (q (w 0x1eec41f87f113a2 0x15dc1b341159012 0xb162b88366832f 0x12fc32583290071) (w 0x2bdc22940398102 0x20404783d70072 0x1eac3cd831a8073 0xc8e4e287d285b3)) (q (w 0x307c3a9827d064d 0x114c323864b0646 0x15e46288af70016 0x23c1eb85550aee) (w 0xe404084bf087e 0x1341ac81c68073 0x2bdc22986470c96 0x12fc04783d70072))) (q (q (w 0x4943f940398102 0x49460941c78f7a 0x1efc42f88610fea 0xc9e4bb87e08647) (w 0xf5c1b3808f192d 0x19b2194c0390102 0x31a444b87ab148a 0xf8c37d85ea869b)) (q (w 0x225c3d58ad117c2 0x192c32384a5069a 0xca4605857d032e 0xe404083d706ce) (w 0x226201cc643011e 0x1341a58453167e 0x13604780810c96 0x1d4a0cbc64b0661))))) (q (q (q (q (w 0x192c0cb84a1050e 0x12fc229800b0c8e 0x2bdc1b0843f0986 0x15c42b58573058a) (w 0xf5c0478039009a 0x224201cc5550102 0x664446404d8332 0x19b4576804d14f2)) (q (w 0x1e2435188eb08ce 0x1fe2026ca471632 0x2063e1887714da 0x19b2047c4bf0881) (w 0x1ae42c7419792a6 0xca63bc89d6858b 0xa72198cc690cd9 0x156214ec2af0412))) (q (q (w 0xf841f587770eb2 0xd8e2948538869b 0xe5625d84b90d55 0x17f21e7c75f0f5d) (w 0xf8644788770e5e 0x116e40a85cf102d 0x91a22ec065155d 0x80402682dd0522)) (q (w 0x1d6c43f89830236 0x155458c88810f22 0x2f8c2e78b3a809b 0x21fc52187910eb6) (w 0x2f402487148523 0x15642e88a7907d6 0x1e443c4875b11d6 0x1f8413686331382)))) (q (q (q (w 0xac2024c5cf0f8a 0x2f8c02442b186d2 0x12643f82910462 0xa464e082b10a71) (w 0xc3c2aa80491101 0x15a42ca4049809a 0x1263218048809b 0x28605f80a101c5)) (q (w 0xdd205fc67d0ccd 0xe427800308c2 0xc1b984730241 0xfac05e86bb0e5a) (w 0x15642e8811f14f2 0x1e443c4875b11d6 0x173c5f186331382 0xe1c78277109e))) (q (q (w 0x12fc28e8bd50881 0x1d6c1488be10842 0x18cc4e0879109b2 0x1554242800304ee) (w 0x173c0248be30b0a 0x3e2001c87f0f8a 0xc4404049834a 0x3e615e8b2e8007)) (q (w 0x195a001c6470005 0x1e2c3cd82b9166e 0x3242148c7930d4e 0x9e41bd83771522) (w 0x104406c850c86e7 0xbec01640d99152 0x1cdc06c42fb85f2 0xe001888481b3)))))) (q (q (q (q (q (w 0x20aa117c0af045d 0x2f2a1f5c8150dbe 0x15ec1d44461858e 0xe442800308cf) (w 0xa1434481bd066d 0x9a4189447383fe 0x1e0c00644a1854e 0xcea25cc27f1696)) (q (w 0x199a161c2c305f2 0x144a168c5b905a2 0x2a8217cc1f90bbe 0x2a411444bb81a2) (w 0x327c40e40a9814e 0x23a27fc8951066 0x221461987cd192a 0x1e52001c0030afe))) (q (q (w 0xc567450d8c8e 0x6bc0d581688007 0x144e4bd869a835f 0xc6a2b4c98d14f1) (w 0xc8432a458597b2 0x148607085208643 0x177e3cd8585110d 0x1fca193c3271051)) (q (w 0x71e40581c7147e 0x28a204ec2a70139 0x165c07e45e98a4e 0x17ae0888c4c8b2f) (w 0x20a2303caa30dc9 0x21fa30bc7e104d2 0x2b0c29e47098a72 0x125c5e54713841e)))) (q (q (q (w 0x1cb62e78852892f 0x1ffa397c5cf1081 0x10ac1b687c90e26 0x1cb4397845b0b9e) (w 0x1c4e590894a88b7 0x1fc42158b1f14d9 0x1eec42088351012 0x5945f1845b0e26)) (q (w 0x594470800282cb 0xc2bc85770aaa 0x110457083f082cb 0xfc625f84450df6) (w 0xc1f8816510fd 0xfc6004806882cb 0x1f145f782eb1391 0x93c5f187fb1026))) (q (q (w 0x114c31d89cf06d2 0x15e42aa885d0df6 0xc47081650006 0x15542f1416590fe) (w 0x1c8a22dc0030af2 0x10ac1b6875713c2 0x21745f78bf9148a 0x10ae41e884f17c6)) (q (w 0x29142ac8759122d 0x221c44088290fc2 0x24b41b4863b049e 0x155422d842b08a6) (w 0x21fc00181650aee 0x1104308803882cb 0x5960b284bf0a36 0x23ac4408a4514f1))))) (q (q (q (q (w 0x116e2c2842b8f32 0x204c5f3892d11c5 0x59400185790aaa 0x1a9c2ac8c9c82cb) (w 0xc6c3cf87a50eb2 0x2caa389c45306d2 0x1e6447581890b9e 0x110425287130636)) (q (w 0x1a142bc855508b6 0x183c01c80030d06 0x114c433418982ca 0x1d642ac894b06d2) (w 0x315441989b70f5a 0x62440e8891108e 0x1a145f185770aaa 0x191c43f800302ca))) (q (q (w 0x21744ff8b5682cb 0x220c440887317b2 0x62644381650c8e 0x116e2aa892d17cd) (w 0x116c2be845f1079 0x2fbc5b888290d0e 0x30dc409884f10ba 0x6240b280030c8e)) (q (w 0x6ac1164189910e 0xdcc414445b8352 0x2f9c2298b7100ce 0x160c3238455186e) (w 0x21ca22fc1650aaa 0x2dc459188290df6 0x20f43238c371102 0x213c2e4845f0afa)))) (q (q (q (w 0xc0b288131106 0x16420c4c8870312 0x1ae43d78a05137e 0x64c3ab875b0f36) (w 0x4445ff41938a4e 0x24b426084c50d22 0xe404785830882 0x133222fc6470b76)) (q (w 0x9c17f860f828a 0x1ac1b984528e27 0x1a445ca8b150e26 0x111c49687550982) (w 0x23c22f8ba90882 0x9f432385bb0072 0x117e001818902ca 0x14e43ad87af0665))) (q (q (w 0x341a8836918d2 0x2f8c24e8227021e 0x13042f181bd098a 0x111c02785e3050e) (w 0x191c2dd80390882 0xc0b2845f0aaa 0x125c348404f8312 0x110431d84c1098a)) (q (w 0x191c2dd8039011e 0x13c144818902ca 0x1724441404f8006 0x21cc19488808313) (w 0x194c3d08883107a 0x2592194cc37110e 0xca222fc165009e 0x15f40b286470a86)))))))) (q (q (q (q (q (q (q (w 0x2172194c00308be 0x2204441883d0326 0x221c4098c3718d2 0x204c21583208327) (w 0x191c61b83e3110e 0xca4001804f02ca 0x59432381928653 0x64e001845f0afa)) (q (w 0x1fec0c482eb13bd 0x191c1b48be31026 0x5942aa819308a6 0xdc5e443298652) (w 0x191c2dd8039088e 0x64c22a804f02ca 0x24b2027c87f0652 0xb8450d41658cf2))) (q (q (w 0x204c3f0884f10e6 0x19458a41939052 0x13e321804e8653 0x307a215c5610f89) (w 0x2b5a22fc2870516 0x1ef441081c70dfe 0x14ba0e3c8591456 0x20ac64083eb149e)) (q (w 0xfae40a888d10ea 0x11c24bc86f0331 0x1c0c4c0449d84ce 0x1b340cc452f8332) (w 0x1e94353858c8a87 0x163625988290dbe 0xe9e12783a707d5 0x71a1f5c04f0c79)))) (q (q (q (w 0x93c13e82890b1a 0x117c43988130326 0xfac22f83a7110e 0xe9e231885c838f) (w 0x38a1f5c7030331 0x13c31b44638182 0x12722c6c1c70d06 0x2dc224ec2a90412)) (q (w 0x20a42c681890a1a 0x2142286c87f1026 0x1a1c31f82870516 0x71c027850d1026) (w 0x94429741c78b1a 0x71c443450d841e 0x1276170849c838f 0x29b2297c55b0f85))) (q (q (w 0x190c0e3458d9182 0x178e1708568838f 0x117622a845d08a5 0x2c237fcbe30e45) (w 0x10fc1af40b18366 0x1c4e17e8b7486bf 0x2ac2168c67f05a1 0x82459e467f8282)) (q (w 0x1cde1048b528e5b 0x7922e8c5270ba1 0x145417c41e586f6 0x9610a802485f3) (w 0x1432057c0af1769 0xb240e5450d85ca 0xeae28183aa8397 0xaca194c0070651))))) (q (q (q (q (w 0x175435642b3959a 0x17563d58afc8a2b 0x20f21c6c0110719 0xe9c42746ad8aee) (w 0x127624e8828874f 0x1d56145857d0c7d 0x191c62b477b8172 0x1f4e2d88c2a8f7b)) (q (w 0x150a316c2070c59 0x150e10382e504a2 0x8021b1c37106c5 0x21fc44187c50ab6) (w 0x221c5ad883c86e3 0x2026441887f10e6 0x156c0f485c50b79 0x20a43e288871102))) (q (q (w 0x19a432b45bd90fe 0x19a6128897c8b8b 0x2d7240fcc150ab1 0x202442748538602) (w 0x21be2be86369013 0x178e06e82a70bc5 0x202632186471011 0x21ee410825b0fe5)) (q (w 0xcbc4f38c5b0ce5 0x8dc3a08c4e865f 0xe841e984268ce7 0x11d441a48918746) (w 0x253c337447588fe 0x177c3d54835908a 0x71c26c864717be 0x20122efc6430c96)))) (q (q (q (w 0x207441987cf13a2 0x1fe44e887c2903b 0x289a422c811104e 0x4943dc4893933a) (w 0x46608c8a32912b 0x1f3c40281251835 0x288c3294897911a 0x27c2259c8970966)) (q (w 0xa0401681f905fa 0x192c0e384fb09f2 0x177c4048a490d0a 0x307c4d288d8912f) (w 0x177c4048a9b112e 0xd42404c6470c96 0x341bb839f16be 0xca417e801115c6))) (q (q (w 0x18f42aa80390966 0x30dc2dd845f0d3e 0x190c427802d10e6 0x177c3238809175a) (w 0x71c27d84f909b2 0x220a194ca490c96 0xc52259cc370b7a 0x81c5a840b5816a)) (q (w 0x7c60f882c2862b 0xb0e33789510ca9 0x10ae41e842b10fd 0x164227cc1e90f69) (w 0x1d541c645918a4e 0x192c0e3438d8d0e 0x71e19483a709de 0x153a194c72f107d)))))) (q (q (q (q (q (w 0x15222dec54b07fe 0x15221fcc3fb07f2 0x17b21fdc54f0eda 0x177e2a7854903b6) (w 0x242a397ca1f0fc1 0xf3c33648098cf6 0x7742f643cf8b1e 0x24cc465854a912f)) (q (w 0x6416d489f87f6 0x232e1c9851c85b7 0x245e1d181630c79 0x152a4a7c38708a5) (w 0x15224a9c1d303ae 0x19aa4b9c3fd0802 0x25bc0164979935a 0x25f634288e492f7))) (q (q (w 0x1d4a4c0cb2d0625 0x105c48b498d93aa 0x18da48bc5bd06fa 0x262c4f649a58cf2) (w 0x2c024d6c1390506 0x1c1c29e49bf8bce 0xdb4092825f00ba 0x2756144846093a3)) (q (w 0x204a259cc030965 0x15324ebc7e10e6e 0x190c2dd49df826e 0x2dac40849f18072) (w 0x158e2b1883c9023 0x27fe3c5879b18ad 0x21844208c210f91 0x157441e48899112)))) (q (q (q (w 0x1b4636888a88abb 0x2e5a50dc57502d5 0x42c0b54a1f8162 0x288e0f9857b025e) (w 0x277a514cb9d0c65 0x157443f49df8aea 0x291e2b989be9487 0x220c2b1c5631109)) (q (w 0x1e763ce87c49493 0x6940c34a4f9106 0x20a413987c4834b 0xa8604282a084e7) (w 0xaca0a1c0fb0285 0x1ce2159cacd072a 0xe5620781eb0de6 0x972388c5a70e21))) (q (q (w 0x1f42477c2e511de 0x299a540c7ed169a 0x724a8ca2712a2 0x10d425e41b18362) (w 0x4e44c54aa18d5e 0x101c4434aa393da 0x434098816e880f 0x26b62b989ac82df)) (q (w 0x20ea24bc2b5092d 0x2b7223cc47508f2 0x13f451d840102c6 0x22b401b80630a6e) (w 0x115a031caff11be 0xdc00484551936 0x18da29bc4471792 0x2aae2bc8aa58cee))))) (q (q (q (q (w 0x111400484d106c1 0x114a557cb8b00d2 0x2abc01480cf128a 0x1d603a84549567) (w 0xa0c561c5371566 0x18dc31d85730512 0x19045f2486f90de 0x2c08b81690236)) (q (w 0x6400b83610406 0x2b3e032801300a6 0x111256bc26714ed 0x13f40158acf0cbe) (w 0x19e433d8aab09b2 0x19c43786350aaa 0x190c2b980751566 0x14c2224acf8afa))) (q (q (w 0x114c57b801909a2 0x1d45598065159e 0xc22567c57d0ae6 0x340158b4b0c8a) (w 0x276256ec34b128a 0x3427e8b4b0056 0xf641ad80390c8a 0x2c065e5801c93b3)) (q (w 0x111402889d90bf2 0x19c56e84530cf2 0x18d42b9807500ca 0x2766437867b0afa) (w 0x276426986651795 0x15f403a8ab3159e 0x19962b9886f0c6a 0x21bc332865f0881)))) (q (q (q (w 0x1fe417286688ccb 0x1fb2334c7df104e 0x27663e887ef14ae 0x1a9c559c6690ce6) (w 0x2b3e3d687b10e06 0x2b764f48c5b0cd9 0x2b3e4e78c69159e 0x19ec55586410c8a)) (q (w 0xa0c127886f0cf2 0x15c33288f10c7a 0x2c7e0678b8a9617 0x1fe2559c9cf1565) (w 0x2b5c41449d993b2 0xcbc3d686f9139e 0x2b3c03788130fc2 0x115426c86410c8a))) (q (q (w 0x19e433d8aab1616 0x18f4141886f049e 0x45a037c66511e2 0x6400d8053000e) (w 0xcbc3b18360865f 0x33c557415d82ba 0x2aca3b1c45708a6 0x201a557c7030d4e)) (q (w 0x2764386823505d6 0x1eb43d887030d4e 0x191432089cf133e 0x9c101816d0236) (w 0x14c47b84d909fa 0xe1c1b080190036 0x190c0ae87630696 0x19ec5558441088a))))))) (q (q (q (q (q (q (w 0x18c009824f11e2 0x18f4141867900de 0x19ca031c66510de 0x1c743818a271516) (w 0x18a037c71911d6 0x201a031c86f0cbe 0x31d410c82b5055e 0x321c52a415d939e)) (q (w 0x289c3d686f902ba 0x1fbc53b87ec8ccb 0x1c7403786f90fa2 0x2012332c9cf0cca) (w 0x2972339c2b5129a 0x19bc33585150c92 0x20cc3f7882700b6 0x1c0c33282190ce6))) (q (q (w 0x1c64475871b0f36 0x1cbc01f871d0df2 0x1f544a687d08a2b 0x145638c88eb0a2a) (w 0x19ca437c72f0431 0x46c38687030f5a 0xc5c07f81e102da 0x37410382e50436)) (q (w 0x21bc15a887d100a 0xfc28a87e10026 0x18c31e824f0516 0x37631e828b1052) (w 0x23ac31e828b17ad 0xd8206ec0dd0dea 0x2f24029834b0032 0x13642298455006e)))) (q (q (q (w 0x33c229405381ba 0x241a58a3d00d2 0x111422383d706c2 0x12944a8405380a6) (w 0x376332803f088a 0x14563cf8aaf0f49 0x57655988ff02b9 0x1bc3fc84db0fed)) (q (w 0x111457a803f02ba 0x15c28a8a67094a 0x273c06e84d908aa 0xf1404b8b9a81bb) (w 0x22e20aec6530cae 0x2e2a28ac737188a 0x199603a89450052 0x1152339c57911e1))) (q (q (w 0x1a0c31b470d89ee 0x1966154865890df 0x21f641984ad1041 0x20963fb82e51049) (w 0x209247bc4ad109d 0x2096336866b068a 0x108e51f84230475 0x23fe38187ad15b9)) (q (w 0x25363f78b1d1009 0x2a5c4a8c9b110e5 0x112460b89e2947b 0x16e449285b700a2) (w 0xb0a4f1c6770cce 0xdc4c64a5585ca 0x262c123498d8ea6 0x289a54bc13f14bb))))) (q (q (q (q (w 0x2c1c43942d985b2 0x13f2559c9b11557 0x10640678c0d0936 0x22b41bf88df15fe) (w 0x2acc58689b11346 0x268e57c827d147a 0x296251ec01709a9 0x252a4d1c9511346)) (q (w 0xa14230494b964a 0x241e48386329567 0x199a3aac6870ea9 0x2b2e26486b11596) (w 0x146c29180ab01c5 0x1c0c3d689368157 0x115a49bc80d0846 0x2b3e4b983fb019e))) (q (q (w 0x2b5e22880cf07f5 0x2bfe49280510d61 0x153c45681db01e9 0x1162585c37f0a92) (w 0x15e43484b0d86fe 0xe7a58ec63b0c7a 0x10743ee4b218842 0x17d62bb85f49647)) (q (w 0xb941288207092d 0x7fc2bd89ee964b 0x68e0d1816c964f 0x80a134c2690331) (w 0x4945ac4203835a 0xaec32a426184c2 0x28ec44842bb8b4a 0x28ee1ec84409123)))) (q (q (q (w 0x18fa597c28711e5 0x2b043fa463f8d0e 0x278e11089e2966f 0x72633581c90cdd) (w 0x98653688c104c1 0x2f220f3c1e70189 0x2a2c3a048c18012 0xd74028801c9517)) (q (w 0x1fd259ec441088a 0x21c259fc80d041e 0xeda438c857095a 0xeda5a2c1390ade) (w 0xf343248599030a 0x177400d85af0c3e 0x1e24475877c830b 0x28dc0de8b00879b))) (q (q (w 0xf6c22045af850a 0xf6e2d783d987b2 0x2402580ca911779 0x2212480c5730cf6) (w 0x11de480857508ee 0x1542df80a911f1 0xb3c14286410452 0x152a02ac65d07b6)) (q (w 0xcfc19c815b1512 0x30c186889e9203 0x152c2de85ec9513 0xcdc0fa815b0b7b) (w 0x191423b89011512 0xdc2d98925059a 0x1544af82270096 0xb3c1ed82850cba)))))) (q (q (q (q (q (w 0x12e0b3833e806f 0x21ca02ac13301f9 0x136c426415b9506 0x7d64b983fa82cf) (w 0x114a166cacf08a5 0x28cc5b485ed07fe 0x144265844488ef 0x1154060851c8b67)) (q (w 0x17b601680c189ee 0x197622b8ad708a5 0x6c0bf8b130545 0x114c27a865c9203) (w 0x28cc2a5495f870a 0x11bc431413d827a 0xe761ac839c9507 0x68c0e24a8986f2))) (q (q (w 0xc745dd410b8216 0x5ce29481728347 0x19b20e2c6890a41 0x392290c5d905da) (w 0x33430740a98152 0x14a613e8b15004e 0x2b02307c4db1355 0x11c441e4acf8b92)) (q (w 0xa4015830896a3 0x2d5e13f893a96a7 0x17de10785f7147d 0x18f431d85770d21) (w 0x11044e684a296b7 0x2246448845296bb 0x199a5afc3df0341 0x2d961678b638d02)))) (q (q (q (w 0x2bf205fc4c9017d 0x13645eb4b6b89c6 0x55c08d88d508aa 0x1dcc3f086dd11d6) (w 0x2aa464c8a610eee 0x220c0f48c371102 0x1b420abc64f1052 0xc5c08485cb01ae)) (q (w 0x5640ca82110bfe 0x1b7438187790d4e 0x1eb43d787b1029a 0x7a43fd8bd705ca) (w 0x29c2084c82904e2 0x138448981050812 0x1de435381590c0a 0x1e7c3d087a50dba))) (q (q (w 0x1f8453088af0b96 0x3c0f4810911aa 0x1f82084c82904e2 0x3ac46a86d70a26) (w 0x1be44758a2517ae 0xc4c38e87190dba 0x19244098a450552 0x6dc08485a90b4e)) (q (w 0x13641fe8545005a 0x14c422a870d08ae 0x20a4138800f03d2 0x9c4007888302ae) (w 0x2f3c57b40eb9052 0x1ac42648b7d0882 0x221c33c870d143a 0x258c2c1883d01d6))))) (q (q (q (q (w 0x1972075c4570b0e 0x15c41bf88ad0802 0x53621189d88213 0x320abc34510d5) (w 0x2fdc3df406180c2 0x17c20acc7c90f76 0x213a0cac029004e 0x307a108c86b085a)) (q (w 0x10bc43543458c8a 0x1d6c5368a8487fb 0x21fc2bc87c50e0a 0x102655285550ad6) (w 0x8d417586451025 0x1f1412981250812 0x2a942b5887f0af2 0x1f8439787fb0813))) (q (q (w 0x102631584088847 0x10243fa842f0fed 0x15dc2b582151586 0x21b2204c643154a) (w 0x20e43e087f713a2 0x13863158627085e 0x15dc2b589c51585 0x24a43ed4513954a)) (q (w 0x19dc20484e10a26 0x2a942bb856b0af2 0x2e2c22344098c86 0x114c22b8763019e) (w 0x1f0459c87b88c0b 0x1d6c3d6853d0102 0x1f22040c7050e06 0x20445e86d1903e)))) (q (q (q (w 0x1b5e63b862b0c4e 0x15dc26489e30d61 0xca44e446dd954a 0x18ac31386d70f76) (w 0x1ffa313c87f18ee 0x1b7431387fd103e 0x18ec127860506d2 0x2174561864118ee)) (q (w 0x1914204864309c2 0x15dc2b585550af2 0x2172204c677154a 0x21821fec64307fa) (w 0xd12270c85f137a 0x19dc5528579125a 0x2df41d943458812 0xece26486b11596))) (q (q (w 0x1d40328067068a 0x15ac1fe892d0a6e 0x19dc2048aa50aee 0x102433b88e0868b) (w 0x59c4254345868a 0x190c1a2821082cf 0x2a942bb8a1c868b 0x2a92204c43907fb)) (q (w 0x1c0a246278d5a 0x51612482471442 0x2ce2124c6771251 0x1d6c403880f0f5e) (w 0x1b44092853d147e 0x1b741b48081108a 0x18ec3028c77049e 0x15dc2bc85550a26))))))))) (q (q (q (q (q (q (q (q (w 0x19045f186450c86 0x15ac33b842307fa 0x11b43df4081954a 0x1bfc2368b3e87fb) (w 0x144e5f1853d0eae 0xdb440682eb0bed 0x4945f1825f0a26 0xd142bc808107fa)) (q (w 0x1914552856b0c82 0x1eec2c688408103 0x15e42aa8081022a 0x15ac32086450aee) (w 0x1fec2118249154a 0x2045288aa48103 0x45661286268103 0x204c41485e310e5))) (q (q (w 0x19041d988810fc2 0x93c03a806500ce 0x15ac427863b0a6e 0x4542048aa50aee) (w 0x21fc32286770102 0x19dc4968aa50ad6 0x11b43ed40658102 0x19dc4708064822b)) (q (w 0x4cc46b40658102 0x96c12a87d48103 0xd165e1851e8493 0xe2c1f980290155) (w 0x1f5413887b28157 0x9ac13387b886db 0xadc375436d86da 0x3ac3e243b38b52)))) (q (q (q (w 0xff627f888c81d7 0xa406f84f71721 0x108e34388728813 0x152227fc5c912fd) (w 0x2c3c0e34513870a 0xa2c47481c68a7b 0x1f5455f8b728b1b 0x2aa45b888128bc7)) (q (w 0x30dc32588871052 0x64a2c6c58d0c86 0x16340e3864b1362 0x14f62c68a9b0a7a) (w 0x2e0a2c6c1091269 0xcb425145f7826e 0x23c25f8ae11386 0x14543f0432d889a))) (q (q (w 0x2b144e78447007e 0xe0c4ee864b0b36 0x31644604383805a 0xe0c01483890c4f) (w 0x93c2a5854902c2 0x2c3c19688870d22 0x23a4141828b0c86 0xcb629e85730c6e)) (q (w 0x14c27784bf15e9 0x23a41418b0f0ae6 0xe0c2fb832c8707 0x1064348432d8a7a) (w 0x15340b183a3082e 0xc14069438986fa 0x31c4073864b0936 0x23422084470f0a))))) (q (q (q (q (w 0x1a9c0a640d3801a 0x31dc3cf87a50e06 0xc8449b8a8081cf 0x192c63b80e71022) (w 0x34c1c9861f0b36 0x18dc32188870d22 0x12fc2798b5c81cf 0xde4006808d01ce)) (q (w 0x152408d813302c2 0xe24016858d0a96 0x15cc31b832d0bee 0xa2c1278643161e) (w 0x39e29e88e90506 0x1c0c10d85e3188d 0x3fc4cf87ad0df2 0x74462c839702da))) (q (q (w 0x7d463b89cf026e 0x25cc5b484f309de 0x128c61b864b09b2 0x1a0c01f8ae11702) (w 0x2c3c226808f097e 0xa0c145824f0c86 0x14f42b9863711d2 0x86c63a414d81ce)) (q (w 0x1eb43d886f90d4e 0x5b407f8b2b139e 0x11141cb803f0c96 0x2c3c24d81618882) (w 0xa0c44385c3049e 0x23a414586910c16 0x14f407386370c86 0x25a400e41d18ae6)))) (q (q (q (w 0xd741cb810b098a 0xc160038bc91702 0x1e7c3d28057155d 0x129421f8a67007a) (w 0x34069808d02c2 0x153c0e8864b060a 0x221c2e1824f161e 0x42430588c90506)) (q (w 0x53434886091512 0x18dc32188e90516 0xf62b9853d01ce 0xf40b185470745) (w 0xa2c0a686910c12 0x15cc31b864311d2 0x236c3fd403d81ce 0x46c3258c77139e))) (q (q (w 0x153c3138842811b 0x178401e8383011a 0x2c3c321814d0d22 0x23a4141828b049e) (w 0x170c29e85730c6e 0x99c3f7403d81ce 0x1532046c2490fa2 0x247441e40d39192)) (q (w 0x18f4145869081cf 0x53632181098c6e 0xfc443864b0a29 0x1fec103814d089a) (w 0xa2414582830fc2 0x14f461b863d049e 0x26bc445414d8c86 0x2f8c634883d1296)))))) (q (q (q (q (q (w 0xac42ac4161986e 0x261444581d193ee 0x30dc634883d07c2 0x1e643ac877911d6) (w 0x1294329879f0f42 0x2a4c0b0885d0882 0x190c0478873186e 0x5342aa857d0072)) (q (w 0xf429e86430b76 0x9262bc886e829b 0x2aec43a42b1829a 0xcb60a68582860b) (w 0x227a1c1c0630211 0x11444f2438981a2 0x85a1c9c78315de 0x15c42c643e1927e))) (q (q (w 0x7c01085da882f 0x126e4ce88bc8043 0x183a1f5c3eb15b5 0x73c5d844c58952) (w 0x20744ce83fc8a2b 0x145419c43fd911a 0x2ca44264515867e 0x2164425880b1042)) (q (w 0x1ee412f87ee8ab3 0xb7c594458d8f2e 0x217c2ad87be8bb7 0x11d423c884c8bc7) (w 0x19ac41789da88f3 0x111405383448bef 0x35428e43458996 0x1ae003806a81ab)))) (q (q (q (w 0x242034c00700d1 0x240484007800e 0xbe017800c8013 0x982006c0870019) (w 0x83c57540878abe 0x98619680028123 0xfaa196c64f0965 0x8c403743eb84a2)) (q (w 0x143c28881f080df 0x194a0f8c4c71712 0x114a259c5e9090e 0xfce21283f309ea) (w 0x76213fc27f1545 0x8f2006c061001a 0x1c0c47588b10eba 0x19aa030c79f0f32))) (q (q (w 0x8f626c845114ca 0x1734173c2e70cd9 0x183e2ec82e68a23 0x100425d88c70675) (w 0x24944b581c501c2 0x2c9c31285ad0b72 0x7160ff84210af6 0x15c41bf8b0b1121)) (q (w 0x16e648e80110b5b 0x109401483f5191d 0x23443780dc884b 0x1943398a9b0af2) (w 0x189e1418b1c81bb 0x6d407e81cd0409 0xf4c1f941cd8302 0x1bec22085b3018a))))) (q (q (q (q (w 0x19de4d885b8840b 0x3f2356c0cd00d5 0x2e24326810f0302 0x35c18b4181811e) (w 0x136445642e385c6 0x1b5e14588e88da3 0xdfc34388910022 0x19e452546dd9496)) (q (w 0x139c174866e8dd7 0x95c10380ba8dff 0x25042eb895a8177 0x1d761eb83608eaf) (w 0x1d8e01d80c70011 0x31e3b180c7000d 0x74c07d81a51291 0x24ec12380c70546))) (q (q (w 0xb040e5827905ee 0x3840fe801c834b 0x1a240de8339066e 0x1d8e12f87c48673) (w 0x30dc3b18c650ff5 0x20a43e28277110a 0x21723c1c7c504e2 0x11ac41e47979296)) (q (w 0x1f5625488728f93 0x1fde44085a51175 0x2a7a3ffc8c90c3d 0xe141c3806712f6) (w 0xb40fc861c900f 0x13d427b880f9192 0x144c54f48118d12 0x2044229481d9192)))) (q (q (q (w 0xea2408c59b0f2a 0x1a24529881106fe 0x192c43548118f2a 0x2324539880e905f) (w 0x10843e4480f8d12 0x21743ca8903110a 0x7f45c447c99022 0x1a243e486250a4a)) (q (w 0x166c3ca880f01be 0x1fec0c183ea8f93 0x1a1452643eb9052 0x155457d8b9c901f) (w 0xa044628a1c9073 0x131c22248418f2a 0x29b402b87069087 0x2e3c29b855500ea))) (q (q (w 0x186a383c1250c6e 0x10842fa838d07fe 0x2174236883d0aee 0x22042cd872f0e0e) (w 0xf8c3fd887f0d0a 0x2a6c00887c50f06 0xe3637d864f0f2a 0x442fd43ff9082)) (q (w 0x28741a98a9b0842 0x1cbc365873b087a 0x1bec3f0804707fe 0x71c4358211095a) (w 0x1e545f1838d109e 0x11c2b58902808f 0x26744ab40478f2a 0xe3613e8af886a7))))))) (q (q (q (q (q (q (w 0x1dfc3ca8ba901b9 0xabc10482930b8a 0xa0c06e43ff8952 0xffc58345f58c7a) (w 0x1e542bc8ba687ff 0x1eb43818a108bf7 0x17ec3fd82eb144a 0xffa2fdc50317b6)) (q (w 0x2a6c3ca43ff84ce 0x21ac2fa853c8e0f 0x2174383882907fe 0x1e5414985790bf6) (w 0x285c2f843ab8756 0x19c40e43ff8c3a 0x15b41bf898f11be 0x11a4439453d8f2a))) (q (q (w 0x22144d88a5a8be3 0x14f442e879508de 0x11ac442453d907a 0x26c42fac53d08d7) (w 0x12a441745fb8f2a 0x1eac3cd897d064e 0x21cc1d589891026 0xe343f0856b0b86)) (q (w 0x17d62fd87950bea 0xc0c126854708ad 0x1c3443983ab1026 0x2174033838d0fc2) (w 0xeae3ca88c90bea 0x14f223ec47d0a79 0xeae1d588850906 0x11f4442856b0a91)))) (q (q (q (w 0x221223ec7950756 0x21cc4d885f58906 0x11f63ca853d08fa 0x1fda2fdc2450aa5) (w 0x246432883cb016a 0x1e6c47586a70636 0x1e2c3c487930522 0x1f14414853d025a)) (q (w 0x2212096c64f0f06 0x1e542b7812d0ad6 0x6dc0a083010a96 0x11f457882dd0756) (w 0xb406886a0825b 0x34623e8387025a 0x934403856b0be9 0x11f429e87950cfe))) (q (q (w 0x11fc43940d181a2 0x19c29e870d025b 0x20bc40940d181a2 0x217423289508523) (w 0xeae3ca853d01a2 0x220223ec9b111c5 0xeac23547078b46 0x346068885d0a7a)) (q (w 0xeae3ca856d0751 0xd1c1f4858b0e49 0x241c04b84950926 0x1f2463c40978962) (w 0x1f821a3c3ab1022 0xd1c3c743ab942a 0x20f455e8c32868f 0x19b42e187950906))))) (q (q (q (q (w 0x11ae1a380d10306 0x13dc46485510059 0x14f6210837f115a 0x217429e84f51159) (w 0x1554241883d08de 0x11ac3d686a304ba 0x20a43fd87950b36 0xd1c068848110e6)) (q (w 0x1ec404d871e868f 0x26e15c866d1682 0x2212235c9a30fc1 0x14f63ca8347125e) (w 0x18f401e89a30519 0x15ac29e868501a2 0x15463ca8347110a 0x1eac3cd897708d5))) (q (q (w 0x154443584a91672 0x1a14341882910e6 0x3443fd87950a7a 0x18da068c347110a) (w 0x243c18a43478d0a 0x1e0c04b446b840e 0x2dc1f48b270fee 0x7240bb84910b86)) (q (w 0x23ac387866b0cde 0x12b438387950c9e 0x108441e4097885a 0x119c312453d8906) (w 0x1e540ff86890b36 0x1546068887e88cf 0x119a2c5c4b11425 0x2de2233c7950a7a)))) (q (q (q (w 0x2e24582453d8842 0x1fdc2e888808e3f 0x186a2e8c5510e0e 0x19b443585c30006) (w 0x18bc2cd80bd09ce 0x1a2438f87cc8e4b 0x1cee3ca8483107a 0x17442588ad30e29)) (q (w 0x268443587250246 0xc4e0866d0a76 0x7f40a986250b86 0x120c41e84210e76) (w 0x1e6c3ad88eb0eae 0x18cc3c587910f12 0x119c3e28783173a 0x3445f1859b0c9e))) (q (q (w 0x1a24317830f0aa2 0x7fc29e41238f2a 0x38414d44678d12 0x213c5c48525170e) (w 0x7e4001886b012e 0x170c615861b02a6 0x48c26c862f0cd6 0x18cc3c488eb0022)) (q (w 0x20e432784670f06 0x34434483a90842 0xe3c7859b0f2a 0x11e00180471109) (w 0x2b2204bc9c50a6d 0x2212023c84f008e 0x48e3ca8003138a 0xc4428bad0f29)))))) (q (q (q (q (q (w 0xa6e236883c82a7 0x10dc45a448382a6 0x1bdc39181731416 0x15c36d81550e02) (w 0x3c01c807510d6 0x120c42e86370a6e 0x10ac3fd8125040e 0x2a6c47087c50f06)) (q (w 0x3445f187070b36 0x11c3ca86850aa2 0x1f843278003110a 0xe0a9883d0246) (w 0x11e2bc867300a5 0x21bc029c039011d 0x1e5406881c7025a 0x1a0c09641238b36))) (q (q (w 0x13a20a9c795125a 0x21741c780d10a6e 0x2aa0aac15308da 0x312055c4530696) (w 0x10de00c841f07ae 0x77c25285c312f1 0x2d0c0f9817b088a 0x1b0c03b417b803a)) (q (w 0xba406b803f0332 0x24c26587f7088a 0x19341b581b702f6 0x90c3e2802d001e) (w 0x9042aa84d909ea 0x18ec31c805700ce 0xd9c03a86370156 0x21cc341843706c2)))) (q (q (q (w 0x1e54327826708fe 0x15440688be30e0e 0x21741c781550246 0x54c3f082b508da) (w 0x80203bc0031052 0x10ac03b800301a2 0x114a055c0d1071e 0x11043328075163e)) (q (w 0x34425280d7888a 0x60c56a865682a7 0x2aa0aac7fb0006 0x25da055c7950ce6) (w 0x1b34427879f02a6 0xad40688be308d6 0x1f8410380031052 0x54c0aa417b8ff6))) (q (q (w 0x81c0bd842d109e 0x96c05587e1056a 0x48c43580770ff6 0xc414846d10ba) (w 0x9d44144077871e 0x2d617480b48157 0x18ca03bc0770be9 0x48e001882904ea)) (q (w 0x2d0404d81271541 0x1fec0c183eb0a86 0x20a42a88be30e0e 0x22042d280d117de) (w 0x49e0018c030fc2 0x2dea0a9c4f70d41 0x82c083417b89ea 0x1abc10c821f0da6))))) (q (q (q (q (w 0x15a404d86f900e6 0x1a9c1a4419984d2 0xdbc1aa80db0376 0x1c9c35986f10762) (w 0x1b5436986b70d2e 0x129428e40db8d9e 0x1e7c4fb865709b2 0x38c37a86f911d6)) (q (w 0x1d92022c093008a 0xdbc1aa85950d7a 0x1a5c39481750762 0x1fdc35580150dc2) (w 0x83406d8107008a 0x1c1c2f9862b0416 0xc414855117c6 0x22042d280d117de))) (q (q (w 0x1dc41e87950842 0x1fdc47582ac802b 0xf8402286f5097a 0xc2a88707042e) (w 0x1e5421085030b4a 0xe72022c077107a 0x28cc54f409386ee 0x93400a804501fe)) (q (w 0x7740cc82e905c2 0x6dc0fb81350c3e 0x49c0a9817b005a 0x1c1c2cd87e11806) (w 0x10e400188290aa2 0x22042d280d117de 0x11bc42e80930a06 0x1dc41e87950842)))) (q (q (q (w 0x2edc0ee861e802b 0x54c0bd802d03ee 0x139424940458842 0x192c03c862b10d6) (w 0x1c440982a3046e 0x75c3fb82a50ca2 0xc4c18b8a39127a 0x7dc0f6861f05c6)) (q (w 0x1e542f9859b036e 0x1c0c2af8b9d0aaa 0x1a9c3d587210f5a 0x1bbc3fd89550f62) (w 0x18c40c1809b0d36 0xc41480d117de 0x154438388810b4a 0x1e60bd802c80e3))) (q (q (w 0x1084237885d00e2 0x1c603b883d0f2a 0x7ec18b8b8901a9 0x65427b861f03c2) (w 0x25543d886a700e2 0x5402287fb0306 0x166c210846f10ba 0x20a403b883d0f2a)) (q (w 0x3445ce85550006 0x18c42a888810abe 0x563e681230f1e 0xae432b84b1105d) (w 0x1e2c3cd8a79148a 0x220400a878911d6 0x11600188290aa2 0x1b841f3804d0a7d)))))))) (q (q (q (q (q (q (w 0x11435587f70932 0x29e44fb89b705d2 0x1c1c4408bef0b4a 0x1e2c35c80d117c6) (w 0x23ac30787910eb6 0xc41480150f12 0xba450640158aa2 0x1dc490883c808b)) (q (w 0x13600a88850f2a 0x137c3fb89430755 0x23ac0e48835008a 0x1c1c3a7874d0f36) (w 0x54442857701a2 0x154403b883d0f2a 0x16d2038c0031052 0x28bc4758411008a))) (q (q (w 0x1c43cc85d90bae 0x12a426d897712f2 0x238c409864b10d6 0x1345d4868310e6) (w 0xad42a887070be6 0x22142bb89430fc2 0x1dc41e8795002a 0x20d2022c0031052)) (q (w 0x81c46681550a0a 0x96c0c180d1056a 0xc41480450ff6 0x1a0c439846910ba) (w 0x544428795009a 0x8ec46e853e80e3 0x29e43d687030eb2 0x24743e281251102)))) (q (q (q (w 0x11a442e80710fc2 0x96c026868310e6 0x1e5402287fb0306 0x20f400188290aa2) (w 0x5600a888500ee 0x2fbc41e879710e5 0xdc2022cbe310fe 0x13643788f11286)) (q (w 0x1c64cb87a71581 0x1de135825f0fa1 0x110204dc1dd1869 0x745c4851b07a6) (w 0x36e3248c3681a3 0x81c1728ad5115d 0x1154231851c81ff 0x3aa091c5b30df6))) (q (q (w 0x13d4228838b0ae6 0xd2c26383d30246 0x602091c6fb15ee 0xe142a28c6b1202) (w 0x1d02093cb890cf2 0x31a4414825b11fe 0x1c5c2cc41558ff6 0x5a40aa85ef0406)) (q (w 0x44400588130292 0x49c2c1838b13aa 0x2e340148027060e 0x2e2431a86fb0026) (w 0x16cc22a80c700ae 0x52604784c7170a 0x6bc09a813118a5 0xc040c041559796))))) (q (q (q (q (w 0x1514016812718d6 0x5542c1894f070a 0x2e24063814902a6 0x111c047844108aa) (w 0x4c31a8123178e 0x1f3a091c6790b66 0x196435288471332 0x49e11d80610e0a)) (q (w 0x20144a68b1707d9 0x18418d4149824e 0x13e2030c7ef1066 0x1844418149024e) (w 0x193408d81cd0b36 0x24044098c770302 0x88c6358b8d060e 0x15c06384470442))) (q (q (w 0x131c5c4845506c2 0x1bec25284bf0a1e 0x93c4a186790b66 0x257c47889630c7a) (w 0xf4c09e85ec80c3 0x11141b0822318d6 0x257c1c380610882 0x1112030c1230c7a)) (q (w 0x2ae2063c4410cca 0xff410788291666 0x49e3fd881318ee 0x49c32486fb0099) (w 0x93c03080c7094a 0x48c4a1863d11e2 0x2a7a026c6790df6 0x444086801d06b6)))) (q (q (q (w 0x4d45db81cf02d2 0x2e8404d855280c3 0x250c03085830282 0xb42228b8b04fa) (w 0x13d427b850f178e 0x4c026845308ae 0xd84223404d8b66 0x13dc030cb8b07e2)) (q (w 0x60204dc45308ae 0x111c6358223145a 0x26c57b83850a8a 0x131c5c484c90b06) (w 0x18ec102892d0512 0x1f82026c04d0c6e 0x16642cd88d10e6e 0x7c4409864d02fa))) (q (q (w 0x31c42048455005a 0x13245aa828d0776 0x15041c284c71712 0x11043c28573070e) (w 0x18dc0268537011e 0x23e01f863b049e 0x1be453d88b50435 0xaf433587ad0f56)) (q (w 0x21ac4408aa91172 0x1f1444387e10e5e 0x2594063c649186e 0xbc26c832b0cce) (w 0x14c5aa80d1018a 0xefc5e783d30ae6 0x199456280190036 0x23c1a5835f15ee)))))) (q (q (q (q (q (w 0x93c31b804d007e 0x1144075408f8c76 0x160c5be83871722 0x23c1f1828302a6) (w 0x23e31d86370a5a 0x2df42928bcf07e5 0x31ca075c441088a 0x8f2091cb4316aa)) (q (w 0x132457285e70c32 0xa0c121858301d6 0x18dc31d804d07c6 0x13dc27a802d08ae) (w 0x210a075c08f08a6 0x13dc075809b1716 0x23e047845308ae 0xa8c4438c3713ad))) (q (q (w 0x2b9405285e7112e 0x2b8401f836d0b06 0x86449583128137 0x20a415382e104ce) (w 0x204c0f080a58412 0x214c09a81690fc2 0xfc00986350136 0x192405288128137)) (q (w 0x1f14196888303d2 0xa0c3f088871052 0x45c04d863d0cba 0xb45c583610016) (w 0x13dc00c8017015a 0x114c22b812309ea 0x110404786790d0e 0x26e0268445007e)))) (q (q (q (w 0x92c12686350711 0x31a052c4f50cfe 0x2944b28445007e 0x136438689270cf2) (w 0xefc343836d08aa 0x31c403a808f005e 0x1341b0801916aa 0x110404d834b088a)) (q (w 0x1fac53b8832805f 0x1eac37c879b0642 0x204c4e7899f0f5a 0x5b453587170546) (w 0x291c09b808d186e 0x2ac40178573135a 0x115403a870d09b2 0xcbc16d8b5518e2))) (q (q (w 0xd2c1b080190036 0x111401f8ae10136 0x19e434380130882 0x111a017c04d011e) (w 0x1154229829709da 0xbc28784c70996 0x1662017c04d011e 0x1a8c617404d82fa)) (q (w 0x13944e040758f5a 0x15d449c408f8b96 0x90c304854c8137 0x29646f837f0746) (w 0x1bfc35b82f3075d 0xb3c28a8226818f 0xac097815e81d7 0x11fc34d80d8824f))))) (q (q (q (w 0x4be3ae844681b3 0xcfc0618ab501c9 0x19ec14382cf066e 0x4de2f1832281cb) (w 0x4f601580270a01 0x25e20a4c0b91025 0x1a1c471415589c6 0x107c26380c482bf)) (q (w 0x115c067806082eb 0x271c04b406188a6 0x5f63438a4a812f 0x2ec20c0c2870c79) (w 0x3ac11380a9004e 0xa1c33d80e5059e 0x5741a0807c81cb 0x124c2488a41087a))) (q (q (w 0x1de401f811f0e22 0x1cf43ac879b0e42 0x1eb43d587af18c6 0x17244bc866b054a) (w 0x21ac43f87c50422 0x220c0e3830f042a 0x213c203815b110e 0x15542b881c701ca)) (w 0x65a072c6fb0302 0x2d2426682dd01b6 0x3284409827d08ba 0xdb9052)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,128655813484653),(2,218257487577106),(3,981874339568910491),(4,981891931754954907),(6,7158160948402228273300),(10,15704498285),(16,13503521126143666995231),(18,131945355190313),(23,9187559536327413899464),(25,1315105519970877477),(27,9335119981415266427049),(28,129758010237125),(29,106663500800151),(30,1121524965579645097),(34,8634112177570030616680),(35,616566985609860894360715313321),(36,11476992165),(37,633895727164397243246023319712),(38,8781713157803979694253),(39,1049465171914481850),(41,1062977620265361621),(42,1040424983753687203),(45,1396146674501828639),(47,1342130966160039973),(48,7933059330579346538678),(49,1139547609352544425),(50,16980582641),(52,100066498166935),(53,117658684211351),(55,97024229988819073172430898),(56,279807698323500488745634242601),(58,1724984222613971048),(59,100067638190121),(60,1013428127148654750),(62,27505866598602031528951835),(64,1040449724912836771),(67,4464594007626648838185),(69,873801142920011931),(70,105565331554361),(71,4464621029776316555320),(72,1396163717200543799),(73,8560257641233065255107),(75,75264524570045225425731777),(77,1071983718397567145),(78,299612923976714479634269749268),(80,12886220955),(81,102265185853589),(82,5213176025363635754041924124074120),(84,1008907483748769950),(85,12885893177),(87,72543851211623300177567893),(88,15906611389),(90,14094753659933010886687),(92,131952670105653),(93,14094708654722727190559),(95,9335137998564702724284),(96,1013430876867526815),(98,9445746396615688061084),(99,14353287323233666211886),(104,9445746397715535069340),(105,8892375605648435757214),(106,1013431976714698785),(107,8486493184036211065014),(108,479136183784248837468421668698616580374556),(109,23021427557446900706516125769892058063891447267420),(110,616566985277810478990073602173),(114,75264487663039681584865448),(115,136901345747016),(119,9445818456959310553295),(121,1342132618984276011),(122,123710025162926),(124,1711436583582212125),(127,64984374976729243170824245),(132,9298280541413795692713),(133,8560068465856640999560),(138,117659824365620),(140,8818354411384903893155),(143,13208364209916566904867),(144,29017724957496355705962526),(145,968382783616680085),(147,6899870506421901877406),(148,31132717844420014532444178),(150,1835081),(151,995412629060599956),(155,7261682063566814223793992726593622),(158,122610177982639),(161,819750801170038951),(162,569519823581780690674327601320),(163,72542633564371649588830312),(164,131953878958133),(166,1121528264315855017),(169,123709488029855),(170,4612181464970041155644),(171,14631485535),(172,886435798184887008473612345384),(173,15034171487),(175,9482747956308877836347),(176,623994323983120700668149243991),(178,1139547610023387317),(179,1008926177526276180),(183,70124486763725866201800840),(184,14056842373115293614154),(185,1878057675569782834),(186,77380144799406823090684060),(187,12765570287955625025562),(189,123709488226505),(190,1121523315909402817),(194,8892389116999288594608),(196,16107036775),(201,1008922877649961140),(203,563010433809350718),(205,63477127479320857947126278632946237496),(207,74960485212608110951465124),(208,29017208394613598349262876),(209,105016045346974),(210,8634058117330259861685),(216,130305819451548),(222,112163139592373),(226,633901773564549390001686151337),(227,136904634491092),(228,25636356143),(229,869297544702107805),(232,14094924879185377558631),(234,76171514195257414120825013),(236,873787398487720084),(241,228706539601976),(242,69823399142077063520346248),(243,9445746396615688061077),(247,50516667710399487297460786918454509576),(250,1044962122109862046),(256,8634112159975696826472),(264,14631469139),(277,14094348402495188680798),(279,8154307658476785270941),(292,136905372737705),(302,1693419987324641335),(304,8855491125801930940616),(313,105564391546937),(319,1044962120096473257),(328,737338),(330,1076488969238864046),(331,98966516719765),(333,1638487),(334,11585118262331840045098),(336,52177918696913520918137652931182428178),(341,8892344074404200194208),(342,210013633863759),(344,1121524965176991913),(345,14316384837784073576507),(349,1711436585058607149),(351,22971952030670855738851356),(353,563009333357953084),(354,15385080012813586153546),(358,127558852731078),(360,1139543211641413805),(364,7084387493899106238556),(365,1135019818925662388),(371,210014103412783),(376,14094708618988599263279),(377,213862461562910),(378,309507981736482249234144673822),(380,72846451614928575923609761),(381,113262651236539),(386,1053968771675185248),(390,113812272791734),(394,1387155418501275701),(397,1711473424000327772),(401,7261682063566814223793992525217878),(403,1711473423597674588),(404,1053968770064572488),(406,72544183289037726044979325),(408,1720507014756220990),(409,210019204644974),(412,72846082585455016682127541),(418,633897843965294802699697062045),(419,136905372795073),(422,34156139382775537094877263),(425,1400672816265125943),(431,121509458256021),(433,13208364209916567281731),(434,123160269340847),(440,8855491124150113058984),(441,64987179291726390381420702),(449,75264487753124319992651945),(452,1044962122109927615),(454,1121528813870047413),(457,69823694298985043343114423),(458,15952379017738504635861429220750491688),(467,1753300),(468,1638521),(470,74960485185585962558963860),(473,37783101295548810526064685),(475,1085496718383702182),(486,13909926024142915027038),(487,4058770143806306730046),(492,15906545869),(493,1067470222628659369),(496,37782326334113491792052260),(497,136904298733751),(502,1711436585125814331),(503,7261696920056801952941164018335840),(504,107214598815895),(505,8855450583508270547144),(508,127558852665547),(509,1044962120969011358),(511,633898146602663654818626011310),(513,14020088508102268690485),(518,15385080012813586153514),(523,136904701567177),(529,141303955857504),(530,5192891137763879473142256918593685),(533,126457260343401),(538,218259165700130),(539,9445818456958303772864),(550,123709756711060),(557,99517682000020),(559,1121519465471099065),(560,842274297536159913),(563,8892393616748611903657),(569,72846082585455016682102953),(570,14228717665),(571,8855513644348816523427),(572,15034122440),(574,9187564043223226974267),(587,37781330218940710731005972),(589,115758447536633894559694889),(590,864759853636608053),(591,140754200043689),(592,96718529974004236287385648),(597,12215083159),(601,7708211955759178689984393063948379),(603,1711436584387567645),(604,7932973756138441334953),(605,9445737374571684036767),(606,29017651170518961221894172),(610,563010433809391707),(614,1121500773102297254),(615,1139534415682609309),(617,139103053717676),(624,70730646913557214284922918),(639,34155954726157224149139494),(643,1697925786579460155),(646,4611978784842451427350),(648,210014304739375),(649,1071984270166909123),(650,633897842784581568847011946656),(656,210013633601583),(660,75264118597542821405933727),(661,6288116494234704843226664334442552),(662,1049462422531268756),(663,8264898011888731611232),(665,4132561623149539852316),(667,8486470664937690136756),(684,5111721883152100250475793677271096),(686,109959283810407),(689,136352864542825),(690,210014304608303),(706,14020534418896909189245),(709,1711436583984865309),(710,105565331456057),(712,13355938164705535516714),(713,36574175502958530512158776),(715,8818602124757169373347),(719,111225344864161332294426697),(720,210014305083454),(726,9187559539625948684424),(727,959378883769442473),(728,132507057873052),(729,123709353795741),(732,9187559539625948684469),(733,138554573168874),(734,8855491125252241866918),(735,131957302050973),(736,138554371817629),(738,37782326334113491792052244),(746,228704727343163),(749,37782510941170765541081143),(751,8855491125252242129094),(754,131407411994782),(756,13355951675504417628234),(757,846777347407716521),(760,1835095),(763,14094393462681389973598),(764,139101912670389),(765,8781690619464139595927),(770,9335020892328329527478),(771,1346600480524247074),(775,210013633650735),(778,945901049773373126954203963448),(779,105565196853305),(787,9298280532615017980073),(790,37782916801080429493280821),(799,1121523865665151160),(814,1044962121573056710),(820,93700016026269979012497430),(824,1720435537103822907),(825,136905372377257),(827,9187519003930767466677),(839,824258248953856148),(842,2435168398105980977170),(844,216058464321554),(845,216059135492124),(846,220457182003228),(847,136902688047273),(849,3449209),(850,3481897),(851,3547457),(852,20737409086),(853,213310356422684),(854,117660563300503),(855,217708402933788),(856,139103322153108),(857,222656205258780),(858,72544109475046431921832072),(859,213860246470686),(860,3416427),(861,217708537167902),(863,233103042428978),(864,4464621031426389106729),(866,3186971),(867,3219739),(869,227055728476210),(870,231453774987314),(872,127008023060575),(875,136904701386921),(876,3252519),(877,11437233557519181594646),(878,75264487753128168283250881),(879,1711436584052072507),(880,3186987),(881,96718677764131257345040425),(883,16711614569),(885,1139547610426384585),(889,3350833),(891,3416373),(892,3449141),(893,136904298733749),(894,1085496718316462281),(895,210012828344351),(897,3449143),(900,13208904645170453823558),(901,3416379),(903,3383643),(904,1711436585461522509),(905,106115154436265),(906,23576414949485369715179550),(911,77380144799411771429953708),(912,3416411),(913,229254751731762),(917,3187015),(918,11585118260682169860122),(920,111225787599531549473243213),(921,72544035516921255206125618),(923,4612172439626495467540),(927,3449175),(928,1396148323836420118),(929,210022760693822),(930,7464813133368156222544847806677065),(931,139104932602039),(932,136904701452472),(933,72844901930781155104465056),(936,3514721),(937,828761848514101396),(938,1121520015763841193),(940,3449191),(941,3481959),(942,121509458256066),(943,3481963),(945,11274756151),(949,3187055),(950,131405465313438),(951,33854018603831621241389086),(952,1711436585461260333),(956,3481969),(957,77380440014859398977904693),(958,14094393464880010543198),(960,123159664599136),(962,14295793821),(963,123159933067357),(966,4612231013362907709496),(967,1835129),(973,3416445),(974,136350717059177),(980,7859249834636969795720),(990,1711499814493986876),(998,1736825),(1001,596759038692803501859083255964),(1002,123153691680859),(1006,7859249836836194402440),(1010,8855491099960051826794),(1011,8855473085561676660904),(1023,72846488539946319787458718),(1028,1139547610426122409),(1031,1121528813870129336),(1037,210022426263646),(1039,481942341646073918),(1042,14094294374693494767726),(1047,1531994),(1050,14094366441083625717854),(1064,131953476304955),(1065,842274297670394025),(1076,792339660444993427652395933748),(1079,136905372795105),(1080,9150566961835326505053),(1085,954868686333313081),(1086,9298113881829974696000),(1092,7261682063566814304858785549402167),(1097,1400725049712230494),(1098,7084306385671010312231),(1100,2031828),(1101,15034138745),(1102,136355549855849),(1103,1044962120968954014),(1104,594281949503941185642392092724),(1105,1693419987928932408),(1106,3121461),(1107,1071983718397690025),(1108,215509513912350),(1109,2877989338365145890834),(1110,127008492937417),(1111,1711436585125814325),(1112,210014103363639),(1113,3383607),(1114,22972025781609006702493714),(1115,11363739320698083385380),(1117,2878034374362090684444),(1118,93695551328666912121307177),(1119,11437373172956122243122),(1121,2231330007005962436526535677984809),(1124,132507192058014),(1125,68010268698594050414518432),(1126,14130498728526183063605),(1127,72846488553457668425375913),(1129,11363757331797856657444),(1130,1121496924677259414),(1132,1121528813937238197),(1133,4058562950183015301158),(1135,127008023060630),(1136,140754200043703),(1137,123157383282747),(1138,1153058409375342775),(1139,1711436584387829820),(1140,136904701313193),(1141,3383679),(1142,3137913),(1143,544996035031212087),(1145,139104932602040),(1146,139101912703165),(1147,116556621914203),(1148,77380144655277889508679840),(1149,869299193969549462),(1150,210013231210558),(1153,136904768757953),(1154,1153045214429700177),(1155,4612231011163078885432),(1156,15348082916582547185714),(1157,1153058409308233897),(1158,120960574922947),(1160,1121500773102297238),(1162,77380144655278989020307616),(1163,75264192600716090231300265),(1165,1004408282839171246),(1166,136902688022697),(1167,120960574922953),(1168,140754200436937),(1169,544997684231520312),(1170,139104396091548),(1172,140754200043701),(1174,140754199961781),(1176,15347983837391013478432),(1177,113262516822174),(1178,1071984270166909129),(1181,869297544769233046),(1185,136904768413877),(1186,1035941177416278213),(1187,11585118262331840045082),(1188,869297544769216676),(1191,127008492937423),(1193,127558852403371),(1194,1720433888440361015),(1196,1085495069049020623),(1198,8781695141206379913374),(1199,1044962122244219075),(1200,9445602263833278406807),(1201,131954818482281),(1202,131953879056552),(1203,968387181864665239),(1206,788225053687054499),(1207,1085495069048692899),(1208,1139543212782493909),(1209,127558852796623),(1210,11363577188362517651506),(1211,1711436584052072501),(1212,563010432869826620),(1213,8892375605648972603550),(1216,792339659780599829398416752696),(1217,1612347497450889254),(1219,1121499673590669476),(1220,210014103674967),(1221,8560329686730864517286),(1222,7822248249101363986583),(1224,1071983718196240547),(1225,1085480772847411358),(1226,210014305083486),(1227,111225344864161882050142249),(1229,176478998765627),(1231,14094393464880413196382),(1232,108202919607636519910039593),(1233,136905372786869),(1234,139104932921569),(1235,14020088499304699224117),(1236,25569378398),(1237,563010433809367132),(1238,136904701305001),(1240,136905372786913),(1241,1080966177231274096),(1242,14130485214428430483478),(1244,210564597743672),(1245,1071984270166532259),(1246,481942341646270502),(1247,1058473471284469929),(1248,544996035031449656),(1251,136905372786881),(1253,11363464597822077575204),(1254,128656686538949),(1255,102266796671027),(1256,31133455808768451767844905),(1257,8633941019887496151101),(1263,8781690621113876734121),(1264,4058752127206894846003),(1267,1720480622986379323),(1268,1720480622986510395),(1269,1414163272303042586),(1270,1040435979876753577),(1271,72846562326919315621159088),(1272,1080992569067528389),(1273,208919893876844),(1274,15033704603),(1275,210013902397534),(1276,123160268906652),(1277,1711436585126076507),(1278,4169450608248966856752),(1279,1697989016618508348),(1280,563012083009699932),(1281,114859537981652103437107245),(1282,1711436585461702716),(1283,7859231816388424515733),(1284,11363613216609780801565),(1285,11363757330148387864605),(1287,1711436583985127484),(1290,1711436584387518493),(1292,24764071998),(1293,69822882502621565881204900),(1294,1736904),(1295,1067474619869798548),(1297,72845197051657589330616483),(1298,210013029621815),(1299,1720480623255535710),(1300,1693479915003781176),(1301,7822284278442500808763),(1302,842268249215500451),(1303,12986944728738600452161),(1304,127008559980710),(1305,131403384914083),(1306,100066833408057),(1307,959372835851509917),(1309,130306893586637),(1310,9298167940976811278509),(1313,126457259958377),(1314,12886425663),(1316,136355549610089),(1317,140754200355017),(1319,136355549347945),(1322,4612172458868552990775),(1323,1441205211435065397),(1324,1753185),(1325,1835222),(1326,1044962119492493478),(1327,481941791286378546),(1329,96718234826099056934559785),(1332,77380144848956864553558189),(1334,13208350699117684908073),(1335,210012828524606),(1338,8560329704875088339145),(1340,210013902397502),(1341,1878059874593038386),(1342,13422764129),(1343,109962438058089),(1345,131955757621360),(1347,968378385771577503),(1348,8560329698827103183043),(1349,11437949651850568859703),(1350,1720437187243630647),(1351,1085496718383702214),(1352,113262651236535),(1354,1720437187243892823),(1355,1044962119492493475),(1356,4612100382032457539620),(1357,136905372475561),(1358,968378385838825631),(1359,968380584794800279),(1363,1080992566315180096),(1364,16108044399),(1365,1835208),(1366,105557210390581),(1368,1040449724778659998),(1369,869297544567824553),(1371,864793395117137981),(1372,15348659377334850609202),(1374,1085498367583903945),(1376,210014103625815),(1378,130305551278274),(1379,6288116494234482923782149209735209),(1380,1835093),(1382,1711436585461309485),(1383,1720437186975457367),(1384,1720507014756221022),(1387,8560329704325131124887),(1388,2804103279580172009500),(1390,1720480623255535726),(1391,2072666),(1392,12080865429),(1393,855785096552505507),(1394,1071983718196240559),(1395,8043739782374401204373),(1396,8892344074403931758752),(1398,1053968768722395188),(1401,1053954476615459010),(1403,128106796474565),(1406,210013029670971),(1407,9335137999114458538165),(1408,8523323609692205654185),(1409,15435964527),(1410,9445818456959444811977),(1411,1638497),(1412,1085494518890553545),(1413,1044962122244219081),(1414,1040453574143320214),(1415,136904701288617),(1416,1067465274222354596),(1417,112162871140533),(1418,8486331036854419472534),(1420,13872816333525359730792),(1421,77380144857966264442167465),(1422,9298280532615017988265),(1424,8892344063958369992840),(1425,8301994212603360493704),(1426,562985691240636436),(1427,8892402623947866644649),(1430,105564391481393),(1431,139104932602037),(1432,1711436583582310429),(1434,93091900089109639636361236),(1435,14094276342697295568950),(1437,108205576227017358930927714),(1438,990909029500231852),(1441,107214464581781),(1442,1085496718316200105),(1443,116561924366499),(1444,954864288220373155),(1445,855785096552456355),(1446,1711436585125765173),(1447,423374103127711797),(1448,13422567509),(1449,113812339941562),(1451,869297544702009494),(1452,1396148323836420134),(1453,9298280532615622033592),(1455,29017208385605849338707996),(1456,102265051635863),(1457,9335115474518916210876),(1458,9335115474518916210869),(1459,8376912496917237589239450678476830),(1460,1080995317913739438),(1461,1720425091273596987),(1462,4058725100662133604402),(1463,1071984270166646959),(1467,968380583385489559),(1469,122060220784841),(1470,105563922088085),(1471,117660831694999),(1475,8892344074403931758751),(1476,123709890928812),(1477,100066162565269),(1478,999917326991343765),(1479,136905372737737),(1482,64382827035356422594650261),(1484,1085494517682479270),(1486,126455112474729),(1487,8892398125847408255189),(1489,9445818463006825767088),(1490,105565331071033),(1492,136902688039081),(1493,136901614297225),(1494,136905372541121),(1495,160950945671164982053787009060),(1497,1878069771338784859),(1500,1040432131384615062),(1502,1040435979809628329),(1503,161083554103324),(1504,1085494516742807721),(1506,96718677547956825762471968),(1510,14362935417),(1513,8634112156677161943144),(1519,14094366441083625750622),(1520,15034138719),(1521,15705358435),(1522,1053968763621982246),(1524,8855392020768249675860),(1527,15705358447),(1528,210022426263614),(1530,96720264238191180576677943),(1532,13208922725547043782760),(1537,105565196886077),(1543,869298094457921700),(1544,918840439138066596),(1551,123157786034344),(1553,12214804537),(1554,1753161),(1555,1753288),(1557,72846562344933714600403120),(1558,918837140468826260),(1559,1693459025222377576),(1561,1753209),(1563,138554573144173),(1566,4612122919272651907113),(1567,579423645315762785654829203515),(1568,9298280541413258559672),(1569,7121267470700773654676),(1572,52177918696913520918137652931048202258),(1577,8191322743263917785246),(1579,1711499815500619836),(1585,1121502422705283220),(1587,1049456374747553989),(1588,131957100691567),(1589,959373385405841557),(1590,990909029030469794),(1591,100067638714425),(1592,106663500767381),(1595,105565600006207),(1602,115460902284382874708566112),(1606,210019607330910),(1612,111225787599531549674766384),(1614,792357796103364235951647031402)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eb431487591675 0x964092866d09fe 0x156c06d87fb05ca 0x172443587c5095a) (w 0x213c0728829038e 0x71c0ab888710fe 0x124206dc88309b2 0x156c1d9860316be)) (q (w 0x1f145968211095a 0x2cc4388886b10fe 0x1e6c3908779110e 0x2c0c33587ab0f5e) (w 0x20a442780db1106 0x140c072838f038e 0x36c2dc83a681b7 0x3963238aa881b7))) (q (q (w 0x36e06d8ac9109d 0x22b446f80cf00d1 0x33e154890680d3 0x87413280ed15b1) (w 0x122433840eb8432 0x7c2e688eb010a 0x100c531805f0e32 0x854149814b1366)) (q (w 0x41c4bb809905c2 0x99c4e5415d81da 0x1b5437486c502ba 0x3ac01886b30d56) (w 0x82450186f7055e 0x26445783cb053a 0x25dc38582e1128e 0x162400a40eb8f36)))) (q (q (q (w 0x57635987690b56 0x22bc1e582091406 0x1c2c17089470132 0x3ac2f9879b12ee) (w 0x1e6c1578a0e81d7 0x20a20c0c86b109e 0x93c4ba418381d6 0x21420cac2af0412)) (q (w 0x85431f856b0ae6 0x6040e386f7032a 0x21ca0c0c84f0306 0x1e6c0c0884f134e) (w 0x239c3de886a8303 0x6563cd82af10e6 0x239200fc01f0109 0xfc3fd84490072))) (q (q (w 0x674501821d05d6 0x20a443586850a66 0x1bdc10480150b12 0x17cc0c080eb0e16) (w 0x166c50a88e7032a 0x195c2528b4d0796 0x216439879b055e 0x85403b82550f69)) (q (w 0x63c076869480ef 0xbac0208173053a 0x1c2c3da87c70f82 0x82403b821911a6) (w 0x182020c6f7055e 0x55c4818bad0a5a 0x1eb433a844d07c6 0x6fc0e182350e06))))) (q (q (q (q (w 0x1b9432d85a300be 0x22d400283bf095e 0x254080803f0f36 0x2a6c03b82190062) (w 0x21fa0c7c6f707c6 0x63c14e419582e6 0x6543fd89eb05d6 0xfc226804110d6)) (q (w 0x2a6c03b88d30432 0x1bdc157820907c6 0x2140c089b10e16 0x2e2020c0eb1052) (w 0x1a1c020863b0516 0xe22020c0850306 0x2efc019407792e6 0x3b43964085833a))) (q (q (w 0x2212075c48d086a 0x21439141818082 0x1cb40e0805e8307 0x17e1578209053e) (w 0x1c2c10480eb0305 0x195c2588b4d0796 0x272a075c79b055e 0x94075818384de)) (q (w 0x121425888710d5e 0x2d341e587710dee 0xabc02085f30cae 0x7c07940eb8f36) (w 0xa8200fc29d128e 0x7c17682ef01e6 0x7e21d80430e46 0x10e15786f70305)))) (q (q (q (w 0x17c01a80ed1891 0x1b543748723020e 0x1a7435980850d92 0x1dc4502870b0412) (w 0x2d3415786570796 0x3b430340358f36 0xd404c872d00be 0x1c2c0218025010b)) (q (w 0x1dc41578a050cae 0x266075879b0be6 0x9401a801f0439 0x2d3438586f70412) (w 0x3e407582af0cae 0x215c15986e10d8a 0x1e6c02080990be6 0x28143858084803f))) (q (q (w 0x1e6c15786570ee2 0x12f201ac1810086 0x9b44718a090a06 0x8540c080350296) (w 0x2d341e587710dee 0x10e43cd82af0cae 0x94019401f803e 0x123436a82090e46)) (q (w 0x12c435986e900be 0x1dc432b8b4d0796 0x1e6c15785f3140a 0x221200fc01f0e16) (w 0x7c4e5802584de 0x7e02086f7055e 0xabc4e580410049 0x282c29940258dee)))))) (q (q (q (q (q (w 0x7c37b820904de 0x195c1e58025033a 0x6043cd8b4d055e 0x1e6c5a680150b12) (w 0x745c4891e803f 0xce1428948804b 0xd600f826d03c5 0x1102021c0670bc9)) (q (w 0xb3c607405f86b2 0x7142db88f4810b 0x131c155409988ce 0x39e07387e081d7) (w 0x173c40f8343079d 0x2ef413d898a81db 0x15c436e40f38272 0x41e464895c81f3))) (q (q (w 0x103a0a5c4bb0a45 0x2d1c0894181878e 0x60e06582a28227 0x2cf20c7c43706c1) (w 0x63c22041959712 0x92c3568246831f 0x209c26e88228333 0x6be23687ba833b)) (q (w 0x2c943ed41bb8f7e 0x19444341bf90ce 0x11b43eb41c39106 0x10343ba41c58fb6) (w 0x73e00a8652839b 0xca0ebc09f0979 0x6e44c14033821a 0x17243bc875b0bfe)))) (q (q (q (w 0x7040e68c988373 0x6e43d785a10aca 0xdd20dcc5270b92 0x2f4275881f01da) (w 0x3b6293872b0d6e 0xc440a783910729 0x17fc2fe850b0322 0x1de44c186550b22)) (q (w 0xf943ac879b0d72 0x1eb43d587af0786 0x65c40f8923079e 0x6e429385c90cda) (w 0x6442c841c18aae 0x1e6c35c81eb0caa 0x27f417487ab029e 0x1bcc33589c1137a))) (q (q (w 0x1cd439c80ed0d6e 0x7042ab81b90b92 0xf0c285840e81db 0x1de432985e90bfa) (w 0x1eac3d7879b0d72 0xf0c34d41cd8aae 0x1954329809f0322 0x3c40a7812a8323)) (q (w 0x260c31985ff0466 0x1e843ac86a30ef2 0x17a42c881910f3e 0x1aec36c88a90b92) (w 0x155c0dc81c1017a 0x17f42848180817b 0x1ae43d087750ca6 0x7344ca80bd0ebe))))) (q (q (q (q (w 0x3b62ab85c901da 0x1ae429c83e50bd1 0x19ac3d687ab0eb2 0x3c629385c9069a) (w 0x1ebc3ac87790e89 0x1d12095c5570f5a 0x1d8435c87590eea 0x3b40958995017a)) (q (w 0x155c07885270b92 0x23245b7802c817b 0x159c43c40ed92b2 0x217a078c83b0f86) (w 0x218a095c8370ac2 0xa5a0a7c8370ace 0x362057c455015e 0x36651783c107be))) (q (q (w 0xdc33384d10b5d 0x1743344037859e 0x1f6a0c0c85b0ff2 0x1f4249419188d2) (w 0x70600d8a3c8373 0x1820e6c5c900e1 0x2dfa030c3d715ee 0x2c520eecc6b0a52)) (q (w 0x23ac0e841df953e 0x78e3bb87730eb2 0x28920f5c6831259 0x1c0c04841ed9516) (w 0x1f1c61e882a8123 0x2fa0f8c88d10ea 0x178456b41f395fe 0x2af445688df0ada)))) (q (q (q (w 0x80e47a8b6283ef 0x816220878509a9 0x8461be84190745 0x22b41bf84fb03e9) (w 0x1d843cf84b283eb 0x74c0a1421b8b3a 0x74e1a987408287 0x1a1404b80610c6d)) (q (w 0x1bfc0e488a8812f 0x19143208bd2843b 0x1bac4d2857d0aaa 0x19432281488447) (w 0x5943f089a50afa 0x309c0a4c8870446 0x89e217885c82cb 0x136402b89b50ce9))) (q (q (w 0x287202bc45308ae 0x5240328165005e 0x19144434149910e 0x79c1e9842482cb) (w 0x8ce324801483cf 0x8d655489a9039d 0xc601880950105 0x204a11bc6910c6d)) (q (w 0xfa438a423b8c92 0x7242488493016e 0x23ac387866f0cd6 0x8f62ed87b8816f) (w 0x90e48e8b8f01b5 0xcb41f1862d0ff5 0x5420b87e117c6 0x21ac256842d0c92))))))) (q (q (q (q (q (q (w 0x10e456482430c96 0xc543fd42558c9e 0xad43cf86f91752 0x1d543f0882912ee) (w 0x192c43584ad04aa 0x193c21c8ac90486 0x36a121cac9171e 0x192411a40db923a)) (q (w 0x21ac256885d09c6 0x2b241218b8f0c96 0x90c3aa89648487 0x193c21c8ac901b6) (w 0x95424e881284ab 0x10e406d87e10486 0x36e5648b8f0c9e 0x2872121c64710d5))) (q (q (w 0xa8a06dc0db0872 0x213a12ac89f12a6 0x2ea4017425981b6 0x7445fc42698ff6) (w 0xcb20e8c42b1102 0x1d6410a81d1171e 0x22bc3cc88eb0f3e 0x55a0e8c87f002a)) (q (w 0xcc456882e504d2 0x23ac0e882490562 0x96400a88af0f32 0x9a602087aa83a3) (w 0x55c32488130bee 0x9240e8802f0c8e 0x624336426b84b2 0x2ea43fd82e5119a)))) (q (q (q (w 0x9ae15a824904d6 0x74413580b90475 0x136402085d484d7 0x2bdc32484531026) (w 0x74410a8537086e 0x1a0c12c8637171e 0x55c57e426b84d6 0x9ac11d80410f56)) (q (w 0x20a443f81d10c8e 0x1ebc10d8ad083a3 0x289a10dc75b0eb2 0x238c02086270f56) (w 0x9ae32782150526 0x192400a80ff0ff5 0x2c74127882901ba 0x15f431b86910c4e))) (q (q (w 0x1fea136c64f03a2 0x204c324801514aa 0xad41368be104d6 0x193c0e886271052) (w 0x1fcc0b38b4e84db 0x192441a4167838e 0x9ae0e8826b1026 0x2cd43f884650fe9)) (q (w 0x35c2228181007e 0x1c0c3cd8977094a 0x9ac3d687ab0df2 0x20a415a8167042a) (w 0x1d720c0c0db03a2 0x114c29b80d70696 0x9b40c084d917c2 0x2c74313824f02ce))))) (q (q (q (q (w 0x20a415a821501b6 0x20a0b3c1d10c9e 0x124c01885c5041a 0x87435d86c7086a) (w 0x19bc17481c9056a 0xc64bb87990e1e 0x85c24a810301b1 0xc4000820b0106)) (q (w 0x19bc17481c9056a 0x1e64387879f0df2 0x1b1c4bb87a30ea2 0x2a4419c4001843a) (w 0x20e13c841f0836 0x2ce18980b30631 0x25e404a83e90061 0x18ac10584930922))) (q (q (w 0xad41f08a99043e 0x35a018c977114a 0x30c4644095812e 0x7fc19b88f91636) (w 0x7fc0c285ae812f 0x11141ae8a0681b3 0x177430f41038882 0x61600c83448303)) (q (w 0xcea0e4c2451315 0x254c0c3421f85fa 0x5445741878546 0x2a4451d8ba2848b) (w 0x9ae2d781ff066e 0x31b2112c2250889 0xc745a5826d921a 0x1a24155851b04d6)))) (q (q (q (w 0x9ae2d784c70106 0x2e2a0d2c6490349 0x22b446f844509ee 0x7fc142833684eb) (w 0xa7e10382f0853b 0x1d0402d80590251 0x4a602f8c6c80b7 0x91a02fc05f0205)) (q (w 0xe1c069410384f2 0xcd403380a881a7 0x1cc2054c27911f6 0x83400242478816) (w 0x92c5a48b14841b 0x6d60fd81b48497 0x1914150c259110d 0xed408086988557))) (q (q (w 0x1244018821d00f6 0x1c3c2e980010926 0x9943cc897911d6 0x65008977056a) (w 0x1eac3cd88af0fc1 0x105c01740319582 0xbc612407b9362 0x1f840f58ba901ce)) (q (w 0x87632488808203 0x7344cb885d03c6 0x155408087c50466 0x7ac4a181891106) (w 0x21ac3f0882910fe 0x40615583e303a2 0x2a544b185ad10b9 0x7a44408aa91932)))))) (q (q (q (q (q (w 0x73644187c51052 0x73464c8bab0dcd 0x23ac32488811552 0x22bc3d087990ef2) (w 0x7a4119886b0fc2 0x220c4d687c51052 0x1c43248aa8839b 0x1d24373802f10ba)) (q (w 0x1f1444181cd04fa 0x26b44d888290466 0x21ac15583e30202 0xe340d28c4080e3) (w 0x406038864f04fa 0x21cc25484db0469 0x21ac0e6c649034b 0xb6c0c341e380e2))) (q (q (w 0x110410281c104cb 0x6c13241c18556 0x4fc04581c106c2 0x18f405280ed0a96) (w 0x144c4d680110c6e 0x34c016408b8ad6 0x18f41818301047e 0x151c32e40a58ad6)) (q (w 0x22c46485e1150e 0x209a045c56b014a 0x27ec32a87df056a 0x22042178000814b) (w 0x64425487c510ba 0x208c21780b68003 0x2f8443984a90002 0x26b411882930116)))) (q (q (q (w 0x193c052879903c6 0x21ac03882330202 0x203c0e640018c92 0x1c443580010502) (w 0x2ecc3d5881a8003 0x21cc26d886b002a 0x1c4000886b0c92 0x21fc2ad87c48003)) (q (w 0x40b240718386 0x7443f040018c96 0x2de26288728117 0x1472069c1bf1045) (w 0x216a076c40107ee 0x1b6c080ca5900ba 0x6443ef41bf8e06 0x2943cf808d037e))) (q (q (w 0x1fec443886b002a 0x113a0dfc6490002 0x10bc2a783690202 0x1cfc5f0857310ba) (w 0x2940df811b0f3e 0x221c324886b002a 0xf400087fb0c8a 0x192401e40a58c92)) (q (w 0x61c00d8360807b 0xb41858133122e 0x15cc32480010b7a 0xac12a41019362) (w 0x113a080c5730202 0xa42ef836900ba 0x152407683fa8053 0xa45be81010696))))) (q (q (q (q (w 0x2b84069842f09c6 0x1fec2228441007e 0x1eb439f886b0ae6 0x195415281cf094a) (w 0x1e6c3228887002a 0x2aa401e88250f56 0x29432482ab1362 0x11c34840298002)) (q (w 0xaac2b986370002 0x11e4d8802e807b 0xa420b82ab007a 0xa658786d70c8a) (w 0x267c3d580151765 0x44d1864909b6 0x265a01ec645110e 0x3c42ce82e51432))) (q (q (w 0x21dc43c88270f86 0x29401e882e814b 0x268c55486911496 0x401486490ff6) (w 0x2da01ec645110e 0x2aa4325886b0006 0x192401e8287101e 0xba001c645110e)) (q (w 0xa400888250b5a 0x1bec4d886491552 0xf600080030556 0x11e15580470005) (w 0x1efc431814f132d 0x2aa401480471046 0xc37d89b10c92 0x11c33b8156808f)))) (q (q (q (w 0x138c01e87af0ef2 0x35201ec4850006 0x2cb43008317080a 0x1ebc3bc8aa9008f) (w 0x8d425287b10d4e 0x267c014858d05ca 0x26c400087fb007a 0x221c32480030df6)) (q (w 0xc4d888830c8a 0xb40a18182814b 0x4f403b89730b7a 0x19541528829014a) (w 0xa444386770ae2 0x267c3d5879b090a 0x1bec4d88001007a 0x1de32486450006))) (q (q (w 0x152c2a98a3118cd 0x415181430882 0x1112052c2ab0052 0x2da405280cb15ce) (w 0xbc09e891b0c92 0xc15586fb1362 0x1e6c44389f30002 0x26c4000899f0f56)) (q (w 0x192432280030df6 0x1a9c2c68046814b 0x121425280a50f62 0x26ac41482e500ee) (w 0xf44cf87af0ef2 0x221c4d886fb1552 0xc32480290c8a 0x26c444180010ff6)))))))) (q (q (q (q (q (q (q (w 0x221c00a882f0006 0x20a2001c6490c8a 0xc481885d0062 0x19244d88aa90292) (w 0x309a018c64b10d6 0xaac03d80310ae2 0xf60d288868063 0x20bc32480310c8a)) (q (w 0x192c0d2886a8063 0x18f2023c8870c92 0xc42b58029051a 0x15ac1a380010006) (w 0x540b240038062 0x1f7a001c0030c92 0x20a2014caed098a 0x19243fd802901fe))) (q (q (w 0x39a014c0030002 0xbc1c7875503a2 0xc603188870492 0x19cc0468029105d) (w 0x221c00a80011536 0xaac018864900c6 0x192401e40298006 0x192401ec14d10d6)) (q (w 0x18c00180310052 0x86c44040298556 0x1f1443f8be31342 0x14c2aa886b1106) (w 0x43fd80471206 0x221c55480290006 0x36c42786490b76 0xdc2018c645110e)))) (q (q (q (w 0xa401886490002 0x404a40318006 0x11e01889210006 0xc403bc0650541) (w 0xc4342804680f7 0x192c3c3404780f6 0xb942aa819710de 0x11c4148bef0402)) (q (w 0xc40328887002a 0x192400087fb0052 0x1a0c2f840298006 0x1924000885d06e2) (w 0x18f414480290006 0xc3c3f085550c6e 0xc63d5879b115e 0x11e001864917e1))) (q (q (w 0x8043f0891d17f1 0x1eb43ac80290006 0x1eac3cd88af0062 0x43fd82e5008e) (w 0x5941198649061e 0x11e02585148063 0x1d64191846907dd 0x15545548ad10f5a)) (q (w 0xc0148be10c92 0xf4143863d0002 0x20a432286490fc2 0xc4414403d8062) (w 0x15542bb80448097 0xa4001864911b2 0x1145d681c4808b 0xf601e80290096))))) (q (q (q (q (w 0x20a401e86fb0fc1 0x55c568403d8062 0x22245368158808b 0x1eb43ad8045175a) (w 0x19245f186cd0d7e 0x43fd82070052 0xf40e889030aaa 0xa411380030292)) (q (w 0x192c001887f10d6 0x5240e88687093e 0x582022c03d0006 0x1a7c439885d0aaa) (w 0x20a41458a9b0c7a 0xa400186490c9e 0x23ca03dc0450062 0x81c52f40958516))) (q (q (w 0x67400087fb007a 0xc415882d008a 0xa404a8823085e 0x1924321886b0062) (w 0x8d2018c07b110e 0x221c324802917c2 0x1203dc0450c8a 0x1743578239023a)) (q (w 0x1b3412984330862 0x1fec1038be30f8a 0x1eb438180310002 0x1eac3cd803d0ee2) (w 0xc0228be115a2 0x191444386490052 0xf450a807b096a 0x2f8456887ab0f36)))) (q (q (q (w 0x221c32480290006 0xfba002c0450c8a 0x4dc00288750a5e 0x2b443d687591106) (w 0xc00086491552 0xa40228be10062 0x2eb44e8883a800b 0x21d443b87c30a4e)) (q (w 0xa4001864910b6 0x43fd803d040e 0x12c0028031008a 0x1eb4194898880f7) (w 0x17423682390e06 0x1ec10380030c92 0x1fec092803d04a6 0x12c0028bad0002))) (q (q (w 0x2eb4232883e807b 0x12c0028003007a 0x2eb40d7403d80f6 0x12c0028031007a) (w 0x49409584e0807b 0xf442f87bf175a 0xc40258be1000a 0x19240018029008a)) (q (w 0x14da000c0010ff6 0xc6a001c0d700c2 0x35c3cd84a50002 0x8c410782eb1572) (w 0x26c400088130292 0x22c0a44005971e 0xc600089648053 0x1f1437180910e39)))))) (q (q (q (q (q (w 0x2fd4414403d9052 0x1fec107814900de 0x4409803104fa 0xf601e885c808b) (w 0x1fec4098149008a 0x220c000803104fa 0xc4c0c4899a808b 0xb843e281e910fe)) (q (w 0x440988830552 0x52402287491052 0x20a413887c4808b 0x1fea022c0450097) (w 0x14c3f08943007a 0x191c00a85bb0e6e 0xbc327844d007e 0x5240258883008a))) (q (q (w 0x260201ec0011026 0xb8453787b10d4e 0xf4435885d0552 0xbc00088130292) (w 0x20a4441804b008a 0x1eb438188be807b 0xac2022c86b14de 0x273c12780450c8e)) (q (w 0x26b447487fb18ee 0x11601e80010052 0xf4022891d0535 0x2474017885c808b) (w 0x143403689308097 0x208c3ed80d30082 0x455b864f1026 0x170c02b40418292)))) (q (q (q (w 0x104017837f126a 0x1fec63b89cf049e 0xa44d688e90ae6 0xf4022804b0002) (w 0xa44d8808a8053 0x174295403d8292 0x440987fb0e82 0x136402781568083)) (q (w 0x10438187ad13ce 0xf40f587fb000a 0x92431b863b049e 0x204c01489b10d06) (w 0x9640a440058002 0x460f4005800a 0x204c0028c3e8053 0x56c61e403d8002))) (q (q (w 0x191c41488730f8a 0x44098887007a 0x1940008a45000a 0x21d423f883e807b) (w 0x21ca01ec005007a 0x7c3d54045800a 0x140318b1c8097 0x1d4c0ee8b1480a7)) (q (w 0x186234804480af 0x8da036c4651079 0x28ac2ac407b800a 0x36c00280011026) (w 0x268c03d408b910e 0x12a426d82d880f7 0x246000804510d6 0x1e6447580e513d1))))) (q (q (q (q (w 0x27c2052c0011026 0x12942c284410c8e 0x1404880a50636 0x1ec4d18001110e) (w 0x1ee4d1800503aa 0x112030c06110b9 0x1942dc80a5960e 0x11203dc06100f6)) (q (w 0x224c02040d388ea 0x1ec144803c8083 0x42c6804081ab 0x35e0008c8c8083) (w 0x1e6c02288e70485 0x145f080d70f56 0x440988870552 0x14c01e40d79052))) (q (q (w 0x1434880d501ae 0xf42c140d580f6 0x1ec31d86370512 0x221a01ec64101aa) (w 0x24632086470122 0x1413e864116b5 0x8f201ec03d01ab 0x136c0f88a270936)) (q (w 0x83c2c6804510d6 0x1444388130ff6 0x24206bc00118ee 0x2f84020403d807a) (w 0x35423a4041800a 0x21ea048c03d008a 0x1904443808b01b6 0x1ec01e81c70122)))) (q (q (q (w 0x2aa403889a0807b 0x35c5f1864f00ca 0x1ec45e87050eb6 0x1fec1078485007a) (w 0x31dc2c680011026 0x2474045c7c50002 0x114c03580568123 0x13345a980cd09fa)) (q (w 0x14e408d836911aa 0x17dc3d687590a76 0x114002800109b6 0x9f4242807b17c6) (w 0x15542bb803d1552 0x24448e884f1286 0x236c1f6889480d7 0x2ae464e879b0b9e))) (q (q (w 0x31dc020820f00de 0x54127827d0ff6 0x190c48e888716b6 0x1ec00280011026) (w 0x22c4354041807a 0x22aa045c91d0082 0x124403f834307ca 0x84c4f0872102ee)) (q (w 0x136c2fb8b6d0f56 0xb740668309036e 0x26340748b49099a 0x9f45d4824b00e2) (w 0x221c0328aa90116 0x10e406d84a7085a 0x204c020886b00d6 0xf45f180450002))))))) (q (q (q (q (q (q (w 0x29403d887f00f6 0xa60028029007b 0x279a020c0050c4d 0x204c5f081910096) (w 0xf402280050002 0x1bc0b388688097 0x1fec4e7808d0096 0xf402280290082)) (q (w 0x1060008065110e 0x19444380dd0095 0x10602089ad0002 0x208400f871b14ad) (w 0xf402280410fb2 0x221c06d80011026 0xf400288e300ca 0x1f82020c0011026))) (q (q (w 0x1b442e404b807a 0x1960148ba9008a 0xa0c0328053109d 0x2d4402240298052) (w 0x2ea447140298052 0x1400088130052 0xf40c94029807a 0xe0a022c001000a)) (q (w 0x11402080050afa 0x14000881311c6 0x23ac0f64005807a 0x1c7438c8703008b) (w 0x440982df14c6 0x220c01487fb04a2 0x7c55c40418082 0xf44e78063110e)))) (q (q (q (w 0x944000881305be 0x1043e280290ff6 0x34a014c8290096 0x160308029000a) (w 0x14145869f1079 0x1743b181d28053 0xa43fd80011026 0x10bc25481b88053)) (q (w 0x47c26e80011026 0x1d64390887f06c6 0x1eb43d585a90b4e 0x221c5818989098a) (w 0x3dc18f8986807b 0x15c1b281450332 0x2384471863d009e 0x4409869f0e92))) (q (q (w 0x1f12020c0050502 0x1044358883007a 0x1d243a3863d0aaa 0xa0441e8bad0d3e) (w 0x112c00285030052 0x14211863a8053 0x273c1458732807b 0xf41408001050e)) (q (w 0x1d2201ec005175a 0x401e817d08be 0x7c484403d800a 0x273c3eb82eb049e) (w 0x1a1c37d87fb0c76 0xf441d814907c6 0x1400088130052 0xa640b9807c8053))))) (q (q (q (q (w 0x1abc47384350926 0x44098acd096e 0xf625487210f36 0x204a020c0f90009) (w 0x12e00280010ef6 0x14000815f1025 0x14145869e80a7 0x1f84029804a80af)) (q (w 0x12e02b8005175a 0x14e0028bad1105 0x1724092825f11b5 0x83c02b80530f8a) (w 0x440987fb05d6 0x145d6804110fe 0x2eb4020887e80a7 0x91c01e405d800a))) (q (q (w 0x1d643bc886b023e 0x1eb43d587af0c8e 0x114c26c866b17ca 0x244408d806706e6) (w 0xa1c31e8555099a 0x221c2e480570f8a 0x31c201ec005165e 0x115c3ee87a9172a)) (q (w 0x2dec1bd83f518c6 0x444948a91063e 0x220a02bc057000a 0x14c02e8057007a) (w 0x10402586fb10e6 0xa441e8bad10ba 0x1d1c1504029800a 0x88c471403d800a)))) (q (q (q (w 0x204c1508095165e 0xa4002803d0002 0x21cc2388029907a 0x216a01ec0db0292) (w 0x6ea020c02908da 0x93c14582eb158e 0x141f1863b0ff6 0x7c3808209071e)) (q (w 0xa400088130292 0x7c3d58ace8097 0x1f7c43a885b10f2 0x19ec3438685110e) (w 0x14e00280011026 0x14c020804b0229 0xa020c86b0052 0xa41c7863707c6))) (q (q (w 0x213a001c0050d0e 0x1044398003007a 0xc23f80288007 0xe0c14087e68007) (w 0x2f84027803d8c7a 0x140c0e3800109b2 0xf2020c003000a 0x1428181c70002)) (q (w 0xa41c782610006 0x9a4450403d8006 0x140c020803d15a2 0xa41c780011026) (w 0xf60018643110e 0xe3c00282611205 0xc01e88730052 0xf43238002807b)))))) (q (q (q (q (q (w 0x191c2e08b42807b 0x11142208039158a 0x71c3218029071e 0x12fc47140398006) (w 0x2a6c00088130072 0x14001803d038e 0xf400286850c6e 0x1f6c23287de8007)) (q (w 0x204c51287ab003e 0xe65f080290002 0x144e385730211 0xbc000881311c6) (w 0xe3c0028003138e 0x238a01ec64f0052 0xbc01e888700c6 0x140008813138e))) (q (q (w 0xbe0018029071e 0x4409847d0061 0xe444340318006 0x26b440489030ff6) (w 0xc00280310ae6 0xc603b802f805e 0xbc014838f08f1 0xc4858be88073)) (q (w 0x36c01880050d0e 0x401c8149005e 0x1bec09680288003 0x79a000c0050002) (w 0x2212001c0010d1a 0x96c41840058002 0xa60008ba51006 0x31b2017cb9d1631)))) (q (q (q (w 0x2272018cc6b025e 0x42c040398002 0x1060008586807b 0x1fa2025c0010afd) (w 0x4432404f8002 0x15e000868a80a7 0x20c202ec0010d25 0x434640618002)) (q (w 0x196000828e80c7 0x1e72035c001033d 0x42b1406d8002 0x1c6000889880df) (w 0xeb203bc0011491 0x4527407b8002 0x1f601c8be48003 0x68a03fc4a310d5))) (q (q (w 0x1e3c002408b8186 0x2466378004811b 0x1204ac4d1123d 0x1a0404c40a59866) (w 0x30e13d816e8133 0x9fa066c027024d 0x15b410840d38aea 0x35e07a8c5281ab)) (q (w 0x10a206dc1470009 0x640ba40dd87e6 0x3960fa8a748033 0x79a073c28504d5) (w 0xa1404b40e986be 0x3b612b829e812f 0x21aa078c5f30071 0x12fc43540f78772))))) (q (q (q (q (w 0x3fe277886a81f3 0x21aa080c4f110d5 0x130c435410989e6 0x226044886a822b) (w 0xeea08fc4c110d5 0x12140044125890a 0x1e24280068013 0x13f2093c48509ad)) (q (w 0x1214326412b890a 0x4be27a894e825b 0x72205ec59d0179 0x15bc04b41378482) (w 0x208c2378060812f 0x17fc1e48602827b 0x5162b68a5c8287 0x17e20a3c2eb1185))) (q (q (w 0xd3c57941498032 0x26004803a829b 0xee0fc81db0c41 0x49a0a7c0df1191) (w 0x2b920abc01b002e 0x9320acc02d1192 0x1fc0448b610192 0xa5a044c12d0212)) (q (w 0x2b433e84570292 0xfd421340ad8d62 0x22b4008839f07aa 0x52064c44106fe) (w 0x15ec00941498486 0x1f4a0adc16902d6 0x20ba0afc0e1064a 0x1e16082a3000e)))) (q (q (q (w 0x18cc3c8875b0e11 0x59626d89c082c3 0x120b3c13f0331 0x9b400e41698156) (w 0x23f41828adc82d7 0x5be3c488eb18ee 0x13643fd83cd04b9 0xd841e980c1171a)) (q (w 0x1dc32286050696 0x2aac35881f30882 0x16820bac829000a 0x5d4613417785ca) (w 0x3761e980dc82eb 0x26e457e8aa70cd5 0x147426c817d9026 0x54c22080e301ba))) (q (q (w 0x7cc358807700a2 0x19140ba800502d2 0x136c5ef4175984e 0x19040ba8aaa8307) (w 0x8b4088807a82eb 0xc1447787f880f7 0x43c03d4189904e 0x1324555407b845a)) (q (w 0x1d4198417582ea 0x132413a8c770072 0x1d60f9800502ea 0x5ec016813b12d9) (w 0x43c322807502a6 0x25400e84c90252 0x1d60288175014a 0x69c03e811b01f9))))))))) (q (q (q (q (q (q (q (q (w 0x174439866709b6 0x187c14a845280bb 0x5e40b6839b072e 0x15ec0fd81b501f6) (w 0x1a4035805d124a 0x74094810f15be 0x5d40528441012a 0x264203ec05100ea)) (q (w 0x17623b805d06fe 0x3ee0c18c8510ed 0x7dc514878911d6 0x43c03e85eb00ba) (w 0x5a4322812915be 0x29404a801d000a 0x1760ba807500a2 0xdfc06485750599))) (q (q (w 0x31a40b2818880fb 0x140b4807d0072 0x4ac22c40c982ea 0xddc01580271716) (w 0x18745198c6b0316 0x15ec0fd81b507fe 0x28a2013c1f70222 0x191432f802702de)) (q (w 0x5a4064897103ee 0x29404a801d000a 0x4540ba807500a2 0x1ad2013c05d087e) (w 0x3ea015c07d007a 0x28a43c488eb0c8a 0x17ac008802b03ee 0x17408a843f004e)))) (q (q (q (w 0x29404a801d00ea 0x5d4002816900a2 0x9c3588a5a804f 0xf601384448057) (w 0x7641bd80cb0255 0x43c54f845708aa 0x111c1ac822d00f6 0xf408a84d30056)) (q (w 0x19040ba80270d62 0x110433080e8804f 0x9c2fc84d10d62 0xb5c16a80248057) (w 0xac33e8018807b 0x2aac01385f9007a 0x9e01385f9012a 0x204c41489cf0139))) (q (q (w 0x9c3f080910c8a 0x1403b86b1007e 0x63c1a586048057 0x309c26484410cfa) (w 0x1b44198402b8056 0x2ab410c403d933e 0x204c01e87ad0df2 0x1f8432289cf18ee)) (q (w 0xfc32080270122 0xf601580a50d62 0x31429280a70889 0xf433e805d8842) (w 0x2b7a015c4c90056 0x86437a88eb14de 0xb84027803f04ce 0x13c0298209054e))))) (q (q (q (q (w 0x1914619881300c2 0x5f201ec0270d62 0x1dc01386170c82 0xb84354821880a7) (w 0x204c1338209054e 0x14c027c061009e 0xfc06e851d09b2 0x2df432284c90882)) (q (w 0xac01e86b102a6 0x23b42fb4053804e 0xe426c80618c66 0x264203ac8df08aa) (w 0x1ee1bf80810232 0x18203ec8cb08a5 0x2a7c00b807b0072 0x13c30b8075052e))) (q (q (w 0xd64016807d09b2 0xfc322805302f6 0x2df401384c90882 0xf4358802b02a6) (w 0x19f4264805c807f 0x14e09a816c809f 0xbc3c488eb17bd 0x564308861300a6)) (q (w 0x106c26c80bf022e 0x147c06b80ad002e 0x2c1a58b430a4a 0x19040c78b7d0026) (w 0x54c35886450cfa 0xf4220803f0056 0x13c00280270992 0x440f2400b807e)))) (q (q (q (w 0x2644453812b153e 0x237c456837f00ce 0x14005878e802f 0x9e105820c8017) (w 0x205c3db86c10fd9 0x1d0c30f402b902a 0x2ebc37a81e111d6 0xb841538209042e)) (q (w 0x220c0bb87fa805f 0x1e2447588291102 0xfe52285a0807b 0x22b2027c1a10c05) (w 0xdfc4ef805381ea 0x2e005807080bb 0x14a027c143009d 0x2c32029c37f15ca))) (q (q (w 0x3d2021c0530086 0x10e02980430bce 0x1fa029c0ff08a5 0x2e43f14061877a) (w 0x25543fd4075902a 0x1f65468b3680f7 0x9d41b083850c09 0x2c5b283d90882)) (q (w 0x22b4057409d8992 0xa5c12640a7825e 0x40c3588681030a 0x2a440a9802d0282) (w 0xa5a056c00b025e 0x25446f82030b7e 0xb40a08103015a 0x2c320812f1522)))))) (q (q (q (q (q (w 0x2b60a986b10992 0x21402883d90361 0x1ac4264800b16ca 0x13d44a28122810b) (w 0x11040c280dd0a36 0x1f62e3807c815f 0x2fe2aa8b0b00ed 0x138c430807d1019)) (q (w 0xac40c407d8efa 0x222c04387ca8057 0x1c2064c801111e 0xde0058681006e) (w 0x18cc1e684d9014d 0x191461986b1017e 0x19043e680370122 0x1a8c51a8632806f))) (q (q (w 0x1914441807d0f5a 0x259203ec00115be 0xdc03e8645013a 0x2d9201bc6410f9a) (w 0x1f6264800b07b6 0x16fc091836902c1 0x2bc04a809d8406 0x2c340807d0122)) (q (w 0xdc6348be30072 0x1f661984c90d62 0x28d42c989051381 0x2c3408b650b36) (w 0x51c3d940a78992 0x273c3f280750fa2 0x32405c80a70122 0xe4322807d0056)))) (q (q (q (w 0x19043e6803718d2 0x2b40698c268057 0x1c4c01640378016 0x1ac40a980af02f6) (w 0x2c3408037014a 0xde01580850992 0x27203ac2770f89 0x2bc5f18c6906ba)) (q (w 0x30cc35880ad0882 0x2c34084c900ea 0xac01b8001010a 0x392015c64100e2) (w 0xac04640378aea 0xcf203ec0050057 0xea2042c0df05fe 0x1f400580050132))) (q (q (w 0xb3c0f9407d811a 0xe4c4a240918016 0x48c195808b09ea 0xb4c04a80eb01a2) (w 0xb4434086670406 0x13240058441088a 0x3d4309821e8117 0x198c07084cf0a4a)) (q (w 0x1324340808b124a 0x7dc1d4400b8016 0x2c3fd808710fe 0x1f144408813014a) (w 0x1914320807d0056 0x2e002808d00e2 0x2c01580910f99 0x221c005c005011a))))) (q (q (q (q (w 0x20a412288868057 0x3fc456407d8016 0x22e07f8454810f 0x1e2c048c01f0475) (w 0x149417c80f4812b 0x13a04cc421160a 0x27ba011c0230aca 0x4446480d51326)) (q (w 0x2c9a027c56d170e 0x232204ecae9029e 0x2e22053c8df16ee 0x15b4027842114d2) (w 0xbcc17340ad8d12 0x8ea057c6ff018e 0x221c00a87c5006a 0x845b340bf8016))) (q (q (w 0x1d9c3cc81550ed6 0x14cc2d5858b0962 0x8ea010c4e3085e 0x20a43e28105005e) (w 0xf140b88976805f 0x300c01780210796 0x226c05684211052 0x1bf442e842f09c6)) (q (w 0x162405f855514fe 0x14c4038859b002a 0x860058883110e 0x12a4439804f0751) (w 0x220c443878d094a 0x237c42e402f8016 0x170c4648ac112c2 0x7f43cc89ef11d6)))) (q (q (q (w 0x12945c480b10ca6 0x221c344804f015a 0x2af444d40bf8016 0x2fc43984c50b86) (w 0x221c017855514fe 0x2172017c00b1106 0x234441846f1612 0x1e7c351863314fe)) (q (w 0x840178829115e 0x2c3f08071110e 0x204053805c8043 0xbe2b784211512) (w 0x2ac407a8b7708a9 0x177454789bf1376 0x19aa02ec56f12be 0x12bc45d84e50ba6))) (q (q (w 0x194c15d80ed0176 0x1e6c47588b30b16 0x2c443878b0f12 0x217401783a88103) (w 0x29f2053c07108de 0x29c439889b01ca 0x8601088830ade 0x13c53f80350521)) (q (w 0x2c3e2888701f2 0xd44718290806b 0x1c401087e11106 0x12ac20f8060806b) (w 0x1744af808b0a36 0x2f3202ec0ff025e 0x17403880f9013a 0x15bc03880f90d12))))))) (q (q (q (q (q (q (w 0x220c44d805d9782 0x22e0fb8a7c80c3 0x220c02e887300c2 0x221a01ac021006a) (w 0x22da02ec00b0292 0x204c52284a102a2 0x1a9c319882f1052 0x1e7c3d286f90d46)) (q (w 0x1f14414805d115e 0xd401087e1110e 0x2734044405d8016 0x2d1404d84411192) (w 0x3e400581391732 0xfe44e6844080c3 0x1474050807f0486 0x233c00a408981f2))) (q (q (w 0x404161802d0b36 0x31dc04484d90212 0x20bc2b7842100c2 0x7c148406180e2) (w 0x1841d4409b8f16 0x18600588871806 0x22e439808b1135 0xd402e888300c2)) (q (w 0x139c38a40218042 0x26542d080810046 0x17cc4408c371552 0x1e2447587910ef2) (w 0x140c18786490016 0x1dc42c5808f071e 0x204c319878b0f36 0x12bc28888ba8047)))) (q (q (q (w 0xc9c4148c030166 0x162c3b88023165a 0x1e6c47586a70056 0x23c3c587890f26) (w 0x1f8403680b90c66 0x30ca011c0210be6 0x8e01185751616 0x114a01ac8b30089)) (q (w 0x159417a404581ea 0x16842cf8c9909ce 0x2aa462b8081132a 0x1e6c2f98881186e) (w 0x23ac3c887790f16 0x1e3202ec00b0f12 0x172030c5a7095e 0x7c41e88130c92))) (q (q (w 0x1dc319878b0056 0x842f987e10046 0xde01b889a8047 0x315a011c0230f1d) (w 0xf1c3cd877103ae 0x18cc3c685930f16 0x17600585f3186e 0x17403780871865)) (q (w 0x1f8403884391552 0xac01180210be6 0x26c319405d8a06 0x8c121805c80db) (w 0x206072889a80bb 0x174036855500de 0x843f080230056 0x232406f814a8043))))) (q (q (q (q (w 0x2e240d981ad0c46 0x15b4210804f015a 0x2645cf84668047 0x1c4c022404f8d12) (w 0xe2c5a18442808b 0x2c14070841b128a 0x14c07f851f0a36 0x1c461980f90d12)) (q (w 0x18ca02ec08d0042 0x2c44387e1012a 0x2e74027855c80db 0x8443f807100da) (w 0x121c162404f811a 0x18cc4e0878d0f16 0x122c013872280db 0x163c25786af076a))) (q (q (w 0x1ae42c581cf0576 0x1152037c0150f36 0x2c40d382a30956 0x12e4582871f0666) (w 0x29e44fb82dd09b2 0x1084049806f0f56 0x15545ce855d08ce 0x2f8c440801500da)) (q (w 0x1f84038804f17de 0x1a24443802110fe 0x294005805d011a 0x221c04887e0809f) (w 0x1cc5e2405d8016 0x204c5228209092e 0x19240058829110e 0x13c3f0805d0e36)))) (q (q (q (w 0x123c01386ca80bb 0xf9c35d8121076a 0x163c30789f7016a 0x1e943af88eb0d4e) (w 0x5403e87a10f32 0x1745f78be31102 0x8443f87e10896 0x300c414808d0a06)) (q (w 0x2940058887009e 0x204c05e821c804f 0x220c451878b003e 0x1f84010887f004e) (w 0x16ea00fc00b110e 0x2c02b40218016 0x13e0058062804f 0xa02bc00b10f9))) (q (q (w 0x2c09340038016 0x18e005812c80bb 0x259a005c00b02ad 0x12037cb570e26) (w 0x139c337401f803e 0x1bc1c084b880e7 0x148a022c04505ee 0x37c344842109ee)) (q (w 0x1f61818a9c80df 0x143f0826f003d 0x23c03088ba803f 0x1ce177807280c3) (w 0x247a043c215003d 0x3dc0a6408f823e 0x28c03f8243139a 0x1fe07f815300a6)))))) (q (q (q (q (q (w 0x90c3fd8bef1161 0x18cc3c488eb0123 0x16bc06080e2812b 0x290c210808f0a3a) (w 0x204c03f80950072 0x3e407f84450882 0x25600f878f0b66 0x7c41480e71105)) (q (w 0xfb4170819a8133 0x141c30a80988137 0x1e24475878b0f36 0x26631987930d4e) (w 0xb43478a2318d5 0x10840bd81110126 0x155401c8a43004a 0x16cc0a9827b0132))) (q (q (w 0x7c3c78813012a 0x2d640b9805a8133 0x16e15687fb041e 0x264409809510fe) (w 0x1e2c3c488b311d6 0x12bc0ae409d8c66 0x28636f83ed0962 0x23ac5ac853515b9)) (q (w 0x2843cf87990e06 0x3c4414887f0ff6 0x940c6801b0b5e 0x2542d9809d1486) (w 0x7c04c878f1026 0x30ac3b6815a812b 0xf6411280df01de 0xa7448a841f098e)))) (q (q (q (w 0x7c0ff828508e6 0x4345c4816a8133 0xaa04ec01f0222 0x1fc2204095812a) (w 0x20f203fc0f9088a 0x6c0f78025001e 0xc3c08183390236 0x3e00f888304f2)) (q (w 0x170c5f7815f0a45 0xb74548866d09ea 0x1a2404186ed001e 0xab43e288830d6e) (w 0x1e4435285b30a42 0x1e2447580730a0e 0x21fc00f8b9d0c66 0x1e3c03f80951026))) (q (q (w 0xaa404d80ce801f 0x1e6c00788131052 0x1e4c353878911d6 0x2545ce86330f16) (w 0x204a007c78f00fe 0x2463c488eb0122 0x1644548a7b0d31 0x1394178876f023a)) (q (w 0x83c4588b590e82 0x16c3e387fd0456 0x244409850700e6 0x1e2c3c488b311d6) (w 0x3c04a8b9d0c66 0x34401d80f4801f 0x40c19c801b07b2 0x7c04182790b66))))) (q (q (q (q (w 0x131c0878c108077 0x13d40778c5301a2 0x54c01d8a9105fa 0xee344801f0b66) (w 0x14a007c00f0055 0x14e00f815306e6 0x3e619800f0f99 0x200202cc129003d)) (q (w 0x11bc406405b8a0e 0x20e3ea831a80e7 0x7a048c9ff0c65 0xf6c233409581e6) (w 0x1c4011c01f0046 0x26e007808d0d12 0x2e242d8845b0301 0x4fc02c8c6b001a))) (q (q (w 0x15b454483b7020e 0x512006c01f0842 0x28600f813904f6 0x22402c810912f5) (w 0x18c210856d01f2 0x284006801101aa 0x26c007808d00e2 0x202c5b58848801b)) (q (w 0x60202bc057095a 0x31ac5c4845b143e 0x2a242ee89bb00b2 0x28e00f84210ada) (w 0x1e6c03983ed0279 0x162053c09b0f56 0x31aa056c56d1376 0x187c0d38a1f00aa)))) (q (q (q (w 0x2b45c4811103f6 0x5405383330b86 0x2a24006802f0146 0x3c04684210ada) (w 0x16cc2d8402f803e 0x6a40354055803e 0x1540c081950356 0x15600f84210ada)) (q (w 0x2c4408481ab0ffd 0x194044835d00d6 0x1642208025021e 0x10842b680f90b66) (w 0xbc02a8063003e 0x3c046809b001a 0x141c42a400d80e2 0x179400b402f9026))) (q (q (w 0x5e46f804300ce 0x31ac21f83790741 0x9e454b80591886 0x14640234055803e) (w 0x30441bc839f0a2e 0x131c635843f0596 0x59c02c8c431712 0x90c00b889b00aa)) (q (w 0x34c0088279001a 0x1c402ac01f001e 0xde01b800e80cb 0xf7409985971375) (w 0xd7420e826d013a 0xa142d78a37098e 0x3c01b801f0aea 0x204c01a805a806f)))))))) (q (q (q (q (q (q (w 0x3431987891136 0x4942f3804c806b 0x13dc2d9802507e2 0x237c0bd8b2301ea) (w 0x13600f837f115a 0x16e541850700e5 0x43198035009a 0x3400780370022)) (q (w 0xde038824300ca 0x27e40de80471821 0x22b404780e5004e 0x7c13c8a3700fe) (w 0x104c08f83dc804f 0x2c042d780f706ba 0x129402c4047803e 0x59c02380010f1a))) (q (q (w 0x540068279004e 0x9e00f8037001e 0x16bc25280010f19 0x7c034808f0252) (w 0x5400680271866 0xdc0318037001e 0xde2ba8094804f 0x82013c02700e1)) (q (w 0x11e013800d0486 0x1e342568055005d 0x166c06980010c66 0x340138021008e) (w 0x9d402d4021801e 0x18cc01a878d094a 0x3400783db0002 0x8402380270b36)))) (q (q (q (w 0x220a010c071003e 0x90c04889d3007e 0x4319878911d6 0x34010800f006e) (w 0x9c00b80a4804f 0x5e0138063001e 0xc6c041804300ad 0x1e2c3c4879b11d6)) (q (w 0x3c01b80010c66 0x9c00b800d0042 0x27b409b8bb8805f 0x447b878c806b) (w 0x9c0178015006e 0x5e006800f002e 0xdfc166855501b5 0x3c0108017001a))) (q (q (w 0x15bc06c400d814a 0xc220400f803e 0x341d44003888a 0x5e2d7801e801b) (w 0x8600f85b31135 0x8a013c6ff00c1 0x3401540238d12 0x1c4c03c8a1c801b)) (q (w 0x93c0ff8689010a 0xbe046803b001a 0x24cc06f80eb0b5d 0x27404c815b061a) (w 0x7c0ff86890b66 0x11ec13187f2806f 0x34127802f006e 0x14c50e402f811a))))) (q (q (q (q (w 0xd5c0ef40378076 0x3d45488ae30672 0x2c843448b0501de 0x7c03783730022) (w 0x174089822e807f 0xfc00583d7037a 0xec03783731642 0xdc50e801f0022)) (q (w 0x234006824f0076 0x340178a35005e 0xe9c073801e8017 0x34611800b011a) (w 0x4603a800c8017 0x2ac006400b8016 0x4c40fd815a805f 0x840948025013a))) (q (q (w 0xba010c01f184e 0x2f0403a400b8016 0xd2017c00b001a 0x2c139801f0ade) (w 0x2e006802f049e 0xbe2f084150c3d 0x2e006800b1845 0x12c00980c304d9)) (q (w 0x93c51b801b004a 0x16bc3c784c7001a 0x2e3e6801f0016 0x2e0058c230019) (w 0x16bc00d8025184d 0x34127812f146e 0x7c0058b010f1e 0x440068c2300e2)))) (q (q (q (w 0x20bc005c00d0156 0x46324800a801b 0x7a01ac27b003d 0x43400f4037850a) (w 0x10e160801e807f 0x7a023c2c9003d 0x8a400f404b858e 0x14e116801e809b)) (q (w 0x7a02ac221003d 0x9e400f405180a2 0x16e3a5801e80af 0x7a02eca37003d) (w 0x2c4c00f40618396 0x1965de801e80c7 0x7a033cbb9003d 0x118400f4069985a))) (q (q (w 0x1be04382be80d7 0x7a039cab3003d 0x16cc00f407587b6 0x1fe635801e80f3) (w 0x7a041cc0f003d 0x2a400f40338066 0x21e04b801e810b 0x7a044c26d003d)) (q (w 0x1c00f40318062 0x1e244758026800f 0x4400a401f8c66 0x16e4fa805a804f) (w 0x10c17b80450109 0x1e342528088808b 0xcc00b80451846 0x116013800b03fe)))))) (q (q (q (w 0x1ee414807b1101 0x22045f780ab00d9 0x44006808597c6 0x2202013c027008a) (w 0x116441887f017a 0x2f32013c0270022 0x1cc013889b004a 0x176005803700ba)) (q (w 0x1ac44d8b890041 0x86013800b006a 0x1e24475807b10fd 0x840224027985e) (w 0x1f3402e8011004e 0x22045f7806c8043 0x84046803b146a 0x340088be3002a))) (q (q (w 0x4400a8085014a 0x4402287cd001a 0x1a2402d81868043 0x1d4017808705f6) (w 0xcc00b807303fe 0x9e00580430ade 0xea2017c08b0041 0x1c401780210046)) (w 0x12a40fb87808047 0x2aac05080290f1a 0x4400a80230042 0x2f801a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16107503721),(1,8855450586257318019264),(2,120),(3,58337681401420467055870108),(4,5977456734395329339483),(5,1523833),(6,991322),(7,8892389116448324722857),(8,1925241),(10,15704498285),(11,117111680147625),(12,9445818456958840709312),(15,20771641885507236673649391600360849436),(16,126452226793576),(17,1085473621457969256),(18,1013427027637010588),(19,72846414748456528710541433),(20,12886392889),(21,124),(23,8892339542761657016424),(24,117111411720354),(25,106115422822563),(26,12416639145),(27,12953526441),(28,16108011625),(30,1697989016619057334),(31,11342749859),(32,131957033337000),(33,12953559227),(35,12685107357),(36,11476992165),(37,12685107373),(38,12617973908),(39,17248944320),(40,14295474325),(41,12617810068),(42,12685090965),(43,12953526455),(44,120960574890146),(47,990909029500158114),(48,106115422937245),(49,13691756731),(50,127006345191593),(51,127005875314838),(52,112162736734356),(53,102816686645417),(55,2804193363119000879132),(56,212),(59,16107765865),(60,15101239453),(62,968376736571383967),(63,117111008805013),(64,1044962122176995449),(65,106115490046116),(68,120960574922914),(70,224),(72,72544182816120727407132728),(73,8560257641233065255107),(78,1013427025489469596),(80,1085494517279678633),(82,214),(86,72846562322412968020091049),(87,1752110268949422145),(91,1008875043390586971),(96,1013430876867526815),(98,9445746396615688061084),(102,842269348928454819),(110,1080982122096296133),(122,123710025162926),(133,8560068465856640999560),(151,127008694264015),(189,123709488226505),(251,132506655056073),(313,105564391546937),(314,69823768108488133954838710),(358,127558852731078),(381,113262651236539),(648,210014304739375),(765,8781690619464139595927),(853,213310356422684),(966,4612231013362907709496),(973,3416445),(998,1736825),(1065,842274297670394025),(1141,3383679),(1181,869297544769233046),(1193,127558852403371),(1199,1044962122244219075),(1207,1085495069048692899),(1245,1071984270166532259),(1293,69822882502621565881204900),(1302,842268249215500451),(1306,100066833408057),(1313,126457259958377),(1343,109962438058089),(1348,8560329698827103183043),(1413,1044962122244219081),(1476,123709890928812),(1486,126455112474729),(1510,14362935417),(1555,1753288),(1559,1693459025222377576)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2444153 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x14c51680510049 0xfc09982a50077 0x12943cd80590caa 0xa4617878d0f16) (w 0x146a014c00b0142 0x3d45c4860b0c1a 0x26ec4b7810b02da 0x1e4018809d0266)) (q (w 0x2f34018c56f12be 0x8401780290026 0xa600880150046 0xadc35580af1101) (w 0x27c3c488eb1052 0x18cc3c5879b0caa 0x9cc3c6800d095e 0x4400a80230052))) (q (q (w 0x144400f402380e2 0x17ec2e180b6803f 0x1f40168387025e 0xd4033806510a6) (w 0x3400880150016 0xf4404440298042 0x1fc1ad838506a2 0xdc0198017009a)) (q (w 0xf461740178086 0x840058029002e 0x5e05280110046 0x12415180070011) (w 0x20c17b893b00fa 0x26021806100ae 0x2c2a00fc01f10f1 0x110403c80c50732)))) (q (q (q (w 0x20a415b801f0006 0x129425884a911d6 0x18cc3c680910f12 0x8c010804f04e6) (w 0x5c0068011002a 0xb44a980068007 0x37400e80c10112 0x110403c82fb0082)) (q (w 0x634439812f04ea 0x12c425484af00de 0x28d43c68091094a 0xa4c001830f0012) (w 0x5401180210016 0x29400b800d0022 0x302001c02b00e2 0x58c01683a5087e))) (q (q (w 0x5fc07e80cd02f6 0x6c035806900fe 0x1e40498025013a 0x1554005808d0842) (w 0xc5218b9d0072 0x9a003c7cd014a 0x309a004c007001e 0x202006c8730062)) (q (w 0x3e00380030aaa 0x154099860b1435 0x274221805f015a 0x11c1ae8019098e) (w 0x1c00580630096 0x4cc01d40098012 0x1c0058059007e 0x4cc51640118012))))) (q (q (w 0x2e2404e805300fe 0x2a2400480110996 0x1554005800f0842 0x32004c0070006) (w 0x1c00480130902 0xdfc166400980e2 0x29400380030aaa 0x26004800300ee)) (q (w 0x400381f70149 0x14004800314fe 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1719 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3631 := (m.bitC 32 5 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h50 h58 h59 h63 h64 h76 h114 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u12 := (R (R (R Z4025 u50 50) u76 76) u114 114)
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4073,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1212 u72 72),(R u71 Z2004 71),(R Z2883 u64 64)⟩,⟨⟨Z599,(R (R Z4148 u50 50) u114 114),Z599,Z599⟩,Z1408,(R u44 (R u12 Z2242 12) 44),Z3306⟩,⟨Z847,Z1571,(R Z2434 u127 127),Z3574⟩,⟨Z1037,Z1783,(R Z2695 u114 114),Z3837⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4091,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1307,Z2054,Z2909⟩,⟨(R u70 Z661 70),(R Z1453 u61 61),(R u125 Z2318 125),Z3331⟩,⟨Z903,Z1619,Z2485,Z3620⟩,⟨Z1079,(R Z1849 u108 108),Z2757,Z3877⟩⟩,⟨⟨⟨(R u12 Z424 12),Z4108,(R u12 Z424 12),(R u12 Z424 12)⟩,Z1354,(R (R (R Z2164 u105 105) u108 108) u122 122),(R u125 (R u121 Z3136 121) 125)⟩,⟨(R u71 Z717 71),Z1508,Z2360,Z3390⟩,⟨Z942,(R u1 Z1647 1),Z2626,Z3733⟩,⟨(R u7 Z1124 7),(R u6 Z1909 6),(R Z2804 u114 114),Z4039⟩⟩,⟨⟨⟨Z512,Z4127,Z512,Z512⟩,Z1384,(R u44 Z2226 44),(R u125 Z3188 125)⟩,⟨Z781,(R u63 Z1538 63),(R u63 Z2392 63),Z3517⟩,⟨Z982,(R (R Z1742 u66 66) u114 114),Z2657,Z3805⟩,⟨Z1163,(R u7 Z1967 7),Z2838,(R (R Z4056 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4078,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1223 57),Z2023,Z2893⟩,⟨⟨Z610,Z4153,Z610,Z610⟩,Z1416,Z2280,Z3310⟩,⟨(R (R Z870 u2 2) u50 50),(R Z1584 u127 127),(R u44 Z2440 44),Z3589⟩,⟨(R Z1055 u69 69),(R Z1794 u67 67),Z2700,Z3858⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z4095 u50 50) u114 114),(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1318 u89 89) u122 122),(R Z2063 u72 72),(R u57 Z2927 57)⟩,⟨(R u70 Z673 70),Z1485,Z2332,Z3341⟩,⟨Z916,Z1623,(R u57 Z2502 57),Z3641⟩,⟨(R u70 Z1095 70),Z1857,Z2768,Z3881⟩⟩,⟨⟨⟨Z440,Z4113,Z440,Z440⟩,(R (R Z1371 u89 89) u123 123),(R (R Z2168 u105 105) u122 122),(R u125 (R u121 Z3149 121) 125)⟩,⟨(R u71 Z726 71),Z1513,Z2367,Z3446⟩,⟨(R Z950 u67 67),Z1661,(R (R Z2641 u113 113) u123 123),Z3756⟩,⟨(R u7 Z1130 7),(R u6 Z1921 6),(R u63 Z2811 63),Z4043⟩⟩,⟨⟨⟨(R (R Z521 u67 67) u76 76),Z4132,(R (R Z521 u67 67) u76 76),(R (R Z521 u67 67) u76 76)⟩,Z1388,(R u44 (R u12 Z2230 12) 44),(R u63 Z3231 63)⟩,⟨Z792,(R u63 Z1544 63),(R u63 Z2399 63),Z3524⟩,⟨Z998,Z1746,Z2667,Z3816⟩,⟨Z1181,(R u7 Z1974 7),(R Z2853 u127 127),Z4060⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),Z4082,(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76)⟩,(R u57 Z1231 57),(R Z2034 u8 8),Z2897⟩,⟨⟨(R Z628 u69 69),Z4160,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1427 u76 76),(R Z2297 u61 61),(R Z3314 u127 127)⟩,⟨Z882,Z1598,Z2465,Z3602⟩,⟨(R u6 Z1065 6),(R u44 Z1804 44),(R Z2722 u61 61),Z3862⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4099,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1322,(R u57 Z2078 57),(R u44 Z3072 44)⟩,⟨(R u70 Z679 70),Z1490,Z2339,Z3376⟩,⟨Z926,Z1630,Z2594,Z3663⟩,⟨(R u70 Z1102 70),Z1864,Z2783,Z3886⟩⟩,⟨⟨⟨Z466,Z4117,Z466,Z466⟩,Z1376,Z2214,Z3178⟩,⟨(R u71 Z732 71),Z1522,Z2372,Z3489⟩,⟨Z964,(R (R Z1687 u105 105) u113 113),(R Z2645 u123 123),Z3762⟩,⟨(R u71 Z1146 71),(R u70 Z1940 70),Z2819,Z4048⟩⟩,⟨⟨⟨(R u44 (R u12 Z534 12) 44),Z4137,(R u44 (R u12 Z534 12) 44),(R u44 (R u12 Z534 12) 44)⟩,(R u12 Z1392 12),(R u44 Z2234 44),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨(R u1 Z804 1),(R u63 Z1552 63),Z2410,Z3547⟩,⟨Z1013,Z1760,Z2681,Z3825⟩,⟨Z1191,(R u71 Z1988 71),(R Z2858 u127 127),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4086,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1292 u58 58),Z2043,Z2904⟩,⟨(R u6 Z642 6),Z1434,(R Z2302 u61 61),Z3319⟩,⟨(R (R Z897 u66 66) u114 114),(R Z1613 u64 64),Z2476,Z3614⟩,⟨(R u6 Z1073 6),Z1837,(R Z2749 u113 113),Z3873⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4104,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1346 u59 59),Z2117,(R (R Z3100 u122 122) u123 123)⟩,⟨(R u7 Z701 7),Z1497,Z2346,Z3384⟩,⟨Z933,Z1636,(R Z2615 u59 59),Z3696⟩,⟨(R u7 Z1116 7),Z1880,Z2794,Z4035⟩⟩,⟨⟨⟨(R u12 Z477 12),Z4121,(R u12 Z477 12),(R u12 Z477 12)⟩,Z1380,(R (R Z2221 u108 108) u123 123),(R (R Z3182 u61 61) u64 64)⟩,⟨Z749,Z1531,Z2382,Z3501⟩,⟨Z977,Z1721,Z2653,Z3787⟩,⟨(R u71 Z1153 71),(R u70 Z1950 70),(R u63 Z2824 63),Z4052⟩⟩,⟨⟨⟨Z580,Z4143,Z580,Z580⟩,Z1402,(R u44 (R u12 Z2238 12) 44),Z3302⟩,⟨(R u65 Z824 65),Z1562,Z2419,Z3566⟩,⟨Z1031,Z1775,Z2691,Z3829⟩,⟨Z1198,(R u71 Z1997 71),Z2871,Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4074,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1213 u72 72),Z2005,(R Z2884 u64 64)⟩,⟨⟨(R Z601 u5 5),(R (R Z4149 u50 50) u114 114),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1410,(R u44 (R u12 Z2243 12) 44),Z3307⟩,⟨Z850,Z1572,Z2435,Z3575⟩,⟨Z1041,Z1784,(R Z2696 u114 114),Z3839⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4092,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1309,(R Z2059 u72 72),Z2910⟩,⟨(R u70 Z664 70),(R Z1475 u89 89),(R Z2324 u105 105),Z3333⟩,⟨Z905,Z1620,(R Z2486 u108 108),Z3629⟩,⟨(R u70 Z1086 70),(R Z1850 u108 108),Z2761,Z3878⟩⟩,⟨⟨⟨Z431,Z4109,Z431,Z431⟩,Z1356,(R (R Z2165 u105 105) u108 108),(R u125 (R u121 Z3137 121) 125)⟩,⟨(R u71 Z720 71),Z1509,Z2361,Z3434⟩,⟨(R Z945 u67 67),(R u1 Z1653 1),Z2627,Z3735⟩,⟨(R u7 Z1126 7),(R u6 Z1914 6),Z2806,Z4040⟩⟩,⟨⟨⟨Z513,Z4128,Z513,Z513⟩,(R u12 Z1385 12),(R u44 (R u12 Z2227 12) 44),(R u125 Z3193 125)⟩,⟨(R (R Z786 u72 72) u76 76),Z1540,(R u63 Z2394 63),Z3519⟩,⟨Z985,(R (R Z1743 u66 66) u114 114),Z2664,Z3806⟩,⟨Z1170,(R u7 Z1968 7),Z2839,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4079,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 Z1225 57),Z2025,Z2894⟩,⟨⟨Z618,Z4154,Z618,Z618⟩,Z1419,Z2281,(R Z3311 u127 127)⟩,⟨Z872,(R Z1585 u127 127),(R u44 Z2446 44),Z3591⟩,⟨(R Z1056 u69 69),(R Z1795 u67 67),Z2703,Z3859⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4096,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1319 u89 89) u122 122),(R u57 Z2067 57),(R u57 Z2928 57)⟩,⟨(R u70 Z674 70),Z1486,Z2334,Z3372⟩,⟨(R Z919 u3 3),Z1625,(R u57 Z2503 57),Z3642⟩,⟨(R u70 Z1097 70),Z1858,(R Z2776 u50 50),Z3882⟩⟩,⟨⟨⟨Z453,Z4114,Z453,Z453⟩,(R (R Z1372 u89 89) u123 123),Z2170,(R u125 (R u121 Z3150 121) 125)⟩,⟨(R u71 Z727 71),Z1518,Z2368,Z3477⟩,⟨Z951,(R u65 Z1670 65),(R (R Z2642 u113 113) u123 123),Z3757⟩,⟨(R u71 Z1139 71),(R u6 Z1925 6),(R u63 Z2814 63),Z4044⟩⟩,⟨⟨⟨(R (R Z522 u67 67) u76 76),(R (R Z4133 u50 50) u114 114),(R (R Z522 u67 67) u76 76),(R (R Z522 u67 67) u76 76)⟩,(R u12 Z1389 12),(R u44 Z2231 44),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨(R u1 Z795 1),(R u63 Z1547 63),(R u63 Z2401 63),Z3534⟩,⟨Z999,Z1752,Z2678,Z3818⟩,⟨(R Z1184 u8 8),(R u7 Z1976 7),(R Z2854 u127 127),Z4061⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R Z4083 u50 50) u114 114),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,(R u57 Z1235 57),Z2038,Z2901⟩,⟨⟨Z633,Z4162,Z633,Z633⟩,Z1428,(R Z2299 u61 61),(R Z3315 u127 127)⟩,⟨(R (R Z894 u66 66) u114 114),(R Z1609 u64 64),Z2470,Z3606⟩,⟨(R u6 Z1067 6),Z1826,(R Z2725 u61 61),Z3864⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4100,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1327,(R u57 Z2080 57),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨(R u7 Z694 7),Z1491,Z2341,Z3378⟩,⟨Z928,Z1632,Z2595,Z3684⟩,⟨(R u70 Z1103 70),Z1866,Z2787,Z4032⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u76 76),Z4118,(R (R Z468 u66 66) u76 76),(R (R Z468 u66 66) u76 76)⟩,Z1377,(R (R (R Z2217 u105 105) u108 108) u123 123),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z735,Z1523,Z2374,Z3491⟩,⟨Z973,Z1693,(R (R Z2646 u113 113) u123 123),Z3763⟩,⟨(R u71 Z1148 71),(R u70 Z1944 70),(R u63 Z2820 63),Z4049⟩⟩,⟨⟨⟨(R u44 (R u12 Z540 12) 44),(R (R Z4140 u50 50) u114 114),(R u44 (R u12 Z540 12) 44),(R u44 (R u12 Z540 12) 44)⟩,Z1393,(R u44 Z2235 44),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨(R u1 Z811 1),(R u63 Z1553 63),Z2412,Z3551⟩,⟨Z1022,Z1763,Z2682,Z3826⟩,⟨Z1193,(R u71 Z1991 71),Z2859,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4087,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1293 u58 58),Z2045,Z2906⟩,⟨(R u6 Z648 6),Z1442,(R u125 Z2305 125),Z3320⟩,⟨Z898,Z1614,(R Z2482 u108 108),Z3615⟩,⟨(R u6 Z1074 6),Z1838,Z2753,Z3874⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4105,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1347 u59 59),Z2124,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨(R u7 Z704 7),Z1499,Z2348,Z3385⟩,⟨Z935,Z1637,(R Z2616 u59 59),Z3707⟩,⟨(R u7 Z1118 7),(R Z1900 u69 69),(R Z2800 u114 114),Z4036⟩⟩,⟨⟨⟨(R u12 Z480 12),Z4124,(R u12 Z480 12),(R u12 Z480 12)⟩,(R u12 Z1381 12),(R (R Z2222 u105 105) u123 123),(R (R Z3183 u58 58) u61 61)⟩,⟨(R u12 Z751 12),Z1533,(R u63 Z2385 63),Z3508⟩,⟨Z978,Z1724,Z2654,Z3789⟩,⟨(R u71 Z1155 71),(R u70 Z1951 70),Z2829,Z4053⟩⟩,⟨⟨⟨Z587,Z4144,Z587,Z587⟩,Z1403,(R u44 (R u12 Z2239 12) 44),Z3303⟩,⟨(R u65 Z830 65),Z1563,Z2421,Z3568⟩,⟨Z1032,Z1777,Z2692,Z3830⟩,⟨Z1202,(R u71 Z2000 71),Z2875,(R (R Z4070 u50 50) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4075,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1214 u72 72),Z2011,(R Z2885 u64 64)⟩,⟨⟨(R Z602 u5 5),(R (R Z4150 u50 50) u114 114),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1412,Z2276,Z3308⟩,⟨Z856,(R Z1582 u127 127),(R u44 Z2436 44),Z3577⟩,⟨(R Z1051 u69 69),Z1786,(R Z2697 u114 114),Z3841⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4093,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1312,(R Z2060 u72 72),Z2911⟩,⟨(R u70 Z667 70),Z1481,Z2329,Z3335⟩,⟨Z907,Z1621,(R Z2487 u108 108),Z3631⟩,⟨(R u70 Z1089 70),(R Z1851 u108 108),Z2762,Z3879⟩⟩,⟨⟨⟨(R u12 Z433 12),Z4110,(R u12 Z433 12),(R u12 Z433 12)⟩,Z1365,(R (R (R Z2166 u105 105) u108 108) u122 122),(R u125 (R u121 Z3138 121) 125)⟩,⟨(R u71 Z721 71),Z1510,Z2362,Z3441⟩,⟨(R Z947 u67 67),(R u1 Z1656 1),Z2630,Z3737⟩,⟨(R u7 Z1127 7),(R u6 Z1915 6),Z2807,(R (R Z4041 u50 50) u114 114)⟩⟩,⟨⟨⟨Z516,Z4129,Z516,Z516⟩,Z1386,(R u44 Z2228 44),Z3200⟩,⟨(R (R Z787 u72 72) u76 76),(R u63 Z1541 63),(R u63 Z2396 63),Z3521⟩,⟨Z986,(R (R Z1744 u66 66) u114 114),Z2665,Z3808⟩,⟨Z1174,(R u7 Z1971 7),Z2844,Z4058⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4080,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u57 Z1226 57),Z2028,Z2895⟩,⟨⟨Z619,Z4156,Z619,Z619⟩,(R Z1422 u76 76),Z2283,(R Z3312 u127 127)⟩,⟨Z873,(R Z1586 u127 127),(R Z2459 u64 64),Z3593⟩,⟨Z1057,(R Z1798 u67 67),Z2707,Z3860⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4097,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R (R Z1320 u89 89) u122 122),(R u57 Z2070 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R u70 Z676 70),Z1487,Z2335,Z3373⟩,⟨(R Z924 u3 3),Z1626,(R u57 Z2505 57),Z3645⟩,⟨(R u70 Z1099 70),Z1860,Z2781,Z3883⟩⟩,⟨⟨⟨Z454,Z4115,Z454,Z454⟩,(R (R Z1374 u89 89) u123 123),Z2183,(R (R u125 Z3155 125) u127 127)⟩,⟨(R u71 Z729 71),Z1519,Z2369,Z3483⟩,⟨Z952,(R u65 Z1673 65),(R Z2643 u113 113),Z3758⟩,⟨(R u71 Z1142 71),(R u70 Z1935 70),(R u63 Z2815 63),Z4045⟩⟩,⟨⟨⟨(R u12 Z528 12),Z4134,(R u12 Z528 12),(R u12 Z528 12)⟩,Z1390,(R u44 (R u12 Z2232 12) 44),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨(R u1 Z798 1),(R u63 Z1549 63),Z2404,Z3545⟩,⟨Z1000,Z1754,Z2679,Z3823⟩,⟨(R Z1186 u8 8),(R u7 Z1978 7),(R Z2856 u127 127),Z4063⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4084,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1269,Z2040,Z2902⟩,⟨⟨(R u6 Z638 6),Z4163,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1430,(R Z2300 u61 61),Z3317⟩,⟨(R (R Z895 u66 66) u114 114),(R Z1610 u64 64),Z2471,Z3610⟩,⟨(R u6 Z1069 6),Z1828,(R Z2726 u61 61),Z3866⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4102,(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1344 u59 59),(R u57 Z2081 57),Z3096⟩,⟨(R u7 Z695 7),Z1494,Z2343,Z3380⟩,⟨Z929,Z1634,Z2601,Z3689⟩,⟨Z1105,Z1869,Z2788,Z4033⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u76 76),Z4119,(R (R Z469 u66 66) u76 76),(R (R Z469 u66 66) u76 76)⟩,(R u12 Z1378 12),(R (R (R Z2219 u105 105) u108 108) u123 123),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z739,Z1525,Z2379,Z3495⟩,⟨Z975,(R (R Z1719 u2 2) u50 50),Z2647,Z3767⟩,⟨(R u71 Z1150 71),(R u70 Z1946 70),(R u63 Z2821 63),Z4050⟩⟩,⟨⟨⟨(R u44 (R u12 Z542 12) 44),Z4141,(R u44 (R u12 Z542 12) 44),(R u44 (R u12 Z542 12) 44)⟩,(R u12 Z1394 12),(R u44 (R u12 Z2236 12) 44),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨Z814,Z1555,Z2413,Z3563⟩,⟨(R Z1025 u5 5),(R Z1768 u3 3),Z2683,Z3827⟩,⟨Z1194,(R u71 Z1993 71),Z2860,Z4067⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4088,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R Z1294 u58 58),Z2048,Z2907⟩,⟨(R u6 Z651 6),(R Z1450 u61 61),(R u125 Z2310 125),Z3321⟩,⟨Z900,Z1616,(R Z2483 u108 108),Z3616⟩,⟨(R u6 Z1076 6),(R Z1846 u108 108),Z2755,Z3875⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),(R (R Z4106 u50 50) u114 114),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1348 u59 59),(R Z2142 u58 58),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨(R u7 Z706 7),Z1500,Z2351,Z3386⟩,⟨Z937,Z1638,(R Z2618 u59 59),Z3710⟩,⟨(R u7 Z1120 7),(R Z1901 u69 69),(R Z2801 u114 114),Z4037⟩⟩,⟨⟨⟨(R u12 Z484 12),(R (R Z4125 u50 50) u114 114),(R u12 Z484 12),(R u12 Z484 12)⟩,Z1382,(R u44 Z2224 44),(R u125 Z3186 125)⟩,⟨(R u12 Z758 12),Z1534,(R u63 Z2388 63),Z3510⟩,⟨Z979,Z1730,Z2655,Z3792⟩,⟨(R u71 Z1156 71),Z1952,Z2833,Z4054⟩⟩,⟨⟨⟨Z590,Z4145,Z590,Z590⟩,Z1405,(R u44 Z2240 44),Z3304⟩,⟨(R (R Z840 u89 89) u113 113),Z1565,(R Z2432 u127 127),Z3570⟩,⟨Z1034,Z1778,Z2693,Z3833⟩,⟨Z1204,(R u71 Z2002 71),(R Z2880 u64 64),Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4077,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 Z1220 57),Z2019,Z2890⟩,⟨⟨Z607,(R (R Z4151 u50 50) u114 114),Z607,Z607⟩,Z1414,Z2278,Z3309⟩,⟨(R (R Z868 u2 2) u50 50),(R Z1583 u127 127),Z2437,Z3579⟩,⟨(R Z1053 u69 69),Z1789,(R Z2699 u114 114),Z3854⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4094,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1317 u89 89) u122 122),(R Z2061 u72 72),(R u57 Z2926 57)⟩,⟨(R u70 Z670 70),Z1482,Z2330,Z3339⟩,⟨Z913,Z1622,(R u57 Z2499 57),Z3639⟩,⟨(R u70 Z1093 70),Z1852,Z2767,Z3880⟩⟩,⟨⟨⟨(R u12 Z437 12),Z4111,(R u12 Z437 12),(R u12 Z437 12)⟩,(R (R Z1370 u89 89) u123 123),(R (R (R Z2167 u105 105) u108 108) u122 122),(R u125 (R u121 Z3148 121) 125)⟩,⟨(R u71 Z723 71),Z1512,Z2366,Z3443⟩,⟨(R Z948 u67 67),(R u1 Z1658 1),Z2639,Z3746⟩,⟨(R u7 Z1129 7),(R u6 Z1920 6),(R u63 Z2808 63),Z4042⟩⟩,⟨⟨⟨Z519,Z4130,Z519,Z519⟩,(R u12 Z1387 12),(R u44 Z2229 44),(R Z3210 u122 122)⟩,⟨(R (R Z791 u72 72) u76 76),(R u63 Z1543 63),(R u63 Z2398 63),Z3522⟩,⟨Z990,(R (R Z1745 u66 66) u114 114),Z2666,Z3810⟩,⟨Z1176,(R u7 Z1973 7),Z2845,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u12 Z161 12),Z4081,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u57 Z1229 57),(R Z2033 u8 8),Z2896⟩,⟨⟨(R Z627 u69 69),Z4158,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1426 u76 76),Z2287,(R Z3313 u127 127)⟩,⟨Z876,Z1587,Z2464,Z3596⟩,⟨(R u6 Z1063 6),Z1799,(R Z2721 u61 61),Z3861⟩⟩,⟨⟨⟨Z368,Z4098,Z368,Z368⟩,(R Z1321 u122 122),(R u57 Z2076 57),Z3052⟩,⟨(R u70 Z677 70),Z1488,Z2337,Z3375⟩,⟨Z925,Z1629,(R Z2511 u50 50),Z3661⟩,⟨(R u70 Z1100 70),Z1863,Z2782,Z3884⟩⟩,⟨⟨⟨Z457,(R (R Z4116 u50 50) u114 114),Z457,Z457⟩,Z1375,(R Z2196 u59 59),Z3158⟩,⟨(R u71 Z730 71),Z1520,Z2371,Z3488⟩,⟨Z956,(R u65 Z1679 65),(R (R Z2644 u113 113) u123 123),Z3759⟩,⟨(R u71 Z1144 71),(R u70 Z1938 70),(R u63 Z2817 63),Z4046⟩⟩,⟨⟨⟨(R u44 (R u12 Z531 12) 44),Z4136,(R u44 (R u12 Z531 12) 44),(R u44 (R u12 Z531 12) 44)⟩,(R u12 Z1391 12),(R u44 (R u12 Z2233 12) 44),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨(R u1 Z802 1),(R u63 Z1550 63),Z2409,Z3546⟩,⟨Z1001,Z1758,Z2680,Z3824⟩,⟨(R Z1187 u8 8),Z1979,(R Z2857 u127 127),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4085,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1291 u58 58),Z2042,Z2903⟩,⟨⟨(R u6 Z641 6),Z4165,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1431,(R Z2301 u61 61),Z3318⟩,⟨(R (R Z896 u66 66) u114 114),(R Z1612 u64 64),Z2475,Z3613⟩,⟨(R u6 Z1071 6),Z1829,Z2742,Z3868⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4103,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1345 u59 59),(R u57 Z2083 57),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨(R u7 Z700 7),Z1496,Z2345,Z3382⟩,⟨Z931,Z1635,Z2607,Z3690⟩,⟨Z1110,(R Z1875 u5 5),Z2793,Z4034⟩⟩,⟨⟨⟨Z474,Z4120,Z474,Z474⟩,Z1379,(R (R (R Z2220 u105 105) u108 108) u123 123),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u12 Z745 12),Z1526,Z2380,Z3500⟩,⟨Z976,Z1720,Z2652,Z3786⟩,⟨(R u71 Z1152 71),(R u70 Z1949 70),(R u63 Z2823 63),Z4051⟩⟩,⟨⟨⟨(R u12 Z548 12),Z4142,(R u12 Z548 12),(R u12 Z548 12)⟩,(R u12 Z1395 12),(R u44 Z2237 44),Z3301⟩,⟨(R u65 Z821 65),Z1561,Z2415,Z3564⟩,⟨(R Z1027 u5 5),Z1774,Z2690,Z3828⟩,⟨Z1196,(R u71 Z1994 71),Z2863,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u7 Z295 7),Z4090,(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1295 u58 58),Z2051,Z2908⟩,⟨(R u6 Z653 6),(R Z1451 u61 61),(R u125 Z2316 125),Z3328⟩,⟨Z902,Z1617,(R Z2484 u108 108),Z3619⟩,⟨(R u6 Z1077 6),(R Z1847 u108 108),Z2756,Z3876⟩⟩,⟨⟨⟨Z421,Z4107,Z421,Z421⟩,Z1353,Z2161,(R (R Z3103 u108 108) u123 123)⟩,⟨(R u71 Z714 71),Z1502,Z2356,Z3388⟩,⟨Z939,Z1639,(R Z2620 u59 59),Z3719⟩,⟨(R u7 Z1122 7),Z1905,(R Z2802 u114 114),Z4038⟩⟩,⟨⟨⟨Z490,Z4126,Z490,Z490⟩,(R u12 Z1383 12),(R u44 Z2225 44),(R u125 Z3187 125)⟩,⟨Z775,Z1535,(R u63 Z2390 63),Z3512⟩,⟨Z981,(R Z1741 u66 66),Z2656,Z3803⟩,⟨Z1158,(R u7 Z1962 7),Z2836,Z4055⟩⟩,⟨⟨⟨Z596,(R (R Z4147 u50 50) u114 114),Z596,Z596⟩,Z1406,(R u44 (R u12 Z2241 12) 44),Z3305⟩,⟨Z845,Z1566,(R Z2433 u127 127),Z3572⟩,⟨Z1035,Z1780,(R Z2694 u114 114),Z3835⟩,⟨Z1207,(R u71 Z2003 71),(R Z2881 u64 64),Z4072⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
