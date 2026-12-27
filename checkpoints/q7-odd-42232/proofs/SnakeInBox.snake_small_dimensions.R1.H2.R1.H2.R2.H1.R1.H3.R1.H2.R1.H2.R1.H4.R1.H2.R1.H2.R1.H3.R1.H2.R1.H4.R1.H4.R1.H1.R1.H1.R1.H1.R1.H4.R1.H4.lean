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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (lf 7449468967) (lf 129206375243971) (lf 61030076801099)) (node (node (lf 118209782210711) (lf 1490998) (lf 118209782210711) (lf 118209782210711)) (lf 101167352037526) (lf 132506252353737) (lf 141303419314353)) (node (node (lf 14966579351) (lf 136354475212896) (lf 14966579351) (lf 14966579351)) (lf 106115557138589) (lf 999920078253801626) (lf 3293443)) (node (lf 26940786663461) (lf 5033746499) (lf 123709890896033) (lf 3522871))) (node (node (node (lf 1679517) (lf 3391869) (lf 1679517) (lf 1679517)) (lf 62125695672361) (lf 14027432139) (lf 132507057873101)) (node (node (lf 50031738740763) (lf 136351925076026) (lf 50031738740763) (lf 50031738740763)) (lf 12416639157) (lf 51132995624981) (lf 17181909224)) (node (node (lf 2885984291) (lf 138555109113976) (lf 2885984291) (lf 2885984291)) (lf 4362592287) (lf 123709890977997) (lf 3162383)) (node (lf 128104984289445) (lf 116561924366530) (lf 56631493189671) (lf 3195205))) (node (node (node (lf 5570224147) (lf 105564391079976) (lf 5570224147) (lf 5570224147)) (lf 1080969475564880044) (lf 6375989323) (lf 7449960527)) (node (node (lf 4093878293) (lf 123158724870216) (lf 4093878293) (lf 4093878293)) (lf 16711688377) (lf 122609976533143) (lf 208915598639164)) (node (lf 99517145063587) (lf 864796144299262110) (lf 1826911) (lf 3178785)) (node (lf 1053937981860438178) (lf 118211393151171) (lf 1908841) (lf 3424597))) (node (node (node (lf 14295670933) (lf 116560312827956) (lf 14295670933) (lf 14295670933)) (lf 103366241058964) (lf 1712209) (lf 1974385)) (node (node (lf 4228128799) (lf 119861129461846) (lf 4228128799) (lf 4228128799)) (lf 68723570860077) (lf 1549291054145634376) (lf 141304224686273)) (node (lf 10847144912193109418018) (lf 141300197744801) (lf 122610245099727) (lf 3195179)) (node (lf 11879686309) (lf 1044949476249747652) (lf 136904835915945) (lf 3424615)))) (node (node (node (node (lf 1335443) (lf 3473779) (lf 1335443) (lf 1335443)) (lf 12819243183) (lf 1053955576194228418) (lf 13355938164705535475754)) (node (node (lf 12416376981) (lf 136351656640566) (lf 12416376981) (lf 12416376981)) (lf 35737953558581) (lf 5839167571) (lf 8892402629997261095088)) (node (node (lf 1297071879269629980) (lf 1966192) (lf 1297071879269629980) (lf 1297071879269629980)) (lf 139100905971885) (lf 68725718605909) (lf 3482023)) (node (lf 57727649128485) (lf 13356277955) (lf 1153045214564941984) (lf 3522875))) (node (node (node (lf 647199) (lf 3506557) (lf 647199) (lf 647199)) (lf 11216124826914795126824) (lf 14027432133) (lf 1135039063399416012)) (node (node (lf 87421711769747) (lf 117660629778496) (lf 87421711769747) (lf 87421711769747)) (lf 136902151184567) (lf 120960574849172) (lf 140754200363192)) (node (lf 6644097059) (lf 4228309039) (lf 139103053766869) (lf 3293455)) (node (lf 8560081976655523119240) (lf 56630687899719) (lf 13208364209916567142438) (lf 3211591))) (node (node (node (lf 10403111059) (lf 119858042454056) (lf 10403111059) (lf 10403111059)) (lf 3557187603) (lf 100949364644900102929465414) (lf 110620845065368920025317422)) (node (node (lf 10537361557) (lf 131954818023496) (lf 10537361557) (lf 10537361557)) (lf 34638710399019) (lf 122060220711062) (lf 141304224522429)) (node (lf 98967322140834) (lf 11806208975238779568176) (lf 6510338079) (lf 3178789)) (node (lf 1417261) (lf 1035941177416278210) (lf 66527500755017) (lf 3277145))) (node (node (node (lf 47832446984211) (lf 1474612) (lf 47832446984211) (lf 47832446984211)) (lf 34638307680295) (lf 62128917192781) (lf 62129856913489)) (node (node (lf 6375596059) (lf 128657222615126) (lf 6375596059) (lf 6375596059)) (lf 68723839311917) (lf 52233044189211) (lf 141303956119745)) (node (lf 100617059377319) (lf 141300197728433) (lf 1008928926708908190) (lf 3211569)) (node (lf 15906218149) (lf 1044949476249731208) (lf 132506789159081) (lf 3391851)))) (node (node (node (node (lf 17717329929) (lf 3424633) (lf 17717329929) (lf 17717329929)) (lf 16040452267) (lf 5167996997) (lf 1941613)) (node (node (lf 12416458901) (lf 116560715481146) (lf 12416458901) (lf 12416458901)) (lf 66524816023607) (lf 6107619411) (lf 811091)) (node (node (lf 15100813471) (lf 131956831289446) (lf 15100813471) (lf 15100813471)) (lf 9298023808194401697948) (lf 68725987057749) (lf 3227913)) (node (lf 89464347790445215167578120) (lf 1459208065542299714) (lf 7181492323) (lf 3277119))) (node (node (node (lf 1695903) (lf 3408255) (lf 1695903) (lf 1695903)) (lf 132503030849705) (lf 15906480325) (lf 1957999)) (node (node (lf 981871590655615122) (lf 126456722931776) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288703145) (lf 120960574849172) (lf 1925339)) (node (lf 11476967587) (lf 106115691405487) (lf 123709890928797) (lf 3227925)) (node (lf 32438613270563) (lf 12027736546106405347394) (lf 128108608413863) (lf 3195211))) (node (node (node (lf 46732801187861) (lf 128654135607336) (lf 46732801187861) (lf 46732801187861)) (lf 1482805) (lf 16040730831) (lf 132507192058063)) (node (node (lf 14832378013) (lf 119860995244116) (lf 14832378013) (lf 14832378013)) (lf 11584834533905444192282) (lf 8120885333) (lf 25636487230)) (node (lf 30239321546787) (lf 106115691421881) (lf 6376054863) (lf 3162407)) (node (lf 3288703013) (lf 7047028745) (lf 66528037642281) (lf 3211615))) (node (node (node (lf 10671546515) (lf 136351522422836) (lf 10671546515) (lf 10671546515)) (lf 11437260579666835849238) (lf 114912858317001) (lf 13577312605488242360368)) (node (node (lf 10805829787) (lf 123159932829786) (lf 10805829787) (lf 10805829787)) (lf 95507501207548606221221916) (lf 12765570287955625001034) (lf 1157563659344150720)) (node (lf 127005338427555) (lf 7121298999747529801888) (lf 6510338141) (lf 3391797)) (node (lf 3288719403) (lf 58829979623499) (lf 1080992019110232232) (lf 3309933)))) (node (node (node (node (lf 630813) (lf 3539321) (lf 630813) (lf 630813)) (lf 8781505959783715651750) (lf 7315529805) (lf 68726792478765)) (node (node (lf 101165137297544) (lf 1523770) (lf 101165137297544) (lf 101165137297544)) (lf 66524279119913) (lf 6107586579) (lf 2039929)) (node (node (lf 123708011454621) (lf 136355146301546) (lf 123708011454621) (lf 123708011454621)) (lf 35738356244535) (lf 68725718556749) (lf 3244301)) (node (lf 128104447402149) (lf 117111747289283) (lf 13060772241828601151522) (lf 3440961))) (node (node (node (lf 1543675923) (lf 3539327) (lf 1543675923) (lf 1543675923)) (lf 132504104607917) (lf 5436465227) (lf 7584211023)) (node (node (lf 6241361947) (lf 138551351017536) (lf 6241361947) (lf 6241361947)) (lf 136901614280873) (lf 6376054807) (lf 2072701)) (node (lf 29139809902627) (lf 105015911309487) (lf 139103053717661) (lf 3162395)) (node (lf 96218878664867) (lf 127007083520195) (lf 1071984270166769830) (lf 3342673))) (node (node (node (lf 99516339626131) (lf 100067638165556) (lf 99516339626131) (lf 99516339626131)) (lf 11363464596172608667668) (lf 14966972615) (lf 1080995317913796814)) (node (node (lf 8117414157133615939732) (lf 128657088397396) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723839311931) (lf 6510256201) (lf 141304224751857)) (node (lf 56628540153895) (lf 106115691389089) (lf 123710025195727) (lf 3326247)) (node (lf 7315365933) (lf 114912455614601) (lf 136905372803303) (lf 3514795))) (node (node (node (lf 14429708439) (lf 116560447045686) (lf 14429708439) (lf 14429708439)) (lf 101717107859607) (lf 132506252353743) (lf 141303419347177)) (node (node (lf 10671579287) (lf 1835104) (lf 10671579287) (lf 10671579287)) (lf 139101174472891) (lf 14967087323) (lf 3195139)) (node (lf 1035923583082487970) (lf 9445602264933327044768) (lf 12986944728738600452128) (lf 3359031)) (node (lf 3154468903) (lf 12175328513094859710530) (lf 61030211084363) (lf 3375473))))) (node (node (node (node (node (lf 548883) (lf 3359091) (lf 548883) (lf 548883)) (lf 7449600047) (lf 129206509461699) (lf 61030076801067)) (node (node (lf 963870386419851410) (lf 126456051843126) (lf 963870386419851410) (lf 963870386419851410)) (lf 855785096552431766) (lf 1008921229322191048) (lf 132506789224625)) (node (node (lf 14966841503) (lf 138553498501216) (lf 14966841503) (lf 14966841503)) (lf 139101174472885) (lf 1810525) (lf 3350935)) (node (lf 57727112241189) (lf 5570617411) (lf 141302345474209) (lf 3359035))) (node (node (node (lf 1679533) (lf 3416479) (lf 1679533) (lf 1679533)) (lf 62126769446957) (lf 13758980293) (lf 132507057873069)) (node (node (lf 50031738707987) (lf 138550948364346) (lf 50031738707987) (lf 50031738707987)) (lf 136901614297269) (lf 12544200348022960848916) (lf 140754200363192)) (node (lf 6644080675) (lf 4228341815) (lf 139103322218715) (lf 3211535)) (node (lf 128104447385737) (lf 116561924391109) (lf 13208364209916567371846) (lf 3227973))) (node (node (node (lf 5570256915) (lf 109962437656616) (lf 5570256915) (lf 5570256915)) (lf 3691421747) (lf 7449731147) (lf 7449960495)) (node (node (lf 6241361941) (lf 1638472) (lf 6241361941) (lf 6241361941)) (lf 16711622825) (lf 14899929286) (lf 17249050861)) (node (lf 99517413499043) (lf 860289795624386718) (lf 6510338139) (lf 3211553)) (node (lf 1053944579064430763) (lf 127008023044291) (lf 66528037642343) (lf 3408215))) (node (node (node (lf 117110136348821) (lf 117659824472116) (lf 117110136348821) (lf 117110136348821)) (lf 846777897163456660) (lf 53331750412365) (lf 62129856946281)) (node (node (lf 6375612447) (lf 123159664394326) (lf 6375612447) (lf 6375612447)) (lf 68723570860061) (lf 1549304248285167688) (lf 141304224555201)) (node (lf 96218610196643) (lf 106115557171361) (lf 122610245099679) (lf 3244331)) (node (lf 12685025453) (lf 936859236700815496) (lf 128108608430249) (lf 3457383)))) (node (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (lf 16040468655) (lf 1053962173398221003) (lf 13355938164705535279146)) (node (node (lf 10805764233) (lf 138550679928886) (lf 10805764233) (lf 10805764233)) (lf 31339772813353) (lf 6107603027) (lf 9445818464107209818288)) (node (node (lf 1297089471455674396) (lf 2031736) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 139100905971869) (lf 68725718605901) (lf 3547567)) (node (lf 57728185999397) (lf 13624713411) (lf 9445746397716005126304) (lf 3277117))) (node (node (node (lf 647215) (lf 3539325) (lf 647215) (lf 647215)) (lf 106114751783085) (lf 14832771277) (lf 1135039063399415980)) (node (node (lf 102815008776339) (lf 119859653066816) (lf 102815008776339) (lf 102815008776339)) (lf 12416639145) (lf 14765695124) (lf 2072811)) (node (lf 6644129827) (lf 4228309023) (lf 121510733455517) (lf 3326223)) (node (lf 8560118005452542083208) (lf 56630687883331) (lf 13208364209366475784230) (lf 3227975))) (node (node (node (lf 84672462880915) (lf 123156577386536) (lf 84672462880915) (lf 84672462880915)) (lf 3959873587) (lf 14027448523) (lf 132507192090855)) (node (node (lf 12684861595) (lf 136352864600136) (lf 12684861595) (lf 12684861595)) (lf 11584834534455804051498) (lf 122060220711062) (lf 1153060608667254972)) (node (lf 98967590576290) (lf 11806208975238779568160) (lf 6376087639) (lf 3195173)) (node (lf 3020251173) (lf 1035945575865442498) (lf 66527500754985) (lf 3359067))) (node (node (node (lf 47832447049751) (lf 126455917625396) (lf 47832447049751) (lf 47832447049751)) (lf 11437260579666835947558) (lf 62128917192777) (lf 13577312605488510992464)) (node (node (lf 4228112407) (lf 131955757547606) (lf 4228112407) (lf 4228112407)) (lf 68723839311901) (lf 51133398278219) (lf 141303419248833)) (node (lf 127005338443943) (lf 141300197728417) (lf 1008928926440472734) (lf 3309873)) (node (lf 15906349229) (lf 1663051) (lf 136904835670185) (lf 3441003)))) (node (node (node (node (lf 13490266249) (lf 3449251) (lf 13490266249) (lf 13490266249)) (lf 12819226791) (lf 6241755211) (lf 68727060930667)) (node (node (lf 12416360585) (lf 117660227125306) (lf 12416360585) (lf 12416360585)) (lf 66524279136297) (lf 5839151171) (lf 811059)) (node (node (lf 123708011454623) (lf 136354877866086) (lf 123708011454623) (lf 123708011454623)) (lf 9298023808194401632412) (lf 53332555767837) (lf 3293449)) (node (lf 89464347826477860678582280) (lf 1459212463588810818) (lf 6913024067) (lf 3350935))) (node (node (node (lf 1695919) (lf 3441023) (lf 1695919) (lf 1695919)) (lf 132504104607919) (lf 15906611405) (lf 62129856929895)) (node (node (lf 2214830107) (lf 128655746220096) (lf 2214830107) (lf 2214830107)) (lf 12953526453) (lf 1761367) (lf 1925307)) (node (lf 11476983971) (lf 106115691405471) (lf 139103322218701) (lf 3277077)) (node (lf 58827831861283) (lf 12027736550504451858498) (lf 131407143297191) (lf 3457357))) (node (node (node (lf 1243039678521843730) (lf 131952670539816) (lf 1243039678521843730) (lf 1243039678521843730)) (lf 11363464596172608782372) (lf 13893198023) (lf 132507192058031)) (node (node (lf 12684861589) (lf 123159530176596) (lf 12684861589) (lf 12684861589)) (lf 855787295844155546) (lf 6510272585) (lf 25636356158)) (node (lf 56627600613411) (lf 106115691421873) (lf 6376054815) (lf 3211559)) (node (lf 4094042157) (lf 114912455614661) (lf 62129453998121) (lf 3318163))) (node (node (node (lf 12282159251) (lf 102266795671606) (lf 12282159251) (lf 12282159251)) (lf 11437260579116744491030) (lf 132505178595533) (lf 132507192107217)) (node (node (lf 10805829783) (lf 1785946) (lf 10805829783) (lf 10805829783)) (lf 106115557187765) (lf 12765570287955625000986) (lf 1157563658807279808)) (node (lf 127005875298467) (lf 9445602264933595545776) (lf 6510338129) (lf 3424565)) (node (lf 3288719399) (lf 58829979639883) (lf 1117020816129196200) (lf 3162479)))) (node (node (node (node (lf 630829) (lf 3187075) (lf 630829) (lf 630829)) (lf 1450033) (lf 7315497029) (lf 68727060930637)) (node (node (lf 101165808402568) (lf 126456320278586) (lf 101165808402568) (lf 101165808402568)) (lf 66524816023593) (lf 102157552558725185994768402) (lf 8121032761)) (node (node (lf 15101075617) (lf 138554169589866) (lf 15101075617) (lf 15101075617)) (lf 4362592315) (lf 68725718556701) (lf 3260685)) (node (lf 101716705222823) (lf 117111747322053) (lf 1892455) (lf 3522881))) (node (node (node (lf 1812111379) (lf 98967321215016) (lf 1812111379) (lf 1812111379)) (lf 132504104607913) (lf 6376005711) (lf 7584210991)) (node (node (lf 2214830101) (lf 116561655005256) (lf 2214830101) (lf 2214830101)) (lf 16711622837) (lf 52232641470535) (lf 68726792364093)) (node (lf 29140078370853) (lf 105015911309471) (lf 8265136760400524181660) (lf 3195163)) (node (lf 102816082665643) (lf 118211393167559) (lf 127558852591782) (lf 3227987))) (node (node (node (lf 117110136283283) (lf 102266661453876) (lf 117110136283283) (lf 117110136283283)) (lf 103366442524836) (lf 16040714439) (lf 1080995317913796782)) (node (node (lf 1302559) (lf 131955623329876) (lf 1302559) (lf 1302559)) (lf 33539064504365) (lf 8120967253) (lf 141304224751841)) (node (lf 56628540137507) (lf 141300197744825) (lf 123710025195679) (lf 3424553)) (node (lf 11879686315) (lf 128106595147913) (lf 132506789404873) (lf 3309923))) (node (node (node (lf 14429905047) (lf 117659958689846) (lf 14429905047) (lf 14429905047)) (lf 105015642742935) (lf 123709085556937) (lf 132507057856721)) (node (node (lf 12819095707) (lf 126458870415456) (lf 12819095707) (lf 12819095707)) (lf 103916399665325) (lf 14832853147) (lf 3219847)) (node (lf 1035927981128999074) (lf 9445602263833815416992) (lf 141302345490653) (lf 3408183)) (node (lf 4228243499) (lf 113813212455107) (lf 61030211084331) (lf 3408241))))) (node (node (node (node (node (lf 548899) (lf 3391859) (lf 548899) (lf 548899)) (lf 11879702699) (lf 129207314768067) (lf 58830516477995)) (node (node (lf 10805764245) (lf 128655075131446) (lf 10805764245) (lf 10805764245)) (lf 104465886920854) (lf 1080978823360118984) (lf 9445818464107210014928)) (node (node (lf 8191210140627843104918) (lf 1884262) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139101174472877) (lf 68725987057755) (lf 3416479)) (node (lf 31339370061863) (lf 5570650179) (lf 1153045214564942032) (lf 3391803))) (node (node (node (lf 13691617436) (lf 3441021) (lf 13691617436) (lf 13691617436)) (lf 62126769446953) (lf 14832738507) (lf 139104396091597)) (node (node (lf 10404224882845128286226) (lf 109964048269376) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115288719529) (lf 121510330671253) (lf 17181909176)) (node (lf 2886000675) (lf 4228341807) (lf 123709890977949) (lf 3244303)) (node (lf 6789194545579406164104) (lf 1630279) (lf 13208364209916567371814) (lf 3342661))) (node (node (node (lf 10134659219) (lf 116559507521576) (lf 10134659219) (lf 10134659219)) (lf 3959857203) (lf 6375989319) (lf 7449927759)) (node (node (lf 6241624093) (lf 126457259802696) (lf 6241624093) (lf 6241624093)) (lf 9150449853405433594024) (lf 14899929238) (lf 17249050845)) (node (lf 99517413531813) (lf 1581121) (lf 6510338135) (lf 3277089)) (node (lf 1053944578930204834) (lf 127008023109831) (lf 62129454243913) (lf 3424599))) (node (node (node (lf 954862087519248530) (lf 119858847760436) (lf 954862087519248530) (lf 954862087519248530)) (lf 1499191) (lf 62128917192783) (lf 62129856946257)) (node (node (lf 2080595991) (lf 1753174) (lf 2080595991) (lf 2080595991)) (lf 35738221977645) (lf 1794139) (lf 141303956250849)) (node (lf 100616656707747) (lf 141300197728441) (lf 1008928926708973774) (lf 3260715)) (node (lf 15906250925) (lf 1044945627757707400) (lf 136905372803273) (lf 3539303)))) (node (node (node (node (lf 1597603) (lf 3375481) (lf 1597603) (lf 1597603)) (lf 11745452199) (lf 1053962173263995074) (lf 13355938164155175485482)) (node (node (lf 12416458903) (lf 105565599039546) (lf 12416458903) (lf 12416458903)) (lf 66524279136309) (lf 5704933443) (lf 9445818464106941382832)) (node (node (lf 106113677910173) (lf 2064508) (lf 106113677910173) (lf 106113677910173)) (lf 7084401006900703232156) (lf 68725718605853) (lf 3383707)) (node (lf 89462576903014139050622984) (lf 13624729795) (lf 1153045214564843680) (lf 3162431))) (node (node (node (lf 148439304618014) (lf 3359103) (lf 148439304618014) (lf 148439304618014)) (lf 132503030849709) (lf 15906513101) (lf 1080994218401956012)) (node (node (lf 120407194820755) (lf 123158187999296) (lf 120407194820755) (lf 120407194820755)) (lf 136901614297257) (lf 14295793812) (lf 2072795)) (node (lf 87650737709102135901454371) (lf 96111964126363120197550110) (lf 123709890928845) (lf 3178773)) (node (lf 8560118009301034123400) (lf 56630687948871) (lf 131407277777095) (lf 3342663))) (node (node (node (lf 1220629) (lf 1376296) (lf 1220629) (lf 1220629)) (lf 3691405347) (lf 14027448519) (lf 132507192090831)) (node (node (lf 10805813397) (lf 138551887888456) (lf 10805813397) (lf 10805813397)) (lf 11584834534455804051482) (lf 6510272597) (lf 7449862207)) (node (lf 98967590600869) (lf 11806208975238511067168) (lf 6376087631) (lf 3227941)) (node (lf 4094009387) (lf 1646665) (lf 57731273269289) (lf 3391835))) (node (node (node (lf 1252030385236402194) (lf 128654940913716) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 11437260579666835947542) (lf 12396644407632502292552) (lf 13577312605488510992432)) (node (node (lf 6375596055) (lf 136353804124246) (lf 6375596055) (lf 6375596055)) (lf 68723570810925) (lf 51133398278171) (lf 1157563659344281824)) (node (lf 127005875314855) (lf 141300197695649) (lf 1004422578034032798) (lf 3326257)) (node (lf 8707709976289488486564) (lf 50032947060803) (lf 1117024664621465800) (lf 3457387)))) (node (node (node (node (lf 13423149193) (lf 3473785) (lf 13423149193) (lf 13423149193)) (lf 16040452263) (lf 7315497035) (lf 62129722712141)) (node (node (lf 87970997764232) (lf 119859250413626) (lf 87970997764232) (lf 87970997764232)) (lf 35737953542185) (lf 5839151123) (lf 679987)) (node (node (lf 12953329821) (lf 138553901154406) (lf 12953329821) (lf 12953329821)) (lf 9298010295745849426076) (lf 68725987057741) (lf 3178765)) (node (lf 97318121824421) (lf 112713432342723) (lf 6913024035) (lf 3375425))) (node (node (node (lf 13825851550) (lf 3473791) (lf 13825851550) (lf 13825851550)) (lf 106114751766697) (lf 8707854109071898132676) (lf 7584211051)) (node (node (lf 1946378261) (lf 131954281152576) (lf 1946378261) (lf 1946378261)) (lf 136902151184565) (lf 5839151175) (lf 1794235)) (node (lf 93469629776035) (lf 106115691372719) (lf 139103322218653) (lf 3227927)) (node (lf 10994520702001000833058) (lf 113812943986883) (lf 130857454854342) (lf 3490127))) (node (node (node (lf 12147925139) (lf 136350717116456) (lf 12147925139) (lf 12147925139)) (lf 11363464596172608782356) (lf 14966972619) (lf 131407411994831)) (node (node (lf 14832345237) (lf 1736788) (lf 14832345237) (lf 14832345237)) (lf 1548349) (lf 8120967255) (lf 210014103650366)) (node (lf 30239724216359) (lf 106115691421857) (lf 105784551419033653416149022) (lf 3227943)) (node (lf 7315267629) (lf 128106595147973) (lf 66527500509225) (lf 3342687))) (node (node (node (lf 14429642899) (lf 105565330604086) (lf 14429642899) (lf 14429642899)) (lf 105015777091751) (lf 123709085573321) (lf 132507192107185)) (node (node (lf 12819112095) (lf 136354072559706) (lf 12819112095) (lf 12819112095)) (lf 106115557187757) (lf 12765570287955624935450) (lf 3162371)) (node (lf 127005875364007) (lf 9445602264933595545760) (lf 6510338081) (lf 3473717)) (node (lf 4228259887) (lf 58829979607107) (lf 1117024664621220008) (lf 3285391)))) (node (node (node (node (lf 147339658756124) (lf 3219847) (lf 147339658756124) (lf 147339658756124)) (lf 35737416622121) (lf 7315628109) (lf 68727060930605)) (node (node (lf 101165808386184) (lf 128655343566906) (lf 101165808386184) (lf 101165808386184)) (lf 106115288719541) (lf 1744981) (lf 206716307046456)) (node (node (lf 1008911880453079196) (lf 136355548954736) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 4362592311) (lf 105180088500219139439820828) (lf 3293453)) (node (lf 128105521160359) (lf 112163609419970) (lf 61029942616103) (lf 3547567))) (node (node (node (lf 5570207763) (lf 100066832859176) (lf 5570207763) (lf 5570207763)) (lf 864788446912544936) (lf 7449747535) (lf 7449960551)) (node (node (lf 4093911069) (lf 117661166649416) (lf 4093911069) (lf 4093911069)) (lf 12953526441) (lf 52232641470487) (lf 208915598770268)) (node (lf 1315075283132653602) (lf 864796144299327662) (lf 9298167940976811278492) (lf 3244315)) (node (lf 102815948431523) (lf 127007486189767) (lf 1071984270166769830) (lf 3277139))) (node (node (node (lf 12147990677) (lf 105565196386356) (lf 12147990677) (lf 12147990677)) (lf 103366442524820) (lf 16040845519) (lf 1080995317913600174)) (node (node (lf 2214846491) (lf 136353669906516) (lf 2214846491) (lf 2214846491)) (lf 33539064504349) (lf 8120868937) (lf 141304224751809)) (node (lf 10846928735012546469922) (lf 106115691323553) (lf 123710025162959) (lf 3457321)) (node (lf 11611234469) (lf 128107132035269) (lf 132506789404841) (lf 3342691))) (node (node (node (lf 118208171532435) (lf 119858981978166) (lf 118208171532435) (lf 118208171532435)) (lf 104465954168998) (lf 132505178579145) (lf 132507057856689)) (node (node (lf 14966579355) (lf 128657893703776) (lf 14966579355) (lf 14966579355)) (lf 103916399665309) (lf 14967070923) (lf 3227907)) (node (lf 1035927981531652258) (lf 5033730115) (lf 123710025113761) (lf 3424567)) (node (lf 7449468971) (lf 120410416455883) (lf 59930565173323) (lf 3441009))))) (node (node (node (node (node (lf 141841429446674) (lf 3424627) (lf 141841429446674) (lf 141841429446674)) (lf 11879702695) (lf 981897982156300482) (lf 13355938164705535475786)) (node (node (lf 10134659209) (lf 131953610063926) (lf 10134659209) (lf 10134659209)) (lf 1515577) (lf 1080987069898653896) (lf 9445818464107210014896)) (node (node (lf 1318945) (lf 1917034) (lf 1318945) (lf 1318945)) (lf 139101174472861) (lf 53332555816989) (lf 3449251)) (node (lf 31339370061861) (lf 6644392003) (lf 1013431976714698912) (lf 3440955))) (node (node (node (lf 385055) (lf 3473789) (lf 385055) (lf 385055)) (lf 11215908654132681343016) (lf 15906480331) (lf 139104396091565)) (node (node (lf 10404368998033204142098) (lf 116561118134336) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12953526455) (lf 14765695172) (lf 16712007864)) (node (lf 3422871587) (lf 4228341791) (lf 121510733455565) (lf 3260687)) (node (lf 8560118009301034123428) (lf 56630151028807) (lf 13208337187768711561254) (lf 3162439))) (node (node (node (lf 10403094675) (lf 117659019165736) (lf 10403094675) (lf 10403094675)) (lf 3557187619) (lf 7449862223) (lf 7449927727)) (node (node (lf 10805813403) (lf 128656283091016) (lf 10805813403) (lf 10805813403)) (lf 1531963) (lf 14430027926) (lf 16980353213)) (node (lf 94569275629730) (lf 35738222010417) (lf 6510338127) (lf 3457315)) (node (lf 1053944579064422562) (lf 963883583378350274) (lf 62129454243881) (lf 3178841))) (node (node (node (lf 1237015) (lf 123157382692916) (lf 1237015) (lf 1237015)) (lf 34638441930791) (lf 62127843418185) (lf 62129856946225)) (node (node (lf 4228112411) (lf 126458199326806) (lf 4228112411) (lf 4228112411)) (lf 68723839311925) (lf 52233044189259) (lf 141303956250817)) (node (lf 127004935774371) (lf 106115557105825) (lf 1008928926708973726) (lf 3309867)) (node (lf 12684992677) (lf 1044949476249747592) (lf 136905372803241) (lf 3211625)))) (node (node (node (node (lf 13020446866) (lf 3408249) (lf 13020446866) (lf 13020446866)) (lf 12819226795) (lf 1679437) (lf 1071986469458493610)) (node (node (lf 10805747849) (lf 109963645616186) (lf 10805747849) (lf 10805747849)) (lf 35737953558569) (lf 5704933395) (lf 9445818463007429755056)) (node (node (lf 12953329823) (lf 128658296356966) (lf 12953329823) (lf 12953329823)) (lf 9298023808194401697964) (lf 53332555767885) (lf 3178761)) (node (lf 89464347826477860678582308) (lf 111063963566275) (lf 1153045214430625952) (lf 3211583))) (node (node (node (lf 1433759) (lf 3383707) (lf 1433759) (lf 1433759)) (lf 106114751783081) (lf 14832738501) (lf 1135037413930401964)) (node (node (lf 837756402579759250) (lf 1572928) (lf 837756402579759250) (lf 837756402579759250)) (lf 16711622839) (lf 120960574849172) (lf 2072763)) (node (lf 11208532131) (lf 106115691405495) (lf 139103322218709) (lf 3195157)) (node (lf 8560118009301034107016) (lf 12027664488512367419458) (lf 131407277777063) (lf 3162443))) (node (node (node (lf 46732801122323) (lf 126455112319016) (lf 46732801122323) (lf 46732801122323)) (lf 3691405331) (lf 14966989007) (lf 132507192090799)) (node (node (lf 12684894365) (lf 117661971955796) (lf 12684894365) (lf 12684894365)) (lf 11584825526706189451290) (lf 5839167561) (lf 25636487262)) (node (lf 1368103) (lf 11806208974138999439392) (lf 6376087583) (lf 3309861)) (node (lf 7315234859) (lf 5436416071) (lf 66528037642313) (lf 3277149))) (node (node (node (lf 1252047977422446610) (lf 131953475846196) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 11437233557518980268054) (lf 12396716465226540220488) (lf 13577312605488510795824)) (node (node (lf 6375858207) (lf 138552827412566) (lf 6375858207) (lf 6375858207)) (lf 68723570810909) (lf 52232909905995) (lf 1157563659344281792)) (node (lf 100617059360931) (lf 141300197630113) (lf 1843297) (lf 3375413)) (node (lf 1433647) (lf 58829040083011) (lf 1117024664621465768) (lf 3178861)))) (node (node (node (node (lf 368669) (lf 3506553) (lf 368669) (lf 368669)) (lf 16040583343) (lf 6241787981) (lf 68726792478797)) (node (node (lf 101165808402580) (lf 123157785346106) (lf 101165808402580) (lf 101165808402580)) (lf 66524816023605) (lf 6107586627) (lf 203416228479026)) (node (node (lf 15100813469) (lf 131957099724906) (lf 15100813469) (lf 15100813469)) (lf 1564735) (lf 68725987057693) (lf 3195149)) (node (lf 101716168335525) (lf 117111478853827) (lf 7181459523) (lf 3408193))) (node (node (node (lf 1204243) (lf 3506559) (lf 1204243) (lf 1204243)) (lf 132503030833321) (lf 1695823) (lf 7584211047)) (node (node (lf 4093878299) (lf 136352327729216) (lf 4093878299) (lf 4093878299)) (lf 12416622761) (lf 6376054855) (lf 138554170359994)) (node (lf 1351717) (lf 106115691372703) (lf 139103053717709) (lf 3277079)) (node (lf 10994736874783114616866) (lf 118210990497987) (lf 130857454854310) (lf 3178833))) (node (node (node (lf 14295408787) (lf 138549740404776) (lf 14295408787) (lf 14295408787)) (lf 11363464594523139899412) (lf 16040714443) (lf 131407411994799)) (node (node (lf 14832607389) (lf 126458065109076) (lf 14832607389) (lf 14832607389)) (lf 35738222026805) (lf 8120885321) (lf 210014103650366)) (node (lf 56628003282983) (lf 141300197744829) (lf 123710025195735) (lf 3309863)) (node (lf 7315234853) (lf 128107132035271) (lf 13282160193960348811304) (lf 3490145))) (node (node (node (lf 12282224791) (lf 109963377180726) (lf 12282224791) (lf 12282224791)) (lf 105015777091735) (lf 132505178595529) (lf 141303419363561)) (node (node (lf 14966595743) (lf 138553095848026) (lf 14966595743) (lf 14966595743)) (lf 106115557187741) (lf 12765561280206010400794) (lf 3187075)) (node (lf 819750800968704162) (lf 9445602264933595480224) (lf 6510321745) (lf 3522869)) (node (lf 7449485359) (lf 12175256455500821782594) (lf 1925227) (lf 3309935)))) (node (node (node (node (lf 1417373) (lf 3375485) (lf 1417373) (lf 1417373)) (lf 35737416605737) (lf 100344827939109294114947140) (lf 13429734148749316948012)) (node (node (lf 50031738724379) (lf 131953878499386) (lf 50031738724379) (lf 50031738724379)) (lf 101717107974313) (lf 5704933397) (lf 141303956185273)) (node (node (lf 2617548835) (lf 138554572243056) (lf 2617548835) (lf 2617548835)) (lf 4362592303) (lf 123709890978005) (lf 3326221)) (node (lf 128104447402121) (lf 116561655931074) (lf 61029808365607) (lf 3178821))) (node (node (node (lf 1812127763) (lf 102265856147496) (lf 1812127763) (lf 1812127763)) (lf 1080961229026328744) (lf 5302214727) (lf 61030076833839)) (node (node (lf 6241394717) (lf 119860189937736) (lf 6241394717) (lf 6241394717)) (lf 136902151184553) (lf 12617996332616565440534) (lf 208915598770236)) (node (lf 95119098552483) (lf 864796144299327646) (lf 9298167940976408625308) (lf 3277083)) (node (lf 837765199746654370) (lf 127008023060679) (lf 130857387475110) (lf 3391829))) (node (node (node (lf 14295474325) (lf 109963242962996) (lf 14295474325) (lf 14295474325)) (lf 101167217803412) (lf 8781650092566125297862) (lf 1076488969238724782)) (node (node (lf 2214846487) (lf 138552693194836) (lf 2214846487) (lf 2214846487)) (lf 68723570860085) (lf 8120967241) (lf 141304224686305)) (node (lf 10847144907794660253730) (lf 141300197744817) (lf 123710025162911) (lf 3162411)) (node (lf 12684992683) (lf 128106595131529) (lf 136904835915977) (lf 3408231))) (node (node (node (lf 118209782145171) (lf 123157516910646) (lf 118209782145171) (lf 118209782145171)) (lf 104465954168982) (lf 132506252353741) (lf 141303419314385)) (node (node (lf 12819095703) (lf 131956428636256) (lf 12819095703) (lf 12819095703)) (lf 106115557138605) (lf 14967070875) (lf 3260675)) (node (lf 1384489) (lf 6644342851) (lf 141302345490593) (lf 3473719)) (node (lf 4228243495) (lf 129206509478091) (lf 59930565173291) (lf 3457393))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x237447684cd1201 0x136c26888e291bb 0x233c26a88d29247 0x237646e89239246) (w 0x2394492c4d511f1 0x24142e18908924f 0x2172495c90b1253 0x21ea496c28d0522)) (q (w 0x2302497c87709ae 0x22f2498c4d509ae 0x24c649888e309be 0x24ce46b85c311b5) (w 0x24d643a829b1079 0x12b249bc29710e9 0x50412f493980c2 0x24f62e1869c9277))) (q (q (w 0x26a49fc07b098d 0x1c1c41249418556 0xb24a2c6bd1287 0x207439149478e46) (w 0x2526003802d0df2 0x1afa4a5c3bf0985 0xc8c368494d85ce 0x1c8440d87b6929f)) (q (w 0x254e417877892a3 0x7437a881b0e29 0x1bd40034955800e 0x255e31985a48deb) (w 0x1bee00e86fb0e2d 0x20043f149598e46 0x16944adc77f0fc7 0x208c407495d84d6)))) (q (q (q (w 0x258610b803492bf 0x25824b1c6510069 0xbfc012496188b6 0x91416f825292cb) (w 0x1d963fa876492cf 0x1dc24b4c2a30501 0x202c3d5495f92be 0x25ae37386a28f57)) (q (w 0x204c419496d856a 0x25c61df84c692df 0x1e0a4b9c2a90d49 0x25d616587838e1a) (w 0x1d524bbc2a90d45 0xe9c2d147559016 0x25e628286c0874f 0x25ee40888130ff9))) (q (q (w 0x20344bec82f1059 0x1a9a4c0c6d112ff 0x208c3df49838572 0x261636e86a48f7f) (w 0x1dda4c3c3050049 0x8ec1bd47778e16 0x262e2b184ca9313 0x13124c6c29d04fd)) (q (w 0x150c369498f8a82 0x1c1638287de9323 0x20824c9c6e90d41 0x1b0440788219046) (w 0x265e1e184ca932b 0x1a8a0e0c1310381 0x129a4ccc5e1057e 0x1c243ae499b8732))))) (q (q (q (q (w 0x1d7616c86c08e13 0x16924cec2a304fd 0xde24cfc8150fc6 0x18e436749a18476) (w 0xfee1fd838e9347 0x1c8c39dc81d0e75 0x1b424d2c02d014e 0x260a4d3c6d3088e)) (q (w 0x204c3cc49a98bd6 0x206c39c49ab9022 0x1c1e38388108e73 0x1de63bc882f0f29) (w 0x16aa4d6c39b094d 0x179435045ab8c7a 0x25be4b786d0935f 0x26c649e86371301))) (q (q (w 0x13124d9c6270049 0x208c3b849b58aae 0x26de15a86a48ee3 0x1e5a21ec43d0d9d) (w 0xa8c35249b98ee2 0x153432086d69377 0x26f62ec86a08daf 0x16d24dfc2130069)) (q (w 0x151436949c1877e 0x27160b685b69387 0x1dca4e3c32f04fd 0x18944d949439286) (w 0x27264a186c09367 0x272e08182130681 0x1b3a3adc8130eb5 0xa8c35349cd8c8a)))) (q (q (q (w 0x27461c483c8939f 0x1caa4e9c2df0599 0x1f54381c02d0e06 0x1f56179825a8e57) (w 0x10f24eac2b11311 0xea42d1443d8876 0x1c9c3fa879093af 0x1f123c8c02d065a)) (q (w 0xc7436947c59026 0x207a4edc54513b3 0x277e35e89dd92fa 0x1b424f0c2bb0d49) (w 0x15fc04d49e3863a 0x279e0a785be93cb 0x13224f4c6510b69 0x27b62ae89eb8776))) (q (q (w 0x5044f7c1630355 0x1a3c105868493e3 0x258e329896293e7 0x9724fac3bd0b69) (w 0x46c04d49f78606 0x3fc1bb49f9857a 0x10bc1d049fb81e6 0x27fe040803493fb)) (q (w 0x9f24f4c3c513d1 0x5c42db4a01854a 0xc1c4c34a038ca6 0x28160b681ac930f) (w 0x207c386882d129d 0x7c187470d8d82 0x108c1d0430f8622 0x206c3d743118716)))))) (q (q (q (q (q (w 0x1ca43e987f68f5f 0x1b023fbc02d0c92 0xb541bb4a0785ce 0x1bdc37a4a09862e) (w 0x1bde4a288108deb 0x94a408c7150039 0x251614b824505ae 0x278a505c14f0b49)) (q (w 0x90c13649e38c7a 0x25664ac802c941b 0x1df237cc81d0df1 0xc744b7c26b12de) (w 0x284624986f4941f 0x1692509c29d06f5 0x11ac3354a158c7a 0x2866125826c942f))) (q (q (w 0x168a50dc5450d9d 0x1c2c3cd4a1d8c7a 0x20e43cdc34b0e17 0x28860b985ba943f) (w 0x1c52511c1730b7d 0xfde00e83f70f5e 0x1b3a38ac3170da5 0x18c434447af8c6a)) (q (w 0x289e112866c944b 0x26a514c07b0135 0x1f82515c07b054e 0x28b641987e19026) (w 0x20cc3bec8130ef9 0x16943828804945f 0x1692382c1590d2e 0x1841624a3182b2)))) (q (q (q (w 0x18cc2c885a2858b 0x28d61df85ee9467 0x1a7251bc2af0135 0x277436746f78dee) (w 0x1b0251dc6bd1473 0x18404e4a3d93ba 0x20b441787f8947f 0x1b02520c66b105b)) (q (w 0x184c35e4a4385be 0x1f5e3ec87d6948b 0x1b42392c7250059 0x20043ff4a478636) (w 0x29264bf869c8fff 0x1b3a525c1670b6d 0x29243694a4d945a 0x293e4bf86ce9493))) (q (q (w 0x1e02528c7e30b45 0x1b9c4db47818f3a 0x295637389bc94a7 0x1f02528ca511069) (w 0x140c3ae47c19026 0x274022808294af 0x9141294a598136 0x1c9c3fa873694b7)) (q (w 0x1fca036c02d00da 0xe2c20447f39036 0x1c8640d872094bb 0x297e122824310e5) (w 0x2572530c1e30619 0x1a5a4aec1590b22 0xc641354805900a 0x120a531c28f0496))))) (q (q (q (q (w 0xb644594a65885a 0x1dc13f4a67913a 0x184c3354a69866e 0x29ae23586330b8a) (w 0xc32536c1030681 0x92537c0210046 0x92299c5330a6a 0x94a29cc5390a6e)) (q (w 0x29443684a7192be 0x253a539c69314a3 0x154c3694a759482 0xcf253cc32b14ef) (w 0x131219ec33f005e 0xa1219fc0ff0206 0xc6c43a4a7b82e6 0x29fe4a786d114fb))) (q (q (w 0x2a0612583230599 0x1e9a541c16d04f9 0x8c31547a79036 0x20843fd46298c52) (w 0x1a32315c66d0d7e 0x2342542c6eb0902 0x100c1c74a878922 0x2a260a781a48807)) (q (w 0xb2545c12f0295 0x1b3a4a8c46f12a2 0x11ec2c34a8d8c7a 0x2a4607b8034951f) (w 0x26a549c5050d79 0x20b43364a958026 0x2a66098814a952f 0x1e82544c1371511)))) (q (q (q (w 0x202c3d147a1903a 0x1be637c80068f47 0x291254dc1670295 0x290450d4a9d93ba) (w 0x14144684a4188d6 0x2a8630986be953f 0x1a72055c0ab001d 0x1f4c38e4aa38e0e)) (q (w 0x30c12a471d803a 0xcac2a486d2954b 0x80c100826a954f 0xbb428a801c9553) (w 0x2aae35f86bd05de 0x145c556c2ef0d81 0x1c86390802c955f 0x188e31086230049))) (q (q (w 0x1936327864d0069 0x2aac30c86170039 0xb4391881d0e2e 0x1fa238bcaaf0c82) (w 0x152c46847239046 0x1dce40987728fd3 0x4c04e4aab84a6 0x1fb640087ec9563)) (q (w 0x1a3a559c01307cd 0xdea55ac68708a2 0x7a45454ab7822a 0x16fa545c1af035a) (w 0x4bc0be4ab9878a 0x2af60098a589577 0x297255fc1db0481 0x77454c4a5d8846))))))) (q (q (q (q (q (q (w 0x29a61538a689533 0x16aa560c2c31529 0x1bf400345ab8b22 0x1bfe37f80068dfb) (w 0x72003c701000d 0x1c6400e47018e36 0x7638f801c8e33 0xb238dc7270059)) (q (w 0x1d1c096402d8e52 0x107e3d9841e825b 0x126a224c7b50891 0x1ef424d471f8f76) (w 0x1c9e3ed85988937 0x1a5a2ccc7dd0b31 0x200c34b47299012 0x1a5e40386968e8f))) (q (q (w 0x107a096c8010259 0x1f64224441f9002 0x1e263ce87888893 0x1d1a3cec82f0f95) (w 0x208c3c24747905e 0x1ece41187cc8f0b 0x1a5a3dac8231009 0x206c3a846979026)) (q (w 0x1d7e40d875e8ea3 0x1cba3c6c81b0f19 0x20743a5472f903a 0x1d8640e87608e97) (w 0x1c423d8c81d0f61 0x202c39847119016 0x1cd640587348e63 0x1bf23a6c80b0e99)))) (q (q (q (w 0x202c38f46fd9016 0x1bfe3fa86fe8e3f 0x1c6a380c7f50e01 0x1f4c389471b8fea) (w 0x1e3e980068e27 0x1d62016c7d30059 0x1e4c3b647598f26 0x763c9801c8edb)) (q (w 0x22523c9c205157d 0xd223ddc8970a0a 0xa3c0ac826b0ef2 0xd223dec24b0632) (w 0x1a9a3e5c319051e 0x1eec35e47cd8bbe 0x9740f381468f77 0x1f6602d87d384be))) (q (q (w 0x1a723edc2af1101 0x8405747dd8ba2 0x218c26a88708feb 0x290c434480190ce) (w 0x1f6600487d89007 0xb7c433850510c9 0x9fa402c8030d7e 0x354253480780fe)) (q (w 0x20143dd4809895a 0x238428288e28f77 0x23e428288f2900b 0x241a409c8031017) (w 0x1744485481b8c26 0x208e1cd83e2903b 0x15962b380310ac9 0x24222b3c3230da5))))) (q (q (q (q (w 0x2764439481b9036 0x18cc303482f911a 0x221c3d7888490cb 0x159c53e4abf8ace) (w 0xc8c43a4a7d8da6 0x29f44174ac38636 0x28562c88a14905f 0x16fa53ec5db0b69)) (q (w 0x85409a417182e2 0x137c4214ac58422 0xc0412e4ac79096 0x11944ac4ac980c6) (w 0xb641a4446588d2 0x11641f34acb8632 0x141447a4acd889e 0x92c1354acf9202))) (q (q (w 0x150c2a288e095a3 0x23c42a588e295a7 0xa3441e4ad395a6 0xa6442c4ad59076) (w 0x22ba56acad50526 0xa6442e4ad78636 0xa5c41d4ad99082 0xfe256ccad90536)) (q (w 0x2b764a38adb8f62 0x1d1256fc7430211 0x20c2570c1090e02 0x2b962b38ae38f6a) (w 0x1b239ac7350e49 0x16541d8406d864a 0x2ba626688e495cf 0x2bb646a8aeb91f2)))) (q (q (q (w 0x1ed2577c2c10d49 0x8943de4af1848a 0x2bce2ef86a08f7b 0x1a9257ac0a312a9) (w 0xc944ac4af7855e 0x17644824af9864e 0x241c3d7863d1212 0x22bc15486ab0d46)) (q (w 0x159c367831b1102 0x1f6c3524afb8da6 0xd240c0826b15fb 0xc6c14a82d714b6) (w 0x1df43858aef115e 0x2bec41988390ee6 0x21a412289271216 0x2b4e569890d109a))) (q (q (w 0x1ed457fc8310d9d 0x9b2580c5910c7a 0x1cc439e4b038646 0x374582c0a700a6) (w 0xb341a580b30076 0xa541a44b0784aa 0x28bc5684b09844a 0x2c363be8ad09617)) (q (w 0xc8c14581591615 0x1c2c41c4b0b8ace 0x133426988ba961f 0x234c26788c09623) (w 0x11ac4634b119622 0x2844a44b13922e 0x2852050c499092e 0x4ec1294b1582b2)))))) (q (q (q (q (q (w 0x9fa58cc2db162f 0xa6434e4b1b80f6 0xd2258ec913109e 0x2c2448e4b1f844a) (w 0x4042b44b2190aa 0x252c4b889c108ba 0x25140c483489647 0x213c58e8297164b)) (q (w 0x1a7258ec2d71226 0x2c9e31e8a4f949e 0x2ca60ab81531291 0x1bf40d981390259) (w 0x2ca42d2863f0e4a 0x16443da8499092e 0x1ed2096c7e3048a 0x13120d9c597092e))) (q (q (w 0x137c4614b2980f6 0x2cb62ea88c29657 0x242448285db1645 0x25f436787af0c7a) (w 0x2cbe14c869d101a 0x17042e58b231209 0x23ca597cb2b165e 0x2cbe5978b318a86)) (q (w 0x22ba585cb0b0fb5 0x19c41128b3395de 0x26f4484846b0c6a 0x2cd63528b0b120a) (w 0x230c2ef8b0b1209 0x1a9441a87ff166a 0x2cbc4858afb0d42 0x1704350890a95f7)))) (q (q (q (w 0x19aa57dcb2f15f6 0x2bea585c46b0c6a 0x2134569890d1662 0x2bee355890695a7) (w 0x2922569cad3121a 0x1bf2597c31b0536 0x2b4c43444998932 0x150403384c495a7)) (q (w 0x2b4e56988f8966b 0x2cde246848f0de9 0x23521bfc37f0721 0x91458c4b3989b6) (w 0x1bea59dc2991633 0x19c2287c5130a1e 0x18d44a745138436 0x2cfe32585b4967b))) (q (q (w 0x26925a0c03b1609 0xb5c58349a583fa 0x20cc3b982450636 0x20e438588310f0a) (w 0x2d0e356890c960f 0x1342554ad395a6 0x2d1e3b98255168b 0x15e25a4c2991215)) (q (w 0xec0534b4b8212 0x1cec3b081b7059e 0x95405a82cc969b 0x2d463a6813c969f) (w 0x91416e805104a9 0x242431a890696a7 0x2d5e31b88b096ab 0x22225acc2d7115d))))) (q (q (q (q (w 0x1cd40374b5b9652 0x256239ac26d1552 0xedc0074b5d83fa 0x127458d88dc96bf) (w 0x2d8e1e2803496c3 0x25c25b2c5610069 0xcd401a4b6780f6 0x1b4a5b5c56116d3)) (q (w 0x1dec418826d166a 0x1b6193806c96db 0x1be2099c133037d 0x23f25b7c48d091e) (w 0x176c4e04b718c7a 0x22dc1538b6096e7 0xc8c18b84db1112 0x6dc1674b618636))) (q (q (w 0x1d7c2cb80a716eb 0x1c6437e87470e72 0x4e402784a11022 0x296c5a98255083a) (w 0x1e1452186bf1676 0x203c40688210ee2 0x2cee14c824505be 0x172c4608b6711f5)) (q (w 0x2cec34e88dd09ba 0x2d8443f89010532 0xc8c193849d09ca 0x2c6c4234b3b864a) (w 0x212c26d885496c3 0xc6c5994b3b9676 0x2cee5698b3b1667 0x2d4c12a804f014d)))) (q (q (q (w 0xa2c5ad4b77848a 0x136c4a3873b16ee 0x127427282df11ba 0x144452188250ee6) (w 0x2de6090813c96b7 0x15242a08b5b1099 0x14412b4b5b8a8e 0x2df630181b696f7)) (q (w 0x127c39f86970eca 0x2c6412a8b770272 0x7f43b9824514b6 0x2dfe59488a88ecb) (w 0xa545778b8190ea 0x139416f87650516 0x17944294765904a 0xa1c42786a90c6e))) (q (q (w 0x1cfc2618b77077e 0x1d9442388430e36 0x15242a38b5b09b2 0x1b4c4e181fd0a82) (w 0x25f416682cb0da2 0x209440f87730f06 0x91416f85111486 0x2ddc166476589ca)) (q (w 0x209440f87730f06 0x25d43b74853848a 0x20444bacb19039e 0x290c35f85190a36) (w 0x1c6c390873f10a6 0x2042429c24505be 0xb3428c8b770e72 0x1e145a98b191486)))))))) (q (q (q (q (q (q (q (w 0x20cc41887731042 0x91416f8853134e 0x29c027825696b7 0x180c0db80170276) (w 0x1e0c16682cb0256 0x209440f87730d2e 0x1d9447c4b77848a 0x423b2cad31676)) (q (w 0x6360c7818d07a2 0x7540b087750e12 0x144e6813b1632 0x1d5438f871b0e02) (w 0x29c39e873f0e22 0xc9419183270086 0x4002849a87a3 0x1c743808767036e))) (q (q (w 0x1c5c1e882cf039e 0xc9c12285710d9e 0xb7c35f8aaf064a 0x20cc3c38a430a2a) (w 0xec39f80a6800b 0x91458c82550e02 0x1fc431c861e87a3 0x126e37d871d128e)) (q (w 0x27340c6812902c1 0x1cfc38887550e36 0x167c0c6471f8e7a 0xb439287270e22) (w 0x1d640b0818c8e7b 0x273439385990e26 0x29c00080030e7a 0x126c09d81d50e3e)))) (q (q (q (w 0x1dd43b787090e8e 0xc9c12282df07a2 0x63636783250646 0x63416781cf0935) (w 0x142b886cf0e2e 0xc9419384e5048a 0x145416f86bf155e 0x1641987871486)) (q (w 0x242a0c6c13912a9 0x16002849b89aa 0x17f43678449106d 0x172c1d987270e2e) (w 0x251c34e84d509be 0x14c001803d0d2e 0x1ccc2b885771216 0x1bec38e87010f52))) (q (q (w 0x296c58c82550272 0x145400287730e0e 0xb7c5218aaf0d7e 0x161928327048a) (w 0x1a5c1678605083d 0xc01e803b0726 0x1e945a680530c2e 0x1c6c38189470e66)) (q (w 0x91416f85470ae6 0xe4e26f8325064e 0xec34b8603059d 0x1ccc5a68053007a) (w 0x2b7a1d9c71b128e 0x118c3208579169a 0xb7c1c986cf0766 0xc6c1928327048a))))) (q (q (q (q (w 0x151c21e85788727 0x1bec3a189470212 0xc6c19283270726 0x1d7c32081b68727) (w 0x204436782cf128e 0x14542b883d10df6 0x209c19283270726 0x1f5c40f897d0f06)) (q (w 0x91412a8b191052 0x20943b98a5b0272 0x1ec04c439385be 0x220459488e48767) (w 0x112626a841f8a82 0x11242bc843d12a1 0x6428b80bb09be 0x242c34e83930ba2))) (q (q (w 0xc94191832709ca 0x1f5c40f897d0e0e 0x20943b982551052 0x1616f8245000a) (w 0xe4e43c8b29119d 0x112638e87f10c3d 0x181a231c5ff036d 0x2d341f786170b2e)) (q (w 0x1c944a386fd0df6 0x91416f85470d9a 0x121f7c325064e 0x2ca447645999666) (w 0x95a2fec5410a8a 0x2d242cc46058276 0x1a3a2cccad30eca 0x2ccc2cc47138472)))) (q (q (q (w 0x1c7e26a8b608b33 0xc5c393c841054e 0x1cf6191883d0636 0x15042a28b29108d) (w 0x16662cc884c8eb3 0x187a3d2c24512e9 0xb323d4c6430c76 0x20c43b9878507a2)) (q (w 0x1fc43d486d11066 0x1e9437d871d128e 0xb7c52186bf0a2a 0x1ea62a38549048a) (w 0x233c4a8c82116d9 0x139412285450f52 0x39428a83d092eb 0x1e141368a43059a))) (q (q (w 0x20c43b9877d1042 0xb7c4ba86d31066 0x2d3a4bac4e5048a 0x209440f87730f06) (w 0x1ccc0294adf955e 0x95416687010076 0x20cc41887730f0a 0x14543d287a90da6)) (q (w 0x91416f8a430d7e 0x15245824b3b89ca 0x95416686d30076 0x207c3b9878312fa) (w 0xb7c59d8b05904a 0x2b7a59dc4e5048a 0x1ea456fc24505be 0x1b4c5a388328f53)))))) (q (q (q (q (q (w 0xb7c52185030f52 0x2b7c5828b47848a 0x2354272824505be 0x1a942fe8888960b) (w 0xa64352890a8bfb 0x2d72582cb05050e 0x296c16586d103ae 0x20343b8878512fa)) (q (w 0x290a5a7c245101e 0xec4d24b5d8ae2 0x95416682cb0da2 0x207c3b9878312fa) (w 0x15242a38b5d104a 0x269656f824505be 0x14545aecb510e31 0x290c16581cb0242))) (q (q (w 0x1dcc410878514b6 0x269436988331062 0x269612282df15be 0x21523acc75915a9) (w 0xa1c3ac8b618d4a 0xec09e82568eb3 0x2de412b4b838002 0x1d340e78b8300a6)) (q (w 0x14540e787190e62 0x2abc35f82cd0596 0x1dcc41087851486 0x1d6436988331062) (w 0xb7c2cc8b05134a 0x1d94272824515a6 0x147438087ce8b33 0x9543b987868a3b)))) (q (q (q (w 0x147405c80c3059a 0x290c35f841d0f4a 0x23e23acc24505be 0x7ec23145998b32) (w 0xec01e82cf0f6a 0x1e9607383d08ecb 0x396072803f014d 0x4243a0c7210e81)) (q (w 0x1f3e4ee86d28213 0x269628285431486 0x23944618b671209 0x172c5bcc881160b) (w 0x2e0e34e84d509be 0x242a5c2c0d10139 0x290c41287071706 0x2ccc19188f30a0a))) (q (q (w 0x2ccc4d288f29667 0x1d92599c59915a6 0x13a436947658f0a 0x20343c2897d059a) (w 0x2ccc47c4b87901e 0x1c9e393884a9667 0x2104393897310a9 0xc5c191831b107a)) (q (w 0x2ccc4258849134a 0x2a7a393c59915a6 0x2b9c25f4a9f8a22 0x1c9403686f90f56) (w 0x110c1c380a3128e 0x134c34b84f109e6 0x1b3c58d88ed0922 0x207c3e2879d12fa))))) (q (q (q (q (w 0x2b3c4448a43104a 0xc9c18b824511ea 0x2b4c2cc85fd064a 0x1c9c143828b0532) (w 0x23e4393828b15fa 0x21f457b88f480db 0x2bdc48045fd934a 0xa6403685fd10fe)) (q (w 0x1c9c2cc8ad30516 0x212c143871e80db 0xc5c191883d16c2 0x1b44258849134a) (w 0x16645698727050e 0xfb61f684f080db 0x2c0a036c06d10d1 0xc944a345998496))) (q (q (w 0x73c16545fd864e 0xd238fc2e10d7e 0x1c9e19a833708b2 0x6da3d5c1b705a1) (w 0x23d64a388498ec2 0x2a92567c41d0df5 0x2ca447542dd85ba 0x91416e4ad3910e)) (q (w 0x22a45948ac285bb 0xc6c1918ad30dc2 0x229437088c895cf 0x21d4370888695fb) (w 0x2cce35688f29607 0x23aa5b0c90d0a86 0x9f25c4c8a90dc2 0x1aac4744b8b82de)))) (q (q (q (w 0x252c5948882971b 0x1ebc2b384d5171a 0x21da5c6c6cf0c6e 0x2e3426f89311652) (w 0x13545734b8d8ace 0x2d84369806d171a 0x2e3e0ba85be971b 0x159458d82a7115d)) (q (w 0xc5c2b38b030d5a 0x2d845c686d30636 0x137c5bc4b0380da 0x1b3c31b856709aa) (w 0x2d2e2328b4a971b 0x24345b08b8d1605 0xe41d884be9607 0x2462001c0530006))) (q (q (w 0x1b8448e87af0d56 0xc6c5818921116e 0xec60368b610da6 0xd2581c09f09e5) (w 0x16fc5b0c6550cae 0x119c30a866a971b 0xec61d888f888cf 0x2bf230ac295160d)) (q (w 0xb5c5924afd928a 0x15945c48ae7160f 0x2bf22b2c5d10532 0x9ac033818312e2) (w 0x1b845bc8ac304da 0x1df43b982451212 0x60e2e885cb0532 0xc8c3708b1d1161))))))) (q (q (q (q (q (q (w 0x2c140c188831222 0x137c2e585d10aca 0x1b414c869d09aa 0x1c1c41c870b0ee6) (w 0x2d0c42683b11066 0x141c5814183921a 0x141e3af81b68763 0x3a0c1c1831215)) (q (w 0xcd45b145658786 0x60e0c188f895cf 0x290c41287071705 0x1b4c00288f30a0a) (w 0x2cea57ec49d0ace 0x1456f849d000a 0x150c002c8f3093a 0x136c46a818315fa))) (q (q (w 0x1afc28a8b4e95fb 0xb7c40788211486 0x16745864b0395be 0x290c41e884f104a) (w 0x2b1c2b88b291296 0x15042a48b030d3a 0x1b4436989a7108e 0x60c57e873d1386)) (q (w 0x290c28280048e7b 0x60c39e88311042 0x1642684db11aa 0x140c1c2991099) (w 0xe72002c90b11f2 0x95239ec38907aa 0xb6c302483d85aa 0x185445742db848a)))) (q (q (q (w 0x185618d86d28c0b 0x2d2a563c2d71611 0x251c38d850f0e8a 0x1d1656888748a1f) (w 0x251a51bc07b146d 0x18ec57ec635169a 0x2d409c80e90a86 0xb3436986d1134e)) (q (w 0x25f412a8a5b1632 0x1e5c3ca87730f0a 0xa5411283490f32 0x2424457831b05ae) (w 0x243412286dd0db2 0x2c0e426800500da 0x2412582c6371209 0x1ac44834b098f9a))) (q (q (w 0x1b9c48487af161b 0xb3c09c81b6963b 0x2ec0598257164b 0x2c3205dc017048a) (w 0x242416f86bf0c26 0x2c0c58e88311042 0x2c76002806d0dce 0x204e41888211025)) (q (w 0x2cee02685030955 0x1b400286e71211 0x145430e8af89697 0xb1c5218aaf0f76) (w 0x22fc26988048f77 0x141443e8b091636 0x134c4704805862e 0x21f45848b1b117e))))) (q (q (q (q (w 0xe1c1fc48bf862e 0x138c248869709e2 0xfe62bc846b08d2 0x1ec41fc80bb0211) (w 0x1c6c2fe87c90ec2 0x1f5c40288bf0177 0x20a43b987830f3a 0x9143dd8825103e)) (q (w 0xd1424e82df0d32 0x145818b1d0582 0xc9419387af0ace 0x1b3c31b86390da6) (w 0x2c0c58e88131696 0x11a62e086a687f3 0x138e110861d0cd9 0x107e1918545083d))) (q (q (w 0x2b4c14589510f51 0x150c2a0824511d6 0xb6c0db47a98a8a 0x95a3d8c0010076) (w 0x5c05a81b70272 0x1d9c39f87b1014e 0x18ec31a802d0e36 0x25f416682cb0da2)) (q (w 0x209440f87730f06 0xb7c12285711486 0x1ea42a385490a86 0x1b41fc86e7083e) (w 0x1b4a1fcc0051606 0x127456b89a50c0a 0xa541458b80883f 0x9545a082cc8c0b)))) (q (q (q (w 0x209440f87730f06 0x2b5c3028adf168e 0x15042a185490a8a 0x91424e83f9083e) (w 0x2c921fccb0305be 0x235220fc9670f4a 0x236a302ca430a22 0x14542888af90c72)) (q (w 0x1ea631c89088f4b 0x24223d2c5170f49 0xc9c287c7a90a1e 0x1ec6367831b064a) (w 0x2dbc34b837f0945 0x17f21bfc7c10f42 0x4e426c837f0f52 0x1ec400c805104ae))) (q (q (w 0x20943b987a511aa 0x25f4367824505be 0x181441487d7103e 0x1254269800286ff) (w 0x1eb458d8053119e 0x18dc2fe87030e5e 0x144443c88db0c72 0xc941918327062e)) (q (w 0x233c24a80028f43 0x15e458d805308d6 0x1c0c084872f0f5a 0x236c31c86370bfa) (w 0xc8c193831710f2 0x2442001c31b064a 0x221c46488eb16ce 0x6423d2c6390c8a)))))) (q (q (q (q (q (w 0x88433481b102c2 0x4423782cf0c6e 0x1c443aa8579014e 0x1c94084873b0f72) (w 0x13643d285fd0e06 0x1e84001804f099a 0x5c00d813b05b6 0xc9c16f824506fe)) (q (w 0x1d6c18d83250646 0x1e0c41287c50ee6 0x1f5c40f897d0d9e 0x2ea001c6051052) (w 0x91446d87af0c72 0x1dcc18d8325064e 0x2b6c2fe40bb8d9e 0x1ea41c386010036))) (q (q (w 0xec434b84f10a1e 0xc9c34c80bb0916 0x1e743c1831b064a 0x91441288290fae) (w 0x141440f897d0d9e 0xb7c16086050006 0x6e4a182548007 0xfba05dc5110725)) (q (w 0x2c645a98139009e 0xb7c2a1896704aa 0x19c44844161848a 0x95c0c581870ae6) (w 0x4ac24f8696830f 0x209441387ed07de 0x150c02780a7059e 0x1442a385fd0e76)))) (q (q (q (w 0x207c3c182df064e 0x19ba0c5c2451486 0x62c30e82210ae6 0x1ffc3668161030e) (w 0x207c3c188270fda 0xb7c52188250ee6 0x15042a28ad3048a 0x151405d83930646)) (q (w 0xc8c37380030a82 0x133458d88a88007 0xc4538ac3055e 0x290a001c3170636) (w 0x208430240bb9286 0x25d20b0c6d31062 0x23441c9828b15be 0x5842a28541134a))) (q (q (w 0x29c09c8b7a830f 0x1cfc5bb848f16de 0xb438d89470ece 0x7f416688250ee6) (w 0x91440f87830596 0x290c40f897d0da2 0x15242a381870a22 0xc4d282df02c2)) (q (w 0x2c0c002806d07f2 0x18d44244003909a 0x3a40fe8005928e 0x1b64d386d10272) (w 0x107a001c00311f1 0x1c743b382df048a 0x61e3b9825482c3 0x42a095c12b08c5))))) (q (q (q (q (w 0x7d40c9418b8e82 0x64e3eb85788323 0xe720d8c00310d1 0x1692110c38b0846) (w 0x2da20a9c59502a6 0x1fc00742db866e 0xe1e30e86be86ff 0x2e2c007439385c2)) (q (w 0xb8c36043b1806a 0x186c35e43ef8a2e 0x176435343f98a2a 0x118e371890c883f) (w 0x1f72237c31b115e 0x1336490891f0532 0x143e48e8b071169 0x17f645b82d71641))) (q (q (w 0x1a7414c85d10a1d 0x133437185fd0532 0x20e43b987070e16 0x11be23786d31066) (w 0x19c416a821b06e1 0x180616b8b1e8a1f 0x1b41654605915e 0x25f458c8a5b059a)) (q (w 0x1e5c3ca87730f0a 0x17f416b806d8f32 0x152c35688aa8cd3 0xc6c5618b7f0636) (w 0x1f74485466f8a82 0x1d062a58b328e23 0x1c1c38587dd0bf9 0x17f636888331072)))) (q (q (q (w 0x13240a7807b0e89 0x22c445483bf0b7e 0x20644a9870b0c02 0x18c431b8711101a) (w 0x19bc2a087410bfa 0xa5445b45fd9212 0x1bbc2fe87458532 0x118e0d8846f08c6)) (q (w 0x2482237c5f50b69 0x23ba2fec8cd09ae 0x46c15385fd1452 0x25f400a85671116) (w 0x9522fec4cd101a 0x161c02684610a1e 0x237c153851f013a 0xc8c36684d11116))) (q (q (w 0x15043b88245062e 0x143e2a588f70236 0x1b4431a86b11235 0x17442a588f70a1e) (w 0x1eaa287c299123e 0xb439a8767007e 0x269c07682010c6a 0x9b4568894f02a2)) (q (w 0x23bc515888b0646 0x2c642fe811b0a1e 0x1e143ff895312fa 0x203c40a880d0ee2) (w 0x248448f84cd0532 0x1d6e00a82450dc6 0x22d446485d5165d 0x2c3c36947a1923a))))))))) (q (q (q (q (q (q (q (q (w 0x2d8a3d2c31b0c02 0xa140ba84c50abe 0x11bc26b88a900f6 0xc5c31886371162) (w 0x25f436986cf105e 0x22dc45287dd101a 0x1d1416387a10f4a 0x6dc0d980a688df)) (q (w 0x251c37c87670e7e 0x2d40fe802d0e36 0x1b4409c80e90076 0x95416682cb134e) (w 0x1e144be8b19128a 0x1a74407880d0ee2 0x232418d82d70baa 0x1d14122891d116a))) (q (q (w 0x16074800483fb 0x2064385866f0c09 0xc6c33446058fba 0x11bc0fe8605116e) (w 0x1d6c377874503fb 0x118e12281b108c6 0x20344be87af15f5 0x1ee2237c2990fba)) (q (w 0x242a00ec46d003a 0x2424486846f88de 0x4638780108c0b 0x4b2334c6350da1) (w 0x2bec482854d0a9e 0x1504472894b1666 0x19be29784aa825b 0x205440785d10259)))) (q (q (q (w 0x14ca096c2990fba 0x1d04096470f860a 0x1814484890b121a 0xc6c4d58600825b) (w 0x181648f88b9099a 0x163a3adc11b1455 0xa9c1ba47a1819a 0x18ec36847a98236)) (q (w 0x23523d8c3250f57 0x1f2646187bb89ba 0x253c472875b1101 0x25f43a08afb0c6a) (w 0x5414c87dd101a 0xb2616486d08e83 0x6c423787411215 0x19c22684c888df))) (q (q (w 0x10ac191826d090a 0x1d6c2c4858d1116 0x25f4287811b11de 0x20342a087ff12a6) (w 0x17f414c880f102a 0x24242378921099a 0x5423182450362 0x1b43004463825a)) (q (w 0x1d1412281fc80db 0x4b423187450c0a 0x157401a412d8362 0x2132231c55f03fb) (w 0x18dc487412d825a 0x2bba237c6cf0f5e 0x4b40d884cd8dd2 0x17f614a87a48a1f))))) (q (q (q (q (w 0x143e2878909115e 0x2bea302c6ad10f9 0x25223a0c94f0c6a 0x54434b8afb0b2e) (w 0x2b4425e806902aa 0x1d04419877d04da 0x15442a586050646 0x15520aac2450aa6)) (q (w 0x1d0444046058e56 0x2392395c6e912e6 0x9b40338541098a 0x55439588330efa) (w 0x1ba44b988810646 0x25cc440828b048a 0x12aa0aac9090dd2 0x554486472b8a3e))) (q (q (w 0x4e405a8afc82ab 0x2c6416687b10da2 0x1e144be8a5b04aa 0x1e643cb87950ee6) (w 0xc6c16b82950c02 0x154c2a8854b1156 0x1343374741848a 0x91445782d704aa)) (q (w 0x1b4439a88808e8b 0x13c3be897d15ee 0x180412a87990f2a 0x2354457831b05ae) (w 0x23cc2a6854f0e8a 0x1d063a086db048a 0x18023a2c2870d49 0x1e5c45786018636)))) (q (q (q (w 0x1ab43a287410ee2 0x1b23a0c9090db6 0x22e418d82d7052a 0x143c0aa8741123e) (w 0x1b609682450362 0x2132096c11b0b11 0x27c029406d80da 0x206438841558146)) (q (w 0x1e74278450f8eee 0x143457c4741903e 0x186c57c47778a16 0x208452186bf05ba) (w 0x2c6416f87dd101e 0x2d2438847a58c72 0x1c4636988330e0e 0x20344be87a50d9d))) (q (q (w 0x2d24287890b0fba 0x143e03689090e22 0x1c4616585fb0da1 0x5843af84e916e9) (w 0xb7412282df1022 0x2e1c07483d08f4b 0x184c09c87a5059a 0x94c3d882dd0c36)) (q (w 0x25f452186bf0726 0x203441087710f0a 0x91414c87dd101e 0x1e96484890b05be) (w 0x1ec44d380e910a5 0x9143c1897d059a 0x20e43d8480585be 0xb3437d8789128e)))))) (q (q (q (q (q (w 0xe4c274850b0a1a 0x153416f82451486 0xeec01a44e98a9e 0x1b43d2850e8f13) (w 0x1e960f1823e8a1f 0x63a409c375040e 0x198c47a8139024a 0xb3c36786390cce)) (q (w 0x1dbc384878312fa 0x91416e80b90eea 0x25ca0c7c325064e 0x142402946638dd2) (w 0x9540b081390eca 0x20c43b9878512ce 0x1ccc3b386cf1066 0x2be4380871d0c72))) (q (q (w 0xe4c1928245031e 0x1afc309861b1486 0x2841f6416185be 0x1bec5a686f90a16) (w 0x6dc16780b50076 0x4e431c89470ec2 0x95458c86cf0f5e 0x1e0c3ce897d12ce)) (q (w 0x584412881f0ee6 0xc9419382df048a 0x1d1437488ae8143 0x242405081618bfa) (w 0xf4428481548143 0x1ccc3b381b7004e 0x4e405c87010e3a 0x91416f825512ce)))) (q (q (q (w 0x186c30981610ee6 0x1afc1c982cb059a 0x20c441087851486 0x242405086d31066) (w 0x1c42050c2df048a 0x22020b0c7871066 0xc8c56b86e912e6 0x269c4ee8758831f)) (q (w 0x13a43ac43d18a9a 0x1b4409c800487db 0x2c6416582cd0f62 0x1dcc3c1897d12ce) (w 0xfb4002c825103e 0xb7c122856f07a2 0xac2a68b5a8273 0x133445743d18052))) (q (q (w 0x290c284880487db 0x1e5430083ec89d3 0xf44002813909d2 0x1609c82df048a) (w 0xfb209cc0b90a39 0x24240c78005052a 0x1b40d8850f0142 0x1b6091813c800b)) (q (w 0x28609081cb036d 0x2132091c95f04a9 0x8e4345418f800a 0x22e437587a88397) (w 0x203c34e43d19116 0x13a608d858e87db 0x2202287c48b09e5 0x1b7c2fec8af0f52))))) (q (q (q (q (w 0xc6c191831707a2 0x180623f858e87a3 0xc144c3811b0a66 0x199e18d86df115e) (w 0x163c04e84810029 0x78c18a80d701a6 0x1be608d82a706f2 0x199c44588b90dd6)) (q (w 0xc8c18b82c707a2 0xf460c781b10636 0x1b3a333c54b11c9 0x116c4e847118a9a) (w 0x1d6622c89d08e8b 0x175434e4761898e 0x1d9634e890a8bab 0xc6c19183170bf9))) (q (q (w 0x22bc0c781b10dd6 0x192c2db45fd8636 0x1e1e2a689cc8eeb 0xc8c18b86f91101) (w 0x1ae42fe830f0dd6 0x63c0d882c707a2 0x17f62c8895687a3 0x259237cc01307c9)) (q (w 0x3bc4a347a99592 0x1f52414c445100b 0x1bec41447d58566 0x214e151827c9093) (w 0x21f611285d10ce1 0x6d60fc81250369 0x7e6335897b0d39 0xf2a455c6310d0d)))) (q (q (q (w 0xc2c01248bf8712 0xeb44a4430b8612 0x18412e43ab8756 0x1bf247bc2bb11eb) (w 0x5642c9826f00d2 0x252607b811c923b 0x1a9a4abc747103d 0x3cc08e495f8bd6)) (q (w 0x28ca4bac09d0132 0x8943e5497b8752 0x26ae31b862a8f97 0x472519c2c30d49) (w 0x1ba44db4ad380f2 0x2b7e3258b7295b7 0x1b4257ec31d04d5 0xa0a581c3291552))) (q (q (w 0x1b52583c169066a 0x151c3674b098c62 0x2f41a44b198c72 0x164438240bd869a) (w 0xf3c2d147058c66 0x267c3ee4b1d8cd6 0xbc24cfc1590526 0x1af2178c7010f16)) (q (w 0xbb41c3478b8a32 0x2c7e01d80a4870f 0xcac13680ed0da5 0x2c9632087209643) (w 0x1afa5a0c1770b7d 0x269c3024b478036 0x17843534b498da6 0x3ce07980829697))))))) (q (q (q (q (q (q (w 0xd220c6c13b0319 0x9ac0c08b4d85ce 0x1dcc3be870b04a6 0xa244198839169f) (w 0x2d4e173831d0486 0x168a5adc5030b11 0x14445214b69888a 0x94c0e883489487)) (q (w 0xb9458b41d185ca 0x2c5e37289bc85cb 0x25525b7c5090d81 0x7cc1a440398072) (w 0x49c08f825292ab 0x25560ff8954823f 0x2dd6153811b06e1 0x18aa5bbc8210f2d))) (q (q (w 0x5e25bdc22505ce 0x1ec4da4b7f8426 0xa9c03d89c6936b 0x90610482409703) (w 0x2e0e07080e30da5 0x25625c3c54b0da5 0x11e43424b898642 0x2e4631e86d09717)) (q (w 0xdd41b886810dd9 0x2e562a587ae9727 0x1aa205dc0bb12cd 0x20413f49678bce) (w 0x11ae2358a74972f 0x97413082b9028d 0x201621d880494eb 0xa341218a710d39)))) (q (q (q (w 0x2e66357834294e3 0x6fa5cdc0cd06ed 0x32c05741bf83ba 0x2e762a586ce8197) (w 0x2e7e121828904d5 0x253c135863113cd 0x1bac2c749e78646 0x7dc4a34ba18902)) (q (w 0x2e8e36889a71706 0x20ac38585750695 0x15d42b886c08aeb 0x15d611d868e8ae3) (w 0xbb4196878d1021 0x5ac2db478d85be 0x16125d3c5dd174b 0x194c2314ba98902))) (q (q (w 0x176c1df85b50986 0x16f410386889757 0x19442ae845e8b7b 0x3c406380ae975b) (w 0x1262063c5010d6a 0x35c0124497892e 0xc432e44998866 0x20425d7c2170686)) (q (w 0x1af4360861b05c6 0x7d60fa87aa9763 0x1eae17d82fd0049 0x2ece1408b7f04fd) (w 0x22725dac70b0691 0x1a1a5dbc873162a 0xb644394bb98476 0x2ef614e825c9777))))) (q (q (q (q (w 0x1acc10281c104b5 0x32406682d306e2 0xcbc14e801f177a 0xb43ab815c8383) (w 0xf9c45f83e88eaf 0x2ef603084aa917f 0x2b8e2488ae3170d 0x14443fd88211489)) (q (w 0x20d450d4bbf94d6 0x17e43674bc18fc6 0x67413f4bc389e2 0x7541a44bc5850a) (w 0x2f2631a8a46978f 0x10ee21d84470cd5 0x1b425e5c2d90d7d 0xa945414bcd8c8e))) (q (q (w 0x18ec19486d0979f 0x1874111866c97a3 0x2f56148827097a7 0x1b025ebc2af0d4d) (w 0x2f6e1758bd98a36 0x2f76286850b0df5 0x276a5efc0bf0695 0x150c4ec49db9066)) (q (w 0x2f8e097814697c3 0x2ac25f2ca3d0da1 0x28625f3c2b700c2 0x240324a198632) (w 0x2fae0b2827c97d3 0x1afa5f6c06104c1 0xadc12f4bef85be 0x151c4e64bf180c2)))) (q (q (q (w 0x1f2e16c87ca97e7 0x2c2a5fac2df168d 0xa8414045d38ba6 0x15143d74b0b80f6) (w 0x2fe61918ad097ef 0xfa24fac9f50069 0x6fa5fdc3e5089a 0x83409941bf8262)) (q (w 0x4ae0e7812a8267 0x2e9a583c2a5160d 0x17144bd4ba78ca6 0x25ee2c88a1c8b8b) (w 0x63a172c29505c9 0x172c4cf418f84a2 0xf460bf83d0933f 0x196a3c6c2ef0f19))) (q (q (w 0xa32cc6590066 0x5fc002400384a2 0x196e2e38704800b 0x1e321e8c25107a1) (w 0x92c4f3470585ce 0x279e04084c48f1b 0x6b250ec2150069 0x4c0d74bfd8026)) (q (w 0x300607f896097ff 0xe82601cbbf120d 0x30161f283e70852 0x47406680130131) (w 0x30260b4827c980f 0x23c2605c0790989 0x23c654f88d30a12 0x1af254fc049015d)))))) (q (q (q (q (q (w 0x92c42c495792ae 0xaa413e4c0d90b6 0x110c3fb4c0f82ea 0x1b4c36784f10406) (w 0x1852608c97d0f3a 0x30565e58c1393ba 0x26fa60bc5590069 0x5d42db4c1988b2)) (q (w 0x30760b381aa9837 0x307e52389dd1795 0x1a2a610c1691401 0x15f62be81190c46) (w 0x3a611c1db0479 0x92c1394c2580e2 0x1ed45b642738646 0x1f40074c278496))) (q (q (w 0x30a611c837a80fb 0x2c7a615c5e90d1d 0x3a627b84f101d2 0x20444aa81250a0d) (w 0xb2c20e80b90c26 0x2f2c1c98ad1059a 0x208416c824b0eba 0x20344a9880f0f0a)) (q (w 0x1632283c8190e16 0x1d443a44ad18236 0x46c55e885e8e93 0x21c4431880109ae) (w 0x20062f48bfc8ea3 0x130a55ec63d10d9 0x40c01a4b1f8776 0x8243444bfd842e)))) (q (q (q (w 0x30be28486bc985b 0x2eb61e284791759 0x101a54fc0f9153d 0x259a1c6c453071a) (w 0x169a203c2bf0dce 0x286a4b3c1590b9a 0x30c63f188350c6e 0x30ce29685310049)) (q (w 0xa042dd8c010b6d 0x1cbe39787429803 0x2f2a61ac2b304b9 0x7a41314b7796ee) (w 0x35c1894c3783d6 0x97c3d48c3983ce 0x1b944d747a991ea 0xa44283869c9877))) (q (q (w 0x30f618e88b48a0f 0x30fe22c845d1445 0x2c6a620c1e904c1 0x79c0a54c438556) (w 0x1ea603087a8988b 0x23613e808d0509 0x23d2623c2971279 0x149c0124c49819e)) (q (w 0xaac5144c4b8a56 0x19441de85b89453 0x7641784c4d8bb6 0x21342e5890485e3) (w 0xa1c12f8ad4989f 0x9340a88afc98a3 0x7645e34151851e 0x1b444d387f6978f))))) (q (q (q (q (w 0x96c162826098a7 0x31561f88958858b 0xbd617b82f50049 0x2f9a17bc67f0b11) (w 0xc64283467f820e 0x251c5ee8bb08a0f 0x1b4c4d3854f0e42 0x1ec440788210726)) (q (w 0x2ec25eec80d12fa 0xc9c1c987770e42 0xe4c31c87108727 0x20844be87b117ba) (w 0x2e8a1c9c80f101a 0x142c2868bc70df6 0x1d745e5834b0692 0x96a3bbc2d90636))) (q (q (w 0x14c431147b18282 0x18f45268a149763 0x2f760ba827c949b 0x47c061841d0071) (w 0x281c4a681d104aa 0x2084385826b04da 0x20c441c87730efa 0xa2412186d11066)) (q (w 0x594007403985ce 0x17ac15686a698af 0x26be37389ae98b3 0x26e61a489b904a5) (w 0xd2c503810716b5 0x2d6e1738799104a 0x7545d180bf159d 0x2d341a5894d140e)))) (q (q (q (w 0xb9c3cc88251066 0x167c2c9803883ab 0x1d2409e4039863a 0x94c0e8818102be) (w 0x57e17389550692 0xe6c0c0c05f0049 0x137c46184a70956 0x564585888083a3)) (q (w 0xc044b2459f829e 0x1a0433c81ec8603 0xf9c0cc87d48e93 0x84c1dd84750686) (w 0x27e403c875b137e 0xe541f141998026 0x94007847b076e 0x22623eac1450282))) (q (q (w 0x6641b882f304e6 0x220403381a5029e 0x2ac402e87d50eb6 0x4c4fc80750236) (w 0xf8c21785868333 0x941dd855d08ea 0x6641178235006a 0x46c03c8ab100ba)) (q (w 0xd20ccc01313f2 0x1ec088816913da 0xa444408a291616 0xa1c0098199115e) (w 0x1f564f689be8333 0x2c2c03d8b1b14d2 0xa6c44088af12ab 0x230c0cc884d0526)))))))) (q (q (q (q (q (q (q (w 0xa1c26e88e511f2 0x66634e84d109b6 0x9724b2c16d0501 0xa9c4e34acf80ba) (w 0x2c963218b24938f 0x1a225d1c207047d 0x30cc2554c5b8462 0x317e0f0823e98bb)) (q (w 0x27d62db817513e9 0x132a630c8211525 0x2592631c17516c6 0xa7c5414c65853e) (w 0x2ed65da882a98cf 0x70a634c74d0e31 0x11745fe41c3846a 0x31ae104868a97fb))) (q (q (w 0xd2573c33715cd 0xd2a636c3390676 0x8bc0d24c6f85ce 0x1ec153828298e3) (w 0x31d62848a0698e7 0x31de42585d111fd 0x2dea596cb2d1099 0x84c0bb4b7b8c26)) (q (w 0x27e04f8af498f3 0x98a57ac0790069 0x14e41858c7b828a 0x24e403084ab085e) (w 0x31fe240858c98fb 0x1212640c42f0601 0x50460e4c838852 0x941808ace983b)))) (q (q (q (w 0x3216210838e959f 0x321e11d85dd0359 0x163a644c33506f1 0x1802645c429085e) (w 0x18fc2d246018dd6 0x1bac568463f82ae 0x84011831495a3 0x32362b18034862b)) (q (w 0x1af433584170a39 0x74e0e9851c991f 0x96a648c51111f1 0x151447c4c93856e) (w 0x325e31a8a40992b 0x11ba64cc9271215 0x32544724c9b92fa 0x241c2c88904992b))) (q (q (w 0x24445268916993b 0x245461885c4993f 0x30c6477891b1206 0x328647d854511cd) (w 0x239448285c51185 0x11bc41987e1120e 0x30c448f446f9212 0xae43d84c31919a)) (q (w 0x241c31e89049947 0x25f4653c6d1194b 0x32ae34e880d1953 0x1a72656c2b311e9) (w 0xea44bd4caf95aa 0x239448288c31963 0x32d63f08cb3920e 0x32e63698cb79066))))) (q (q (q (q (w 0x32ee2b0855911b9 0xe8401080af0a02 0xc41888009001a 0x324446a4cbd8d6a) (w 0x208465fc6bd1923 0x243440d86d31062 0x140437485411983 0x179435886ad12e6)) (q (w 0xd0c1a08cbd1987 0xc441cf8021015e 0x3400483170742 0x32f635a80330062) (w 0x2242662c3d50985 0x96a663c8930912 0x332e1808cc9853a 0x267e3198591133d))) (q (q (w 0x246c42b888b122a 0x235a666c921123e 0x192667c8d90b22 0x334604c809b019a) (w 0x334e2c283610b0d 0x32e24e9c24513a5 0x293448a4cd58b82 0x30fc66a4cd79236)) (q (w 0x140435885410ac2 0xe740108423015e 0xd0c0068009062e 0x335601886b50066) (w 0x70e09a81c30349 0x232c47684d31201 0x32405748cb9262 0x30fc22b85008193)))) (q (q (q (w 0x50c01248ed9446 0x225a480cccb00c6 0x242c0d8889309aa 0x30fc3758ba8987f) (w 0x4fc0c04cd98bd2 0x70e0b282a50386 0x226266cccd90bdd 0x33643318cdb8362)) (q (w 0x12ac48084c30386 0x15640e18cda99b3 0x324476890119b2 0xcc01880090956) (w 0xc401983430682 0xf7c1ea839b0d62 0x70e35a8cbd19aa 0xd44df820f0269))) (q (q (w 0x40c07d850091db 0xe7a476c8ed1203 0x13444854cbd801a 0x155c66ac8d511ca) (w 0x17bc34586f119b3 0x24243098c1499bb 0x2264483890d115e 0x15040a08cdd0bca)) (q (w 0x24fc66a4cdd8d5a 0xcd466e814d0bd6 0x337610b81710412 0x2134482859f1499) (w 0x136c47c4cdf920e 0x338e46a890b19c3 0x1bac3454ce58aae 0x33966728cd499cf)))))) (q (q (q (q (q (w 0x26dc3748cdf0ad5 0xcf467285eb029a 0x85c2e0817119ba 0x2a8266ec541006a) (w 0x2434457890905b2 0x20c44108899120e 0x337e18b83350da6 0x2bc28086b119b9)) (q (w 0x8447680230012 0x341d083111202 0x70c65e83dd07aa 0x21c600288709203) (w 0x32f60d88caf1141 0x22045c88a2d1629 0x33764268905120e 0x1ad44804ce58bd6))) (q (q (w 0x1bc41ab8cac9203 0x85c2ee868b029a 0xb7c5384ce98412 0x226416f886894e3) (w 0x2084486881b0d7e 0x504675c6d31062 0xc5c67485f519db 0x18d42354ce98d5a)) (q (w 0x220448388f91186 0x2432677c8991212 0x25a46778cf19036 0x33a42ec85e1029a) (w 0x5c41e385570982 0x2bc28086ad0a82 0x84011842911da 0x3400485c1073a)))) (q (q (q (w 0x84c10b802f1202 0x5c2674c1c314ba 0x33a610b8ce907aa 0x22044868a7110d1) (w 0x155c37883351132 0x1a2c0a0890b1972 0xc5c2e085ed0be6 0x15043568209042e)) (q (w 0x1840a64137826e 0x29c42f38cec94e3 0xc5c2a086ad0956 0x2bc28088ed026e) (w 0xe7401080230852 0xbc480800d0012 0x4de67481c314ba 0x23b628080c90955))) (q (q (w 0x74403d813f19b9 0x242c2ab84c711f2 0x91443441d1862e 0x25ec25a869700c2) (w 0x2264482890711ca 0x74436988330fc2 0x12ac2a08c9d062e 0x23b41ea8ce90b82)) (q (w 0x4d400481c314ba 0xbc109820f026e 0x1bcc35241d19202 0x22ba25ac33504ee) (w 0x19b419a8a71844a 0x24244268cdd1036 0x20d43ff890d194a 0x1ab42a083170da6))))) (q (q (q (q (w 0x23b40e885eb0bca 0x170452e8ce9026e 0xbc48081c30012 0x1ac452e41378d62) (w 0x74608180fb0a02 0x70c0e881370069 0x70e0a181ec826f 0x23b645782e710d1)) (q (w 0x1b4c41888210d7e 0x4da480c90d1036 0xe241cf41378d6a 0x8c1894ce987aa) (w 0x66446a43138042 0x33be063858699db 0xe8a679cce111a9 0x1fd267ac3dd0852))) (q (q (w 0x1fd61cf83a30016 0x33de4858ad91955 0x33e646384dd11b1 0x150467dc5571971) (w 0x33dc2f487f50a02 0x170435683110de2 0x237c26d890299fb 0x34062618cd499ff)) (q (w 0x335446a855719c1 0x340e674890b1a02 0xcf4140807b0ad5 0x1b9c372869f0a02) (w 0xc442f2868b0fea 0x824017803319ea 0x34166818213042e 0xa042a08cfb0969)))) (q (q (q (w 0x17c43fa82ad0a02 0x16fc0178311062e 0xcf46748213042e 0x336a25ac5c10d5a) (w 0xa0267dc6f31376 0x161c34f80c70092 0x341e2808cfb0b0a 0x337a684c81b0d7d)) (q (w 0x12d42f58d070a82 0x84c3568cf50622 0x33943fa44b5867a 0x337e18885c10a02) (w 0xafc66086e90d49 0x170466f854119ba 0xd661ac858e99bf 0x341425a833519bd))) (q (q (w 0xc5c35685bf1a06 0x84c10b802f19d2 0x124064809c896b 0x92c244865a99bf) (w 0x32602380c899cb 0x1a2a1acc35b06b1 0x17a461f4d038dc2 0x40c65d80349a0b)) (q (w 0x342e2ec8cb89a0f 0x156466083170b82 0x150418b80350ac2 0xc4428081031a0e) (w 0xd046838cc3096a 0xc5c28081030686 0x1f4a661c4b50622 0x16146828d07853a))))))) (q (q (q (q (q (q (w 0x17a401a845f0cee 0x343626183410686 0x337a1acc35911b9 0xd641408049018e) (w 0x32468686590b5e 0x130c07d83410686 0x177c32c435989fe 0xd422f83590bca)) (q (w 0x3ec27f87f507be 0x33a418881371986 0x3ee35684b519ea 0x1b4c41987070ec9) (w 0x134426e88bc86b3 0x13fe4968936896b 0x13fc4448289116d 0x17f60ac85fc89ff))) (q (q (w 0x2d023b2c4d911c5 0x5240f648e38bc2 0x3ee35a80fa8293 0x24de1ee84290905) (w 0x24525a0c2b704b9 0xf1a661c91b0c7a 0x337e2df83c78712 0x343628080c90955)) (q (w 0x3ec019802f14ba 0x74601881d09a1f 0x17942ec89d1127d 0x24dc2b5868b0de2) (w 0x337e2ed8cde9a23 0x11400783971971 0xa1c25585c10502 0xcc2e08cdf06b2)))) (q (q (q (w 0x155c2a08213026e 0xc5c19e80331a22 0xd0410b82091a1e 0x342a689c0fb03a2) (w 0x34442ab8d130bca 0xcc19e83170b82 0x343c2a08209042e 0x131a685c1d10682)) (q (w 0xab43524d1186fe 0xf1e1ea83c69a27 0x12ac68ac05b001d 0x342c5de89009a2f) (w 0xc5c1a08d0f0a82 0x3a685c0fb03a2 0x130c01a807f0782 0x346e19a8d19898a))) (q (q (w 0x884007805b1a09 0x12ac06485010716 0x25ca682c1d11a36 0x34166828d1b8dce) (w 0x24c42f48bbd187d 0x34145b28d1b1216 0x3ec0e88137066a 0xa344404c3f9a16)) (q (w 0x137c47c4d0590d2 0x3a68fc8c31a3b 0x348e2638d21808a 0x12ac68f83d5072e) (w 0xd0c019856b1216 0x24dc34586e703a2 0xcc10b82091a1e 0x74409b8c3f0686))))) (q (q (q (q (w 0x1caa61fcd0b01f6 0x2ea411085010192 0x342c61f86eb03a2 0x74419a8c1701f6) (w 0x16fa692cc3f1a16 0x2af44354d27878e 0xf746938cb8957b 0x343c34585410aae)) (q (w 0xcc10b82130412 0x30fc3758d250686 0x342c0e883170b82 0x32e614e8cda987f) (w 0x178c65c87d90361 0x34341c58221001e 0x2eca692c1d11132 0x349e00785eb008a))) (q (q (w 0x3434255838b0442 0x349468c8c990552 0x334a68cc33503a2 0x7446868a5d0896) (w 0x174c4844cd39a32 0x230c483884d11f2 0x1b4c2e9c8350ffe 0x33c418b85df0bc2)) (q (w 0x11bc1cb8d269a33 0x326415484ab1a32 0x334c0e88b6b0a82 0x74419a8cd3182e) (w 0x15045de8cea96d7 0x30fc5b583431a1e 0x74409b83171a16 0x232a07dc6ad01f6)))) (q (q (q (w 0x1ad407d4137872e 0x22cc5c888b081f7 0x25413b809c83a3 0x91416b82cc84ef) (w 0x229c597884496d7 0x2cbe2a084b51122 0x30fe449818f10c5 0x23f443f85fd1095)) (q (w 0x14022fec8ff11f6 0xa74211825f0192 0x18dc44f4ccb9996 0x134445d4cd39136) (w 0x21c442a4d0b89ae 0x2edc41f48559142 0x339443548719136 0x216443688611076))) (q (q (w 0x227a5dbc86f10b6 0x21cc44d883f0cb6 0x297c0c7889d198e 0x196c5db88628cb7) (w 0x245458a88568cb7 0x57a5dbc91b1116 0x28b45c8411f823e 0x331e4be856682bf)) (q (w 0x339640688991102 0x3ea687c1871065 0xa4434e40fb8d62 0x34963d582609a33) (w 0x349e41086bd1219 0x207a680cce91a01 0x33c4654c6bd1952 0x23bc26889209a53)))))) (q (q (q (q (q (w 0xc5c654492191be 0x1794695c90d19e2 0x85c10985bf1a02 0x10bc1d18ce90a06) (w 0xa1c6554d0181f6 0x32ae18b833d1766 0x242c655833719b9 0x117c01a80ff062e)) (q (w 0x2b4446e4cab801a 0x32ac32f80310682 0x32ae2e085db0bd2 0xcdc377858d11f1) (w 0x16fc01a817701ea 0x1b442a2863108be 0x178c4be88e50da6 0x33c435e8ca9103e))) (q (q (w 0x248400683171956 0x34aa655c4c30a06 0x32ac695c5e50bbe 0x27f41d185031a02) (w 0x10bc1888ce919ea 0xa1c04e4cab81f6 0x14fc06a80d106b2 0x150418b85c10aae)) (q (w 0x33c43e786bc8a7f 0x14fc2b5857b0d16 0x40c2a08503062e 0x243410482170066) (w 0x243229fc5031a56 0x32ec2f285df1a52 0x32ac081853f006a 0xf7c67a8503062e)))) (q (q (q (w 0x14fe07d842f0746 0x2bba3e7c2391a05 0x1b744b94cab8dba 0x14fe356853e9977) (w 0x2132680ccf11a4d 0x220445789090f96 0x1f2e68087971132 0x33ea681c0330685)) (q (w 0x1f640074cfb866a 0xd6c0f68cdb0286 0xcf4104820f06ae 0x349e4db8cda86b7) (w 0x17ac67d833d06b6 0x14a41ce8c990bca 0x10bc39e84c31896 0xd6e07d853f0a3e))) (q (q (w 0x9de2f3801504ed 0x9dc2f886f31a25 0x72a13bc33d023a 0x32a46184cfb8dce) (w 0x9dc67d8c3199e2 0xd6c1cb85bf1196 0xbc10b8213126e 0x147c28183170066)) (q (w 0x130c2948c4b094a 0x10bc39e853f0a56 0x12c007427781f6 0x32a60a1800e86b7) (w 0x130c67dc51f1931 0x3ec217873d0a7e 0x3fc4b48cda9a27 0x5224b4c341067a))))) (q (q (q (w 0x1b9c35289b706a2 0x17645bf89690472 0x17c21a8c1c70bce 0x197413a82ad0b7e) (w 0xcf437980310d4a 0xd5c0a449698682 0xd7e4b98d0706be 0x17841af8baf11c5)) (q (w 0xd444b48c31038e 0x140c18b839d001a 0x14a462584a50a3e 0x10bc39e853f0986) (w 0x9de689827701f6 0xcf619e86f31375 0x1f641a8cca904c5 0x336c19e82b50602))) (w 0x9dc1cb85e50bd6 0x129428f842f1a26 0x3ec29f8c4b0a52 0x4ef)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,123156577083445),(2,1080962870575276073),(3,222655534088210),(8,26038829065),(13,14056689230934203318292),(14,29017208394613598349262876),(22,222656339492894),(28,37782732338128446806204455),(54,1315105519970877477),(62,968380583385489559),(70,104465886920865),(79,27505866598602031528951835),(80,1342130966160039973),(85,873801142920011931),(93,4612100382032457539620),(94,11806208975238511067165),(99,8191345281055142977682),(100,102265185853589),(101,851282594758877330),(114,1270064574820999191),(116,7018411948854286449054533474811925),(121,963870386621178002),(125,8707912662465063198911),(132,2877980331165824040988),(143,435612607472192712366031549903601534386215),(145,13909115278344526905364),(149,1342132618984276011),(150,1153045214564942017),(153,102266125508775),(155,9150593984538508566723),(156,29017651170518961221894171),(164,584364524697841972512619298978),(168,1396151622304079907),(169,13208364209916566904867),(170,10183012602437211217941),(175,197369518678078),(176,126941232931663381042520114),(184,1071983718196175011),(192,117111679975573),(193,92367097372725),(195,15532428756830967447572),(197,3542126168214151086108),(198,22972025781609006702493714),(199,131952670105653),(200,732891937652797083806635180040),(201,15827743316089871400992),(204,13873347758827991007317),(216,123157383282747),(217,1878059874593038386),(218,1342104577746755623),(223,102266259726501),(224,7121289991998452179101),(225,71333560148283137287602339),(229,77380144857966262831554733),(232,14094366441083624751166),(233,237712598388891330330898079772),(234,15495828007607733780533),(250,210014304608303),(252,36574175502958530512158776),(254,1013432526134689950),(272,13624737989),(288,1080969476504428716),(313,1396148323769171990),(315,584378429300329603434779500730),(354,614082641869839596455638401188),(356,1720435534889181227),(365,113262651236535),(366,11363613216609780801565),(370,11363487112521276825641),(376,32946032777861764011687964),(378,112163139592379),(379,72846377827951733141807264),(384,112163139592373),(389,139101912670389),(391,1135012671898730676),(392,14228742341),(393,1135019818925662394),(394,1135019818724311220),(415,14429970591),(424,58639839055843078614188178),(428,1116949888501268536),(429,873787398487720084),(447,968380584794800279),(451,1711436585461260333),(454,119860459299015),(457,1697925786579460155),(467,108202919607636519910236233),(469,31133049908326391303356434),(472,62266837902639098355761298),(473,968375087236546696),(483,1049456374747553989),(488,34638576132137),(502,228706539601976),(503,1711436584387567645),(507,27203708975719462916685852),(508,1711436585461620813),(509,932357836096700611),(513,1058459725174702275),(515,136905372475561),(527,136905372786872),(541,13577312604388730855503),(542,25636249679),(548,4132561623149539852316),(561,123710025162926),(562,34155733437280435375947804),(563,111225344864161332294426697),(564,16711614569),(565,279807698323500492043229552695),(567,8855491124151589601374),(587,218259165700130),(588,130306960498860),(589,16643792983),(602,117661166936149),(614,16711950529),(625,111225787599531549472956457),(628,1153045214430625985),(639,9150449851756030926901),(643,37783396483986936281129015),(647,12765570287955625025562),(649,13577600837514064363600),(654,29017651170518961221894172),(665,139103322218668),(668,139103053717676),(690,1040449724778561682),(691,210013029621815),(696,37782510959185164251922488),(698,77380144848956864553558185),(702,5192893617573520432040601749684385),(716,1396148323836420118),(719,968373432599519271),(725,1612347497383510054),(734,596759038729728527849284485295),(738,13208377722364716834889),(745,115763502719221595593048172),(746,1693419985244192809),(766,7261696920056801952941164018335840),(768,8892344074404200194208),(770,29017724957496355705962526),(778,210013029670971),(785,132507057873052),(788,138554573168874),(789,37783101322573159686701104),(799,108202808927172077652664361),(806,132507192090782),(812,131957436268774),(813,4868357730335917248886106131693736),(817,136904298733751),(819,14362075227),(820,210014305083454),(823,139103322153108),(831,959377233696596001),(843,231453774987314),(875,1720433887635169342),(890,213859441066002),(891,4612231013362907709496),(892,1044945627757707433),(893,216059135492124),(894,218257487577106),(895,220456510832658),(896,220457182003228),(897,224855362748446),(898,309507981736482249234144673822),(899,3449209),(900,3481897),(901,3547457),(902,4612181464967960551479),(903,1139534415615500477),(904,210014103625807),(905,77380144848956864553558189),(906,25637150814),(907,940872212884411088938564173854),(908,217708402933788),(909,220457316237342),(910,222656205258780),(911,114859537981652103437107245),(912,213860246470686),(913,3416427),(914,217708537167902),(915,1004412131264159927),(916,233103042428978),(917,123709756711060),(919,2367765),(920,3252501),(922,51509836397080758508655971241354838034),(924,3186971),(925,3219739),(926,128106796474565),(928,14056842373115293614154),(930,1076486768202145989),(931,227055728476210),(932,77682376290325531360313508),(933,3219749),(934,3252517),(936,5030567478379888425875657509290036),(938,3252519),(939,23576045938032805247467550),(940,1035950523265114309),(941,1013428126611857544),(942,1711436584052072507),(943,3186987),(944,8486506694834220736662),(946,1008923970047221833),(950,3350833),(952,3416373),(953,3449141),(954,1085496718383702182),(955,945901049773373126954203963448),(956,2629943),(958,3449143),(960,3547447),(961,3383611),(962,3416379),(963,210013633863759),(964,968384434159337630),(965,1711436585125978189),(966,115463853794963155640057911),(968,23576414949485369715179550),(969,131954281685163),(973,15975173135897138233376),(974,3383643),(976,9445746396615687774357),(977,3252549),(978,1080967826297438376),(979,3187015),(980,76170481055981100928008373),(981,112162871140533),(983,210014305083486),(984,846777897163497635),(985,3416411),(986,229254751731762),(989,14228070473),(990,34155954726159423440871465),(991,3416405),(992,3449173),(994,3449175),(996,14228717689),(997,5111761502068322764316367616188508),(998,136904701452472),(999,76473450493255290950525101),(1001,828761848514101396),(1002,68010010358603125854814358),(1003,3514721),(1004,959367887847751827),(1005,16711622710),(1006,1693419987928547369),(1008,3449191),(1009,3481959),(1012,981901273375367252),(1014,3481963),(1017,3187055),(1018,7822320315492702863515),(1019,33854018603831621241389086),(1023,3481969),(1024,8892235968219987648678),(1025,1711466822836650043),(1026,1765463286167887918),(1027,968378385838825619),(1028,14295793821),(1029,123159933067357),(1032,213310356422684),(1033,5192891128091365998975964708921504),(1037,131957099831405),(1038,136347026006057),(1040,3416445),(1041,7859249836836194402440),(1044,1765463285496799278),(1046,3137905),(1047,1720480623255535710),(1054,11364045560524539576340),(1060,28714792440736857998065692),(1065,1121500773102297254),(1066,9150666026737168875640),(1074,109411956125732189210689610),(1080,886435798775119776138411180090),(1086,111225640025578958186094633),(1109,9445818463007429492847),(1119,70126184003807081819349128),(1125,136354475983048),(1134,136354475983060),(1137,616566079247609626062098907298),(1142,105565196886077),(1144,1008926177526521949),(1146,117110606332085),(1147,136903493386421),(1152,76171182126824896592592958),(1166,65969227092849154427492348360124604450),(1168,1135043459902242940),(1169,123159665344633),(1170,15033376855),(1171,15034138745),(1172,131956831363177),(1173,136355549855849),(1174,864790092622274615),(1175,963880283634868278),(1176,123159665246329),(1177,8855473099851233566804),(1178,7084369471803746623542),(1179,1049461872507076805),(1180,14295793845),(1181,828761848581218452),(1182,1693419987928932408),(1183,14430027959),(1184,824251651279995016),(1185,3121461),(1186,11363739320698083385380),(1187,215509513912350),(1188,1008928924963709084),(1189,127008492937417),(1190,1711436585125814325),(1191,210014103363639),(1192,14057387292175181996082),(1193,3383607),(1194,68010010358604226507497653),(1195,4612172461069388365874),(1196,2878034374362090684444),(1197,2941239),(1198,2231330007005962436526535677984809),(1199,136902688047273),(1200,131404995747998),(1201,132507192058014),(1202,1040432681274646678),(1203,108202661326181395658629161),(1205,1121528813937238200),(1206,1121528813937238197),(1207,4058562950183015301158),(1208,127008023060630),(1210,8265006137315874209928),(1211,1153058409375342775),(1212,1711436584387829820),(1213,1612347497450889286),(1214,3383679),(1215,3137913),(1216,25300942910),(1217,136904768397481),(1218,139104932602040),(1219,139101912703165),(1220,77380144655277889710006432),(1221,986406529182982294),(1222,869299193969549462),(1223,14429634655),(1224,210013231210558),(1225,136904768757953),(1226,207266331197500),(1227,1040453574143271062),(1228,1153058409308233897),(1229,120960574922947),(1230,1121500773102297238),(1231,4464621031426389106729),(1232,77380144655278989221634208),(1233,210014304976975),(1234,4612122917623183138869),(1235,25636233278),(1236,136902688022697),(1237,37783101313563761341595696),(1238,120960574922953),(1239,136905372541121),(1240,544997684231520312),(1241,139104396091548),(1242,123709756727479),(1243,140754200043701),(1244,160950945671164982053787009060),(1245,140754199961781),(1246,140754200436967),(1247,113262516822174),(1248,1071984270166909129),(1249,210013231177790),(1250,1071984270166646953),(1251,106115422937238),(1252,169882935853116),(1253,1004408282839204007),(1254,210013633888335),(1255,136904768413877),(1256,1035941177416278213),(1257,11585118262331840045082),(1258,77380144655277889508679840),(1259,108202919607636519910301769),(1260,210013029670967),(1261,1891565175648559159),(1262,3137917),(1263,210564866211932),(1264,17181909173),(1265,1720433888440361015),(1266,9482639886410763649160),(1267,122060220588191),(1268,1085495069049020623),(1269,999917328669417622),(1270,1013428127551529110),(1271,70124486727690471777525896),(1272,70124486754715368412176520),(1273,9445818463007429755055),(1274,8781695141206379913374),(1275,1139516820946329748),(1276,1013416030373068936),(1277,9445602263833278406807),(1278,121510263562434),(1279,968387181864665239),(1280,869299193969451174),(1281,1085495069048692899),(1282,70126220762173494508462216),(1283,1711436584052072501),(1284,9445602257235134111805),(1285,13208620918393929523298),(1286,11437260579666835972118),(1287,4058576460981897412646),(1288,1751948089373245458),(1289,77378373745326066475860128),(1290,1612347497450889254),(1291,111225344864161882050404425),(1292,11437274092115052650518),(1293,210014103674967),(1294,131405465313438),(1295,14130498728526183071776),(1296,1044962120432017571),(1297,1071983718196240547),(1298,8892393620597372223599),(1299,111225344864161882050142249),(1300,968374536541307016),(1301,968380035038969992),(1302,3137895),(1303,3137847),(1304,108202919607636519910039593),(1305,17181909161),(1306,74962256302719313584382120),(1307,1121514516997472392),(1308,25569378398),(1309,563010433809367132),(1310,210564866080828),(1311,959367887847686280),(1312,34156213174255431157735497),(1313,14020088499304699224117),(1314,1711436585461702748),(1315,210014103412795),(1316,544992735825215544),(1317,1071984270166532259),(1318,481942341646270502),(1319,544996035031449656),(1320,4058752127208773959742),(1321,136905372475573),(1322,136905372786881),(1323,1711489362824798267),(1324,7896035225945421103240),(1325,11363464597822077575204),(1326,128656686538949),(1327,102266795630643),(1328,7084401006900703273116),(1329,11437274092114985426982),(1330,1067476271016558792),(1331,8633941019887496151101),(1332,12953510047),(1333,111225787599529900138831945),(1334,1004408282839204014),(1335,923343489412317364),(1336,105560699969577),(1337,4058752127206894846003),(1338,9187325324954648723604),(1339,210012559884319),(1340,210012559826975),(1341,1040435979809480854),(1342,1085498367583789254),(1343,1720480622986510395),(1344,1414163272303042586),(1345,1040435979876753577),(1346,72846562326919315621159088),(1347,981901272838471763),(1348,6789194545577391874085),(1349,71637414930178279128506504),(1350,210013902397534),(1351,8302034753246612496544),(1352,122609372348577),(1353,1711436585126076507),(1354,905324691513933974),(1355,14130714927699797540912),(1356,12080996517),(1357,8523206504556082290853),(1358,1724947384343814236),(1359,102265051635863),(1360,1711436585461702716),(1361,231455318671416),(1362,93090719474970923953963037),(1363,210013230915615),(1364,11437481256048577101871),(1365,15532428756830967447588),(1366,1711436584051974173),(1367,1711436584387518493),(1368,905324691513933972),(1369,1044949476249747625),(1370,9445818463007429746864),(1371,9445602263833815416989),(1372,1071983719337287846),(1373,1035927981531652261),(1374,1053968768722395188),(1375,14094393464879741386811),(1376,1121506819476553878),(1377,105565330595899),(1378,131403384914083),(1379,96718234826099056934559785),(1380,959372835851509917),(1381,96718677547955176495046704),(1382,1044957722989633672),(1383,918840439205175468),(1384,1085491220154286273),(1385,8265109724505685852311),(1386,819754099503210553),(1387,12885418043),(1388,864790095776915513),(1389,136904298733749),(1390,32039412254177979615526942),(1391,1085496718316462281),(1392,2804193353771474206748),(1393,441402797100351538),(1394,3615985221895981555762),(1395,8523364145388058042551),(1396,14362091605),(1397,15034138709),(1398,15034138836),(1399,17181909185),(1400,1878054926186668085),(1401,140754200355017),(1402,118211325837463),(1403,17181909175),(1404,2878034383708946268188),(1405,2072682),(1406,11437274090465718059046),(1407,27918188638),(1408,481941791286378546),(1409,14094708618988599263279),(1410,15435964527),(1411,869295345141883030),(1412,210022760693822),(1413,118209782390950),(1414,1794154),(1415,3137857),(1416,123159531028567),(1417,8855491107651666583633),(1418,13208350699117684908073),(1419,136905372786913),(1420,210014305001551),(1421,118210252177591),(1422,7464813133368156222544847806677065),(1423,122060220784841),(1424,14094708618988599263263),(1425,8560329704875088339145),(1426,213862461562910),(1427,4464594008179357761592),(1428,14899929271),(1429,13422764129),(1430,109962438058089),(1431,4523507244031584649296118253822056),(1432,14630527071),(1433,2072666),(1434,14429184023),(1435,213860716535842),(1436,14228070497),(1437,14294949909),(1438,1720437187243630647),(1439,1085496718383702214),(1440,103366241099924),(1441,1794172),(1442,14765694997),(1443,37782916629923850497703956),(1444,115455957953430488042815518),(1445,136904701313193),(1446,96718677547956825762471984),(1447,589439012665805751318506350894929706106921),(1448,1787953244006555682),(1449,14130768946152757174313),(1450,16108044399),(1451,1035933474995691584),(1452,105557210390581),(1453,8519245926844083963435903720292405),(1454,2804103279580172009500),(1455,968384434159239314),(1456,131407411994782),(1457,1040449724778659998),(1458,1004423127856693406),(1459,127008023060663),(1460,108202919607636519910367311),(1461,11584848046354197815322),(1462,15348659377334850609202),(1463,1711436583985127484),(1464,1053965465556934752),(1465,1085498367583903945),(1466,8301904132363603337392),(1467,1445724207110955067),(1468,56080864968758),(1469,309519166034514820554163658793),(1470,90069069184355891866329122),(1471,1035932928931324066),(1472,118210453528759),(1473,25635856415),(1474,995396683255939208),(1475,210012828524606),(1476,23576857680353086241341468),(1477,77380144857966264442429647),(1478,1058472919313989790),(1479,1071983718196240559),(1480,210013902397502),(1481,5111781308807900498647422900568224),(1482,1720437187243892823),(1483,968378385838825631),(1484,1139515721300426910),(1485,77378373754336014173970581),(1486,210014103625815),(1487,11437274093764252966950),(1488,8892344074403931758752),(1489,1080961228892078247),(1490,1071984270166581417),(1491,132506654728361),(1492,9445818456959444811977),(1493,1085494518890553545),(1494,8892371098751414689994),(1495,8855513644347206090934),(1496,8892398125847408255189),(1497,8486331036854419472534),(1498,14056711752231344865328),(1499,886441239089080152942978236520),(1500,77380144857966264442167465),(1501,6863008519275973943350),(1502,14765695157),(1503,37783101309059611555962953),(1504,197369719955543),(1505,945890766119299340358575153234),(1506,1049443179064270998),(1507,11806407135271785529389),(1508,1720437187243679803),(1509,1711436585125814331),(1510,210013633626159),(1511,1040437629546848425),(1512,210014304657455),(1513,111225787599531549473120301),(1514,93696215424967663082061846),(1515,16712007863),(1516,1711436583582269469),(1517,1711436583582310429),(1518,1040435979876753583),(1519,96717496956336108619628573),(1520,1720428390076915767),(1521,94569275646117),(1522,563010432735363132),(1523,959377233696596128),(1524,954862087989067925),(1525,855785096552456355),(1526,117110606307492),(1527,1711436585125765173),(1528,117110136447140),(1529,210013633912911),(1530,37782916625420250870333460),(1531,1720437187243941975),(1532,1396148323836420134),(1533,1044948926493917320),(1534,16040845503),(1535,8560194574893215719588),(1536,8560329686730864517286),(1537,70726772642437623360168009),(1538,8560244123836442230920),(1539,554657893206664477826278998166),(1540,855785096552505513),(1541,14899929247),(1542,837769598329061427),(1543,9187518986336903553199),(1544,8376912496917237589239450678476830),(1545,209463273857083),(1546,563009333357977659),(1547,1013432526403125406),(1548,1004412131129745566),(1549,1071984270166646959),(1550,70126220762172394527023240),(1551,563010433809129531),(1552,869299193969500329),(1553,864788446912536744),(1554,106663500832919),(1555,64983378735454023477297207),(1556,77380144655277889710039200),(1557,77380144848943669944123561),(1558,72846562344937562891083951),(1559,1711436585126027349),(1561,123709890928812),(1562,106115490029716),(1563,1067454278904684692),(1564,9298154414233064259749),(1565,136905372737737),(1566,1080969471201894455),(1567,8855401027967504416854),(1568,1067456477927940244),(1569,118210252169385),(1570,103915929772194),(1571,13872496541113814360117),(1572,959367887847694493),(1573,121510733455532),(1574,1085494517682479270),(1575,126455112474729),(1576,6715371537737561612345),(1577,115456548321307236879417374),(1578,264946674347497482404600463388),(1579,873798944366583954),(1580,136902688039081),(1581,72846562344937562890952873),(1582,123709353722004),(1583,1080961229026295973),(1584,1878069771338784859),(1585,69823657405488098287272086),(1586,1040432131384615062),(1587,1040435979809628329),(1588,161083554103324),(1589,77380144857966262831538351),(1590,113262516986039),(1591,96718677547956825762471968),(1592,58337459986447837458366600),(1593,968380035508920486),(1594,14020088496006164389941),(1595,8855446054064213532768),(1596,860287595661549730),(1597,6936804533563641110676),(1598,1139527816062607529),(1599,9445818456959444656288),(1600,995403832497774773),(1601,1080978823360086213),(1602,941365035351441603),(1603,72846303896839356083912840),(1604,77378373727311667630825632),(1605,1153045213423902880),(1606,1004423127856955566),(1607,4237642504136405637113981189373637450218700828),(1608,123159530414173),(1609,103366241099940),(1610,15034138719),(1611,34156139382775536692158537),(1612,16644833494),(1613,1860115304400429150),(1614,15705358435),(1615,72544183288993740478988326),(1616,1035951073959657567),(1617,1121499673456353443),(1618,15705358447),(1619,210022426263614),(1621,16980582593),(1622,117110941909173),(1623,13872771297529086025832),(1624,13208350699117685170249),(1625,13208922725547043782760),(1626,15533212478834447286376),(1627,14131259929232521363560),(1628,8265010642016959652008),(1629,139104932602039),(1630,931005871208401188353182335080),(1631,1711491017931202668),(1632,76171182126842490926121022),(1633,1135035764393869423),(1634,1049460773398061253),(1635,227055459852343),(1636,869298094457921700),(1637,36890539555421502765467477810773000350),(1638,623996742056138889707432247420),(1639,1053968770869780564),(1640,7822248248550400082056),(1641,1080990366889271354),(1642,16644751572),(1643,76170960747844225072873510),(1644,1117016417613078740),(1645,123157786034344),(1646,8634112154477198639166),(1647,596759038619043550461416743078),(1648,15033376853),(1649,16644833492),(1650,207270425575518),(1651,72846562344933714600403120),(1652,128107333345477),(1653,76171182126821598057709630),(1654,13873347775874447908968),(1655,68010268698603946623189138),(1656,138554573144173),(1657,15034122361),(1658,128107333427397),(1659,614088990132363136158856446014),(1660,1053958874460004458),(1661,1117014218321346773),(1662,1575591013658513391787661601212258195462610433134076084286),(1663,1135030265627771001),(1664,1878139599186640988),(1665,932350138709885086),(1666,100067638714425),(1667,7121267470700773654676),(1668,1711499815500619836),(1669,116561655308375),(1670,67103500542409781338914974),(1671,14130476207229041524756),(1672,968382784556425378),(1674,959373385405841557),(1675,990909029030469794),(1676,1693419987324641335),(1677,136905372475575),(1678,15033376841),(1679,15034024057),(1680,106663500767381),(1681,968382784556253333),(1682,918837140468826260),(1683,9445854485204761526440)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x97219ec21718d5 0x13e413b435f8602 0x1d7445740fb81f6 0xb6442e42779132) (w 0x1ac407d453f85be 0x25a6150825e81f7 0x340a4b9c29f04bd 0x63c4304c318062)) (q (w 0x1d7445448619122 0x1496292802498d7 0x224a654c4d1187d 0x340e44b888f09a6) (w 0x21a2689c5e90739 0x341434e4d29851a 0x1c1c6764d2b8e0e 0x8240f64d2d8efa))) (q (q (w 0x17941ce420f841e 0x34c65b284c29a5f 0x972699c55908bd 0x1ad407d4d35856a) (w 0x34de26c88a481f7 0x34e6488863d122d 0x34e431b8635121d 0x34ee56188989a73)) (q (w 0x235469ec4d111c9 0x350628f89fc9a7f 0x350e2808a9f0989 0xe740108d45885e) (w 0x22ca6a3ccc50442 0x291a6a4c89d0636 0x351c64c4d4b8c7a 0x117c05680349a8f)))) (q (q (q (w 0x16c42d78175001e 0x9fc0ce85f314f6 0x842148a9f050a 0x2b6110839d0a02) (w 0x213c44d83d110d5 0x20546a487e3142a 0xa1c150869d19fa 0x3c4142827f029e)) (q (w 0xc440108501153e 0x17a42ed85c10742 0x2b5c44c419d815a 0x2b5e5de8cf70b63) (w 0x161c2c2890b033a 0x2b41ee85db0bd2 0x3c468640ad8b82 0x10a40cec5010b0e))) (q (q (w 0x33de110839d073e 0x71410c4cfd9a82 0x3c4004803502f6 0x8c28080c708be) (w 0x1a0456b83a10622 0x17a42c385850cee 0x33f41ea83dd0bb6 0x351c6a085c1015a)) (q (w 0x331446e40ad81f6 0x131446540f1873e 0x7162808021153e 0x246c445863d129d) (w 0xe7256bc8a3122a 0x336a0e2c221038a 0x7142f48cfd977a 0xf742c240f181e2))))) (q (q (q (q (w 0x3c43758cf7038b 0xc0465640f1815a 0x344c6a3ccdb19ef 0x3c421789fd1a82) (w 0x3cc04c40ad815a 0x33f2078c09d0fb2 0x2262079c39f09f2 0xd6467ec8810646)) (q (w 0x353665286ce9a27 0x232a6a7c80d12fa 0x13fc42c4d519886 0xc545c98d53925a) (w 0x12ac5de84c7010a 0x242c672869d050e 0x232c2b083c91aa2 0xe741cf80f30bba))) (q (q (w 0x3ce27c85410b82 0x23726a8c5b10da5 0x13e449f8cdb177a 0x20cc3be8cec9aab) (w 0x1a2c31886cf1aaf 0x9744a4836b06ce 0x1a741438541013a 0x355e6ab882e86cf)) (q (w 0x1c326acc3231109 0x22644408c91194a 0x2146ab8b9305aa 0x33fc263802106ce) (w 0x2ef446e82870742 0x242c6728cbd0d3a 0xf742ed85e91aaa 0x13e407983df07aa)))) (q (q (q (w 0x2b42a080fb0b82 0x1c366a7869c81e7 0x337a1d8c8070761 0x32f601a865302ea) (w 0xd40b482ab04f9 0x15642ad8cbd0be6 0x2ef456a4cbd8aae 0x339a66fc90b1a26)) (q (w 0x337a67fc6530466 0x24b26a7c5410b82 0x24bc1468bbd0ea2 0x353c4858d13050e) (w 0x3ec2e0839f197a 0x155c2ad8d410a82 0xd623a8c0ad01e6 0x8cc01a43598b62))) (q (q (w 0x20cc1438aa2925b 0x18c450e86cf04fa 0x9f45f1825a925f 0xc4c1ac828715b2) (w 0x46c5d04aa38046 0x15041d08aa3197b 0x2ef456c4aa39a82 0x24bc0e54d4f86b2)) (q (w 0x1bac5d08119004a 0x1504551839b1a9e 0x242c6a0855b0ab2 0x296408d8d56925f) (w 0x337c6898caf050e 0x17a4497890b19ca 0x155c3a883df07ba 0x15040798d410ab6)))))) (q (q (q (q (q (w 0x2b607d85c1015a 0x2b2079c32310f1 0x35244e140ad8d5a 0x29323a8c8e911fa) (w 0x16c466e492f8a8a 0x297e52f8c0c9387 0x2a8e4548a1b1159 0x2a8e5518a471131)) (q (w 0x3a606c2df059d 0x16c18080250386 0x44c5d041c380c6 0x223418e88729a9f) (w 0x2b635880ac9aab 0xd4280856111b9 0x3c05781711ab7 0x33142a08d129abb))) (q (q (w 0xa1c1898d0711ba 0x17040a387d304c2 0x33126afc0230bea 0x246ae88dd0ac6) (w 0x8418889fd1abe 0x17bc2fa83d50742 0x356e0648d5a9abb 0x344a6afccc519a9)) (q (w 0x40407b809b050e 0x5c46ad8d5f0a82 0xf7c2e0800f02e6 0xf542df831113fa) (w 0x2469188dc9ab7 0xf542f78d5d1ab6 0xd8c2c74d5b8bea 0x97c130831306ca)))) (q (q (q (w 0x305e2ad8c1686c7 0x33be007817119de 0xf746ad836300aa 0x16fc5f1831113fa) (w 0x8c2f785f507aa 0x46c37743638742 0xf746adc1c50b0e 0x344a6b0c5f51abb)) (q (w 0xd40ba885515aa 0x35842a0855b0ab2 0x17042df836319b6 0x27f42fa83d50bde) (w 0x2b566af85f486c7 0x20cc3be87070331 0x170448586cf1ac3 0x18c456a854111aa))) (q (q (w 0x1d40074ad586c6 0x158401a8ac51ac7 0xf5466284c70ac6 0x32a44304ac58bea) (w 0x53456288551953 0xe84011836315aa 0xd8e511800e829b 0x3144562cc951a25)) (q (w 0x242c00783630286 0xa1c13c8ac486c7 0x16fc1b187d90096 0x4d40ef82608097) (w 0x325452742798286 0x16bc13c87d3050e 0x13ec485804b0c62 0x33145de84a51896))))) (q (q (q (q (w 0x17d41ea85ef0b82 0x13e45de404b829a 0x96a025c14d0096 0x161c377836d06d6) (w 0x33bc0a184fd038a 0x9e61ee83d5001e 0x4d21b1c45714b9 0x1974108800f0286)) (q (w 0x16bc1b1819d0ab2 0x18c02d802504f2 0x17bc0258d410e56 0x17d40a6839b07ba) (w 0x5d466f404b99b6 0x15042ad8559006a 0x17bc2fa85c11aba 0xa14044827c84f3))) (q (q (w 0x6742a08cdf0113 0x1cac13c85bf06c6 0x17bc2e0804b1a82 0x5342fa83dd07aa) (w 0x2432025c0ad01f6 0x33d46ad414d9922 0x9e61cf8ce319b2 0x3c32e81670b7d)) (q (w 0x11c018802f078e 0x14042558d0d098a 0xd8e29f8898808f 0x9e42808a9f008d) (w 0xe7401085ed0442 0x115e03d8bc4808f 0xdca27dc4ff10d1 0x2ef418a84fb045e)))) (q (q (q (w 0xd422b8d13050e 0x1bb42e085630ac2 0xe7402388cb0a82 0x11462b404784f2) (w 0x4d222bcbc51402 0x17c012813f0372 0x1584691803502c6 0x12ac64c84c30ac6)) (q (w 0x9e402383d50736 0x6e61558a82808f 0xb546758cad1149 0x220435f8d1909ae) (w 0x1c1c41088e519fa 0x242c36788331062 0x5ac2df86310372 0x155c4868035078e))) (q (q (w 0x6742a0855b0ab2 0x17b41108cf10b82 0x13fe1ce84290373 0x3c2c781650119) (w 0x2f1422b80450dde 0x155c261404587ba 0x115e0a2825a811b 0x181c3688d591139)) (q (w 0x242c69587eb1066 0xdac01284571a72 0xfac377811906da 0x17040ce81c50b0e) (w 0x32741cd83dd19e2 0xb84647436d8bc6 0x1afc44c8909018a 0x20d44108d010ffe))))))) (q (q (q (q (q (q (w 0x243469c86cf1062 0x12ac022836d0a82 0x11c2b784ff0bc6 0x127467885c109ca) (w 0x1504261404584f2 0x340441886cf008f 0xe742f18d391932 0x140c2178d410e7a)) (q (w 0x2b407d804b008a 0x242428388ae808b 0x4d2025c8991102 0x159c44140ad827e) (w 0x159c44f42799136 0x9e613c8637110e 0xdb644c894f1101 0x11227fc80d12fa))) (q (q (w 0x2afc44c40458d62 0x48e091869c8a0f 0x21322d7c0690755 0x29763368a0194e2) (w 0x2e6a022c6ad0089 0xf742c34a7181a6 0x2b161d48966957f 0x6da56ac2e71119)) (q (w 0x6de16782cd03f6 0x2e6e16580e7014d 0x22d2628c29f04b5 0x9e43674b5796ae) (w 0x40407c850084f3 0x226c18d88b098af 0x225c2888890991f 0x24bc4494cd99146)))) (q (q (q (w 0x24be44e88971136 0x21b2024c049001d 0x74a66fc89d031e 0x19b433580c5082e) (w 0x184c5508a450c6a 0x227c0c7886e83a7 0x33ae2ab8cc4948b 0x323a691c6130cd9)) (q (w 0x34ae3698d490c7a 0x28b65db8a2d15ad 0x2b5e30a8b570d9d 0x23ba587cb0f148d) (w 0xd25abc8df09a2 0x281c4464d5980ee 0x356e360853f10b6 0x22a2531c15914c5))) (q (q (w 0x224a6aec8a709a2 0x291a6b2c89109a2 0x1d726b3c75d13ba 0xaec12d4c139826) (w 0x22f43b288ce9ad3 0x293464747659622 0xc42278d0c9623 0x18dc5bd4d6b890a)) (q (w 0x227c42d888d113a 0x216242dc83f1136 0x21ac41d885d0f7a 0x216c0c7853f10de) (w 0x216e2ab819c8f7b 0x2b6c5f1831304b5 0x217601182a310a6 0x1ac4437ccfd19b9))))) (q (q (q (q (w 0x3ec2e083a110ba 0x1141cf85df0bd6 0x1f2c5618cd896f7 0x26ec3588a2d19ba) (w 0x326c40f47cb8de6 0x1ac44868c9f1a12 0x332c12d854105aa 0x214c62b814f17c6)) (q (w 0x2b0e15a8311133a 0x25f4440894f10e1 0x326e412881f0fc2 0x327e440832319b9) (w 0x28b469c8c9b197d 0x1f2c56186b119e2 0x3ec2e08b7b0046 0x17ac2f283a113fa))) (q (q (w 0x1f2e022839f0bbe 0x150466f8b111201 0x9fc0a78a9f0a02 0x170415786b104fa) (w 0x1ef63de8a2c953f 0x1ac4516c5c1153e 0x8418889fd01f6 0x177c2f585e50742)) (q (w 0x2a7e3e58045073e 0x2a7c561c6e909d1 0x336c0228cf513fa 0x1141cf85eb0f96) (w 0x1f8464f8870873f 0x35045de47cb9066 0x9fc3de4a9f873e 0x7142c3869f010a)))) (q (q (q (w 0x17043588a2d09fa 0xe7c3958d4101f6 0x1142f58a9f07ba 0x2b0c1cf872b00be) (w 0x13f60228d4107ba 0x2b6c00783131945 0x16c448047bd80b6 0xafc35249018d62)) (q (w 0x1ef448086e9145b 0x17c4214819d0a82 0x350427e8221073a 0x13f6022839f0e56) (w 0x163c3dec0910d49 0x13f469786e50852 0x1141cf872b1a82 0x1ffc52e890889fb))) (q (q (w 0x33bc318882f106a 0x33c442e805b15b6 0x1cac358819d0a82 0x21761578bdc80b7) (w 0x2264480c18f10d1 0x2a7e2ec85e114bb 0x216c2ac83c700b6 0x8841ce8429033a)) (q (w 0x13f42ef85d90bc2 0xe7c07d85c11a82 0x1504662405b808a 0x34e43e58aa3105e) (w 0x1bcc4dd85c10d62 0x336c02d80450bd6 0x67602285eb00b6 0x96c0ee81e10385)))))) (q (q (q (q (q (w 0xad42558063004a 0xe7c1cd8301008a 0xd4462541c3833a 0xc043ec81c3094a) (w 0xe6c02285eb056a 0x17ac66d819d073e 0x2ef20cec05b008a 0x17c20e1c39d085e)) (q (w 0x11ba1a8c6f31466 0x2141b8446f992a 0xf2411784c709fb 0x350c2b18561006a) (w 0xafc25586b108de 0x70c18a83510be2 0x8841ce8021085e 0x1141cf80fb033a))) (q (q (w 0x18f4650419d80b6 0x1f2c5518751105e 0x294c18988f6862b 0x6c449743519a5e) (w 0x1f2e3588089029e 0x223443989db1125 0x1f2c0d88cb5112e 0x1f8443847cb8d62)) (q (w 0x1ec41781b11066 0x15842a083c9098e 0x12ac35887cb1a86 0x1f660d88d028f97) (w 0x1f2c42dc6e715dd 0x884010842f06a2 0x6742f285e71a5e 0x1141cf80fb0b82)))) (q (q (q (w 0x174c283419d80b6 0x336c2ef81c28443 0xe7c02d819d0bc2 0x293a02dc6ad008a) (w 0x21344578ca50536 0xc74457419d9216 0xbcc65641c39102 0x22bc18e8cdc86a3)) (q (w 0x1ad402d439f9102 0x1f2e1738aa08ba7 0x220a446c7230c11 0x221a497c8b1063a) (w 0x90c44049db987a 0x2c4669c8a389587 0x2dee22c845d0b7d 0x2a5e3d78635152d))) (q (q (w 0x22ca61ecad9149d 0x1b3a64dc885063a 0x2b6434e4ca19a72 0x33660b182189997) (w 0x337665a88331a99 0x20c44108d091219 0x2132677cd390d9e 0x1b3a681c8811462)) (q (w 0x221265bcd39196e 0x1a2a6a0c8b313b2 0x22a26b6c44f08ba 0xa4c4204d6f89ae) (w 0x2302420c9350522 0x2392460c4db09ba 0x35c6461893589ae 0x35ce45789d91101))))) (q (q (q (q (w 0x1b4c6a087af13b5 0x1a2c10385be9aeb 0x34ac36746538ca6 0xa1c1528d129a57) (w 0x17042f9823b06e2 0x156449683769aef 0x32e4689492d8dd6 0x35dc2ee8cb9850e)) (q (w 0x32e26bccb930b82 0x24b45c98d790bd2 0x13ea496c5410b82 0x293c2638bbd00f6) (w 0x35c448544fb9216 0x2cbe597890a9727 0x6725c9c5571725 0x2e4c2ed85e9197a))) (q (q (w 0x2e4e35885410b82 0x53c4428a4d1105 0x311443481a5051a 0x2ef404380851aee) (w 0x344c14384ab098e 0x158c01a8c211216 0x17cc11d88cb0ac2 0x1ac42a08389001a)) (q (w 0x17746a348838b82 0x234a441c3991106 0x22ee46088bb09be 0x355a441c8831216) (w 0x24c458d8d53177a 0x34ac14388330e0e 0xd662a0890b06b2 0x158c49b86530069)))) (q (q (q (w 0x2cba329c3890ac2 0xd642ee8653026e 0x3ec2e088830de2 0x2e4c2e986b50d62) (w 0x21408a836686b3 0x336c2a0890b19ca 0x158c263892d127e 0xe2407d830119aa)) (q (w 0xe5c1ca83dd07be 0x6742e085e919b6 0x2e4c1ac85db0bd2 0x1ad42a085d30b82) (w 0x12140dc419d8d62 0x15642fa86b10732 0x235425a890a8373 0x33520dcc5570372))) (q (q (w 0x6e62ab81b9072e 0x20841b982d51a11 0x13ec5278831050e 0x242c45d890b0d9e) (w 0x5ac2df86310416 0x232c2b08563006a 0xe242e085ed0bea 0xd663768541121a)) (q (w 0x6e41ac839719c5 0x174c07d86b1033a 0x161a0cec6ad0d6a 0x67406381b985ee) (w 0xbde2e9800b0716 0xd6606484ab0fe9 0xd6462b898b1195 0xe2c35a83890a02)))))))) (q (q (q (q (q (q (q (w 0x12d61cb8d5e86cf 0x174c0ce82f706ce 0xc4641858685ef 0x1ad400580c706b2) (w 0x31c55f838b0a02 0x232a1acc00b0716 0x12d41ac83890986 0x6762e9819d05ee)) (q (w 0xbde367863d1a81 0x17042f285d91969 0x2bbc2ec8d2b1066 0xd662ab85410dca) (w 0xd621b3c7bd0955 0xd66358819d0d6a 0x12d62f386e71a4d 0x24fc65a88331a55))) (q (q (w 0x15041c485c11386 0x12d42ec85e70bca 0x174c35883590d6a 0x35a466d4359833a) (w 0x13ee1198376896b 0x22ba329c2d519dd 0x242448388690f96 0x1ef64188821121a)) (q (w 0x1f2e650885d1ae9 0x32fa42ec5e1196d 0x1f844108bb719e2 0x170465088331062) (w 0x220e1c4800d11c6 0x3022460c5e108dd 0x117432e48cb855a 0x24c62b18d30925b)))) (q (q (q (w 0x29144478c97112d 0x33c40d88c3f19be 0x24c42e08bbd112f 0x336a498c9311182) (w 0xe5c4984937933a 0x3232498cc170712 0x214c66d4a458ac2 0x220c3b285df02f2)) (q (w 0x17ac3b24883801a 0x24b44988a451106 0x163a496c541182e 0x74c484436786ce) (w 0x24342e08d0914ce 0x20c441a88210ffe 0x12742a084e50f96 0x12141b386e90ade))) (q (q (w 0x24b401983970732 0x1f2e5de8a5c86cf 0x194c15f822f09f9 0x1f2c2f08a330de6) (w 0xd9c2b584ab098e 0xbc01985410712 0x2b6c52e4367925a 0xc4c6b48a9e89fb)) (q (w 0x8c2f8814709fa 0x194e2e083a310ba 0x1ef43f08a0b10a5 0x241469c8ca11066) (w 0x15042e084fd073e 0x194c2f585df193a 0xd9c2a0800d0aae 0x33c4607822089fb))))) (q (q (q (q (w 0x88418984b48443 0x88601185f1028e 0x232c25accfd1981 0x21ba110c3a30442) (w 0x17ac2ef84c700f6 0xd9c27e856b0442 0x17044968033005e 0x6741c4800d01f6)) (q (w 0xd642a085d30d62 0xa1418a42218d6a 0x34340178c5702f2 0x170426181b910b6) (w 0x1ad400580c70712 0x17642f3838b001a 0x179c2ec886e86b3 0x315c0bc82850b82))) (q (q (w 0x17641ac87f5005e 0x1ad428085e50bce 0x161a1acc38b001a 0x24dc47143679ad6) (w 0xc40178c570cba 0x29d227ec5f11a1a 0x2bc06480cb003e 0xd9c46084fc815f)) (q (w 0xe241cb84c30732 0x3435a800b018e 0x161a064c3590716 0x238a063c0c719ea) (w 0x17042f88897133a 0x2f1464a84b48197 0x315c32e898b0196 0x32e3fa8031005e)))) (q (q (q (w 0x3254057802f1105 0x177c662865919b6 0x32406380cb0bd6 0x88428086b506b2) (w 0xe240ce86b10d5a 0x174c005800d0716 0x31e27c80af81f6 0x32646284dd11ad)) (q (w 0xe8a065c5e50745 0x4dc02240fb8bbe 0x116057851f0d6a 0x11409bc73d0985) (w 0x11605780c7085e 0xc520ceca530fb1 0x67466d87d30546 0x3426186b10d6a))) (q (q (w 0x17942f38d2f0e7a 0x1294063842f0b82 0x11602280af0a3e 0x1ad402d839708dd) (w 0x11439e84c30d62 0x2bc28f80c7085e 0x6765038868808b 0x10bc1d180c71abd)) (q (w 0x1b42110c045015e 0x34e468088310b62 0x198c56d865a862b 0x34044188ca1192a) (w 0x1ad43588503062a 0x88466285eb0196 0x114057842f0746 0x2092022c6ad018e)))))) (q (q (q (q (q (w 0x248435e8ca91a5a 0x176c2f18cf11216 0x130c67d85c10746 0x1ac435a805b0712) (w 0x31c057842f0a06 0x130c46e405b808a 0x148c063842f0e7a 0x16e057805b0a52)) (q (w 0x225c065c6f313c1 0x1f4a110c6b50d62 0x1ad41108897056a 0x147c261800d0d62) (w 0x1cf41ce84a50a52 0x177c2ec85e101f6 0x10bc063804500b6 0x246a02dc5c1015e))) (q (q (w 0x75448a40af83aa 0x1b4455e80af1722 0x46c0dc40c783a2 0x1c1c4be80c681f7) (w 0x31e56c8ccb101a 0x129a0dcc2ed0d81 0xcc427d41d18a3e 0xc5629085248443)) (q (w 0x161a1acc2b3159d 0xe3a1b3c58506d6 0x277c368438b876e 0x90c4ad8afc8747) (w 0x1a2a237c159162a 0x1c8c303447388e6 0x12d63ff8a6a894b 0x24ba27ccd390da1)))) (q (q (q (w 0x1b4c36789db0c6e 0x13f628f8bbc89f7 0xb2a0abc1570321 0x19c20c8c2df048a) (w 0x1f844bd4501844e 0x10ee21d84450ffa 0x20d2292c073001d 0x2c4c33545d38fda)) (q (w 0x229a329c91711fa 0x9fa32dc891148e 0x11ac48147bd85b6 0x9241d5446b9116) (w 0x12ec3da812710d2 0x7fc22280ef0c0a 0x18f450a897b187a 0x20543f1880f09ca))) (q (q (w 0x32742b789051996 0x49e2e08907018e 0x49c142807b1929 0x30f41cf80c7062e) (w 0x241450a814f0c7a 0x332c48388150fc6 0x18f468140c78b82 0x32bc40a87e3193a)) (q (w 0xf443c84127920a 0x18fc5c8844501de 0x20343f1897d12f6 0xa6434e8a4f102a) (w 0x18fe31e884d10d2 0x18fa023c3a5008d 0x24140938265193a 0x293c02385a2824f))))) (q (q (q (q (w 0x170409389068c7f 0x1832063c0c7068a 0x1ab40634127836a 0x6d636f86ca818f) (w 0x1f8c3c088150331 0x46c63f41998fca 0x34f23c0c6eb0c1b 0x23540cc8a150b3e)) (q (w 0x18fc27e8c948333 0x1a7452788150fc6 0xc0421880448c7f 0xa6c4578cad1272) (w 0x32742e081990c7e 0x116426863d018e 0x111425d8383075d 0x1160228904818f))) (q (q (w 0x241a0cccbdb1711 0xbbc5ec4045808a 0x12ee26888d48707 0x1b02022c6b10089) (w 0x203c41082eb17be 0x10d231fc8190e16 0xbac36044358a42 0x15244a386fb0a2e)) (q (w 0xb6c1d847cb8a8e 0xec614e83bb076e 0xe2a02bc057001d 0xccc01a4405880a) (w 0xc7c0cc47d98662 0x1f965c185788333 0xdea022c0451215 0x229a3fac2bd0236)))) (q (q (q (w 0x1f22429c8a509ba 0x354a42ec0450bd2 0x147c07d84fd1652 0x3bc26f860481f7) (w 0x275c5c881ff088a 0x1f8c4be8a1512f6 0x23e2441c815101a 0x135c26f88e501f6)) (q (w 0x230c48388830d3a 0x327442e8905194a 0x17a42e084e50d62 0x3ee4858541008a) (w 0x23e242ecb0716c9 0x25ec1d284df011a 0x241c36788330fc2 0x33744828ca51186))) (q (q (w 0x3ec02285e90b82 0x218a022c90b0d62 0xd2207dc893048a 0x3a441c2d7052e) (w 0x69244bcbeb100e 0xdda460c2b1028a 0x1b2a462c2f50662 0x15f2465c627060a)) (q (w 0x1d1a2bec2330c9e 0x50c3a4464f848a 0x4544d941bd837a 0x1d2637086cb06f6) (w 0xf5e2c283d70985 0x33e06680cf04b9 0x12ec28183d711c9 0x22bc44c86371ace))))))) (q (q (q (q (q (q (w 0x17b435a8909121a 0x241402286ef1216 0xf5c2ab8d3e87af 0x7140e843d79216) (w 0xa5c52741c58a3e 0x242445788690c6e 0x150427e89050b82 0x242c2f683d7038a)) (q (w 0x338c0e2c0450dde 0x18400983b287af 0xc7c1fc87ca8ddf 0x1ffc4be8bd30da2) (w 0x203c40a880d1042 0x21a4377888087f3 0x1a746238d19050e 0x23e44868c9507f2))) (q (q (w 0xecc64c43f98c6e 0x220443480610026 0x293c1438291052e 0x2414457863707f2) (w 0x17040e283d71212 0x11448585ed0bde 0xece67581d0838b 0xdb21ebc16318e1)) (q (w 0x2fac00743f98d6a 0xdb42618807076e 0x18dc36883170d6a 0xac42ab89051212) (w 0x17041d988d51ac2 0x10dc11780348ddf 0x2c8418b860506e2 0x25f44a986d117a2)))) (q (q (q (w 0x1a74091880d05aa 0x341402680790486 0x26d404e809b1102 0x139415e811b0026) (w 0x1bbc43484b30ade 0x241448486370b82 0x17041d98cec8ddf 0xecc4da8d048767)) (q (w 0x293c419877d0e0e 0x18dc2e086ef0d9e 0x2c321d9c9051212 0x1ffc25d849d03a6) (w 0xf740e841d39042 0x134446a851f0b0e 0x1bbe08d854111ca 0x74e41881d31069))) (q (q (w 0x242c0e283b30ddd 0x1bbe02285ef0bda 0x239437781d30d9d 0x241448686370766) (w 0x1704272856f1212 0x11448585ed0bde 0x320465641d3838a 0x206a1d9c939177a)) (q (w 0xecc46a46ef8d62 0x23e40e2890b09b6 0x1dac28047cb83a6 0x1012280c02d08ca) (w 0xa9444b8907198a 0x2f440fa88811a46 0x15042a483170a02 0x2abc3678b190da2))))) (q (q (q (q (w 0x20843ff897d070e 0x17044078815101a 0x241431b834502fe 0x2172202c90d1212) (w 0x28ac03d8b29021e 0x101434e8d050026 0x17bc2e087cb10d2 0x714022890b0bda)) (q (w 0x74c49381d311f2 0x30dc62540459216 0x15842b189be838b 0x74e5948b0b1636) (w 0x2ac2022c6ad0089 0x101615b805d022e 0x1406458829710d5 0x2e422f6caf115fd))) (q (q (w 0x154007476b943e 0x217664882768f97 0xde229fc53f0d7d 0x4642c54897857a) (w 0x208442e890c91c7 0x22bc5e588989207 0x6760ce88ae922f 0x259a0dec2fb0379)) (q (w 0xdc2496ca6312b6 0xac41af4931846a 0x3d407f809a86bf 0x226416c88ae926f) (w 0x267616b812292cf 0x1d8a432c59110c9 0xa5c457476396a2 0x236a4edc869136b)))) (q (q (q (w 0x18f446c49df89a2 0x3ce07988909417 0x22ca50fc4cd0089 0x22744288885125a) (w 0x179c2e089c2925b 0x29cc3da49c3808a 0x16c424483a90fbe 0x32744728ca51966)) (q (w 0x2d6a1d4c8c311aa 0x21a42d8897b0fc2 0xa1c4868907115e 0x130c4dd83a50d4a) (w 0x17942e089c30752 0xea64828045143e 0x1614253867b00b5 0x23e21d4c3a90a3e))) (q (q (w 0x235433dc8c309b2 0x241c2d88b909387 0x217450fc81f12fa 0x6c2522c90d10bb) (w 0x170444c8c9f1376 0xea61d480450bce 0x25ec4638b291259 0xe9413b88250fc2)) (q (w 0x18f4551492d8986 0x9dc40f897d0ea2 0x21742538503125a 0x32742f385e50b82) (w 0x16c02286e50dce 0x23ba3a8c3a90cf2 0x25ec4eb83a50986 0x22e452388330fc2)))))) (q (q (q (q (q (w 0x228c48d88cd1986 0x32742f285c10ea2 0x241402283a90dce 0x18415d80f08753) (w 0xea635883a881e3 0x32444728a9d17ed 0x1ac4484890711f2 0x327a3a8c90d0752)) (q (w 0x230a42ec5c11376 0x21742f5891b899e 0x329460f88af0dd2 0x33c444c88d511ca) (w 0x1d441d480450d62 0x78c1304751921a 0xec4457426183c2 0x327c2618c1f0102))) (q (q (w 0x17c435884c519e2 0x23e21d8c3a90b82 0x307c5df88af15b6 0x230c3588cf1120e) (w 0x235431b83b10bd6 0x1141d488991212 0x18221d8c90d0ea2 0x1c8c41a8aa10592)) (q (w 0x17143ef87e31042 0x16c49c42c98b22 0xec41d486b10c52 0x171631b89088763) (w 0x241a3a8c637123d 0x242446188f9096a 0x33c448686bd104e 0xea41d88a5c896b)))) (q (q (q (w 0x24b626788e490bb 0x53425a4a639186 0x21742f583a90d62 0xb24472414d808a) (w 0x34e448389091186 0xb26486889919e2 0x243444c8a1f0a7d 0xea43588cf10cc6)) (q (w 0x5360a680450762 0x17ac1d486b10591 0x2942164c04510ba 0x226444085c50646) (w 0x130c35883a5193a 0x5341d485c10592 0x12d602d84a6829b 0x74402d86b10c51))) (q (q (w 0x2a242d3485d99b6 0x20943b987e104ae 0x169e44c86bd05be 0x247c466875108d5) (w 0x21a411a85a71146 0x28cc0438a5f0de6 0x312c0268b290586 0x74425384ad0a06)) (q (w 0x18a464e8cf100b6 0xea42e085f10d62 0x130c1d284c50762 0xb26022814d0592) (w 0xea416485eb10b9 0x2414022814d0762 0xb2636d89ba829b 0x53203fc07f1765))))) (q (q (q (q (w 0x1734426414d8d5a 0xec615f8cda8753 0xb0c353446b856a 0x17360a6896c8b4f) (w 0x17341d8814d12d5 0xec43588a448763 0x2bc441843b1920a 0x1d4624486150b9b)) (q (w 0x75242ec28916d9 0x1a5c0ea4187830e 0x247e0a686a6919b 0x247c15d82c314b9) (w 0x4e416643b18762 0x1df40ea41398e3e 0x1b940a686a0923f 0xa8c351496b8762))) (q (q (w 0x17143778c1e8d47 0x241444c88af12d6 0xad415f89008ddf 0x1bbc44c86e90d52) (w 0x24344b583b1029a 0xec616186a8829b 0x1b4410d86111155 0x209441983491796)) (q (w 0x1bbe18d82d90f32 0x212a24ac4951421 0x1ab40a6484b8b8e 0x109e213862c829b) (w 0x2ffa0dbc03b036d 0x7ac24c48ab857a 0x25ae14e89f68933 0x129a4b6c3351841)))) (q (q (q (w 0x1b844654a118a52 0x287e0ba8b629197 0x1f3a522c2451819 0x8d446046278c4e) (w 0x74e15081d28f9f 0x2552460c24517e9 0x15fc2be49558542 0x1612880048afb)) (q (w 0x11ba528c3c30985 0x17ac1d8446f852a 0x70617e81c094d7 0xa539c2b718f9) (w 0x2403f4a758ade 0x24762ca891c80ff 0x17b238bc6430e2d 0xa5409e45ed8c6e))) (q (q (w 0x1d34027825504ae 0x1d3640887190dea 0x242a544c4811565 0x1d444774a9d829a) (w 0x128412a47519172 0x17362e68ad69547 0x15ac08080f71581 0x2ace00985eb159a)) (q (w 0x1a363468a650d0d 0x9440d88ab30ec9 0x4e2532ca9d1132 0x107441888210f0a) (w 0x304c18d8c150c2a 0x91445388df05ae 0x237e30a88a48273 0x1b942f2848113e5))))))))) (q (q (q (q (q (q (q (q (w 0x184446f85cd13e7 0x20c4267853f006a 0x1d443a387b5103e 0x14fe244824504a2) (w 0x95c38c81210df9 0x1234250871f0596 0x1a5c4108785091e 0x185441988310ee6)) (q (w 0xc6c16b85190a36 0x14fc45488ef1826 0x9142b784e50272 0x8cc19a8a70891b) (w 0x26c039803500ca 0x179c00a8a59013a 0x264c08d82c1135e 0x94424680658dd2))) (q (q (w 0x123e535818e866b 0x122426785ed1191 0x1ba419a848f11ca 0x15642a0848d11aa) (w 0x1ab454e8a650ab6 0x179c1d843359132 0xcd619a89048763 0x1df401cc03915f9)) (q (w 0x243445786ef0fb6 0x179435482870d26 0x14643a6448d8dca 0x200c16f83830e3e) (w 0x94448685b1115e 0x1e142ca85930d26 0x20cc41887731042 0x15bc09c848d15ae)))) (q (q (q (w 0x4e453184e50a82 0x123627285410ade 0x64438e87670255 0x20c441087850e3e) (w 0x305436985190a36 0x24540f78c8f1826 0x4e424680351162 0x156c2b7854109ca)) (q (w 0x4e635686930ab2 0x123615f85eb0d51 0x944032848f831e 0x4e446a8a630dd2) (w 0xcd444c85590ab6 0x3272032ca9d14ca 0x81c0be41398d62 0x2b9219ac1af0356))) (q (q (w 0x27cc43b453f8496 0x222c60a84cf0c22 0x122429f8875006a 0x1a8c2f28a62899f) (w 0x156c2a086e5099e 0x133e46a814d0ab2 0xb642e6c6b11a11 0x2b5c4188821115e)) (q (w 0x5342a084cf121a 0x21a435688e50272 0x1b9415d86a88273 0x12fc2d08272899f) (w 0x179426742738d22 0x4e609c8898899f 0x235447284cf1235 0x16a403585ae899f))))) (q (q (q (q (w 0x1f143f0815904e6 0x20cc42685c50efa 0x170429f85670b2a 0x1224374848d0d52) (w 0x239444088d514c6 0xd448281ef056a 0x15643318541099e 0x255a035c14d0ab6)) (q (w 0x179435342738486 0xc7414488cc899f 0x17ac2d345a18486 0xa2401c85a08b5f) (w 0x34e436a40398486 0x21342e3839e8bdb 0x230a348c9051212 0x241447c890d1806))) (q (q (w 0x93c37e46a39212 0x894319862a8dab 0x213448689070b8e 0x1b02315c905115e) (w 0x26fc140401b8036 0x17b45468c9a8c67 0x28322f6c5ed125e 0xc7443486ef8512)) (q (w 0xa24147883a8e9b 0x57e0af897a8ea3 0x2352401c3391811 0x1fc66846a38d46) (w 0x74e0e9807b055e 0x1a9c0e983db098d 0x1a8a0e9c07b055e 0x22ba351c6ad0d62)))) (q (q (q (w 0x1df43a6c8810e9a 0x952466c5ed1066 0xaec35348df893e 0xbdc49786d292af) (w 0x52e0a5833485ef 0x1dc43da8aa30d81 0xc741448b6d1042 0x169a4f9c24305ce)) (q (w 0x240c4184a0d8bce 0x5342a086b11a56 0x6b2481c6ad0d6a 0x29c61188a6582d2) (w 0x1ec15786331635 0x2a760be81ac8c67 0x335a505ca0b11ad 0x245442b888b02b2))) (q (q (w 0x144458886bc90af 0x216c351485790ae 0x74c42b46a39206 0x11ac4af86a70b82) (w 0x1ab446a88f919e2 0x240c35886a3135e 0x2bb435a814d0a82 0x33c4315890883a7)) (q (w 0x18ae5c1834a88d7 0x1a82351c6310745 0xdea42bca330be2 0x1ac44c4903819a) (w 0x1ad4032813910d2 0x1a3a032c1d30d32 0x277435f406b83c6 0x245616a81398da6)))))) (q (q (q (q (q (w 0xea646183a91209 0x18224eec6db1219 0x1ad40a64aa38b22 0x1960e980650aae) (w 0x53601a82ad1005 0x74e2db845b0b75 0x200e2dd8a1d0b69 0x16ec2da82150cb9)) (q (w 0x2af656188689567 0x1b4255fc6dd1331 0x19722e9c6070ba6 0x25842db4ac1842e) (w 0x1f324b0c803137e 0xf142614ac38582 0x83410885b6959f 0x82c10385b6841b))) (q (q (w 0x116422e85b48423 0x28f651e86ce95cb 0x25da501ca030069 0x28041a44aff8dce) (w 0x33e067811c961b 0x1a82588c2bb0f99 0x30045414b138db6 0x2e9258cc16d055a)) (q (w 0x1de46374b2f8cae 0x16c353477984da 0xaec0e282bb1272 0xd20e2cbbd00c2) (w 0x23b4235420b8416 0x5260e3814888d7 0x22020e3c16b0b71 0x65c0f64b518526)))) (q (q (q (w 0x230a0cbc23506e2 0x208468441ed8b9e 0x2b144284b5b901e 0x231e48788e9118e) (w 0x8dc0d781e90d11 0x2d960308262958b 0x217a2e4c5c91185 0x6ba5c4c8a5052e)) (q (w 0x9fa5c9c237028a 0xdac52c4ba58542 0xaf454a4bb786ca 0x2efe24c8c40952b) (w 0x29c245fc013117d 0x69a5e2c2ab0026 0x8b42f48163027e 0x8b62ed8044834f))) (q (q (w 0x2f4e0b580130351 0xdca5eccc4f0d39 0x71a5efc3770122 0x193c40641c78bc6) (w 0x2fd62e489048c9f 0x23fe47d85c311fd 0x22045fbc291115d 0x7b60f6890a97ff)) (q (w 0x20744264c039212 0x2e92604c909103b 0xa6c4264ba580ee 0x29c1674c0d915e) (w 0x305e55e87b4981f 0x225a55dcabb1155 0x1db43dc4897821e 0x1e2a610c46d044e))))) (q (q (q (q (w 0x2cc0c5478b8c36 0x7ac1bb40dd81ba 0x1ad444c4c3d83ca 0x38406f826c987f) (w 0x23fc26d893281bf 0xc744c08d1884db 0x24ce36f8ba891ff 0x281c0ea8b4f1055)) (q (w 0x13124c0c2e7063a 0x312404e4af595ea 0x16325a7c0630576 0x1472620c45108ba) (w 0x3002623c719092e 0x2432625ca8302da 0x2c04148f191e2 0x5940d543cb8796))) (q (q (w 0x315e00780830282 0x5f4019802f0795 0x27c64f880348797 0x31c61808c7b0049) (w 0xf9c1f281150852 0x31f615e80131562 0x8bc0d689bf06e1 0x5f263fc033005e)) (q (w 0x31fc0d6837104f6 0x5ac11781ac98ff 0xc04498802482d7 0xf9c1f284291903) (w 0x3c55883b900ba 0x307403880ff021e 0x1c62f182bd0026 0x11444e289c10105)))) (q (q (q (w 0xef463e83e700aa 0x178c0b58071006a 0x31fa038c2bd0026 0xe541808025046a) (w 0xeec60249c59a42 0x5044f7803518ae 0x8bc53249ef801a 0xed41db80350106)) (q (w 0x27bc69089c507ca 0x18402a805d010a 0x20e03882bd0026 0x5a41e5807516bd) (w 0x8bc45581ad0282 0x31f403882bd0026 0x941cd8cd48797 0x240398335028a))) (q (q (w 0xed42268c5707d2 0x26a41e580350776 0x20c5588c7d022a 0x20e03882bd0026) (w 0x1e45f389a919a9 0x324a041c083021e 0xed60a083358606 0x11ec1f189fd0b0d)) (q (w 0x122c24488e08797 0x20c2f58cd487cb 0x2ef4217835e8913 0xd7e2448061095a) (w 0x242c670855d0795 0x5041eb803511aa 0x17464083951a42 0x1e415e80131562))))))) (q (q (q (q (q (q (w 0xecc0418ce90bd6 0x24ec00743cb86be 0x5f43e780248913 0xcc244800d072a) (w 0x3c0a083d68913 0x122401a8c71072a 0x4c1e58085022a 0x1ec03a8071057a)) (q (w 0x96a1e5c35f00f2 0xeec1f184710602 0x3c0a083d7006a 0x1740428c808913) (w 0x454638493b857a 0x321415e893b1562 0xf2c24483b707c6 0x1e403a82bd0026))) (q (q (w 0x112c20543cb86be 0x102e67a838f0842 0x174225c1151561 0x83c0be493b857a) (w 0xc0401281450f9e 0xedc20583e3072a 0x17ac0228013001a 0x1ec1d980710106)) (q (w 0x3382205c93b06be 0x242c32c845f0aba 0xc441eb803511aa 0x12240a08cf519d2) (w 0x4c314840b001e 0x1e403a85e9057a 0x17ac038835f0766 0xd0a188c3cb0106)))) (q (q (q (w 0x10041c5440b8d66 0x504012800f072a 0x8bc10981a50f9e 0x1ec15e80130816) (w 0xd7c03c80751276 0x92188c3cb0622 0x5f41f187cf072a 0x1fd20bec033089e)) (q (w 0xd42b4822f0dc6 0x1e403d801302fa 0xed400783b70606 0xd7c49d831100ea) (w 0x1c404185eb008a 0xed400783b70986 0x1c61af80750622 0xd2041c4c70ad5))) (q (q (w 0x20a0bec14107ae 0x1c454a810f13f2 0x15ac0be8b5f0026 0xaf404c805513f2) (w 0x1c454a810f0026 0x2b342f58ce28107 0x26403089f90106 0x20e0388013057a)) (q (w 0x26403089f911b9 0xc460388013057a 0x2edc1b78ca31539 0xc442f58c5914d6) (w 0x2a5408782bd0026 0x22aa188c03300e2 0x11c40128145046a 0x4c2f183bd07ce))))) (q (q (q (q (w 0x1c44f583111276 0x2d7c26443118106 0xc44087817d15da 0x1544fc80610106) (w 0x2a5400982bd0132 0x2aec0d6407180e2 0x22aa041c2bd0026 0x8ec15e8c871536)) (q (w 0x65a0bec01300e2 0x7a40ee81e7126e 0x22ac01a810f02fa 0xaf40b5823b190e) (w 0x2d541b6417d8026 0xc462f08b18832f 0xc2c1afc39b0961 0xdbe47b80610d92))) (q (q (w 0x520c3c2e7030d 0x1b64350438b87b6 0x13121dac5e7072b 0x115c01243cb8ec2) (w 0x1cf436284a687af 0x1aac46644018046 0x131c26180670a82 0x1b42200c6dd0802)) (q (w 0x130c1d285a3125e 0x1f8c41985ed0a82 0x1d3469c877f0efa 0xf2c03386ab193a) (w 0x1b742008539094e 0x67c14144018b82 0x25242b48a37067e 0xf2c22c88091422)))) (q (q (q (w 0x100403d8b29127e 0x17ac34f85e114e6 0x28cc36d86dd076a 0x29fc6aa86d08507) (w 0xa0e14185a6876b 0x10541e5c0b705e1 0x24e2200c6bd0d82 0x2d1a205c7ab0736)) (q (w 0x260a22bc8c115aa 0x157c262445f8bce 0x15ae37286a08913 0x17b645c8509114d) (w 0x235232cc3e5150d 0x18c41da469f8a12 0x19641f288ce8d8b 0x21d45dd888a87cb))) (q (q (w 0x1d3658b88f88cb3 0x16623b0c5d912ad 0x9f23bfc8330efa 0xd23e7c1731802) (w 0x10bc29e4809989a 0x71449c8bbd1117 0x2f044eb48b9969e 0x24be4ca869c919b)) (q (w 0x258a246c6e90919 0x24ee4b88b7300f2 0x33a4a4cb771595 0xaec51b8b1b01ea) (w 0x27436e8ad2819f 0x2d3c03088b90132 0x317c1b846dd8576 0x200c08084c69307)))))) (q (q (q (q (q (w 0x404401499595ca 0x280c00749c58982 0x3a4ebc07900ea 0xadc03c807513de) (w 0x85423149ef8026 0xefc2da85bb1296 0x28462968a8e93f3 0x69654c87930349)) (q (w 0x12aa3c9c3bf0991 0x1bca532c4ad085e 0x29ae35286a70bce 0x124e24985970f69) (w 0x252411c47b1045 0x61a53fc05f022e 0x61e18e82890486 0x2a12543c5410acd))) (q (q (w 0xf9a547c23b0bd2 0x75254dc4810bd2 0x440ab4a9d852e 0x135c03483ab0dea) (w 0x164c2d481530e12 0x1a4c137826b01d6 0x20543f185cb0b4a 0x20344a981590526)) (q (w 0x191422285a88023 0x5645fc4069939a 0xbb435f40eb8526 0xe2c26441578c32) (w 0x33c585807b033e 0x10c4253419f92ae 0x9be15a898484d7 0x21ea1d5c6e90d51)))) (q (q (q (w 0xaf44d04445973a 0xacc18183748b4b 0x1b3c10186d28e13 0x268603c89708407) (w 0x1ec51480f7180d 0x3aa514c0131652 0x1ea24adcb1512b6 0x1ea65de8939085e)) (q (w 0x19ba4f7c3b713dd 0x4bc0bb4abb80c2 0x2a6e0098a9a82ef 0x1662569cb350b31) (w 0x25f44a98567097a 0x203c3d98bc2897b 0x159256ac80d12fa 0x131403a80791406))) (q (q (w 0x9203ac9e90986 0x129c255839b00c6 0x2cd61508b1a9633 0x2d1e449824b10f5) (w 0x29f25afc1db047d 0x118c2654b77877a 0x5b42ee8774976f 0x2f0608d8a949777)) (q (w 0x1acc30781330ee9 0x8c31086890842 0xe4c47041338c96 0x1086477889311d6) (w 0x23be406897d0a0d 0xac4564830107ad 0x10c421984a687af 0xb6c6334bc387ae))))) (q (q (q (q (w 0x6545d785b6980f 0x25825d7c37b06ea 0x197262bc0f51862 0x8bc0ca85b703a6) (w 0x1abc5d78c5706e6 0x74e19a83030562 0x10c41c785650ec9 0x3c31684270fea)) (q (w 0x1540f481410342 0x1c418189f704b6 0x1565e181d30562 0x21460081a106f5) (w 0x3194633896b18a2 0xac4181805502da 0x3443a440558d86 0x8ec37089b313aa))) (q (q (w 0x152068c3030562 0x23ca02ac0d10d56 0x2cc447c40d18a12 0x6862a185668283) (w 0x51a0e9cae51005 0x2654261422f83d2 0xe3e27f869c866b 0x18e03185310955)) (q (w 0x109e26389c50985 0x13fe1e184c30aba 0xee4298c39707c1 0x1ac41c6860e8cbb) (w 0x1d2637588e2871b 0x238e32383250da1 0x23e24cac5431475 0x136446149c58a86)))) (q (q (q (w 0xf2e1e584f295cb 0xd0601880330681 0x35e02f80d70955 0x2f9255cc6551571) (w 0x1d0435e4b3181a2 0x2c2c4e5819e975f 0x1bca0cfc2af1636 0x272e35386a50bca)) (q (w 0x8fa628c5e10b4d 0x315e1ba837b0412 0x97202cc059001d 0xc0c4d9867d1206) (w 0x2e1602e8b849207 0x1b2a21cc4390039 0x14bc0da4c658dc6 0x31f62a58614836b))) (q (q (w 0x30a263fc2331911 0x9f2182c533060a 0x1cc0584ba39746 0xb4c35a8a69138e) (w 0xdc45d1801f03b6 0x1a241b4868480e7 0x46c375837a938f 0x9dc16c8bb49747)) (q (w 0x2ed645788990b62 0xefc4a5845d084d 0x81c3434c298bbe 0x199c4794c81842a) (w 0x210c65888468ccf 0xbc32f4c8390a2 0x122c46a4c858062 0x11bc57d4c8791e6)))))))) (q (q (q (q (q (q (q (w 0x213444088af120a 0x17642f385c110d2 0x1abc44c4395872a 0x1b644f0839488df) (w 0x7c29d88ca872b 0x134c4724afb8046 0xe5436c8aee9913 0x31521cac6d915ee)) (q (w 0x150c54643f387e6 0x187417489aa8db3 0x269619189a49357 0x260262ac6e911f1) (w 0x18ec0c54981852a 0x1b441a680bd0a9e 0x25f438589d9134e 0x62e18e881f1056))) (q (q (w 0x16d2507c637141d 0x30a44e04c8d8786 0x30a662880649383 0x1b3a2dcc9630b71) (w 0x26a44614c8f8e2e 0x1a9c15f86f29923 0x324e35686a18d42 0x13448686b508ad)) (q (w 0x22041218c930e56 0xae415f82ad10d2 0x30a467886a7050e 0x290448842b98d5a) (w 0x327469c88c3119a 0x11c4bd445799e2 0x285c4888047951a 0x33c469c88c30ca6)))) (q (q (q (w 0x207c3f087ff12fa 0x140c35e8825104e 0x2d0c22b88e5094e 0x1ab40e888f919e2) (w 0xae42e085eb00b6 0x314461486ad0c52 0x194e2f3856a8573 0x2dc447d49118572)) (q (w 0x29060308974942f 0x25825a1c2b90be1 0x130453d4b718206 0x9ec63145658aca) (w 0x2b9c19b85bb03a6 0x2ca4081863284f7 0x15922ddc93f078a 0x2ca449f85bb100e))) (q (q (w 0x2cec0c34565855e 0xb9c55545bb940e 0x2724129480783aa 0x1b742c18a3e9393) (w 0x2702555c2bb177a 0x177c35449c18bbe 0x24dc02f811c8d53 0x24de13f809b0132)) (q (w 0x192601380290c91 0x24fc49b838b0d4d 0x272a1c5c07b055e 0x1ec59a8c6d13da) (w 0x102c47a4937855e 0x247e48f8b9e8817 0x25a24cac5051329 0x2aac4f0496980c2))))) (q (q (q (q (w 0x92078c01501e2 0x33c6684aab969e 0x1ec157801500fe 0x2aa6554872480ff) (w 0x161a59dc20918bd 0xc5c1ba4b9f8236 0xdec59d837498c7 0x1b3c56b8cd29677)) (q (w 0x2506009894095af 0x2c2004c0090161 0xdc007400b8016 0x3e054800e806f) (w 0x256a054c52f1265 0x2d0c02240b18b96 0x11ae35c846a9267 0x1de248ec6931239))) (q (q (w 0xa2448f47798486 0x1fe2b2807e923f 0x256e43284e70d79 0x1214226855d0985) (w 0x12161528c4a889b 0x28a25a1c00f06b5 0xc7c3684a298556 0x29da625c63b063f)) (q (w 0x191c18f4a778642 0x157c03c87929927 0x2ca40b48462992f 0xa9c1bc4c9b9616) (w 0xab45354c9f8236 0x2361df808c9947 0xc4a4d1c5511345 0x941b5811d0db6)))) (q (q (q (w 0x79c5a78a3f00ee 0x25a447b80150132 0x1f346288af700c2 0x15044a5411d8546) (w 0xdae15787cc8627 0x169251fc6db15e5 0x1b4a658c11b0dd6 0x2a7265ac54f0642)) (q (w 0x2a944974cb7863a 0x2a96121828d05de 0x2c821d3c645074d 0x224a65cc28d0486) (w 0x19145b44cbf89ae 0x3e400549cd939a 0x3e40044b698092 0x25fc4c840f996d2))) (q (q (w 0x176c23b86849323 0x330611c802496d3 0xc041ba83730232 0x23344724cc38dd6) (w 0x1b9465288f9019e 0x33e4828c9d19e2 0x541d488c30d4a 0x21a420f8cc5899e)) (q (w 0xa3c14a890b1102 0x33c442688af0536 0xb6c59a4cd1850e 0xa6442d890a99a7) (w 0x3344678884d10d2 0x33445298cf099ab 0x285c5f24cd799aa 0x12a418b85031866)))))) (q (q (q (q (q (w 0xc045f1839b04fa 0x23d403082d505fe 0x135446188d512d2 0xa4c44084d709a2) (w 0x335466b890b109a 0x23941438cd1121a 0x35b44f585f28953 0xd4c12d4a17956a)) (q (w 0x4bc669807b142e 0x285e5858b3516fe 0x4bc50b835704b5 0x12a459a8b0b16fe) (w 0x33441438cf10c22 0x335c48582931102 0x131a254ccd5109a 0x3344254807b15ce))) (q (q (w 0x335c48582931102 0xd5c47a88dd109a 0x335467882870dd6 0x11ca1abccd119ae) (w 0x1eea1a9c30106a6 0x2da4461835311ea 0xa1c30882db06ae 0x334466a8a6912c6)) (q (w 0x335c48582931102 0xd4e67884a9109a 0x2ddc1abc4d71185 0x2cd45ee88e5006a) (w 0x12a4534896306a6 0x335c48582931102 0xa1c668884d19aa 0xc543a4435399e2)))) (q (q (q (w 0x10d40e58315804a 0xff418a44358dd6 0x11e469985590396 0x141447c43158dd6) (w 0x11ce30c895887fb 0x190448344a9920e 0x1eee03d89648e93 0x275a50bc9630d11)) (q (w 0x120a4ebc3c3078a 0x157c68e4b7f8856 0xf142628ba7006a 0x334619a83bf1186) (w 0x334666885a71215 0x1a1a3ddc2ab0f75 0x33564b180350466 0x335e375855d0abe))) (q (q (w 0x33764b18c8d06fd 0x184440d8cd70985 0x335466b8c0a99c7 0x18443758ce3078a) (w 0x1ad44794cd79036 0x258c5c58cd499c7 0x12041ab4b8b8dd6 0x239440d89931216)) (q (w 0x8e46194cd599ae 0x3354347858f19cb 0x206c5c581130dd6 0xe2c4724cd58c22) (w 0x329447c839f119a 0x1b9c2e085e71186 0x1a9435384cf0dca 0x206c20f8905193a))))) (q (q (q (q (w 0x242c234839e8717 0x1f7c4f08c16919b 0x1b9c4d783a91462 0x213440d8ca5119a) (w 0xe2c0328c87193a 0x233648288811216 0x2fa452980cf13c1 0x2ecc51b8099019a)) (q (w 0x1ec50680150752 0xe2c461881b0d72 0x22040e1891e819b 0xaec43480cf915e) (w 0x220446681590582 0x2336426890b120a 0x28f42a08b290ccd 0x3344964a37994a))) (q (q (w 0x235440d89af1186 0x3312066c2af0716 0x33451b88ed08be 0x235403288f30a12) (w 0x206c35c82af0716 0x16844ab8868819b 0x22bc1c58065190e 0x233420385e70586)) (q (w 0x206c64e80cd1102 0x107c40d40cd8d32 0x15d4627438b819a 0xa8c20f445f8b82) (w 0x29d4506881a883f 0x1a1c55a865e8aeb 0xf041cc83fa8bcf 0x2fac040837f006a)))) (q (q (q (w 0xf5c4b682a5131a 0x71c1ec8688854b 0xd44b1820914e2 0x176c541896501fe) (w 0x1844155816d189a 0x20466e41c79036 0x176c1df8a2112e2 0x258c53e42099036)) (q (w 0x14921fdc0771036 0xef41dc80771406 0xfee40d85db07f6 0x23941b5849b11f1) (w 0xabc354436b8412 0x140c5da449b8dca 0x44419d821b0b0e 0x16cc4df868916e2))) (q (q (w 0x184413f828105b6 0xfec0e383530bb6 0x1ae440d836b0902 0x22642fd81908d53) (w 0x2f9440f8783120e 0x40c2c385031ab6 0x22bc43482e70222 0x30b401a45fb862e)) (q (w 0xcec2fd48cd92c6 0x12042ed8611119a 0x124c0c645fb9036 0x1dcc4dc879705ba) (w 0x185c0ea8245169a 0x241c44c85b1176a 0xb4a0c6c8af05ce 0x76c0f1818d0156))))))) (q (q (q (q (w 0xd4344821b047a 0xa1401b81750b66 0xa9c43485fb14f6 0xdac24086a90542) (w 0x213440d85db0c22 0x239435c81c706a6 0xde46183fb0412 0x63613a833b0b71)) (q (w 0xd6c04980571809 0xa140ba80350156 0x6362ed8a21031a 0x6360c68c6d04fd) (w 0x71c16d85fb19b5 0x52410d8bb483b7 0x3c2c380250a06 0x23541cd835b01fa))) (q (q (w 0xf841f3809309a2 0xd449284810222 0xabc0ba830f1216 0x76c13f8285054e) (w 0x1ae40e383530c22 0x176c510820911ca 0x3e40d83fb031a 0x3c3e582a10fa5)) (q (w 0x206c2ed8a21038e 0x12ea007c8c3006e 0x82447284810cba 0x135447c881b0bb6) (w 0xde10488e51216 0x226419d82af04fd 0xdc20f849b0362 0x176c00783b91006)))) (q (q (q (w 0x230c1fd81c71036 0x3c3288b76801f 0x242a007c81b1186 0x24e007803789ae) (w 0x338a0a4c81b162e 0x208457f819d0a0a 0x15d450d88991062 0x21a42ec863111f2)) (q (w 0x52440d8093083e 0xa142d984c68127 0x23e42ba88990676 0x20420f88690912) (w 0x206c4b1809311ca 0x242c26f800e8293 0x3344426418d8292 0x1b4441987070baa))) (q (w 0xa041428287062e 0x18c400785ad0b66 0x258c04988e50102 0x132c40d81491216) (w 0x2040c688f90abe 0x206c4b1809311ca 0x127 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,123156577083445),(2,131945355190313),(3,222655534088210),(4,981874339568910491),(5,981891931754954907),(7,8634116658623696183368),(8,113945723106197227126054953),(13,37782326334113491792052244),(14,29017208394613598349262876),(22,222656339492894),(27,16643711049),(28,93696363170068034386059317),(34,136355080093915),(35,14094924879185377558631),(36,106663500800151),(37,72542633564371649588830312),(42,9335119981415266427049),(43,117111008805013),(44,873797844385112213),(45,129758010237125),(49,123709353795741),(50,136904634491092),(52,14094924818162213576742),(53,77380144848956864553525421),(54,1315105519970877477),(56,110513872085161),(57,4868256207162478308274349630881952),(58,1085495069049077975),(62,968380583385489559),(63,616561847343072620913706328232),(65,574473698879504701157432213673),(68,104465886920853),(70,1040455223679312073),(73,8818597636551845322861),(79,27505866598602031528951835),(80,1342130966160039973),(84,9335137992517187444937),(85,873801142920011931),(86,779216205366214819),(87,1039945803959908796348131377205),(88,4464594007626648838185),(93,4612100382032457539620),(94,11806208975238511067165),(99,1468225710895726663),(100,1035944475950522470),(101,9298280541413258559669),(102,1121524965511766125),(103,864791192402305062),(104,119855156797525),(107,14295736477),(110,432388448268328987),(111,11437233557518980227103),(114,1270064574820999191),(116,7018411948854286449054533474811925),(117,11437526317883642535977),(120,9187437925391364694184),(121,954865387798429759),(124,119857237680279),(125,963872586918969395),(132,2877980331165824040988),(142,9187518997331751395509),(143,435612607472192712366031549903601534386215),(145,36573843236356631646584852),(147,7342970122034726864140270297251879),(149,1342132618984276011),(150,1153045214564942017),(153,8892389116999288594608),(155,1049460773398085829),(156,563009333357953084),(160,15034171487),(165,4706088536082561941140490478174344),(166,9187406393047214530718),(168,1396151622304079907),(169,13208364209916566904867),(170,10183012602437211217941),(171,1711436585058607149),(175,481942341646073918),(176,126941232931663381042520114),(181,70126220802706440843501704),(184,1071983718196175011),(187,819750800968704165),(190,72846340961476386118705321),(192,117111679975573),(193,92367097372725),(195,562985691240636436),(197,943344465632048608203529183280),(199,131952670105653),(200,11585118262331840045098),(201,15827743316089871400992),(203,1720507014755860662),(204,940872211925049781172407099436),(206,1711473423597674588),(207,75263897380735173489254581),(208,1720428390076866615),(210,594269254085536595229594140808),(211,72845197051657589330616483),(216,123157383282747),(217,1878059874593038386),(218,9335137998564702724284),(219,52178243255081260601996605983754985491),(220,1711436584051974189),(222,77682376290324982141395107),(223,102266259726501),(224,869297544702107805),(225,12886392895),(226,136903896244405),(229,77380144857966262831554733),(232,123709756711108),(233,1044962122109862046),(234,15495828007607733780533),(246,136352864542825),(250,210014304608303),(252,36574175502958530512158776),(254,1013432526134689950),(257,25636356143),(261,131405465395358),(262,127558852403371),(263,8707723493685574607012),(264,127558852419759),(272,77380144655277889911382176),(278,1117025214377189577),(279,130303403532450),(288,1080969476504428716),(304,99517682000020),(309,130306893586637),(310,8855473106454410371177),(311,139104932602037),(313,37782916801080429493280821),(315,1711473424000327772),(316,14094393462680987287646),(317,8560329699925608095927),(321,1139547609352544425),(338,64987621986560912378994857),(348,1121528264315855017),(354,614082641869839596455638401188),(356,1139547610023387317),(365,113262651236535),(366,11363613216609780801565),(370,11363487112521276825641),(376,32946032777861764011687964),(378,112163139592379),(379,14094366441083625717854),(384,112163139592373),(386,633901773564549400996802396320),(389,139101912670389),(392,136904701305001),(393,127008023060575),(394,596759038729696996054756016321),(399,210014103412783),(410,127558852731078),(414,9445818463005819003055),(415,14429970591),(416,113812339941562),(424,117110941900981),(425,1135035760232996921),(427,13422764119),(428,112163139526828),(429,873787398487720084),(431,990909029768831124),(433,864793395117137981),(435,8302034753246813757629),(438,210019204644974),(439,9482766001495927759029),(447,968380584794800279),(449,1711436583582212125),(451,1711436585461260333),(453,1121524962424758381),(454,8781713157804114108586),(455,6863008517079970938936),(457,1697925786579460155),(458,16980582641),(463,8634112159975696826472),(465,563010433809350718),(467,13208337187768711635017),(468,126457260343401),(469,1121523865665151160),(472,140754200436905),(473,14295769269),(474,1720480623255535726),(483,1049456374747553989),(485,470968908456795714128652305448048821485620),(488,34638576132137),(491,959378883769442473),(498,119861130461267),(502,228706539601976),(503,1711436584387567645),(505,32342123319908009335046172),(507,27203708975719462916685852),(508,210021419237486),(510,123153691680859),(512,940872212183290680807919091739),(513,1058459725174702275),(514,1013420429225042077),(515,136905372475561),(517,959377234099372213),(528,113950556738675721029238870),(531,1044962121573056710),(538,40047821170881968580181671188417249473),(540,29017208385605849338707996),(541,34156139382775537094877263),(542,25636249679),(546,14094276342697295568950),(548,4132561623149539852316),(549,7416460413525734695060),(550,8855450583508270547144),(555,623994323983120700668149243991),(559,633898146602645627223493517417),(561,123710025162926),(562,34155733437280435375947804),(563,111225344864161332294426697),(564,16711614569),(565,72544183289037726044979325),(567,2072634),(569,309517956997884121699099852828),(578,1044962120096473257),(582,1121520015763841193),(583,77380440014859398977904693),(586,213860850753570),(587,218259165700130),(588,15906611389),(594,15385080012813586153546),(596,579393721339162456438645964828),(602,1062977619929817301),(605,14228070487),(606,15237402463685363302455),(614,16711950529),(615,136905372541112),(625,111225787599531549472956457),(628,1153045214430625985),(636,1720507014756220990),(637,14094393462681389940830),(638,123709756711093),(639,1044962122244219075),(640,8486367063999016386617),(643,14094393464880010543198),(647,12765570287955625025562),(649,13577600837514064363600),(654,29017651170518961221894172),(658,106664910143639),(664,8560248631284561658051),(665,139103322218668),(668,139103053717676),(671,441404446032224311),(690,136904701567159),(691,210013029621815),(693,136905372795105),(696,37782510959185164251922488),(702,72846451614928575923609761),(716,1396148323836420118),(719,968373432599519271),(720,4612127416275209478197),(722,9445818439365110866080),(723,16712007849),(725,1612347497383510054),(727,16711753897),(728,12886425663),(733,14020484831463728406581),(734,596759038729728527849284485295),(738,16107036775),(740,109959283810407),(742,1711499814493986876),(745,4058770143806306730046),(746,1693419985244192809),(755,633898146602663654818626011310),(758,9298113881829974696000),(766,7261696920056801952941164018335840),(768,8892344074404200194208),(770,29017724957496355705962526),(774,9445818456959444656321),(778,210013029670971),(785,132507057873052),(787,9335137999663073337517),(788,138554573168874),(789,115464221982172324964007967),(793,1121514518541164702),(799,13909408017268712341533),(804,13503521126143666995231),(806,132507192090782),(807,1697910941091848245),(809,136905372737705),(812,9298023806544864845878),(813,14094267341000699396180),(814,8560329698827103183043),(817,136904298733751),(819,14631485535),(820,210014305083454),(823,139103322153108),(829,15034024021),(831,959377233696596001),(838,633898146676441619514552549552),(840,8855491124150113058984),(843,231453774987314),(847,116556621914203),(848,9298280541413795692713),(849,1076429037666795582),(866,1720506462181474486),(874,1787965339641208866),(875,1720433887635169342),(876,1720433888440623195),(878,77682671397713160158224520),(887,11437274093764252966934),(890,213859441066002),(891,4612231013362907709496),(892,1044945627757707433),(893,216059135492124),(894,218257487577106),(895,220456510832658),(896,220457182003228),(897,224855362748446),(898,309507981736482249234144673822),(899,3449209),(900,9445872482560639410336),(901,3547457),(902,8634112120937798942776),(903,1139534415615500477),(904,210014103625807),(905,77380144848956864553558189),(906,25637150814),(907,114852565049366588005195806),(908,217708402933788),(909,220457316237342),(910,222656205258780),(911,114859537981652103437107245),(912,213860246470686),(913,3416427),(914,217708537167902),(915,1004412131264159927),(916,233103042428978),(917,123709756711060),(919,2367765),(920,3252501),(922,51509836397080758508655971241354838034),(924,3186971),(925,3219739),(926,128106796474565),(928,14056842373115293614154),(930,1076486768202145989),(931,227055728476210),(932,15704383567),(933,3219749),(934,136905372786784),(936,810740296265965623),(938,3252519),(939,23576045938032805247467550),(940,1035950523265114309),(941,1013428126611857544),(942,1711436584052072507),(943,3186987),(944,136905372786869),(945,1346600480524247074),(946,123159665344712),(949,32342565996738579257557024),(950,3350833),(952,3416373),(953,3449141),(954,1085496718383702182),(955,945901049773373126954203963448),(956,309504657153562303408113975318),(958,3449143),(959,1724911096634466326),(960,1085491220154228929),(961,3383611),(962,3416379),(963,210013633863759),(964,968384434159337630),(965,1711436585461522509),(966,115463853794963155640057911),(968,23576414949485369715179550),(969,1040453574143320214),(973,15975173135897138233376),(974,3383643),(976,9445746396615687774357),(977,3252549),(978,1080967826297438376),(979,3187015),(980,1135024216569479349),(981,112162871140533),(983,210014305083486),(984,846777897163497635),(985,3416411),(986,229254751731762),(989,127008022913193),(990,927847638459932822),(991,3416405),(992,3449173),(994,3449175),(996,14228717689),(997,106664775925909),(998,136904701452472),(999,1044962119492493475),(1001,828761848514101396),(1002,68010010358603125854814358),(1003,3514721),(1004,113262651236539),(1005,16711622710),(1006,1693419987928547369),(1008,3449191),(1009,3481959),(1010,115465402717925824784891935),(1012,981901273375367252),(1014,3481963),(1017,3187055),(1018,9445746381770938777769),(1019,33854018603831621241389086),(1023,3481969),(1024,8892235968219987648678),(1026,1765463286167887918),(1027,37781330218940710731005988),(1028,8892371085554523357342),(1029,123159933067357),(1032,213310356422684),(1033,5192891128091365998975964708921504),(1037,131957099831405),(1038,136350717059177),(1040,3416445),(1041,8301994212603360493704),(1044,1765463285496799278),(1046,3137905),(1047,1720480623255535710),(1054,11364045560524539576340),(1056,864791195288543289),(1060,28714792440736857998065692),(1061,8264898011888731611232),(1065,954873085051215936),(1066,9150666026737168875640),(1067,1153058409912516808),(1069,16712081601),(1070,125736217632641193607602226),(1072,8855392020768249675860),(1074,13355951675504417628234),(1079,8634112156677161943144),(1080,886435798775119776138411180090),(1086,111225640025578958186094633),(1089,96718529974004236287385648),(1093,9298167940976811221148),(1094,15385080012813586153514),(1099,9445602264932790116511),(1109,8560194579841018044580),(1116,9298280532616427249800),(1117,123159531028601),(1119,70126184003807081819349161),(1120,4612172439626495467540),(1122,77378779596215884910551200),(1123,7261682063566814304858785549402167),(1125,1139543211641413805),(1134,136354475983060),(1135,93090424430650735255265330),(1137,210013633601583),(1142,105565196886077),(1143,13909926024142915027038),(1144,1135030266031145053),(1146,117110606332085),(1147,136903493386421),(1151,544996035031212087),(1152,131953476304955),(1153,633901773564603450789400608949),(1160,1121524965176991913),(1162,851249056298287166),(1163,1711473424000327788),(1165,13422485589),(1166,983018086744087255410736029737),(1167,4611978786491718869030),(1168,1135043459902242940),(1169,123159665344633),(1170,15033376855),(1171,15034138745),(1172,131956831363177),(1173,136355549855849),(1175,4612231011163078885432),(1176,58337681405931763935813792),(1177,8855491125801930940616),(1178,14362288201),(1179,623997043365107950001159856309),(1180,14295793845),(1181,132506655056073),(1182,1693419987928932408),(1183,14430027959),(1184,905324141758120086),(1185,3121461),(1186,11363739320698083385380),(1187,215509513912350),(1188,37782916652443498103365680),(1189,127008492937417),(1190,1711436585125814325),(1191,210014103363639),(1192,14057387292175181996082),(1193,3383607),(1194,8302003217603054985397),(1195,16712007861),(1196,2878034374362090684444),(1197,7708211955759178689984393063948379),(1198,2231330007005962436526535677984809),(1199,136902688047273),(1200,1044962120968954014),(1201,132507192058014),(1203,105565599539261),(1204,117110270763172),(1205,1139516820879220884),(1206,106115154436265),(1207,4058562950183015301158),(1208,127008023060630),(1209,824258248953856148),(1210,8265006137315874209928),(1211,1153058409375342775),(1212,1711436584387829820),(1213,1612347497450889286),(1214,3383679),(1215,3137913),(1216,37782326356630940173090857),(1217,4868256207162478294758052183974048),(1218,139104932602040),(1219,139101912703165),(1220,77380144655277889710006432),(1221,986406529182982294),(1222,869299193969549462),(1223,14429634655),(1224,207264452141118),(1225,136904768757953),(1226,563010433809391707),(1227,1040453574143271062),(1228,1153058409308233897),(1229,120960574922947),(1230,299612923976714479634269749268),(1231,4464621031426389106729),(1232,127008023060639),(1233,210014304919631),(1234,4612122917622981779509),(1235,25636233278),(1236,136902688022697),(1237,37783101295548810526064685),(1238,120960574922953),(1239,136905372541121),(1240,544997684231520312),(1241,139104396091548),(1242,105561236906037),(1243,140754200043701),(1244,160950945671164982053787009060),(1245,140754199961781),(1246,140754200436967),(1247,113262516822174),(1248,136904701567177),(1249,15034122440),(1250,15033163867),(1251,72846562344937562891100349),(1252,37782326334113491792052260),(1253,9298280532615622033592),(1254,14094924818162213732431),(1255,136904768413877),(1256,1035941177416278213),(1257,11585118262331840045082),(1258,77380144655277889508679840),(1259,8892375605649576878231),(1260,210013029670967),(1261,105565196853305),(1262,141303956119676),(1263,1080980466922553431),(1264,17181909173),(1265,1720433888440361015),(1266,9482639886410763649160),(1267,122060220588191),(1268,1085495069049020623),(1269,999917328669417622),(1270,1013428127551529110),(1271,574469165813545554062840504471),(1272,574466444697343664533032648840),(1273,64984374931704242617376821),(1274,8781695141206379913374),(1275,1139516820946329748),(1276,1044962122244219081),(1277,9445602263833278406807),(1278,121510263562434),(1279,968387181864665239),(1280,105564391481393),(1282,70126220762173494508462216),(1283,1711436584052072501),(1284,9445602257235134111805),(1285,1053968770869878868),(1286,16712081577),(1287,34155954726157224149139494),(1288,8302034749398321799328),(1289,77378373745326066475860128),(1290,1612347497450889254),(1291,72846488539946319787458718),(1292,11437274092115052650518),(1294,131405465313438),(1295,8523364145387386757278),(1296,1044962120432017571),(1297,1071983718196240547),(1298,8892393620597372223599),(1299,111225344864161882050142249),(1300,8265109729455568773289),(1301,968380035038969992),(1302,140754200043689),(1303,3137847),(1304,108202919607636519910039593),(1305,17181909161),(1306,74962256302719313584382120),(1308,25569378398),(1309,563010433809367132),(1310,563010432869826620),(1311,1139547610426384585),(1312,67707705076186929725407368),(1313,14020088499304699224117),(1314,11585118260682169860122),(1315,210014103412795),(1316,544992735825215544),(1317,1071984270166532259),(1318,481942341646270502),(1319,544996035031449656),(1320,127008492937411),(1322,136905372786881),(1323,1711489362824798267),(1324,7896035225945421103240),(1325,11363464597822077575204),(1326,131953879056552),(1327,102266796671027),(1328,7084401006900703273116),(1329,14362935381),(1330,14295867540),(1331,8633941019887496151101),(1332,12953510047),(1333,9298280532615017988265),(1334,1004408282839204014),(1335,923343489412317364),(1336,72846340749794557503545480),(1337,139102516584617),(1338,92365486776373),(1339,210012559908895),(1340,210012559826975),(1341,1040435979809480854),(1343,1013427024684040328),(1344,1414163272303042586),(1345,1040435979876753577),(1346,72846562326919315621159088),(1347,210021686665271),(1348,8892375602350102462633),(1349,71637414930178279128506504),(1350,210013902397534),(1351,8892402623947866644649),(1352,122609372348577),(1353,1711436585126076507),(1354,905329639316258966),(1355,4169450608248966856752),(1356,12080996517),(1357,1085491218744918185),(1358,15495828038394260734005),(1359,1121524415823560884),(1360,1711436585461702716),(1361,13355938164705535516714),(1362,93091900341337607048175645),(1363,210013230915615),(1364,980542206960569807405618446366),(1365,9187437927590320767112),(1366,1711436584051974173),(1367,1711436584387518493),(1368,905324691513933972),(1369,8855491125252242129094),(1371,9445602263833815416989),(1372,1058472920455176358),(1373,139103322153141),(1374,12215287859),(1375,1139547610426122409),(1376,1080995317913600191),(1377,136904701452481),(1378,596759038582046463027678879880),(1379,96718234826099056934559785),(1380,959372835851509917),(1381,96718677547955176495046704),(1382,1044957722989633672),(1383,127008492937423),(1384,1085491220154286273),(1385,11437949651850568859703),(1386,113945280370823711748218962),(1387,14094393462681389973598),(1388,864790095776915513),(1389,136904298733749),(1390,32039412254177979615526942),(1391,1085496718316462281),(1392,2804193353771474206748),(1393,441402797100351538),(1394,13422567509),(1395,8523364145388058042551),(1396,14362091605),(1397,15034138709),(1398,15034138836),(1399,17181909185),(1400,1878054926186668085),(1401,140754200355017),(1402,122060220776622),(1403,17181909175),(1404,2878034383708946268188),(1405,76473450430195000831123629),(1406,11437274090465718059046),(1408,481941791286378546),(1409,14094708618988599263279),(1410,15435964527),(1411,869295345141883030),(1412,210022760693822),(1413,118209782390950),(1414,792339659780599829398416752696),(1415,176478998765627),(1416,136904701452469),(1417,139104932921569),(1418,13208350699117684908073),(1419,136905372786913),(1420,990909029500231852),(1421,118210252177591),(1422,7464813133368156222544847806677065),(1423,122060220784841),(1424,14094708618988599263263),(1425,8560329704875088339145),(1426,213862461562910),(1427,4464594008179357761592),(1428,14899929271),(1429,13422764129),(1430,109962438058089),(1431,1058473471284469929),(1432,8043343426569630105660),(1433,2072666),(1434,118210252169397),(1435,213860716535842),(1436,14228070497),(1437,633897842784581568847011946656),(1438,1720437187243630647),(1439,1085496718383702214),(1440,103366241099924),(1441,7158066371160651776148),(1442,14765694997),(1443,963872587053187123),(1444,115455957953430488042815518),(1445,136904701313193),(1446,96718677547956825762471984),(1447,1121513417351602312),(1448,100063678767145),(1449,14130768946152757174313),(1450,16108044399),(1451,1135024768069632121),(1452,105557210390581),(1453,1697989016618508348),(1454,2804103279580172009500),(1455,1080961229026320552),(1456,131407411994782),(1457,1040449724778659998),(1458,959370087072440484),(1459,127008023060663),(1460,77380144857966264375173321),(1461,11584848046354197815322),(1462,15348659377334850609202),(1463,1711436583985127484),(1465,1085498367583903945),(1466,8301904132363603337392),(1468,56080864968758),(1469,127008559980710),(1470,90069069184355891866329122),(1471,1008927826593300680),(1472,118210453528759),(1473,25635856415),(1474,995396684866625672),(1475,210012828524606),(1476,7379562419576443043897),(1477,72846488539946320928448670),(1478,1058472919313989790),(1479,1071983718196240559),(1480,210013902397502),(1481,72846340749793457857699976),(1482,1720437187243892823),(1483,968378385838825631),(1484,1139515721300426910),(1485,52177918696913520918137652931048202258),(1486,210014103625815),(1487,1013431976714698945),(1488,8892344074403931758752),(1489,8892344059559652294832),(1490,104465887043743),(1491,132506654728361),(1492,9445818456959444811977),(1493,1085494518890553545),(1494,8892371098751414689994),(1495,37782916783066031587999818),(1496,8892398125847408255189),(1499,1013428126947328150),(1500,77380144857966264442167465),(1501,1085496718316200105),(1502,14765695157),(1503,1067474619869798548),(1504,1013420430030348438),(1505,1067470222628659369),(1506,8892375589154754781353),(1507,11806407135271785529389),(1508,1720437187243679803),(1509,1711436585125814331),(1510,210013633626159),(1511,1040437629546848425),(1512,210014304657455),(1513,70126220838730839815954596),(1514,93696215424967663082061846),(1515,16712007863),(1516,1693479915003781176),(1517,1711436583582310429),(1518,1040435979876753583),(1519,9445602264933595480213),(1520,1720428390076915767),(1521,94569275646117),(1522,563010432735363132),(1523,959377233696596128),(1524,954862087989067925),(1525,855785096552456355),(1526,117110606307492),(1527,1711436585125765173),(1528,117110136447140),(1529,210013633912911),(1530,126457259958377),(1531,105561236906039),(1532,1396148323836420134),(1533,1044948926493917320),(1534,16040845503),(1535,105565331071033),(1536,8560329686730864517286),(1537,136355549610089),(1538,8560244123836442230920),(1539,8523323609692205654185),(1540,136355549347945),(1541,14899929247),(1542,105564391546937),(1543,52177918696913520918137652931182428178),(1544,8376912496917237589239450678476830),(1545,563001636642365499),(1546,563009333357977659),(1548,1004412131129745566),(1549,1071984270166646959),(1550,70126220762172394527023240),(1551,563010433809129531),(1552,15952379017738504635861429220750491688),(1553,864788446912536744),(1554,106663500832919),(1555,64983378735454023477297207),(1556,136903896236201),(1557,77380144848943669944123561),(1559,1711436585126027349),(1560,113812272791734),(1561,123709890928812),(1562,106115490029716),(1563,1067454278904684692),(1564,9298154414233064259749),(1565,136905372737737),(1566,9445800424966601416864),(1567,1794106),(1568,1153052911347556512),(1569,118210252169385),(1570,103915929772194),(1571,237712598167525897845615116316),(1572,959367887847694493),(1573,210014304739375),(1575,126455112474729),(1576,16711999657),(1577,115456548321307236879417374),(1578,141303955857504),(1579,633897842784581568847280406688),(1580,136902688039081),(1581,72846562344937562890952873),(1582,123709353722004),(1583,1080961229026295973),(1584,1878069771338784859),(1585,9445602263833815285823),(1586,9335115474518916210876),(1587,1040435979809628329),(1588,161083554103324),(1589,114855848934613173391769659),(1591,96718677547956825762471968),(1592,61662338072320388378099860),(1593,968380035508920486),(1594,14020088496006164389941),(1595,8855446054064213532768),(1596,860287595661549730),(1597,6936804533563641110676),(1598,1720425091273596987),(1599,77380144655275690619691168),(1600,9445818463007429484711),(1601,886435798184887008473612345384),(1602,131407344877727),(1603,14631469139),(1604,14362091593),(1605,1153045213423902880),(1606,1071984270166909123),(1607,945901042579061876714667155486),(1608,136901345747016),(1609,210013633650735),(1610,15034138719),(1611,1040455223410761887),(1612,16644833494),(1613,1013428125940752553),(1614,15705358435),(1615,9445746381771073052848),(1616,1720507014756221022),(1617,9298280532615017980073),(1618,15705358447),(1619,210022426263614),(1620,72543445338206685835362425),(1621,16980582593),(1622,117110941909173),(1623,13872771297529086025832),(1624,1085491218207981737),(1625,13208922725547043782760),(1626,210012828344351),(1627,15495828038394260676661),(1628,14094708654722727190559),(1629,139104932602039),(1630,1085491220020011201),(1631,963872582959439930),(1632,1085479673335783580),(1633,72846082585455016682127541),(1635,227055459852343),(1636,869298094457921700),(1637,13872816333525359730792),(1638,623996742056138889707432247420),(1639,1053968770869780564),(1640,8892375605649576632470),(1641,968387182535827637),(1642,579426064606504806225835696237),(1643,579426064606504807325347324013),(1644,71938096822548198619160739),(1645,123157786034344),(1647,8855491099960051826794),(1648,15033376853),(1649,1531994),(1650,8892344074954492879025),(1651,72846562344933714600403120),(1656,138554573144173),(1657,15034122361),(1659,117111680147637),(1660,1053958874460004458),(1663,72846488535439421625344175),(1665,108205576227017358930927714),(1666,100067638714425),(1667,7121267470700773654676),(1668,1711499815500619836),(1669,116561655308375),(1671,14130476207229041524756),(1672,968382784556425378),(1674,959373385405841557),(1675,990909029030469794),(1676,1693419987324641335),(1677,136905372475575),(1678,15033376841),(1679,15034024057),(1681,111225787599531549674766384),(1682,918837140468826260),(1684,98964167139383),(1685,14094366441083625750622),(1690,1121502422705283220),(1691,900825485100621888),(1692,131957100691567),(1693,105565600006207),(1694,14362288213),(1695,14363033721),(1697,67103500542410880850542748),(1698,549711574064356043685140840604),(1700,1053947878404079679),(1701,1720433888440361019),(1702,210022426263646),(1703,8892344074403931758751),(1704,210019607330910),(1708,113261980008599),(1710,963886881375723584),(1713,118210520432791),(1714,963886880973070394),(1715,563010432735387707),(1718,9445818463006825767088),(1719,963875881494323264),(1720,14362935417),(1721,210019607298142),(1722,14094393464880413196382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12a20a4c7490951 0x269c35d841d0c56 0x20844be870b04ee 0x203c40688190c7e) (w 0x2134457800f0baa 0x242a0c6c6b906a6 0x206c2ee818d0bb2 0x7bc0ba83390b6e)) (q (w 0x24fc57383170126 0xd408189e68127 0x24e49f83c50126 0x20344be898f0da5) (w 0x3c13f82870baa 0x204142816d109a 0x5d62b2890b0126 0x63650f807b0509))) (q (q (w 0x5d6049893f02ea 0x636049818d127d 0x15c4798b6f11a9 0x2264055835b0d6a) (w 0x21a445782e707a2 0x203c4108b3514d2 0x9fc143890b0baa 0x5d400785650102)) (q (w 0xa140b6884d14f6 0xf0c049818d0102 0x338c44c4093927e 0x63626988f882eb) (w 0x24c47284d30e99 0x6c20e3c81b001e 0x185c48341db962e 0x3c0e380368413)))) (q (q (q (w 0x2312007c09311ca 0x293c320889d0236 0x20344be82330ace 0xde40d86eb0d3a) (w 0x24e40d85db06ad 0x1b342a683f911e5 0x3c44089a7006e 0x170434e880d12fa)) (q (w 0x11fc35c85dd06a6 0xde40d861119fe 0x2a9443482b31985 0x33fc23f80370952) (w 0x3c44082090c22 0x1a74407877103de 0x206c2ee83530b82 0x176c4618d1d0d72))) (q (q (w 0x4646a140379036 0x10241bb86b50b02 0x11fc52888f30602 0x1bac67f85410a9e) (w 0x32e447c86d310d2 0x239401b8aa70656 0x20344be89530126 0x3c44086110d3a)) (q (w 0x1ae42ee83530b82 0xde40d82330066 0x12a4171816118a5 0x269c44c824b1642) (w 0x2034383897d12a6 0xdc18b83310d3a 0x166c104866103de 0xd4c2e0800f1102))))) (q (q (q (q (w 0xde35c881b0bba 0x269c58182e308e5 0x36c4be895302c2 0x1a741a1880d0e0e) (w 0x2264104824b062e 0xdc00789071102 0x206c2ee86b906a6 0xf1418a40938b82)) (q (w 0x2a9c47288f311f2 0x206c3088a790a9e 0x10d20e3c00f1102 0x9d623c831508a6) (w 0x1504308805b1a3a 0x25f44b183170da6 0x24c1998035101a 0x176c46180370d3a))) (q (q (w 0x206c2ee86b906a6 0x10942c542858b82 0x2eb4345840d06ba 0x199c375847914a2) (w 0x1b4c2a082850282 0x24c1998963006a 0x20344be8611062e 0x1ae41a980370d3a)) (q (w 0x24e2e0881b0bba 0x2eb420684250b09 0x15042a588e514a2 0xa1640d847911e6) (w 0xfac2488bad11c9 0x24bc05b84f509e6 0x1b4c19584a90a1a 0x82437582850406)))) (q (q (q (w 0x203c3d9800f1102 0xd4c34e880d12fa 0x1ae447985c10bba 0x2caa142c81b086e) (w 0xa1447c881b0bb6 0x1b443218906850b 0x1a0c2c6430f8652 0x143449782d506ee)) (q (w 0x1bac089830f0952 0x15042a1854d11f2 0x25f400788810412 0x17741a9869d101a) (w 0x23cc04985c11036 0xa1401a80db0d72 0x17e456e4093806e 0x13d427983850886))) (q (q (w 0xc56286892f016e 0x8241018a4f0292 0x20344be880f0f66 0x206c2ee83530d3a) (w 0x36c35c88f30b82 0x24c01b8285006a 0x24c2b38c3e8127 0xd4c34e880d12fa)) (q (w 0x22042e0881b0bba 0x30fa0a4c6b9001e 0x9d425488f907de 0x258c01a8437038e) (w 0x16c40788210412 0x25f4049830f0c22 0xd4c01b869d101a 0x22042e0881b0bba)))))) (q (q (q (q (q (w 0x5242a086b9001e 0x92c1718160806f 0x52635a88990646 0x524254864107f1) (w 0x1c1c104803701b6 0x20344be8093061e 0x206c2ee83530d3a 0x1ae400788810b82)) (q (w 0x32b445d4037920e 0x23945b988c28127 0x52640d84d509be 0x184401b8b8b11f2) (w 0x34fa0b0c81b12c6 0xde01b8cd719aa 0x135c472855f1815 0x23944d088c2838f))) (q (q (w 0xdc47c84d509be 0x26844b1403782c2 0x137c0a488e51186 0x23920a4c81b09aa) (w 0x71c26b8035159e 0x23ca0b0c14911f2 0x2e1c46a81c789fa 0x230c5b988e509a2)) (q (w 0x80448f886902c2 0x52447c881b03de 0x22bc44089d90a82 0x3c0e186d10c62) (w 0x13f446a4161806e 0x2dcc43488c309ba 0x3b447288f30ef2 0x12a453b854f1706)))) (q (q (q (w 0xa44104881b02c2 0x27644d3814911f2 0x1b4431888af1102 0x3b601b800f0386) (w 0x175408582290699 0x258c2de803482c3 0x12041df894b0abe 0x23cc1f984f084eb)) (q (w 0x54427e8907092a 0x31bc11486bb10d2 0x2354085834d0696 0x9d447284d10aa2) (w 0x12a421b81611186 0x23e440d86610c22 0x20c43d9877d0292 0x20cc3838d190b82))) (q (q (w 0x1bec3b487431022 0x20e43858209178e 0x70c440829101da 0x54601b88af001e) (w 0x1aec34a84f319c5 0x38c06e80df1132 0x86c1a68acb0692 0x23e430884810d12)) (q (w 0x20c43d9877d0292 0x20cc3838d190b82 0xa4407688390e16 0x22bc00781c31102) (w 0x36c4b18029006e 0x3342014c81b02a2 0x2394426833513ae 0xa4440d84d70baa))))) (q (q (q (q (w 0x3c4408d190b82 0x200206dc037115e 0x213415b8a890b66 0x86c10e88690d12) (w 0x1844085834d18de 0x8245e386fb0e86 0x22bc00788810522 0x23e440d8481006e)) (q (w 0x252a06fc0270292 0xa2071c2750aba 0x170406d88c301be 0x20e4383870b1a32) (w 0x22bc44080ed1066 0xa601b800f0386 0x2f9441c80bf0f35 0x21a205fc2eb0da2))) (q (q (w 0x12e447986ef09fa 0x1df44be89d9170e 0x86c05e87990f2a 0x235405f86310d12) (w 0x120407188e509a2 0x346406d85c11186 0x18440e180290c7e 0x3c44082911036)) (q (w 0x52447c8037115e 0xa44de890a8053 0x2f8467140379036 0x21a40d88b531132) (w 0x3144353884d0576 0x1b9c45788810bb2 0xdc37288f9001e 0x3e014890b1036)))) (q (q (q (w 0x230a014cc330259 0x1bac306803789ba 0x155c69e40bd9036 0x12a41a9831481b7) (w 0x18c40738443151e 0x1b4c101850f09e2 0x1ae44be879d0d9e 0x122c28482091036)) (q (w 0xa1c4c4835281bf 0x20345b7869d05aa 0x23cc01b80df103e 0x206c37586b901b6) (w 0x2f605e85410236 0x2ee422882170cbd 0x1704627845f0b4a 0x3c30880bd01b7))) (q (q (w 0x2f608d881b0dd6 0x11fc34e83011a51 0xd4419833d0e0e 0xb6c08186d31102) (w 0x16946b687f5062e 0x46c06d85410476 0x184440d800f0dd6 0xd40808a7e81bf)) (q (w 0x1a1c11c8233004a 0x120423c85f3002a 0x30ca071c6eb08fe 0x18c4071858f0396) (w 0x1ae406f8353149e 0x150405e88d50d32 0x3c375811b01b6 0xdda06dc6111036))))))) (q (q (q (q (q (q (w 0x1a1c2f382d5042e 0x1ae41a985f3125e 0x2fd434c881b0c22 0x34a449740df801e) (w 0xb6c16a83011102 0x2fd406f85a50fea 0x8c11c850308f2 0x1834014812d15a2)) (q (w 0x46c05e88d501b6 0x2f640d86eb001e 0x2ab206dc00f1209 0x120461540df8a1a) (w 0x3412071c6eb0476 0x2f449240e780e2 0x31c13487b481db 0x1c0c1f787ad0f22))) (q (q (w 0x25ec2a481ff1092 0x18645468a151722 0x1f8c4be8bf3120e 0x203c40a880d1042) (w 0x36c0078c9d0412 0xf3405e88f9068a 0x2f145668a90818f 0x22040a4cb291456)) (q (w 0xecc0098869051a 0x136c1a988d50bd2 0x23e440d80c70d3a 0x3b447286b9017a) (w 0x206c0098148818f 0x313c2e080ed11ca 0x1be20a4c0c7001e 0x2620a8c3b7072e)))) (q (q (q (w 0x544024816180ae 0x25bc191889905a6 0x287466c814f188a 0x2af40d688d5137e) (w 0x136c019802f1532 0x22ac0388013057a 0x52444080e70106 0x3b447280bd11f2)) (q (w 0x206c627823b0b82 0x12600780c7194a 0x12602480bd1a3d 0x242c05ec00f0199) (w 0x742024c049018f 0x1d6449f40cd80b6 0xa5c4348b291272 0xf3402488af001e))) (q (q (w 0x23d2073c0bd1216 0x2fd438640ed8542 0x2f448583cd001e 0x746190862a8293) (w 0x7fe05e89351215 0x181417b80e70291 0x1b0446a850d0a2e 0x82425482eb17b6)) (q (w 0x203c41081ff0966 0x327440a87e3074e 0x324c1e6800f17ea 0x2f4485880d12fa) (w 0x52606d8049115e 0x1b4c434854f038d 0x5244be8321153a 0x124457880d0e0e))))) (q (q (q (q (w 0x137446a84df11f2 0x22020a4c0bd1216 0x52434e8d1901ce 0x2fd40ff84dd11aa) (w 0x3c1e680bd1216 0x2ef205ec049115e 0x31245c989751866 0x21a45f3801300c2)) (q (w 0xa1c1a982970bd2 0x230c40d86b90d3a 0x39e02488af017a 0x18415b8b9318b9) (w 0x2f1422d865e8293 0x1dac01281c3158a 0x3c5588107022e 0x120402488af01b6))) (q (q (w 0x2f44618a890026 0x56c62341079036 0x33c2d08be5017e 0x327410488810386) (w 0x3c65288af01b6 0x23b443489070c32 0x8dc40040cf8092 0x17c02b802502ca)) (q (w 0x23b406782ab020e 0xfa41cb839b0292 0x241c24e80490026 0x230c40d84810ade) (w 0x157c4f340cf817a 0x5262ae8b1e820f 0xd20adc3b70a61 0x170406741ff8292)))) (q (q (q (w 0x33e34d800f189e 0xf9c642845b0415 0x21a2105c6850d1e 0x8a44008b4d056e) (w 0x18440f782311902 0x124457881b0cc2 0x21a20f7c0bd1186 0x86c5a6834d0cfe)) (q (w 0x1c2c3b481ef0bce 0x278c05f88390df6 0x206c30888810386 0x230c06d800f0412) (w 0x186402488af017a 0x33c3788c991452 0x2f446180490d72 0x172c62785c10d32))) (q (q (w 0x3c06d8ca5120e 0x27c205fc0e70d36 0x26404d87cb0222 0xedc1dd801313de) (w 0x1ec4f98880819f 0x124457800f193a 0x2fc46a84d111ca 0x15fc594814a81cf)) (q (w 0x39c04c809b17d2 0x3c10580cf10d2 0xe8401180210c22 0x13444728a89076e) (w 0x23e4240801307d2 0x230c40d88d509b6 0x61a073c0bf017a 0x21a42d0814b893e)))))) (q (q (q (q (q (w 0x39c15582b71102 0x124457800f193a 0x2f6205fc0bf11aa 0x17a405f40e786a6) (w 0x3c40d86b901ce 0x338a05ec0bd1186 0x16c417586c10a1a 0x25f440788211722)) (q (w 0x36c48380bd101a 0x16aa05fc049115e 0x21243af8441024e 0xc8405f88110952) (w 0x18645c88a8d148e 0x32741048907194a 0x1f8c4078723001e 0x20344be8c93102a))) (q (q (w 0x36c02488af017a 0x12615b8a40801f 0x31a05ec37d0721 0x20b45ce400f801e) (w 0x14243ae40bf944e 0x36e2868718818f 0x33c2073c9e50989 0x25444a641278d66)) (q (w 0x243455e81c3863a 0xa1c3ed8869115e 0x70e12181c283df 0x169c52e812703dd) (w 0x264c58986a717ae 0x33c40e18868824f 0x220445787510d66 0x49c2f88565121a)))) (q (q (q (w 0x2cc446a41c394ba 0x24142dd85c500ca 0x22bc1448b6d1042 0x226412282651a76) (w 0x2ca42ae863283df 0xd8c0f78881020e 0x13340e185e110d2 0x23520f7c90d024e)) (q (w 0xe42dd81870942 0x15740a64209940e 0x24120a6c1071652 0x20cc3be890d0412) (w 0x2204410854109f6 0x1acc0574209915e 0x1bbc3be88330cd2 0x242410484c500ce))) (q (q (w 0x220418e88690512 0x178445781ef029a 0x2db426681270386 0x90c4578289063a) (w 0x21a40f7814d1102 0x2a7a057c4cd0386 0x1b6c0a6c8570d5e 0x39a057c127015e)) (q (w 0x1e643be859900ce 0x280448688811596 0x178444c86db1212 0xa3c42640e78aca) (w 0x178400a80e71102 0xaec26688af0aca 0x39e057895713c2 0xc6c16c8b051661))))) (q (q (q (q (w 0x133448488af13ba 0x2bc4f088d500ca 0xe2a073c89901ce 0x14241d181278d66) (w 0x277448288f30b8a 0x326c44088af063a 0xaec26685f111aa 0x1ad4057895713c2)) (q (w 0x49c35e41c381ce 0x23cc14785090316 0x2804426888111aa 0x1ad415d856f115e) (w 0x178407384cd1212 0x70c2b280af12ae 0x2bc4f086db121a 0x15ec296813681cf))) (q (q (w 0x255c0738bbd1272 0x6e2057c0af13c2 0x308c34440e78a0a 0x15345274127841a) (w 0x40db41378c72 0x2c94388418b80a6 0x96a0dbccb50e42 0x7f20dcc3031676)) (q (w 0x1ec0838b29160e 0x7be2f18a048387 0x20344be894f1131 0x826494838e83fb) (w 0x2902105c0cd0d4d 0x1a9a106c2bb169e 0x184c54942178582 0x3c658880f0843b)))) (q (q (q (w 0x8a6019802f0ad9 0x28f2118c18f1131 0x1ba40d842698a96 0x81e103837084eb) (w 0xa1611e80230719 0x233a175c07d1685 0xad435342f78fd2 0x10041be809e861f)) (q (w 0x13cc27884e30946 0x1ffc02681530f16 0x1f043f088210f66 0x20cc41888351a6a) (w 0x18dc51e86cf05aa 0x23cc482884d190e 0x2424032834504a2 0x23544788141121a))) (q (q (w 0x17042ef80651956 0x226204fcadb061e 0x5064578d67126e 0x20cc34987e11a05) (w 0xa3c0ac86d1141e 0x171c0a08881063a 0x18dc479884d0a12 0x235404f88af00ca)) (q (w 0x194333890d120a 0x10e427841419212 0x14242e389ab0ce2 0x24144268a01190e) (w 0x24345ed878b11e6 0x20d441087b30ffe 0x242458286cf1062 0x19445788d50282)))))))) (q (q (q (q (q (q (q (w 0x2c442b7809f079a 0x9fa04fc09f0196 0x112065cbdd1ab2 0x1161f183e9077e) (w 0x128a0a0c2d9125d 0x1bec20a841b01d2 0xde424c833c81d3 0x8cc375811b1746)) (q (w 0xa540908b5c82a7 0x1ed214ac25504ae 0x128405380270256 0x1cc439c8053018e) (w 0x1c7438c88110ece 0x1dc416f82950076 0x10740c882450e3e 0xc6c4e980b9129a))) (q (q (w 0x31e4108a070f0a 0x1fc430f85f7001d 0xb7c5b742958e3a 0xc3e47988d51042) (w 0x240218ac0c7115d 0x9441d585d90bc2 0xc5418780650582 0x235452188f8861f)) (q (w 0x23ca187c821061e 0xb7c47c89790b9a 0x9c053434d9042 0xd6e3bf856686a7) (w 0x2204257805b12ed 0x1c7c12b8323009a 0x23cc373844903ae 0x91400785f7115e)))) (q (q (q (w 0xc3c06387850ee2 0x2abc4bc834d0cc2 0x140c5f7841d0c22 0x23e441082df0d82) (w 0x16c3728aee80b7 0x63a063c0c7115e 0x1ba406386a5057e 0x1b202dc05b062a)) (q (w 0x2912063c1d718d2 0xc3e27684970242 0x242a068c0d111a9 0x31c3da431580b6) (w 0x29140fd80a0869b 0xd7616f8245059a 0x1e14122830f0699 0x1b042868bef083a))) (q (q (w 0x95a187c82105be 0x1d9c002830f0316 0x1c0438e87190e66 0x1dc41228b6f0a1a) (w 0x10741c38aa10f0a 0xb7c33086c117de 0xd4c095434d9042 0x303a1a9c19113a6)) (q (w 0x4ae19283270256 0x128402787b506a6 0x1cfc39987670316 0x95c06187010e3a) (w 0x2a843c28771048a 0x1b045f7841d070e 0x2e6a027c82105be 0x4f41ae80430242))))) (q (q (q (q (w 0x1cfc3a787670f6a 0x914380871d018e 0x10741c38aa10f0a 0x20845f782df0d82) (w 0xd7409087628087 0x1402180b9148a 0x2a843608785009e 0x2084330838705be)) (q (w 0x10e4848005869a 0x1d9c0958b6f00a5 0x1bfc003873f0e66 0x241401d85950b26) (w 0x1c7c4268bbb059e 0x112414c8d05039e 0x16c3c282511216 0x10740218a5b000a))) (q (q (w 0xb7c12b86c10186 0x2fbc00785f70ee2 0x1e12287b51042 0xb3c19384ed014d) (w 0x1ce438081cf0e3e 0x1e14122872d0e66 0xb7c3608bef083a 0x128401e80531042)) (q (w 0x208436080c3000e 0x1dc412282df04ae 0xf63758c9e800f 0xa3443f8cb110e9) (w 0x642027c299109a 0x9143da83d10bfe 0x30e4108bef0f0a 0x36a095c4ed0a39)))) (q (q (q (w 0xb7c360841d061e 0x1c4108bef03ae 0x30c250812a81b7 0x274c12a82dd0892) (w 0x1dc412283d10532 0x1b0420e80050f0a 0x20845f781d705be 0x36c28e4005800e)) (q (w 0x15bc3b882550942 0x107406387b503ae 0x208416f86c117de 0x30e16e8245000e) (w 0x4842768b370a39 0x169418b819113a6 0x1406387b5109a 0x9142b786eb0236))) (q (q (w 0x75c40880430f0a 0x2fbc16f86c1083a 0x2d72063c0071042 0x75c16f86c1083a) (w 0x4ae003882117de 0xb2c1678327014d 0x36c09580010242 0x31c001817f014f)) (q (w 0x1e1412287010e7e 0x1b0420e800703ae 0x31e4108bef05be 0x8ec027803d11f1) (w 0x14166884d062e 0x31c28b80b905ba 0xb7c12286c10086 0xd143c287711042)))))) (q (q (q (q (q (w 0x1cfc053403d862a 0x75c3c282450e02 0xb7c360841d000e 0xb32003c82117de) (w 0x5fc00380b90b62 0x1b043c28245058e 0x1e41082df007a 0x2b6400180050185)) (q (w 0x1b043b8825114ea 0xc5441082df007a 0x35c4454003800e 0x23d45de81c5095a) (w 0x26b2002c2c300c2 0xfb2003c0251866 0x2d8201ec0030532 0xe5c25340438102))) (q (q (w 0x2061818cc8809f 0x3172053c3051741 0x2e60308bf1028a 0x310c26387271651) (w 0xaf440040c380f6 0xa411a8896818f 0x2f0452c810101fe 0xa600982bd0236)) (q (w 0x1802063c23b018d 0x282436840d78a5a 0x2034410897d0d7e 0x324443440db901e) (w 0x4f6068819c8257 0x6b40d781671889 0x17a45dc418b86d2 0x22f426e88ce8323)))) (q (q (q (w 0x2dbc44a41af9a16 0x174a0e2c8911146 0x73e31e815f0702 0x5b4633829f1801) (w 0x21e4268887a84af 0x1ecc3df80e8859b 0x2f2074c73b0916 0x2dc25184f709ba)) (q (w 0x1e8c07480190182 0x1ecc3df8725128e 0x2dbc0ec85090916 0x1a744078821185e) (w 0x1b5200cc54d0a9e 0x157459440bd849a 0x3a61df83348183 0x258c4fa41d98bc6))) (q (q (w 0x2132167ca69049b 0x29c0dc42dd80e2 0x46c03882b30dc6 0x2b440a98462814f) (w 0x40c2b642df8902 0xdd416f8c31061f 0x46c3758ba115a2 0xb765a882dc862b)) (q (w 0x18465682ff18b9 0x11ec2908586864b 0x12040a98ba0869b 0x174446d41538236) (w 0x134434e8353908a 0x211c3ee88ea86bb 0x1ad46b2435d86ba 0xd74406897d0ace))))) (q (q (q (q (w 0x13f444082dd00e2 0x156c01a81530a82 0xdc21b1c2b30ab2 0xda618b86cd0a26) (w 0xb2c16880b701c9 0x9409481c916fa 0x17439f87670e8e 0x25c38d802d097a)) (q (w 0x253c03389a71692 0x1664581832317f2 0x1e1427282b30496 0x203c6b2895312fa) (w 0x2c82072c35d101a 0x1ad40728a79168e 0xd74406897d12a6 0x15bc44082dd00e2))) (q (q (w 0xd8c1a6878109fa 0x2e1c46840e58236 0x25f421084d101e6 0x32b469f40f3901a) (w 0x2c9c474434d8602 0x2c9c46c436391ce 0x1acc1b184d111ae 0x11745b486850b82)) (q (w 0xbcc1ba8333006a 0x13a4219852d05ba 0x11ec08d858d0a82 0x54e1598153069a) (w 0x18c43258c4f149d 0xd8e2a08071138e 0xd8c2e0892f16ad 0x54c18a82d50d6e)))) (q (q (q (w 0x163407282dd0566 0x10cc29685030236 0x29c1a6847b09d2 0xd7417980f282a7) (w 0x13a4296815318ae 0x46c16e80710566 0xd3423d802301ca 0x642874153814e)) (q (w 0x23ac1788bd1016e 0x6649784d111c2 0x6417b83cb11a1 0x661f2892f0d7a) (w 0x2de42385d111d5 0x6405b84d106a5 0x1ecc4be82c71242 0x203c40680f31042))) (q (q (w 0x1a64281852d06ba 0xb740388251068a 0xd3420780e51102 0x660a986eb014e) (w 0x25f4179871506e1 0xacc1ae880d01e6 0x1504114823f064a 0x54c3758019173e)) (q (w 0x29c1a6802308f6 0xb74038811b01ca 0xd641cd84ac8033 0x6434c88dd00c2) (w 0xbfc6568922816f 0x11b200cc019016e 0x277c47540b7882e 0x3ce1028b5e81cb))))))) (q (q (q (q (q (q (w 0x54e22e85bf0bdd 0x8160198c311305 0x313c34e8d3903f9 0x7f62b484c3077e) (w 0x302c62f810306e1 0x96c10281fd005e 0xb7415986af0d56 0x1c400c83031102)) (q (w 0x642b484c483fb 0xacc4fb8085021e 0x54c566420583fa 0xcc1dd89eb02ee) (w 0x96c0478085040a 0x1c4159869913ee 0x54e0fe83030032 0xf8c26283bb0ad1))) (q (q (w 0x5de087808f010a 0x1c2419e833f1731 0x11f4365842f02ee 0x2bec12e83590c4a) (w 0xecc15981530dc2 0x54e35683030032 0x20cc383826d0d39 0x19c1ad417784f2)) (q (w 0x5dc1df84c71132 0x220416e85410d6a 0x8220bbc0190766 0x1ac426183bf1a72) (w 0x6416e81770d6a 0x1324042825c83fb 0x82604284c6840b 0x8fe159830104ba)))) (q (q (q (w 0x11f41f3808b098d 0x203211fc22d047e 0x2264627869d198e 0x1142118d4484db) (w 0x9b42a084c50116 0x220416e807108fa 0xefc34c86b5022a 0x18c44a740458032)) (q (w 0xf64406868912fa 0x358c62780990d3a 0x98c61b81431132 0xacc0228301004a) (w 0x45444082dd00e2 0xefc34c822d0d6a 0xeec01a8233076e 0x2262022c10f0032))) (q (q (w 0x20344be84c5150e 0x1140428c4f0d3a 0x7f435a823f077e 0x6444082dd00e2) (w 0x7345be40458d32 0x1d9c3da8a8105a2 0x1cd40168041007e 0x16645818b21088e)) (q (w 0x92c4a785670646 0x439a402d8f0a 0xb459084470003 0x92c4a785670646) (w 0x20344be89531132 0xfe627869d101e 0x12cc44082dd00e2 0x6449d80418032))))) (q (q (q (q (w 0x358c04b408b8d6a 0xefc01f41fd8f96 0x5dc62b82f30986 0xacc011808b0dda) (w 0x12cc44082dd00e2 0x1140a986990032 0xefc35a803e8117 0x12cc44082dd00e2)) (q (w 0x1e44c5422d8032 0x9b62b084c2847f 0xdc418b8c4f1491 0x15040bb893b0466) (w 0xd416e80710986 0x64116823f04da 0xacc022808b0602 0x1bb463186d2808b))) (q (q (w 0x1a041b8408b8d32 0x22e045871506ea 0x25f426182b30a82 0x6416e869d101a) (w 0x1bb20bbc5c102a6 0xdc41bd820f0cf2 0xd4012822b0286 0x26c04e807900ba)) (q (w 0xedc1dd83db03fa 0x64159869902ee 0x5ec10c409d82a6 0xfc01a81bd0376) (w 0x19dc2ed84b30776 0xb4c07c84c682ef 0x6ee104826282f7 0x183c2b3817b10e1)))) (q (q (q (w 0x15a422a81bb03ba 0x19dc0bb82050a82 0x1c4159867906c2 0x11408781151102) (w 0x20344be88150fc6 0xb7400c85c10d3a 0x35b20bbc2390bb6 0xeec10281bb03d2)) (q (w 0xd4198803e82f7 0x8e40bb837302f6 0xb7403882b30bb6 0x43c00c84b31102) (w 0x5ee51a820482ef 0xc5c0dd81e106e5 0x15042b486d30776 0x25f40bb86ed02f6))) (q (q (w 0xacc34c869d101a 0x54c00c82dd00e2 0x9408785c1008a 0x1bb204ec09d022a) (w 0xdd41b8805d1982 0x13040878103012e 0x1bb202ec2b30ad2 0xcc41ba83710466)) (q (w 0xfc2628079006a 0x5de34c84b30566 0x2146b1814304c5 0x5dc08a8025098a) (w 0xefc1db83bb00ba 0xb7403882b30d32 0x6402281531102 0x174261801880bb)))))) (q (q (q (q (q (w 0x2b340438c34822b 0x11404e80790ad2 0x6426381150032 0x33c437b405d80ba) (w 0xcc4169409d999a 0xefc1dd803f006a 0x131460584c301f2 0x12cc44082dd00e2)) (q (w 0x17401080450032 0x1e42b440218262 0x3e61df84c716f6 0x214043808b1809) (w 0x1a74406897d098e 0xb4a043cc4f0a82 0xfc2b4833301fa 0x30d407c80870776))) (q (q (w 0x34098812f0042 0x220416e80710566 0xecc0a980450966 0x8c03881470032) (w 0x86159825b00ba 0x203c41086c11219 0x23c4627803f8d3a 0x23c401f405d9276)) (q (w 0x2ce463b403f85aa 0x8416a805d007e 0xb740388153008a 0x2e82010c0190766) (w 0x328201fc11b05be 0x1762a080458d66 0x21e62783691211 0x21c48489b11209)))) (q (q (q (w 0x1745cf8461008a 0x205440687ff12fa 0xb740388c4f0d3a 0xfc02082f30236) (w 0x11601080190566 0x1acc62786990139 0x1c402080450a06 0x8401f80a705ba)) (q (w 0x81a020c2b30032 0x18c42df817118f2 0x46c4fc85c1149e 0xacc03882dd0042) (w 0xd40208019077e 0x325c4a585410aba 0x11600c80210082 0x25f44a9878d0389))) (q (q (w 0x1a74407880d1042 0xefc2ae84270b82 0x254c2cc405d811a 0x1a74497880d1146) (w 0x140c21783e10b82 0x1743c9836700ce 0xb5418082f308f6 0xecc44082dd008a)) (q (w 0x8402083bf014e 0x359445040198032 0x1066198b188043 0x22bc42689811219) (w 0x1164348881157a 0x1514454405d8a06 0x3440224087915a 0x4448e8aa88117))))) (q (q (q (q (w 0x1a4c40689530526 0x23644687fa8023 0x1bda04ec00f0d79 0x31428e40a7989e) (w 0x19b40f98a1481a3 0x3e631b87ff0fc6 0x7d40fd808d1a45 0x18dc07c88350cd2)) (q (w 0x73c1d7408d8b22 0x1c84077855302be 0x308207cc5910f4e 0x7341a38185079e) (w 0x2a8c336866b0aee 0x1c8c3ff8a150d7e 0x104c21f87e11042 0x174c4198831106a))) (q (q (w 0x1b441d1815f1362 0x170c04685910c6e 0x1afc0e68aa2822b 0x6144108723044e) (w 0x293454b83211062 0x1c843b686cf149e 0x18dc3db87b901f2 0x3e608a85c3011a)) (q (w 0x19ac209857708d9 0x1c8c3ff86bd10ca 0x170c41888351042 0x73420986fa8263) (w 0x54e35f86bd018a 0x99c092818502b9 0x1ffc50a869d0cda 0x209441387e10e0e)))) (q (q (q (w 0x18dc4328aa302a6 0x3bc3928755128e 0x2362e1808d022a 0x1af43358573016d) (w 0x1fb439188270ff6 0x3e409887af011a 0x219205bc5c30c6e 0x1f8439185a3087e)) (q (w 0x10ec36788331062 0x2c7207cc5910c6e 0x20cc41a87e10ffe 0x1fec58e41158b86) (w 0x2343f587230fc2 0x18dc05b81150f5e 0x2362e180f90b22 0x362006c00d028d))) (q (q (w 0x306c01a40b780be 0x2bf206cc9e912c6 0x31ea07ccbe1145e 0x56407c4115856e) (w 0x49631b80be81f3 0x18429c86c90229 0x54e1b789e08263 0x1a9c1cd83df1555)) (q (w 0x25f4023415f8576 0x5c63fe87f90fc2 0x30620bbc6e51375 0x2b4c2b3417b8206) (w 0x6ee4c38c64830b 0x2560888c250129 0xfa20dec639128d 0x6b20e2c39b08e2))))))))) (q (q (q (q (q (q (q (q (w 0x5820d5c1ab03c2 0xe5c0d581650a4a 0xaac0e2802517f6 0x1dc4a041618026) (w 0xfa421584a6835b 0x5a40d580250736 0x4c1558161006a 0xef423b83e682d3)) (q (w 0xadc5c28048838b 0xaf422540498026 0x2f7c227830e839b 0x26ca0e7c4e9025a) (w 0x1a720eec4810f42 0x2b3413f85c111de 0x244047808514da 0x1504114803509d2))) (q (q (w 0x249c2c7858501ee 0x25f42d884f8811f 0x2acc495869d101a 0x73c1ee847507a6) (w 0x77431681e5011e 0x1aac35784a70862 0x249c29786990d5a 0xb5c687408f8d86)) (q (w 0x23cc4578245172a 0x242443488e5120e 0x1abc37188991576 0x6d435686cb0d56) (w 0x35c2048c9270a5e 0x23e0268091011e 0x252c1df856303a5 0x3de02f81cc8123)))) (q (q (q (w 0x26602b8d630131 0x2d920e6c3c10805 0x20944ad41cf8566 0xdd20e9c6130fd6) (w 0x4bc0bc41dd8f4a 0x5e608189be825f 0x251a0f2c4590502 0x2bca0f9ccb50406)) (q (w 0x21ba0fecac30de6 0x17ac2e086af0d56 0x8c2102ca3f1626 0x2c4c2f583950d5e) (w 0x243410282c910d2 0x2c4c4f0814c840f 0x23920a6c6db072a 0x81c0a642098922))) (q (q (w 0x1abc486414d921a 0x14443b08044840f 0x27c022420f8d72 0x1ae424e8511041e) (w 0x3a107c5af11f2 0x26bc0fe42198d66 0x64a107c6b9041e 0xca41958ae108ca)) (q (w 0x187430d82ef106e 0x28ec51e86cf12de 0x241431b815901f2 0x90c484884d0516) (w 0x144404f888110d2 0x19447985430d72 0x255c04540f9893a 0x127403286b9135e))))) (q (q (q (q (w 0x16bc10780f90bca 0x1acc04e40f991f2 0x3e607c867a8327 0x83e5aa8a390139) (w 0xee01d80b50149 0x3e4156895f0cf5 0x1bcc5c08cda8453 0x8a407c86b915ee)) (q (w 0x1ae40fe8ae48453 0x17c44e741fd91f2 0x2b92115c6b9013e 0xa8c0fe822b12be) (w 0x3e447c849d0452 0x1acc44c41fd95d6 0xdf420883908453 0x1cec01d84a309b2))) (q (q (w 0x110c39089470f3e 0x80c65a84f109e6 0x28f43e0897d0f3a 0x281c1738825103e) (w 0x8ae2a1848b0a22 0x3e415784cf1a6d 0x6c2116c8f903fa 0x1ad43b088991852)) (q (w 0x8ce0fe849d00ca 0x150c609822b10d1 0x1444116823311e6 0x1fc3b2422b91f2) (w 0x8ac1518ca31396 0x346c07c86b9093a 0x27a03fc1fd01f2 0x220207cc9a91876)))) (q (q (q (w 0x3274235866304e6 0x1acc00789c110d2 0x1ad447985090916 0x1ae424e807f01f2) (w 0x90c18e885c81f3 0x30ec2d780f883fb 0x26a404f40f980fe 0x142435c8044813f)) (q (w 0x152c359820e8457 0x1ad4479850911ca 0x3e603f80f91876 0x21a407c85af0461) (w 0x30ec35c849d013e 0x194045409f80fe 0x12743728b170762 0x194333408b8d72))) (q (q (w 0xb0c4188b4b105e 0x127444c823100b6 0x27c03f8869015e 0x2d2c33384fa81f3) (w 0x8ac40f82c312fa 0x3e435a88f3027a 0x27c24e807f015e 0x23ca045c07f0116)) (q (w 0x133404540f98d62 0x2bc531408b80fe 0x27c03f8af70dca 0x1574568408b8116) (w 0x26a09ec03508f2 0x2782115c11100ee 0x22e03f808b0dca 0x2bc472809f1235)))))) (q (q (q (q (q (w 0x1fe04f808b00fe 0x2352045c2231355 0x1e1c390409f80fe 0x2d140c34223996a) (w 0x220462c80ae830f 0x241c0238cb2845b 0x30ec23540478752 0x20943f08251008e)) (q (w 0x3c4a6881f12fa 0x8b43334047920a 0x244427c8ca1063a 0x207c4be80470ca6) (w 0x20c2023c00f129a 0x1acc44c8ad700b6 0x11c05786b10cce 0x8a202dc5af0ca6))) (q (q (w 0x11e023805b031e 0x1ae4440805d030d 0x2bdc04f825100b6 0x11e45780470dca) (w 0x1f8441a81d31941 0x924052405b8fc6 0x125c279803b0036 0xb9c0f987250e76)) (q (w 0x1e7436983210406 0x12aa01dca07103e 0x14bc06b88cb0302 0x8ec3fa405d8236) (w 0x2e843138532814b 0xb6c66141818902 0x61e14e847f08f2 0xd20e9c2bd156d)))) (q (q (q (w 0x34420f9c161178a 0xefc2ed8a2109fe 0xdd437580728407 0x46c15082f3065e) (w 0xd24070834e845b 0x2d4221803a81c3 0x91c27984f1147a 0x272405d82590d2a)) (q (w 0xee503894305ce 0x27545dc80f512c5 0x25205ac23b06e6 0x2f4c0b3803500ae) (w 0x1a2205dc0130352 0x3c4a640f58c96 0x6a64aa801882cf 0x6b2118c23b1745))) (q (q (w 0x17a40f941ad821e 0x3dc0d6816883e7 0x1260248bbc82d3 0x35c67b41ad80e2) (w 0x9ac6b640d78236 0xf5c11d837305b6 0x2fac4cd8d168467 0x18042c2823306aa)) (q (w 0xf5c29681870dd6 0x8fe23d84e88467 0x165c209844107ed 0x1b440fd86090c16) (w 0x9461218b0283f7 0x4641bb8bfd0b15 0x18944d989870a6a 0x98e33986750dd6))))) (q (q (q (q (w 0xb9c48f8243023d 0x13e0278d16823f 0x2f32133c29d04f9 0xb6c5e7426b8652) (w 0x323a136c16d1572 0x203c406882112fa 0x9e612486fc84e7 0xb213ec0611681)) (q (w 0x64d3824b0002 0x5cc3e989970f95 0xa2e04f890c805b 0x253443442938d5e) (w 0xb0e5ce88311042 0xb1e58b89c1015d 0x241a164c0b910d1 0x23940b882d18d66))) (q (q (w 0x213410c8125144e 0x171448485c10592 0x22bc4828177139e 0x198c02388f310d2) (w 0xabc23441258526 0x1acc4838b551a46 0x21a44a688270ffe 0x213445782250432)) (q (w 0x2d520b8c9090622 0x2bc47280bf0d66 0x5c415187cd08d2 0x22bc10c884d1212) (w 0x198c0928311162e 0x150c10740bf91e6 0x1acc092c8f90a0a 0x2f5a0b8c0bf11e6)))) (q (q (q (w 0x35320b8c1710bb2 0x23cc0078c611062 0x23cc35988f90a86 0x1ad410380bf02e2) (w 0x5c60238868817f 0x2fc078cc5101e1 0xb0c45741778526 0x23cc5aa84cd11ca)) (q (w 0x5dc0a68b170d6a 0x2432151c2c70d66 0xa8c35782af824a 0x85a161cce30d66) (w 0x49447942c7896a 0x49648686b30d6a 0xe5448682a31015 0x112151c4e50586))) (q (q (w 0x176462880bf042e 0x5dc16183950546 0x3c103404599c6 0x234a022c0450d66) (w 0x4aa0bbc8db043a 0x2bc1e6848d008e 0x4ae141890d0ca6 0xae447986b3055d)) (q (w 0x1140958a0d0d66 0x241a095c2930506 0x241464e8a3100b6 0x17044798909109a) (w 0x22040928993019a 0x2d540958045017e 0x23543598629121a 0x16e357890d00fe))))))) (q (q (q (q (q (q (w 0x16c35980bf0d21 0xa2a02dc0450256 0x216c02d40cd872a 0x15ac35a880a824b) (w 0xe7c18e85c10746 0x3c09288af194a 0x4ac02d8395121a 0x11435980bf1102)) (q (w 0x253447b886880b7 0x20c441086bf05aa 0x2b8c05e8718824b 0x333c2e9850b07ea) (w 0x282c46888d9119e 0x31417481250d6a 0x16c35986bd0d7e 0x2fc440831d008a))) (q (q (w 0x2f6418882100fe 0x2f402286b3194d 0x86405f8881063a 0x5dc46840bd840e) (w 0x1fc35986b511b2 0x20c44108351018b 0x16c0228c951942 0x1abc434890d0d66)) (q (w 0x22ba092c0bd115e 0x49442d812b817a 0x49456d8868824b 0x3282092c0bd115e) (w 0x2c5464141778cce 0x1f8c0bb89af118e 0x327434b87291066 0x2204121805b0d66)))) (q (q (q (w 0x11c4c985c1017e 0x824022814d024a 0x11448288f300b6 0x11c3748a2d0d6a) (w 0x11e0928045029a 0x23e447285c108ad 0xafc20386a712be 0x11435986b9115e)) (q (w 0x5de02380bd00b6 0x2c02103c2bf1309 0x2fc44081250486 0x22c44598047010e) (w 0x81c4548491008a 0x1ab447980bd00b6 0x21e0bb890d0d66 0x1acc02d8c95041d))) (q (q (w 0x2f602386af121a 0x20840628629058d 0x4ac64a8ca11062 0x1acc02d8045008e) (w 0x141447986af121a 0x1abc48680bd0a06 0x23ec42585fc817b 0x20cc3f08909017a)) (q (w 0x11405f86b31942 0x16c0238c95010e 0x532022c12b10b6 0x11452e404782e2) (w 0x2c3a043c2bb00b7 0x89448283490b8a 0x242416c831b109a 0x1f3445780451132))))) (q (q (q (q (w 0x12c2043c14d010e 0x18461c81e702be 0xa3c440896901da 0x16c04388af109a) (w 0x21e0a686b9008a 0xa3c440811d14b9 0x11414386a70be2 0x2f64578087109a)) (q (w 0x230410582bb10d1 0x134358800f0c52 0x53405e86b90e56 0x2c3205fc0451132) (w 0xc6c5c388390e16 0x2fc47988e505b2 0x2bc0228899029a 0x22bc48480bd010e))) (q (q (w 0x21c6288046810f 0x5c2023c0870172 0xaec0a68047162e 0x11e02386e50d4a) (w 0x11e023809f0299 0x11c043c04519b5 0xe5400a80471172 0xe54486807f11aa)) (q (w 0x2f602388f8813f 0x2fe023828314d5 0x11c1ca89cb013d 0x11408e80f0813f) (w 0x3c626988c2818b 0x2c4408ecae511a9 0x1bca062c0bd018a 0xaec4f0809f0d56)))) (q (q (q (w 0x11c535409f808e 0x4c45de41258576 0x49408e812b9466 0x27e05e809f0b5e) (w 0x23d412f8c390961 0x11c106804507be 0x49603082bb0d4e 0x83400a812b0009)) (q (w 0x1605e811d008e 0x14fc440819f15d1 0x23cc46a848b0a86 0x11c022889900ca) (w 0x31404f8c9d017a 0x1940a9812480cb 0x11c0438005800a 0x21a204fca0d00cb))) (q (q (w 0x3c447240c5800a 0x4960328c59017a 0xab409280bf11a9 0x2b9405e40bf80ca) (w 0x31640d840bf817e 0x11c0228899017e 0x16bc0d840bf800a 0x11402380051132)) (q (w 0x1df44be8184808f 0xc6456387990f2a 0x220414480451132 0x27e04f8909017e) (w 0xa0c486800316d9 0x226418c800514be 0x2fc4408289008a 0x22bc062809f109a)))))) (q (q (q (q (q (w 0x11c08e80bc800b 0x16bc0784005800a 0x2f4032800511ca 0x1462a86a4800b) (w 0x2262023c0050582 0x1960028045091e 0x1402282751131 0x144d7886900ca)) (q (w 0x230c00283b30b5e 0x1465d828a80cb 0x9bc10281b0813f 0x11444c828b040e) (w 0x230c0328005013e 0x53447c84d900cb 0x21a204fc8d500fe 0x2204655890d134a))) (q (q (w 0x23cc00280451132 0x11643de40bd808e 0x2fe03d893f1652 0x2f605e80050552) (w 0x11c05e8c8900c9 0x24cc10b8004808f 0x2f60238065079a 0x216c05e86b1008d)) (q (w 0x134c4334047800a 0x159c418800310c6 0x325403280451132 0x29542f086a0817b) (w 0x11444c81b1000a 0x140238a55015e 0x31635c8065079a 0x31448682830361)))) (q (q (q (w 0x11444c8a55015e 0x11c03283cd000a 0x3160ee8378815f 0x11444c81db00b5) (w 0x2f4486405b808e 0xc4455f89931102 0x11c002805b0bc2 0x2be066805b815e)) (q (w 0x243403f804510c1 0x11c62880af00b6 0x11c55f8086817b 0x2182043c005017a) (w 0x1437480471332 0x53402d807f015e 0x192022c045010e 0x1140028adb031a))) (q (q (w 0x68c18081ce808f 0x18436e8a65002a 0x11c4db86a711ca 0x2b6c15a8065079a) (w 0x160028045013e 0x2fc453987ab1871 0x11649c842f04fa 0x2432023c0051215)) (q (w 0x11a02dc8f91526 0x22fa032c88117ee 0x1145de407f8bd2 0x21e6278cca808b) (w 0x17d204fc0051255 0x1448940af800a 0x33600286f0817b 0x2222078c0050dd9))))) (q (q (q (q (w 0x1448c411d800a 0x4ae00288b6824b 0xb12098c00510a9 0x1464c414d800a) (w 0x57e002881c82a7 0x300a0b8c00503d9 0x140104177800a 0x160028c088043)) (q (w 0x61603d82ab0501 0x7bc0d582411505 0x29c4404418d82da 0x6120cfc5e3031a) (w 0x6320bccc4302f2 0x67a0c2c0130bc6 0x4c115816d0026 0x49667c812482db))) (q (q (w 0x2f20c6cd05008d 0x357409540bd8a02 0x67e1e68bf48257 0x472036c1d700d9) (w 0x14dc4d6411d859a 0x6ae2f48bc48347 0x12120e7c2b118e1 0x176c0e241d78bc6)) (q (w 0x5f62f1817c838b 0x11a0edc6e30609 0x1134243404b8096 0x7b62ed82ce83bb) (w 0x8ca048c0911645 0xa9c03941ef8562 0x62e1b2818a80e7 0x94205ac2b10169)))) (q (q (q (w 0x19e44814205851a 0x33e15b80ce840f 0x23ca104c661013d 0x147c479420b8ac2) (w 0x83e29188f2841b 0x23ca10bc55711e5 0x156c47942198ab2 0x89629488f2843b)) (q (w 0x23ca119c52b11e5 0x139400542418a4e 0x2627280088017 0x15a2121c4e50a75) (w 0x139435b425189ca 0x9d6272853c84df 0x2b3a141c4e50ad9 0x2e40d642898aba))) (q (q (w 0x236309808c8517 0x2d2039c32f00e5 0x118c59440b58bba 0x2c2c1098b34851b) (w 0x15c04a89628427 0x2ec0f4813f0d12 0x4c240865d046e 0x19c205dca9b077a)) (q (w 0x2ca209fc66d0832 0x79603d893f03ca 0x90c0118be31615 0x2ccc05a86cb01aa) (w 0x1b84181808112d6 0x1ec536802c816b 0xa8459a82131616 0x356191895c805b)))))))) (q (q (q (q (q (w 0x29ba0f4c11312c5 0x3645c7873d0426 0x129c083803512c6 0x12041ea806a846f) (w 0x34c49f89d1000e 0x1b7c365866f094e 0x78c2f4823c80d7 0x34e240868b0d0a)) (q (w 0x8f65ee89ff04fd 0x90e37185330b1d 0xcc23b8a170105 0x5f213fc5e90476) (w 0x8ec10a80830ca2 0x42210ac0c70bd2 0x150428341099706 0x74e18381d2851f))) (q (q (w 0x7ae11a81eb0fe9 0x90a149c0791529 0x1b8c0f5862d085a 0x2a2a0f5c11b0c52) (w 0x74a121c0130bd2 0x74e11d89b30dc2 0xa8e2ee89e912c1 0xaa6371820f0d95)) (q (w 0x3a0c8c2150321 0x118c57a421581f2 0xa40c58930855b 0x40407f8a11004a) (w 0x8d429940ff94b2 0x40637187f50d96 0x5f60be803104fd 0x15520c5c63b0379)))) (q (q (q (w 0x1f4411380270056 0x322c25340278ed2 0x13a423d8986837b 0x89e37181010e1e) (w 0x4c08d80ff1781 0x3fe07b81d90bc6 0xcf211ac10f0525 0x30c41a186cb16fe)) (q (w 0x345213fc6e106aa 0x2467142938f62 0x293a004c2f305a6 0x339464f42af8a86) (w 0xc2408a42b1997a 0x19418580ec822b 0xad629b8bbc80cb 0x1841af406580ca))) (q (q (w 0x35245ca889e8573 0xaee2a58b870c2a 0x23a44758bc91125 0x2e5445a42bb8576) (w 0xaee15d88b31152 0x26420eec42903b9 0x1abc47c869d1a76 0x1840768115165a)) (q (w 0x894297804700ca 0xe7a032cbbd0a72 0x249c6b18971189e 0x14e40a184ad072e) (w 0x19bc13e8bed177a 0x194023806101da 0xad418540658d56 0x297c4ce406580ca))))) (q (q (q (q (w 0x6343578899115e 0x19bc026806510d2 0x13e208ac04702ee 0x952112cd750626) (w 0x894419877316b2 0x1abc52f8d3b1132 0x896032818d10d2 0x1dbc343897d0d89)) (q (w 0x298409182550b82 0x17c4d981b505aa 0x297c36f818d009a 0x21a425586af00ca) (w 0x11c08a80650a5e 0x13441e808e822b 0xaec41987730956 0x21a43578a5f1666))) (q (q (w 0x1aac032818d0a5e 0x134112408f808e 0x14bc04784ab022a 0x287409a404d8d56) (w 0x19bc6b6868b00ae 0x29840ef81e7072e 0x26cc0da84a7061a 0x12042c781170222)) (q (w 0x13436f86af0152 0x1362978065022a 0x239434e84d71711 0xaea047c1770e0e) (w 0x2ccc355808f1066 0x23e02380650d5e 0x16da08ac9db0d39 0xd045608a23078e)))) (q (q (q (w 0x1a72091c1730112 0x21a4091809f136a 0x2ccc15d88330e0e 0x13403286af00ae) (w 0x14bc25383970cde 0x2b2091c6ab011e 0xaac0038165034a 0x4c402f80570026)) (q (w 0x129c1cb86af0246 0x13404780650cde 0xaac0c2408f8a5e 0x1a744bf8ad6815b) (w 0x25c4262809f0a82 0x274405789608247 0x4d40918130826b 0xce4594817900ca))) (q (w 0x5bc14082870112 0x30401a866f00ae 0x129c49f8389020e 0x134047807b0a5e) (w 0xaf 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,69293757928313710034762203558450749470),(1,229256563482677),(2,16107503721),(3,1013427027637010588),(4,477902286040486009566215258268),(5,878288799226093659),(6,107213927809189),(7,15704498285),(8,7646768033199679514113987288834078),(12,905329640188846201),(13,37782326334113491792052244),(14,29017208394613598349262876),(16,117661972774970),(19,7950942277834306616325569369178152),(20,633893310087633864421618925737),(22,69823399047489925265399976),(27,13422764117),(28,93696363170068034386059317),(29,63477654821966019381840258254252711972),(30,4612231011160864235561),(31,8892344071655152689336),(32,1013427027637084332),(33,8818602140153620652183),(34,117110874742953),(35,120),(36,8265100722256314015913),(37,8855301948775836131432),(38,1139534415078621366),(39,990909029500231842),(42,9335119981415266427049),(43,1139542662221308096),(44,873797844385112213),(45,1711506411899158619),(46,1139543211977121985),(49,123709353795741),(50,139102516674741),(52,14094924818162213576742),(53,42041724011789664612508143797973663927),(54,1315111021220003877),(56,110513872085161),(57,72542670466869748934443168),(58,1085495069049077975),(62,968380583385489559),(63,72846267097939997462438057),(64,1139516820879220900),(65,574473698879504701157432213673),(67,13872987476909075267705),(69,4612194982366798159917),(70,563016481458970727),(72,1044962122177110217),(73,8265042171062843252857),(74,8301908620568121475208),(76,7933059325080714363016),(78,208922913775708),(79,16108011625),(80,1342130966160039973),(82,9445818456957498392745),(83,69519433296866425078251576),(84,9335137992517187444937),(85,873801142920011931),(86,8855477597408312352937),(87,131957033337000),(88,4464594007626648838185),(90,42041724011789966807047039659101577397),(91,8117526762517664342170),(92,123709353795753),(93,596757225156500130074960699561),(94,1035933479491911737),(95,118210453504183),(96,123709488226487),(97,118210453495977),(98,633897842784590576046669365408),(99,1085478024068276390),(100,1035944475950522470),(101,1040444776372437175),(102,141304157438144),(103,574472188238824595774655340713),(104,29017651170518961222033452),(105,5192893617573557325516654473879726),(106,2231330007005962423015736795873321),(107,1085491219550183605),(108,8892375605649576747166),(109,933484167994867997496744722540),(110,432388448268328987),(111,1711436583984865309),(112,11806208974138999439391),(113,8892393616748611903657),(114,1080981572541161584),(115,14020088499305101828141),(116,127558852731081),(117,11437526317883642535977),(118,117110606323893),(120,141304157569248),(121,131953275003048),(122,72846488553457669969150128),(123,959377234501902493),(124,1925210),(125,963872586918969395),(127,4685793755843930643948049813373097),(128,9335115474517104230569),(131,123709488029855),(132,14093663788272491700252),(138,1693459025088159848),(142,117661972742198),(143,6491133682015429621428721128235061),(146,128657089167466),(147,4888650045273936100141338100850856),(149,117661972824128),(150,1153045214564942017),(151,1035923583082487973),(153,8892389116999288594608),(155,4464621029776316555320),(156,563009333357953084),(158,8892344071654615662750),(159,13577312605488242335792),(160,37783396443447942565027896),(164,123709488226505),(165,4612068870029809475637),(166,64382384290980105672786084),(168,8560257641232595443881),(169,1835222),(170,10183012602437211217941),(171,1711436585058607149),(173,8560257641233065255107),(175,11275214953),(176,70125556782979528468537500),(179,1711496509650378805),(180,8560248627435733967017),(181,70126220802706440843501704),(182,69823768022907094704775337),(184,13422698601),(186,737338),(187,16107765865),(189,122608902725799),(190,72846488535426226479087785),(192,76473450493249243166810272),(193,92367097372725),(195,8892344068356080853173),(197,215511863255070),(198,12215287865),(199,131952670105653),(200,77380144848939821116604585),(201,208919759659100),(203,1720507014755860662),(204,940872211925049781172407099436),(206,1711473423597674588),(207,126451958227017),(208,1720428390076866615),(209,139102516781257),(211,72845197051657589330616483),(212,8302003217603054968953),(213,1085478023397236905),(214,1008923428009713833),(215,117661972889721),(216,123157383282747),(217,1878059874593038386),(218,9335137998564702724284),(219,14353287323233666211886),(220,633901773527511777319536885920),(221,9335115474518916300993),(222,9445746396616023711904),(223,102266259726501),(224,869297544702107805),(225,1013428126611857577),(226,1085494517682479240),(227,123709353795674),(229,77380144857966262831554733),(230,1058464123825193155),(231,7527140876318724554900),(232,14094753659933010886687),(233,1139543212782264489),(234,15495828007607733780533),(235,1040442027794686121),(236,127008023060649),(237,76473450434700248450793632),(238,1080982122096296133),(242,118210319286455),(244,8892407130847639511201),(245,8855504637150233108649),(246,1085494517279760567),(247,72846082625987412858675369),(249,72845639850080949803139228),(250,210014304608303),(252,36574175502958530512158776),(253,520011606453335723407725661148377126371356),(254,1873615646848639029),(255,1013428127148654750),(257,8892371098751414640823),(258,14094708654722727190575),(259,76473450488750041049006261),(260,15435964521),(261,122609976598618),(262,123709890928730),(263,139103322218586),(264,127558852419759),(265,118209782390959),(266,8389501018),(267,123710025162842),(268,123710025097306),(270,123710024704090),(272,77380144655277889911382176),(273,14353287321034642956334),(275,9335115474517641142441),(276,1925178),(277,1013411083510341768),(278,8301904130714000335016),(279,130303403532450),(280,8892344059559652294825),(281,121510330343514),(282,968384433756643487),(283,328070587734249887651056676810984753938615),(286,8523364149236147355831),(287,9445746396615486808257),(288,121510330736730),(289,72846525293797038355775657),(294,8892375605648637223070),(296,1008928925903208539),(299,1044962119425368233),(304,99517682000020),(305,9335138000214775570625),(307,869299193969549478),(308,4612181464970041155644),(309,210013633568815),(310,8671010164367865340073),(311,138554170097755),(313,113945870666635719855218718),(314,9298167940975871361115),(315,1711473424000327772),(316,1787965339506991138),(317,8560329699925608095927),(319,344405803104566069668412684557052733038750),(321,1004420378473513051),(322,4827797864399374831678445520765096),(324,127008694264015),(325,117111478722729),(326,123709488029870),(327,14094393464882493604022),(329,64382458077957500022628501),(330,4612190481514137747484),(337,8892371093252245627038),(338,64987621986560912378994857),(340,9335115474517104230490),(342,123709488218286),(343,4464607518977837195320),(344,633898146196740692559927951543),(348,990909029768831157),(360,1532010),(365,113262651236535),(370,11363487112521276825641),(373,7932973739093930516628),(378,112163139592379),(384,112163139592373),(399,210014103412783),(410,127558852731078),(415,14429970591),(424,117110941900981),(427,13422764119),(430,113647882444817402772267064),(438,210019204644974),(447,968380584794800279),(449,1711436583582212125),(451,1711436585461260333),(457,1697925786579460155),(465,563010433809350718),(474,1720480623255535726),(491,959378883769442473),(510,123153691680859),(514,1013420429225042077),(517,959377234099372213),(542,25636249679),(546,14094276342697295568950),(548,4132561623149539852316),(561,123710025162926),(563,111225344864161332294426697),(567,2072634),(588,15906611389),(594,15385080012813586153546),(605,14228070487),(628,1153045214430625985),(639,1044962122244219075),(643,14094393464880010543198),(649,13577600837514064363600),(665,139103322218668),(691,210013029621815),(696,37782510959185164251922488),(702,72846451614928575923609761),(719,968373432599519271),(720,4612127416275209478197),(728,12886425663),(738,16107036775),(740,109959283810407),(758,9298113881829974696000),(768,8892344074404200194208),(770,29017724957496355705962526),(778,210013029670971),(785,132507057873052),(799,13909408017268712341533),(804,13503521126143666995231),(806,132507192090782),(807,1697910941091848245),(812,9298023806544864845878),(813,14094267341000699396180),(814,8560329698827103183043),(820,210014305083454),(823,139103322153108),(838,633898146676441619514552549552),(843,231453774987314),(847,116556621914203),(849,1076429037666795582),(875,1720433887635169342),(876,1720433888440623195),(890,213859441066002),(891,4612231013362907709496),(893,216059135492124),(898,309507981736482249234144673822),(899,3449209),(901,3547457),(903,1139534415615500477),(905,77380144848956864553558189),(907,114852565049366588005195806),(908,217708402933788),(909,220457316237342),(913,3416427),(914,217708537167902),(919,2367765),(928,14056842373115293614154),(930,1076486768202145989),(931,227055728476210),(933,3219749),(939,23576045938032805247467550),(941,1013428126611857544),(942,1711436584052072507),(943,3186987),(952,3416373),(953,3449141),(954,1085496718383702182),(955,945901049773373126954203963448),(958,3449143),(960,1085491220154228929),(961,3383611),(962,3416379),(963,210013633863759),(964,968384434159337630),(965,1711436585461522509),(968,23576414949485369715179550),(969,1040453574143320214),(974,3383643),(980,1135024216569479349),(983,210014305083486),(986,229254751731762),(989,127008022913193),(994,3449175),(996,14228717689),(997,106664775925909),(999,1044962119492493475),(1002,68010010358603125854814358),(1003,3514721),(1004,113262651236539),(1009,3481959),(1010,115465402717925824784891935),(1014,3481963),(1017,3187055),(1019,33854018603831621241389086),(1023,3481969),(1026,1765463286167887918),(1027,37781330218940710731005988),(1032,213310356422684),(1033,5192891128091365998975964708921504),(1040,3416445),(1041,8301994212603360493704),(1044,1765463285496799278),(1047,1720480623255535710),(1056,864791195288543289),(1065,954873085051215936),(1086,111225640025578958186094633),(1089,96718529974004236287385648),(1099,9445602264932790116511),(1117,123159531028601),(1135,93090424430650735255265330),(1137,210013633601583),(1142,105565196886077),(1143,13909926024142915027038),(1151,544996035031212087),(1162,851249056298287166),(1163,1711473424000327788),(1171,15034138745),(1175,4612231011163078885432),(1180,14295793845),(1181,132506655056073),(1182,1693419987928932408),(1183,14430027959),(1186,11363739320698083385380),(1188,37782916652443498103365680),(1189,127008492937417),(1190,1711436585125814325),(1191,210014103363639),(1193,3383607),(1196,2878034374362090684444),(1201,132507192058014),(1203,105565599539261),(1204,117110270763172),(1206,106115154436265),(1208,127008023060630),(1209,824258248953856148),(1213,1612347497450889286),(1214,3383679),(1219,139101912703165),(1222,869299193969549462),(1226,563010433809391707),(1231,4464621031426389106729),(1233,210014304919631),(1235,25636233278),(1240,544997684231520312),(1241,139104396091548),(1244,160950945671164982053787009060),(1249,15034122440),(1250,15033163867),(1254,14094924818162213732431),(1256,1035941177416278213),(1261,105565196853305),(1268,1085495069049020623),(1270,1013428127551529110),(1276,1044962122244219081),(1277,9445602263833278406807),(1278,121510263562434),(1280,105564391481393),(1283,1711436584052072501),(1289,77378373745326066475860128),(1292,11437274092115052650518),(1295,8523364145387386757278),(1298,8892393620597372223599),(1300,8265109729455568773289),(1304,108202919607636519910039593),(1315,210014103412795),(1317,1071984270166532259),(1319,544996035031449656),(1323,1711489362824798267),(1327,102266796671027),(1331,8633941019887496151101),(1332,12953510047),(1334,1004408282839204014),(1340,210012559826975),(1343,1013427024684040328),(1344,1414163272303042586),(1346,72846562326919315621159088),(1350,210013902397534),(1351,8892402623947866644649),(1353,1711436585126076507),(1357,1085491218744918185),(1367,1711436584387518493),(1373,139103322153141),(1374,12215287859),(1380,959372835851509917),(1386,113945280370823711748218962),(1391,1085496718316462281),(1398,15034138836),(1400,1878054926186668085),(1404,2878034383708946268188),(1406,11437274090465718059046),(1409,14094708618988599263279),(1411,869295345141883030),(1412,210022760693822),(1413,118209782390950),(1421,118210252177591),(1424,14094708618988599263263),(1426,213862461562910),(1428,14899929271),(1429,13422764129),(1430,109962438058089),(1431,1058473471284469929),(1433,2072666),(1434,118210252169397),(1438,1720437187243630647),(1439,1085496718383702214),(1450,16108044399),(1453,1697989016618508348),(1457,1040449724778659998),(1459,127008023060663),(1461,11584848046354197815322),(1463,1711436583985127484),(1465,1085498367583903945),(1466,8301904132363603337392),(1468,56080864968758),(1472,118210453528759),(1475,210012828524606),(1478,1058472919313989790),(1479,1071983718196240559),(1480,210013902397502),(1481,72846340749793457857699976),(1482,1720437187243892823),(1483,968378385838825631),(1486,210014103625815),(1487,1013431976714698945),(1488,8892344074403931758752),(1490,104465887043743),(1491,132506654728361),(1492,9445818456959444811977),(1493,1085494518890553545),(1495,37782916783066031587999818),(1496,8892398125847408255189),(1499,1013428126947328150),(1501,1085496718316200105),(1502,14765695157),(1503,1067474619869798548),(1504,1013420430030348438),(1505,1067470222628659369),(1507,11806407135271785529389),(1509,1711436585125814331),(1512,210014304657455),(1514,93696215424967663082061846),(1516,1693479915003781176),(1520,1720428390076915767),(1521,94569275646117),(1522,563010432735363132),(1526,117110606307492),(1529,210013633912911),(1530,126457259958377),(1531,105561236906039),(1532,1396148323836420134),(1535,105565331071033),(1539,8523323609692205654185),(1542,105564391546937),(1544,8376912496917237589239450678476830),(1546,563009333357977659),(1550,70126220762172394527023240),(1551,563010433809129531),(1554,106663500832919),(1555,64983378735454023477297207),(1560,113812272791734),(1561,123709890928812),(1566,9445800424966601416864),(1568,1153052911347556512),(1573,210014304739375),(1575,126455112474729),(1577,115456548321307236879417374),(1581,72846562344937562890952873),(1582,123709353722004),(1584,1878069771338784859),(1589,114855848934613173391769659),(1593,968380035508920486),(1594,14020088496006164389941),(1598,1720425091273596987),(1599,77380144655275690619691168),(1606,1071984270166909123),(1609,210013633650735),(1613,1013428125940752553),(1614,15705358435),(1615,9445746381771073052848),(1618,15705358447),(1620,72543445338206685835362425),(1622,117110941909173),(1623,13872771297529086025832),(1624,1085491218207981737),(1626,210012828344351),(1627,15495828038394260676661),(1628,14094708654722727190559),(1630,1085491220020011201),(1631,963872582959439930),(1633,72846082585455016682127541),(1637,13872816333525359730792),(1641,968387182535827637),(1645,123157786034344),(1647,8855491099960051826794),(1648,15033376853),(1649,1531994),(1651,72846562344933714600403120),(1656,138554573144173),(1657,15034122361),(1667,7121267470700773654676),(1668,1711499815500619836),(1674,959373385405841557),(1679,15034024057),(1681,111225787599531549674766384),(1682,918837140468826260),(1685,14094366441083625750622),(1692,131957100691567),(1693,105565600006207),(1694,14362288213),(1695,14363033721),(1701,1720433888440361019),(1703,8892344074403931758751),(1704,210019607330910),(1714,963886880973070394),(1719,963875881494323264),(1720,14362935417),(1721,210019607298142)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2444153 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34a044cd71008d 0xa0c0da803308ba 0x163c08b81111366 0x1b7c29780a90902) (w 0xce02b80891666 0xf244d982370369 0x24fc060805f0712 0x14bc253866f0d5e)) (q (w 0x226019804d00ae 0x524035805f1365 0x224337852f0406 0xce02680570066) (w 0x1abc59989c51aa1 0x6cc05040338066 0x554396875f0dea 0xb2c09080a303e2))) (q (q (w 0x25145b5888304aa 0x2264122831b05ae 0x20e43b987850e16 0x127401988331062) (w 0x1abc599886913b6 0xce02388af00ca 0x21ca026c24704f1 0x226c44e883f133e)) (q (w 0x25f4584868880af 0x94c4dc876f0436 0x19618d82d7048a 0x236446d8b95119d) (w 0x2265c388e480d7 0x25f4047c5b10cd1 0x326c42f40a1901a 0xa6c14b88771086)))) (q (q (q (w 0x235426e88a511fe 0x6bc0bb869d0c6a 0xcc48480470142 0x19c2050c9070d5e) (w 0x1aac050401d803a 0x28e0198d3e8143 0x326c42640a9808e 0x23fc34e88810536)) (q (w 0x1704074809e8183 0x291c41987070182 0x3064578b551132 0x2412069c4631295) (w 0x276c0c789b103b2 0x24242d8889910d2 0x1abc05480470182 0x72050c6ab0142))) (q (q (w 0x2e3c069401d827e 0x10c3c940a9877e 0x195c23140438152 0x21aa021c0a90086) (w 0x1f22054c89b031e 0x28c05080331756 0x122c61388988183 0x28c0198b3311aa)) (q (w 0x30464e86af1a76 0x11c355888117ee 0x34e2ee82568183 0xb206ec1f701b9) (w 0x28405186af01a6 0x180c16540d38182 0x291c16b824515e2 0x241c44c88690b62))))) (q (q (q (q (w 0x203c406878512fa 0x122c3dd8b2d1996 0x34c457820311aa 0xcc3578b330146) (w 0x2e72051c0c10142 0x239a069c8e5194a 0x152c47488931a96 0xa840f240e99a56)) (q (w 0x235469e8117966a 0x3ea090c0c10066 0x3a4419869709a2 0x193c34e40e98916) (w 0x2f643580bd1136 0x1f8c4bd83a5127d 0x2bc444e40fb902a 0x45440780fb10da))) (q (q (w 0x122c64e80e9017a 0x3a60d5828c817b 0x313c5fa84d111ca 0xcc09088d5017a) (w 0x2ccc05180c10142 0x1ed2050c8af0d5e 0x282051c77111be 0xcc67980470d56)) (q (w 0x2863dd88808067 0x23f2019c033008d 0x21e205ec8d909b6 0x30646988a717c2) (w 0x1112037c73700dd 0x77427440fb967a 0x1f3c1174115894e 0x3ee31a80fa8243)))) (q (q (q (w 0x5da091c1eb044d 0x402098c5c113f2 0x3ec449405580aa 0x3ee283854b11d2) (w 0x15202bc057113d 0x5da02ac0330606 0x20cc383869d0052 0x4b209ac18d01f6)) (q (w 0x4c434e88ef0a82 0x14bc59986af026a 0x1540c680330dc6 0x48c0d740559212) (w 0x7ac08041238066 0x76446141018066 0x48c46a84dd0263 0x32b202ac6ab00aa))) (q (q (w 0x1c1c657813f8606 0x1abc48480fb1066 0x3ee00280331666 0x18b423a87d91879) (w 0x83c154823f09d2 0xcc17c811b0dc6 0x1ae69e806a82ab 0x83c0aa828f0b11)) (q (w 0x32bc406897d00d6 0x3ec0d7811b0032 0x1ae00280330dc6 0x1b8c159811b0371) (w 0x118428940fb8066 0x150418b858d06ee 0x55631a87af0cd2 0x1b8c17c811b120e)))))) (q (q (q (q (q (w 0x25f440a87ff0066 0x5960c6869d101a 0x337c0c78b3d10b1 0x20344be81651132) (w 0x3ec0c689090d3a 0x1563558055000a 0x23ac01484d71191 0x2ccc3578abb026a)) (q (w 0xcc371806b0246 0x261c08040298d56 0xcc37181150346 0x20ea014c0290a5e) (w 0x337c054885901aa 0x63c55d818d14be 0x27c357802900ae 0x402014c0551a72))) (q (q (w 0x235202bc0330606 0xbe44348a5f0146 0x1a74407810105aa 0x27c0198057031a) (w 0xa60148055193a 0x28c4487405781f6 0x1622035c88510a2 0x293c0aa85410e1e)) (q (w 0x1f8c4be811b00d6 0x1a7440a880d0ffe 0xa402b818d1212 0xcc3718c9d1a72) (w 0xa63558055013e 0x46c0f581bd0375 0x15629780330dc6 0xb6c141802f0189)))) (q (q (q (w 0x2fc096858f089e 0x2ccc02a811b054e 0xa401986e30a5e 0xcc4b6846280ab) (w 0x32a202bc1231652 0x46c15381b90d5e 0x31ca035c0330dc6 0x27b416d8c9f1026)) (q (w 0xa9c3ad807b002a 0x15402b806b0236 0x1aac01480330dc6 0x1a74098809e8053) (w 0x6340d884df124e 0x64049405591f2 0x20cc38380550606 0xcc44c86ab032e))) (q (q (w 0x1e2202ac6af0052 0x1ec49f8235160e 0x1ae5c0892680af 0x6c4049c0c3124d) (w 0xa4019806b1132 0xb6c065406b80aa 0x84c0978b0a8147 0xc0c0768cf28153)) (q (w 0x154014803300d6 0x15616d823c8053 0x225a035c029008d 0x27a401a80750206) (w 0x8ec37085dd174e 0x6ea061c03300d6 0x74c15e81db0c02 0x1ac062c0330236))))) (q (q (q (q (w 0x35602b81908197 0x1ac37081d31386 0x131a07dc0cb0066 0x10a4042868b0e8a) (w 0x261c36384a70956 0xcc370837306f2 0x274436384a6810b 0x94413f84c306f6)) (q (w 0x2ccc35786e11862 0x7940198085067e 0x74c15e80d5010a 0x3ec019823b0dc2) (w 0x21603580c30196 0x249a061c13f0065 0x1ac0628047010a 0x3163578cdb010b))) (q (q (w 0x21405a82070241 0x2a4019829d0102 0x1ac0628081010a 0x249c06280c30066) (w 0x19045274081808e 0x6445d40b58a8e 0xcc04080c50187 0x4fc0624081808e)) (q (w 0xfa040c0810066 0x32f401b403f854e 0x220446a82a703b6 0x31604080330236) (w 0x60429982630e25 0x1b8c65e84810bb6 0x241401b80330236 0x235423780810162)))) (q (q (q (w 0x21442680c5120e 0x1ae03586ab008e 0x204035805d0051 0x2434014c0470066) (w 0x22bc0b3890c8067 0x85c4a5405d8052 0xaac0eb816c80d7 0x21610b84c48103)) (q (w 0x8a2058c93b1185 0x32e40780c58006 0x235426e80b11a79 0x43406d40b1808e) (w 0x184431186310c9a 0x1bac071823b151e 0x163c2be846281ab 0x32c206dc4811752))) (q (q (w 0x1e0454d80c702f6 0x21207dc9db0306 0xfc03d88af18ea 0x88201fc029121a) (w 0x85c2318b6f05aa 0x22bc37587810236 0x226401f8881196e 0x203c38388210006)) (q (w 0x134447280fb0d3a 0x17201fc029121a 0x21641080030452 0xe207dc029121a) (w 0x1dec07488810296 0x27f465e88af01f6 0x4c54d83e9076e 0xfc2e08c4f1a7a))))))) (q (q (q (q (q (q (w 0x2c448288690902 0x235401b8029121a 0x146c028801a8073 0xaf4121401b85de) (w 0x146071803f8476 0x1bac08d8c7f0519 0x338401c80468163 0xfc0be403991aa)) (q (w 0xe4023403f83ae 0x6340eb81828073 0x9942688b7881d3 0x1aa07dc3cd0b36) (w 0x62c47286cf0a9a 0x32e437d84d112b2 0x254c1c3878b17a2 0x203c406882112fa))) (q (q (w 0x2392035c029121a 0x134400281018262 0x2af400d806b0d3a 0x243448480fb1102) (w 0x21a401c83cd01d2 0x34f200dc0370052 0x21a40c6818300ae 0xac0fa801c80af)) (q (w 0x1e1c0ac80268057 0x256426885a90ce2 0xac1968829100a 0x1bec36780ef0f1e) (w 0xe1c3c585c51362 0x1f8c4be80030706 0x242448288210ffe 0x203c40a880d121a)))) (q (q (q (w 0x15bc1e680570d3a 0x6c04f8869068a 0x6e01b80290072 0x243434e8085101d) (w 0x134408040278052 0x242401380050b9e 0x165443e815c804f 0x273421e80690ea6)) (q (w 0x324c04581990df6 0x25f40ea8cb70b8a 0x1c1c41087ff0fc6 0x146c4078815101a) (w 0x2414497869d0a32 0x23b44ed8027013e 0x24344348909115e 0x235401480390036))) (q (q (w 0x6e02388d519c2 0x9e24085db024d 0xe65d081e9151d 0xe6c012805f18b9) (w 0x177400980bb07d2 0x1c4c61940578902 0x1bac2ed8cbd0902 0x6dc592831e80bf)) (q (w 0xf4114406b996a 0xa4486800f109a 0x1fcc3248c10810b 0x14343f7881f04d2) (w 0x1244224861f01be 0x194114408b8a96 0x196457884d0276 0x107420a8741140d))))) (q (q (q (q (w 0x22bc47680650116 0x152c493805f0902 0x2cb456f88e50922 0x3c2fb80850b82) (w 0x24342cd801b0c22 0xab2032c0291212 0xa24375811b0442 0xb5446184d711ca)) (q (w 0x208447c86bf197a 0x203c44c85030a0a 0x243434e803d0dee 0x216014884d1212) (w 0x2e744fd897111c9 0x2a144be863112c6 0x126435e8239103e 0x32f402f85031866))) (q (q (w 0x17e014890d0dd6 0x26543188b73124d 0x1704596805f11f2 0xa4484890d010a) (w 0x204403582d080bf 0x624059834e80d7 0x1ac286803b09e6 0x12442a58b870b62)) (q (w 0xa434e88af121a 0x1ae5d588e48077 0x924085872f00a5 0x87c1728259069e) (w 0x304200bc0170276 0xec2858baf07e2 0x1ac248854b002e 0x24242cd849d0ade)))) (q (q (q (w 0x20ac385879d0ee6 0x1c1c40f897d196a 0x2434457894d104a 0x24ec49340178052) (w 0x1a7459680170077 0x23b44a688250e0e 0x2134032805f115e 0x21a400d890d1212)) (q (w 0x2b5460840178052 0x14e40684910a96 0x2d8c231807d0989 0x192c59f8b2f1496) (w 0xd202fc5dd09fe 0x3fc0b5807702c2 0xaf407b8bc10026 0xfc1ab40658036))) (q (q (w 0x153432086ce807f 0x81465c850b12b2 0x254c06f86bd02ae 0x203c406882112fa) (w 0xa8a035c029121a 0x239465880750206 0x2caa01fc5dd007e 0xfc47c89270122)) (q (w 0xfe00b89090bba 0x25f402e8bbb1ae5 0x1f6407880d1042 0x168409c806d100d) (w 0x1d2c4408abd063a 0xf342eb87e70102 0xa4486817f0b36 0x152c03e869d06ae)))))) (q (q (q (q (q (w 0x22bc48488e50922 0x1b6014890d11da 0x17441081fd0141 0x22bc484806d00be) (w 0x249c26f813080db 0xfc036807d91f2 0x5d200bc869002e 0x83465e8b2d007a)) (q (w 0xf6014884d121a 0x9cc38b81fb12b1 0x1bdc28b8515016a 0xbb4406897d0e46) (w 0x1a7440788210d7e 0x5d201fc029121a 0x21a4484803d0362 0x1d201ec01b002e))) (q (q (w 0x1940bb406d842e 0x35c2040c69d0b82 0x1b400d820d0072 0x242449380398bba) (w 0x22e49d8b2a810b 0x242401c88f9010a 0x243201cc017007a 0x251201ec029042a)) (q (w 0x22642d888830312 0x1c2c34e8ce3115e 0x209441587730e0e 0x2134457803d129a) (w 0xe400b8869121a 0x35bc45240398052 0x15e02b801a807b 0x177426b806d11c9)))) (q (q (q (w 0x203c0018174810b 0x15c04288c28143 0x23e4045892680af 0x5c01c890900ae) (w 0xac2a78790802f 0x2d543d7866900d6 0x1ffc330890719e2 0xa4406897d102a)) (q (w 0xf342b783450d66 0x20841c380df026e 0xae44c869d101e 0x3842858c4b12b1) (w 0x28040ce88af11da 0xcc06f83870056 0x2064410897d0e16 0x1a7409b880f101a))) (q (q (w 0x1984434815f031e 0x178c032402b802e 0x1c2c08f40398056 0x32dc18e88390ee6) (w 0x152c05688811ae6 0x1984434859b11ca 0xe44fc88af002e 0xae01585e30066)) (q (w 0x348c2a781f50e09 0x1ac3d7866908ce 0x241c6788b551a12 0x1ffc40788210cc2) (w 0xa4406897d102a 0x186c28586f68073 0x2264359803880af 0x203c01980031186))))) (q (q (q (q (w 0x21a401581770d3a 0x1f92015c0170cc2 0xabc630818b0cca 0x23e437d85050a86) (w 0x20344be880f00ae 0xe1c34e88170fae 0x1a74407882101be 0xac019807d02be)) (q (w 0x5d2015c01710d2 0x5c3308869031e 0x34468440398056 0x203c20b8821070e) (w 0x33c434e86f703f2 0x65a02bc0290cc2 0x19a467185b103ae 0x2d5402b8171120e))) (q (q (w 0xcc01c856f0cc2 0x127443480170056 0x20402e40578036 0x20cc41887071042) (w 0x5c330886900ae 0x28434e40398072 0x196019886900af 0xe601580f90071)) (q (w 0x17040b88091124d 0xac019803900ae 0x193200bc01710d2 0x38a015ca8f1a9e) (w 0xe637580db1762 0x1ae04181630131 0x3c5278549007d 0xa44868ca5120e)))) (q (q (q (w 0x10640848578807f 0x39c36c86470892 0xabc2a185051526 0x1f5c5578bf300ca) (w 0x203440b882112fa 0x2414434869d101e 0xd144868661002e 0x54403540658052)) (q (w 0x4c15e80c702d2 0x313c2e4806b8476 0x241400d80650b82 0x19649388f9002e) (w 0x15c201fc0f9007d 0x28a44408d73063a 0x22bc47c890d1062 0x3e402e407d8052))) (q (q (w 0x313c2e4807d1042 0x249c47c8905007e 0x194476801710d2 0x172201fc029121a) (w 0x249c4108c4f00fa 0xfc2828a07125e 0x23e403288af11da 0x243400b890510d2)) (q (w 0x15c486403f8052 0x1442e440578052 0x21a402b8051989e 0x15e01f8017120a) (w 0x243443480cb0d39 0xe42e440658052 0x241400d8065189e 0x129201cc03f002e)))))))) (q (q (q (q (q (q (q (w 0x293c37b880f09ce 0x1343da40658d3a 0x142c38c83f509d6 0x37c04e81570c0e) (w 0x1f600788210e46 0x241c007805100c9 0x241401c8ca5193a 0x15c01f890d002e)) (q (w 0x1bac15840398052 0x443da4051862e 0x1444408abd14f2 0x135c46180d5109a) (w 0x2034322897d170e 0x241400d869d149e 0x12442a5803f002e 0x243402b803911ca))) (q (q (w 0x2ec401540118052 0xae62785c901c6 0xac34e8011101d 0xfc00b89050036) (w 0x34c03e88308023 0x446528c9d120e 0x21a400b80570072 0x21a2008c029121a)) (q (w 0xae014890d018a 0x3e411187c709c1 0x20c434e8c93033e 0x241424e802b101e) (w 0x22bc01f856f002e 0xe600d84b30022 0xfd4277804d0e8d 0x74422087250c0a)))) (q (q (q (w 0x1c2c3038c93151a 0x207c41587ed12fa 0x241c007805d104e 0x12cc01c8ca5193a) (w 0x15bc00b890510d2 0x4447688af007e 0x29fa01cc029121a 0x35cc25f81f300ce)) (q (w 0xc407c854b0922 0x2a6c009807f074a 0x1a7404385c90902 0xac3e1880f1062) (w 0xfc00b89050036 0xae01c88e50022 0x22644be80d319c5 0x3c02e8c1f103e))) (q (q (w 0x22bc01c802b194a 0x5c434890d0022 0xa402d40118052 0x226404682d08057) (w 0x242449e880f0006 0x21a400b89050022 0x18ba008c029121a 0xa406640178052)) (q (w 0xe601480f08063 0x196201fc02919e1 0xa42f6404d8052 0x15e01487a880a3) (w 0x9ba02dc02904e9 0x4402340298052 0x1962a786d280bb 0x22ea03ecaf91721))))) (q (q (q (q (w 0x112203fcaed1276 0x1c2c5e58bc71722 0x1632040c82112fa 0x44c37584810abe) (w 0x21619d8b968107 0x234a043ccbf111d 0xa1c05f408b8a0a 0x11c02e89db031a)) (q (w 0x60c0e189da811b 0x2344934091831a 0x1264673408d808e 0xb6c23c8c410b1e) (w 0x63465880a50236 0x276c375823b00ba 0x21a4046805d0306 0x634008405d808e))) (q (q (w 0x60c008408d8126 0x1b4a046c08d10d2 0x2422049c553064e 0x85c594405d80ba) (w 0x1d5a04cc18d011a 0x12dc2d485a30252 0x1b3c47180931346 0x239400187df1062)) (q (w 0xe31b85c31132 0x1740c682650132 0x24e67180110532 0x63413280910005) (w 0x4402e808d0532 0x445c0818c8007 0xbd410d8b748123 0xe941d68823003a)))) (q (q (q (w 0xe1c06f8067097e 0x20843ff8bc10026 0x20c441a88c30f8a 0x152c24884d71066) (w 0x15bc00d88e5173a 0x18dc0c6832f011a 0x60c04980030122 0x21a402e85c30022)) (q (w 0x152001c033120a 0x634001808d0512 0x19200dc011050e 0x3a46b8401d864e) (w 0xe008801b0006 0x6e10c8475173d 0xe023800310d1 0x11c00189db0021))) (q (q (w 0x24ba008c1ad0007 0x273403e405587fa 0x241448382e305c2 0x3e40078c9d0d7e) (w 0xc41083d7081e 0xa9202ec899115e 0xf5c1cc81cd05b6 0x3c01540658006)) (q (w 0x974457829300ca 0xa7c02e805505aa 0x25f440a87e31042 0x2fd434e880f101a) (w 0x3e202ec0030022 0x2f2c16c800f00aa 0x203c410805d1132 0x460088bf50d3a)))))) (q (q (q (q (q (w 0x15600180a912d1 0x73a008c0330022 0x1845de82330482 0x684440405d8006) (w 0x1a74406897d11f2 0x27c0358bf480cb 0x22bc02e80650b82 0x2ef2032c0111132)) (q (w 0xc0a0806b8a06 0xc0d68bf480fb 0x196032889900fa 0x241442680eb1101) (w 0x22645ec880d12a6 0x46008803300ca 0x3e44408ca5129d 0xc0e3801080cb))) (q (q (w 0x22bc0f7890880fb 0x20841c987770006 0x1c2c406897d101e 0x3452046c69d1032) (w 0x56c01a8973034e 0x1c2408149028a 0x2342e0809f17ea 0x1f40318107053e)) (q (w 0x23600180111132 0x22041b683230001 0x1f42598001803a 0x254c4be808d1132) (w 0x24634e880f101a 0x2f2c286850b0529 0x16741da40938eba 0x207c3be897d17f2)))) (q (q (q (w 0x24144408093104a 0x8c1eb8209115e 0x2445fa80070392 0x4444c807d00c6) (w 0x460198003011a 0x19444c402380aa 0x2262032c80d12fa 0x25f425980650002)) (q (w 0x1a74407880d12a6 0x460118011189e 0x20c0ff402399e6 0x27c6278bf512da) (w 0x18140a7806880cb 0xc14e80b080d3 0xc9c034826680fb 0xe4c4d886cf062e))) (q (q (w 0x238c03e89090b8a 0x205440687e312fa 0x19448288990d3a 0xc011856f0966) (w 0x18fc28c808080cb 0x504407880d1032 0x313a034c9b10d3a 0x16c446a80691936)) (q (w 0x19448288af1132 0xcc00180230022 0x19659086048047 0xc01180110185) (w 0x2c0c4d3806480fb 0x92c4be89530ace 0x645fa40658646 0x192040c0030d3a))))) (q (q (q (q (w 0x20344be89530002 0x22644408081101e 0x8c259807d0ade 0xc0678a9a8003) (w 0x313c5fa84db11f2 0x26c403489090b82 0x2414457889911aa 0x4401980011a76)) (q (w 0x4649380018046 0x42011c1ef189d 0x32f2008c003038e 0x1bac0c381cb1866) (w 0x18c465285c50c46 0x152c14e8ac9149e 0x239426b88c3124e 0x27a032c003120a))) (q (q (w 0x4449380650046 0x239425d80030002 0x13c00140118002 0x35c00c81ae8047) (w 0x249c19189b11212 0x4448288991102 0x18fa008c0030002 0x1074224404f8636)) (q (w 0x1c2c5e58b91178e 0x2064027882112fa 0x1a740a0880f101a 0x2e446a404f9362) (w 0x13c62784d102a6 0x22bc44c88e50b62 0xc0088001120a 0xacc04d40018066)))) (q (q (q (w 0x15a008c0030236 0x2352027c0030566 0x79c62e40498092 0xc030896901da) (w 0x1bdc5e5805080cb 0x1f61fe827680d3 0xa040cb5b0d39 0xec0004083977a)) (q (w 0x24612b8002811b 0xc00c81ed0001 0x16d400786a28127 0x1f2c28183b9167e) (w 0xc5c53680970b0e 0xbc0888ba500ee 0x176c150824d0f9e 0x4049808d0902))) (q (q (w 0x31f4467402f8006 0x1de02885091122 0x25e4b18c5b0069 0x26600180b90119) (w 0x18e00180630c45 0x1040f181e10299 0x12042ed806301ea 0x71c00140418006)) (q (w 0x1841308c5c80c7 0x245405b409b8006 0x161c012854101fa 0xc0888c330572) (w 0x150448a8bec804b 0xc01185870286 0x8c28183a28047 0x18c44b18111004a))))))) (q (q (q (q (q (q (w 0x12042ed809b0d12 0x10401480628047 0x234049802f0132 0x1f2c04a40258002) (w 0x30740e283b9012e 0x176c15b80131536 0x23400080030902 0x23420286228083)) (q (w 0x5a031c0030082 0x4c5c983e90862 0x18c0018481056e 0x23400085db0082) (w 0x9c10882848027 0x176c32580f5167e 0x252401040178902 0x8744b186890436))) (q (q (w 0x86c4a48d648043 0x161c08889630d12 0x4095811d0042 0x207c4be80888043) (w 0xe8a013c69f04ee 0x140c4a4821b144a 0x4ac08e80211aca 0x24ec0138d3b001e)) (q (w 0xbc69d84810bb6 0x24c0098017004a 0x3592009c001011a 0x2392010c12b182a) (w 0x20943be8a190972 0x4746b280211796 0x4c49d86110256 0x24c01780250002)))) (q (q (q (w 0x2f8c5c680808027 0x25a400282d505fe 0xef45348071195a 0x8600182b30146) (w 0x394012c3931131 0xd74017c0f9004f 0x106000801316ce 0x2bb2031c20b1651)) (q (w 0x3c37b85030036 0x4c0108071000a 0x415980a300c6 0x236a00dc0030032) (w 0x1424031c8990726 0x3c00d869d0dee 0x1c40108041000a 0xc00980010032))) (q (q (w 0x8600286f68037 0x2422020c5e30121 0x3e40408a67011e 0x1434e880d12fa) (w 0x4c00d80010082 0x22628180828103 0x1a74407882104ee 0x4c00d8041000a)) (q (w 0x10c03b408d8002 0x20844be827700fa 0x1434e880f101a 0x4c00d80010082) (w 0x1bda021c081011a 0x3c02080050d3e 0x404680810086 0x1402540418026))))) (q (q (q (q (w 0xcd42e0804a8087 0x6c0208013077e 0xa2c021404b8002 0xc00d80410026) (w 0x6e41089168027 0x4c69f4041901e 0x2c8462940138096 0x10e12583231606)) (q (w 0x10c443404b9102 0x3d4099848280ef 0x177411d805f13d2 0x206284808a80fb) (w 0x2c4045c0131175 0x236001804f053a 0x166c448804310f1 0x166c025408f8002))) (q (q (w 0x20344a9897d0cc2 0x2342fb88990d3a 0x4009807d165a 0xcdc33e80d88097) (w 0x1bac08c8cc31426 0x13c000829d0116 0x12c31083010c46 0x164175407d8006)) (q (w 0x27a45258c8d006a 0x188c32585dd174e 0x254c04740358006 0x1bdc406850912fa) (w 0x1f401a8b2d0d3a 0x4c027804b0c22 0x433080f90bee 0x10e021887a806b)))) (q (q (q (w 0xc01a80d7124d 0xd601a8013035e 0x166c44c839300ed 0x25f407c85f70002) (w 0x5dc34e880d12a6 0x227a027c0130097 0x166000859b00ee 0xd4000826d009d)) (q (w 0x1f632a8c8c80ef 0x4c0bb80250d39 0x1f41bf402580b2 0x1f3c13d898d047a) (w 0x2bc0278003053a 0x401a801300ee 0x183c0df8968809f 0x25b41eb865507fe))) (q (q (w 0x1660018bc3180e 0x16400980350095 0x1a7407c80270002 0x13c009803502ee) (w 0x1f3c0308d06804f 0x9c0578001053a 0x9400180350026 0x254c4be80f90bee)) (q (w 0xd40bb869d101a 0xbc34e40258026 0x4c012803502ee 0x2eec0164025809e) (w 0x9e00180250002 0x34540cd819504bd 0x292c64680310d1a 0x177402f89e90eea)))))) (q (q (q (q (q (w 0xd22016c0030c96 0x7dc0338271009a 0x15043fb84c50402 0xed441789a7196a) (w 0x25f44a9870b115e 0x2cb434e880d1032 0x166c0138d3b005a 0x198407c85f70026)) (q (w 0x22a013c001004a 0xb6013800100be 0xd2422381f70fed 0x1aec32d831b0c2a) (w 0x9dc00e850900a2 0x19842fb80010b36 0x2064385880d12fa 0x2084013889900d2))) (q (q (w 0xb4596869d101e 0x9e07c80250026 0x254c5c380431125 0xb6000859b12fa) (w 0xf40438a571779 0x2eec69d802d103e 0x19842fb80130002 0x14c635402d8006)) (q (w 0x7440788210dee 0x22434e880d12fa 0x1984000859b010e 0x3e4013802d165a) (w 0x9c0d780250026 0x20c031401d8026 0x9413b85030a12 0x1a74407882101f2)))) (q (q (q (w 0x7600e801302ee 0xc00e806b0139 0x1a7402e8b2c804b 0x4c01288250e0e) (w 0x9e0768002804b 0x96012801d0051 0xb62ee806d00fd 0x9600980250f91)) (q (w 0x1d43dd8541105d 0x2f2c40f897d0bba 0x3c0008899115e 0x1a72017c025003a) (w 0x3c0098b2d0082 0xbe012802f003a 0xbc00181c7124d 0x6a014c01d0052))) (q (q (w 0x374540401b801e 0xd241a586d70da2 0x207c69d88770f06 0x1eec016856f09ba) (w 0x6bc45d88d51796 0x22644578967024a 0x203c418869d165a 0x94014801b0f2e)) (q (w 0x7400780130002 0x203c012801a8003 0x4c00081770d3a 0xa000c033003a) (w 0xa6c4584013808a 0x17a4067401b909e 0x347a00ec0031536 0xa012c00300e2))))) (q (q (q (q (w 0x9601280298172 0x9446a8071006d 0xa1c02b40258006 0x24fa016c0030002) (w 0xc00c8cd30776 0xbe493802d1176 0x12ec47281a9006d 0xc017802d11aa)) (q (w 0x33cc017c013005b 0xc464d8d3c8063 0x2ffc001802f11aa 0xb46068001005a) (w 0x137443b40018002 0x338c000402d90f2 0x1c411888ba805f 0x41a882b305e6))) (q (q (w 0x1e409e40318006 0x46c37580110442 0xd4417988bb035e 0x4600a80030002) (w 0x645c0822d124d 0x4400180010062 0x2c3e540118062 0xb4c0048ce304ba)) (q (w 0x1cc1b9810f01e6 0xacc179832f0382 0xd4401c80c30006 0xc00880250002) (w 0x8b400c87c88013 0x9400083510012 0xc02480098006 0x235400e8d3c8017)))) (q (q (q (w 0x2a008c0030172 0x24009400b99c2 0x2e00588bb0033 0x2e43e440118022) (w 0x2e00580110006 0x46126833b1749 0xc150840b0001 0x29c31e801a803b)) (q (w 0xc5c00780bd0746 0x44938b1b0d66 0x20400182a10012 0x6c2ed80108037) (w 0x460018001003a 0x6e25585030325 0x208400ec00300c2 0x21040008bd9101e))) (q (q (w 0x96008803b0012 0x20344be8ce10181 0xec004884117b2 0x2c0178011004a) (w 0xe7400f800c8023 0x24e4217805b1a4a 0xc03080010956 0x22ec017800b0022)) (q (w 0xbf4003400d8022 0xc4b480ed03ce 0x1ec04287d4800f 0xc1508b0b1636) (w 0x3400080071a7e 0x203c410801a800f 0x46420800117b2 0x2ac61283170209))))))))) (q (q (q (q (q (w 0x258c2c1857b0046 0x1a243478143001e 0x14b45df8d25002e 0x26c32e80831866) (w 0x3424080010bb6 0xc030800b0012 0x2400380610022 0x1ba007c0030016)) (q (w 0x2bf45ea871b049e 0x32d41358787063a 0x213448288810b3e 0x12cc4be8953115e) (w 0x21045ec8d3f101a 0x34fa008c0030012 0x1c00780111276 0x2eda003c00b005e))) (q (q (w 0x19434f400f943e 0x32431e81248023 0x96c16a8be50d66 0x34fc58d80a9062e) (w 0xc03282a10002 0x1ec109800e802f 0xa840d7822b1616 0x5400880170006)) (q (w 0x34005802f00ca 0x74000400d800e 0x210434e880f1042 0x2c0038b2d001a) (w 0x1c3e4400b8012 0x29a003c0330016 0x4c25588410a06 0x2e00180610012)))) (q (q (q (w 0xa006c2fb0005 0x2c2c001400f80c2 0x564b480028023 0xfa001c1170005) (w 0x15400580178d66 0x2400380010026 0x51a005c92719e6 0x5400887bb02e6)) (q (w 0x2c013800d124e 0x2d9c45d40118002 0x46008800b124e 0x4e0008007002d) (w 0x1a7440788210056 0x644208007000a 0x1601780110012 0x2400388410041))) (q (q (w 0x4c45d81d9002b 0xbc04080110016 0x52002c927000a 0x140c0068027002e) (w 0x3c01484ab18ba 0x600280070002 0x22042848bf70ded 0x1c04f800911aa)) (q (w 0xbc00080030026 0x2e34f8014800b 0x3601780010d3d 0x1bdc42982910059) (w 0x1c0ec8177001a 0x1400180010012 0xc009800b0026 0x469f8001005e))))) (w 0x470066 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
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
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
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
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1129 7),Z1884,Z2712⟩,⟨⟨Z519,(R (R Z4070 u50 50) u114 114),Z519,Z519⟩,(R (R Z1372 u89 89) u123 123),Z2054,Z2903⟩,⟨⟨(R u71 Z730 71),Z4144,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1519,(R Z2324 u105 105),Z3325⟩,⟨Z952,(R u1 Z1653 1),Z2476,Z3579⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3874,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1176,(R u70 Z1935 70),Z2782⟩,⟨⟨Z596,Z4087,Z596,Z596⟩,(R u76 Z1404 76),Z2124,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u1 Z798 1),Z4165,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u63 Z1544 63),Z2357,Z3382⟩,⟨Z990,(R (R Z1744 u66 66) u114 114),Z2610,Z3633⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4035,(R u1 Z383 1),(R u1 Z383 1)⟩,(R Z1213 u72 72),(R u7 Z1973 7),(R u63 Z2820 63)⟩,⟨⟨(R u6 Z650 6),Z4105,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u76 Z1420 76),Z2214,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z873,(R Z1584 u127 127),Z2382,Z3469⟩,⟨(R Z1053 u69 69),Z1783,Z2647,Z3710⟩⟩,⟨⟨⟨(R u76 Z463 76),Z4052,(R u76 Z463 76),(R u76 Z463 76)⟩,(R (R Z1320 u89 89) u122 122),Z2011,Z2859⟩,⟨⟨(R u7 Z694 7),Z4123,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1490,(R u44 (R Z2245 u12 12) 44),Z3305⟩,⟨(R Z924 u3 3),Z1623,Z2419,Z3519⟩,⟨(R u70 Z1095 70),(R Z1846 u108 108),Z2682,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3839,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1144 71),(R Z1901 u69 69),(R Z2722 u61 61)⟩,⟨⟨(R u76 Z556 76),Z4074,(R u76 Z556 76),(R u76 Z556 76)⟩,Z1376,(R u57 Z2067 57),Z2908⟩,⟨⟨(R (R Z760 u8 8) u12 12),(R (R Z4149 u50 50) u114 114),(R (R Z760 u8 8) u12 12),(R (R Z760 u8 8) u12 12)⟩,Z1525,Z2335,Z3335⟩,⟨Z964,(R u65 Z1670 65),(R Z2484 u108 108),Z3596⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3878,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1186 u8 8),(R u70 Z1944 70),(R Z2800 u114 114)⟩,⟨⟨Z607,Z4092,Z607,Z607⟩,Z1408,(R (R Z2165 u105 105) u108 108),(R (R Z3103 u108 108) u123 123)⟩,⟨(R u1 Z808 1),(R u63 Z1552 63),Z2361,Z3388⟩,⟨Z1000,Z1754,(R Z2619 u59 59),Z3644⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4039,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1226 57),Z1979,Z2829⟩,⟨⟨(R u70 Z664 70),Z4109,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1430,(R (R Z2221 u108 108) u123 123),Z3200⟩,⟨(R (R Z895 u66 66) u114 114),(R Z1609 u64 64),(R u63 Z2392 63),Z3488⟩,⟨Z1057,(R Z1795 u67 67),Z2655,Z3729⟩⟩,⟨⟨⟨Z490,(R (R Z4056 u50 50) u114 114),Z490,Z490⟩,Z1333,Z2025,Z2865⟩,⟨⟨(R u7 Z701 7),Z4127,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1496,Z2280,Z3309⟩,⟨Z929,Z1628,(R Z2432 u127 127),Z3546⟩,⟨(R u70 Z1102 70),(R Z1851 u108 108),Z2692,Z3803⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),Z3860,(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12)⟩,(R u71 Z1152 71),(R u6 Z1912 6),Z2753⟩,⟨⟨(R u76 Z565 76),Z4079,(R u76 Z565 76),(R u76 Z565 76)⟩,Z1382,(R u57 Z2076 57),(R u57 Z2926 57)⟩,⟨⟨(R u76 Z772 76),Z4154,(R u76 Z772 76),(R u76 Z772 76)⟩,Z1530,Z2341,Z3353⟩,⟨Z974,(R (R Z1716 u2 2) u50 50),(R u57 Z2499 57),Z3610⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3882,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1196,(R u70 Z1950 70),Z2806⟩,⟨⟨(R Z628 u69 69),Z4096,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1412,(R (R Z2169 u108 108) u122 122),(R u125 (R u121 Z3148 121) 125)⟩,⟨(R u65 Z824 65),Z1562,Z2368,Z3415⟩,⟨Z1009,(R Z1769 u3 3),Z2630,Z3663⟩⟩,⟨⟨⟨Z440,Z4043,Z440,Z440⟩,Z1269,(R u71 Z1994 71),Z2838⟩,⟨⟨(R u70 Z674 70),Z4114,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1454 u61 61),(R u44 Z2226 44),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨Z900,Z1614,(R u63 Z2399 63),Z3498⟩,⟨(R u6 Z1069 6),(R u44 Z1819 44),Z2665,Z3752⟩⟩,⟨⟨⟨(R u76 Z501 76),Z4060,(R u76 Z501 76),(R u76 Z501 76)⟩,(R Z1347 u59 59),Z2038,(R Z2884 u64 64)⟩,⟨⟨(R u71 Z714 71),Z4132,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1502,(R Z2297 u61 61),(R Z3313 u127 127)⟩,⟨Z937,Z1634,(R u44 Z2436 44),Z3564⟩,⟨(R u7 Z1113 7),Z1860,(R Z2696 u114 114),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3864,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1158,(R u6 Z1921 6),Z2762⟩,⟨⟨(R (R u76 Z577 76) u108 108),(R (R Z4083 u50 50) u114 114),(R (R u76 Z577 76) u108 108),(R (R u76 Z577 76) u108 108)⟩,Z1390,(R u57 Z2083 57),Z3052⟩,⟨⟨Z781,Z4159,Z781,Z781⟩,Z1535,Z2346,Z3375⟩,⟨Z981,Z1724,(R Z2511 u50 50),Z3616⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3886,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1204,(R u7 Z1962 7),(R u63 Z2814 63)⟩,⟨⟨(R u6 Z642 6),Z4100,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1416,(R u44 Z2177 44),Z3158⟩,⟨Z847,Z1571,Z2374,Z3441⟩,⟨Z1031,Z1775,(R Z2643 u113 113),Z3696⟩⟩,⟨⟨⟨Z453,Z4048,Z453,Z453⟩,(R Z1295 u58 58),(R u71 Z2002 71),(R Z2853 u127 127)⟩,⟨⟨Z682,Z4118,Z682,Z682⟩,Z1485,(R u44 Z2234 44),Z3301⟩,⟨Z907,Z1619,Z2410,Z3506⟩,⟨(R u6 Z1077 6),Z1832,Z2678,Z3763⟩⟩,⟨⟨⟨(R u76 Z507 76),Z4066,(R u76 Z507 76),(R u76 Z507 76)⟩,Z1356,Z2045,Z2896⟩,⟨⟨(R u71 Z723 71),(R (R Z4140 u50 50) u114 114),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1511,(R u125 Z2305 125),Z3319⟩,⟨(R Z947 u67 67),Z1638,(R Z2459 u64 64),Z3572⟩,⟨(R u7 Z1122 7),(R Z1875 u5 5),Z2703,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3833,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1130 7),Z1890,Z2713⟩,⟨⟨(R Z526 u67 67),Z4071,(R Z526 u67 67),(R Z526 u67 67)⟩,(R Z1373 u123 123),(R Z2059 u72 72),Z2904⟩,⟨⟨(R u71 Z732 71),Z4145,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1520,Z2329,Z3328⟩,⟨Z955,(R u1 Z1655 1),Z2477,Z3589⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3875,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1178,(R u70 Z1938 70),Z2783⟩,⟨⟨Z599,Z4088,Z599,Z599⟩,Z1405,(R Z2142 u58 58),(R (R Z3100 u122 122) u123 123)⟩,⟨(R u1 Z802 1),(R u63 Z1547 63),Z2358,Z3384⟩,⟨Z993,(R (R Z1745 u66 66) u114 114),(R Z2615 u59 59),Z3635⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4036,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u57 Z1220 57),(R u7 Z1974 7),(R u63 Z2821 63)⟩,⟨⟨(R u6 Z651 6),(R (R Z4106 u50 50) u114 114),(R u6 Z651 6),(R u6 Z651 6)⟩,(R u76 Z1421 76),(R (R (R Z2217 u105 105) u108 108) u123 123),(R u125 Z3186 125)⟩,⟨Z876,(R Z1586 u127 127),(R u63 Z2385 63),Z3470⟩,⟨(R Z1054 u69 69),Z1786,Z2652,Z3718⟩⟩,⟨⟨⟨Z466,Z4053,Z466,Z466⟩,(R Z1321 u122 122),Z2013,Z2860⟩,⟨⟨(R u7 Z695 7),Z4124,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1491,(R u44 (R Z2247 u12 12) 44),Z3306⟩,⟨Z925,Z1625,Z2421,Z3521⟩,⟨(R u70 Z1097 70),(R Z1847 u108 108),Z2683,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1146 71),(R Z1902 u69 69),(R Z2724 u61 61)⟩,⟨⟨(R u76 Z558 76),Z4075,(R u76 Z558 76),(R u76 Z558 76)⟩,Z1377,(R u57 Z2070 57),Z2909⟩,⟨⟨(R (R Z761 u8 8) u12 12),(R (R Z4150 u50 50) u114 114),(R (R Z761 u8 8) u12 12),(R (R Z761 u8 8) u12 12)⟩,Z1526,Z2337,Z3339⟩,⟨Z966,(R u65 Z1673 65),Z2485,Z3602⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3879,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1191,(R u70 Z1946 70),(R Z2801 u114 114)⟩,⟨⟨Z618,Z4093,Z618,Z618⟩,(R u76 Z1409 76),(R (R (R Z2166 u105 105) u108 108) u122 122),(R u125 (R u121 Z3136 121) 125)⟩,⟨(R u1 Z811 1),(R u63 Z1553 63),Z2362,Z3390⟩,⟨Z1001,Z1760,(R Z2620 u59 59),Z3645⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4040,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u57 Z1229 57),(R u71 Z1988 71),Z2833⟩,⟨⟨(R u70 Z667 70),Z4110,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1450 u61 61),(R (R Z2222 u105 105) u123 123),(R Z3210 u122 122)⟩,⟨(R (R Z896 u66 66) u114 114),(R Z1610 u64 64),(R u63 Z2394 63),Z3489⟩,⟨(R u6 Z1063 6),(R Z1798 u67 67),Z2656,Z3733⟩⟩,⟨⟨⟨Z493,Z4057,Z493,Z493⟩,(R Z1344 u59 59),Z2028,(R Z2880 u64 64)⟩,⟨⟨(R u7 Z703 7),Z4128,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1497,Z2281,Z3310⟩,⟨Z931,Z1629,(R Z2433 u127 127),Z3550⟩,⟨(R u70 Z1103 70),Z1852,Z2693,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u76 Z187 76),Z3861,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u71 Z1153 71),(R u6 Z1914 6),Z2755⟩,⟨⟨(R u76 Z567 76),Z4080,(R u76 Z567 76),(R u76 Z567 76)⟩,Z1384,(R u57 Z2078 57),(R u57 Z2927 57)⟩,⟨⟨Z775,Z4155,Z775,Z775⟩,Z1531,Z2342,Z3357⟩,⟨Z976,(R (R Z1717 u2 2) u50 50),(R u57 Z2502 57),Z3613⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3883,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1198,(R u70 Z1951 70),Z2807⟩,⟨⟨(R u6 Z635 6),Z4097,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u76 Z1413 76),Z2170,(R u125 (R u121 Z3149 121) 125)⟩,⟨(R u65 Z830 65),Z1563,Z2369,Z3417⟩,⟨Z1022,(R Z1770 u3 3),Z2639,Z3675⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u12 12),Z4044,(R (R Z443 u2 2) u12 12),(R (R Z443 u2 2) u12 12)⟩,(R Z1291 u58 58),(R u71 Z1997 71),Z2839⟩,⟨⟨(R u70 Z676 70),Z4115,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1475 u89 89),(R u44 Z2228 44),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨Z902,Z1615,(R u63 Z2401 63),Z3500⟩,⟨(R u6 Z1071 6),Z1826,Z2666,Z3756⟩⟩,⟨⟨⟨(R u76 Z503 76),Z4063,(R u76 Z503 76),(R u76 Z503 76)⟩,(R Z1348 u59 59),Z2040,Z2888⟩,⟨⟨(R u71 Z717 71),(R (R Z4133 u50 50) u114 114),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1508,(R Z2299 u61 61),(R Z3314 u127 127)⟩,⟨Z939,Z1635,(R u44 Z2440 44),Z3566⟩,⟨(R u7 Z1116 7),Z1866,(R Z2697 u114 114),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3866,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1163,(R u6 Z1924 6),Z2767⟩,⟨⟨(R (R u76 Z578 76) u108 108),Z4084,(R (R u76 Z578 76) u108 108),(R (R u76 Z578 76) u108 108)⟩,Z1393,Z2086,(R u44 Z3072 44)⟩,⟨⟨(R u76 Z784 76),Z4160,(R u76 Z784 76),(R u76 Z784 76)⟩,(R u63 Z1538 63),Z2348,Z3376⟩,⟨Z982,Z1730,Z2594,Z3619⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4032,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1207,(R u7 Z1967 7),(R u63 Z2815 63)⟩,⟨⟨(R u6 Z644 6),Z4102,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u76 Z1417 76),Z2181,Z3178⟩,⟨Z856,Z1572,Z2377,Z3443⟩,⟨Z1032,Z1777,(R (R Z2644 u113 113) u123 123),Z3701⟩⟩,⟨⟨⟨Z457,Z4049,Z457,Z457⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z2003 71),(R Z2854 u127 127)⟩,⟨⟨Z686,Z4119,Z686,Z686⟩,Z1486,(R u44 Z2235 44),Z3302⟩,⟨Z913,Z1620,Z2412,Z3510⟩,⟨(R u70 Z1086 70),Z1835,Z2679,Z3773⟩⟩,⟨⟨⟨(R u76 Z510 76),Z4067,(R u76 Z510 76),(R u76 Z510 76)⟩,Z1365,Z2048,Z2897⟩,⟨⟨(R u71 Z726 71),Z4141,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1512,(R u125 Z2312 125),Z3320⟩,⟨(R Z948 u67 67),Z1639,Z2464,Z3574⟩,⟨(R u7 Z1124 7),Z1879,Z2704,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3835,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1139 71),Z1895,Z2719⟩,⟨⟨(R u76 Z554 76),Z4072,(R u76 Z554 76),(R u76 Z554 76)⟩,(R (R Z1374 u89 89) u123 123),(R Z2060 u72 72),Z2906⟩,⟨⟨Z735,(R (R Z4147 u50 50) u114 114),Z735,Z735⟩,Z1522,Z2332,Z3331⟩,⟨Z956,(R u1 Z1658 1),(R Z2482 u108 108),Z3591⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3876,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1181,(R u70 Z1940 70),Z2793⟩,⟨⟨(R Z601 u5 5),Z4090,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1406,Z2161,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨(R u1 Z804 1),(R u63 Z1549 63),Z2359,Z3385⟩,⟨Z998,Z1746,(R Z2616 u59 59),Z3641⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4037,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1223 57),(R u7 Z1976 7),(R u63 Z2823 63)⟩,⟨⟨(R u6 Z653 6),Z4107,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1423,(R (R (R Z2219 u105 105) u108 108) u123 123),(R u125 Z3187 125)⟩,⟨Z882,Z1587,(R u63 Z2388 63),Z3472⟩,⟨(R Z1055 u69 69),Z1789,Z2653,Z3719⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4054,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1322,Z2019,Z2862⟩,⟨⟨(R u7 Z697 7),(R (R Z4125 u50 50) u114 114),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1492,Z2276,Z3307⟩,⟨Z926,Z1626,(R Z2429 u127 127),Z3522⟩,⟨(R u70 Z1099 70),(R Z1849 u108 108),Z2690,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3858,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1148 71),(R Z1903 u69 69),(R Z2726 u61 61)⟩,⟨⟨(R u76 Z559 76),Z4077,(R u76 Z559 76),(R u76 Z559 76)⟩,Z1379,(R u57 Z2072 57),Z2910⟩,⟨⟨Z768,(R (R Z4151 u50 50) u114 114),Z768,Z768⟩,Z1528,Z2339,Z3341⟩,⟨Z972,(R u65 Z1679 65),(R Z2486 u108 108),Z3606⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3880,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1193,(R u70 Z1947 70),(R Z2802 u114 114)⟩,⟨⟨Z619,Z4094,Z619,Z619⟩,Z1410,(R (R (R Z2167 u105 105) u108 108) u122 122),(R u125 (R u121 Z3137 121) 125)⟩,⟨Z814,Z1555,Z2366,Z3412⟩,⟨Z1002,Z1763,Z2626,Z3651⟩⟩,⟨⟨⟨Z421,(R (R Z4041 u50 50) u114 114),Z421,Z421⟩,(R u57 Z1231 57),(R u71 Z1991 71),Z2835⟩,⟨⟨(R u70 Z670 70),Z4111,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1451 u61 61),(R u44 Z2224 44),(R u63 Z3231 63)⟩,⟨(R (R Z897 u66 66) u114 114),(R Z1612 u64 64),(R u63 Z2396 63),Z3491⟩,⟨(R u6 Z1065 6),Z1799,Z2657,Z3735⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u12 12),Z4058,(R (R Z495 u3 3) u12 12),(R (R Z495 u3 3) u12 12)⟩,(R Z1345 u59 59),(R Z2033 u8 8),(R Z2881 u64 64)⟩,⟨⟨(R u7 Z704 7),Z4129,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1499,Z2283,(R Z3311 u127 127)⟩,⟨Z933,Z1632,(R Z2434 u127 127),Z3551⟩,⟨Z1105,Z1857,(R Z2694 u114 114),Z3806⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3862,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u71 Z1155 71),(R u6 Z1915 6),Z2756⟩,⟨⟨(R (R u76 Z575 76) u108 108),Z4081,(R (R u76 Z575 76) u108 108),(R (R u76 Z575 76) u108 108)⟩,Z1386,(R u57 Z2080 57),(R u57 Z2928 57)⟩,⟨⟨(R u76 Z777 76),Z4156,(R u76 Z777 76),(R u76 Z777 76)⟩,Z1532,Z2343,Z3372⟩,⟨Z978,Z1720,(R u57 Z2503 57),Z3614⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3884,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1200,Z1952,(R u63 Z2808 63)⟩,⟨⟨(R u6 Z638 6),Z4098,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1414,(R u44 Z2172 44),(R u125 (R u121 Z3150 121) 125)⟩,⟨(R (R Z840 u89 89) u113 113),Z1565,Z2371,Z3425⟩,⟨(R Z1025 u5 5),Z1773,(R (R Z2641 u113 113) u123 123),Z3686⟩⟩,⟨⟨⟨(R u76 Z450 76),Z4045,(R u76 Z450 76),(R u76 Z450 76)⟩,(R Z1292 u58 58),(R u71 Z1999 71),Z2844⟩,⟨⟨(R u70 Z677 70),(R (R Z4116 u50 50) u114 114),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1481,(R u44 Z2229 44),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z903,Z1616,Z2404,Z3501⟩,⟨(R u6 Z1073 6),Z1828,Z2667,Z3757⟩⟩,⟨⟨⟨(R u76 Z504 76),Z4064,(R u76 Z504 76),(R u76 Z504 76)⟩,Z1353,Z2042,Z2889⟩,⟨⟨(R u71 Z720 71),Z4137,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1509,(R Z2300 u61 61),Z3317⟩,⟨Z942,Z1636,(R u44 Z2442 44),Z3568⟩,⟨(R u7 Z1118 7),Z1869,(R Z2699 u114 114),Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3868,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1168,(R u6 Z1925 6),Z2768⟩,⟨⟨(R (R u76 Z579 76) u108 108),Z4085,(R (R u76 Z579 76) u108 108),(R (R u76 Z579 76) u108 108)⟩,Z1402,Z2117,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R Z789 u72 72),Z4162,(R Z789 u72 72),(R Z789 u72 72)⟩,(R u63 Z1541 63),Z2351,Z3378⟩,⟨Z986,(R (R Z1742 u66 66) u114 114),Z2601,Z3620⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4033,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1210 u72 72),(R u7 Z1968 7),(R u63 Z2817 63)⟩,⟨⟨(R u6 Z647 6),Z4103,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u76 Z1418 76),Z2183,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R (R Z868 u2 2) u50 50),(R Z1582 u127 127),Z2379,Z3445⟩,⟨Z1035,Z1778,(R Z2645 u123 123),Z3703⟩⟩,⟨⟨⟨(R u76 Z459 76),Z4050,(R u76 Z459 76),(R u76 Z459 76)⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z2004 71),(R Z2856 u127 127)⟩,⟨⟨(R u7 Z688 7),Z4120,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1487,(R u44 Z2237 44),Z3303⟩,⟨(R Z919 u3 3),Z1621,Z2413,Z3512⟩,⟨(R u70 Z1089 70),Z1837,Z2680,Z3774⟩⟩,⟨⟨⟨Z513,Z4068,Z513,Z513⟩,(R (R Z1370 u89 89) u123 123),Z2049,Z2898⟩,⟨⟨(R u71 Z727 71),Z4142,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1513,(R u125 Z2316 125),Z3321⟩,⟨(R Z950 u67 67),(R u1 Z1647 1),Z2470,Z3575⟩,⟨(R u7 Z1126 7),Z1880,Z2706,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3837,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u71 Z1142 71),(R Z1900 u69 69),(R Z2721 u61 61)⟩,⟨⟨(R u76 Z555 76),Z4073,(R u76 Z555 76),(R u76 Z555 76)⟩,Z1375,(R Z2063 u72 72),Z2907⟩,⟨⟨Z739,(R (R Z4148 u50 50) u114 114),Z739,Z739⟩,Z1523,Z2333,Z3333⟩,⟨Z962,(R u1 Z1659 1),(R Z2483 u108 108),Z3593⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3877,(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1184 u8 8),(R u70 Z1941 70),Z2794⟩,⟨⟨(R Z602 u5 5),Z4091,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u76 Z1407 76),(R (R (R Z2164 u105 105) u108 108) u122 122),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨(R u1 Z806 1),(R u63 Z1550 63),Z2360,Z3386⟩,⟨Z999,Z1752,(R Z2618 u59 59),Z3642⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4038,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1225 57),(R u7 Z1978 7),(R u63 Z2824 63)⟩,⟨⟨(R u70 Z661 70),Z4108,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1428,(R (R (R Z2220 u105 105) u108 108) u123 123),(R u125 Z3194 125)⟩,⟨(R (R Z894 u66 66) u114 114),Z1598,(R u63 Z2390 63),Z3483⟩,⟨(R Z1056 u69 69),(R Z1794 u67 67),Z2654,Z3725⟩⟩,⟨⟨⟨Z474,Z4055,Z474,Z474⟩,Z1327,Z2023,Z2863⟩,⟨⟨(R u7 Z700 7),Z4126,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1494,Z2278,Z3308⟩,⟨Z928,Z1627,(R Z2431 u127 127),Z3524⟩,⟨(R u70 Z1100 70),(R Z1850 u108 108),Z2691,Z3794⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3859,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u71 Z1150 71),Z1905,(R Z2749 u113 113)⟩,⟨⟨(R u76 Z564 76),Z4078,(R u76 Z564 76),(R u76 Z564 76)⟩,Z1380,(R u57 Z2074 57),Z2911⟩,⟨⟨(R u76 Z771 76),Z4153,(R u76 Z771 76),(R u76 Z771 76)⟩,Z1529,Z2340,Z3351⟩,⟨Z973,(R (R Z1687 u105 105) u113 113),(R Z2487 u108 108),Z3608⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3881,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1194,(R u70 Z1949 70),(R Z2804 u114 114)⟩,⟨⟨(R Z627 u69 69),(R (R Z4095 u50 50) u114 114),(R Z627 u69 69),(R Z627 u69 69)⟩,(R u76 Z1411 76),(R (R Z2168 u105 105) u122 122),(R u125 (R u121 Z3138 121) 125)⟩,⟨(R u65 Z821 65),Z1561,Z2367,Z3413⟩,⟨Z1003,(R Z1768 u3 3),Z2627,Z3661⟩⟩,⟨⟨⟨Z431,Z4042,Z431,Z431⟩,(R u57 Z1232 57),(R u71 Z1993 71),Z2836⟩,⟨⟨(R u70 Z673 70),Z4113,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1453 u61 61),(R u44 Z2225 44),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨Z898,(R Z1613 u64 64),(R u63 Z2398 63),Z3495⟩,⟨(R u6 Z1067 6),(R u44 Z1804 44),Z2664,Z3746⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u12 12),Z4059,(R (R Z496 u3 3) u12 12),(R (R Z496 u3 3) u12 12)⟩,(R Z1346 u59 59),(R Z2034 u8 8),(R Z2883 u64 64)⟩,⟨⟨(R u7 Z706 7),Z4130,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1500,Z2287,(R Z3312 u127 127)⟩,⟨Z935,Z1633,Z2435,Z3563⟩,⟨Z1110,Z1858,(R Z2695 u114 114),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3863,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1156 71),(R u6 Z1920 6),Z2761⟩,⟨⟨(R (R u76 Z576 76) u108 108),Z4082,(R (R u76 Z576 76) u108 108),(R (R u76 Z576 76) u108 108)⟩,Z1388,(R u57 Z2081 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u76 Z778 76),Z4158,(R u76 Z778 76),(R u76 Z778 76)⟩,Z1534,Z2345,Z3373⟩,⟨Z979,Z1721,(R u57 Z2505 57),Z3615⟩⟩,⟨⟨⟨Z368,Z3885,Z368,Z368⟩,Z1202,Z1958,(R u63 Z2811 63)⟩,⟨⟨(R u6 Z641 6),Z4099,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u76 Z1415 76),(R u44 Z2175 44),(R (R u125 Z3155 125) u127 127)⟩,⟨Z845,Z1566,Z2372,Z3427⟩,⟨(R Z1027 u5 5),Z1774,(R (R Z2642 u113 113) u123 123),Z3689⟩⟩,⟨⟨⟨(R u76 Z451 76),Z4046,(R u76 Z451 76),(R u76 Z451 76)⟩,(R Z1294 u58 58),(R u71 Z2000 71),Z2845⟩,⟨⟨(R u70 Z679 70),Z4117,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1482,(R u44 Z2231 44),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨Z905,Z1617,Z2409,Z3505⟩,⟨(R u6 Z1076 6),Z1831,(R Z2670 u50 50),Z3762⟩⟩,⟨⟨⟨(R u76 Z506 76),Z4065,(R u76 Z506 76),(R u76 Z506 76)⟩,Z1354,Z2043,Z2890⟩,⟨⟨(R u71 Z721 71),Z4138,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1510,(R Z2301 u61 61),Z3318⟩,⟨(R Z945 u67 67),Z1637,(R u44 Z2446 44),Z3570⟩,⟨(R u7 Z1120 7),(R Z1874 u5 5),Z2700,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3873,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1174,Z1926,(R Z2776 u50 50)⟩,⟨⟨Z590,Z4086,Z590,Z590⟩,Z1403,(R u44 Z2121 44),Z3096⟩,⟨⟨(R u1 Z795 1),Z4163,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u63 Z1543 63),Z2356,Z3380⟩,⟨Z987,(R (R Z1743 u66 66) u114 114),Z2607,Z3632⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4034,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1212 u72 72),(R u7 Z1971 7),Z2819⟩,⟨⟨(R u6 Z648 6),Z4104,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1419,(R Z2196 u59 59),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z872,(R Z1583 u127 127),Z2381,Z3446⟩,⟨(R Z1051 u69 69),Z1780,(R (R Z2646 u113 113) u123 123),Z3708⟩⟩,⟨⟨⟨(R u76 Z460 76),Z4051,(R u76 Z460 76),(R u76 Z460 76)⟩,(R (R Z1319 u89 89) u122 122),Z2005,(R Z2858 u127 127)⟩,⟨⟨(R u7 Z691 7),Z4121,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1488,(R u44 Z2240 44),Z3304⟩,⟨(R Z921 u3 3),Z1622,Z2415,Z3517⟩,⟨(R u70 Z1091 70),Z1841,Z2681,Z3786⟩⟩,⟨⟨⟨Z516,Z4069,Z516,Z516⟩,(R (R Z1371 u89 89) u123 123),Z2051,Z2902⟩,⟨⟨(R u71 Z729 71),Z4143,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1518,(R u125 Z2318 125),Z3323⟩,⟨Z951,(R u1 Z1650 1),Z2471,Z3577⟩,⟨(R u7 Z1127 7),Z1881,Z2707,Z3829⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
