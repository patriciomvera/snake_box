import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1866953 : Store4 := (node (node (node (node (node (lf 17314136068) (lf 855785096552530086) (lf 130307497435301) (lf 3391845)) (node (lf 810733704834072708) (lf 1144019871287591070) (lf 68727060930661) (lf 11274616839)) (node (lf 12013854883) (lf 6241755205) (lf 16712016089) (lf 105565196386356)) (node (lf 11879686315) (lf 123709622509769) (lf 3424537) (lf 16107962480))) (node (node (lf 1105927) (lf 106115288719541) (lf 1071984270166999238) (lf 3457393)) (node (lf 7895918115861830975622) (lf 8338874188302428700867) (lf 9298240007368015970476) (lf 17046683655)) (node (lf 125906229502117) (lf 16040714443) (lf 1139548160517701820) (lf 15033876534)) (node (lf 16040452267) (lf 8389369933) (lf 3211569) (lf 138554572243056))) (node (node (lf 1207006484530069508) (lf 136901614182553) (lf 132506789404901) (lf 3539325)) (node (lf 7969822190145161576596) (lf 127007083520195) (lf 140203773452463) (lf 2031761)) (node (lf 127005875364007) (lf 14430134419) (lf 16980582625) (lf 16644571200)) (node (lf 434227) (lf 15101321437) (lf 3375425) (lf 434227))) (node (node (lf 1187977) (lf 864795044384964764) (lf 13355938164705535475754) (lf 13422362629)) (node (lf 999903581619609750) (lf 114912455614661) (lf 811059) (lf 138548666662936)) (node (lf 6789194545579406164104) (lf 122610110881991) (lf 3178765) (lf 15704342612)) (node (lf 101716973625493) (lf 15504007363) (lf 3375445) (lf 101716973625493)))) (node (node (node (lf 1335443) (lf 855784546461073558) (lf 1062975421309026468) (lf 3359079)) (node (lf 1252030384833748998) (lf 11806208975238779568160) (lf 68727060930605) (lf 13422362631)) (node (lf 1351717) (lf 15906480331) (lf 17114833147) (lf 15033860148)) (node (lf 11879686309) (lf 119311441666201) (lf 3195173) (lf 128658162139236))) (node (node (lf 581639) (lf 106115288719513) (lf 1071983720075411622) (lf 3359091)) (node (lf 18143619768341) (lf 55531042054213) (lf 69826572574823) (lf 12214255633)) (node (lf 1368103) (lf 62127843418185) (lf 1720444884563640382) (lf 131953610063926)) (node (lf 8781505959783715651750) (lf 138553499295900) (lf 3473717) (lf 8781505959783715651750))) (node (node (lf 918828892453732484) (lf 4362575925) (lf 136905372803303) (lf 3441023)) (node (lf 10805813397) (lf 127007486173379) (lf 13577312605488510992464) (lf 98966247473176)) (node (lf 1384489) (lf 12544200349672429731908) (lf 16711950529) (lf 117661166649416)) (node (lf 12148170899) (lf 15101206689) (lf 3522881) (lf 12148170899))) (node (node (lf 10134659219) (lf 1564735) (lf 9224444023324234498218) (lf 1835141)) (node (lf 123705863954589) (lf 8560262142083443769540) (lf 2056403) (lf 105564391079976)) (node (lf 8560118009301034107016) (lf 118211661586583) (lf 3326221) (lf 17046683732)) (node (lf 846776247694688404) (lf 1876069) (lf 3490133) (lf 846776247694688404)))) (node (node (node (lf 1089541) (lf 31339772813337) (lf 108203214755541699262988326) (lf 3539303)) (node (lf 100615985504407) (lf 13356277955) (lf 139104127639781) (lf 1835143)) (node (lf 55528894341157) (lf 15906480325) (lf 2072701) (lf 131953475846196)) (node (lf 15906218149) (lf 136903761928345) (lf 3375401) (lf 128658296356966))) (node (node (lf 1630343) (lf 136901614297241) (lf 57731273498665) (lf 3449251)) (node (lf 48930482233365) (lf 918844288368394372) (lf 132507192058063) (lf 14362001425)) (node (lf 100616656707747) (lf 8265082710607389065360) (lf 17114718431) (lf 109964048269376)) (node (lf 62126769446953) (lf 123710025162959) (lf 3408183) (lf 62126769446953))) (node (node (lf 1695903) (lf 8389107757) (lf 136905372803301) (lf 1105925)) (node (lf 14832607389) (lf 8486430125394151096454) (lf 13577312605488242360368) (lf 10201235480)) (node (lf 89462576903014139050622984) (lf 12544200349672429617172) (lf 3219847) (lf 128656283091016)) (node (lf 1482805) (lf 7181475939) (lf 3375433) (lf 1482805))) (node (node (lf 1220629) (lf 8523341879) (lf 9224444022773874507946) (lf 16107044869)) (node (lf 123708011454617) (lf 8560262142083443753096) (lf 1728691) (lf 15033761832)) (node (lf 129204361715875) (lf 972895731106496662) (lf 3260687) (lf 128657222615126)) (node (lf 93694038668630720082395158) (lf 13134568224772871192612) (lf 3424599) (lf 93694038668630720082395158)))) (node (node (node (lf 1122437) (lf 35737953542185) (lf 131407277777095) (lf 3285391)) (node (lf 118208171532435) (lf 13624729795) (lf 132507057823949) (lf 16107044871)) (node (lf 125905424130211) (lf 14966989007) (lf 1711436585126035516) (lf 105565330604086)) (node (lf 12819243183) (lf 778315) (lf 3506473) (lf 131957099724906))) (node (node (lf 7379382255801213173892) (lf 136901614280873) (lf 62129454227529) (lf 3391869)) (node (lf 119307280507017) (lf 56630687899719) (lf 131407411994799) (lf 15435874321)) (node (lf 127005875314855) (lf 5839167571) (lf 17114800369) (lf 125357211287616)) (node (lf 8855301943827497320592) (lf 1144037465621446862) (lf 3522871) (lf 8855301943827497320592))) (node (node (lf 139273) (lf 68723570810925) (lf 136904835670185) (lf 11274616837)) (node (lf 14966595743) (lf 48933703852101) (lf 974947) (lf 126454038577176)) (node (lf 89464347826477860678565896) (lf 103367511432038939215151126) (lf 3482023) (lf 14362001492)) (node (lf 11363446580124630417428) (lf 15772459235) (lf 3490121) (lf 11363446580124630417428))) (node (node (lf 99516339626131) (lf 140200551833759) (lf 62129722712109) (lf 17046683653)) (node (lf 11208532131) (lf 113263389532354) (lf 8523800631) (lf 131952670539816)) (node (lf 3288703013) (lf 48934106603593) (lf 3227927) (lf 139652339056726)) (node (lf 93696104730989123407757334) (lf 128108474425509) (lf 3318163) (lf 93696104730989123407757334))))) (node (node (node (node (lf 1204359) (lf 855785096552530070) (lf 1062977070778040516) (lf 3424613)) (node (lf 810733705035423876) (lf 1581121) (lf 62129722662989) (lf 12080021511)) (node (lf 15235080355) (lf 7315628109) (lf 16712016057) (lf 109963242962996)) (node (lf 11611234469) (lf 136904298930391) (lf 3522841) (lf 16913268860))) (node (node (lf 73735) (lf 101717107974313) (lf 1071984270166999206) (lf 3482023)) (node (lf 7896026205551489900678) (lf 1613893) (lf 1957999) (lf 10200743953)) (node (lf 6641602578041397330052) (lf 14966972615) (lf 2089087) (lf 125356540198966)) (node (lf 12819226791) (lf 68725718556749) (lf 3375413) (lf 139654083887216))) (node (node (lf 1417373) (lf 7084382990303170461848) (lf 136904835916005) (lf 3359103)) (node (lf 7969822186296669536392) (lf 118211393167559) (lf 9372026984762365821102) (lf 16912449553)) (node (lf 6715398561535624495238) (lf 117661905731730) (lf 16980582593) (lf 138551351017536)) (node (lf 450611) (lf 15101321425) (lf 3408193) (lf 450611))) (node (node (lf 1319057) (lf 1135012671898681516) (lf 138004750246123) (lf 688133)) (node (lf 1318945) (lf 119310502125765) (lf 679987) (lf 139648178307096)) (node (lf 8560081976655523119240) (lf 119311441649815) (lf 3195149) (lf 16107044948)) (node (lf 846777897163571364) (lf 15504007331) (lf 3391829) (lf 846777897163571364)))) (node (node (node (lf 1597587) (lf 1515577) (lf 1892455) (lf 3408231)) (node (lf 1252047977019793414) (lf 11806208975238779502624) (lf 68726792429645) (lf 688135)) (node (lf 29140078370853) (lf 14027432133) (lf 16980599019) (lf 125356405981236)) (node (lf 12685025453) (lf 136903762043033) (lf 3227941) (lf 131956697071716))) (node (node (lf 1122439) (lf 136902151184567) (lf 1908841) (lf 3424627)) (node (lf 13745439023113) (lf 125907571876035) (lf 69826438324327) (lf 12885426193)) (node (lf 56628540153895) (lf 1513254010118275088) (lf 1720444884563509310) (lf 16644489270)) (node (lf 35737416605737) (lf 138553297830044) (lf 3506485) (lf 35737416605737))) (node (node (lf 18119524358) (lf 8389140541) (lf 136904835915977) (lf 3473791)) (node (lf 12684894365) (lf 127008023044291) (lf 13577312605488510992432) (lf 100065759117336)) (node (lf 26940786663461) (lf 12544200349672429731860) (lf 1144052859925168320) (lf 15034024008)) (node (lf 12282388643) (lf 8302034753247350751392) (lf 3547567) (lf 12282388643))) (node (node (lf 14161191059) (lf 4362592311) (lf 8781713157805590528170) (lf 15301640197)) (node (lf 123705863954585) (lf 8560226109437932765320) (lf 2056371) (lf 109962437656616)) (node (lf 1400875) (lf 122609976533143) (lf 3162383) (lf 15034138710)) (node (lf 846777897163456660) (lf 13134568226422340206660) (lf 3539285) (lf 846777897163456660)))) (node (node (node (lf 172037) (lf 35737953558569) (lf 108203214782563847118569510) (lf 3359083)) (node (lf 118208171548823) (lf 13624713411) (lf 130307900350669) (lf 15301640199)) (node (lf 10773132750418941878276) (lf 15906611405) (lf 208915598770268) (lf 16644472884)) (node (lf 15906349229) (lf 1008925627905540248) (lf 3408169) (lf 131956831289446))) (node (node (lf 40134926082057) (lf 106115288703129) (lf 62129454243913) (lf 3187075)) (node (lf 84628054252196339615170568) (lf 1026930679425286276) (lf 132507192058031) (lf 1835025)) (node (lf 127004935774371) (lf 8855378520966094717072) (lf 17114718399) (lf 12885590080)) (node (lf 11215908654132547092496) (lf 123710025162911) (lf 3424567) (lf 11215908654132547092496))) (node (node (lf 1695919) (lf 35738221977645) (lf 136904835899593) (lf 1089543)) (node (lf 990895282853224596) (lf 8486466157489704943750) (lf 13577312604388730732592) (lf 117657945423896)) (node (lf 89464347790445215167578120) (lf 1761367) (lf 3227907) (lf 131954818023496)) (node (lf 33538661834789) (lf 7181492323) (lf 3408201) (lf 33538661834789))) (node (node (lf 46732801155093) (lf 106115691372719) (lf 1941613) (lf 2031621)) (node (lf 8265006124671624773776) (lf 1663051) (lf 137454121795762) (lf 125355600674856)) (node (lf 95669055742114) (lf 999917878962077846) (lf 3293455) (lf 131955757547606)) (node (lf 93696104730989123407855654) (lf 13134568226422339960868) (lf 3473751) (lf 93696104730989123407855654)))) (node (node (node (lf 1220741) (lf 35737953542169) (lf 131407277777063) (lf 3375473)) (node (lf 118209782145171) (lf 14161600707) (lf 132507057823917) (lf 2031623)) (node (lf 125905692565667) (lf 16040730831) (lf 1711436585126035516) (lf 109963377180726)) (node (lf 16040468655) (lf 1810525) (lf 3522857) (lf 138554169589866))) (node (node (lf 7379454313395251101828) (lf 136901614280857) (lf 62129454227497) (lf 3416479)) (node (lf 119307280490633) (lf 1468220762355195910) (lf 140203773485263) (lf 15704342545)) (node (lf 100617059360931) (lf 696403) (lf 17114800353) (lf 126456722931776)) (node (lf 8855301943827363070096) (lf 1008928926440472734) (lf 3359035) (lf 8855301943827363070096))) (node (node (lf 270353) (lf 106115557138605) (lf 8855486620552901755048) (lf 12080021509)) (node (lf 12819095703) (lf 99135754527523827993837576) (lf 974931) (lf 128653061865496)) (node (lf 101716168335525) (lf 103367511405016791359471638) (lf 3514795) (lf 1835092)) (node (lf 11363464594523139899412) (lf 15369789635) (lf 3539273) (lf 11363464594523139899412))) (node (node (lf 99516339658901) (lf 864796144030826654) (lf 68726792478821) (lf 1187847)) (node (lf 11476967587) (lf 5436448837) (lf 7986798679) (lf 138549740404776)) (node (lf 4094042157) (lf 48934106603545) (lf 3277079) (lf 15302656100)) (node (lf 93696104730988573316399126) (lf 130307766132933) (lf 3514795) (lf 93696104730988573316399126))))) (node (node (node (node (lf 1335431) (lf 828762948696850582) (lf 1062977070778040484) (lf 3457381)) (node (lf 1237015) (lf 35738356260913) (lf 62129722662957) (lf 12214255623)) (node (lf 12013887651) (lf 13758980293) (lf 16711884985) (lf 12080283700)) (node (lf 12684992683) (lf 123709622509721) (lf 3178785) (lf 17047486590))) (node (node (lf 188423) (lf 101717107974297) (lf 1044962122311188646) (lf 3506545)) (node (lf 7896026205551422750854) (lf 46734412161093) (lf 62129856929895) (lf 11274616849)) (node (lf 8412490009117514285188) (lf 16040714439) (lf 69826438225983) (lf 126456051843126)) (node (lf 16040452263) (lf 138553499295948) (lf 3391797) (lf 17047683198))) (node (node (lf 1679517) (lf 1414164371881738282) (lf 128108608659657) (lf 3383707)) (node (lf 7969822190145161576584) (lf 127007486189767) (lf 9372026984762097385646) (lf 17046683665)) (node (lf 8486285992611741450374) (lf 46734814781461) (lf 16712081633) (lf 139650862661696)) (node (lf 12282405043) (lf 15101321377) (lf 3440961) (lf 12282405043))) (node (node (lf 1450129) (lf 1135012671898681500) (lf 138004616011979) (lf 14362001413)) (node (lf 158331889188880) (lf 119311039013063) (lf 1666396739890462770) (lf 98967321215016)) (node (lf 8560118005452542083208) (lf 122609976631495) (lf 3244301) (lf 2031700)) (node (lf 846777897163571348) (lf 15772442819) (lf 3424597) (lf 846777897163571348)))) (node (node (node (lf 1597603) (lf 35737953558581) (lf 108203214782563847118798918) (lf 3424615)) (node (lf 100615582834835) (lf 11806208975238511067168) (lf 68726792429613) (lf 14362001415)) (node (lf 55528357437477) (lf 15906513101) (lf 17114816747) (lf 126455917625396)) (node (lf 15906250925) (lf 136904298930377) (lf 3309861) (lf 138553766936676))) (node (node (lf 1237127) (lf 101717107875993) (lf 62129454243941) (lf 3473779)) (node (lf 48929945346069) (lf 125907840311491) (lf 132507192090855) (lf 13422362641)) (node (lf 1324114369164140550) (lf 1513271052884082704) (lf 1720444884026638398) (lf 138550679928886)) (node (lf 62125695672361) (lf 1826911) (lf 3522869) (lf 62125695672361))) (node (node (lf 1302663) (lf 4094074925) (lf 136904835915945) (lf 3506559)) (node (lf 12684861589) (lf 127008023109831) (lf 111225344864161882050265136) (lf 105563317338136)) (node (lf 31338833174565) (lf 12544182333624451366932) (lf 3162371) (lf 125357748158536)) (node (lf 12282388627) (lf 1859683) (lf 3211591) (lf 12282388627))) (node (node (lf 14161207443) (lf 8523358271) (lf 9224444023324234301610) (lf 15435874309)) (node (lf 106113677893785) (lf 8560262138234951729288) (lf 1859795) (lf 11274977320)) (node (lf 7181017131) (lf 999917878962176198) (lf 3211535) (lf 125358687682646)) (node (lf 1499191) (lf 13134568226422340206628) (lf 3359063) (lf 1499191)))) (node (node (node (lf 303109) (lf 35737953558553) (lf 108203214782563297027211302) (lf 3391851)) (node (lf 118209782161559) (lf 14161584323) (lf 130307900350637) (lf 15435874311)) (node (lf 10773348923201055662084) (lf 14027448523) (lf 208915598770236) (lf 138550545711156)) (node (lf 11879702699) (lf 6376104011) (lf 3424553) (lf 138553901154406))) (node (node (lf 110512261243017) (lf 136902151184565) (lf 62129454243881) (lf 3219847)) (node (lf 84628054252200188107194376) (lf 1026932878448541828) (lf 140203773485287) (lf 1835153)) (node (lf 100617059377319) (lf 8855446076609906966672) (lf 1148555359906676926) (lf 117660629778496)) (node (lf 106114751766697) (lf 140202699579599) (lf 3473719) (lf 106114751766697))) (node (node (lf 927837191354318982) (lf 68723839311925) (lf 136904835899561) (lf 1187845)) (node (lf 10805829783) (lf 1646665) (lf 16175194349) (lf 15033630744)) (node (lf 89464347826474012186542088) (lf 52232641470535) (lf 3252619) (lf 138551887888456)) (node (lf 11363464596172608782372) (lf 1594332549051351139) (lf 3424585) (lf 11363464596172608782372))) (node (node (lf 1243039678253408260) (lf 106115691372703) (lf 62129722712165) (lf 2031749)) (node (lf 8265006124671624741008) (lf 7181279307) (lf 8523800679) (lf 126455112319016)) (node (lf 3020251173) (lf 999917328870719638) (lf 3227925) (lf 16644751446)) (node (lf 93696104730989123407855638) (lf 130307766132963) (lf 3490135) (lf 93696104730989123407855638)))) (node (node (node (lf 1351813) (lf 31339638497305) (lf 128108608413863) (lf 3408241)) (node (lf 118209782210711) (lf 15235342531) (lf 139104127590605) (lf 2031751)) (node (lf 125906229436579) (lf 13893198023) (lf 16980599021) (lf 12214501430)) (node (lf 11745452199) (lf 6241820749) (lf 3195179) (lf 139653681234026))) (node (node (lf 368657) (lf 136902151184553) (lf 57731139051561) (lf 3441021)) (node (lf 119307817394313) (lf 1468229558448218118) (lf 140203773485231) (lf 16107044881)) (node (lf 127005338427555) (lf 712787) (lf 17114800321) (lf 128655746220096)) (node (lf 1466419) (lf 1144037465621446814) (lf 3391803) (lf 1466419))) (node (node (lf 401425) (lf 106115557138589) (lf 9150666052578913616040) (lf 12214255621)) (node (lf 14966579351) (lf 99135754527527676485877768) (lf 974899) (lf 131951596797976)) (node (lf 128104447402149) (lf 103367511432038389123694614) (lf 3547567) (lf 15301640276)) (node (lf 11363464596172608667668) (lf 15369789603) (lf 3178833) (lf 11363464596172608667668))) (node (node (lf 702645114753925252) (lf 1144019871287656622) (lf 68726792478797) (lf 1105937)) (node (lf 12013838499) (lf 6241787981) (lf 7986798647) (lf 139649252048936)) (node (lf 7315267629) (lf 48934106505241) (lf 3375385) (lf 15436873830)) (node (lf 101717107957911) (lf 130307766132901) (lf 3195235) (lf 101717107957911))))) (node (node (node (node (lf 1597575) (lf 855785096552431766) (lf 1044961022799544484) (lf 3506533)) (node (lf 47832447000599) (lf 11806208975238779568176) (lf 68727060930637) (lf 12885426183)) (node (lf 8338730055520019054755) (lf 14832738507) (lf 136904768684216) (lf 117659824472116)) (node (lf 15906218155) (lf 136903762043081) (lf 3211553) (lf 126459138850916))) (node (node (lf 319495) (lf 136901614297269) (lf 1071984270166769830) (lf 3539313)) (node (lf 1253401) (lf 55530505183301) (lf 69826572574827) (lf 12080021521)) (node (lf 8412526040113556504708) (lf 16040845519) (lf 1720444884563640414) (lf 128655075131446)) (node (lf 16040583343) (lf 123160135041180) (lf 3424565) (lf 139654889193596))) (node (node (lf 1679533) (lf 1548349) (lf 128108608659625) (lf 3408255)) (node (lf 7969822190145161560200) (lf 127008023060679) (lf 1974385) (lf 92369177608216)) (node (lf 8486322024707295297670) (lf 48933972254741) (lf 16712081601) (lf 13422461000)) (node (lf 12148170915) (lf 15101305041) (lf 3473729) (lf 12148170915))) (node (node (lf 1712273) (lf 1135012671898615964) (lf 9224444023324234498250) (lf 1835013)) (node (lf 88521357631641) (lf 119310502109321) (lf 2056419) (lf 100066832859176)) (node (lf 8560118009301034123400) (lf 122609976631447) (lf 3293453) (lf 16912449620)) (node (lf 828761849185206420) (lf 15772442787) (lf 3473749) (lf 828761849185206420)))) (node (node (node (lf 873787397950718084) (lf 31339772813353) (lf 108203214782563847118798886) (lf 3457383)) (node (lf 118207768879251) (lf 11806208974138999439392) (lf 132507057873125) (lf 1835015)) (node (lf 55528894308389) (lf 14832738501) (lf 139654890217706) (lf 128654940913716)) (node (lf 12684992677) (lf 136904298930329) (lf 3309863) (lf 139653278580836))) (node (node (lf 1368199) (lf 136901614297257) (lf 57731273498697) (lf 3252619)) (node (lf 18143619768329) (lf 125907840344261) (lf 140203907735783) (lf 688145)) (node (lf 96218610196643) (lf 123709085556937) (lf 14093884494345342271550) (lf 139650191573046)) (node (lf 62126769446957) (lf 8523604055) (lf 3359031) (lf 62126769446957))) (node (node (lf 1433759) (lf 8389107765) (lf 128108608430249) (lf 3539327)) (node (lf 14832345237) (lf 7896134315035445444742) (lf 13577312605488510795824) (lf 109961363914776)) (node (lf 57727112241189) (lf 12544200348022960848916) (lf 3195139) (lf 126457259802696)) (node (lf 819754100241744018) (lf 6913040483) (lf 3227975) (lf 819754100241744018))) (node (node (lf 945853788350218387) (lf 69823350956087) (lf 9224435015574619766954) (lf 15704342533)) (node (lf 123705863938201) (lf 8560262142083443769480) (lf 1859763) (lf 117659019165736)) (node (lf 163834346438699) (lf 999917878962176150) (lf 3244303) (lf 126458199326806)) (node (lf 34638307680295) (lf 13134550210374361710628) (lf 3408215) (lf 34638307680295)))) (node (node (node (lf 565253) (lf 31339772715033) (lf 128108608643271) (lf 3457387)) (node (lf 100615985488019) (lf 15235326147) (lf 139104396091621) (lf 15704342535)) (node (lf 95119098552483) (lf 14027448519) (lf 208915598639164) (lf 139650057355316)) (node (lf 11879702695) (lf 778333) (lf 3457321) (lf 139653412798566))) (node (node (lf 6198790635083801870468) (lf 101716973658265) (lf 57731273269289) (lf 3375485)) (node (lf 101715094462601) (lf 1630279) (lf 131407411994831) (lf 15301640209)) (node (lf 127005338443943) (lf 1728595) (lf 17114833145) (lf 15033958464)) (node (lf 7084346957107568115856) (lf 140202699579551) (lf 3506487) (lf 7084346957107568115856))) (node (node (lf 1187857) (lf 68723839311917) (lf 136905372803241) (lf 1089553)) (node (lf 12819112095) (lf 44535120453701) (lf 8892402629997261095088) (lf 125354526933016)) (node (lf 89464347826477860678582280) (lf 103367511432038939215151174) (lf 3449251) (lf 139651399532616)) (node (lf 11363464596172608782356) (lf 15504023779) (lf 3457353) (lf 11363464596172608782356))) (node (node (lf 99516071190675) (lf 140200551833775) (lf 68727060930667) (lf 16912449541)) (node (lf 8265006124671490523280) (lf 129206375243971) (lf 8523800663) (lf 128654135607336)) (node (lf 7315234859) (lf 1777753) (lf 3211543) (lf 138552827412566)) (node (lf 93696104703966975552176150) (lf 128108474425541) (lf 3539287) (lf 93696104703966975552176150)))) (node (node (node (lf 1613957) (lf 35737953443865) (lf 131407143297191) (lf 3441009)) (node (lf 6715326495144419672198) (lf 14161633475) (lf 139104127590573) (lf 16912449543)) (node (lf 125906229469349) (lf 14966972619) (lf 16980484285) (lf 117659958689846)) (node (lf 12819226795) (lf 8389369941) (lf 3309867) (lf 16644964464))) (node (node (lf 630801) (lf 136902151184537) (lf 62129453998121) (lf 3473789)) (node (lf 6789122479188201341064) (lf 118210990497987) (lf 140203773452495) (lf 2031633)) (node (lf 127005875298467) (lf 14430134467) (lf 16980582641) (lf 131954281152576)) (node (lf 3691421747) (lf 1144037465621381278) (lf 3350935) (lf 3691421747))) (node (node (lf 663569) (lf 139101174472885) (lf 13355938164705535475786) (lf 12885426181)) (node (lf 14966841503) (lf 99135754527527676485861384) (lf 811091) (lf 16644243480)) (node (lf 128104447402121) (lf 119311441748119) (lf 3383707) (lf 15435874388)) (node (lf 103916265447589) (lf 15772475619) (lf 3342673) (lf 103916265447589))) (node (node (lf 810731505810817156) (lf 1144019871287656606) (lf 68726792478765) (lf 10200743943)) (node (lf 11476983971) (lf 7315529805) (lf 7986667575) (lf 100067638165556)) (node (lf 4094009381) (lf 48933972287513) (lf 3408153) (lf 15705309290)) (node (lf 105015642742935) (lf 128108474179749) (lf 3375461) (lf 105015642742935))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xdc23d4c1390849 0x4cc21247ab812a 0xa5c14984668f5b 0x1ec62ab863c8f5f) (w 0x15b23d9c56d0095 0x15b6025854f0c6a 0x1d2a3dac4fb0819 0xb1c1b647b78552)) (q (w 0x1eee12a85148f73 0x9c429447bd8902 0x18cc2ee47bf89f2 0x1f06025832b0ad6) (w 0x15823e1c6450b5d 0x1536020854d0c66 0x129420747c58002 0x1042a885628f8f))) (q (q (w 0x4088854c8ac7 0x15362af85e08223 0x23e4c3770695 0x17b22a7c5510a9e) (w 0x4ac0f945518a9a 0x1f3604381f48f97 0x23e7c5590c09 0x188c307456d8ada)) (q (w 0x1c223e8c5b50c1f 0x1f5636a87d380e6 0x16423ebc3dd09e5 0x1df23ecc6090c8a) (w 0x69c02a47db894a 0x184e32286128fbb 0x1f7e099844d0849 0x1f861e8847508c1)))) (q (q (q (w 0xac23eec3250fb9 0x1f8e20384050622 0x1014188849b0091 0x2a40fa47e5880e) (w 0x17042d981d70512 0x19242af85570b46 0x1392054c1bf0c86 0xf3c1f645578676)) (q (w 0x1fa615483ee8fcf 0x7523f5c6450c11 0x8123f6c1c1049e 0x12a3f7c1c5044e) (w 0x15562bc85550ade 0x15be2b7862f0b9d 0x15e62f886310c91 0x16642e7c55b0bb1))) (q (q (w 0x16ee2af85ba8b33 0xfba2ecc33d0699 0x191432147f1879e 0x1fd611c85068fe7) (w 0x16aa2f1c63b0bc5 0x1fe62f487f78bf6 0xd3430286230bcd 0x156e2ad85e88bcf)) (q (w 0x108a2d6c55d0b59 0x88410146058946 0xeb41b74221838a 0x1ff63e185a28ff7) (w 0x141a3ffc1c303e5 0x1fcc2d148018886 0xf5c22184209007 0x18e631d8638900b))))) (q (q (q (q (w 0x165a24fc49f0091 0x92c28b48078ab2 0x71411382029013 0x20361d7852a9017) (w 0x165c14385590b8d 0x197c2a486728ab3 0x203e274836e8b2f 0xa22408c4590fe9)) (q (w 0x19142e048138492 0x12ac20a45af8b5e 0x20561638372882b 0x1692300c63b0c01) (w 0x205e2e185a58c76 0x15240cc54d0c85 0xb1c210481b8346 0x203627b880c903b))) (q (q (w 0x103240fc1390845 0x1792410c4a9079e 0x1ec42d348238f62 0x5c00a87f0904b) (w 0x209e2f387e88fe3 0x1652414c8250a2d 0x15742cd45958c62 0x126624c80488b37)) (q (w 0xb42415c2270a0d 0xf64279482d8522 0x20c63f585fe905f 0x141a419c1b102b1) (w 0x19142f648358476 0x15462a88356906f 0xd5a2f8c6310be1 0x9bc29548398af2)))) (q (q (q (w 0xe2c283483b89f2 0x20fe3f98636907b 0x9bc29448418a26 0x21161e280c49087) (w 0x100a423c13f0409 0x12c4210484988e6 0x175e31185d69097 0x812426c4f10405)) (q (w 0xb14210484f8262 0x214e07880c490a3 0x21563a9843d0df1 0x215e10e80330169) (w 0x1e2a42cc3d7080d 0x10e4379485590aa 0x10ec3a6485b887e 0x215642a885b0dd6))) (q (q (w 0x216e1c3838d0ed5 0x216c3a583830e91 0x1094259814290b7 0x217600682cb0842) (w 0x12cc258809d00a9 0xb2c42e842106ea 0xc3c158485d867e 0x212e166884a861f)) (q (w 0x217e186830b0805 0x98a430c13902cd 0x75a131c2650086 0xae41ab426580e6) (w 0x219615483ea90c7 0xce4433c0730695 0x15862b0804090d3 0x15b2435c129081d)))))) (q (q (q (q (q (w 0x15e33d865500ae 0x7d22ecc0730bb1 0xadc1ad4655837e 0x21b60e184e48cf7) (w 0x103a437c2a707d5 0x7140f148718956 0x1ec43014873844e 0x15362a686288f63)) (q (w 0x103243ac26b03e5 0x15742e448778956 0x172609f84248abb 0xd2a43cc13f0851) (w 0x8bc102487b8672 0x21fe253852690fb 0xd22440c22f10c1 0xaa41a448838672))) (q (q (w 0x221e0d884ca910b 0x21c2af85ed06b1 0xd622f6c5e109fe 0x6c40ab4889810e) (w 0x222627f88889117 0xd3a2a8c55110f5 0x8a4062488d80e2 0x156c1a4488f812a)) (q (w 0x18c4306464d8c9a 0x16ca449c6491123 0x225632485b38c62 0x4ac207489783e6) (w 0x226e03981d89133 0xbba44ec3870a0d 0x227e163844b070e 0x132a2b7c56f0095)))) (q (q (q (w 0x7040ea48a18296 0x22960df81d49147 0x229e25283d30819 0x14aa454c2310189) (w 0x18dc2af864304da 0x22b641f85269157 0x186a457c83f0a2d 0x190e32188b18c8a)) (q (w 0x22ce32085ad03a9 0x149a3f5c7eb0c6d 0x18dc28948b58952 0x145a2afc6090abe) (w 0x11cc20248b7849e 0x20a641481d49173 0x144a45dc26703c9 0xf441f648bd88ee))) (q (q (w 0x240068342917f 0xae441c85268687 0x11d445f48c18952 0x230e1368528917f) (w 0x17a62f487f703ad 0xf5c08f8447080d 0x188631186208fef 0x108a462c2550a2d)) (q (w 0x9a410048c78886 0x232e44985269193 0x17ca466c6210b8d 0x120443248cf8c1e) (w 0x71427948d1879e 0xb2c04f837491a7 0x172c2dc48d58016 0x18f42d981f48b73))))) (q (q (q (q (w 0x175631885d491af 0x157e240855f1041 0x6fc462820d11ad 0x18c42c048d984de) (w 0x180e31886028b03 0xd222f2c6310bc9 0xaa446dc5131046 0x10b41f548dd8902)) (q (w 0x23860d884d291bf 0x1f32471c47b0a25 0x233c1ab48e5837e 0x15c430c857a919f) (w 0xfaa2b8c04b0112 0x15aa2bdc40d1062 0x198c2b6456b8c66 0xdd230cc6af0d16))) (q (q (w 0x1ac42b6463381b6 0x18b2331c6650d1a 0xaa42ab83eb0f9e 0x18b619d83488aaf) (w 0x21b240dc02f1035 0x70c43a454d8a9a 0x101a436c2131063 0x1cf23f1c7e3003e)) (q (w 0x33403e48e78496 0xa02474c1e703c6 0x11c13048eb81be 0xc9426b48ed808a) (w 0x1d2a18bc2cf062e 0x23be05986f10066 0x23c60d8826d050d 0x18c4479c6490a51)))) (q (q (q (w 0xdf41ad460d8c1a 0xf8c2e448f5810e 0x9fc027827c8b93 0x9fe09f820884fb) (w 0x23de3cb84f70edd 0x23e638f84f70e5d 0x23e427c84ff0ef1 0x23ee136871891f3)) (q (w 0x221a47ec7bf0a52 0x4e410048ff8876 0x13d4254840e9203 0x126c24c4903879e) (w 0x126e31c861c8933 0x1822482c4cb0a2a 0xafc1b646099162 0x241e15f83709163))) (q (q (w 0x1282484c4ab0a4d 0x20fc28a490b8612 0x243e04386d0921b 0x244601a83910189) (w 0x22f2489c0fb024d 0x145248ac87f107e 0x11cc204491788ee 0x1042fc85669233)) (q (w 0x15ae2b5804a8acf 0x20e230ac63b0c29 0x18c42d34839867a 0x109248dc1d50b4f) (w 0x185a48ec129056e 0x190c29446178c46 0x247e16684288c47 0x109a490c1810371))))))) (q (q (q (q (q (q (w 0x7d409484e30cf6 0x1154283442783f2 0x48e00e81228cf7 0x49a092c01d0249) (w 0x7c15a4127803a 0x5160178144856b 0x3ca0a3c02f028d 0x1940dc40f380c6)) (q (w 0x20e00d80828373 0x292158c01f0561 0xbc0a140a5805a 0x28e01680a28287) (w 0x27a050c02d0141 0xc43ee409f805a 0xe601580388fbb 0xda07bc06301ed))) (q (q (w 0x18c07a40378056 0x3d603281ba80c7 0x2020dbc065036d 0x6c03e40818036) (w 0x6e00d807e80fb 0xcd203fc0670665 0x19c19841bb80ce 0xae015803a80cf)) (q (w 0xb4201dc01f0565 0xc416742b38062 0xb4601882d2859f 0x20b200fc01f061d) (w 0x19449042d38062 0xc3e0c1891280cb 0xcb2198c4531139 0xf8c3ef432d80be)))) (q (q (q (w 0xcae02f832a8667 0xaea15ec0290579 0x9c09642bb8052 0x2260128088825b) (w 0x44a08ac0150229 0x1740d94113802a 0x1d600980748367 0x22a072c05b01c9)) (q (w 0x904488408b804a 0x9fe0e5827e866b 0x10523efc42d1205 0x13d4410441587a6) (w 0x20b627f88f49043 0x234246ac00711a9 0xc418b48d18866 0x23d6013856c862f))) (q (q (w 0x15ea42ec00710b9 0x844054457b879e 0x157e216855e8153 0x102000c5530001) (w 0x15a402045538aca 0x12e2b9804a8083 0x13921eac5fd07a9 0x18ac27245658c52)) (q (w 0x15a62fd85f489cb 0x15922b9c5cb0b05 0x18ec2de45658c8a 0x139631884e48b07) (w 0x16722c4c6350b11 0x18d41ea459d8c6a 0x15d6317857487ab 0x22c5c62f0b15))))) (q (q (q (q (w 0x17e402540018c5e 0x1062df80408097 0x3a016c02d001d 0x8400745bd8ca2) (w 0xbe017800e8043 0x3a018c031001d 0x19f4007404d809a 0x172e34e800e8b7f)) (q (w 0x152007c691001d 0x1402a40038006 0x1e0038054800b 0xda01cc0190071) (w 0x6401540378032 0xae0ca80648033 0x16f200ec01d061d 0x194c01040558022))) (q (q (w 0x19632b85be8043 0x3a0cac6750b95 0x13d420a400f8cd2 0x10562168820861f) (w 0x21722dec33f11a9 0x16bc14345bf87c2 0x84c09581f30b97 0x48a2fac1c304d6)) (q (w 0x13f42fa45f98306 0x119c0c384708beb 0x17ee2298506830f 0x17f61358213050d) (w 0x70410c810f03a9 0x18ae22585068c53 0x79c0f2818f0249 0x1c8c11886d68c5f)))) (q (q (q (w 0x18d608787ec8c63 0x10a22fcc0fb0bf1 0x145231dc031005e 0x93c2408635104a) (w 0x144c240870a8c8b 0x26c1014651916e 0x1c8c31a86fe8cd3 0x11dc24087888c6b)) (q (w 0x87c10986ca8cfb 0x1b9c10a86c68d23 0x18400c469d8d22 0x1f6e3ed877e80c3) (w 0x282410c3e10841 0x1441dc485d81ba 0x10641b843b9877a 0xefc02780dd098a))) (q (q (w 0x14aa1dcc3b9064e 0x1e2a1dec4f904e2 0x19f633e879908f6 0x1e3c46ac3d107d5) (w 0x11ec3c749038f3a 0x23ea481c9030f3a 0x1c6247dc52b077a 0x1c92488c26d04e2)) (q (w 0x244e47d83bd09ea 0x21c61e984f510e1 0x1b2a490c32305a1 0xb41b84923877a) (w 0x61c0b949258062 0x4f4214492788e2 0x6840d281069253 0x9ac12582869257)))))) (q (q (q (q (q (w 0xc6419182ee925b 0x1e141d7876a925f 0x18a612486289263 0x24ce34d86730ad9) (w 0x72c0a249358d7e 0x1a0c353856c926f 0x15ac2c249398cb6 0x1e3c27b876c8b0b)) (q (w 0x1da427b87589277 0x1964352856c927b 0x6c42fa46598d02 0xa42b782bc8beb) (w 0x153c2bb8088857b 0x15be1eb84028113 0x7d22bbc325059d 0x864143493f84e2))) (q (q (w 0x5ec3e249418362 0x1a8433c856c82f7 0x157432749438d8a 0x251e2bc8526928b) (w 0x25263ad83790e95 0x50c00680f90fc5 0xa8c08488589297 0x4c00a81d8929b)) (q (w 0x25460958870929f 0x80a096c12d02ad 0x6c41434953812a 0x19e42f806692ab) (w 0x101c20181910245 0xdba4acc2a312af 0x1a543e2495b812a 0x254060495d8d72)))) (q (q (q (w 0x1ce4221873a8183 0x1a6c35f856c92bf 0x258e2b9861092c3 0x25963be84a90f01) (w 0xfca4b3c4ad0841 0x11042024969821e 0x1254204496b87ae 0xc017496d87b2)) (q (w 0xce41ac496f800e 0x25ce40b81d692e3 0x25d6126810b1145 0x1cfa1a8c2a906a1) (w 0x1e224bbc73d094e 0x1cfa4bcc78b094e 0x1ce44af84510952 0x25f6254873a92f7))) (q (q (w 0x22a4bfc2a907e5 0x562045c1f50aaa 0x25ba2aac05900ba 0xdc24c0c13f059a) (w 0x1cba4c1c389058e 0x1fea4c2c74504d6 0x191c0fa852b010a 0x3fc0b941f58b62)) (q (w 0x201416587e281ff 0xf6420247fb87ae 0x26261518406930f 0x262e3c084a70efd) (w 0x1c424c6c3d70809 0x1c324c7c70f094e 0x15b24c8c7110952 0x264e35986670d1e))))) (q (q (q (q (w 0x14aa4cac10b03b5 0x253c4b04997907e 0x266618187c492c3 0x24fa1cbc397116d) (w 0x5dc122493f8386 0x10220bbc2510a2a 0x16740b7499b8922 0x267624885208b3b)) (q (w 0x213604a884d12b5 0x170a4cfc4451039 0x4ec10049a18b06 0x17c42b883588277) (w 0x72c1f384f29347 0x10242fc846e934b 0x7041268994934f 0x25061248940849b))) (q (q (w 0xe1c3dc499584da 0x2541c588a89353 0x18ae1c8862a9153 0x15b24d5c44b1039) (w 0x26b634c86710d7a 0xef415e857106b9 0x4c00a81da857b 0x6b424484ca935f)) (q (w 0x26ce4d5868c9363 0x9924dac82503ad 0x209445b49b7843a 0x102422982b0904b) (w 0x129c2ce49b9880a 0x25d412285290f66 0x169c2c1859d8fe6 0x17062e285c30b82)))) (q (q (q (w 0x22da4ddc3910bf5 0x167c0b749bd873e 0x169c0eb49bf8ace 0x26f631c89bc9383) (w 0x26722c2c58501c9 0x12143e2499d8a16 0x110c20249c38906 0x271e1288514938b)) (q (w 0x1f7c24088a10fcd 0x272624485149143 0xa9c3e2425184a2 0x4ee0e5813a9397) (w 0x1ee24e6c4490a0d 0x9244aa47b98702 0x274610c8740939f 0x9b44e789450a55))) (q (q (w 0x27443cf8741128b 0x267e1eb899e93a7 0x1f124eac3010f89 0x1042ef439d873a) (w 0x941ad49d78656 0xe1444749d98052 0x19cc3e2488f81e2 0x1caa4edc6bf0d36)) (q (w 0x87410786df111e 0x155408786b6911f 0x127e24e849e93bb 0x277e02f805d09a1) (w 0x25ba2e0c5c1139d 0xcaa4f0c3b30762 0x1a542b649e38bba 0x1fe41a649e58d72)))))))) (q (q (q (q (q (q (q (w 0x22fe08788be93cf 0x25124f4c5491325 0x10ec45f49458432 0x1b0c34f856c917f) (w 0x9b44e749eb8cee 0x92410c85c0939f 0x1b0c3d0874304da 0x264c2a485410d3e)) (q (w 0x9922e0c9350382 0xebc37742658436 0x27be2d9808a93db 0x24d42e085410df5) (w 0x8a406045c19326 0x1a4c35b87c48183 0x25860e089608453 0x1454128848713b5))) (q (q (w 0x258412785ad0c82 0x276e1d087c492c3 0x18f41eac3d509c9 0x9444ed49f1916e) (w 0xe8c3e249f3916e 0x76c08789f113eb 0x1ecc12781c1049a 0x22dc12889f4849b)) (q (w 0x18f42f882bc93e3 0x31c00c82d513e2 0x21fc254824d00e2 0x27c2126c3390a4e) (w 0x1d9412686470c72 0x1a6c36086730416 0x258410e86df0d7e 0x16b432089f2849b)))) (q (q (q (w 0x1a6c339824d057b 0x87436f80f10d7e 0x264c2e0879f12c2 0xdc415f802e849b) (w 0x81c27881cb039a 0x223c04a80190406 0x1b043ba872b0dbe 0x2584105821d0cea)) (q (w 0x26fa33ac26904e2 0x70412789af0d7e 0x944122848708ee 0x169c31c85830a2a) (w 0x26be29586490c8e 0x264c3cf824d0cea 0x9362e0824f0382 0x30636f80f10181))) (q (q (w 0x9c44f889a30c79 0xe143ba87650672 0xddc4b0821d0dbe 0x26bc35f869b0ce6) (w 0x264c4e9824d0f3e 0x9362e0824f0382 0x1dd43b289b70181 0x7040eb8071075e)) (q (w 0x1d04138872b049e 0x1a6c33982bd04da 0x1dd2060c79f0d7e 0x87436f884d075e) (w 0x9c439580c10416 0x1672060c3ad04d2 0x18f431b85a70b76 0x1a6c12781c1072e))))) (q (q (q (q (w 0x306060879f0d7e 0xdcc0ca82c30009 0x9d41398341067e 0x21344ad80950032) (w 0x1cac1d78775111e 0x87410789d10dbe 0x1b041d680c10416 0x1b7c4db87648033)) (q (w 0x1dd431e83850b4e 0x93c0e083af072e 0x17044c9824d0032 0x9b42a4873e8033) (w 0x6561cf87628183 0x22dc28a81771331 0x14ac32386390b06 0x1a6433886bd0182))) (q (q (w 0x1a1a060c24f0382 0x152432f424d8a92 0x16762a486aa857b 0x19ce12682bd0ada) (w 0x19ca060c0c1128a 0xebc3ac467384da 0x167c126804a8ceb 0x14a44e784a702de)) (q (w 0x1fcc2ae8975048a 0x18dc32085a70b76 0x93c0e083970c7a 0x12a431189de8b77) (w 0x42445c46c1886a 0x169c31c87ed0a2a 0x273c2e285c307ae 0x1ae422185490d56)))) (q (q (q (w 0x191412786b70d82 0xcec1ea45bb8b76 0x14a425384a90f66 0xe5c31e86370fe6) (w 0x86430c81c1049a 0xd6c4d9424d8b76 0xa401286950d12 0xd141e684a30ada)) (q (w 0x76c29482a9068e 0x1fcc3f383f307da 0x18dc30185a70be2 0x10ec24085150c7a) (w 0x93c0e0824d021e 0x86415e859d0c32 0x3044d686730b76 0x662e089930032))) (q (q (w 0x1962060c17502dd 0xebc3b640198032 0x16416f86ac82df 0xc94169424d80be) (w 0xb4e31e88b6857b 0xb2078c0f1018d 0x249a1a2c005000e 0x1f1a1a3c4eb09de)) (q (w 0x8bc0b2439787a6 0x1fe41a543d58272 0x16ee127839f03ae 0x1f3c31f817b0a29) (w 0x132c19482d707d6 0x10b41e784810992 0x1aba0bdc0290952 0x277c30f860311a2)))))) (q (q (q (q (q (w 0x5fc4e542d7885a 0x1f9c1f587f10a2a 0x187c30e86030c72 0xa421683cf0902) (w 0x145414285968b83 0x1f3c3f9863f0a52 0x5ec3f886670bfe 0x10b424085c10996)) (q (w 0x12a416b84a909ea 0x6cc3dd811282f7 0x158c2b385a10b1a 0x277c265817f0602) (w 0x1fc445085130a2a 0x18e431087e707d6 0x191c32586031122 0x10b41e784810c92))) (q (q (w 0xbec19541138952 0x144c17e832a8367 0x6cc1f587cf0c7e 0x277c264856b0bba) (w 0xa421683cf0902 0x1f120d9c4a902f6 0x89c10042858052 0x74c35486a705af)) (q (w 0x139435f81bd03de 0x153c2e682bb06aa 0x4a4180817f050a 0x1fc43ef85130a2a) (w 0x224431c87e707d6 0x6cc30f861d0c06 0xf3c240802902f6 0x14a41348527085a)))) (q (q (q (w 0x44e25484f50226 0x15ac19582a90d15 0x5fc02085610bbe 0x1f9c28a89df0992) (w 0xc0430086390c3e 0x157c3058891002e 0x12a4089840d0af6 0x12041e7842d09ea)) (q (w 0x5ee1ef89668227 0x6ce29481291191 0x1ad40028003001d 0xfb427081d4801f) (w 0x14520f7c6030b4e 0xaee24082858496 0x23fc17dc6010c39 0x191c31c82ba85fb))) (q (q (w 0x6fc46b87ba8603 0x43c0f7432b84de 0x10121aac2550432 0x92c2fa440d823e) (w 0x1cc2f4834c8abf 0x1222bdc33906f6 0x1ed22cbc4950926 0x13ec43145a1894a)) (q (w 0x173622c85068b83 0x15b22eec4ff0f99 0x4632b86530022 0x6c40f785c5050d) (w 0x16822f4c10f0876 0x17f22d0c2b907a6 0x12a448245ff8362 0x76426f89e68ca7))))) (q (q (q (q (w 0x6e20ecc2a90fd2 0x195e0b28169032e 0x50a339c6391011 0x7ca35ac4250966) (w 0xeb429a46c184de 0xcec03985ba8dbf 0x3c61c780f08e57 0x27223a0c3a30a25)) (q (w 0x26d428a425984b2 0x43c21e81d88ecb 0x21a41d785ec83b3 0xd422f6c33b06f6) (w 0x1134283435186fe 0x83413588128eeb 0x1f1e12a82868f6b 0xe7c1d789971189))) (q (q (w 0x52e0a587c68f9b 0x16cc2ae81d503e6 0x834324864f0b4e 0x1fc612a826f037e) (w 0x1fe62e186391189 0x754409c179050d 0xe7c1a5486384a6 0xe7c28b488f8676)) (q (w 0xcec1bd88889143 0x16cc2f884269173 0xf644cd442789fe 0x235e31c85c29193) (w 0x95448249278a2a 0x6940a249458362 0x259e3f988c292c3 0x6e24bac1a30289)))) (q (q (q (w 0xce41ad49978332 0xf5622683d49337 0x80a4d1c39f1189 0xb4a4d7c08504d2) (w 0xebc1ac42d38bca 0x76427087e89367 0xcf44d941d9821e 0x26de04e82089367)) (q (w 0x10f415485e703b1 0x26fe1d7887e83b3 0x7623f6c8250fd9 0x4343e241d980e6) (w 0x146e12a851a904b 0x8403280550ad9 0x1561ef84288043 0x1f9a032c18302e5))) (q (q (w 0x62c0dc41838902 0x1f9e18282f88317 0x1224e5c3af0a4d 0x443f240498022) (w 0x23a600888e88fcb 0x18ea24cc0110931 0x44018463b8022 0x249600889248063)) (q (w 0xb2017c011005d 0x44026402d8022 0x25be008896e809b 0x165a4c0c0111301) (w 0x4424f45978022 0xd160088344893f 0x1c02008c01113c1 0x1c3437f87110bea))))))) (q (q (q (q (q (q (w 0x8340f949cf8dca 0x1b442e41f3837e 0xb0409f803090bb 0x1cb24e8c4230842) (w 0x27a43ac74310ea 0x122c43749d381ba 0x278609b842290df 0x21a2432c47510c9)) (q (w 0x121c2b0486986f6 0x11343fa49f18a26 0x27d60c9804893e7 0x101420380cd0622) (w 0x71c1ee81e703c6 0x78c06689f493ef 0x268412240cd83ce 0x268613581c30bfa))) (q (q (w 0x25d610289750405 0x193c4fac55d050d 0x27ee23a845e93f3 0x31c06280690149) (w 0x27f612a8764814b 0xfac3e7863f0a25 0x187431c88bc8f9f 0x28061cf851293ff)) (q (w 0x1054307864b1185 0x219621c8864882b 0x1f3a46dc47711b5 0x11ec1f647cf8902) (w 0xa7614e82b29407 0x28160f3806911d1 0x1ea2503c1b1051d 0x95c14347a9888e)))) (q (q (q (w 0x144c15188489413 0x191c2f286390692 0x87c41948498c92 0x282e21f88338066) (w 0x81a506c07303b9 0x141a49bc203126e 0xa941a44a0f8462 0xa6415942a58746)) (q (w 0x129c31188fe8567 0x4ac306840e8c47 0x13e413783cf0862 0xb5e0e282d68863) (w 0x7da508c8af0a51 0x3e44744a13837e 0x4a43024a158012 0x285e12785148c0b))) (q (q (w 0x79a50cc2551165 0x92c2ff4a1b846e 0x1cc10881d6943b 0x28140048974943f) (w 0x812502c1c511d2 0x28860e28095044a 0xac2511c29f05f1 0x50c2124a25852a)) (q (w 0x229610688a4944f 0x4744744a2984aa 0x8c44dd4a2b8012 0x15ce2b985ea945b) (w 0x206a4b7c00512dd 0x1431d481b80ae 0x28be02b8003000e 0x237438d485190a2))))) (q (q (q (q (w 0x86c1bd872a9463 0x19607d80648e57 0x3fa159c31d0565 0x12d402a40ff833a) (w 0x6761f1892880ab 0x2192494c4f71365 0x10cc2d0486587a2 0x21de1e988768b43)) (q (w 0x1b02472c4ff11c9 0xf444fd46c189f2 0x2576336895c9367 0xcaa3fdc99f0ff5) (w 0x13dc3e6432b841a 0x16ee0e085ba8f9b 0x17a2482c4811209 0x1141d445e98432))) (q (q (w 0x73433443a5874a 0x19a627a88768753 0x23920c1c42d0305 0x110c3fd48778422) (w 0xcae27c832a8ff7 0x16ea3f8c4f90fe1 0x15c4b745bb8676 0x25be04e836e91cb)) (q (w 0xbb24fdc1a511c9 0x36c3ee4a338546 0x11cc233867c946b 0xbbc18582b4946f) (w 0x24c1b742b585da 0x28ee1cf875a9473 0xd1246fc3cf11bd 0x1d4a1a2c0570006)))) (q (q (q (w 0x273a216c42f085a 0x1b9a4e7c7010496 0x1b9a51ec20d0432 0x70c37f46358c6a) (w 0xe3c11f8852947f 0x191c31c828490a7 0x290e45582849483 0x18da522c5490e11)) (q (w 0xe0c1b6496792ce 0x18f42f2862c948f 0x290652088c29493 0x20ea525c1130e21) (w 0x1592526c513107e 0x22b2527c6370386 0x2372456c51309f2 0x7ea528c33906f2))) (q (q (w 0x144a0fdc2710386 0xa6417c4a539046 0x295e04c804c94ab 0x296612b81af050d) (w 0x108a52dc4450845 0x11dc3874a5d8882 0x298600580a094bf 0x822531c1191255)) (q (w 0x11342114a658136 0xc7618e8a5494cf 0x295609584370821 0x82534c19f02e5) (w 0x29ae02b8003000e 0x50a297c26f0a5d 0x10944108a6d834a 0x126c2644a6f89de)))))) (q (q (q (q (q (w 0x109451a84228993 0xda51ac057040a 0x112c17582e90722 0x235c14242e980ae) (w 0x64c0c881ea94e3 0x29ce1a0809e8323 0x29d6390812b0ef9 0x29de3d1826f0e7d)) (q (w 0x103420383110199 0x280a53cc057023e 0xf041d24a0387a2 0x12602b80488783) (w 0xe23eec0570fb9 0x15c01b403980ae 0x1f9602b87e4806f 0x12622dfc0570b7d))) (q (q (w 0x15c003449980ae 0xe02b8002800f 0x2602002c0570009 0x15c2cb498180ae) (w 0x127e02b849e8b2f 0x27da008c0570021 0x15c06649f780ae 0x3360bf881280af)) (q (w 0x120bfc3bb0a69 0x15dc212417182e2 0x232c43843bb8846 0x205c0ea45778956) (w 0x61c07f4813850e 0x61e27484ed08e2 0x1eec462817d1331 0x5f62e2863d0f8e)))) (q (q (q (w 0x96e12e825b0091 0x79212ec1390409 0x13041a2481780f6 0x10c09244bf897e) (w 0xb203ec8e900fa 0x14d2092c3e307c2 0x6e2260c50d0976 0x21c60b381650312)) (q (w 0xb7a465c49b0995 0x26041ba42df865a 0x88c12e432d8282 0xc0184223838a) (w 0x190212ec2cb059a 0x27d60d888e993ea 0xd1253dc49909ad 0x56253ec4b9096e))) (q (q (w 0x12066c0cd0356 0x56619380df034e 0x1ea253fc09b0249 0x27ec21247a987ae) (w 0xa2612a82889503 0xc24dbc279136d 0x16ec3a14a838596 0x72c02645bb80e6)) (q (w 0x22fc23a82fc809b 0xfb608783ec85fb 0x2a160e681cb0041 0x23921f6c4d907d9) (w 0x136c44243b5876a 0xed61db83b4910b 0xede1eb84470845 0x111c08cc1190fc5))))) (q (q (q (q (w 0x2641ba4a8787ae 0xe7c46d4a898682 0x2a3627781e69517 0x13cc0e381c90061) (w 0x12412d8816951f 0x31c33d80609523 0x11b4273846a9527 0x11b61cf879488d7)) (q (w 0xac20fdc4f903f5 0x13ec3924a958616 0x13f43b74a978e3e 0x1b5254bca9709fe) (w 0x2a663b5875b06f6 0x23da54dc4fb11ed 0xae43a948f789ea 0xf8c2794a9d8f26))) (q (q (w 0x2a8611c81e2953f 0x23de54d88f70ef1 0x1d7a54dca750de1 0x103a551c76107a6) (w 0x324040440f87a6 0x1c92040c0c3018a 0x14a2552c4f509f2 0x11d43d0496592ca)) (q (w 0x2a9e33e878d0f36 0x1e5a554c1b10e71 0x2aae552872f09fa 0x2ab639c82550e15) (w 0x2abe022804704cd 0x1452481c9030f4d 0x4ac1cb467d8cfa 0x17a612a85e89563)))) (q (q (q (w 0x79a559c291059d 0x14c13d4ab5838a 0x1e9c27a879484f7 0x1e7423b87a2956f) (w 0x2aee03c806e9573 0x2af63ab83790ef1 0xac255fc0190e0d 0x1c5a182c3050526)) (q (w 0x6438a498f931e 0x1da2561c7a71583 0x17d437d4abd957a 0x1cb43a187950f42) (w 0x2b1e4048738958b 0x2b26127824b0e01 0x7a2565c2491589 0x1c12067c0cf01a2))) (q (q (w 0x2492566c7690032 0x1c52567c1c70392 0x12944a249cf939e 0x1c9c23b872895a3) (w 0x2b5606d834495a7 0x1c5439688770dc1 0x8d40f248778eee 0x1e4c255879895af)) (q (w 0x12a4253879095b3 0x9b439c4ad995b2 0x240c3d888e295b7 0x240e3c7879d0f4e) (w 0x1c7256ec2710e59 0x89442e4adf84e2 0x2b8627882090402 0x1cfa51fc1c1147d))))))))) (q (q (q (q (q (q (q (q (w 0x44c3944ae38226 0x7340264ae58e46 0x2b9e08b8106809b 0x1ca2574c3bd0e49) (w 0xef657484a9077a 0x11ba574c7bf0e45 0xb20d0c4670342 0x67431d4aeb80d2)) (q (w 0x2aa4379419d945e 0x1dfc1cb877c8c77 0x1c6c2e08724945f 0x29563078a549553) (w 0x1cda4a7c94f0cb5 0x281e3788781140e 0x2bb63b788890db1 0x1cfa577c1b11341))) (q (q (w 0x230c39b497d92fa 0xef61de852695e3 0x1c422e7c5cf0c49 0x64387462594be) (w 0x2bce00c871094bf 0x239c23b88090e7d 0x145a473c5170a26 0x4ac4364af59592)) (q (w 0x2bde25488c290db 0x2b3a4b3c9671011 0x22ac4044af989e2 0x2b2e56587429157) (w 0x24124a4c9490ed5 0x18a438649058362 0x18a63c386f50e76 0x1bf43a2855f0e5d)))) (q (q (q (w 0x1bfa57dc7970f46 0x1c3437287010bea 0x225e44b87be95fb 0x4ac254821704e2) (w 0x1c3437286c90dfe 0x22f257fc0190e22 0x250438c4b018fd6 0x25d24a0c7290dce)) (q (w 0x5041004b0395d6 0x2bee57d87a6960b 0x1d0c39684a90861 0x1e543c687a10df6) (w 0x2c1e12a89168863 0x2c2639d826f0e49 0x1e9a53bca770e51 0xea585c7a1094e))) (q (q (w 0x1cf2586c4430896 0x149a587c72704de 0x20ec3934b1195b2 0xce42e04b138e7a) (w 0x2c4c43f8a76962b 0xdfc36b487f8a56 0x1b3a58bc74d0eba 0x1b4a58cc37906f6)) (q (w 0x2c6e58c874906fe 0x78a58ec3270985 0xd5431e4b1f846a 0x43c10e87ec9643) (w 0x1e843c587110dba 0x231439e4b238df2 0x4ac38e4b258e1e 0x24444c24b278dda))))) (q (q (q (q (w 0x2ca611a862e930b 0x1e82119c2331521 0x14a2548c79b114e 0x1f443604b2b9082) (w 0x1f460958951037e 0x149c53b84a91611 0x70412249518a56 0x12a43924245849e)) (q (w 0x2cbe03d81ea965b 0x2cc61fe849300ad 0x79c1ed83dd1605 0xb2581c1c50812) (w 0xe8c2b0408d811a 0x158630b864a8747 0xc2599c7bf0e51 0x103a59ac09b057e))) (q (q (w 0x18dc44887f30366 0x6ce25584eb0c7a 0x10420d5c1ab1411 0xa32207c029004e) (w 0x271a208c05b00ba 0x137c15244ab891a 0xae416e49c790de 0x282602f80590d62)) (q (w 0x93259bc1c10e11 0x3a126c6af0552 0xce438e400f800e 0x2cee2dc81f89673) (w 0x2cf63b981130eed 0x2cfe3b181130ecd 0x792458c8b1159d 0x1d0a064c0c90196)))) (q (q (q (w 0x1e02567c7a115ee 0x202439b4b418226 0x2d16047802c9687 0x14525a3c7c303f1) (w 0x2c543b64b499592 0x1ab25a5c7870eba 0x1c725a6c6b91412 0x1c525a7cb270ffe)) (q (w 0x2d463b3877710d2 0x145c240824b0e7d 0x3125a9cac70a26 0x3925aac0d701b6) (w 0x9ac2ee4b578b0e 0x9ee028827a96b3 0x1484204818f04c1 0x21b437c4261893e))) (q (q (w 0x2d6e3c9873f0e52 0x1ccc380889b0d99 0x2d7e005809e96bb 0xba5b0c63d0a29) (w 0x4244134b6381f2 0xaa40f281e300e2 0xde41be86d0904f 0x85c59d85f696cb)) (q (w 0x2ad259dc82d010e 0x144a55ac10900e2 0xaa43ab44c98992 0x2da6575862e96cf) (w 0x2a4a5b5c0a300dd 0x8ec1c7807b01de 0x28ae0e38a2a96db 0x2c0a0d9c1b31179)))))) (q (q (q (q (q (w 0x1e721fac3f907ea 0x1b821fccad9094a 0x12a43c74b0396a2 0x12a43d34b518f16) (w 0x643854b6f8f42 0x2dce57987a296e3 0x7ca16ec5cf05b9 0x15043c045cb8b96)) (q (w 0x2dde12480a896eb 0xd425bcc09b12e9 0xd4639886cd00e6 0x5f25bdc2410a0d) (w 0x86c03989c19382 0x2dfe272817c96fb 0x1e1259fcb3f0eb9 0x1e0c3bd877d1682))) (q (q (w 0x1d8c32286ec9683 0x1b32322c75d0e0a 0x7625c0c20d0422 0x8545ac41d9843a) (w 0x7045be4b598386 0x2dbc20a4b7d8496 0x10563a187a70f42 0x26225c1c2411375)) (q (w 0x8ec4dd49898212 0x684032846e970b 0x1f8a5c4c305170f 0x2241ad4b8b823a) (w 0xae419c84fb0be2 0x2e0410a86c88113 0x2df61368b7c971b 0x283a452c1091149)))) (q (q (q (w 0x26240ee4a0f871e 0xdec2f285a70bb2 0x4744fb45d980e6 0x16d426f8a549313) (w 0x21c15c81fb1676 0x2b7c3a386ed164e 0x1d643b486d10e3a 0x1baa4fbc8f70ebe)) (q (w 0x1be252ac753086a 0x10de52a84370866 0xa820d9c4f50365 0x2b02485c4031216) (w 0x1d6252ac7a7156e 0x2cd41b6490f921e 0x1c92560c38706de 0x2e242024aed95da))) (q (q (w 0x2cd61ec84910806 0xa3a59dc491130d 0x1f9a5c4c05b00ba 0xd9c42e47e78526) (w 0x21761418b8c86cf 0x24fa4c0c1411301 0xf74531493f89f2 0x296e1eb8a5a94c7)) (q (w 0x21b243cc3e310f1 0x102c1fc486d89fa 0x2c561bc8b1487f3 0x22c2484c4f51211) (w 0x13e429748b189e2 0x160028a6a8a5f 0x2a1a535c00d14dd 0xdfc0ec4a6f801a))))) (q (q (q (q (w 0x2a1e27e8ab083b3 0x15da44cc4fd1131 0x26ec549457789ea 0x1f4610c87d09527) (w 0x2de21fac3d707e9 0x13d45674ab1839a 0x172e10685ca959f 0x23025bcc05d0f65)) (q (w 0x23dc4b248c189ee 0x21fe291887e92cb 0x242a57fcaa515fd 0x13e40fa490b87b6) (w 0x29960e68a6483eb 0x2a1a1fcc4c707f1 0xfdc1fa4a87886a 0xfde0048ab087eb))) (q (q (w 0x2592311c4750c45 0x9444f849658a46 0x2261bc808893e3 0x73a186c30d0375) (w 0x1b2a0e7c00b001a 0x21a43714ab18436 0x2e3e2bc8b14971b 0x1eec46282591331)) (q (w 0x266609482d684b3 0x2e463748a870e31 0x5a40b28197028d 0x2e5608f89891727) (w 0x17ea5cbcae30e71 0x11542064b99871a 0x2cfe59f87689737 0x1db2572cae50e59)))) (q (q (q (w 0x8345bf4b3d967a 0x2dea5bfc1bf04de 0x2e761c88b7b88b2 0x2e7e26588cd051d) (w 0x2e863ab8a2d0e5d 0x2e8e3968a2d0ea9 0x2e964a48a2d1531 0x2e9e22a823914f1)) (q (w 0x10d45438609110d 0x1cbc37e8ab907f2 0x1d143d387a30f3a 0x10c09087e48c13) (w 0x2ae659f875e8fcb 0x1e5a2a8c3390aa1 0x47c55046098c12 0x2cfe11f89ba9543))) (q (q (w 0x145a5d4c5e510d1 0x206c1024bab936a 0x213e04a884e975b 0x19525d7c19b02cd) (w 0x84c3724655841a 0xa5c15a4bb1841a 0xbf437d429785da 0x1e6c38a87430f42)) (q (w 0x1bd421f874e9767 0x17325dac4370f26 0x23944384bb7845e 0x115411c8b9491cb) (w 0x1b4410a871c9773 0x90441e42158e66 0x9925dec4591777 0x1cdc36a87090492))))))) (q (q (q (q (q (q (w 0x8ec41e4bbf8eb6 0xbb418581ba9783 0x24245894bc385de 0x2d603980b49213) (w 0x24264848b090a55 0x7d21a8c3510e71 0x10bc3f44b138c72 0x249404f8906885f)) (q (w 0xd1604e8344920f 0x10ba492c4571775 0x10be3ca878d079e 0x1d0c37d886d0e59) (w 0x1c8443686f0978b 0x4ac374486d8e6e 0x8c45d68952978f 0xe1c2e64bad812a))) (q (q (w 0xc4e18984a08b9b 0x1f12114c66b0451 0x2f2633786970d76 0x11c25e5c8911131) (w 0x292c3854bcd834a 0x292e38687170e2a 0x2eaa5e7c2410cf5 0x1c925e8c1bf041a)) (q (w 0x210a5e9c72f15ca 0x2b64294484395b2 0x2e5e5cb873a97ab 0x1b6436e81130dad) (w 0x287e0df8a1e97af 0x1c7a59ecb3d0edd 0x344ab4b399672 0x2f6e487832a97b3)))) (q (q (q (w 0x225a486c90d0a55 0x22e43664bdd8952 0x1cea5efc7350e32 0x10d44a24ae395c6) (w 0x2f8e095889697c3 0x1d0c37d86230f35 0x188e3d3878d0f42 0x1e6c4218893150d)) (q (w 0x1e843a186fb0e5a 0x221a421c7950f4e 0xf4c2304be5886a 0x2f9e5eb86e088c3) (w 0x2ab25f4c63d0f79 0x21745584ae395c6 0x108c19284249563 0x10944fd842097d7))) (q (q (w 0x2fbe137889697db 0x1d824c5c98b0f09 0xb045354bf1894e 0x113409b842494d7) (w 0x10840d284c297e7 0x7643c74bf5884a 0x1d5c38b86fd0dc6 0x6c42e54bf78ed2)) (q (w 0xb1616282e897f3 0xbe01780310849 0x14a2018c2a90e91 0x130a2b0c45f0ac2) (w 0x1f742114bfb834e 0x1bf25fecbed1036 0x18aa5ffc74512aa 0x9bc3114c01847e))))) (q (q (q (q (w 0x25e43c74c038e86 0x1d4c2538750980b 0x1e9c601872c980f 0x1da45c687789807) (w 0x302658c8882971b 0x1d4a5f8cbf10ec5 0x1e2c36e86f903b2 0x2ece5d9878c9817)) (q (w 0x30360cd81970845 0x2ab2607c38f179d 0x1d5a556c5170902 0x30463d1878f0872) (w 0x304e19183270841 0x2ce638f8b3906ad 0x30563a1826f0e59 0x1952457c8af0a4d))) (q (q (w 0x2dc01b46558b66 0xe1c14b83710a0e 0x305e1eb84ed058e 0x18aa079c0c901e5) (w 0x100c5534c198476 0x2f7c3994c1b88e6 0x1f603e862e97bf 0x129c3b88a510ea1)) (q (w 0x8bc51a8900983b 0x11c1584c1f8272 0x30863f189570246 0x2782611c2cf17d9) (w 0x72427949e18972 0x23944fd8bae984b 0x2ebe21d87ce91cb 0x2f424dac9b50a35)))) (q (q (q (w 0x72c3eb4c2784aa 0x30a610c86c68faf 0x204a29ac2770a69 0x6c408782490382) (w 0x1d0c37d878d0e2a 0x30b60e58a9e9857 0x1c240df82551369 0x20c439b49b58e42)) (q (w 0x221c3a14c2f8e42 0x29e2618c7a10df6 0x63c2024237846e 0x63e24f80490a42) (w 0x135a290c061017d 0x27743524c3380ce 0x21ec3b54c358d4e 0x2c543b5487b8eb6))) (q (q (w 0x30de3be875b0e96 0x27861ef844d13c1 0x2fb22b8c0250ae1 0x1ce261cc44307ae) (w 0x297261dc73110ca 0x1edc3bd4a5d87ae 0x30ec39e47b78eb6 0x11e40d684ca9877)) (q (w 0x944cd868c835b 0x4e41db44798052 0x51e07c81468997 0x27c24cdc12b02ad) (w 0x1df2128c2510746 0x110421043a390da 0x140c100444187ae 0x27c609f85c910db)))))) (q (q (q (q (q (w 0x236a61ec0071845 0x1fb438248db8546 0x16141464c3f842a 0x121e24387409883) (w 0x1d0623e847f0aa5 0x14d2621c4470819 0x2d9c3c74535897a 0x13c0bf4b678ed2)) (q (w 0x4141a38a6900a6 0x382082c50d08e2 0x1b020bfc5310a66 0x16cc2ae81d50296) (w 0x23140be86410b4e 0xa1a0a5c25504de 0x5f612a81b10ff2 0x17e45418341151d))) (q (q (w 0xc14223840901f6 0x119c23482990566 0xacc0d040fb87b2 0x3ec1928419098a) (w 0xf642858491166a 0xa661cf8baa81f7 0x9541a3c39f17a1 0x1d143c285410f4e)) (q (w 0x9043718073047a 0x1c5c3b4822f0e5e 0x9043ba45318472 0x1fe62a087848a67) (w 0x11161eb84450805 0x139c48081391469 0x2cf43bc490189d6 0x1de03b8020946b)))) (q (q (q (w 0x59c0b281b5024d 0x2a3e07f8bcc836b 0x307a55acab50699 0xadc5194bcd889a) (w 0x270612a89c09467 0x31163a5837f0da9 0x1e12623ca3b0f05 0x22d63c0877d116a)) (q (w 0x1da4624c1c104c9 0x12040f74c4b8b4e 0x1b8a626c10f0876 0x14042014c4f973a) (w 0x314e04a808098a3 0x1e5c4b485330df9 0x1e3c3d188d10902 0x1b8c1bb82d516ce))) (q (q (w 0x1e12299c76906fe 0x14cc3d34c558a8a 0x180c62a87f91822 0x4441f9453385aa) (w 0x15043d389c70902 0x19e43d18c110f0a 0x179430186c50d42 0xb545b387690f1e)) (q (w 0x1da2088c5450a66 0x4443c245338676 0x25cc3da41118f4a 0x9bc32a86488f4b) (w 0x2dbc29346559076 0x9243d247b58f4e 0x30340a147a5837e 0x1ba4b9c42309ae))))) (q (q (q (q (w 0x30ca4e3c3410132 0xc16384b3181a 0x78401789c717da 0xf5c4b5884b023a) (w 0x53c0fc49c795f2 0x180c2d988d507e2 0x1dfc324847b07a2 0xfc625184ad0a52)) (q (w 0x20ee32489311075 0x109c41d48d58b66 0x1e1439b826f1532 0x109e36a876b010e) (w 0x109415b8a9906b5 0x2754471483b87ae 0x4a441d877b07e2 0x17740fc81ab09c6))) (q (q (w 0x16cc2f886390aba 0x1dfc32486470c9e 0x82c25184ad0a52 0x1acc347866711f2) (w 0x1cdc13787f50de2 0x21c29c8785046a 0x141c11d86d50ed6 0x14fc3c1882b0e42)) (q (w 0x23543c241ab8a8a 0x1bc41098539185e 0x151c39b82910fee 0x4a43b584ff03da) (w 0x13fe26a840c87e3 0x220a2eec2ab0725 0x19242f2875b1476 0xddc3b584f715e2)))) (q (q (q (w 0x2fa41dc2a30f06 0x244073807b80f6 0x135441d8402817f 0x151c3c281ab0a7e) (w 0xf5c22484af0946 0x24403d40e78882 0x24606f880a80f7 0x1ec2ee85bf013a)) (q (w 0x20ac11381c50192 0x109403080490286 0xa4415582ad000e 0x12cc258840d0fca) (w 0x1e1eb84490806 0x107c0a180911511 0x3dc070407b8132 0x2641b082b1008a))) (q (q (w 0x2444e389cc8123 0x100c1638bc10a8e 0xdba048c3d70892 0x2aea064c3b30706) (w 0x9f404840e18392 0x1fbc06480e10932 0x12bc259825d0132 0xd042a38423084a)) (q (w 0x24622483d7005e 0x3844cf806714f5 0x2640db807b0192 0x2e9c3f28547009e) (w 0x11241eb884b0392 0x1514033407b8682 0x16cc0fd406789ae 0x3de27c88fd0c92)))))))) (q (q (q (q (q (q (q (w 0x123c13ec5390a1d 0xb1c6068067092e 0x1ec5f6800313f6 0x212c1a08c250122) (w 0x19e22483d7005e 0x6dc287848f062d 0x2c1203dc2cf00a6 0x2e1442880a30346)) (q (w 0x1f942a3806f00f6 0xf5c0e48ba70892 0x1e427485390a7e 0x8ec5b5407b883e) (w 0x19c0e4807b044e 0xf5c017807909d2 0x12c461c407b8892 0x12cc00140918882))) (q (q (w 0x6da001c42317d6 0xabc559831700a6 0x1ec24c80490806 0x1f942a380910006) (w 0x112401781c9174e 0x143a03dc06707ae 0x100c15782cf02f6 0x11243f284990092)) (q (w 0x14e429f806707ae 0x143a048c07b00a2 0x25c0a18423095a 0x1ec027809101c2) (w 0xbc0e48ba709d2 0x14e429f83d70892 0x100c17181aa80f7 0xf5c224842309aa)))) (q (q (q (w 0xd5c28c87768123 0x192432385f10c72 0x13dc3b540e18a56 0x91c239878501c2) (w 0xb8c0f28269088a 0x50c41582271016 0xb3c5c28a990122 0xcdc5d38051009e)) (q (w 0x14e4498806d00d6 0x7242798c4700ce 0x11241eb802f00f6 0x24615b85450a7e) (w 0x1e0c070c84911f5 0x5ee3ad878511f2 0x20041c988510282 0x18c54c80d303be))) (q (q (w 0x311c1d2893107ae 0x306407985208347 0x89c0bd41ab8476 0x6ac54c81a303ce) (w 0x151c0488003083e 0x1b40358337174e 0x311c03385391262 0xbc03d81c909e6)) (q (w 0x151429f844907ae 0xe2a2806701ce 0x2460e482271175 0x12c425982cf144d) (w 0xabc185809112e6 0xc24c80490806 0x14fc03d84f300d6 0x7245d387e50a8e))))) (q (q (q (q (w 0x19c1eb8449005e 0xf5c35a84408007 0x1ae4c287fe80cf 0x1ee3a1839f0e65) (w 0xaac16087f700cd 0x192447d87848123 0x17c41f88b3881cf 0xadc52e893101ce)) (q (w 0x1fdc201806709aa 0x14e447c83d70a8e 0x112400180911292 0x13fc03340918a8a) (w 0x19e1eb84490882 0xc03382910121 0x19e00180670596 0x151400184d5000d))) (q (q (w 0x30f405f8498800f 0x5041c980610806 0x274416582910592 0x307c003880514ba) (w 0x19c4158227038a 0x1124001800b0a8a 0x109c390400387ae 0x151c29c84d50ff6)) (q (w 0x262411d82270416 0xc08e896b0892 0xe7c59540038a8a 0x1d54154878c800f) (w 0x246447834d00cf 0x2fe19e833b0eb1 0x39e38c824b0e59 0x264a0a0c3af1485)))) (q (q (q (w 0x31141a4417b8a8a 0xb7a0d1c75b0f6e 0x311a020c0410bbe 0x6de29f81ab8a8a) (w 0x1a6317806900f9 0x1cdc3c284f71155 0x6dc2a285470f06 0x22120f3c53f0a72)) (q (w 0x2d0c31e88ab0bca 0x1cdc3bd878510b6 0x6dc2a285470f06 0x14fc4e683770a72) (w 0x15143ad81e70006 0xe1c19d81a283cf 0x17943ad89311782 0x79c3c18b430c7a))) (q (q (w 0x151c4e685390a7e 0x6dc2a280030892 0x79e29c87848347 0x1c6437f8b7d0e39) (w 0x1aa432e86850d96 0xb3e24085e88593 0x25a20f7c1ef16c1 0x230216fc5130f62)) (q (w 0xdf4185c3af067a 0xd86117867a862f 0x72c13f8a630689 0x2fac2658a65005e) (w 0xb2c09c844707ae 0xdc178402f8f52 0x10921a2c11f0802 0xf5c40283f194da)))))) (q (q (q (q (q (w 0x1106538892c884f 0x227c4d5831b17e9 0x29fc60f4445858e 0x88e22681c50446) (w 0x22a44a980d701e5 0x1a2079c23b038a 0x8d416b8221027e 0x3745f64221838a)) (q (w 0x70c396444786d6 0x71453c449790ea 0x1ee40d280108933 0x3414a8821084a) (w 0xa5616382b5052e 0x7600e802b02c1 0x2052015c0d10755 0x51c0b440d18702))) (q (q (w 0x58611c81a2828f 0xa5e28183c305dd 0xad6137825517f1 0x9bc10681bf1381) (w 0x600087408703 0x251a14bc2971731 0xeae27b8929075e 0xf0e27d88cf0825)) (q (w 0x12b632484e11795 0x12be0958529112e 0x58a258c56906b1 0xf644d341818302) (w 0x12945f244b38922 0x135e243856289ab 0x2f0a27fc3fd165d 0x12a41d54521925e)))) (q (q (q (w 0x14e63b1871d121e 0x34a2b1c22703c9 0x287c38c406380c6 0x200c0ea426584ca) (w 0x23ea0eac1c111fa 0x27e447e4569875e 0x1cbc38c80e7130a 0x222c48e82da8b7f)) (q (w 0x177621f88070bae 0x1cbc38f88f91395 0x9c50986848bbf 0xebc41c45e9804a) (w 0x2a0c39a84f71396 0xadc25181cd0396 0x1ea426583d7183e 0x18be1b0837708aa))) (q (q (w 0x36c10282cb0099 0xbc09c87a90fba 0x3fc238404d8996 0x20342bc89288997) (w 0x197660984468af3 0x28e2112c22512a5 0x10ec37d46b589d2 0xe6c28947418f1a)) (q (w 0x18ce06f86328f63 0x206a3f2c33f0041 0x10a654184290c66 0x12319cb551035) (w 0x2ccc3d147ff8972 0x12d426580549007 0x304c5f6405587be 0x1b8c48686e0896b))))) (q (q (q (q (w 0x20562408a008997 0x206e37184a70db5 0xecc40780d50795 0xdc4223836c901f) (w 0x20861b683b1088f 0x108a41cc3e10596 0x20ee1f1813d1256 0x4f40b884b90351)) (q (w 0x60457341a9800a 0x13c4724117822e 0xc74235418190e2 0xdfc15287c49097) (w 0xc4402b48758676 0x220e1eb8859080a 0x13c06d814505ad 0x5160e2822712ea))) (q (q (w 0x2804411c823111d 0x119413e890a910b 0xd8c46982a10a3a 0x20ac050802106be) (w 0x5140e289750242 0x100c1138989023e 0xd7e3da879484fb 0x2284232cc4b0c79)) (q (w 0x1ed63a286e304aa 0x2b8a45dcb1912e1 0x299c3be48c184aa 0xf3425184a90252) (w 0x1f0c2b2852903e6 0x6fc13784f90fe6 0x15961a18a9e83e7 0xe23e1c4a91395)))) (q (q (q (w 0x44c3a748cf8b9a 0x23563a987550e9a 0x9a4137884d15c9 0x21362938529075a) (w 0x192430189c307d5 0x1e5425483cf109a 0x19dc361869f0dc2 0x1d0c3d38ab7146a)) (q (w 0xfa42a4853b0a82 0x1dd421c82a9098e 0x120c35987c4909b 0x199c3db88df090a) (w 0x12163bd86030d1e 0x237e02880530501 0x1f92472c2551419 0xc2417c47e58682))) (q (q (w 0x13b419f846908e2 0x242e25b891e8613 0x13b4234832108dd 0x4443ab490f89d2) (w 0xebc1cf8a4c923b 0x1c5c37f87070e0a 0xe7c508491f8e02 0x21c1bd85789257)) (q (w 0x1b743948773125f 0x18f452c84d6928f 0xe342a544d78b8a 0x2d8c20d840492a7) (w 0x2f624b4c00d0012 0x2fac21283bb1566 0x1f9c190846892d7 0x100c2028b870bf2))))))) (q (q (q (q (q (q (w 0x282c3a2497187b2 0x25ce2a285490f46 0xeee00683e30775 0x2eea032c06508d5) (w 0x190c46149a7889a 0xf642858b869357 0x101c17380389383 0xb9e22a8b950cf6)) (q (w 0x20ca40bc23b102d 0x6c4125826d0ab2 0x1d622acc43f043e 0xe0c3a387690616) (w 0x270e1bb838d0a76 0x271e134822115bd 0x273611d838f1001 0x82170c2e11529))) (q (q (w 0x72401049d180f2 0x142c59a49d5838e 0x127c28f8b2e93f3 0x127e1eb811f1886) (w 0x147e00683dd1715 0xb1c4cf831b1785 0x227e1c38453113e 0xdb41b9805114e5)) (q (w 0x20ba290c5211786 0x47c32b482f8a16 0x13fe27f85968caf 0x267e28383830a95) (w 0x310c0b4818d0cad 0x6361eb8239023e 0x195e01c83930a92 0x85c2fb85b9127d)))) (q (q (q (w 0xeaa2dcc0871112 0x9bc38045f7810e 0x283610b8be293f7 0x234c29a87e515c1) (w 0xfc61f884208a6b 0xa041e5805100fd 0x129c46148eb91d6 0x284e37e86f90dee)) (q (w 0x1bdc154837f1515 0x1bcc36386ed0df6 0x23a2513c6f90dd6 0x1ce456d8ac70496) (w 0x6c43c7875d073e 0x1b5c39c821f0f16 0x28e42a0878c9473 0x14b222ec45d0a76))) (q (q (w 0x26cc30d87f30732 0x10ec443861d0c2a 0xc9c223439988ea 0xe1c22582c71352) (w 0x111e1d7876e864f 0x82016c0970059 0x76438d409780de 0x1bfc373871d0d96)) (q (w 0x19b633689e48c2b 0x1bac37785c10de9 0x279656f87689353 0x1cd251cc33b0ebd) (w 0xfc2521c74509ee 0xfc60e281c91506 0x2c7252ec3830e6d 0x29741b643b5876a))))) (q (q (q (q (w 0x1e12531c53f076a 0x16c4390885d0d82 0x29b42d28bbe94db 0x13cc0de8a5d14db) (w 0x20c0374a5d8a6e 0x147462882b1008a 0x19ec04c8a5d09d6 0x4dc0ad825d0a86)) (q (w 0x2eec2a081290272 0x47c53787e50042 0xf5c22a82cb0fc6 0x1efc3c2406f858e) (w 0x1c842d187f30a6e 0x47c2a08a3f177e 0x8bc25182cb0fc6 0xb1c01c853f0302))) (q (q (w 0xb341eb88c71776 0x2fd2037c06f08aa 0x16f427980510a12 0x12fc5364083839e) (w 0xdd404180211512 0x63453183b5147e 0x1f94193803913f2 0x2fcc3d483330252)) (q (w 0x14fc0378425100a 0x150c22a8bbb0a82 0x14dc3fc406f87ae 0x2ee411c88ce8107) (w 0x1c0204cc4551776 0x8209bc85d1702 0x21c40cc813b14ca 0x8bc2e6803902ce)))) (q (q (q (w 0x20a09dcbbb0a7e 0x1c842d1833b03e6 0x1cdc5df87090eb6 0x4ec04c8a3f0f02) (w 0x150c22a8bbb0a82 0x30ba041c53f00de 0x6fc09b8bbf0ffa 0x1c8427e87210e12)) (q (w 0x20c0948bbb0132 0x150403785430efa 0x1834517413b88aa 0x13d4254882f04d2) (w 0x1e1421981cd0752 0x14dc42d87e50042 0x4ec11783610262 0x15041a987810efa))) (q (q (w 0x20c094853f00de 0x4661ee81188107 0x11545dc82390931 0x1c2459b889a8277) (w 0x162c17a855282cf 0x118422f8175022a 0x59c084840508e6 0x1acc3ed87090436)) (q (w 0x1e0436a87370cce 0x17842f586130b5a 0x1dfc1e9814907d2 0xf6c01c813b0efa) (w 0x2eec2a1806f0106 0x5d629f84550a82 0xadc33485370f09 0x185c22f82f30542)))))) (q (q (q (q (q (w 0x11cc0b385a90c1e 0xa8c20384030212 0x1cc10d8433069a 0x1cdc3ed874b0e12) (w 0x311419f87810daa 0x4ec3be877f07a6 0x1bc04183db0072 0x11542a08bbb0a86)) (q (w 0x1d6c19d81750a7e 0x374483406f8a82 0xafc117836d06e2 0x3400585cd070e) (w 0xa4c4e0400b867e 0x1bc2488b3b0806 0x2eec04183db0016 0x7244e9400b88aa))) (q (q (w 0x20bc469836d06e2 0x140407d8a2b0fca 0x142c29f85370a06 0x119a037c9f907b2) (w 0x3741dc83bf063e 0x119a041c36d06e2 0x142c15984b3057a 0x267206ec49107b2)) (q (w 0x12cc512801f11da 0x98207dc33f0a16 0x243c17c8045060e 0x3ec18288c90bf2) (w 0x150406e8083067e 0x1bc29b85430a02 0xf6424889f90886 0x116005853f0a16)))) (q (q (q (w 0x157441981d3050d 0x1924327859509ca 0x1be0d8821b0a52 0x4a44778963072d) (w 0x9a41018201010a 0x13d43e8872100de 0x31141e980730436 0x1d2c38487850de2)) (q (w 0x1cdc3ad877f0fb6 0x13c419b87810daa 0x14fc2a185030efa 0x110c21580450016) (w 0x1be2818a2a808b 0x1f9403785410089 0x1be27a8018808b 0x20e166809f06e5))) (q (q (w 0x1f9427481710611 0x9540398bd0813f 0x1b342dd870081bb 0x231439b40fb8e66) (w 0x4ee31e87090f06 0x14ec2d381c1177d 0x10b408c874c82cf 0x5c62158433086e)) (q (w 0x4ec29d81670e11 0x4ee29b853b188e 0x4ea0b3c3cf0aad 0xdfc07d413b8a7a) (w 0x3ee39986cd0e62 0x1da43af84f51599 0x60627a88c282eb 0x1b2436c806f0dc5))))) (q (q (q (q (w 0x1b241cf87ec8333 0x1c0410f86e48393 0x87410d86e8839f 0x30a436441cf839e) (w 0x31220e9c1cf0d9a 0x26440c041f384aa 0x1fcc0f9870d0e2e 0x2bd431e86370b4e)) (q (w 0x5d407d8199073e 0x194a0c0c1d314aa 0x25120ccc48904ae 0x1bac25488d51232) (w 0x4243a787530eae 0xd3c472837f0546 0x18f42f285a70696 0x9760398bb5118a))) (q (q (w 0x1b8a130c13b0301 0x156c447429397ce 0x86c1bf81dd0b56 0x1ed45cb88d51182) (w 0x292c55c829300e6 0xdfc2f3842e8563 0x1cc158875500ce 0x2ae452581090526)) (q (w 0x4c41b0801d020e 0x15142a08261045e 0x1f94278833709da 0x761c1813b0072) (w 0x19e27884ed1799 0x1f8c12481091025 0x1bec61584dd0362 0x41e3d087151586)))) (q (q (q (w 0x1c143818a5910e9 0x1fb4341865b0e22 0x19042f2855d0822 0x23ac1cd87b10c7a) (w 0x25c408484730926 0x4c613481070fc6 0x2b2437289050e15 0x137414c42b18e22)) (q (w 0xac412a80731256 0x4c45fb864510aa 0x74c13480fb020e 0x1b1c1cf817c8263) (w 0x4c436e86d10d92 0x2fec06b80fb020e 0x9fc1348bfd034e 0x2fac21183690946))) (q (q (w 0x13b42a285410b92 0x4ec19f84e9066e 0x74c3f2813f0706 0x1206bc01d00ce) (w 0xda404e8879034e 0x13c446f8503040a 0x21b2083c7e5027e 0x4c63f2813f09e2)) (q (w 0x251431e83550f15 0x257a14cc2550cfa 0x1ccc366873103b2 0x1c2a0ecc42b0532) (w 0x1c3c38087110732 0xa640ec8bb28533 0xa665fb8aa7144e 0x7406b81070261)))))))))) (q (q (q (q (q (q (w 0x144041401d8276 0x35e61587a08107 0x263c12a810f03dd 0x7644fd410792ee) (w 0x13e460181070532 0x2a9c513845d0c2a 0x4ec5fb81d30856 0x1102083c541066e)) (q (w 0x11740d886150902 0x1baa098c1d3066e 0x4c434086c710ea 0x157461a894f14b2) (w 0x19042f285950b4e 0xe7c57a8b230c7a 0x261407d80d70c8a 0x11340e98541147e))) (q (q (w 0x4ec21584490886 0x12044bf40d7803a 0x7cc57487030872 0x72430185a70fe6) (w 0x2bd461f863d0c6e 0x13e412a81d48263 0x200a0e4c71d0e0a 0x2bd409886370fe6)) (q (w 0x2a2098c1c9073e 0x1cb43df824909f2 0x3ec09886e10e2a 0x58c098c109130a) (w 0x15042a289e10372 0xe408b8a6f0416 0x128c09d853109e2 0x90c09984ed14ce)))) (q (q (q (w 0x741c180d70a0e 0x4c441d41178fca 0x14c425181170986 0x90c537813314ce) (w 0x15142a085070416 0x13c4276808301ae 0xe0c09d83410fca 0x17940484083803a)) (q (w 0x23541bf80730c92 0x45e567879481af 0x35c08b88c1068d 0x292c0398bd301f6) (w 0x1d0a06bcab90526 0x35c2984131972e 0x141c10582430232 0x1f9419b85450a82))) (q (q (w 0x740418383067e 0xcdc06b41338276 0x1e9a06bcbd3026e 0x2ae452580d70f6a) (w 0x58e2a080d78276 0x20c00e845508ae 0x15040c0401d8266 0x4ec041801d0a8a)) (q (w 0x12e413f8106803b 0x102c61c819d02b2 0xd0419f87e509da 0xecc002836706ca) (w 0x982041c01d0762 0x4ec041845b008a 0x20e1cf88aa808b 0x58a022c5450089))))) (q (q (q (q (w 0x115422b812f10fa 0x1f942788045089a 0xec41d9800506ce 0x8bc06b4045803a) (w 0x60419f87e50232 0x15142a084b50a0e 0x741b283b3008a 0x15241c1813b09da)) (q (w 0x28ec41188c4803b 0x35e22a8118808b 0x264a083c1090fc5 0x120416f401d803a) (w 0x110c3db877b0233 0x1c243be86f10856 0x311c3c1883d0f02 0x150c11f85470a92))) (q (q (w 0x313431e412f803a 0x4ce10c87bd04aa 0x4ee0df826f1025 0x52e0df82190295) (w 0xe2c1a0823118a5 0xe7c0a587a282b3 0x1e8439481638a76 0x19c434c86bd0ec6)) (q (w 0x14ec3cb41818e7e 0x1f8c2d388a4833b 0x23143c7863d0886 0x1e9c1cf82550266) (w 0x67429d87690e8a 0x22a0cec33f09da 0x16542d987fb13ba 0x424013814f0946)))) (q (q (q (w 0x4ec2e585290b8a 0xd4c12a87f10f8e 0x6c427c820f037e 0xaa408c413b84de) (w 0x13e400c4119887e 0x15140c0819d029f 0x67600e806102b2 0x72629d898502f9)) (q (w 0x1c64396839f0432 0x15140c0819d0e3a 0x60600e806102b2 0x9bc0cec9ef0c79) (w 0x95437e88a109f2 0x1bec0df8a3d0a76 0x1a0437486ed0d4a 0x29c1a981810dce))) (q (q (w 0x60600e806102b2 0x9bc320855d1881 0x1a9c37f871715ea 0x1c141cf87010d06) (w 0x151438881b10a76 0x1c0437287150426 0x4bc05381810dfe 0x7403081591326)) (q (w 0x672097c9930a82 0x1ef413781bf041a 0x1e5c55587250e76 0x14ec4278549109a) (w 0x1e4c3a786b90d2a 0x1e1c386877d0ebe 0x249406b89a70482 0x1f942788353025e)))))) (q (q (q (w 0x741c580a7067e 0x277c12c878c825f 0x18e4310894f079e 0x192c01385a709ca) (w 0x14a444b86490c8e 0x4c4254820d04de 0x6fc27e84c70816 0x4445f4878e8303)) (q (w 0x1e9c0cec7570e8a 0x35c29d8a4b0302 0x60626381710816 0x640f684c715f5) (w 0x60427e84c70816 0x14ec19b87e5067e 0x76613784ae83ab 0x1b9438b89911762))) (w 0x102c29d81d50e02 0x60427e84c702e2 0x5c619b87e5067e 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4612176969611717165060),(1,1121528813870424245),(2,13825851550),(3,38388006990268140102524990),(5,1139547610292084905),(7,123159128162462),(8,8302039254095380144290),(12,1080956278069444661),(13,98966248267922),(14,9187446938639141339288),(15,121509458256066),(16,13020446866),(21,138553297830077),(22,873798943896756375),(23,8523427204578732859561),(24,7896107239004271452229),(27,11275534473),(28,13423018121),(29,125357748953282),(32,446469076701800752085140192849901102628868),(34,67704457980801161986744340),(36,13691617436),(37,27179220998),(38,8523427204578330206377),(42,77078245430942384246014124),(43,8744675526429528965284),(48,13423149193),(49,554663635604325655665785897108),(50,8781713157803979686053),(51,1121523314969731241),(52,564556275180358766082416378007),(53,767599598230850743701644697638),(55,1080956278069321781),(58,151738241974293),(59,873797844385079445),(61,138551350763584),(62,564556275180358766082416378002),(63,1080978823360118984),(64,65288783471741156182868104),(65,4686036009553142390849),(68,8539149485082718888721598407294980),(69,51509978373943148145705045120749010950),(70,873798943896707223),(72,841875397453310374490657144852),(75,7748506307153129291924),(76,75264118804727096902328489),(79,8781708643209840279710),(80,963857191877664914),(81,963870386419859607),(82,534854781291855223646099546248),(84,948297735802635907881561923609),(90,693273021504043199034315448328),(95,1753171),(96,163834346430501),(100,9187491976835109216406),(102,6491103965106261146749767719919624),(103,995395035397914781),(104,8523409194030191943830),(107,9187509982986207830179),(110,37782326446708430412881945),(112,21194327484270488930443367283836880205898337394770),(114,19327623192),(115,1135012671427944502),(120,75263934175139728844816520),(121,616561847342982539574571638920),(122,1080969475564863656),(123,58035154528362660169564182),(125,76169706198141216529842232),(127,11544125607),(130,5172603779422606638722159625003180),(131,8560320698774137094181),(136,15533302549721576448053),(137,572025879736934501),(138,1315106069726691365),(139,115461714013200603090509948),(140,309519165702405862788157579305),(145,810742502202319010),(146,127008827957394),(147,1026919682631049378),(150,6004321182859828947092691524853768),(151,9187446938639141339238),(152,76171182108830290097987648),(153,4612194980714980483113),(155,864790094702649399),(157,338959623272665538393539954051426111791128),(160,4686036009554081931329),(161,819750800968704162),(162,75264118597542821405933727),(163,4706088536082561923127191480361096),(165,21104029962086610243610200223252529156),(167,1080956278068928565),(172,75263565321322500002619528),(176,1121528813870031017),(177,22747295626660902027440930985630692398662886146052),(179,292186494105866033488158335026),(183,1026938371308290143),(184,343046002641749315494360841283576617820215),(186,9372026979810939306068),(187,14020939695025891459117),(189,2040049),(190,309519165370242859625922076713),(191,1148549307357716630),(193,13134644792563942072356),(195,1071985918092066983),(197,1080969476370210990),(198,5050914272654343882935243027849352),(199,626473226302449032197855346844),(200,1067454278904684692),(202,131949784858717),(204,314474553079782138634903617581),(206,628942456108253603401611223093),(208,9224435015574619766959),(209,1121528813870055605),(212,71032915225967506482290846),(213,138555177181277),(214,111225344864161332294164521),(217,41708260784243249805131881916041846876),(218,4706083587042561680726951894204552),(219,16712081501),(220,1080969475564880044),(221,1080987069898670284),(228,338958625885309452226968369878270724186153),(231,864790095776391193),(233,864790095777169465),(236,2576158206762330919662310503407657),(243,136905372729470),(249,11363757346092111798297),(250,8438017250203577189429330403844146),(253,1396185707164516374),(266,864791194214498361),(272,5050891988523308798280730473201816),(273,9187518998431061680297),(274,7932955736241769693337),(276,125351037075500),(281,7527140876319328665753),(283,70126147164347284642406553),(290,1414199006632255530),(294,99139296374458968636465169),(296,117279824591127130738393092),(301,112163139592373),(302,1557204060232087515820067490710439714047950438188582346777),(305,138551351550132),(306,762629099354133433325755711513),(317,113812339941558),(318,338959789730653725859252977242252063735954),(319,1040435979809480854),(322,208915598770241),(324,96718677547956825762471968),(329,76776087785532471916036120),(330,4706091025262411109805528452735112),(331,616563358869331569066963943560),(334,1035952722691031239),(338,102763306749625409194270793),(345,126457461932231),(346,2576175540341064424466460612829222),(349,1711436585461653569),(354,75264155603635255375331496),(356,58035154767076534996934710),(359,37783101282017120721739817),(360,1035945575865442498),(361,187475121897525),(363,1121500773102297254),(366,111527244178577625526616072),(368,114912321380546),(371,41376886890059195519062468845632782488),(372,75264155603631956639121576),(381,3023205),(382,34156213169750180115161129),(384,1724947384343765057),(386,13624737989),(389,4685981958110874099785),(390,1080994217730908366),(391,13208440772759499882534),(393,9298240007368016109740),(395,4685981958110806876185),(398,13691871431),(403,75264450855133672457781449),(405,38388006945207401260163094),(406,571995401465880107155968999574),(408,1121522215726686392),(410,9187383865151929393302),(417,14363025571),(418,4807505549462647410159650086363288),(424,6896583826352857292600909240991797),(431,945862966101816062487867342942),(432,1121522215793647785),(448,2576175524320657438197634274738180),(462,3431477227868632694788),(465,11438017276772405919912),(466,16913268957),(468,968378385838825619),(469,572017631721873430),(475,1071983720276500646),(477,8560329699376321839267),(478,115461271246280445146349662),(480,16913260765),(481,2231322579063163345058536771600422),(490,9187518980837935972488),(502,107598788757237480561221673),(504,574474002033395887142451085474),(506,70428378623756191166537896),(507,8486470648993630453907),(508,1144042955796766823),(518,8707908163813707784361),(519,13208400238713586335751),(520,1441187619047669777),(522,5152356033649957404454437828468806),(531,616564265785084220624243851426),(532,4827785482279489260633876944142482),(536,5111761500860725137296643293438076),(544,4612172442925030367280),(546,42208039780444337808391130762169622664),(547,1035945570563047519),(562,115159555831772164546535449),(565,1071986469458493610),(566,1135033556780425301),(572,12618536781614682906631),(578,15533185453937207943271),(579,1711436585461522509),(587,767598993767940939689752985638),(589,3121521),(591,76473081517812830998700185),(597,208915598712877),(598,115758705980227949366239273),(600,129661648008657123765010454),(602,8560329705974935371934),(608,1148547112495603902),(612,37783101322573159686963280),(613,5152356007050859182738896042033176),(618,111225344855154132972478505),(619,69792441075201483545914924528461545476),(639,586854611610386775795960291481),(653,14020088505352482988085),(655,1044961021054591139),(656,39881545947237950901767404785025351816),(663,14093884489946221781047),(664,1144051206966288510),(665,17046683731),(666,42374213549945236149938798869202911394),(668,4868308198224948219182815717810260),(678,1535792350696718391),(679,26373832708),(680,292182262422707962826025648148),(681,1783467236833492996),(682,10920940896786378424337),(684,314474553079642506154123493401),(685,3514709),(686,3547457),(687,4612194981814492127273),(688,314472437348935365191338115134),(689,9187325326054764462228),(690,1126026914798387363),(691,1823999633479827460),(692,14094177263506634489943),(693,26105479174),(694,1073790980),(695,1062977070912282820),(696,29688424751120),(697,2793753),(698,3252501),(699,4685954937063872380966),(700,572005537026654230),(701,215427259018350419494434127897),(704,3449113),(705,3416379),(706,18143552602118),(708,3219749),(714,3449129),(715,130307900350620),(716,2695465),(717,3547433),(718,136904297676817),(720,13208377722364716834889),(722,3416373),(723,3449141),(727,2629943),(729,3449143),(732,314465182982266348834113527833),(735,5152356019142478607171414575726640),(736,103366958029716727928602697),(740,1044962120432017571),(742,1121514518205628585),(743,3023177),(746,3449161),(747,3481929),(748,69955329364254090510729902544617119769),(750,4739224175110302531131353192245093688494333960),(751,14094456504279408427062),(753,3416405),(754,3449173),(756,11437801045707048001543),(758,38386789365533939371253785),(760,3449175),(762,4169428067158132711465),(763,4685968439065587408921),(764,98967523492005),(765,1121522215793795256),(766,11806208974138932330537),(767,11806425149670160785449),(768,3416421),(769,3449189),(770,1044962122310475815),(772,5152356033651507408378877164454014),(775,3481959),(779,3481963),(780,84),(784,3481969),(785,42208100627673148615652777736834826302),(786,8855491096657825472564),(788,93095774639526633083830374),(789,1121523314298650777),(790,1531274456747122756),(791,616563963479675699238689300544),(792,9187505471133934075928),(793,65289595178037038875353224),(794,762639979686937866331388051510),(796,3416445),(797,8412580081106571526193),(801,3137905),(806,14130620340011451170884),(808,14020552415698735734876),(809,314474553079800153585719148592),(810,38387748627739974543253526),(811,338961118999219282650055631002409008177304),(812,1376296),(814,8560329705974935511191),(817,1753174),(822,1884262),(825,229256563753025),(826,117656267776084),(829,1121522215793655977),(840,819738699427684393),(846,819747501359243321),(858,9261265442881156669593),(864,93696436785893249061896230),(879,1148555359906414687),(917,37782141979267693183123481),(928,9298185926231953645673),(946,37782916629923850497703956),(954,1121523315305283753),(978,2398328961401501253652),(981,7969961829224420925593),(982,8560329705973257412771),(983,9224444023324234260675),(985,26306805766),(988,8523409194030192017609),(989,1711436585125814325),(990,14020088508101866037301),(991,210015244632119),(992,364833356090834950),(993,14093884494345543671895),(994,342297762009759748),(996,12544763301824874299412),(997,767558491468922935149192429609),(998,38388006850642804872822837),(999,37783101295547713229389892),(1001,1008905278281949205),(1002,1008905282778734613),(1003,1126025815018365091),(1004,2941225),(1005,1053968771675201647),(1006,131404995747998),(1007,13208440776058035019814),(1008,13355951676603929239594),(1009,8560320698774137094308),(1010,14430134434),(1011,13826089157),(1012,107598235323386772274618404),(1013,3121511),(1014,563000534714720292),(1015,1121496924677259414),(1017,3383679),(1018,1121523865061073065),(1019,1040457421158785193),(1020,139654957310078),(1021,9187550532427633582244),(1023,1076489519061647518),(1024,1121523316177961144),(1026,1121527164602982598),(1027,3481897),(1028,208915598639169),(1029,1121500773102297238),(1030,210015244443710),(1031,75868397206561829718458527),(1032,1121515067961417897),(1034,1711436585461653589),(1035,9187325324955051335833),(1036,3137877),(1037,9371999915327724838936),(1038,8781695141208057897161),(1039,8781695141208057634985),(1040,574474002033440942382594539718),(1042,30528181035036517274271748),(1043,255922915840005653940270428147788284575817),(1044,37782326334113491792052260),(1045,1121523865061089461),(1046,103366367679854926216224793),(1048,11437512786193838170150),(1049,732894659248600801855731433497),(1050,1121523865061073049),(1051,3383639),(1052,70126220946839223790092483),(1053,8560329679583434801315),(1055,3137917),(1056,210564866211932),(1057,42208100627673148689439761731207266422),(1058,68010305574058450387910792),(1059,8523224525002509672598),(1060,7768737351596159853078724267909202),(1061,8781713157804114108586),(1062,2776749067240179693759328586137864446438613016),(1063,64986552030362042941857945),(1064,71939646596776409353797790),(1065,9187491964736656031880),(1066,1080989268317634665),(1067,693273021061307823869334331412),(1068,1044962122512498852),(1069,136903760986184),(1071,1044961022799651021),(1072,70126220762173494508462216),(1073,792374714829109685930913316909),(1074,13134590746069744394313),(1075,102762089264516544363667481),(1076,12544200349122673680409),(1077,108205022599515166275854434),(1079,107599010100150317097787465),(1080,594281343638898662748470952072),(1081,1121499673590669476),(1082,6896328775943756378828550348783620),(1083,767598994579597709721581092926),(1085,12544794894092944998420),(1087,945858734197148425462020489310),(1088,75264192600692998406480008),(1089,70126220964836027831566500),(1090,563009332955488276),(1091,111225344864161882050142249),(1092,103366625961301253300871193),(1093,732894659248564768110910160904),(1094,12544457057050213105732),(1095,1531292598688981012),(1096,3449191),(1097,3137895),(1098,3137847),(1099,314472437348728171568046686246),(1100,108202919607636519910039593),(1101,93090424309049696622772249),(1102,1121523864994128056),(1103,616566683636723464178459287688),(1104,208915598581820),(1105,1387141674337476644),(1107,108203214796076295335501894),(1108,9187446923243293974664),(1109,4686036009553142448193),(1110,38388006954238242632466487),(1111,38388006990268139163058236),(1112,8191327264457543295155),(1113,14056689230934203318308),(1114,115461787800176900076126302),(1115,208915598639157),(1116,12617996332616766644249),(1117,846811438770522514336355360790),(1118,1711436585461702748),(1119,13134590746069744132137),(1121,1720444884563640385),(1122,1711436584052072501),(1123,9187550532427633672358),(1125,14056927951404959334448),(1126,3023169),(1128,107599010140683813457141833),(1129,1126024165750923445),(1130,76171182108830290634858568),(1131,3121473),(1132,314474553264195515285078712342),(1133,487786158579748881873892974674),(1134,309519165702405864438230564937),(1135,139651869835455),(1136,111225344855152482161532969),(1137,1711436585059000412),(1138,762608846267896463795855589401),(1139,14020606488585574522972),(1140,14056711752231344865328),(1144,96718751551107552250363945),(1145,1891581670403719230),(1146,2617376772),(1147,139653413519479),(1148,139652339515511),(1149,14094177263506634489950),(1150,14094177263506634489966),(1151,111225344864161881848815657),(1152,9261310487121687404713),(1153,628949710917712017774084849732),(1156,945856920660845050928582017118),(1157,8671010170416655884454),(1158,38388006990267039651184700),(1160,105565331120191),(1161,14094348405793723768926),(1162,38388006990269789302931548),(1163,1711436585461702716),(1165,15532428756830967447588),(1166,15533302549726542938165),(1167,628938224572692040710687129652),(1168,1035950524204638402),(1169,14094132211017686171672),(1170,1121528812796190873),(1171,176480005750844),(1172,1540300897455366166),(1173,38388006990268138558832700),(1174,11806479192865420795952),(1175,4685864854623212724249),(1176,139653010866271),(1177,2031632),(1178,248),(1179,69520245219352135603650710),(1180,1474612),(1181,1144039664039944292),(1182,139652338999380),(1183,1396185707231764502),(1184,792354167776189725485709049909),(1185,2080894),(1186,309519166034519324153791029289),(1187,594275903103631374412568764478),(1188,123159665246297),(1189,574473397570418526382873444519),(1190,1044962122511458341),(1192,7748509414678930619070348159533150),(1193,76776087826070365382713536),(1194,96718234826099057001693225),(1195,70126147164355531113824418),(1196,70126147164346734215446597),(1197,8191327264458147291289),(1198,126450682921004),(1200,1076486766054400162),(1202,115461271246303540729077822),(1203,4686036009554216190017),(1204,72242025625634307268993187),(1205,4706091025564679449181886164041894),(1206,1058471819668201636),(1207,8191327264458147291295),(1209,6004222191484785292005558534307865),(1210,69520023853916902279889046),(1211,8855491103255029473344),(1212,8855491123046238773348),(1213,75264229318509969669914688),(1214,8855473088856519991360),(1215,107598382910851810100584484),(1216,8523364145387386757278),(1217,8523364151435908554902),(1218,139650863120447),(1219,1062978720246833316),(1220,1044961019980849315),(1221,1144046262452748399),(1222,1062977070912282788),(1223,9372026982009962094644),(1224,8855473082259450224692),(1225,224),(1226,11806488226453558566953),(1227,1080969476504428716),(1228,1121500773102297127),(1229,732891939128536614101915607048),(1231,628949711471168441462466019512),(1232,2398346975799675273257),(1233,1711436583582310453),(1234,1126029113553248419),(1235,1121523315238051993),(1236,6937153601551853363584978555387944),(1237,1661898089407823937),(1238,1966192),(1239,828762948696006679),(1240,111225787599531549472956457),(1241,13355951676603929239626),(1242,4543710415798548108500329472393236),(1243,9408807852129016660127),(1244,75264340165662030207402148),(1245,1121522214787023001),(1246,229256563695669),(1247,14093884494345543704663),(1249,9187491977928110825556),(1250,9187541525228378931364),(1251,41376907169982945343406780769616166975),(1252,1711436585461317677),(1253,1720444884563640407),(1254,9187519006130461647001),(1255,623994323835375601402128957492),(1256,873797844385112213),(1258,13020602547),(1259,2988714853097999040516),(1260,12618104419557713788935),(1261,4612104877383062962180),(1263,1657386792662138897),(1265,213310692229192),(1266,139650191228991),(1267,11400484201054459166740),(1268,2040001),(1269,2064508),(1270,963862687757623336),(1272,75264155558589912044683427),(1273,1121523315305259177),(1274,115154353575222151915962409),(1275,628943061087708304366296563796),(1278,37782916652441848634556436),(1279,1661896989560627292),(1280,208915598770261),(1281,13134644789265474297892),(1282,69520023853918551547347096),(1283,792354168956826382199259856928),(1284,99139812883294132015538193),(1285,89464679944441726964629529),(1286,2576158206762293841521080401207321),(1287,1121523865665069209),(1288,38388006990268139028594748),(1289,945862965659067149035810332712),(1290,6789217068525412442264),(1291,208915598770229),(1292,115154796297076621940506660),(1293,6678523088336269287572),(1294,11806479219254303842345),(1295,11363577188362450542617),(1296,968374537346662553),(1297,116012302827723),(1298,116012168577221),(1300,11363757335096324431908),(1301,1031425481885638808),(1302,1121522214787014809),(1304,33234391602689927129018199344973234230),(1305,8560262138230789955653),(1306,76776087785532471916544086),(1307,619042563973544139259202478189),(1308,15435874387),(1309,15033409629),(1311,12215287859),(1312,4686036009554216321089),(1313,1144031965982154816),(1314,136902151143476),(1315,9187491980683735875782),(1316,1715922041469313092),(1317,76776087785532471916265524),(1318,38388006945223346661892151),(1319,1715936335791538231),(1320,37783101282031965806698569),(1321,187475122028636),(1322,76776087785532468694941820),(1323,968380583385489559),(1325,1071983720276762790),(1327,72544183063844546979741802),(1328,963877533245440151),(1332,105014904578210),(1333,70126220838741285646262440),(1338,1035951071811674151),(1339,9372026958920352137279),(1342,1076489519061254295),(1344,72241878051680066983215262),(1345,1040449724778561682),(1346,13020618931),(1347,13208377722364716572713),(1350,1022418282630906004),(1351,75566534713553545113993383),(1352,7261726632431280655047143631675462),(1353,75264081852675110420553876),(1355,126458199982199),(1356,123159664853081),(1357,1035951071812714535),(1358,8855473093253559672903),(1360,9187509976388265722025),(1361,128658296299604),(1362,126456052047991),(1363,1135039063198040173),(1364,6937153597319948578877451872649270),(1365,139653413257335),(1366,940903345712967483750748102748),(1367,138552223989949),(1368,6715425574330449731637),(1369,963883583378350277),(1370,6896474882491059329170697871720485),(1371,1144052859253260407),(1372,9372081028507381825620),(1374,1144031966519083097),(1375,72543445194081598597677142),(1376,75263823593768775262331042),(1377,76776087785504980098580598),(1378,623994323835375601401323290684),(1380,105565196886077),(1381,623994323835375601401323290677),(1382,9372026952322342895700),(1384,2535581007550282500193285631811625),(1385,8855491097757337100342),(1386,113262516879511),(1387,9187347846801680384148),(1388,1080992568865448047),(1390,1135007170179334207),(1397,106663500767381),(1398,6937153601551189208745129422815314),(1399,4169256927623177912361),(1401,8855247895681011990640),(1402,1711473423597674588),(1403,14093884494345543671873),(1405,628949711139081990146973040766),(1406,569510453226042011783747043380),(1407,594280738807035956261507031090),(1408,1616860993286922332),(1409,102767992790125915969388636),(1410,8523251547150365376687),(1411,14020088508102268690485),(1412,8486367065098930667583),(1413,9372081028500267327595),(1414,1121524415823651010),(1415,8633941017688607113279),(1416,115461271264321231934898270),(1417,7728132914075768724591176608833586),(1418,12618036868861838139465),(1419,1026930676404617305),(1420,900803494331211861),(1421,963880281621340245),(1423,9187347846801680384164),(1424,943348092852287876447051620393),(1426,114856586804406360558354524),(1427,819747498071064615),(1428,616563055457095872614973587604),(1429,38388006990268140102582334),(1430,8486321998865147748406),(1432,71637525831346041698820274),(1438,76171182108830291574382678),(1439,1121522214787096729),(1440,9372081028507381825760),(1442,968380583385440407),(1443,124825944586065824656441366),(1444,1711473423597674604),(1445,846820508518507072122249740361),(1446,99140403674553777119756305),(1447,767577836680365726217831694392),(1448,9372026978706796634212),(1449,14020606485287039639644),(1451,26306945048),(1452,1396163717603188761),(1453,767595368392479713289621651568),(1454,762629099280648200405175910436),(1455,878301993499820183),(1458,83568857112649),(1459,1144039663100477509),(1460,564559297605601783394453438615),(1462,75264081893216304569229465),(1463,9372081028500267327591),(1464,72543961702915662465122404),(1465,9372026952322342895728),(1466,139104932986992),(1467,115759000952470203263262745),(1468,26307076102),(1469,1121515067961319577),(1470,2576175530365655471155003118370820),(1471,172884213976837873013883093676908972392452),(1473,1121522214786900121),(1474,1121522214786998425),(1475,9224435015574619766949),(1476,1441187618913452049),(1478,102768066577086815899713589),(1479,14130669882906021371977),(1480,886423103283045288725422334016),(1481,574473698252265855907775398024),(1484,1121522216397775032),(1485,9187541524128665608361),(1486,136902687924377),(1487,2292184664666115886695801392857120),(1488,76775977055486095714222134),(1489,76171514145678780992651318),(1490,9187509996181689655385),(1491,9187509997278986649769),(1492,15532572889063621042201),(1493,37782326334113491792052244),(1494,75263565298804501731590297),(1495,37783101282035264676986921),(1498,1080990367829262441),(1499,1121515067961434281),(1500,75264118804708954893262984),(1501,1121523864993865881),(1502,1121514518205505689),(1504,1121523864993964185),(1506,93701049043938105942311015),(1507,7084306385671010312231),(1508,128649974612012),(1511,1121522215793533081),(1513,76776087785532471916281910),(1514,115461271264321231934898238),(1515,72544035706055943324147736),(1517,4340812027341407171546128400703541),(1518,2576158207668988206232602373668902),(1519,103371053648305536340049984),(1520,309519166034519323604035215401),(1522,111225344864161881983033385),(1525,1044962122311262374),(1527,314472437348741682366928797734),(1528,1080992561953103956),(1530,628946084140271246017618886854),(1534,8560329705973794463902),(1535,6491000004743129523869415578763320),(1536,1121523314298724505),(1538,9372026982013183320164),(1539,8855491107653075984456),(1540,102766074049470690405032004),(1541,4868342865986804806501641170337845),(1543,1121522216397512857),(1545,1044962122311393487),(1546,9298023804342151118911),(1547,75264192600717190279798952),(1548,1121523314298626201),(1549,76171182126846889912991853),(1550,38884259807578374461026941875876757589),(1552,574473397570418532980345864354),(1553,574474002033391397288128561310),(1555,4612100385330925314068),(1558,1126026914529992867),(1560,7464550728466248030946107084079208),(1563,12618608897491293765726),(1564,9187519006129186717854),(1565,881484038544254334632626659392),(1568,792301272474860606768535437318),(1570,1008916277895045205),(1571,16913268829),(1573,127248814027918456293597209),(1575,9372067496263928496152)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1866953,get4 s1866953 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1866953 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b9438b899103b1 0x60627e840b0e02 0x161c06b80e5140d 0x1574468854f0ef6) (w 0x95431e86410c06 0x311c3c1820d118a 0x1d6c3a587090e6e 0xcfc0b886670d1e)) (q (w 0x131c00e80a70fca 0x12a45f740e5825e 0x14dc3c2817189fa 0x1cdc54d81bf041a) (w 0x15040f6840b0e12 0x23ca0eac0e5025e 0x1e1424284a904de 0x35c2a085370e6e))) (q (q (w 0x1f9427e80e503aa 0x2f4a072c12f067e 0x213c39085410a76 0x1f9427880d70482) (w 0xe7c0e441d5867e 0x1bfc10c871d0e5a 0x1c8437385410e32 0x3940ea806102b2)) (q (w 0x4bc205801d098e 0x72629f8b7481cb 0x8c40ac884f00c1 0x56600e87e509e2) (w 0x56439485450e41 0x52c0f341d581ca 0x1e0462387830de2 0x1acc34787090e6e)))) (q (q (q (w 0x58c37c41d98cce 0x1a6435e87630f42 0x1514388873f0ce2 0x7240ea80e503b2) (w 0x2dfc3d0416381ca 0x1e2c2a087a3079e 0x19c434c86bd0a76 0x35c3c087110e7e)) (q (w 0x75427e8163124a 0xcfc3f2833701ca 0x3964f4812f003a 0x82097c4f90ca9) (w 0x1dd20b1c3e107c6 0x71c1f841c9845e 0x95455888b283ab 0x62409341d98f76))) (q (q (w 0xe4093c3d510c2 0x8bc48085cd185a 0x1fcc47e41e7889a 0x966193881c83df) (w 0x986380826f0e2d 0x1b2c37f821b0e31 0x8bc0934137826e 0xeec0da4127889a)) (q (w 0x17243f28258836b 0x112c14cc2c7182e 0x13e43c987730e52 0xac63cf84f509ee) (w 0xaf63cf853b0f01 0x13e41588bb70e51 0x13dc3b983870f3e 0xac63cf82bd0f46))))) (q (q (q (q (w 0xaf6541836b04fd 0x1c4403989e71135 0x136c400882b0416 0x13d43c9879f09ba) (w 0xdfc3d184f90e52 0xafe3b182b10ea6 0xd8c13f880b1841 0xbc3f18109057e)) (q (w 0xa8c01d8b0d07ae 0x13e439482b10f3e 0x1e4c27b87730596 0x1e0201dc7a309ea) (w 0x1dcc3cf827f8706 0x1e8215fc7a309ee 0x11cc28e873f13fa 0x100c105822b185a))) (q (q (w 0xf5c017880112ae 0x13d43c9879f09ba 0x13e439484f70ee6 0x79c605402f8e22) (w 0x1ca427a879309b6 0x74388876309f2 0x1e8c27b87730562 0x110c01741e78f3e)) (q (w 0x1c4400e807303ce 0x13d43c982b10f3e 0x1d8c3d184f70ee6 0xbe15f86dd0076) (w 0xbc415841d05ad 0x13d43c9879f057e 0xbe3d184f90e52 0x110c1d489f100f9)))) (q (q (q (w 0x27cc4158227038a 0xf5c221865c8077 0x740f3836d06e2 0x1e4c158879f0076) (w 0x1ca427b877309ea 0x9fc01787a309f2 0x1e8c27b87730f3e 0xee4508762805f)) (q (w 0x157443780cd0081 0x190430185950baa 0x136435e86710c7a 0xaa410f803306fe) (w 0x91c01d82b10ea6 0x15043c587a1104e 0xe0c41588010856 0x1b741bf84db09b2))) (q (q (w 0x9a43b182b10ea6 0x1be40e28227005e 0x13dc3b9879f0446 0x13d43c984f90e52) (w 0xee39f87810f46 0x1063cf85490f01 0xea03ec1ff0659 0x304c03e403b8082)) (q (w 0x1e02020cbfd17d6 0x110c020809d0192 0xec00e81e707ae 0x1e4c158879f005e) (w 0x1ca427b877309ea 0x10a200ec7a309f2 0x2eb43ee81cb039a 0x1eac166895b01be)))))) (q (q (q (q (q (w 0xea415e402f8716 0xbc2778bac8077 0x1eac166803b01be 0xbe118838b12b6) (w 0xbc27888470fc9 0x74017c231012a 0x13e43c987730e52 0x1e7c3d184f509ee)) (q (w 0xee50c88c4803b 0xdc203ec01d15e5 0x3360b18417011e 0x964047c08f0249) (w 0x203206fc44b1306 0x202092c3af171e 0x8c403083f701e6 0x40c4ba4081812a))) (q (q (w 0x2142079c4ef040a 0x2f72081c005096e 0x279438e875f0386 0x1dda0b1c7630ed2) (w 0x79e3d38ac309ee 0x1e9c56184f90e59 0x88e4a3876283ff 0x1e545e28895022d)) (q (w 0x2594623884084ff 0xef442489e48563 0x311c49880bf0562 0x1bec2dc86e08563) (w 0xaf63d3872d0eee 0x12a43928a1d0de9 0x25f42d9855d16b6 0x144c595863d0c82)))) (q (q (q (w 0xb7e236875e857f 0x58e5558b2702c5 0x9fc15f82df073e 0x89c4c28afb1556) (w 0xafa179c20b046a 0x261457d89f7073e 0x6c439a430791ee 0x1dbc3b986531252)) (q (w 0x25cc3ab43099252 0x1bf2184c3090dc6 0x17c418489a913da 0x91c28a863d0b2a) (w 0x25d403c808503ca 0xddc4c4830704fa 0xe3c4cf80bf0212 0x152c5cc8bb50a0e))) (q (q (w 0x1d52184cba705e6 0x1e9c3bb87950616 0x152c5cc83090f42 0xbcc2838377133e) (w 0x2dbc5064309974e 0x1b8456e872d0386 0x2aac3d387950df6 0x1794447875a863f)) (q (w 0xc9e62385130c7a 0x1c403c827d063e 0x96c119854903ca 0x15c1bb84010612) (w 0x2e9c1798b310a0e 0x124c247847307b2 0x1e624884950b2e 0x85c0aa80ab03ed))))) (q (q (q (q (w 0x1bc453a85b30b2a 0x1c40f581090daa 0xcc43908327176a 0x1e1415880990716) (w 0xddc62385130c7a 0x8d455585070a92 0x311444740ab84b6 0x18f42f2875b03ef)) (q (w 0x1c42a48c470a26 0x114c1fe84ff03d6 0x123c23983d90156 0x1e40e281bd0922) (w 0x2ae249825b046a 0x124405585490f05 0xb9c1c7867a8157 0xc1a12dc239023e))) (q (q (w 0x141c5cc827f071e 0x96c1798afb133e 0x8540b1425b8a96 0x311c16f8b6d073e) (w 0x115457d827f057e 0x2ac4c2825b08a6 0xf6403c81c51556 0x12442cb848f08e6)) (q (w 0x2ae11187a280f3 0x1d7c23684471499 0x58e3ca87250e76 0x85637d8a010dd9) (w 0x1cd2111c5050795 0x96e1d7871f04de 0x5cc00284bb08e1 0x2a3c29a41738a1a)))) (q (q (q (w 0x8414f817304ee 0x26240a2897500da 0x2e9c24a82271662 0xf6403c850d09e6) (w 0x18f42d983a2828b 0x2b1413bc51302e7 0x8cc40b8247188e 0x124424784730a76)) (q (w 0x2e9c24a85970926 0x8ce0a283d900f2 0xc6413dc27b0981 0x248413d41bb8376) (w 0x6ec175829b05a2 0x10043f2853b0726 0x15c283853d1312 0x14342798493091e))) (q (q (w 0x8cc01b814500f2 0x1e202bc3d9174e 0x9dc3c141bb8a76 0x15c11a81bb188e) (w 0xf645d3849108e6 0x140c5984057828a 0x157c378405780ae 0x1c843c1877d0e6e)) (q (w 0x6ee0d88440828b 0x51629e81450f01 0x1b3437482170e31 0x123c0a242338d3a) (w 0x124402b81c500f2 0x12ec0bf800e828b 0x101c1828105097a 0x115404c80bd0172))))))) (q (q (q (q (q (q (w 0x47c173867b1706 0xf640a282391772 0x15c0e28079092a 0x1b3a007c0790a76) (w 0x2aa41ac85c1010e 0x146202bca9715da 0x251439b40799592 0x2663c087090de2)) (q (w 0xa4428381fd06e1 0x27449b40b987f6 0x6c031804f04f2 0x114c2818081017b) (w 0x73401080b912ae 0xf6427989a504c6 0x14ec1d2800f0b2e 0x2e6286853d0922))) (q (q (w 0x1e4320855d140d 0x2e7a082c1d31592 0x1d0c0d884350492 0x1e8438a87950df6) (w 0x4160e98c47020a 0x1b743638be10d99 0xd241a780b10d92 0x18f42f2877d0eb6)) (q (w 0xa8c082878300f2 0x288c0c382f10946 0x18c02889b7061a 0x311c1d2847304c6) (w 0x6c01b84f1066e 0x56451684530682 0x124c248848f0172 0x14f429d800f0b2e)))) (q (q (q (w 0x1461a187d68037 0x17943ad88690da9 0x1cdc384851b0c7a 0x3c239876b0f06) (w 0x6c248853d188e 0x38c14740638a76 0x1904038855d1526 0x95402281b10432)) (q (w 0x1c24378875b0a26 0x1e0c4d68c470e6e 0x6c5d280630462 0x3c24784730a7a) (w 0x30da00dc4910a76 0x5f42f882690dbe 0x144c10c84a30c7a 0x1c243c186f10132))) (q (q (w 0x26b45da8c470e6e 0x124424784730a7a 0x11629d850d001e 0x14141fb82630179) (w 0x165c022838b0a7a 0x124429d83a5001e 0x14144ba40458036 0x840e684f300da)) (q (w 0xe1c02889570556 0xf6400d804508a6 0x1e200dc50d001e 0x14f44e78acb02e6) (w 0x12442478473188e 0x6e00d853b001e 0x26d2022ca490a35 0x1c2436a873700e6))))) (q (q (q (q (w 0x18e622875a80a3 0x1c9437a85ff0e75 0x18dc25481ee80db 0x2b3428a82bf08da) (w 0x9fc56489851556 0x6c5558b7315f6 0x11cc2478491001e 0x26613086fe80f3)) (q (w 0x2caa058cc150f4d 0x251205cc97d00f6 0x28fc57f40bd8952 0x1e64f48078820b) (w 0x1e4c880070e09 0x516039837f111d 0x21c1bd83af0961 0x21dc37087770b6e))) (q (q (w 0x5ce05f872d0ece 0x8ac1988a531719 0x954232417f945a 0xe7c0bf87450a26) (w 0x28b437187a70ed2 0xa3a0bfc49108e6 0x8640d8825d0b0a 0x1a842a4874504aa)) (q (w 0x15743d186fd0d8a 0x1e143d385130c82 0x1da43d3839f0e2e 0xf6438b817f0a66) (w 0x6c007848f08e6 0x30da0bfc0790922 0x18f42f8838b1262 0x2e94038888e830f)))) (q (q (q (w 0x152c07688a9018e 0x18f42f28231030e 0x31e62385130daa 0x31c053807303ed) (w 0x311c289863d0bca 0x1bac05e8730818f 0xdfc2a487530e9e 0x31c0398885176a)) (q (w 0x6c03c817f00c2 0x11cc24784910b2e 0x2141bc8928817b 0x3bc45480c50ede) (w 0x1d3c36c8231071e 0x280431e85f100de 0x165c23980c7017a 0x5fc03c84910036))) (q (q (w 0x123c0ba848f00c2 0x5d205ec01b001e 0x31e00d800f091e 0x101c39d810911c9) (w 0xd3c3be82a30a92 0x87431e85e50b4e 0xb7c36c8a0100e6 0x31c0378a390dea)) (q (w 0xf6405e8a2d08a6 0x1e4248848f08e6 0x2914380407982fe 0x18fc3108be5017b) (w 0x264437287051402 0x11cc03c87110e1a 0x29540bf800f091e 0x124400d800f091e)))))) (q (q (q (q (q (w 0x1b243dd86cc8037 0x1c0c3dd873080f3 0x18e402b807906fa 0x254432486470be2) (w 0x1e1203cc3af152e 0x1df43a5876b0616 0x26400340c78f02 0x2ddc29440079556)) (q (w 0x2dbc3a186e10162 0x2aac38a87950e5a 0x4542c48b7881db 0x157443185e9050e) (w 0x18f432085a70b66 0x2b2405c851503b2 0x1c5558a3f130a 0xd84105853101da))) (q (q (w 0x14ec2a48383133e 0x1244247847307d2 0x11545dd8149001e 0x1f4c44740078036) (w 0x1d6c03180b98daa 0x17942a5823d0662 0x11545dd85130c7a 0x311c0284063988e)) (q (w 0x18c29e875b026e 0x2eec007848f08e6 0x1244003801b08aa 0x179405c875a80a3) (w 0xd841bb85130c7a 0x1c623878300a2 0x3c24884731776 0xd7a003c01b08aa)))) (q (q (q (w 0x14647b8b031032 0x144c31b87f31169 0x23dc62380a700a2 0x1fcc3e140519262) (w 0x18dc36c86d30dc6 0x23dc06385131376 0xddc0288783135a 0x8f429e8c470a0e)) (q (w 0x1f541a5405188aa 0x222031c0bf1532 0x1c243be874b1452 0x101c084876b0d1e) (w 0xd2c1a480130546 0x29c5c187371292 0x18f42f285a700c6 0x2fc22a87830a26))) (q (q (w 0x1463ad8051188e 0xae42f088371059 0x1cbc3ab86e3171a 0x14ec02840638e2e) (w 0x1244007801b000e 0x2261ec8473091e 0x1e5c3bc839f00c5 0x1cc3834063817e)) (q (w 0x14e205cc6d3110a 0x1d64368874706fa 0x14a2063c7690ebe 0x1c7c13782550152) (w 0x1e439a84a90da6 0x15244d6891f02c6 0x23dc05f80c700c6 0x1cc4c8852680c7))))) (q (q (q (q (w 0xe7c1d788851092 0x18f42f28b8c80f3 0xe7c03c85130e2e 0x1e605c88f7017e) (w 0x1b8c367830b0db1 0x1e605c8079135a 0x1e43b189c30ebd 0x1154031836106ee)) (q (w 0x1c745ed873280c7 0x9bc16440798ed2 0x1eec31b87f30a52 0x1cd403d85ec8153) (w 0x12a405487190d9a 0x6fc39540a982c6 0x1cbc3bc86e30e8a 0x26b448f80790152))) (q (q (w 0x18c1c6854906c2 0x51c438406391ee 0x1e6052804f0372 0xe7c0df820d0075) (w 0xee39787690e8a 0x169c3f98a290bbd 0x2963dd863d0c6e 0x1cd403d83af1159)) (q (w 0x12a405280a98e32 0x177a01dc03b02c6 0x18dc3f9852904de 0x58c25480a90f76) (w 0xe7c02240a591ee 0x29455e87690e8a 0xec08484070546 0x3bc48f8079006a)))) (q (q (q (w 0xe3c1208549141e 0xd622a8063135a 0x5cc04280ef0669 0x1d0c058872d025e) (w 0x1d541c6854906c2 0x272c32485f1162a 0x1ddc3d38b6f075e 0xd438a87950ece)) (q (w 0x1c028808911ee 0x11cc1ec800f0036 0x165c24a8491091e 0xa040d3809e800f) (w 0xe241b9403591be 0x92c03d403b8586 0xe7c376404591ce 0x18e29d878280a3))) (q (q (w 0x1d3c3c988330e75 0x28203cc6f50db2 0x26c01040098012 0x2260e282248043) (w 0x272a04dc7e51581 0xcfc41c40a189ee 0x2a60e5884e814b 0x1f2a05cc4f7137d)) (q (w 0x3406b40c789fa 0x3b627a87c281af 0x2b42077c9d516d1 0x7b40354147886a) (w 0x58e10687a480d7 0x225a0b9c21902f9 0x2a94484417d89f2 0x61e55283bc82ff)))))))) (q (q (q (q (q (q (q (w 0x1e202bc35300ad 0x148c4a84079976a 0x3de0f680f68373 0x1f12040c02f0101) (w 0xe144ad41cb881e 0x1efc30281fa839b 0x18f431b85b30fe6 0x105c14e41d989ce)) (q (w 0xb609f802c83df 0x3461d9809301a1 0x20ac17682950a41 0x204401b844b058e) (w 0x4d400841f7870e 0x463f28a21039a 0x5f209acb210f75 0xde4185417d8256))) (q (q (w 0x2061c5808083fb 0x3b6434881901d9 0x10d406384e11131 0xd342b980b2818f) (w 0x17744a68a0a844b 0x87c01983d7100e 0x1fbc06d80088463 0x89c0e2813f0402)) (q (w 0x136117804c81b7 0x1c7212ec3850f55 0x9d400242619402 0x11ec114426384e6) (w 0x12345e4427388fe 0x1f9213bc2730f12 0x12d213cc4ed0f5a 0xdc41b68093011e)))) (q (q (q (w 0x43c4408f84f2 0x635b866b0d26 0x9dc245847d0f11 0x9de1d9896e8127) (w 0x1bac39881350e05 0x19bc2b6427b8e9a 0x28213ec6970d76 0x290c00c42818c86)) (q (w 0x1f214ac5230e02 0x113440f407d8a46 0x148c49d8b708537 0x180c21d83ec853b) (w 0x285c27b863d0dde 0x161214fc4810032 0x6c4143828b039e 0x152414a8ac904da))) (q (q (w 0x1a9c34186410aba 0x1f414e829f0dca 0x1c142b58250839f 0x1a0c3538993039e) (w 0x79c14e829f0cb6 0x23c20e7c07d0a46 0x1524564870103a6 0x292c372802f1326)) (q (w 0x19042ae87110a46 0x1bfc50e80bc84a3 0x157438886e504a2 0x194205ec7130c82) (w 0x196c05e84ab13b6 0x1c2c38886a70d06 0x9464128a02817b 0x255a14ec94b12d5))))) (q (q (q (q (w 0x4f46118c390522 0x25ac14e8053009e 0xa761cf8808827b 0x18041428c3b0e65) (w 0x217c03f429f8c72 0x71e0e3856480ff 0xac63af829d0e75 0x6ee37781bb0ee5)) (q (w 0x1c7215fc1a715a9 0x11dc0a342c3873e 0x1c340c086fe828f 0x6065558afb0032) (w 0x2bf2164c84506dd 0x2bec56180191592 0x110c29d82d19556 0x152428182c9012a))) (q (q (w 0x18407289ad0a82 0x602173c383179e 0x15042a4853b176a 0x6061c185070416) (w 0x100c15f81a90625 0xf0400f836f0d6a 0x1f8c07e84f30236 0x6a4287401f87ae)) (q (w 0x13cc00f880f17fa 0x3e407e80f5118e 0x14ec61087e30236 0xb3403f85410a92) (w 0xf5c05280e51042 0xe0c5e78a0f0302 0x7d45ff401f85ce 0x18e42d3855d0c6a)))) (q (q (q (w 0x1c2a03fc63d0c82 0x12043c78631029e 0x7fc564807f1692 0x26b40538a3f130a) (w 0x2c4c3dd407f8416 0x1fa07ac1bf04de 0x15042838bbb141e 0x3941c1853b0a92)) (q (w 0x120409a407f803e 0x1c8c38c86e70dfe 0x46e0a780bc81f3 0x1e3c38b82cf0df9) (w 0x7fc07c811b0e8a 0x10ac4d6853b130a 0x1fc00f845b005e 0x2d44495875c81f3))) (q (q (w 0x83407a84810f0e 0x2aac4c2819d0262 0x14b207ac9ad03da 0x18f4323891d15b2) (w 0x28dc2388b49053e 0x13ac13487dd033e 0x7bc0028bad040e 0xacc1d683b102be)) (q (w 0x25412e81cd0592 0x2b2407a8bd304ee 0x9041c180e5135a 0x152407c844d1496) (w 0x3d600f853b00fe 0x192444888f50fbd 0x19dc3618795022e 0x26b407a87a70f1a)))))) (q (q (q (q (q (w 0x1fc2a480f9089a 0x1fe2a0801f0a76 0x1cb427c81c30115 0x18e415d869f0d86) (w 0xa1c2e285c30b66 0xdcc20c809e8117 0xb2406283c501d6 0x24fc09480851216)) (q (w 0x310204fc1c30d82 0x188c04f85b30b8a 0x39c34f86c309f2 0x29c1a9808b0496) (w 0x27c509408b930a 0x18f431b85b30fe6 0x1bec37382bb09f2 0x27a045c08b0362))) (q (q (w 0x11042e280010b66 0x18ec3c68723125a 0x26b41c1853b0116 0x6017844d0a82) (w 0xa2a045c2130cb1 0xaec320855d0b0a 0x1aa4342872d0362 0x22c39186e701ce)) (q (w 0x15044d680a70002 0xbc4c2844d00c2 0x1ec44640018a76 0x7ec045c0850186) (w 0x25fc1f5814d09be 0xaa430185e50b66 0x1ec289409f8e66 0x22a061c7430c7a)))) (q (q (q (w 0x27c1f5893f09be 0x30c30185e50b66 0x1d0c39984810552 0x1ce439886e90e32) (w 0x8ec2a489ad0002 0xbc1c185410856 0x1fc5e0844d00c2 0xaec46b8a1c8003)) (q (w 0x1d143c7872f0dfa 0x13b4066408b8f4e 0x1134017808b0002 0x2f042a489ad0a76) (w 0x61c1807f0a82 0xe0c1a9884d0f19 0x2a4008408b8a82 0x27e254866c8023))) (q (q (w 0x9b4045824b1256 0x26b4053813111aa 0x445558ab90a92 0x150411d8bc108b6) (w 0x22e29d800100fe 0x1d5c3cb848102cd 0x70c04587a70f1e 0x2ae40088aab17a6)) (q (w 0x26b429d800108b6 0x2f0421585410476 0x84c063400180fe 0x224439e87910dee) (w 0x2cac32484770b66 0x2e42008cad917aa 0x2c241378b0f1602 0x27fc26a40118022))))) (q (q (q (q (w 0x1b9c392872715a6 0x1582008c0110e32 0x9bc2bb8477072a 0x2a8c38e8b270ec2) (w 0x4403d82df073e 0x22e555860915b2 0x202c51088df0c65 0x26e2054c23b012a)) (q (w 0x1f9408e81e3155e 0xb0a061c4f1067e 0x14403d82df0bea 0xc1423584a31422) (w 0x99c090896d030a 0xec426240cd848e 0x1ebc14881a1148e 0x102427589d5060a))) (q (q (w 0x8ec1ec80c303c6 0x10ac0458007019a 0x261457d827f1782 0x18429d80a91556) (w 0x45e789cd16da 0x152403f83830a82 0x2f1c07340cd935a 0x104c59388a10496)) (q (w 0x191c44886390562 0x3ae13f88fd0c92 0x1c94125816b15dd 0x12a44bd846b0dea) (w 0xa8415b80eb0946 0xffc5a2804905ee 0xb24066811d0242 0x22c00383d90186)))) (q (q (q (w 0x2a45558afb04fe 0x2f3c4e68b6d00c2 0x26b429d800107d2 0xe0c2a0823b0a92) (w 0x603f8bc10856 0x1fe13e81470cb1 0x158a054c1c302f9 0x13b406f40c3838a)) (q (w 0x1d12066c44b103a 0x192452187350ad2 0x22f43f588a681bf 0x91c06140eb8866) (w 0x110c2b740f580e2 0xdc41d98b5e81f3 0x45e1c1833f148e 0x112c2158b671205))) (q (q (w 0x1e8c1fc87970886 0x1e9c1cf87688237 0x14ec3ed411b8236 0x2b642528797026b) (w 0x4d43ce41478896 0x26b42258ad9028e 0x1e5c29d877c828f 0x4d41fc414d95b2)) (q (w 0x94209ac9ad029a 0xa9c0a6c63d0c06 0x53e1e88baf11c6 0x53c1d0814d0575) (w 0x1a3c33386b30856 0x113437884430ef6 0x51c3c1874b0e6e 0x5363bf89ad026a))))))) (q (q (q (q (q (q (w 0x53e3a882a90ec1 0x53c1f9810d1791 0x180c31088e10652 0x1e643a8863d0c7e) (w 0x1e6c37b873d0576 0x14ec6028aa70f32 0x434253811a821b 0x14ec2158147089a)) (q (w 0x26b409a8443029a 0x46e4328768821b 0x8fc078414d8f46 0xd3c1bf80710dc6) (w 0x14cc5b3839f0692 0x534303855b0ed2 0x1843c28757180a 0x110c0868147089a))) (q (q (w 0xdfc1a440f1826a 0x129c4d641358552 0x3c6086853d01e2 0x18e07880631615) (w 0x1dfa078c39f1839 0x15244c541478a92 0x53429d877e829b 0x262a031c10d00c6)) (q (w 0x53e031810d8a82 0x18e0a7853700c5 0xfba086c5230219 0x53e30085e3156a) (w 0x57e5e482571391 0x222c0fc80af0519 0x19042ca85b30aba 0x7242f287c8815f)))) (q (q (q (w 0x2eac393863d09c6 0x95410d8381118a 0x1cc35d866f0d2e 0x59c2a4897682cf) (w 0x4343cd8ad90dee 0x148c40d84a70efe 0x129c0a3416797e2 0xd3c09f8958828f)) (q (w 0x179427183d7118e 0x18f45d5872712f2 0x2c9412a83810266 0x52410e814712ee) (w 0x2b6403184a302ce 0x1e6c35d866f0d2e 0x263c03984a7021a 0xe7c5f885231036))) (q (q (w 0x2fc4253810d0f36 0x87c26b87b2827f 0x43450e879a828f 0x1dfc2a489770e4e) (w 0x121c0af4167894e 0x1e6c0b385c30c72 0x15244bb8bf1021a 0x4b20afc4a70efe)) (q (w 0x1ecc2c784d70b2a 0x22ea0b3c1b10096 0x202c2c88085106e 0x163c1348525025a) (w 0xcc27b804b02ce 0xe0c6038771087e 0x57c0f6882b071a 0x1a5c20581b1043e))))) (q (q (q (q (w 0x4343cd86bb0cde 0x25dc5f885231036 0x129c3bf813f0a92 0x3012025c06315b2) (w 0xe341c1865701e2 0x4fc02586f713e6 0x148c031877f17e2 0x129c086879b15b2)) (q (w 0x148c1c7898a8097 0x2b643ba80f18096 0x25da096c04b0482 0x263c393813b029a) (w 0x148c0318bc1005e 0x29c086879b15b2 0x129c09686f70096 0x18c41a898e805f))) (q (q (w 0x74452f40638a46 0x13dc02580f100c6 0x129c096802f0ee2 0x18e4450402f935a) (w 0x18e2cc888a8097 0x16cc2e2892d0f05 0x6c413581c303e2 0x4361eb840c81e3)) (q (w 0x13bc1008189132d 0xa6c09c822f10c2 0xb4002412d87aa 0x2a1458282010406) (w 0xba416282c104c6 0x15043d340058456 0x19e4350854e805b 0x264c29d89428277)))) (q (q (q (w 0x28743a2413f805e 0x1e8c23b8a00829b 0xb63c2802d0f3a 0x57e1a482a301f1) (w 0x1da20b3c2390cf5 0xe343c2402d805a 0x16843ab881102fb 0x27ca0c0c7790f2e)) (q (w 0x46c3ab418582fa 0x6043d181850237 0x1e3c31e88910c06 0x6063ce802d0f46) (w 0x1e3c0c085cd0235 0x18f4301879d0f46 0x1e5a08dc239005a 0x195c3ab87790b42))) (q (q (w 0x1e8c1c6838f0706 0x46c0b3878508aa 0x1e74016863d1122 0xbb41cf88da8237) (w 0xe342a082b70f4e 0x22e4043893106b6 0x1e8c3bc88f906f6 0x5f441541818e5e)) (q (w 0x17c43ce818102fb 0x1e120c0c02d0c7a 0x11140c041858a92 0x1b8c22983d70a66) (w 0x1da408d8b85006e 0x2a1c0be872e8303 0x1e743d181810f2e 0x1bf4016863d1122)))))) (q (q (q (q (q (w 0x1d120bec4530236 0x6140c0c7a3110e 0x1e8c21f87a708ee 0x1bf40be87570a82) (w 0xb431f86210236 0x46e3c2813f0f3a 0x1a8417a86c50f89 0x1e3c3f0816d1366)) (q (w 0x18fc30b87a30236 0x19e409f879d005a 0x7c0a286e28237 0x1c5c2f282d50222) (w 0x954625401f8ed2 0x1c5c37185490e8a 0x2dec37e41458f4e 0x5b61c187a3117e))) (q (q (w 0x2cfc5d0814d0df9 0x5140b6878f179e 0x18f4301801f0eae 0x1c5c01686410aba) (w 0x1e743d187a70236 0x60200fc7850706 0x313a0a2c7a3087e 0x1d143d382551896)) (q (w 0xb431e811b0e2e 0xa3c09d8b56829b 0x53437e81b10432 0x1e8c3a282551896) (w 0xb4320855d0c7a 0x1d5c08d87170f4e 0x51209dc7850a92 0x17620a2c6fd0a92)))) (q (q (q (w 0x20041c786e30436 0x15243a282550a62 0x1e5c1eb8443028a 0x1da409d81110b42) (w 0x11dc3c2801f0ef2 0x1e743d1813f0f4e 0x18fc310863d1122 0x1fe408d8717005a)) (q (w 0x2dc609803a803f 0xb6163844517ea 0x284412a8b850e1d 0xe7c27c873d161e) (w 0x1dfc3cd87270a92 0x6201dc13f145a 0x2e8c38a84f916f6 0x2e1400f839105aa))) (q (q (w 0x1a340a58734816f 0x177c37786b10cca 0x20045bd802d123e 0xe4422983d71802) (w 0xb600f813f145a 0xe445bd8b3f0021 0xb45168aa5135a 0x22f431b87f30172)) (q (w 0x2e1405b8477073e 0xb600f89ad0076 0x1ccc27c84771481 0x4fc516871d0ec2) (w 0x1d6c2a4801f135a 0x134200fc02d0ece 0x15744aa402d8502 0x230c00c864f0dca))))) (q (q (q (q (w 0xc8417c403b84da 0x223a05bc46908de 0x2eaa05cc8a101ea 0x2407740f5849e) (w 0x81450a89748013 0x22077c1c5046a 0x8d413a80ef14c2 0x1a650a80688013)) (q (w 0x3be0e28a6b13a9 0x772088c5411325 0x94c085861f0b4e 0xbfc4f1410b835a) (w 0x2da08dc4d10ad6 0x2de2fc82af0556 0x4444d68a2d05a1 0x34425b8a808277))) (q (q (w 0x114c2a580cd058e 0x1592066c01f07b2 0x2014080896908c6 0x3461ec8427084a) (w 0x7fc14a8ac90075 0x26b425188f91286 0x444066862b0416 0x20c2080c13b145a)) (q (w 0x1bfc0d885fd0b5e 0x6414a8ac90dca 0x404463812903fe 0x7c1ec89ad1286) (w 0x28b408880cd11f2 0x2e1409d862b0416 0x1962628064803f 0x3361c3829706d9)))) (q (q (q (w 0x6c44d08b2d0b7d 0x12a44b341019556 0x40437a80510277 0x2a2028caab0496) (w 0x1ba438c873b12fa 0x1d8c02585b08153 0x2a4125805116b6 0x8cc555827f130a)) (q (w 0x5ac07f8a6905ae 0x22845a7404b9286 0x259c2d9863905be 0x2a432486470496) (w 0x2aac13f898511fa 0x6940d382d70466 0x194025846b0946 0x28ea028c9430fce))) (q (q (w 0xc6c4b382ef071a 0x22aa032c4a3064a 0xe341c38a3b1262 0x11ac425831505de) (w 0x9fc4c280a900ca 0xabc01b89430096 0x100c090811d00a2 0xf6400d8453080a)) (q (w 0x2aac00f82330222 0x1464a9882a8097 0x1ddc370837b0c59 0xabc17840658ece) (w 0xf2406940a9865e 0x2e1c0248345078e 0x4061ec81e90242 0x132c3b3837b0eed))))))))) (q (q (q (q (q (q (q (q (w 0x88c1d6890d057a 0xb8423985970196 0x77c0158407080a 0x23e41ec8943048e) (w 0x202438c402b817e 0x16cc31c8065127e 0x23f432486470bca 0x296c17884a30546)) (q (w 0x34c0a1839b078e 0x21405180d5009e 0x4842748049012e 0x3bc11981e90202) (w 0x1012024c0370152 0xf640f089d10b2e 0xc7447c802b0092 0x250c21382c1058e))) (q (q (w 0xe34054804b1732 0x1444c2801f006e 0x982015c4530222 0x16cc31c849700d6) (w 0x23ec09486490c8e 0x88c23183ad118e 0xb1c17081c711f2 0x11cc203800d1732)) (q (w 0x114c1ec811d080a 0x39c4fa8260801b 0x1ca439687190dce 0x4a4251808501ee) (w 0x2014068829706e6 0x33c074800d084a 0x20ec23985970206 0x2614015811d080a)))) (q (q (q (w 0x8cc01b8943071a 0x12c07783d9003e 0x36229811100a2 0x311c49880bf01c1) (w 0x2a643c1875b11f2 0xf64025800d113e 0x14400f80371286 0x1dc2006c4530222)) (q (w 0x22f43b086db1172 0x144c569826f0156 0x1261cf87608057 0xac0248045122d) (w 0x17c4323863917be 0x14447c887f0c92 0x250c088801f08a6 0x29dc055402b801a))) (q (q (w 0xe7c45e8770808b 0x14a43238639075e 0xbc015867504b6 0x11447c8943001a) (w 0x44400f845300a2 0x1b841bd85f68057 0x12639687670eee 0x444028801f0056)) (q (w 0x250c006802f08a6 0x114c1eb84448057 0x7e4056834e8097 0x306c2f285b30546) (w 0x2cac09586491092 0x29dc39487930a52 0xe7c00886f90dba 0x2aac42182330676))))) (q (q (q (q (w 0x1d7c21a808a809f 0x2aac42187630dda 0x4ac449830e80cb 0x1ca43c982b70a52) (w 0x33437c8a770f32 0x13c1cf84ed0022 0x12c555884300ca 0x7c01b854b0056)) (q (w 0xbc229811100a2 0x100a006c943001a 0x461ec8405016e 0x1c1c377839f02e5) (w 0x22aa015c4f7127a 0x2afc1cf804f875e 0xa54136802b159a 0x4444a181e700fa))) (q (q (w 0x126c26a402b801a 0x1894387870d1402 0x1c0437287110e0a 0x265437a40658e2a) (w 0x22f4320855d00fe 0x1bc39d406b873e 0x1fc3c8406b80d6 0x1fc3af406f8e7a)) (q (w 0x1f4037806b0e66 0xd3c5198a9080d7 0x30c2037c5e51122 0x1b0c34f861f0236) (w 0x1bec21a87430362 0xe74037407f8f42 0x1cc21a810b00fe 0x1e6c55b87950676)))) (q (q (q (w 0x1e843b387430dc2 0x19dc34f86c30df6 0xbc025806500d6 0xdc22982d51286) (w 0x3400f838703a6 0x1f92025c1110056 0x19612c82c70b92 0x1fb400c84f508d9)) (q (w 0x1c3427a803a80d7 0x212c251806b0e02 0x33403e81751592 0x101427481090bf2) (w 0x19400d8a550022 0x152c054804b07b2 0xac1c383310486 0x7c01b800d03a6))) (q (q (w 0x27a408884531286 0x1d8449e89148023 0x36c594401b8ec6 0xd2c293807111f2) (w 0x18f431b85e50fe6 0x311c3c1801b0a26 0x2a9c01780bf1262 0x445a08c011532)) (q (w 0x9a4110401b9286 0x250c293852d11f2 0x2d04077801a803f 0x7a00dc0110a86) (w 0x154438f401f9262 0x311c29589c704e2 0x2ca447c80711262 0xb8c1728a15000a)))))) (q (q (q (q (q (w 0x128c2108423056e 0x150c44e8943003e 0x8d4283839106ee 0x1d6200fc0ef07be) (w 0x24c462383570696 0x2ca447c8071017e 0xb8c1728a15000a 0x150c2108423056e)) (q (w 0x141c1c88377113a 0x1607783df046a 0x311c32485e510f5 0x91c45782bc8057) (w 0x23e4015807115ae 0xae62380bf1286 0xaa01bc2630441 0x24c411a850706ee))) (q (q (w 0x1425184b7006e 0x7c32485e50be2 0x6c008854301de 0x8d42838391113a) (w 0x17c43248186800b 0x28d44a18bd31112 0x1a4405401b9262 0x6c0e2800905ae)) (q (w 0xe440028293017e 0x8d444e850706ee 0x2d02002c0110a86 0x44002844b0a86) (w 0x12042368512800b 0x152400240098226 0x6e1d78a34800b 0x27450a803505ad)))) (q (q (q (w 0xadc1b68373012a 0x250c13684150c46 0x10c404d82270f1a 0x140988ab70f2a) (w 0xe3445880111286 0xe7c4b38130803f 0x250c00284f50952 0x7c33680111572)) (q (w 0xeb400889430036 0x20c3d0401f935a 0x2ae44a18131003a 0x120446580088057) (w 0x1bd43c381b10876 0x134201ac4f5156e 0x18ec21a819913ae 0x1adc3c386f30cd6))) (q (q (w 0x1f02004c4870012 0x6c444384d10906 0x1b0c37d878d0e82 0x18e431080090d3e) (w 0xd429386470c96 0x2ae400f802b013e 0x4416a89430262 0x22e43b64009800a)) (q (w 0x7e0b786d70e46 0x7c24088ff0429 0x192c2f886390c42 0x14a2015c6490c8e) (w 0x2f7a01ac52704b6 0x1d7201bc735075e 0x17c401b802b0602 0x250c02480350c92))))) (q (q (q (q (w 0x14225805111f2 0x240088c1903ee 0xc04137880c8057 0x1d9c3ac875d0e3a) (w 0x2bc0a3403b8e66 0x6c421d826f1402 0x1bbc369871f0902 0x1db433286b10d1a)) (q (w 0x18e440a801e8093 0x15a432486470be2 0x108c09482330092 0xda00fc03b07be) (w 0x1dda01bc0df0be2 0x1b84058872d125e 0x23e401d8037003e 0x7dc002844b00a2))) (q (q (w 0x128c00480111832 0x1144a1802b005e 0x112c60c805103ee 0x2600280110012) (w 0x7e5a9883f11f5 0x1600280090a95 0x1ada004c58d0229 0x1aba015c1130cf6)) (q (w 0x1ef40044037937a 0x86400a89ad0ace 0x302004c1d703b6 0x7440a4807d160e) (w 0xa7403a4015822a 0x1ef400a88a30436 0x16342cf8575135a 0x2400985670aa6)))) (q (q (q (w 0x5dc01b85a5049e 0x1eec18182450382 0x18e4462858304da 0x2428881aa8013) (w 0x311a004c639118a 0x1ccc28885170a92 0x2431c824f137a 0xee62388b6802b)) (q (w 0xea024c23d0cf5 0x14444a1853b0c72 0xe7c3ae4015802a 0x5401b89328077) (w 0x146050868c8097 0x1aca034c4430d7d 0x21cc354406b8a82 0x152414286aa80df))) (q (q (w 0x1ab41bb824c80eb 0x187431c807480fb 0x112435e848109a6 0x8a4215805d00be) (w 0x1afc01e803f00d2 0x1afa034c6b30d86 0x1a6034806b80d6 0x277a037c26b00dd)) (q (w 0x165431081570c0a 0x17402c85c50b8e 0x1aca03ac06907be 0x20e35f807f8a92) (w 0xa3c35f80150b85 0x20c35582550432 0x1b0c353805d00b6 0x12c2c9408b80d6))))))) (q (q (q (q (q (q (w 0xde01b861c8097 0x1d404ac24b1711 0x1af4355806b0d86 0xe3c35140758a8a) (w 0x25e105821f0a0e 0x10fc35b800d0d59 0x1af404b80750876 0x1a40a4853b0a8a)) (q (w 0x1afc359808b0d56 0x2e24355400d8106 0x220a034c24704be 0x180c43286b70886) (w 0x4fc21f84d10c3e 0x68c35686af0d7a 0x17402f823b0c56 0x1afc01e803f1792))) (q (q (w 0x263435b4075801a 0x277c23984750856 0x4fc02e805f099e 0xf401f8bc9098e) (w 0x26e0bd86bc8117 0x1ba04ec25f163d 0x189c2ae841100d2 0x1af4355808b043e)) (q (w 0x1afc006853f013a 0x1aac10f809480d3 0x1af404586270aba 0x1fc00686c302f6) (w 0x1afc03a86a300d2 0x9cc1eb89c480d3 0x2e22037c03f08e6 0x1d612a8219124e)))) (q (q (q (w 0x1d403fc07f0d55 0x4fc01b84ce812b 0x3402e805f0d7a 0x1bc03a86ab0a8e) (w 0x1a9c01e803f1792 0x13ca01bc00d00d2 0x4204eca250a3a 0x14fc0a4809d0a6e)) (q (w 0x1b1204ec49d07ae 0x274202409f8a6e 0x1adc1eb844310b2 0x22c30f8603117e) (w 0x1a9c01e803f1792 0x14fc35e800d00d2 0xde35f80370d86 0x1afc034c5450d65))) (q (q (w 0x28e29d86b2813b 0x52404e86bf0022 0x165430f84d08153 0x1672055c05d00be) (w 0xb744ef4097812e 0x141c2128377056e 0x15540a9820b0252 0x1af409f843f0156)) (q (w 0x1ab435f8443013a 0x16402f83d70152 0xdc084800d00ba 0x25e04b86b2813b) (w 0x187c30187e90d5d 0x4fc3568475099a 0x10ac224844b0d7a 0x42402e805f012e))))) (q (q (q (q (w 0x27411483d1006e 0xf401f800d1792 0x4fc23a84cc812f 0x280c361853f0d7a) (w 0x164c2ca86010c3e 0x2f2402e805f0aaa 0x26a054c03d007e 0x42404b80a90876)) (q (w 0xfc04e8229006e 0xde35f800d007a 0x1b0c35e84770129 0x86435585430a8e) (w 0xf401f800d1792 0x20c35540958d7e 0x7143548213012f 0x25601b80950d4e))) (q (q (w 0x1ac435982cb022d 0x275430f85b316b2 0xdc0e286a90d46 0x1efc29e86c48137) (w 0x186c04d87f30d56 0x1af409f8477099e 0x17402f86bf02f6 0xf401f800d1792)) (q (w 0x26e01b81c50d52 0x26e04d806b0d85 0x9ac4ef88cd0519 0x10fc03f805d00b6) (w 0x68c35686bd027e 0x26c35f823b1832 0xdc00681c50d52 0x9245c4407f812a)))) (q (q (q (w 0x25404586270aba 0x20c355807f0d4e 0x22e35f800d0d7a 0xfc5e4847700e9) (w 0x1aac03f86a7007a 0xe9a04dc00d0106 0x26c361818f0a82 0x110c09180470086)) (q (w 0xbf404586b701fa 0x2f240a486bd027e 0x13ac277803d007e 0x1aac03f86a7006e) (w 0x10e00686bf0106 0x1bc2e281091235 0x1b0c12a80751712 0x1aac35f80430a7e))) (q (q (w 0x25403f86a70106 0x345e48037037a 0x2822006c03f007a 0x266a01bc6b106f2) (w 0x257402e8059041e 0x10e01e803f001a 0x12040c182fb09a5 0x10d402e805f021e)) (q (w 0xf401f800d12ba 0x15541058506808f 0x344ae84350096 0x1adc229803d007e) (w 0x12e03486bd008e 0x13442398987027d 0x1af402e805f09a6 0x1aac12a8b8880df)))))) (q (q (q (q (q (w 0x1aa42fd820b0456 0x189c2ca855d0086 0x12c084806f0c3e 0xfc006895d086a) (w 0x11c35b8453007a 0x1aca023c0690d7a 0x2d2023c047071a 0xe2c35186af043a)) (q (w 0x16402d8377169a 0x12e2ea8581001a 0x1abc039837f10ad 0x1604356805b0d46) (w 0x12a4016406f808e 0x17402f853b0d8a 0x36429e83be805b 0x22a43d583230102))) (q (q (w 0xdc0ac895b0002 0x1aa4025806f0d5e 0x10d42ca85d50086 0xf401f800d12ba) (w 0x1ab403486bd03a2 0xde0a4804700c2 0x134425480a30d89 0x17c01b80438c3e)) (q (w 0x344ae843500ba 0x1a435e803d007e 0x17402f8042806f 0xfc006895d086a) (w 0x10e03486bd007a 0x89c0ab812b0d51 0x10d402e80590416 0x344ae80690d7a)))) (q (q (q (w 0xdc353803d007e 0x1aa44cc8156808f 0x1a8c134826f043e 0xcc43f980010a52) (w 0x44c4ef86b70c36 0x1b1435584f50952 0x11c359853b0a92 0x17402c80430b2a)) (q (w 0xfc006895d086a 0x1a9c03486bd007a 0xb44ae4037806e 0x10d4359803d007e) (w 0xf401f800d12ba 0xdc35880690d7a 0xb42a186c2805b 0x12a44d589de806f))) (q (q (w 0xfc4ae843509ea 0xdc355800d007a 0xb4361853f0d7a 0x1afc01686c3013e) (w 0xb605186be801b 0x66c09640378d8a 0x1aac06e86a28087 0x1ac3618549134e)) (q (w 0x1fd435381c90d52 0x1a9422686b30706 0x1b0c1cf86bf001a 0x170a023c6af00d6) (w 0x9bc10682890012 0x1ac36186bf00b6 0x21c2004c097006e 0x151401c88810086))))) (q (q (q (q (w 0x1acc1c78549071a 0x1aa411781c90272 0x1a9435f844d0012 0x173c2694009801a) (w 0x8a4240843900fa 0xe3c1c686570d5a 0x17401f805f007a 0x1fd4023806b0d86)) (q (w 0x1a9c0b086bd089a 0x1afc00686a50012 0x44c35e40098d66 0x19ec0898228806f) (w 0xe0c36286c30d7a 0x1a9429d85410a8a 0xfc004895d001a 0x10e35986bf007a))) (q (q (w 0x1aa4357807302c5 0x90411786a70d46 0x20c35580430472 0x1afc00686a500b6) (w 0x151401586bc8087 0xb436286b3071e 0x3435286a30482 0xfc004895d0d7e)) (q (w 0xae03586c3007a 0x21c2bc826f0b39 0xdec35f853b0d8a 0xb601580430d62) (w 0xd841148545006d 0x34352802d0d52 0xf401f800912ba 0x14ec362806b0d86)))) (q (q (q (w 0x1af2006c6af0d7e 0xe3435683170a8a 0x1afc29d86c5001a 0x244ae80430d62) (w 0x1acc015803d007e 0x3651887228013 0xae20382910fc5 0xea016caad0a25)) (q (w 0xb6016807b0f7a 0x11e2006c00d0e59 0xd7201bc35306f2 0x14ec347403b875e) (w 0x1a3a01fc943007b 0x1a62021c6990a8a 0x14425480478a8a 0xd742f8864906a6))) (q (q (w 0xcf427d8025075e 0x12e34d868f0052 0x12c350803d0d35 0x1a141c183608097) (w 0x1a7c01288d90d1e 0x152434740518016 0xe7c02880598d0e 0xf435084f50d16)) (q (w 0x12c346800b0d3e 0x1461c1868e8017 0x1a34005868302ce 0x224342400b8096) (w 0x87c10982690cfe 0x166c325888b0a52 0x10d420986110c1e 0x152434c86870952)))))))) (q (q (q (q (w 0x8c014868f0a8a 0x1a04025868d004e 0xfa025c03f0016 0x222a025c04b09ea) (w 0x12a421a84130fb2 0x13d401380230052 0x1a0434382190086 0x12c00589e90d06)) (q (w 0x230c343400b807e 0x1a7c30785430c96 0x9c08984a90fbe 0x1a8427a800b0d26) (w 0x1a3a005c043007a 0x1a6a01fc69f0a82 0x144400400b8016 0x1fea025c00b0d2a))) (q (q (w 0x54429481090946 0x16d42d988070c92 0x9427c826f03f2 0x6c410580270046) (w 0xc34c82350d0e 0x8e4340800b0d2a 0x14ec07840518096 0x1a1c34080510d42)) (q (w 0xc11a82390d32 0x2c34a8027004a 0x146288804b0416 0x18e402c89a30d15) (w 0x1a8427c85e90b62 0x82c0288683007a 0xf601f86850096 0x29f44a284770d2d)))) (q (q (q (w 0x10fc21182090946 0x1a7c0208981150a 0x9dc05288210d32 0x141434785450a82) (w 0x56434086830d0e 0x134113822b0d12 0x110c025803d00ca 0xf6005869507ae)) (q (w 0x13e41378b470b21 0x20ac34886851116 0x9409986831782 0xf434980270046) (w 0x1a141958682807f 0x1a5401281c913e6 0x18c16d40418016 0x19fc1bf82a9043e))) (q (w 0x112c00086890d16 0x104340843b007e 0x1a6434f86870902 0x15042a483830d42) (w 0x8c014853b0a8a 0x1a4c0058695004e 0x1ec68f007a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9187559536327413792921),(1,1121528813870424245),(2,76776087826070364308807848),(3,1121526615115612389),(4,17),(5,843783),(6,41875306751845508585649698167516184630),(7,9187546031027096690869),(8,9372067517708432384168),(10,229264885522485),(12,1080956278069444661),(13,628949711139082009940329488479),(14,139654083829872),(15,4868342863569469563523605044379740),(16,968380584794800279),(21,8560320698774137135268),(22,940910600596104818265787605045),(23,1121528264315101295),(24,7896107239004271452229),(26,115460311844451826409586798),(27,12618104419007823683591),(28,13423018121),(29,103367843581518106952515606),(30,16711868423),(33,16711024647),(34,76775644946560218767229040),(35,136904298070023),(36,1121522215793729705),(39,4686036009553008189505),(42,77078245430942384246014124),(43,6937153597319948840089528862171218),(44,16710631431),(48,13423149193),(51,1121523314969731241),(54,792351145461640688916195229756),(59,873797844385079445),(60,6004187523420365618274496959791140),(70,873798943896707223),(71,70126220906306276246757529),(72,841875397453310374490657144852),(73,128658162294893),(76,9371810780640545595444),(80,210015244632151),(82,8560329705424709935299),(92,940937197738859059356541583445),(94,5111761500255782558092517396422708),(95,1753171),(97,1121499673590669460),(99,7261870195087868099257893942386729),(100,9187491976835109216406),(107,1121522214719791267),(114,1121514518876848308),(117,309520677302469802734945640518),(118,314470925933334361282909216793),(121,8486524692189158899862),(122,4612100380382988746772),(124,1121526065091354820),(125,76169706198141216529842232),(127,11544125607),(130,72544035498905756379578495),(131,8560320698774137094181),(134,8707908164913420738729),(140,309519165702405862788157579305),(146,4685936913318305931326),(147,616563963442741677045356707976),(151,4685896368825018261526),(152,76171182108830290097987648),(154,102762421323924269645242393),(155,864791196094103609),(157,38388006990269789034479681),(158,41376927459831071223580176637524082856),(160,4686036009554081931329),(161,819750800968704162),(165,21104029962086610243610200223252529156),(167,567621563980157533320260621684831863586884),(175,6896635830716278847919038430617682),(176,1121528813870031017),(179,1121522215793631401),(184,314470925933212747048526692390),(189,2040049),(191,115461049885357061880930398),(197,1080969476370210990),(198,5050914272654343882935243027849352),(200,1067454278904684692),(202,131949784858717),(204,314474553079782138634903617581),(209,1121528813870055605),(217,41708260784243249805131881916041846876),(218,315820422585928471962648985248386061222024),(219,16712081501),(220,945858734049574472872344076382),(221,4868308193992711640773892977918007),(228,1121523315305275561),(229,7261394823392441142172082740789252),(231,623997044287566762970734461055),(233,864790095777169465),(234,70126220951342271379693736),(236,115159445628780546751914006),(249,11363757346092111798297),(250,8438017250203577189429330403844146),(254,4685981958110806974537),(274,1785062519713513823463338049437704),(280,70619943367099216257932247925443076121),(281,864791195288797241),(283,70126147164347284642406553),(306,762629099354133433325755711513),(316,8560329699926816112809),(317,4624884623683375934812132890968136),(324,96718677547956825762471968),(329,76776087785532471916036120),(332,75264192600710592270360744),(334,208915598581825),(338,102763306749625409194270793),(345,126457461932231),(346,2576175540341064424466460612829222),(361,187475121897525),(363,1121500773102297254),(386,13624737989),(389,4685981958110874099785),(395,4685981958110806876185),(424,6896583826352857292600909240991797),(432,1121522215793647785),(469,572017631721873430),(475,1071983720276500646),(481,2231322579063163345058536771600422),(506,70428378623756191166537896),(531,616564265785084220624243851426),(547,1035945570563047519),(565,1071986469458493610),(591,76473081517812830998700185),(598,115758705980227949366239273),(612,37783101322573159686963280),(655,1044961021054591139),(663,14093884489946221781047),(678,1535792350696718391),(684,314474553079642506154123493401),(686,3547457),(694,1073790980),(696,29688424751120),(700,572005537026654230),(701,215427259018350419494434127897),(706,18143552602118),(714,3449129),(717,3547433),(722,3416373),(723,3449141),(729,3449143),(747,3481929),(753,3416405),(754,3449173),(758,38386789365533939371253785),(760,3449175),(780,84),(784,3481969),(788,93095774639526633083830374),(790,1531274456747122756),(791,616563963479675699238689300544),(796,3416445),(806,14130620340011451170884),(817,1753174),(822,1884262),(825,229256563753025),(829,1121522215793655977),(946,37782916629923850497703956),(954,1121523315305283753),(988,8523409194030192017609),(989,1711436585125814325),(991,210015244632119),(998,38388006850642804872822837),(999,37783101295547713229389892),(1010,14430134434),(1014,563000534714720292),(1015,1121496924677259414),(1017,3383679),(1018,1121523865061073065),(1019,1040457421158785193),(1023,1076489519061647518),(1024,1121523316177961144),(1026,1121527164602982598),(1028,208915598639169),(1030,210015244443710),(1032,1121515067961417897),(1040,574474002033440942382594539718),(1043,255922915840005653940270428147788284575817),(1044,37782326334113491792052260),(1045,1121523865061089461),(1046,103366367679854926216224793),(1051,3383639),(1060,7768737351596159853078724267909202),(1065,9187491964736656031880),(1066,1080989268317634665),(1068,1044962122512498852),(1069,136903760986184),(1075,102762089264516544363667481),(1076,12544200349122673680409),(1077,108205022599515166275854434),(1081,1121499673590669476),(1082,6896328775943756378828550348783620),(1089,70126220964836027831566500),(1090,563009332955488276),(1093,732894659248564768110910160904),(1096,3449191),(1101,93090424309049696622772249),(1104,208915598581820),(1118,1711436585461702748),(1121,1720444884563640385),(1123,9187550532427633672358),(1129,1126024165750923445),(1130,76171182108830290634858568),(1134,309519165702405864438230564937),(1140,14056711752231344865328),(1147,139653413519479),(1148,139652339515511),(1152,9261310487121687404713),(1157,8671010170416655884454),(1160,105565331120191),(1161,14094348405793723768926),(1169,14094132211017686171672),(1172,1540300897455366166),(1178,248),(1180,1474612),(1181,1144039664039944292),(1184,792354167776189725485709049909),(1185,2080894),(1200,1076486766054400162),(1203,4686036009554216190017),(1210,69520023853916902279889046),(1214,8855473088856519991360),(1218,139650863120447),(1224,8855473082259450224692),(1225,224),(1226,11806488226453558566953),(1231,628949711471168441462466019512),(1233,1711436583582310453),(1235,1121523315238051993),(1238,1966192),(1239,828762948696006679),(1240,111225787599531549472956457),(1254,9187519006130461647001),(1258,13020602547),(1260,12618104419557713788935),(1268,2040001),(1269,2064508),(1280,208915598770261),(1282,69520023853918551547347096),(1285,89464679944441726964629529),(1287,1121523865665069209),(1293,6678523088336269287572),(1295,11363577188362450542617),(1301,1031425481885638808),(1311,12215287859),(1312,4686036009554216321089),(1315,9187491980683735875782),(1317,76776087785532471916265524),(1319,1715936335791538231),(1320,37783101282031965806698569),(1323,968380583385489559),(1339,9372026958920352137279),(1346,13020618931),(1350,1022418282630906004),(1358,8855473093253559672903),(1360,9187509976388265722025),(1365,139653413257335),(1369,963883583378350277),(1380,105565196886077),(1397,106663500767381),(1402,1711473423597674588),(1403,14093884494345543671873),(1412,8486367065098930667583),(1415,8633941017688607113279),(1416,115461271264321231934898270),(1419,1026930676404617305),(1420,900803494331211861),(1421,963880281621340245),(1426,114856586804406360558354524),(1438,76171182108830291574382678),(1445,846820508518507072122249740361),(1448,9372026978706796634212),(1449,14020606485287039639644),(1453,767595368392479713289621651568),(1454,762629099280648200405175910436),(1458,83568857112649),(1469,1121515067961319577),(1470,2576175530365655471155003118370820),(1481,574473698252265855907775398024),(1485,9187541524128665608361),(1486,136902687924377),(1492,15532572889063621042201),(1498,1080990367829262441),(1499,1121515067961434281),(1502,1121514518205505689),(1511,1121522215793533081),(1513,76776087785532471916281910),(1514,115461271264321231934898238),(1515,72544035706055943324147736),(1540,102766074049470690405032004),(1541,4868342865986804806501641170337845),(1543,1121522216397512857),(1555,4612100385330925314068),(1558,1126026914529992867)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1866953 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x302444581b70d31 0x174c2ed85e30b36 0x8c014843d05b6 0x1a341bc82d5004e) (w 0xfe34582a9007a 0x174427b8837006d 0x10e429d82db0d42 0x5843fa86990726)) (q (w 0x1a0c01f8681089a 0xa4154822500e6 0x2c34a8023004a 0x1a2c1bc833905aa) (w 0xfe053803d0d1a 0x276408484dd1135 0xa8c2d2883710b2 0x2cc112857f0afa))) (q (q (w 0x1a54011802500e6 0x1a82020c3390016 0x276434784f70a76 0x1a6434082310be6) (w 0x1043418003031a 0xa0c01f86930886 0xde419c800b0d2a 0xe401e868d0d16)) (q (w 0x200201fc2d5014e 0x1a0c11a85490726 0x2c34a84430082 0x29c345803d0d1a) (w 0x13640a786848083 0x174441b89d9105a 0x1a6421c82db0ba6 0x1a0c11a85470097)))) (q (q (q (w 0x1a4c154822500e6 0xa401f86870082 0xce416a8023004a 0xf4346868b06f2) (w 0xa40d1804a807f 0xce400586950046 0x82c01e868d06f2 0x10634582a9007e)) (q (w 0x1a1422681390369 0x87410886870d02 0x1a4c02086830436 0xe401e800b0d2a) (w 0xfc10582d5014e 0x1a040c686828083 0x1524343821f0436 0x110c40083930a8a))) (q (q (w 0xe401f820b0082 0xf40058695014e 0x154250403f85aa 0xc440c8802b0a96) (w 0x127c27580bb060a 0x6343fb810d023e 0x273400183d7046e 0xe11d88010886)) (q (w 0xfc33f89cd0d1d 0x1a02020c00b0d2a 0x1a7c34288f9056a 0x150450786a1179e) (w 0x9c347853b071e 0xf402086830886 0x2c34a803f0cfe 0x11a013c0590086))))) (q (q (q (q (w 0x17cc2eb82db0872 0x14ec35084f7006e 0x9c34982a90d1e 0x8c014868b06f2) (w 0x1a4a011c03d0d1a 0x443dd86990902 0x72434f86830a8a 0x14ec1c685411056)) (q (w 0x8c344844b0d1e 0x2e31b800b0d2a 0x1a3401283af025d 0x164088004804f) (w 0x1a8401386830a8a 0xf429d838d0a82 0x2c34280230d12 0xea005c0590d1e))) (q (q (w 0x94014868b0672 0x1a8427b800b106e 0x1a3c01e868d0a76 0xb1c1c4808e8017) (w 0x9e43dc4023889e 0x1a6a012c2c7089e 0x242b6800b8016 0xa648587fe804f)) (q (w 0x1bac398814b0e35 0x2c38187550cc2 0x52c38f40378012 0x1c1c37787350eee) (w 0xee004800b0cca 0xf6005800916f9 0x15c201fc0090395 0x242c240418012)))) (q (q (q (w 0x2443a40438016 0xc5c37540098016 0x1bbc37a86f90d8e 0x1bac09286ec8017) (w 0x1574071828c808f 0x6e4042864f018a 0xde410981b10af2 0x1d7c39d8b090dea)) (q (w 0x1843b784470e9e 0x16cc44880c68097 0x84c1d7852f0c92 0x14a2023c0470952) (w 0x4ac1098171095a 0x11e25480470dde 0x4ac15c83790785 0x1ba43988733075e))) (q (q (w 0x11a026c0bf0e6a 0x12c254804d04de 0x15e2023c9ad176a 0x1efa025c26f010e) (w 0x5e4004404d8c92 0x17942ca815502ae 0x1340958033042e 0x13652887868067)) (q (w 0x25d2028c0930a25 0x2402010ca850042 0x258202ac22f089a 0x16607f846b0836) (w 0x6340c588731725 0x8e40b28169032e 0x128202dc11f08aa 0x101c0c982ad001e)))))) (q (q (q (q (q (w 0x2a340f589d51736 0xe405d80031436 0x8e408f816700b6 0x49a001c45501ae) (w 0x234102400f985a 0x124008405b845a 0x10449440498a8e 0x1762a089ea8083)) (q (w 0x6202fc4430279 0x250c22a844311ee 0x19c02a800e80c7 0x264d88008801f) (w 0x192432585e50c42 0x2c442a3817e80ab 0xdb4159805880cb 0x14440e7405985ae))) (q (q (w 0x5c009834e80cf 0x1794013c0270027 0x287c14940698c7a 0x1ae5db8bbd17a6) (w 0x6fc137820d03e9 0x1d60e7894280df 0x86c00b857b0cc9 0x1d9200bc1c1007a)) (q (w 0x1ce40e48481026e 0x14ec4a185110262 0x250c03980171326 0x26b40e089930a76) (w 0x4dc0218288807b 0x2f5c36681c904da 0x264c29d8943007a 0x1d45bd80150b86)))) (q (q (q (w 0xe3400289e91592 0xf628889930a76 0x1c1c24084f70281 0xf438587110e02) (w 0xe34002894313d2 0xf628889930a76 0x28fc37f827903e9 0x724163826d026e)) (q (w 0x292c38089a708b2 0x250c4508639017a 0x14ec1c680051592 0x10e4c9803d0a22) (w 0x7241d682651245 0x14ec4a180250046 0x169c03581c1071a 0x228431b87f30c7a))) (q (q (w 0x14ec1c680051592 0x10c4c9803d0a22 0xa6448889408047 0x13e427a86290896) (w 0x157402180230032 0x228431e86410b4e 0xe3400289431592 0x264c01e85110a76)) (q (w 0x264c2a289930a92 0x1cd42f687188047 0x18f45d4871e807b 0x1cc01e89a3184e) (w 0x9bc3e6403d873e 0xf436986cd0d96 0x1bfc1bd804a807b 0xf438087070d92))))) (q (q (q (q (w 0xeb40128990807b 0x18dc3f9852b0a52 0x1bfc04c84f915ea 0x1b6412a8a1e8087) (w 0x12a4012873b0e4a 0x169c2958529075a 0x9631b87f30c7a 0x1c64365825504c9)) (q (w 0x92025c4dd09f2 0x18f42d3804b130a 0xf44d6839f0086 0x14440248bb7000a) (w 0x15140088b9d1286 0x264c29d838d0046 0x1514002839f15ea 0xe3429d80230092))) (q (q (w 0xaa002c5111326 0x110c1db880502b6 0xf5c02f401187ae 0x5c40686d28047) (w 0x5407d864704da 0x14ec4a185111592 0x10200bc0051326 0x9636986cf16ca)) (q (w 0x21a41a5837f0e91 0x17942f8802500e6 0xe7c19d89a30c7a 0x1c1c27b804e804b) (w 0x74c00b80418e02 0xe7c4c9853b1286 0x14ec0208942802f 0x1cea020c39f1326)))) (q (q (q (w 0x1cc43668735062e 0x26b402080250c5e 0x14ec4a180170a8a 0x152450781ed000a) (w 0x41c41440179326 0x1b6412a83d7014a 0xdfc44240258d9a 0x1cc07a404188ee)) (q (w 0x250c26e84f5004a 0xe0c507839f000a 0x144429d899f0416 0x964c985450a92) (w 0x1cc439f80410e79 0x10403489a28083 0x1061cf833b00e6 0xd844a180250031))) (q (q (w 0x264c2a2853b0706 0x2b2413688e88033 0x1c0438881b115ea 0xd8410580190dca) (w 0x5c1c18545133e 0x14ec4a185110a92 0x230a00bc39f1326 0x1c344c884f500aa)) (q (w 0x1b9438086c90e22 0x14ec4a1865b0e06 0x152422a84430856 0x5c22889930002) (w 0x26543634019800a 0x264c29d894303e6 0x157431e85a708aa 0xd2a012c9a30c82))))))) (q (q (q (q (q (q (w 0x1b743a9807306fe 0x268c31e85e5004a 0x11441cf833b000a 0x40e9801901f6) (w 0x144c985110a92 0x6600b845508a2 0x1b3c36c8b650615 0x7f439d40258da6)) (q (w 0x18a021c7310e6a 0x14ec00b801908a2 0x7f438640499326 0x12438187070e22) (w 0x5c22184510032 0x144c9853b1286 0x1c0c185870c802f 0xdc04288528033))) (q (q (w 0x3b418583ab004a 0x250c00c866d0952 0xe7c28889930a76 0x664d6800500c2) (w 0x14ec4a185490075 0x961cf85111326 0x641bc8549006d 0x14442218455004a)) (q (w 0x144c9853b1286 0xda024c017073e 0xf4120803b06f2 0x250c1bb85070a92) (w 0x1428889930a76 0x6201bc017073e 0xdc00b80050046 0x303c01e40198092)))) (q (q (q (w 0x264c29d89430a92 0x8c00c80248047 0x250a00cc17b002e 0x400b853b020a) (w 0x1400c89930a8a 0x152412188008047 0x151400080170046 0x1400c89930706)) (q (w 0x9645e8b248047 0x9bc04c81bf16b9 0x169c09b84f90a52 0xde31b87f30c7a) (w 0xdc37f80410d95 0x32201bc39f004a 0x42401b802914ae 0x4401584a3083e))) (q (q (w 0x250c1eb80a51042 0x35c22a800101ca 0x15244d6867b000a 0x151429d80170046) (w 0x464c980190706 0x1fb431c81f50dfd 0x2bd451f89850212 0x250c1ec8007080a)) (q (w 0x1154072839f0a76 0x40118549026e 0x644c983830a8a 0x1e0088017000a) (w 0x10415b80eb0d9d 0x2c245878099148e 0x1fcc0328bd5075a 0x2aac00380250c6e))))) (q (q (q (q (w 0x42a489ad0022 0x5c00c80e50a8a 0x264c29d8943073e 0xdfc0064007800a) (w 0xd44037871b0d96 0x18e41c180e50bca 0xcec1cf803d0c7a 0x264c29d8943005a)) (q (w 0x364d680050a22 0x191c3ba801b1225 0x250c03a80150482 0x41c785110a76) (w 0x264c0038939001a 0x15244c98545000a 0x19c4a1400d9326 0x151400080070a76))) (q (q (w 0x132008c0051326 0x2cf41cf83790616 0x400881c911aa 0x250c1c78545135a) (w 0x1428889930a76 0x242008c00d000e 0xe7c039837f05a6 0x2f5c46a8a4b0676)) (q (w 0x14ec4a18511001e 0xe400680071326 0x219a006c0050022 0x237431e86d70bca) (w 0x3e2888c0b005a 0xcec38588dd0e21 0x15240074015873e 0x1c0028993002a)))) (q (q (q (w 0xe7c19d800d0022 0x1b1c08c89ac801f 0x3c58b837f0d92 0x340088007000a) (w 0x152413d400f873e 0x3c3a9874d0902 0x1400688551326 0x1e4c98545000e)) (q (w 0x11cc39a81bb0e3d 0x2acc4c280f9101a 0x128c463814300a6 0xcec1cf8849006a) (w 0x14440bd80031286 0x23e400380050a3e 0x1c62006c9930a76 0x1c6c36586e70ab2))) (q (q (w 0x12a42ae806c801f 0xa7412589670c82 0x140bd80031286 0x2aac1cf8511000e) (w 0x2d6a008c9930a76 0xe7c00886730b62 0x5ec00380031556 0x14444c9853b000a)) (q (w 0x197c4be80328023 0x1b3439887190e76 0x14ec4a180110dd2 0x140bd80031326) (w 0x1cc2008c511000e 0x2e200ac6cd06fe 0x5e00385e30c72 0x191c03c84f515ed)))))) (q (q (q (q (q (w 0x264c29d89430b26 0x5ec0018a050212 0x1c1138511000a 0x6431c829c8033) (w 0xeb402c873c8033 0x14a429381b304d2 0x1f9402a83fd11a6 0x10c27a83830a0e)) (q (w 0x1cc439d865f12fa 0x250c00c86e90d9a 0x2ed451589930a76 0x5ec0018a050242) (w 0x1c1138511000a 0x660bd89ad073e 0x17bc29589af1251 0xe7c00b83af1092))) (q (q (w 0x7144c9853b1286 0x89c40083770886 0x282c3774023800e 0x9639a885b0da6) (w 0x14ec4a184f70045 0x943b940239326 0x2fc00b85930046 0x220c4cf83770212)) (q (w 0x14ec00c84431002 0x140bd80031326 0x1c11381c50a22 0x23dc09d876e8033) (w 0x26b40008043073e 0x1c00c89cd02f6 0x264c29d8943000a 0x23dc1cf8043009e)))) (q (q (q (w 0x644e689ad0002 0x5ec4c9853b1286 0x1c7a00cc005000e 0x11c38d872503fa) (w 0xe3c11d89ad0002 0x250c5da8aab0022 0x5ec00189930a76 0x462888007000a)) (q (w 0x147c21382330019 0x110c288817b0006 0x1c00889cd1636 0x364c98019000a) (w 0x280400a847302bd 0x7d42f18639053a 0xe7c4c2800f0386 0x341c187e50676))) (q (q (w 0x2734119853b1286 0x109c01581091326 0x14440bd80030a3e 0x1400c80110886) (w 0x764404400d800e 0x14ac1d6836f010a 0x13cc0ca833b1092 0x250c1c181d50fca)) (q (w 0x14ec00e84430a3e 0x143a9837f0e52 0x264c00389cd0dba 0x1cfc53b804502f6) (w 0x6400889cd001a 0x264c29d85110006 0x360bd8007000a 0x5ec4a183af003d))))) (q (q (q (q (w 0xe7c4c9853b11f2 0x345a9400f8cc6 0x2352006c39f02f6 0x562888bd7026a) (w 0x17941cf833b004d 0x3600680198c7a 0x1fcc31680a10061 0x7631e86370bca)) (q (w 0x1dcc154864d0141 0x7450084810ea6 0x2200ec39f017e 0x1dbc3a486d30952) (w 0x152400640098ee6 0x5c02b400d9326 0x2c6432486470be2 0xbc00283af0142))) (q (q (w 0x14ec4a1817b07b2 0x341eb833b1326 0x264c2a48010803f 0x30a011c00d07ae) (w 0x8c11380f315d6 0xf5c27780071542 0x9600683db07ba 0x2ed401080090015)) (q (w 0x261cf833b0026 0x22001c5490005 0x18fc3108023044e 0x179401282471142) (w 0xf6c1ee853b1286 0xc00f800d07ae 0x264c002800702f6 0x91c01240098a22)))) (q (q (q (w 0x26004863d1142 0x794038854d0121 0x2f4c27788a1048e 0xcec003800d079a) (w 0x144446a8bd706fe 0x250c0bd8009000a 0x2e4c9853b1556 0x293a00fc1af0331)) (q (w 0x2f4c19d800d079a 0x2aac0bd80090a22 0x2d4a010c9930a76 0x1c010800b046a) (w 0x2e1cf800902f6 0x1fbc27a8b5110d5 0x7944138aeb0f0e 0x14412383e707ca))) (q (q (w 0x3427783cd1142 0x5ec002851111aa 0xcec4c9853b1286 0x182c0038227073e) (w 0x13d401f4021802e 0x27a43c38739003e 0x4c00a82a50f16 0xf34010863d0bca)) (q (w 0x182c1cf833b001a 0x2f5c1bf800b002e 0x24002851111aa 0x264c29d894302f6) (w 0xd5c5288a9c8027 0x23dc00d8b3d1696 0x10ac42a87f50706 0x2c00b85ef0026)))))))) (q (q (q (w 0x23541bf833b073e 0x264c29d894317ae 0x5ec00380050a22 0x64500400b8012) (w 0x3400583df0126 0x290439c40098012 0x2400085491276 0x250c0bd802f000a)) (q (w 0x2e04989930a76 0xb643f980a10e91 0x7426487cf0c6e 0x14ec4a1839f1402) (w 0x44d6800d079a 0x141c215800502f6 0x241c780070476 0xbc049800b1326))) (q (q (w 0x264c29d894302f6 0xc1fa80108017 0x5ec002851107ae 0x8ec2838549001a) (w 0x264c004838f000e 0x3c0ae805a8007 0xf7c03b845b151a 0xc00583e707ca)) (q (w 0x152411d80010a0e 0x342778009071e 0x144c9800702f6 0x24d44c9805d0c32) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h13 h17 h23 h29 h33 h39 h45 h48 h58 h60 h106 h122 h123 h128
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u17 := negOk (f:=f) (i:=17) (fun eq => h17 ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u77 := (R u13 Z580 13)
  have u14 := (R u45 (R u29 (R u13 Z590 13) 29) 45)
  have u15 := (R u45 (R u29 (R u13 Z596 13) 29) 45)
  have u9 := (R u45 (R u29 (R u13 Z599 13) 29) 45)
  have u93 := (R u29 Z1428 29)
  have u109 := (R u45 Z2276 45)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u45 (R u29 Z3124 29) 45) 57)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1866953 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R Z1370 u123 123),Z2586,Z3776⟩,⟨(R Z472 u106 106),(R Z1584 u93 93),Z2764,Z3945⟩,⟨(R u65 Z832 65),(R u6 Z1923 6),(R u128 Z3095 128),Z4050⟩,⟨(R u70 Z1086 70),Z2254,Z3434,(R Z4143 u48 48)⟩⟩,⟨⟨Z88,Z1402,(R Z2641 u123 123),Z3829⟩,⟨Z522,Z1687,Z2803,Z3977⟩,⟨Z889,(R u71 Z2000 71),(R Z3209 u122 122),(R Z4069 u48 48)⟩,⟨(R u71 Z1152 71),(R u45 Z2337 45),Z3546,Z4163⟩⟩,⟨⟨(R (R u6 (R Z264 u5 5) 6) u14 14),Z1421,Z2674,Z3879⟩,⟨Z576,Z1775,Z2850,(R Z4010 u60 60)⟩,⟨Z942,(R u121 Z2106 121),(R u128 Z3302 128),(R Z4099 u60 60)⟩,⟨(R u57 (R u29 Z1223 29) 57),(R u128 Z2464 128),Z3614,(R u57 (R u29 Z1223 29) 57)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z1528 u93 93),(R Z2722 u61 61),Z3915⟩,⟨(R Z735 u77 77),Z1826,(R u57 Z2927 57),Z4030⟩,⟨Z998,Z2201,Z3372,(R Z4118 u106 106)⟩,⟨Z1309,(R u121 Z2528 121),Z3707,Z1309⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1374 u123 123),(R Z2592 u122 122),Z3784⟩,⟨(R (R Z495 u9 9) u15 15),(R Z1610 u64 64),Z2768,Z3955⟩,⟨Z845,(R u70 Z1941 70),(R u121 Z3132 121),(R Z4055 u48 48)⟩,⟨(R u70 Z1095 70),Z2258,Z3489,Z4148⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1407,(R Z2646 u123 123),Z3833⟩,⟨Z528,Z1707,Z2811,Z3985⟩,⟨Z898,Z2023,(R (R Z3233 u61 61) u64 64),Z4073⟩,⟨Z1158,(R (R Z2378 u106 106) u109 109),Z3568,Z1158⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u29 Z1482 29),Z2678,Z3883⟩,⟨(R u70 Z670 70),Z1784,(R Z2880 u64 64),Z4016⟩,⟨Z951,(R Z2138 u58 58),(R u128 Z3309 128),Z4103⟩,⟨(R u121 Z1252 121),(R u128 Z2481 128),Z3619,(R u121 Z1252 121)⟩⟩,⟨⟨(R u65 Z396 65),Z1534,Z2748,(R Z3924 u48 48)⟩,⟨Z769,Z1846,(R u121 Z2940 121),Z4035⟩,⟨Z1003,Z2211,Z3380,(R Z4122 u106 106)⟩,⟨(R Z1320 u122 122),Z2541,Z3713,(R Z1320 u122 122)⟩⟩⟩,⟨⟨⟨Z35,Z1378,Z2618,Z3792⟩,⟨Z506,(R u65 Z1670 65),Z2784,(R Z3964 u48 48)⟩,⟨Z863,(R u70 Z1950 70),Z3158,Z4059⟩,⟨(R u70 Z1102 70),Z2269,Z3508,Z4153⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1411,Z2651,Z3861⟩,⟨Z540,(R Z1741 u106 106),Z2838,Z3995⟩,⟨Z926,Z2059,(R u128 Z3245 128),Z4090⟩,⟨Z1181,Z2413,Z3574,Z1181⟩⟩,⟨⟨(R u71 Z312 71),(R u29 Z1490 29),Z2684,Z3896⟩,⟨(R u70 Z679 70),Z1795,(R Z2884 u64 64),(R Z4021 u106 106)⟩,⟨Z972,(R Z2143 u58 58),Z3320,Z4108⟩,⟨Z1269,(R u57 Z2493 57),Z3652,Z1269⟩⟩,⟨⟨Z421,(R u29 Z1547 29),Z2752,Z3931⟩,⟨Z784,Z1851,(R u121 Z2944 121),(R Z4040 u48 48)⟩,⟨Z1043,(R Z2220 u123 123),Z3386,Z4127⟩,⟨Z1343,(R Z2566 u58 58),Z3719,Z1343⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1386,Z2626,Z3823⟩,⟨Z513,(R u65 Z1679 65),Z2791,Z3971⟩,⟨Z875,(R u71 Z1993 71),(R (R Z3182 u61 61) u64 64),Z4064⟩,⟨(R u71 Z1144 71),(R u45 (R u13 Z2291 13) 45),Z3514,Z4158⟩⟩,⟨⟨Z189,Z1416,Z2659,Z3874⟩,⟨Z562,Z1754,Z2845,Z4003⟩,⟨Z933,(R u57 Z2067 57),(R u128 Z3295 128),Z4095⟩,⟨Z1213,(R Z2429 u109 109),Z3579,Z1213⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1499,Z2693,Z3905⟩,⟨(R u71 Z721 71),Z1810,(R u57 Z2920 57),Z4026⟩,⟨Z977,Z2193,Z3335,(R Z4113 u106 106)⟩,⟨(R Z1293 u58 58),(R u121 Z2519 121),Z3658,(R Z1293 u58 58)⟩⟩,⟨⟨Z453,Z1579,Z2757,Z3937⟩,⟨(R u65 Z821 65),(R (R Z1900 u69 69) u109 109),(R u57 Z3012 57),Z4044⟩,⟨(R u6 Z1069 6),Z2225,Z3425,Z4131⟩,⟨Z1347,Z2571,Z3756,Z1347⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1371 u123 123),(R Z2588 u122 122),Z3778⟩,⟨(R Z473 u106 106),Z1587,Z2765,Z3947⟩,⟨(R u65 Z834 65),(R u6 Z1925 6),(R u128 Z3096 128),Z4051⟩,⟨(R u70 Z1089 70),Z2255,Z3439,(R Z4145 u48 48)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1403,(R Z2642 u123 123),Z3830⟩,⟨Z525,Z1693,Z2806,Z3979⟩,⟨Z892,(R u71 Z2002 71),Z3211,Z4070⟩,⟨(R u71 Z1153 71),Z2346,Z3563,Z4164⟩⟩,⟨⟨(R u70 Z277 70),Z1422,Z2675,Z3880⟩,⟨Z577,Z1777,Z2856,Z4011⟩,⟨Z945,(R (R Z2112 u106 106) u109 109),(R u128 Z3303 128),Z4100⟩,⟨(R u57 (R u29 Z1229 29) 57),(R u128 Z2469 128),Z3615,(R u57 (R u29 Z1229 29) 57)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z1529 u93 93),Z2728,(R Z3917 u106 106)⟩,⟨Z739,Z1827,(R u57 Z2928 57),Z4031⟩,⟨Z1000,Z2205,Z3373,(R Z4119 u106 106)⟩,⟨(R Z1317 u122 122),(R u121 Z2529 121),Z3708,(R Z1317 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1375,Z2594,Z3786⟩,⟨(R (R Z496 u9 9) u15 15),(R Z1611 u64 64),Z2770,(R Z3957 u106 106)⟩,⟨Z856,(R u70 Z1944 70),(R u121 Z3136 121),Z4056⟩,⟨(R u70 Z1097 70),Z2259,Z3491,Z4149⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1408,Z2647,Z3837⟩,⟨Z529,Z1722,Z2817,Z3989⟩,⟨Z907,(R (R Z2033 u39 39) u48 48),(R (R Z3234 u61 61) u64 64),(R Z4074 u60 60)⟩,⟨Z1174,(R (R Z2380 u106 106) u109 109),Z3569,Z1174⟩⟩,⟨⟨(R (R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23) u39 39),(R u29 Z1485 29),Z2681,Z3884⟩,⟨(R u70 Z673 70),Z1786,(R Z2881 u64 64),Z4017⟩,⟨Z952,(R Z2140 u58 58),(R u128 Z3314 128),(R Z4105 u48 48)⟩,⟨(R u121 Z1257 121),Z2483,Z3620,(R u121 Z1257 121)⟩⟩,⟨⟨(R u65 Z403 65),(R u29 Z1535 29),Z2749,Z3925⟩,⟨Z772,Z1848,(R u121 Z2941 121),Z4036⟩,⟨Z1004,Z2214,Z3382,(R Z4124 u48 48)⟩,⟨(R Z1321 u122 122),(R Z2562 u58 58),Z3715,(R Z1321 u122 122)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1380,Z2619,Z3801⟩,⟨Z507,(R u65 Z1673 65),Z2785,Z3965⟩,⟨(R Z866 u17 17),(R u70 Z1951 70),(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z4060 u60 60)⟩,⟨(R u70 Z1103 70),(R Z2271 u106 106),Z3509,Z4154⟩⟩,⟨⟨Z161,Z1413,Z2653,Z3866⟩,⟨Z551,(R Z1743 u106 106),Z2839,(R Z3999 u48 48)⟩,⟨Z928,Z2060,(R u128 Z3246 128),(R Z4091 u106 106)⟩,⟨(R Z1184 u23 23),Z2415,Z3575,(R Z1184 u23 23)⟩⟩,⟨⟨(R u71 Z313 71),Z1492,Z2687,Z3897⟩,⟨(R Z682 u77 77),Z1798,(R Z2885 u64 64),Z4022⟩,⟨Z974,Z2170,Z3321,Z4109⟩,⟨Z1274,(R u57 Z2499 57),Z3653,Z1274⟩⟩,⟨⟨Z437,Z1565,Z2753,(R Z3933 u60 60)⟩,⟨Z789,Z1852,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4041⟩,⟨(R (R Z1051 u69 69) u93 93),(R Z2221 u123 123),Z3388,Z4128⟩,⟨Z1344,(R Z2567 u58 58),Z3721,Z1344⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1387,Z2627,Z3826⟩,⟨Z516,(R u65 Z1681 65),Z2792,(R Z3973 u60 60)⟩,⟨Z878,(R u71 Z1994 71),(R (R Z3184 u58 58) u64 64),Z4065⟩,⟨(R u71 Z1146 71),Z2329,Z3515,Z4160⟩⟩,⟨⟨Z190,Z1417,Z2660,Z3875⟩,⟨Z568,(R (R Z1768 u33 33) u39 39),Z2846,Z4005⟩,⟨Z935,(R u57 (R u45 Z2070 45) 57),(R u128 Z3296 128),Z4096⟩,⟨Z1215,(R Z2430 u109 109),Z3589,Z1215⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1518,Z2696,Z3907⟩,⟨(R u71 Z729 71),Z1823,(R u57 Z2921 57),Z4027⟩,⟨Z979,Z2194,Z3337,(R (R Z4115 u48 48) u106 106)⟩,⟨(R Z1294 u58 58),(R u121 Z2522 121),Z3660,(R Z1294 u58 58)⟩⟩,⟨⟨Z459,(R Z1581 u93 93),Z2758,Z3940⟩,⟨(R u65 Z824 65),(R u6 Z1918 6),(R u57 Z3013 57),Z4046⟩,⟨(R u6 Z1071 6),Z2227,Z3427,(R Z4140 u48 48)⟩,⟨Z1348,Z2579,Z3763,Z1348⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1372 u123 123),(R Z2589 u122 122),Z3780⟩,⟨Z474,Z1589,Z2766,Z3949⟩,⟨(R u65 Z835 65),(R u70 Z1938 70),(R u128 Z3097 128),(R Z4052 u106 106)⟩,⟨(R u70 Z1091 70),Z2256,Z3469,(R Z4146 u48 48)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1404,(R Z2644 u123 123),Z3831⟩,⟨Z526,Z1704,Z2807,Z3981⟩,⟨Z894,(R u71 Z2003 71),Z3231,Z4071⟩,⟨(R u71 Z1155 71),(R (R Z2376 u106 106) u109 109),Z3564,(R Z4166 u60 60)⟩⟩,⟨⟨(R u70 Z278 70),(R (R u29 Z1450 29) u61 61),Z2676,Z3881⟩,⟨Z578,Z1778,Z2857,Z4013⟩,⟨Z947,Z2126,(R u128 Z3307 128),Z4101⟩,⟨(R u121 Z1246 121),(R u128 Z2471 128),Z3616,(R u121 Z1246 121)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z1530 u93 93),Z2734,Z3919⟩,⟨(R (R (R Z761 u14 14) u15 15) u48 48),Z1830,(R (R (R u57 Z2929 57) u58 58) u61 61),Z4032⟩,⟨Z1001,Z2207,Z3375,(R (R Z4120 u60 60) u106 106)⟩,⟨(R Z1318 u122 122),(R u121 Z2531 121),Z3710,(R Z1318 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1376,Z2615,Z3787⟩,⟨Z503,(R Z1612 u64 64),Z2771,Z3959⟩,⟨Z858,(R u70 Z1947 70),(R u121 Z3142 121),Z4057⟩,⟨(R u70 Z1099 70),Z2266,Z3495,Z4151⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1409,Z2648,Z3839⟩,⟨Z531,Z1725,Z2833,Z3991⟩,⟨(R (R Z924 u17 17) u23 23),(R (R Z2035 u39 39) u48 48),(R (R Z3235 u61 61) u64 64),Z4075⟩,⟨Z1176,Z2382,Z3570,Z1176⟩⟩,⟨⟨(R u71 Z308 71),(R u29 Z1486 29),Z2682,Z3885⟩,⟨(R u70 Z676 70),Z1789,Z2882,Z4019⟩,⟨Z953,(R Z2141 u58 58),Z3317,Z4106⟩,⟨(R u121 Z1258 121),Z2488,Z3644,(R u121 Z1258 121)⟩⟩,⟨⟨(R u65 Z409 65),(R u29 Z1538 29),Z2750,Z3927⟩,⟨Z777,Z1849,(R u121 Z2942 121),(R Z4037 u106 106)⟩,⟨(R u29 Z1013 29),(R Z2217 u123 123),Z3384,Z4125⟩,⟨Z1322,(R Z2563 u58 58),Z3716,Z1322⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1381,Z2620,Z3803⟩,⟨Z510,(R u65 Z1675 65),Z2786,Z3967⟩,⟨(R Z868 u17 17),(R u71 Z1988 71),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4061⟩,⟨(R u71 Z1139 71),(R u45 Z2278 45),Z3510,Z4156⟩⟩,⟨⟨Z187,Z1414,Z2654,Z3868⟩,⟨Z553,(R Z1744 u106 106),Z2843,(R Z4000 u48 48)⟩,⟨Z929,Z2061,(R Z3263 u123 123),Z4092⟩,⟨Z1200,Z2425,Z3577,Z1200⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1494,Z2688,Z3900⟩,⟨(R u71 Z717 71),Z1799,(R u128 Z2887 128),(R Z4024 u48 48)⟩,⟨Z975,Z2181,Z3322,Z4111⟩,⟨(R Z1291 u58 58),(R (R Z2511 u17 17) u33 33),Z3654,(R Z1291 u58 58)⟩⟩,⟨⟨(R (R Z443 u9 9) u14 14),Z1566,Z2754,(R Z3934 u60 60)⟩,⟨Z790,(R u45 Z1860 45),(R u57 Z3010 57),Z4042⟩,⟨(R u6 Z1063 6),(R Z2222 u123 123),Z3415,(R Z4129 u60 60)⟩,⟨Z1345,Z2568,Z3722,Z1345⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z1389,Z2630,Z3827⟩,⟨Z519,(R u65 Z1682 65),Z2796,(R Z3974 u60 60)⟩,⟨Z880,(R u71 Z1997 71),(R u128 Z3186 128),(R Z4066 u106 106)⟩,⟨(R u71 Z1148 71),(R u45 Z2334 45),Z3519,Z4161⟩⟩,⟨⟨(R u6 Z256 6),Z1419,Z2663,Z3876⟩,⟨Z571,(R (R Z1769 u33 33) u39 39),Z2847,Z4007⟩,⟨Z937,(R u57 (R u45 Z2076 45) 57),(R u128 Z3297 128),Z4097⟩,⟨Z1216,(R Z2431 u109 109),Z3591,Z1216⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1519,Z2699,Z3909⟩,⟨(R u71 Z730 71),Z1824,(R u57 Z2922 57),Z4028⟩,⟨Z981,Z2196,Z3339,(R Z4116 u106 106)⟩,⟨(R Z1295 u58 58),(R u121 Z2523 121),Z3689,(R Z1295 u58 58)⟩⟩,⟨⟨(R Z469 u106 106),(R Z1582 u93 93),Z2761,Z3941⟩,⟨(R u65 Z826 65),(R u6 Z1920 6),(R u57 Z3014 57),Z4047⟩,⟨(R u6 Z1073 6),Z2232,Z3432,(R Z4141 u48 48)⟩,⟨Z1351,Z2580,Z3767,Z1351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z1373 u123 123),(R Z2591 u122 122),Z3782⟩,⟨Z484,(R Z1609 u64 64),Z2767,Z3953⟩,⟨Z840,(R u70 Z1940 70),(R (R Z3102 u122 122) u123 123),Z4053⟩,⟨(R u70 Z1093 70),Z2257,Z3470,Z4147⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1405,(R Z2645 u123 123),Z3832⟩,⟨Z527,Z1705,Z2808,Z3983⟩,⟨Z896,(R u71 Z2004 71),(R (R Z3232 u61 61) u64 64),Z4072⟩,⟨(R u71 Z1156 71),(R (R Z2377 u106 106) u109 109),Z3566,Z4167⟩⟩,⟨⟨(R u70 Z279 70),Z1481,Z2677,Z3882⟩,⟨Z579,Z1780,Z2859,Z4015⟩,⟨Z950,Z2132,(R u128 Z3308 128),(R Z4102 u106 106)⟩,⟨(R u121 Z1251 121),(R u128 Z2475 128),Z3617,(R u121 Z1251 121)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z1531 u93 93),Z2747,(R Z3923 u48 48)⟩,⟨Z766,Z1840,(R u121 Z2939 121),Z4033⟩,⟨Z1002,Z2209,Z3378,(R Z4121 u106 106)⟩,⟨(R Z1319 u122 122),(R u121 Z2532 121),Z3712,(R Z1319 u122 122)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1377,Z2616,Z3789⟩,⟨Z504,(R Z1613 u64 64),Z2780,(R Z3963 u48 48)⟩,⟨Z860,(R u70 Z1949 70),(R (R Z3155 u93 93) u109 109),Z4058⟩,⟨(R u70 Z1100 70),Z2268,Z3505,Z4152⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1410,Z2650,Z3854⟩,⟨Z532,Z1731,Z2837,(R Z3993 u106 106)⟩,⟨Z925,Z2048,(R Z3236 u64 64),Z4076⟩,⟨Z1178,(R u45 Z2394 45),Z3572,Z1178⟩⟩,⟨⟨(R u71 Z311 71),(R u29 Z1488 29),Z2683,Z3886⟩,⟨(R u70 Z677 70),Z1794,(R Z2883 u64 64),Z4020⟩,⟨Z955,(R Z2142 u58 58),Z3319,Z4107⟩,⟨(R Z1263 u93 93),(R u57 Z2490 57),Z3645,(R Z1263 u93 93)⟩⟩,⟨⟨(R Z417 u77 77),Z1541,Z2751,Z3929⟩,⟨Z778,Z1850,(R u121 Z2943 121),Z4038⟩,⟨(R (R (R Z1027 u5 5) u17 17) u23 23),(R Z2219 u123 123),Z3385,Z4126⟩,⟨Z1333,(R Z2565 u58 58),Z3718,Z1333⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1383,Z2623,Z3806⟩,⟨Z512,(R u65 Z1676 65),Z2790,Z3969⟩,⟨Z872,(R u71 Z1991 71),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4062⟩,⟨(R u71 Z1142 71),(R u45 (R u13 Z2280 13) 45),Z3512,Z4157⟩⟩,⟨⟨Z188,Z1415,Z2657,Z3873⟩,⟨Z561,Z1746,Z2844,Z4001⟩,⟨Z931,Z2064,(R u128 Z3291 128),(R Z4094 u48 48)⟩,⟨Z1210,Z2427,Z3578,Z1210⟩⟩,⟨⟨Z315,Z1496,Z2691,Z3901⟩,⟨(R u71 Z720 71),Z1800,Z2908,Z4025⟩,⟨Z976,Z2191,Z3333,Z4112⟩,⟨(R Z1292 u58 58),(R u121 Z2516 121),Z3656,(R Z1292 u58 58)⟩⟩,⟨⟨Z450,Z1578,Z2755,Z3935⟩,⟨Z791,Z1884,(R u57 Z3011 57),Z4043⟩,⟨(R u6 Z1067 6),Z2223,Z3424,Z4130⟩,⟨Z1346,Z2570,Z3724,Z1346⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z1392,Z2639,Z3828⟩,⟨Z521,(R u65 Z1684 65),Z2797,Z3975⟩,⟨Z886,(R u71 Z1999 71),(R u128 Z3199 128),Z4067⟩,⟨(R u71 Z1150 71),(R u45 Z2335 45),Z3524,(R Z4162 u60 60)⟩⟩,⟨⟨(R u6 Z257 6),Z1420,Z2666,Z3877⟩,⟨Z574,Z1774,Z2849,(R Z4009 u60 60)⟩,⟨Z939,(R u121 Z2104 121),(R u128 Z3301 128),Z4098⟩,⟨(R u57 Z1220 57),(R Z2432 u109 109),Z3613,(R u57 Z1220 57)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1520,(R Z2721 u61 61),Z3913⟩,⟨(R u71 Z732 71),Z1825,(R u57 Z2926 57),(R Z4029 u60 60)⟩,⟨Z987,Z2200,Z3341,(R Z4117 u106 106)⟩,⟨Z1306,(R u121 Z2525 121),Z3696,Z1306⟩⟩,⟨⟨(R Z471 u106 106),(R Z1583 u93 93),Z2762,Z3943⟩,⟨(R u65 Z830 65),(R u6 Z1921 6),(R u57 Z3015 57),Z4048⟩,⟨(R u6 Z1074 6),Z2238,Z3433,(R Z4142 u48 48)⟩,⟨Z1365,Z2583,Z3775,Z1365⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
