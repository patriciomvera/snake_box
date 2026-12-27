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
private def s1866953 : Store4 := (node (node (node (node (node (lf 17314136068) (lf 35738356260897) (lf 136904768684216) (lf 126459138850916)) (node (lf 702645114753925252) (lf 16040714443) (lf 3424567) (lf 702645114753925252)) (node (lf 1368103) (lf 1040479) (lf 3506559) (lf 1368103)) (node (lf 11363464594523139899412) (lf 136905372803273) (lf 138548666662936) (lf 11363464594523139899412))) (node (node (lf 1613957) (lf 125907840311491) (lf 17114718431) (lf 139654889193596)) (node (lf 7896026205551422750854) (lf 12544200349672429731860) (lf 3375445) (lf 7896026205551422750854)) (node (lf 89462576903014139050622984) (lf 15504023779) (lf 2031621) (lf 89462576903014139050622984)) (node (lf 1515577) (lf 68726792478765) (lf 12080283700) (lf 1515577))) (node (node (lf 368657) (lf 8486430125394151096454) (lf 3219847) (lf 368657)) (node (lf 12684861589) (lf 999917878962176150) (lf 3440993) (lf 12684861589)) (node (lf 11879686315) (lf 1892455) (lf 15704342535) (lf 11879686315)) (node (lf 136901614297241) (lf 140203773485287) (lf 16107618358) (lf 136901614297241))) (node (node (lf 270353) (lf 181426532745291) (lf 3277079) (lf 270353)) (node (lf 11476983971) (lf 136903762043033) (lf 3252619) (lf 11476983971)) (node (lf 7084346957107568115856) (lf 57731273269289) (lf 1966097) (lf 7084346957107568115856)) (node (lf 68723839311917) (lf 1666396739890462770) (lf 16107765832) (lf 68723839311917)))) (node (node (node (lf 1335443) (lf 11806208974138999439392) (lf 139654890217706) (lf 139653278580836)) (node (lf 1252030384833748998) (lf 1712209) (lf 3375425) (lf 1252030384833748998)) (node (lf 100617059377319) (lf 140202699579551) (lf 1089543) (lf 100617059377319)) (node (lf 846777897163571348) (lf 1925227) (lf 105564391079976) (lf 846777897163571348))) (node (node (lf 319495) (lf 1630279) (lf 17114833137) (lf 319495)) (node (lf 84628054252200188107210772) (lf 103367511432038939215151174) (lf 3490133) (lf 84628054252200188107210772)) (node (lf 101716168335525) (lf 15772475619) (lf 1187847) (lf 101716168335525)) (node (lf 35737953558553) (lf 132507057873125) (lf 128654940913716) (lf 35737953558553))) (node (node (lf 1679517) (lf 57729796874309) (lf 3482023) (lf 1679517)) (node (lf 14966579351) (lf 1777753) (lf 3457381) (lf 14966579351)) (node (lf 15906250925) (lf 108203214782563297027211302) (lf 17046683655) (lf 15906250925)) (node (lf 136902151184537) (lf 140203773452463) (lf 12885590080) (lf 136902151184537))) (node (node (lf 1319057) (lf 7315497035) (lf 3490073) (lf 1319057)) (node (lf 55528894308389) (lf 1558297154291384394) (lf 3375485) (lf 55528894308389)) (node (lf 434227) (lf 128108608659657) (lf 92369177608216) (lf 434227)) (node (lf 1564735) (lf 1859795) (lf 14362001492) (lf 1564735)))) (node (node (node (lf 1089541) (lf 13624729795) (lf 208915598639164) (lf 139653412798566)) (node (lf 118209782161559) (lf 1080978823360118928) (lf 3522881) (lf 118209782161559)) (node (lf 127005338427555) (lf 1585318752055656480) (lf 12214255621) (lf 127005338427555)) (node (lf 93696104730989123407855654) (lf 9224444023324234498218) (lf 126455112319016) (lf 93696104730989123407855654))) (node (node (lf 1368199) (lf 118211393167559) (lf 17114734785) (lf 1368199)) (node (lf 119307280507029) (lf 103367511432038389123694614) (lf 3424599) (lf 119307280507029)) (node (lf 8560118009301034123400) (lf 59930162520133) (lf 12080021511) (lf 8560118009301034123400)) (node (lf 31339638497305) (lf 132507057823917) (lf 139650057355316) (lf 31339638497305))) (node (node (lf 1302663) (lf 114912455614661) (lf 3227913) (lf 1302663)) (node (lf 4362346521) (lf 5973401673) (lf 3342701) (lf 4362346521)) (node (lf 11879702695) (lf 1071984270166999238) (lf 12214255633) (lf 11879702695)) (node (lf 1414164371881738282) (lf 16175177961) (lf 128655746220096) (lf 1414164371881738282))) (node (node (lf 14161191059) (lf 13758980293) (lf 3424553) (lf 14161191059)) (node (lf 99517413531813) (lf 6241820749) (lf 3473789) (lf 99517413531813)) (node (lf 12148170899) (lf 136904835915977) (lf 109961363914776) (lf 12148170899)) (node (lf 8523341879) (lf 8523800679) (lf 2031700) (lf 8523341879)))) (node (node (node (lf 565253) (lf 55531042054213) (lf 1720444884563640382) (lf 2031856)) (node (lf 118209782210711) (lf 712787) (lf 3424585) (lf 118209782210711)) (node (lf 8486285992611741450374) (lf 1859683) (lf 15301640197) (lf 8486285992611741450374)) (node (lf 855785096552530086) (lf 9224444022773874507946) (lf 139649252048936) (lf 855785096552530086))) (node (node (lf 110512261243017) (lf 127007486173379) (lf 139654890127552) (lf 110512261243017)) (node (lf 7969822186296669536392) (lf 122609976631495) (lf 3391835) (lf 7969822186296669536392)) (node (lf 129204361715875) (lf 1062977070778040516) (lf 688135) (lf 129204361715875)) (node (lf 101717107974297) (lf 132507192090855) (lf 117659958689846) (lf 101717107974297))) (node (node (lf 1695919) (lf 8560262138234951729288) (lf 3211535) (lf 1695919)) (node (lf 864779649745617040) (lf 48933972287513) (lf 3391859) (lf 864779649745617040)) (node (lf 12819226791) (lf 1071983720075411622) (lf 14362001425) (lf 12819226791)) (node (lf 4094074925) (lf 974899) (lf 139650862661696) (lf 4094074925))) (node (node (lf 46732801155093) (lf 15906480325) (lf 3473717) (lf 46732801155093)) (node (lf 8412490009117514285188) (lf 16913244364) (lf 3383707) (lf 8412490009117514285188)) (node (lf 1482805) (lf 132506789388489) (lf 126454038577176) (lf 1482805)) (node (lf 1144019871287656622) (lf 7986798647) (lf 126458199326806) (lf 1144019871287656622))))) (node (node (node (node (lf 1204359) (lf 11806208975238779568176) (lf 17114833147) (lf 128658162139236)) (node (lf 810733704834072708) (lf 14966972615) (lf 3506487) (lf 810733704834072708)) (node (lf 56628540153895) (lf 8523604055) (lf 3539327) (lf 56628540153895)) (node (lf 103916265447589) (lf 136905372803241) (lf 139648178307096) (lf 103916265447589))) (node (node (lf 1105927) (lf 125907840344261) (lf 17114718399) (lf 1105927)) (node (lf 1253401) (lf 12544182333624451366932) (lf 3391829) (lf 1253401)) (node (lf 89464347826474012186542088) (lf 15772459235) (lf 16912449541) (lf 89464347826474012186542088)) (node (lf 35737953558581) (lf 68726792429645) (lf 117659824472116) (lf 35737953558581))) (node (node (lf 630801) (lf 8486466157489704943750) (lf 3326211) (lf 630801)) (node (lf 990895282853224596) (lf 972895731106496662) (lf 3490145) (lf 990895282853224596)) (node (lf 11611234469) (lf 61029942616135) (lf 1966087) (lf 11611234469)) (node (lf 136901614280873) (lf 140203773485263) (lf 138550679928886) (lf 136901614280873))) (node (node (lf 401425) (lf 113263389532354) (lf 3375385) (lf 401425)) (node (lf 8338730055520019054755) (lf 136903761928345) (lf 3449251) (lf 8338730055520019054755)) (node (lf 8855301943827497320592) (lf 57731139051561) (lf 2031633) (lf 8855301943827497320592)) (node (lf 1135012671898681516) (lf 2056419) (lf 16644636744) (lf 1135012671898681516)))) (node (node (node (lf 1597587) (lf 13356277955) (lf 2072701) (lf 16108011622)) (node (lf 118207768879251) (lf 5436448841) (lf 3408193) (lf 118207768879251)) (node (lf 127005338443943) (lf 6376104025) (lf 1187845) (lf 127005338443943)) (node (lf 828761849185206420) (lf 61030211084387) (lf 109962437656616) (lf 828761849185206420))) (node (node (lf 581639) (lf 56630687899719) (lf 17114833089) (lf 581639)) (node (lf 84628054252196339615170568) (lf 103366625961301253300994070) (lf 3539285) (lf 84628054252196339615170568)) (node (lf 101716168319113) (lf 15504007363) (lf 1105937) (lf 101716168319113)) (node (lf 31339772715033) (lf 139104127639781) (lf 16107601972) (lf 31339772715033))) (node (node (lf 1679533) (lf 99135164195684672269221896) (lf 3514795) (lf 1679533)) (node (lf 14966841503) (lf 5973401685) (lf 3408231) (lf 14966841503)) (node (lf 12684992677) (lf 131407277777095) (lf 10200743953) (lf 12684992677)) (node (lf 136901614182553) (lf 8855513644349823500462) (lf 117660629778496) (lf 136901614182553))) (node (node (lf 1450129) (lf 7315529805) (lf 3522841) (lf 1450129)) (node (lf 95119098552483) (lf 761941) (lf 3391869) (lf 95119098552483)) (node (lf 450611) (lf 128108608659625) (lf 98966247473176) (lf 450611)) (node (lf 4362592311) (lf 1859763) (lf 15301640276) (lf 4362592311)))) (node (node (node (lf 73733) (lf 8338874188302428700867) (lf 1711436585126035516) (lf 16108044394)) (node (lf 100615985488019) (lf 1728595) (lf 3547567) (lf 100615985488019)) (node (lf 127005875298467) (lf 1585318752055590944) (lf 12885426181) (lf 127005875298467)) (node (lf 93696104730989123407855638) (lf 8781713157805590528170) (lf 16107503656) (lf 93696104730989123407855638))) (node (node (lf 1630343) (lf 127007486189767) (lf 16980582641) (lf 1630343)) (node (lf 101715094462601) (lf 119311441748167) (lf 3473751) (lf 101715094462601)) (node (lf 8560118009301034107016) (lf 13134568226422340206660) (lf 12214255623) (lf 8560118009301034107016)) (node (lf 35737953443865) (lf 1957999) (lf 105565330604086) (lf 35737953443865))) (node (node (lf 1695879) (lf 119310502125765) (lf 3178765) (lf 1695879)) (node (lf 1297071879269580816) (lf 5973401625) (lf 3285391) (lf 1297071879269580816)) (node (lf 12819243183) (lf 1071984270166999206) (lf 12885426193) (lf 12819243183)) (node (lf 1548349) (lf 8892402629997261095088) (lf 16107700288) (lf 1548349))) (node (node (lf 14161207443) (lf 15906480331) (lf 3375413) (lf 14161207443)) (node (lf 125906229469349) (lf 8389369941) (lf 3506557) (lf 125906229469349)) (node (lf 12282388643) (lf 136904835915945) (lf 10201235480) (lf 12282388643)) (node (lf 140200686117047) (lf 8523800663) (lf 16912449620) (lf 140200686117047)))) (node (node (node (lf 1122437) (lf 55531042086981) (lf 1720444884563509310) (lf 16913399932)) (node (lf 6715326495144419672198) (lf 14430134467) (lf 3457353) (lf 6715326495144419672198)) (node (lf 8486322024707295297670) (lf 6913040483) (lf 15435874309) (lf 8486322024707295297670)) (node (lf 855785096552530070) (lf 1941613) (lf 100067638165556) (lf 855785096552530070))) (node (node (lf 6198790635083801870468) (lf 127008023044291) (lf 3162371) (lf 6198790635083801870468)) (node (lf 7969822190145161576584) (lf 122609976631447) (lf 3318163) (lf 7969822190145161576584)) (node (lf 95669055742114) (lf 1062977070778040484) (lf 14362001415) (lf 95669055742114)) (node (lf 136901614297269) (lf 140203907735783) (lf 125356540198966) (lf 136901614297269))) (node (node (lf 927837191354318982) (lf 8560262142083443769480) (lf 3260687) (lf 927837191354318982)) (node (lf 864779649611399312) (lf 5973286937) (lf 3424627) (lf 864779649611399312)) (node (lf 16040452263) (lf 1908841) (lf 15301640209) (lf 16040452263)) (node (lf 8389107765) (lf 811091) (lf 13422461000) (lf 8389107765))) (node (node (lf 99516071190675) (lf 14027448519) (lf 3506485) (lf 99516071190675)) (node (lf 8412526037914533249156) (lf 16913244316) (lf 3408255) (lf 8412526037914533249156)) (node (lf 11363464596172608782372) (lf 136904835899593) (lf 128653061865496) (lf 11363464596172608782372)) (node (lf 1144019871287656606) (lf 7986667575) (lf 16107880534) (lf 1144019871287656606))))) (node (node (node (node (lf 1335431) (lf 11806208975238779568160) (lf 16980599019) (lf 16107995236)) (node (lf 1237015) (lf 16040714439) (lf 3391803) (lf 1237015)) (node (lf 100616656707747) (lf 8523604055) (lf 57349) (lf 100616656707747)) (node (lf 101716973625493) (lf 136904835670185) (lf 98967321215016) (lf 101716973625493))) (node (node (lf 73735) (lf 918844288368394372) (lf 1148555359906676926) (lf 73735)) (node (lf 18143619768341) (lf 12544200348022960848916) (lf 3424597) (lf 18143619768341)) (node (lf 89464347826477860678582280) (lf 15369789635) (lf 17046683653) (lf 89464347826477860678582280)) (node (lf 31339772813337) (lf 68726792429613) (lf 125356405981236) (lf 31339772813337))) (node (node (lf 1207006484530069508) (lf 44535120453701) (lf 3350935) (lf 1207006484530069508)) (node (lf 12819112095) (lf 999917878962077846) (lf 3514795) (lf 12819112095)) (node (lf 11879686309) (lf 108203214782563847118798918) (lf 2031623) (lf 11879686309)) (node (lf 136901614280857) (lf 140203773485231) (lf 139650191573046) (lf 136901614280857))) (node (node (lf 663569) (lf 128656686547147) (lf 3408153) (lf 663569)) (node (lf 1351717) (lf 119311374549144) (lf 3187075) (lf 1351717)) (node (lf 1466419) (lf 132506789404901) (lf 16912449553) (lf 1466419)) (node (lf 1135012671898681500) (lf 2056403) (lf 138551887888456) (lf 1135012671898681500)))) (node (node (node (lf 1597603) (lf 13624713411) (lf 208915598770268) (lf 16644882534)) (node (lf 100615985504407) (lf 1513254010118275088) (lf 3440961) (lf 100615985504407)) (node (lf 127005875314855) (lf 6241787937) (lf 1089553) (lf 127005875314855)) (node (lf 1499191) (lf 59930565173323) (lf 11274977320) (lf 1499191))) (node (node (lf 1122439) (lf 118210990497987) (lf 17114800369) (lf 1122439)) (node (lf 84628054252200188107210760) (lf 103367511432038939215151126) (lf 3359063) (lf 84628054252200188107210760)) (node (lf 8560081976655523119240) (lf 15504007331) (lf 10200743943) (lf 8560081976655523119240)) (node (lf 35737953542185) (lf 139104396091621) (lf 16644472884) (lf 35737953542185))) (node (node (lf 918828892453732484) (lf 99135754527527676485877768) (lf 3547567) (lf 918828892453732484)) (node (lf 999903581619609750) (lf 48934106603593) (lf 3424615) (lf 999903581619609750)) (node (lf 15906218149) (lf 131407277777063) (lf 11274616849) (lf 15906218149)) (node (lf 7084382990303170461848) (lf 9372026984762365821102) (lf 125357211287616) (lf 7084382990303170461848))) (node (node (lf 1712273) (lf 7315497029) (lf 3277089) (lf 1712273)) (node (lf 125905424130211) (lf 1024093) (lf 3416479) (lf 125905424130211)) (node (lf 12282405043) (lf 136905372803303) (lf 100065759117336) (lf 12282405043)) (node (lf 8523358271) (lf 1728691) (lf 15435874388) (lf 8523358271)))) (node (node (node (lf 172037) (lf 1613893) (lf 2089087) (lf 138554169589866)) (node (lf 118208171532435) (lf 5839167571) (lf 3178821) (lf 118208171532435)) (node (lf 127005875364007) (lf 1585318751787155488) (lf 13422362629) (lf 127005875364007)) (node (lf 93696104703966975552176150) (lf 9224444023324234301610) (lf 16644374568) (lf 93696104703966975552176150))) (node (node (lf 40134926082057) (lf 127008023060679) (lf 16980582593) (lf 40134926082057)) (node (lf 6789122479188201341064) (lf 119311441748119) (lf 3490135) (lf 6789122479188201341064)) (node (lf 1400875) (lf 13134550210374361710628) (lf 12885426183) (lf 1400875)) (node (lf 106115288719541) (lf 69826438324327) (lf 109963377180726) (lf 106115288719541))) (node (node (lf 1433759) (lf 119310502125705) (lf 3244301) (lf 1433759)) (node (lf 88521357631641) (lf 5973385289) (lf 3309935) (lf 88521357631641)) (node (lf 16040468655) (lf 1044962122311188646) (lf 13422362641) (lf 16040468655)) (node (lf 4362575925) (lf 974947) (lf 16644571200) (lf 4362575925))) (node (node (lf 945853788350218387) (lf 14027432133) (lf 3391797) (lf 945853788350218387)) (node (lf 125906229502117) (lf 8389369933) (lf 3539325) (lf 125906229502117)) (node (lf 12282388627) (lf 128108608430249) (lf 117657945423896) (lf 12282388627)) (node (lf 140200551833775) (lf 8523800631) (lf 17046683732) (lf 140200551833775)))) (node (node (node (lf 1220741) (lf 11953940561512800755716) (lf 1720444884026638398) (lf 17047617662)) (node (lf 7895918115861830975622) (lf 14430134419) (lf 3342667) (lf 7895918115861830975622)) (node (lf 1384489) (lf 7181475939) (lf 15704342533) (lf 1384489)) (node (lf 828762948696850582) (lf 68726792478821) (lf 105565196386356) (lf 828762948696850582))) (node (node (lf 7379382255801213173892) (lf 127008023109831) (lf 3187075) (lf 7379382255801213173892)) (node (lf 10805813397) (lf 122609976533143) (lf 3375457) (lf 10805813397)) (node (lf 7315267629) (lf 1044961022799544484) (lf 15301640199) (lf 7315267629)) (node (lf 136902151184567) (lf 132507192058063) (lf 126456051843126) (lf 136902151184567))) (node (node (lf 1187857) (lf 1663051) (lf 3293455) (lf 1187857)) (node (lf 11208532131) (lf 136903762043081) (lf 3506547) (lf 11208532131)) (node (lf 16040583343) (lf 57731273498697) (lf 15435874321) (lf 16040583343)) (node (lf 8389107757) (lf 811059) (lf 117661166649416) (lf 8389107757))) (node (node (lf 99516339626131) (lf 14966989007) (lf 3359031) (lf 99516339626131)) (node (lf 8412526040113556504708) (lf 1826911) (lf 3441023) (lf 8412526040113556504708)) (node (lf 11363464596172608782356) (lf 136904835899561) (lf 16107372568) (lf 11363464596172608782356)) (node (lf 1144019871287591070) (lf 16712016089) (lf 138552827412566) (lf 1144019871287591070))))) (node (node (node (node (lf 1597575) (lf 11806208975238779502624) (lf 17114816747) (lf 138553766936676)) (node (lf 47832447000599) (lf 16040845519) (lf 3350935) (lf 47832447000599)) (node (lf 127004935774371) (lf 140202699579599) (lf 1105925) (lf 127004935774371)) (node (lf 846777897163571364) (lf 9150666052579047833768) (lf 100066832859176) (lf 846777897163571364))) (node (node (lf 188423) (lf 1026932878448541828) (lf 17114833145) (lf 188423)) (node (lf 84626873552489231146975240) (lf 1761367) (lf 3473749) (lf 84626873552489231146975240)) (node (lf 89464347826477860678565896) (lf 15369789603) (lf 139271) (lf 89464347826477860678565896)) (node (lf 35737953558569) (lf 13429720636300764741676) (lf 126455917625396) (lf 35737953558569))) (node (node (lf 1417373) (lf 48933166964805) (lf 3449251) (lf 1417373)) (node (lf 12819095703) (lf 999917328870719638) (lf 3424613) (lf 12819095703)) (node (lf 12685025453) (lf 108203214755541699262988326) (lf 16912449543) (lf 12685025453)) (node (lf 136902151184553) (lf 140203773452495) (lf 109964048269376) (lf 136902151184553))) (node (node (lf 1187977) (lf 5167996997) (lf 3424537) (lf 1187977)) (node (lf 29140078370853) (lf 136354006106264) (lf 3219847) (lf 29140078370853)) (node (lf 3691421747) (lf 136904835916005) (lf 17046683665) (lf 3691421747)) (node (lf 1135012671898615964) (lf 2056371) (lf 139651399532616) (lf 1135012671898615964)))) (node (node (node (lf 873787397950718084) (lf 15235326147) (lf 208915598770236) (lf 138553901154406)) (node (lf 118208171548823) (lf 941365585509941392) (lf 3506497) (lf 118208171548823)) (node (lf 100617059360931) (lf 1585318752055656528) (lf 12080021509) (lf 100617059360931)) (node (lf 93694038668630720082395158) (lf 9224444023324234498250) (lf 117659019165736) (lf 93694038668630720082395158))) (node (node (lf 1237127) (lf 127007083520195) (lf 17114800321) (lf 1237127)) (node (lf 84628054252200188107194376) (lf 103367511405016791359471638) (lf 3408215) (lf 84628054252200188107194376)) (node (lf 8560118005452542083208) (lf 1876069) (lf 11274616839) (lf 8560118005452542083208)) (node (lf 35737953542169) (lf 132507057823949) (lf 138550545711156) (lf 35737953542169))) (node (node (lf 18119524358) (lf 99135754527527676485861384) (lf 3383707) (lf 18119524358)) (node (lf 1318945) (lf 48934106603545) (lf 3457383) (lf 1318945)) (node (lf 15906349229) (lf 131407143297191) (lf 12080021521) (lf 15906349229)) (node (lf 499763) (lf 16175194349) (lf 126456722931776) (lf 499763))) (node (node (lf 10134659219) (lf 7315628109) (lf 3408169) (lf 10134659219)) (node (lf 125906229436579) (lf 8389369941) (lf 3441021) (lf 125906229436579)) (node (lf 12148170915) (lf 132506789404841) (lf 105563317338136) (lf 12148170915)) (node (lf 69823350956087) (lf 137454121795762) (lf 1966164) (lf 69823350956087)))) (node (node (node (lf 303109) (lf 46734412161093) (lf 1720444884563640414) (lf 139653681234026)) (node (lf 118209782145171) (lf 696403) (lf 3342661) (lf 118209782145171)) (node (lf 6715398561535624495238) (lf 1585317652275527712) (lf 688133) (lf 6715398561535624495238)) (node (lf 101717107859607) (lf 9224435015574619766954) (lf 138549740404776) (lf 101717107859607))) (node (node (lf 79790579942186610048679940) (lf 118211393151171) (lf 16712081601) (lf 79790579942186610048679940)) (node (lf 7969822190145161576596) (lf 122610110881991) (lf 3359067) (lf 7969822190145161576596)) (node (lf 7181017131) (lf 130307497435301) (lf 13422362631) (lf 7181017131)) (node (lf 101717107974313) (lf 201218077835366) (lf 12214501430) (lf 101717107974313))) (node (node (lf 1695903) (lf 8560262142083443769540) (lf 3326221) (lf 1695903)) (node (lf 864779649745649808) (lf 5973385241) (lf 3482023) (lf 864779649745649808)) (node (lf 16040452267) (lf 1071984270166769830) (lf 688145) (lf 16040452267)) (node (lf 8389140541) (lf 974931) (lf 138551351017536) (lf 8389140541))) (node (node (lf 1220629) (lf 15906513101) (lf 3424565) (lf 1220629)) (node (lf 6641602578041397330052) (lf 68725718556749) (lf 3359103) (lf 6641602578041397330052)) (node (lf 819754100241744018) (lf 136905372803301) (lf 125354526933016) (lf 819754100241744018)) (node (lf 140200551833759) (lf 7986798679) (lf 125358687682646) (lf 140200551833759)))) (node (node (node (lf 1351813) (lf 125907571876035) (lf 17114816735) (lf 16913465468)) (node (lf 7896026205551489900678) (lf 12544200349672429731908) (lf 3342673) (lf 7896026205551489900678)) (node (lf 26940786663461) (lf 7181492323) (lf 1966085) (lf 26940786663461)) (node (lf 855784546461073558) (lf 68726792478797) (lf 109963242962996) (lf 855784546461073558))) (node (node (lf 7379454313395251101828) (lf 7896134315035445444742) (lf 3195139) (lf 7379454313395251101828)) (node (lf 12684894365) (lf 999917878962176198) (lf 3408225) (lf 12684894365)) (node (lf 7315365933) (lf 1062975421309026468) (lf 15435874311) (lf 7315365933)) (node (lf 136901614297257) (lf 132507192058031) (lf 128655075131446) (lf 136901614297257))) (node (node (lf 139273) (lf 7181279307) (lf 3326223) (lf 139273)) (node (lf 11476967587) (lf 119311441666201) (lf 3539315) (lf 11476967587)) (node (lf 1450033) (lf 57731273498665) (lf 15704342545) (lf 1450033)) (node (lf 68723839311925) (lf 679987) (lf 126457259802696) (lf 68723839311925))) (node (node (lf 99516339658901) (lf 13893198023) (lf 3408183) (lf 99516339658901)) (node (lf 8412526040113757855876) (lf 778327) (lf 3473791) (lf 8412526040113757855876)) (node (lf 11363446580124630417428) (lf 128108474212521) (lf 16644243480) (lf 11363446580124630417428)) (node (lf 1581121) (lf 16711884985) (lf 139652339056726) (lf 1581121))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb0a311c10d06a9 0x41c1aa46258122 0x111e22384ee8c4f 0x1162314c459009d) (w 0x1166027843f09ce 0x103a273c235057d 0x7c420c462b83be 0xfac311462d87ea)) (q (w 0x10ec27284528c5f 0x2229c001008a 0x128221dc43d0876 0x10fc000443d889e) (w 0x10f4256443f8882 0x11060818190887b 0x1322272c0870325 0x1dc15044498892))) (q (q (w 0x116622c80008c63 0x16a267c4d7099d 0xdcc1aa463382ba 0xa143194635820e) (w 0xcec13c82248c67 0xec40264637867a 0x18e619e833b04f2 0x5ea31dc2190669)) (q (w 0x67231ec16903b6 0xa8a31fc16d0376 0x138c27e4641852e 0x1042322c4b10c87) (w 0x13e427b464785da 0x192e0e184008c93 0x11ea326c4ed0945 0x5fc327c4a9098a)))) (q (q (q (w 0x132426b84a68ca3 0x12a2329c2a30993 0x6d40cd444b8896 0xc0420d41b582da) (w 0x19560b581908953 0x190232bc3670801 0x11ca320c019002a 0xd9c1a846598c92)) (q (w 0x13b4275465b8642 0x19760eb841089d7 0x197e0b681bb0335 0x12a2330c3050835) (w 0x192a331c3f503de 0x7541024665870a 0x11f427c84888ccf 0xd261da834888fb))) (q (q (w 0x11d2234c4c508d1 0x19a6245847589da 0x12f2335c15900b5 0x19be20b866d8c92) (w 0x1982338c23506a1 0x4341a9466187e6 0xd1e18d83468ce7 0x11da33ac4470949)) (q (w 0x7cc0da4677888e 0x11c62718470836b 0x100233cc3af0099 0xbb4187467b8376) (w 0x128c27684be8cfb 0x13c222845e8947 0x117e19183ee888b 0x12a233fc3830871))))) (q (q (q (q (w 0x12b2340c44f09ee 0x10f415444ad89f2 0x12c627184b08d07 0x1a161fa81ef0835) (w 0x1a12343c1df0c8d 0xb8420046898606 0x1a3632484e88d17 0x672347c1010339)) (q (w 0xe6c19c46918226 0x1a561de83508d27 0x67224dc4d70935 0x87c19e44d7820a) (w 0x1a6611983508d2f 0x2be0d88035015d 0x45a34dc3210679 0x8ec1a88355077e))) (q (q (w 0x26402d469d801a 0xd4416383bf077a 0x1a7614d823b0d3a 0xce234ac23d0d29) (w 0x4c213bc27704ea 0x65c0c5469f821a 0x11c0f146a181ba 0x97c22941e383ca)) (q (w 0x135209bc13705d2 0x13c1db845d0976 0xccc264829e83cb 0x8ac154425f8432) (w 0x117603c82a0876f 0x17422c44bb852a 0x64a02ec5290a16 0xbfc15644d582ce)))) (q (q (q (w 0x14a61ce840e8a17 0x131a351c1eb0325 0xc0c20b4447888e 0xed41a244c787e6) (w 0x11362268490868b 0xd52248c1ed0951 0x44c1ac44a98226 0x1a9e176840c8d4b)) (q (w 0xa7a354c2950541 0x86414f46ab852a 0xfec04382ac8d5b 0x1a0e34186a88d5f) (w 0x864154843d053d 0x10f61fb82950456 0x1202266c4e30999 0x1e40bf448189c6))) (q (q (w 0x1ace06883108d63 0xb7420046b585ae 0xdc416e825a8d6f 0x5a40bd46b9846a) (w 0x1af60b3817a8d77 0x10e235fc1c10175 0x12fa360c401037a 0xc4420886c389d6)) (q (w 0x1b1e0f6841a8d8b 0x13a4227c44f09ee 0x1b26346841689ef 0x12f2365c68d0821) (w 0x76c20846cd895a 0x1b460e984108d9f 0x1abc369c6cd0621 0x79c0c446d581a2)))))) (q (q (q (q (q (w 0xce41a582128daf 0x130e26284c28697 0xa7a36cc66d0621 0xdac19e46db842a) (w 0x104236ec32101e6 0xd9c1a946df83be 0x1b8e1d9838e8dc3 0xf8420b864309b5)) (q (w 0x1b960b683ee8c87 0x2c11d809b058d 0x126627184988dcf 0x1292233c4e308cd) (w 0x19d414f44a589c6 0x1bae1ce840c8dd3 0xcd614f84c90669 0x22422d84d308c1))) (q (q (w 0x145c22c4089809e 0xb1a230c5570a72 0xa5c35644c9818e 0xa5c14f451785aa) (w 0x19ae018866a8ddb 0x97a26cc4d907c1 0x8419e425f8636 0x75c2e846378c6e)) (q (w 0x61c06080808ddf 0xb2c35546f18316 0x9ec14283d28de7 0xcb4254427b847e) (w 0x7ec02a81f88953 0x7ee089819e83f3 0x1bd630883f30bf1 0x1bde2dc83f30b89)))) (q (q (q (w 0x1bdc1fa83fb0bfd 0x1be60f685b28def 0x66237dc62d0832 0xec433c46fd821a) (w 0x19e611183388763 0x105a37fc22d0585 0x19143574701876a 0xe417180ba8e07)) (q (w 0x1c1e11483508e0b 0xaa2384c3df0d5d 0x11da385c3050532 0xc2c20b447789c6) (w 0x1c3633683148617 0x1c3e06881af0409 0x3da388c37d0801 0x7c07d40f7803e))) (q (q (w 0x3e600f80f881f7 0x89a07ec01f01f9 0xc408c42278042 0x46e018811a8233) (w 0x3fa06bc06901ad 0x1ac0b1401f803e 0x86010822481ff 0x45a050c02f0141)) (q (w 0xbc04f41178062 0x276017809c813f 0x18ca04dc02f0135 0xb401e41638066) (w 0x36e03480da807b 0x36201dc02d0075 0x1ac0b0406980d2 0x20e00e808280d7))))) (q (q (q (q (w 0xa4200ec01d0101 0x1b4147408180da 0xb6016803e80db 0x8fa01fc0330481) (w 0xcc12140d98066 0x8961bd86b682c3 0xda11fc0650519 0xcb431a40378026)) (q (w 0x87600c821c8483 0x1c12069c06101a5 0x5cc0fd42438396 0xa3618f834883f7) (w 0x1b9a147c1730d41 0xcc13d4291800e 0xd26003869c84f7 0x97a1a5c32b0695))) (q (q (w 0x110c000425f86ba 0x110e22a80448003 0x13a022c4570089 0x136c1f0404f88b6) (w 0x115e26e83e088ab 0x12d21f0c4df07c1 0x124c235445b898a 0x124e27c84b688d7)) (q (w 0x12e2242c4ed0909 0x13b426c44b589da 0x11562718454896f 0x13a228c4e108a1) (w 0x121c000404f89a6 0x11624380448003 0x3a017c02f001d 0x141c007405380a6)))) (q (q (q (w 0x8e011800e890f 0x3a018c031001d 0x14400740338066 0x3e295800e80a3) (w 0x16a001c00300b5 0x1c02d4005800a 0x17c0128036800f 0xf600d803c806f)) (q (w 0xb201dc01b0075 0x44243401b8036 0x8e2848022805b 0xa32007c50d001d) (w 0xb3421e405b87e2 0xa4614d8290851b 0x3da1a4c32b0691 0xdec200443d8286))) (q (q (w 0x6b4074817a86f7 0x100225cc169090f 0x52c07c44c586e2 0x134e0c581890297) (w 0xd6221ec0df0879 0x66a26cc0330062 0x69c2b644db812e 0x6a42b444dd8366)) (q (w 0x6a26ec4dd0b0e 0x32404e401b80ce 0x2760b783ee80cf 0x137e1fa81f10835) (w 0x1386309839d0c09 0x1be2271c4df0b81 0x16ca276c41b09be 0x16f227cc1ed03e2))))))) (q (q (q (q (q (q (w 0x141e27684df07e2 0xb0a295c0d10625 0xd62319c033005e 0x56c07141118222) (w 0xe742dd463582ae 0xa0c12d469d8b7e 0xc24003427d84fa 0xbfc2ff46a1860e)) (q (w 0x75425c46e78602 0x12e432c841a8973 0x11b4069465983da 0x148422c404f809e) (w 0x13ea069c5630a8a 0x1252236c4df096e 0x116221dc21d0876 0x125628785310a9e))) (q (q (w 0x148630483f30bed 0xc3c13382450875 0x130c14f82a905d2 0x140425284b1096a) (w 0xc52133c4fd09f6 0x170221dc06500c2 0x6f42e946f98d5e 0xc7c1da86428e0b)) (q (w 0x1c0e38184de8c87 0xcea389c1f10325 0x149422c471586ee 0x140a292c5670a92) (w 0xbac1504717889a 0xb2c16885da8e33 0xb2c14a82668e37 0xd9c1bb860a84cf)))) (q (q (q (w 0x1c1638285c08e3b 0x1b238fc0910335 0x53407b406d84ee 0xc3a13bc33d0672) (w 0x244160428b8516 0x91c122830e8e43 0x157429f8452848b 0x117616b845c848f)) (q (w 0xd422aec0790ca2 0xd9419d46518772 0xc01847238642 0xa541564725800e) (w 0x1c9e334817c855b 0x1aea394c0790e1e 0x114a073c1d901ce 0xf6c31d41d985e2))) (q (q (w 0xbc610c8363053e 0x49e02f8063024d 0x1cae089823d0e49 0x1cb62ec81eb0b89) (w 0x1ca2397c2950bfd 0x8419f472983aa 0x196c11d86368e63 0xc8c19d47338642)) (q (w 0x2bc186824e8e6b 0xb5c01a821905e2 0x11e424d844900f2 0x2be23d84690896) (w 0xa2a178c3030559 0x130c188428b85ea 0x149c00042f589e6 0x98424e8001808a))))) (q (q (q (q (w 0x1b3c34084e8861b 0xbb4367446985da 0x9be137845288f3 0x75c293c0d10409) (w 0x77413584528d03 0x776208840d061e 0x1c4a135c1ed0d01 0xe94229471382d6)) (q (w 0x1ca60b487288e6f 0x66239cc3690ce1 0x754387473b821e 0xce239ec1ed0e1f) (w 0x12442e9473f8752 0x139e16e84e68e83 0x1afe04882e10d7d 0xe5a262c2e30989))) (q (q (w 0x184c12e84050756 0x74409b82e9026a 0x121425a86050632 0x75427d8659096e) (w 0xc0414b82eb03da 0x147c2b085d30e82 0x4d60b485ef0a86 0x144c2a9853508b1)) (q (w 0x10d42198134826f 0x7461b88670826b 0xab2242c2950551 0x10dc30d4741810a) (w 0x17f40e0868a8e87 0x76432a82670b86 0x39c35d8203023e 0xddc23b8481089a)))) (q (q (q (w 0x106c30384fd0a06 0x148c2b285470cb2 0x7b4394858103aa 0x175c21c8301035a) (w 0x34c09a85f30e86 0x4d6219859281cf 0x165a0ecc1af0e51 0x39e06980e7026a)) (q (w 0x150c28f856108b1 0x1940308312826b 0x5400b818084cf 0x155c1798266802f) (w 0x11dc00b84588303 0x6042a1816909de 0x76c23c84f30986 0x60633b817c802f))) (q (q (w 0x4dc21b8301002d 0x19dc367401783da 0x34c00b846884cf 0xb8c1bd401781ce) (w 0x11a617786ce81cf 0x1144221451f89d6 0x5e00b85248887 0x149a228c6c30625)) (q (w 0xd9c19d452783da 0xab405286a88cb3 0x1252052c4b1094a 0xa2c2294017802e) (w 0x12560b9873a8517 0x1002361c1b304d5 0xc8439c46cf86da 0x127e022849e8e53)))))) (q (q (q (q (q (w 0x1ce60158027055d 0x116239dc64f0545 0x148e29185650a8e 0x114a22bc44b08ad) (w 0xba23a1c53d0ab6 0x17da3a2c4e90926 0xee41a94747860a 0x14003802e8e93)) (q (w 0x4340df812e8e97 0xc1c1e384248e9b 0x5f432782a08e9f 0x662327c1db05de) (w 0xca432847518376 0x1d4e0eb840e8ca3 0xeda3aac0f30675 0xbac18843b787ee))) (q (q (w 0x1d661c284008eaf 0x12ec251c4a30621 0x139225dc2cb01a2 0x4422c475b87f6) (w 0x1cea008c50d0a12 0x86431d817f07b6 0x4cc0a880fe8a13 0x2bc0bf450d825e)) (q (w 0x13ac32e40af81d2 0xd541df811682ff 0x12dc198829e8e77 0x1d76275840d0c9a) (w 0x193a0c8c1ef0321 0x14223afc29700f2 0x2ba284c0e906c6 0x13bc36f40af80f2)))) (q (q (q (w 0x1e4179817d08ee 0xdcc200476183be 0x68c0f586668ec7 0x1d960ef82028ccf) (w 0x110c01b411f823e 0x110e27e8688806f 0x1d9e14b82ef0541 0x1aba3b4c2ef0821)) (q (w 0x1db614b876b859e 0x103c3b7c4eb0915 0x1dc60ac8118881f 0xaba3b9c15301fd) (w 0xdcc3a642af852a 0xbc61f982f08e9b 0x1172285c2990a15 0x1d86179876107be))) (q (q (w 0x1a3a054c0d10151 0xf7431d468f810a 0x67a1eec0e90a12 0x194c1ee45098132) (w 0x18f21eec3630432 0x1e41ee426784ce 0x18ee181830e87bb 0x8c007802d08b1)) (q (w 0x8e0a1813a801f 0x132016c14701fd 0x4431c404d8022 0x50e00886f08277) (w 0x13620a3c0110761 0x4401943b18022 0x136600886328067 0x14a018c0110061))))) (q (q (q (q (w 0x4401740538022 0x1460088050805f 0x1caa319c0110e49 0x443a546398022) (w 0x62c03881428023 0x19e03980668c7b 0x11602284d1074d 0xd4411781130065)) (q (w 0x53c02643a786a6 0xcf40608279029f 0xc9c0c581870676 0x3040a744d182de) (w 0x10620a7c18b030e 0x1dc40cd465387e2 0x13c420646f1833a 0xbbc20644498892))) (q (q (w 0x8fe24f823e89e3 0x127e0c5806f0285 0x1392311c36b0c45 0x85434944e583de) (w 0x1294275829f081a 0x1972349c4fd09f6 0xa7a392c4a509de 0x110a10bc2f7042e)) (q (w 0xb2c17842f78962 0x110e0b6875085e3 0x66a395c1af0ec1 0x59c0ca474b87fe) (w 0x1d8608281988ea3 0x131a3b8c6490cc5 0x2437847758d26 0x1dde0b68143093e)))) (q (q (q (w 0x5b404881b90339 0x9b613684528ef3 0x19f23bdc64d0de5 0x45c1aa467d8602) (w 0x1af60d186bc8efb 0x11c4056868f0245 0x3bc0a1468f88ce 0xbcc379477f8012)) (q (w 0x74c03b81888f03 0x1e160e080e68f07 0x17f23c3c1d50d79 0x1e262f9862105e2) (w 0x19aa319c0050c65 0x141d8466b80ba 0x1e2e02e8003000e 0x37c01146998d32))) (q (q (w 0x37e19681108047 0xd12088c3b50ca5 0xfd40c84345863e 0x91e28d82468323) (w 0x13a28dc7290e65 0x5a43af404f80c2 0x13961f984e48ca7 0x193a052c2cf0149)) (q (w 0xd8c05742cf82d2 0xbe402482fa815f 0xbee0ba84da85f3 0x146a1a2c3f10689) (w 0x6a427244db86ce 0x146e1f8864289cb 0x2ba167c297059d 0x17431940af8362)))))))) (q (q (q (q (q (q (q (w 0x962321c15b0c67 0x31c0b1464f842a 0x96c13a82268e67 0xe405c422784b2) (w 0x1d7e06b8069017a 0x2a603c81af0151 0xb5c06884a308b9 0x17400180108947)) (q (w 0x6a40f586808023 0x16742cd856b0f1b 0x1a8e0d186a28f1f 0x1e4616582ff061d) (w 0x105a3c9c16b0b35 0x1baa0f2c64903ca 0x129437647958d92 0x103434686848f2f))) (q (q (w 0x10341fa86c88f33 0x86c1d2823e8d93 0x130c355840d0c76 0x13ec28084a509d6) (w 0xc0c14682cb09fa 0x844131423f85e6 0x18ee0af8130851b 0x1092355c36506a5)) (q (w 0x3b431a479b8792 0x1e7604b819e8c6b 0xa323cfc37306a5 0x1c007427f84fe) (w 0x45a146c05d0006 0x1ccc1a947a182b6 0x1cce02e819d06aa 0x1e8e135876f0ea5)))) (q (q (q (w 0x53a3d2c29d0135 0x3cc3aa833d04f2 0xf6424347a780ba 0xa6417f83b6890f) (w 0x8ce1198356876f 0x58a026c05d0099 0x17401e416380ba 0xee02e803a807b)) (q (w 0xd2209dc05d0275 0x1740a3434980ba 0x1a8602e86a0828f 0xa003c05d000d) (w 0x174002400380ba 0x18e602e8638800b 0x53a268c05d09a1 0xda434c405d80ba))) (q (q (w 0x44c0828386829f 0x4e609c8004870f 0x4543cd83e70331 0x4f413747a983ea) (w 0x13bc3b2862b0dbe 0x4340ce413d891a 0x18ae337831284df 0x16642d886dd0c11)) (q (w 0xa6c163466f8c22 0xf2400846a18d42 0x3bc0c543c9878e 0x7402380f88ecb) (w 0xcac017401d8286 0xf0c21240f9865a 0x51407f432b880e 0x191a1e1c131025e))))) (q (q (q (q (w 0x75c340848b09d6 0x45431c82c68c8f 0x5b40db826e8c73 0x8f4001803284df) (w 0x6dc37e47ab8476 0x51c1e947ad82da 0x25c14e82c68f5f 0x1ece04b80f88f63)) (q (w 0x812311c3210c45 0x7dc284420583be 0x1ed611d80328a13 0x1ede03c82cf0bad) (w 0x1a82119c3c70465 0x18ba1e3c007046e 0x99a317c375045e 0x7dc003426781ca))) (q (q (w 0xbac22e46a183ea 0x1460b980508f73 0x1eee0ba8173001d 0x1ba20a7c321029d) (w 0xc1c31946e98432 0x1ab61eb86ac8f7b 0xd4a3dec3090f79 0x10923dfc32106d6)) (q (w 0x34401b47c1880e 0x1f0e0768636806f 0x1f1614e8095058d 0x48a1e0c3c10f81) (w 0xe4a091c0e9035a 0x821c9c39507c6 0xb5c2ba439584ea 0xb4c2b947c18bd2)))) (q (q (q (w 0x17d23e0c7c10596 0x1bd23e3c5ff0f02 0xcb41f746f587e2 0x187418185fa8f93) (w 0x188418185fc8f97 0x1f3e0e181868f9b 0x1f462f782950bf5 0x174c2d581d90af9)) (q (w 0x169c38785788fa7 0x2f404147d58b9e 0x1205cc0b90176 0x16f205dc1f703ea) (w 0x186a3ebc3f107ea 0x1c5c36144e189c2 0x17141fc86108d87 0x12c0f347178fae))) (q (q (w 0x82c06c41e78092 0x1b0e36186c68fb3 0x6723edc16d0315 0x1d23eec16d093e) (w 0x83401047df80fa 0x19742e6420d84e2 0x76c0eb859c8fc3 0x1f8e0db87da83b7)) (q (w 0x1f960b7817109b1 0x184e30583b50c25 0x1f8420886eb0ddd 0x15fc16b85f08ddf) (w 0x1e4e0b487928fcf 0x38a028c17500a1 0x55c1cb40e381d6 0x7ac2e44157871e)))))) (q (q (q (q (q (w 0x1e2c06f83b0871f 0xe3e1c785b681bf 0x67a1d8c2f30bd1 0x18cc01883ed021e) (w 0x61a3c5c3ed033e 0x17d20dbc16d036e 0x19742e9472f8e5e 0x76e0ed84108fd3)) (q (w 0x19723f2c3ed0fc9 0xec42fe44f789ee 0x177416a85e88fd7 0x111c199471b8e36) (w 0x66608a8198888f 0x16ea3f6c613082d 0x14a23f7c5cd0d0a 0x16da223c31d088e))) (q (q (w 0x2bc2c0452985e6 0x17942f985970c0e 0x1fce14383cc8fe3 0x1cb23f8c7f10b5d) (w 0xc9c01744f989f2 0x1ec4163872d864a 0x179417985da8feb 0x86c1d183328fef)) (q (w 0xcce0d985268437 0x932293c65d0b8d 0x19402f85590456 0x9360b987608457) (w 0x1d860328061062d 0x16023fcc2950b6d 0x6223fdc56f0cba 0x179205ec0bd017e)))) (q (q (q (w 0x19742e540bf8a4e 0x149a3f5c5fd0fd6 0x1bba293c5e50fee 0x84c02947f785da) (w 0x15b2029c2850502 0xa062db859b08ba 0x15f23adc1eb0eb5 0x17bc2e985ab0152)) (q (w 0x1f8e07987e28ffb 0x17242ce86b10add 0x20060f581d88fff 0xc21f0c44d07c1) (w 0x8642f3480381ba 0x201604f80748bcf 0x2723bfc16f0efd 0x25c378409d864e))) (q (q (w 0x1f4e3e985ee900f 0x622395c6750e55 0x5960b283df0c62 0x15ba318c1cb0801) (w 0xf72404c1a3034a 0xa2412b43dd8362 0x6a43ad42578452 0x15cc340847d02d6)) (q (w 0x6a42f485c90b6e 0xe3c2db85c90ae6 0x1d6e0e580e68d03 0x202e2b781eb0ad9) (w 0xe5a073c1c501cd 0x834011c1570046 0x20240d4856a82af 0x134607784d0841b))))) (q (q (q (q (w 0x20362f083610b25 0x9ae32e876f04d5 0x160c2d881d90bb1 0x15f43e586f88edf) (w 0x17ee3e087d10bf6 0xeac19c81570675 0xeac39a41578646 0x18403182088df3)) (q (w 0x19e15d80668413 0x1d9215dc4150de9 0x7fc10646f582de 0x1c4e1fa8712841b) (w 0x18d2168c2d1076d 0xcb435243b7864e 0x18d614b87b8865b 0x1c02352c3e90fe9))) (q (q (w 0x59c351470187e2 0x1cd617587908d47 0x2a2002c0050519 0xb641ee40a985ae) (w 0x4e0098036851b 0xa2a01bc175100d 0x5422c428b8876 0x77621d81dc87bb)) (q (w 0x4a3b2c1750f39 0x2401b401380c2 0x2c0068176806f 0xbd606882f482ef) (w 0x13ac25b86d102c9 0xbcc27b41658c9a 0x1b46191873e896f 0x4cc09781510235)))) (q (q (q (w 0x11b208dc0f309a2 0x191426f412f82d6 0xb8c1c0840088db 0xb8c1c286308c8b) (w 0x1a1421d80888c63 0x1924261873905e2 0x13bc27484f30962 0xb2c14a86df0976)) (q (w 0x1f0225dc30305e6 0x1e9a39cc71b0f0a 0x4ea39fc37d0386 0x1b52023c04701ea) (w 0x19e207ac29505e6 0xa54341413b875e 0x1d1c07a8576875f 0x173430485bb0c0e))) (q (q (w 0x3cc3e746798596 0x1e4622b845c8d07 0x6720c0c1810821 0x672017c02f0062) (w 0x24426b479d8cd6 0x1f2e0aa813089af 0x89a26ac1a309a9 0x182a107c259041e)) (q (w 0x18cc1e14227901a 0xdf40e1811a8c67 0x15cc0d485b68237 0x72c34547cf8b92) (w 0x1fd60e2868a8fa3 0x96c12c82750101 0xb5416d85728103 0x176c16b857084b3))))))) (q (q (q (q (q (q (w 0x1cac36f425984b2 0xbcc2cd856d04b7 0x136404d86fe8bb7 0x4604c80108137) (w 0x165c2f283df0519 0x16043f885af0c0e 0xbcc12d43df8be6 0x16740b380ae84b7)) (q (w 0x171c2b785890b9a 0xe0c3e840af8b66 0xbcc35987fa89b3 0x7043ce871e8dff) (w 0xb743ac472b8122 0x1d0e28c87428eb3 0x14742a0855f08a5 0x157e0e587108a3b))) (q (q (w 0x6060b381a30301 0x16e23cec6130831 0xb409947f18ff2 0x16cc3b6856e805b) (w 0x200c1aa47f98b96 0xd4c14283548ff7 0xd543218350900f 0x100412a8130901b)) (q (w 0xdcc085835484ab 0xd440ad83cc8217 0x19e42f5415b86aa 0xc40198354879b) (w 0x170c17b82a88063 0x1bdc3e685fd0bae 0x172434485b68067 0x72426245eb8bd2)))) (q (q (q (w 0x17cc16585fc8cf3 0x164c14685e0901f 0xd4a146c6050afa 0xd420a8c15502a2) (w 0xca0aac283050e 0x1b2c20b4033901e 0x135624084d48507 0xb0c20080b30075)) (q (w 0xfa411a82dd041e 0x2f406b40b38642 0x9560e18254841f 0x1722365c1c50989) (w 0x7426947f98ff2 0x6fc39986fc803b 0x364406480f821a 0x204e0b883ee9023))) (q (q (w 0x81240ac1df02f5 0x1e3a0c9c19308fa 0x13d423b844d102a 0x1f2a102c79309de) (w 0x60223ec6330c86 0x6062e085ab03be 0x1f22319c1ad0ad1 0x6c05a478f82e6)) (q (w 0x1f2e03683d28f93 0xc7630a831d0c0d 0x7d40878173033d 0x8ce0868232821f) (w 0x17ca30ac14507a5 0x14a432e46818d02 0xc8440645298b86 0xc84355481586ce))))) (q (q (q (q (w 0x9c157853a8d57 0x4343df42af8056 0x1a84001802e8f7f 0x1ec3f1402f83ee) (w 0x1684387857280f7 0xd421c7c38f0b92 0x63a1b2c32106ca 0x20420c7c1eb0346)) (q (w 0x13bc3a941eb800e 0x1a043e0829f094a 0x1c3e1b587548d43 0x179e2fa85e70c11) (w 0x11340bd811f0321 0x4f427a84770902 0x47e0ef81ef0dbe 0x4f6276868d03b5))) (q (q (w 0xa9c37382ed0da9 0x1826219861c8323 0x12fc1278013062d 0x4e253864d0936) (w 0x93e19083690671 0xf8c37e810d0e65 0xa5c38c43e387ce 0x22604482ac87cf)) (q (w 0x2c4221828f09a5 0xab61b9880e851f 0x17ca24dc2290c9d 0x61a253c2ed05d6) (w 0x193e1f6829b1006 0x17d236ac0910171 0x1cf42d94719852e 0x1c4c399c59b0ada)))) (q (q (q (w 0x13f42818481089a 0x199a389c6130df6 0x135427e46678e4e 0x13b226ac68503de) (w 0x199a393c18d07ea 0x192a333c16703aa 0x54408b473d8706 0x1d21e9c35307a6)) (q (w 0x1f2a3a9c29d012a 0xc11a83bf02a2 0x6140188753101a 0xc84391869501de) (w 0xf3c3aa47538fca 0x1f9610f82e48fc7 0x354408c07f0169 0x23440840d5811a))) (q (q (w 0x2046065865e811b 0x2343f283490132 0x19ec0dd816d017a 0xd5400d804d022e) (w 0x82c10f8221000e 0xefc1de8755008e 0x1e190836d0672 0xd3c08b88110f89)) (q (w 0x36c066408d812a 0x25415b80210092 0x2f43a986ce817b 0xce411a87f5086e) (w 0x1f7a05ec32106da 0x7e405e40cd82e2 0x25431f80cd028e 0xd541dd83bf0f56)))))) (q (q (q (q (q (w 0xc414e843706a6 0x1eba05ec36d0642 0x234066872900da 0x10dc02a809500d6) (w 0x1a540b8873f008e 0x1b614e836d0642 0x17142e1826b0ad9 0x10b4204408d8b66)) (q (w 0x5443e583ad0752 0x20340018643046a 0xa7440980bd00da 0xdb419080310d2a) (w 0x10241d4827a80db 0x25606c805900d6 0x1a6404f81590331 0x10dc03a809501ce))) (q (q (w 0x5c439f836d008e 0xf9421684330642 0x201203ac34f00fa 0x5c403a81bb038a) (w 0xc403e83e500da 0x205203ac36d0642 0xa03ec365077a 0xe1a98807077e)) (q (w 0x1f6413d805900d5 0x51c02683390446 0x10dc03e800300ea 0xc40b8873f008e) (w 0x1ae036832106da 0x88c06c86510811 0x11c0a3804d0672 0x10cc036832106da)))) (q (q (q (w 0x1d60358057085a 0x45c1a983b90811 0x15403a80cd0126 0x5c439f83e500d6) (w 0x10cc190836d0062 0x1e5c260406b885a 0x30c06786810622 0x85412986cf0306)) (q (w 0x18fc1e787230672 0xc841b6843706a6 0x129c17c842d0dce 0x1d607387c10866) (w 0x24e2c181b30c8d 0x25631085d90cde 0x13ac15484130bf9 0x106c27e84fb0962))) (q (q (w 0x163c0d987a2813f 0xfcc2fe85750b96 0x74c1cd8095013e 0x94c0c481e9049e) (w 0x45c33d81bb0cbe 0x36407387c100ea 0x5e41a0805700aa 0xa4c39f832f086e)) (q (w 0x10b4373807300e2 0x5c41f784a700da 0xdb4190803100d6 0x13b203ac2290866) (w 0xce37b80330d26 0x2562ff81910b05 0xcc31085d90b8a 0xb9434c81150d02))))) (q (q (q (q (w 0x1f0406181830cae 0xbe4373832100d2 0x83c3e4409f894e 0x176205ec1c50d96) (w 0x1a040198621012a 0x62c0d081bb011a 0xd3c05e87c1013e 0x10dc11480750006)) (q (w 0x1cc03882930e7e 0x129c036842d0dce 0xc4035817107de 0xe219836d0642) (w 0x18842ec80930b31 0x165c19985d68067 0x3442b940758b02 0xc4403a86930b92))) (q (q (w 0x140428184c3089a 0x39c0e98033083a 0x1ce4010818903d2 0x45c19c81bb0cbe) (w 0xd541d983bf079e 0x10dc024800306ca 0x1cc03882930e7e 0x129c036842d0dce)) (q (w 0xc4035817107de 0xe219836d0642 0xce0b881bb0dad 0xef41df80d90ef9) (w 0x88c13a803307a6 0xc0a3804d0672 0x10cc03583ef00e2 0x5c439f8047086e)))) (q (q (q (w 0x1b4190836d0062 0xc8439d83648007 0x15d435985ca8067 0x8bc36e8032808f) (w 0x13c42fa404d843e 0x13ac32484ed0c42 0x1b9c18884bf097a 0x28405a80cf094e)) (q (w 0x1fc355811700aa 0x6c1cd8147079e 0xc8421b86dd0672 0x10b437b84330016) (w 0x13417283ff0e36 0xca026c36d0006 0xc841b683650fc6 0x1a417c80c28067))) (q (q (w 0x1b3c0e28183030a 0x1a6c2198437009a 0x1aac08b8055028e 0xc841b68339079e) (w 0xc019820b0dba 0xce00180330476 0x1e00183cf000d 0xce40f580d5028d)) (q (w 0x8e408a82e50036 0x1aac1d3823b0416 0x5b440780070cb6 0x2c019867b0376) (w 0xe190836d0006 0x17d439782f30d41 0x1e10a86210bb2 0x13f427887cd09d9))))))))) (q (q (q (q (q (q (q (q (w 0x1bdc23f848109d6 0x170c3d1856c8067 0x13e401986550b66 0xcf400386f70d02) (w 0x1aac08084db0642 0x68421b842d079e 0xdb426881c50376 0x3bc39183ad0736)) (q (w 0x86430340038006 0x1d9c15180078bca 0x13634e85c28067 0x1341b18219088d) (w 0x16fc2c385b50b86 0x17a2026c5b70b76 0x170a034c299052e 0x13602685b303ae))) (q (q (w 0x179c2ec87250f8d 0x177437487ea80d7 0x17f42fb83b10bd2 0xc74097406d8e36) (w 0x8a4328804d0fee 0x13ec25884eb0552 0x13e4181866109fa 0x136036871b0dee)) (q (w 0x18842fa82f300d5 0xdb421b8433009a 0x1374135404d8006 0x17f41d885ff0b96) (w 0x1fe43b5852880e3 0x13f427d84b109d6 0x1ce34083030cc2 0x1e340b5875d0915)))) (q (q (q (w 0x18842ec85c505e6 0x1bdc03883cd00e6 0x1c634087c109f2 0x15d42c08303096d) (w 0x1a0403885830ade 0x1a402686cb0dee 0x13621984370006 0x1c625884fd0e4d)) (q (w 0x15cc2fa87cf04d5 0x1b6433140738b92 0x188406882d70602 0x16042eb85c30be6) (w 0x1374253826a80eb 0x13da049c36d0fea 0x15b41fa80958602 0x129c1b687f50126))) (q (q (w 0x1ae2049c437026e 0xa7c18b85e70512 0x13bc27984a50986 0x34414b865d0bea) (w 0x17d42c182d7013f 0x129c03a80930bb2 0x1fd401d8003086e 0x10cc026c36d009a)) (q (w 0x12c438484e480eb 0x24e34284fd0902 0x129a050c6210f9a 0x1bc00e40bd8866) (w 0x1c4357401d89a6 0x1be14c856f0b66 0xc4434480d10ad9 0x198a038c4c109fa))))) (q (q (q (q (w 0x13bc0ee40c38cda 0x33e1f984f6819b 0x1e0414a833102c9 0x1a24252857309f6) (w 0x63403880930f32 0x3d42fa407187f6 0x1762038c0710b06 0x1be0c6807100de)) (q (w 0x1bc2c080a10bad 0x1be153818d079a 0x62413784a90295 0x1dc04282290fb6) (w 0x12c43548789090a 0xfcc18884c1094a 0x17cc31080d102da 0xa9c2c085d70b86))) (q (q (w 0x197c06e801c80e3 0x7a40c386fd0886 0x5b4208866103a6 0x12f432484bf09d6) (w 0x24e0bf84be803b 0x33c2c140a1817a 0x1c4050831101a2 0x10cc36782c900de)) (q (w 0x10dc00180bd085a 0x29406640a186da 0x17241f9801d0622 0x144c2b785b30bb2) (w 0x1bc03880a10a6a 0x10b421986cf0592 0xdb421b8003017a 0x8643bd84ae803b)))) (q (q (q (w 0x1f8427b85c9090a 0x1bbc3288229017e 0xb24219801d0d96 0x10dc00180bd0d9e) (w 0x13a037c3f306da 0xa9c157808903de 0xa3a027c31107e6 0x17ac0b6865f0dfa)) (q (w 0x198421d81e9009e 0x13cc25886490986 0xa9c03784ef09d2 0x1b3c164801d0146) (w 0x1ac21b8003017a 0xc21680bd086e 0x13e00e86cb054e 0xfcc379844f0941))) (q (q (w 0x175c2f98621000e 0x10dc00e86cb009e 0xc219842d017a 0x192435686c6800f) (w 0xc4426084bd094a 0xb742c085e501a2 0x188430385fd0fea 0x1f8200ec2c90bae)) (q (w 0x13e2e6857705ea 0x171c2b882f50a4d 0xb74376804f0432 0x1c00e82c90fea) (w 0x2f4367842d0866 0x1ae1b684370006 0x130c03686cb008d 0x1fac27b84f307ae)))))) (q (q (q (q (q (w 0x74164806b0b96 0x1b3c2168433000e 0xdb421b8003017a 0x14d428981dc80d7) (w 0x13bc3f587f50dfe 0x1ac32684a5097e 0x10cc003801d0592 0xc05e86cf085a)) (q (w 0xc42035c36d086e 0x160c036c0d10126 0x1ac2ec85ff0fea 0x10cc003801d0592) (w 0xc05e86cf085a 0x15ca00ec36d086e 0x17cc2f487f500da 0x10dc003801d0b92))) (q (q (w 0xdb436782c9017a 0xc0431040078866 0x81c086863a803b 0x13d40d9844d0b1a) (w 0x7b40eb826b01a2 0x17cc03985730cba 0x160a035c5c90bea 0x1ac18085d9013e)) (q (w 0x743fa82dd007a 0x10cc16480070dce 0xdb421b86cf085a 0x132003c0bd0006) (w 0x102c00381c30376 0x4fc136404d885a 0xa5c3b4840d053e 0x1c42035c4eb0c9a)))) (q (q (q (w 0xedc008406d837e 0x1d94018817303f6 0xdac19088070f7e 0x46311823b021a) (w 0xc8432d87a106a9 0x9bc3d9880e8063 0x83a037c37302da 0x5b435f871f018a)) (q (w 0x6ec03a4071838a 0xc042514073800e 0x324406407585d6 0x5b43d34089857a) (w 0x27e33f84008127 0xbc2050c1c3000d 0x1572051c08705ee 0x4b2052c2eb052e))) (q (q (w 0x52407f40bd8282 0x31613e8080817f 0x17e42f680a30b79 0x622051c5790c22) (w 0x8642b840cd8376 0xa43a88532819f 0xe3417440d5804e 0xf6c27584b5081a)) (q (w 0x8ec02840d985da 0x188c0b180c7033a 0x463df8011021a 0x7d40fb82330009) (w 0x36e06e811680a3 0x1d2207ac1b90e3d 0x4341b781158652 0x50606584c8822f))))) (q (q (q (q (w 0x19aa0a5c29b001d 0x5063da83590282 0x20320a8c3ed0c79 0x22415f415582aa) (w 0x2f407140898586 0x15423e40bd81d6 0x9fc1c940e38786 0x5663a286a681d7)) (q (w 0xa5c16c821708a5 0xcec13c805c82ff 0x127a02ec3210d36 0x1f6c02e86f10162) (w 0x1d9a02ec4d102da 0x1b22058c4f10cea 0x59c3c841838602 0x17441fc8185863e))) (q (q (w 0x18120c4c5cf0b66 0xf20c6c5e10a2e 0xfc430541918eb2 0xcc3c187688333) (w 0x130425f84a509d6 0x57412a83568067 0x31c07881fd0ee6 0x9bc3d6810d093e)) (q (w 0x1c365838502da 0x15c0b08080818f 0x2e4121800b0ebe 0x3c61718039070a) (w 0x98a0a5c29d0295 0xa6c1c8839904e6 0xd3419d415d87d2 0x2600680091006)))) (q (q (q (w 0x58619183a90e29 0x3a0dcc2510729 0x55a0b7c16f02e2 0x15c3d24157880a) (w 0x31404082bf058a 0x316202845e8103 0x4cc0a480f30a19 0xc840e180f30e1e)) (q (w 0x33e06785728293 0x14a09dc3790275 0x3c002814f043e 0x139c143808880a7) (w 0x22616e8371046a 0x15e20a7c6b30b39 0x1ccc2e241718946 0x77614b8572838b))) (q (q (w 0x15aa017c0bb005d 0x15dc2b4856f0972 0x7b623380ac83d7 0x7e62ec83f30b95) (w 0x1fca0fec4330ba5 0x13e43e9420f8f7a 0x10d42138433042f 0x18dc07987d1021a)) (q (w 0x8d4190837d0476 0xe3c33486ba821b 0x8862e485a103aa 0x13e43b7862d0389) (w 0x11d424584730c92 0x8ce11083b3084e 0x8e62b687870ad5 0x1ffc11c86b10b55))))))) (q (q (q (q (q (q (w 0x6fc11087930466 0x1b8401e80e30342 0x394079810d047a 0x8d4190823b0c6e) (w 0x436219837d0fa2 0xfbc02b840302b5 0x85a0adc1770522 0x56c00787c50792)) (q (w 0x55c0a4820f058e 0x9040a58089007a 0xd5432d810b0c46 0xdf43e88433021a) (w 0x169a085c321086a 0x185a086c5790f72 0xbac2518301084e 0x17442bd85a9052e))) (q (q (w 0x56e21386088293 0x56c18084a30ba5 0x5de219829705d6 0x642107c4330bdd) (w 0xdf43e8811b0386 0x1f5414b851a8323 0x140c160844d05fa 0x1c4c0a4879d010a)) (q (w 0x1d640d082dd0f26 0x109c27c815b0fae 0x9fc04042218866 0xce409580230446) (w 0x101419183ab0df2 0x1f443ac82dd0442 0x83c219843506fa 0x85a011c10b0322)))) (q (q (q (w 0x16aa095c433082a 0x2963c9857d014a 0x83610688090b39 0x18d414b83f908ad) (w 0x85e2b7859d0b9e 0x7541fc83e10405 0x20040ee85791016 0xc640af82170b56)) (q (w 0x2940728637025a 0x10cc14e8023007a 0x644106820f0f26 0xdf43e884350216) (w 0x115418f810c8047 0x1bec14984fd094a 0x56c11087d70c26 0x3b437c86370292))) (q (q (w 0x10d41be87d1064e 0x64410787930866 0x8c2e040a58216 0x8e21980a5001e) (w 0x54c24a8765001d 0x1d6401e81310786 0x8c3e88433037e 0x1d5a011c43506fa)) (q (w 0x15f42f7830101a2 0x106428081fd0986 0x10d41be87d10c26 0x1b416484330216) (w 0x7a40a58175018a 0x8c082800f05f6 0x109c219861d037e 0x182c1f8861c814b))))) (q (q (q (q (w 0x10cc0858427014a 0x16c41758184814b 0x17d42c187190c2e 0x1f4421387170b8a) (w 0x42c052819106fa 0x2940c8812a818b 0x10d41be87d10216 0x43619387c281db)) (q (w 0x55a062c0ed0189 0xdf437c81290eb2 0x5dc2d340238046 0x8c06285790bda) (w 0xdf43e880a50322 0x24a011c10b086a 0x2961be811b0386 0xf405281770b55))) (q (q (w 0x8c192837d0fa2 0x15f421a84330216 0x17bc1be87d10866 0x32404d40a58866) (w 0x8b40df82bf0586 0x34005875905ba 0x1f4401180a50536 0xacc1a8400b86fa)) (q (w 0x7aa006c3e907fa 0x83412c85ef0ca6 0x129423b82810b56 0xf7c011c1db09de) (w 0x10bc14981cd0cae 0x3421384a7085a 0x8f4196400d8846 0x41c3cf409b8176)))) (q (q (q (w 0xfa4211809b001a 0x8143f4400d8296 0x4b407285d30c36 0x1d8c3cd81a101fe) (w 0x203c05e82b30572 0xfa41b98241020e 0x10bc01e814b07da 0x3421384a7085a)) (q (w 0x12940c6409b87ca 0x13842f7840d09de 0x2961ef84a70782 0xae4184842101bd) (w 0x2f614e829b07d2 0x195c31b82b30ff5 0xfa40e680a506ce 0x109c217829d0536))) (q (q (w 0x1d3c05e809b085a 0x142204dc3e5001a 0x1e6c002809b0226 0xf94006874f017a) (w 0xb12006c14b07da 0xfc32180990e96 0xb1204dc29b07da 0x1ff2052c3ff032e)) (q (w 0x174c36f84ef08ce 0x21430d85ab04b2 0xa14052819b017b 0x129c21283ed0136) (w 0x10b4217800d084e 0x2f40cf409b87ca 0x109c21684a70136 0x1e2a04dc42f07da)))))) (q (q (q (q (q (w 0x26c184830700ce 0x572033c29d0536 0x26e0a583e50272 0x17bc2be84a30311) (w 0x1084253809b0b56 0xc2417e8293084e 0x19c216842f001a 0x1e40c081888137)) (q (w 0x129c2d585ef0afa 0x10b41e280a58c36 0x1af414040bd884e 0x1b7c27784a508ee) (w 0x18dc01140c583be 0x186c2d580c501ca 0x3942ae4023894e 0x2bc0d881670c6e))) (q (q (w 0x15bc2ce85890b66 0x8e25380230b92 0x3fc1cb804b04c5 0x200c0708133017e) (w 0x2f41e5802301c6 0x109c01e83ff07fa 0x1edc2ce4023885a 0x17ca057c5c90ade)) (q (w 0x16042e185af1002 0x1a8c05740bd8bae 0x16ac1fc8259041a 0x13bc25284810502) (w 0xb1404280bd03b6 0x10b4253860b0046 0xfc04d8425084e 0x52c1f2829307d2)))) (q (q (q (w 0x34217829d0536 0x10b4052402380ce 0x8c183832b084e 0x34217829300ce) (w 0x172422e856e801b 0x10b40f487d28047 0x1612006c42f001a 0x162201fc59d0366)) (q (w 0xfe01f81b1035e 0xfc2b786330ad5 0xfb41f482ac807f 0xa7c067857680cf) (w 0x104204dc25908ba 0x1294275817f03c2 0xc040a784c1097e 0x167c2d885af05ae))) (q (q (w 0x143c2ce856b0b42 0x296253854f0a62 0x2be25284ef03b5 0x99a05ec433094e) (w 0xddc0868637007e 0x29425380bd0136 0x74251403f8866 0x129c01f85d70b02)) (q (w 0x1b7a00ec433014a 0x17d418085f305ea 0x96400e85c90ae6 0x10dc21980a5094e) (w 0x52c14d829307d2 0x1d42f7401d801a 0xa4c30e85d30afa 0x742d5800d003a))))) (q (q (q (q (w 0x1d61be810c807f 0x105c3f6839b0dc5 0xbac305819904be 0xacc3b140a58602) (w 0x178205ec14b0482 0x97405e8605014a 0x1284324849305d2 0xfa40e380750136)) (q (w 0xa6c0a583e50526 0x1d618082eb04b2 0x157438e80e50c6d 0x6c400b83d907e2) (w 0xbac14685710b16 0x1c14348860a814b 0x5c1fa83f10b82 0x6c401a80ab010a))) (q (q (w 0x18d4255846b0b26 0x964052857d00f2 0x7fc1f683e900ea 0x3400e85ab007e) (w 0x17bc149814b0536 0x7430e403f803a 0x47a006c00d007e 0x1b5200ec167035a)) (q (w 0xfe170829d0382 0x70401f84d70035 0x36006814b07da 0x1aba01fc3f50b81) (w 0x135203ac3150d9a 0x6fc3b140a587ea 0x1a7c0a280fc817b 0x1d643c7803d0e9a)))) (q (q (q (w 0x2fe1b981bf07c6 0x52c044c0890ce1 0x31611a80b30952 0x121a064c1c10989) (w 0x33e0ef86df0cee 0xaf40fd40df85da 0x5d40a040e18f6a 0x32c395816302e6)) (q (w 0xb84312823d0e42 0x38617d80e081c7 0x32c07183eb0e55 0x1c84312823d01c2) (w 0x52a065c1c105c2 0x24406583ed0d22 0x22c07c40cb8382 0x38617681828117))) (q (q (w 0x6c01b80710171 0x138a01bc0910382 0x16ca05cc61d0602 0x13742b785890356) (w 0x3b61bd800c81c7 0x5f423d844b0c69 0x6bc03c81d502d2 0xb3c0d8859481f3)) (q (w 0x10ac0f9861f049a 0x1f9c03c80f90baa 0x3b42bf85f10b5a 0xad40a580910efe) (w 0x36112800c81db 0xb140ec82df0afd 0x18da07ec5d50462 0x17c42d680fd070e)))))))) (q (q (q (q (q (q (q (w 0x62c0f18429001a 0xa6c40183e90182 0x2ec0f981e9053a 0x52c08787bd0336) (w 0x3061f680ed033a 0x841c383d1067d 0x3f42d640218c6e 0x61c00680210be2)) (q (w 0x200c1f480490182 0x2ec0f981e90536 0x6740a5810f0f7a 0xfb4076819b053a) (w 0x175407c857e8093 0x6a060c5f10b5a 0x30405a80b705be 0x414006808301ae))) (q (q (w 0x1240fb829d03e6 0xfb4076819d0336 0xb7c162400d8296 0x10a40f340498462) (w 0x6c0388021070e 0x54432784d10092 0x7cc05d87bd001a 0x66c08781051006)) (q (w 0x52c14d80ed033a 0x361f483ed053a 0x1fc0a381e70e61 0x13441c38403030e) (w 0xc9c04e80ef0dea 0x1ec007401b82da 0x18e4170801b0232 0x19ac3de82c10092)))) (q (q (q (w 0x7cc0fb81f5078e 0x3407a80910ef2 0xff4016401b82da 0x3cc0c382e7085a) (w 0x6d416086390de2 0x15c3bf816d001a 0x8600d803d00b2 0xf2432d83650c31)) (q (w 0x3c07982370232 0x5b40108097093e 0x16402b801b0efe 0x50c07981188043) (w 0x8c435287b100a6 0x3402b80590042 0x8600d877f02da 0x42424f802f0335))) (q (q (w 0x18e2016c16d01e6 0x127c3bb819b03ee 0x7dc335402f82da 0x99409d8618807b) (w 0x894116821f0426 0x101c00d877f001e 0x3417d872d0dca 0x8401e816d0336)) (q (w 0x3440d9868e801f 0xd43f485d309de 0x18642c985e1085e 0x186c176816d044e) (w 0x15f400686e50806 0x66c17d872d0036 0x12600d825902da 0xd8401a868f09dd))))) (q (q (q (q (w 0x187c32e80d10366 0x18342ca857f0bc6 0x10c421684a70baa 0x100c00782590092) (w 0x1cb400286e50f52 0xf40cd82fb0132 0x84016802f01ca 0x1600d816d001a)) (q (w 0xbec396841f0dc9 0xc24183866b0336 0x160b6800d000a 0x3d2006c62f0f75) (w 0x284039400f82da 0x860b4818e8037 0x4ba016c3f90881 0x68c333402f87ea))) (q (q (w 0x1261698074807b 0xda029c1670325 0x6fc04f40378196 0xbfc36982d080af) (w 0xde170803680b3 0x20401d81c70ec5 0x42038c2dd046a 0x1bc05f4011837e)) (q (w 0x1ce1b886c080df 0x1d61d0839d0e85 0x1d430183a50a39 0xfa4313814a80f7) (w 0x23c045815480ff 0x1fe03f82c3057e 0x1c2a003c1bb000d 0xe7c301408187e6)))) (q (q (q (w 0x1dc427440838746 0x1ee041807a8117 0x332035c2ef00d5 0xf3c370408382da) (w 0x9dc19e833901ba 0x1be008806e811f 0x1a2a048c1d30d05 0x37413b40978392)) (q (w 0x3437e4099867a 0x2b2006c051037e 0x20a028c0d10366 0x39419a408380ee) (w 0xc3c12b8484813b 0x27e37982cb042a 0x22411a84a90295 0x13f425885fa8113))) (q (q (w 0xe8c224821a8143 0x16ec3b685f6816b 0x13b205bc7470aee 0x27a05dc7e90d1a) (w 0x147c2ab409f85c6 0x3062758686817f 0x112066c4eb08f1 0x82c1a540d784d2)) (q (w 0x10e2076c211079e 0xdb42b040ef8036 0x10cc2b140f58ac6 0x9fc32840f98ac2) (w 0x4d41dc839304e2 0x158207ec33701ea 0x10f407a80fd0da2 0x3ac1ab40fd823a)))))) (q (q (q (q (q (w 0x12c0a685610772 0x3f407d801f01ba 0x7e07a811d087a 0x158a025c0f50229) (w 0x4840d68553086e 0x3a6074806300be 0x40407480bf08dd 0x153c07c85650096)) (q (w 0x2fe066846e8097 0x12c2ad83a90e45 0x82200fc561003e 0x1342b0404b83ae) (w 0x158c07c8565003e 0xb241768760803f 0x10cc026856481d3 0x1582075c5630ac2))) (q (q (w 0xc8432c40f58866 0x3ee021839b00ea 0x77c0d6840f0411 0x3fe21b856081fb) (w 0x3ec07e81058aa6 0x153c02080430a3a 0x1592075c01f01d6 0x158c07580f581ea)) (q (w 0xeec3ba856681d7 0xb2c14a83210766 0x185407b40fb85e6 0x26406e83370372) (w 0x15942ab80fb06a6 0x4742b184330006 0x8bc1b480eb0642 0x2662b082350ab2)))) (q (q (q (w 0x3ec06d80890ab1 0xd542b2855700aa 0xc84219807d0cb6 0x26409a856306d2) (w 0x159202ac0eb023a 0xc2a03ec433017e 0x5ec12586df07b2 0x11dc24c84eb0c92)) (q (w 0x824246848b0912 0x154c19c81df042a 0x17c0328437079e 0x10cc2b283670642) (w 0x8a41d980030a9e 0x48408086e106aa 0x1554190806300be 0x266216856706ce))) (q (q (w 0x6b405fc4370aa5 0x26206dc0030a9e 0xc2a7805500fa 0x158c06d80eb01ca) (w 0x3f42a740558ac2 0x159421b804d0aa6 0x10cc2b280750866 0x10c02a851d0ac2)) (q (w 0x7e2b1801f0082 0x6b410480c10915 0xb34115405583be 0x15542ab80758ab2) (w 0x29c2a586450ef2 0x18fc0c5808500ee 0x40c2a8816d0376 0x49c09280e50202))))) (q (q (q (q (w 0x91c031805f00c2 0x153c0208043003e 0x1de24c847108ce 0x1760dd805d0cf5) (w 0x1742a881ef0221 0x91c08e81610a3a 0x1760208043003e 0x3942a881030241)) (q (w 0x10b42b3805d0cf6 0xd6c1af855b01d2 0x11c432484c300ee 0x17c2468489091e) (w 0x10c00f824700c6 0x12c02a854f0082 0x7a400780748097 0x13d424c844d040e))) (q (q (w 0x155c0eb876909de 0x1544322855506c2 0x6840d981a70a96 0x18402a854f0096) (w 0x10c00f824700c6 0xa5c019400f8082 0x158400780be803f 0x1042007c56301ea)) (q (w 0x19418082ed08a2 0x1a5c0b7403380c2 0xdfc079818707d6 0x158c21685608097) (w 0x1c3433040558ace 0x176030806505fe 0x155c077825b0a9d 0x10542b182e10a96)))) (q (q (q (w 0x17e0ff856500aa 0x192c2a781df0065 0x15342b1837300be 0x15407c8565001e) (w 0x14a019c563020a 0xc6438340538346 0xecc25884550102 0xb2c39a862b0982)) (q (w 0x18403282ef060a 0x3c2a6856306e6 0x3e42b2805507e6 0xcc2ac829502ce) (w 0x7b4260405f8aae 0x3a406684be80c7 0x154405e80f90aca 0x158c007854d00be))) (q (q (w 0x1eb40f8855080bf 0x192c164805d03d2 0xcc2ac805f0a9e 0x3c2a6856306e6) (w 0x3fc2b1403380aa 0xb54009851680ab 0xd74007806505d6 0x1040218033048e)) (q (w 0x1d642a640138432 0x159202ec563001e 0x12fc00584eb0cba 0xb5400987610ab6) (w 0x155c175805d0aaa 0x154c2b1800f0a9a 0x1e401e401380aa 0x153c2a585510aae))))))) (q (q (q (q (q (q (w 0x4c0e181cb037e 0x153403080550aa6 0x3c2009c563001e 0x1994217842d0e82) (w 0x13042aa84b105c6 0xbfc165873500b2 0x15641fb806100ca 0x10402182470026)) (q (w 0xbbc007854d0396 0x3e42b285630066 0x121201ec54b0aae 0xb8c01c87810936) (w 0x155425284b1070a 0xb2c39a80590982 0x3c2a6806100ca 0x104021824707ee))) (q (q (w 0x155c07c856505de 0x152c01e8567060a 0x4c2ac85630066 0x74c041854e801f) (w 0x155c208863507ce 0x130425f84a509d6 0xbb418982d30aa2 0x19414c82ff0092)) (q (w 0x4c2ac856300c2 0x3e00780f90aca 0x35a009c4330a85 0x1a9c20882e9027e) (w 0x1414019c00f05da 0x16c25784b509d6 0x150c21985470052 0xc1415884b3099e)))) (q (q (q (w 0xfdc14c80270056 0xe941d1830c8073 0xbb417480390d4e 0x14142a184330a8e) (w 0x16c25784b509d6 0xc1415884b3099e 0xa414c83f7004e 0x12a01cc5450056)) (q (w 0x10b42a1403d83a6 0xe42a485450083 0x3cc00287dc8073 0xdf43e881910386) (w 0x129431a8538800b 0x1429886df09de 0xd04217853505da 0x1f44296800b0a8e))) (q (q (w 0x1601c853b06fa 0xdf43e8825b0a59 0x10e29c800b0a8e 0x12629a84370a85) (w 0x10e01c853b0086 0x150418083b50505 0x6dc176832303a6 0x6440e180f30126)) (q (w 0x15241f880430a62 0x2c1be8547000a 0x1601c853b0682 0x150c21b86c30a69) (w 0x1fd429680050a5e 0x2e18080390a76 0x2e00583770a85 0x2c021c0410a91))))) (q (q (q (q (w 0x2c1f880428017 0x2c00985468017 0xfc420a80168017 0x16021800b000a) (w 0xfc426784ff0921 0xb74332400b8a92 0xd741af85370a5e 0x10dc29a800b068e)) (q (w 0xa401585310a86 0x1429e80390a76 0x2e020854907e2 0x14cc06881ef00a5) (w 0x1adc31881bf0a5a 0xd741af85370a5e 0xe429d802706b6 0x304265401787e2))) (q (q (w 0xa40158017068e 0x14d42a3854907e2 0x1429e8433086e 0x15142a1800b0082) (w 0x14c40018134800b 0xc2a1400b8c6a 0x14005853e8007 0x14001853e8017)) (q (w 0x14cc008852e8007 0x1e405581a50362 0x12ac23580030a62 0xb2401280270016) (w 0xd9c345852d0a72 0x2e002853f0cae 0x1b7c27784810041 0x14c401480270a6a)))) (q (q (q (w 0x10bc17685330006 0x10dc3318534802f 0x35424084fd0a86 0x14c400b854907ea) (w 0x14cc00581a10006 0xc040528530802f 0x10d42a485350006 0x151c2998027084e)) (q (w 0x3342a34017802e 0x14423285430866 0x14dc012802705b6 0x14bc1b383210112) (w 0x14fc065852d0022 0x14d40dd8531000a 0x2e0058017037a 0xdc433c807300e1))) (q (q (w 0xd8c35c85368023 0x14bc29581230512 0x32c05e852d0076 0x13cc29984710986) (w 0xc0436f80a509de 0xa4012802705da 0x2c29e80050a7e 0x1342a485350a62)) (q (w 0x14fc2a1842d086e 0x14c2005c547000a 0x10dc026853504b6 0x14e4002853f0a86) (w 0x2c170852d0a8e 0xfcc25d400b8026 0x10cc21685470a92 0x14e4005853b0a86)))))) (q (q (q (q (q (w 0xe02480030a62 0x12b4009c2ff0555 0x10cc2a387810942 0xa54013802b0a86) (w 0x864005853b059a 0xe29c80030a7a 0x9c05480c90a59 0xc29b80050a7e)) (q (w 0x31a00bc53908c6 0x14b4028852f001a 0x5c29886cb0376 0x14ec01280270596) (w 0xc29b83710016 0x7fc23180050a7e 0xb4c056400d8a72 0x9401380d10352))) (q (q (w 0x86013850a802f 0x116c01082cb0a71 0x59c0d181950906 0x5c29686cb0a62) (w 0x9c006853307f6 0x14ec002853f0052 0x118c00185370016 0xb2c00940038092)) (q (w 0xc2568539052a 0x9c015800b0a76 0x8d416f807e8007 0xc2a2400586ea) (w 0x2e00784590007 0x162c2e3801d0b69 0xc2cf85e50a2a 0x1cdc0ac400d801e)))) (q (q (q (w 0xbbc1a180b504c2 0x3c001831b060a 0x4c1ee83ae8027 0x131c3808445093a) (w 0x3c001830505de 0xc00786288027 0x76001843e802f 0x792010c0030515)) (q (w 0x8fa012c003001e 0x3c0354027801e 0x3c02240038006 0xb4c236850a801f) (w 0x1ec2064029810e 0xe6190808e8057 0x173a01dc4330269 0x183c2bc85910d86))) (q (q (w 0xb60d5802c8083 0x1e14170806d006d 0x11621b81348087 0x126373842d0269) (w 0x13634581c90871 0x188c03380ed0f75 0x146190880f0ce6 0x148a008c0110871)) (q (w 0x11421c403b8076 0x22c2ed40538816 0x1560bc82f30dbe 0x1e4420b838b0065) (w 0x2c4324849309de 0x1284252816707ea 0x144c2d982d700f2 0xc0402a856f0046))))) (w 0xcbc29282f3052e 0x47 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224855228514308),(1,1878069769996509188),(2,1040449724912836761),(3,1121528813870047413),(4,72242025625634307268993187),(5,4),(6,5111662454171089866029998063452232),(7,4021867644609865547780),(8,628949711471168440912777502921),(9,519972560685220443150815394575298629091332),(11,392),(13,1144051210724892853),(14,3219460),(15,58657297045790644107158526577523490901),(16,106390084235492543145803780),(17,628942758044515580176929300533),(18,15237582626915066101854),(19,948300458099523999769209511940),(20,4686004471161141256217),(21,1711496516563083356),(22,93695551328666362029875225),(23,572011035054719031),(24,616564265785084220624243851426),(25,940939006552449129316725964804),(27,75263565271787852105318553),(28,616566985905080865929930637480),(29,2039932),(30,8449514110451293954109),(31,131953610186871),(32,5111736730572930353889097984819294),(33,9187509991232410935449),(34,2040001),(35,871574472272491419320879611990),(36,16711860319),(37,8449514112650518634665),(38,76776087826070366389461145),(39,564558691961848110897401921624),(40,75264524646616316641730729),(41,139654688800893),(43,76776087826057169565311145),(49,106690950460167170545598472),(51,1121523314969731241),(52,1753171),(55,75264155635162100826185880),(61,128658162294893),(68,75264192600716640523985079),(70,628949709367978364292469030966),(72,9187509972539773624381),(74,572025880072388673),(75,1121523864994062489),(77,841868142865158848004783489077),(78,3346855106659689900535859148111940),(79,3925396717716578232043470572883686875047059541),(80,14131350006722626764952),(81,76775276011673245004382273),(87,1535833038130225244),(89,75264192600717190279798952),(91,846819903538944344145236099157),(92,210023768522934),(93,594269254011510902862314717276),(97,194072325660727),(98,75264192600710592270360744),(100,1121523314298642585),(101,1121523315238166681),(102,27985420341),(103,37783322642960848844660777),(105,248),(108,1878069771271692382),(111,4612222002312744706089),(112,572025879535648823),(113,864791195288797241),(115,1121522214786998425),(139,1085496718316200105),(154,240),(155,1572928),(158,475423987851778383604223819868),(178,69289741691827889289512570728919769170),(184,4665330573442903755548238945984565),(200,75264118804727096902328489),(226,96723437379950974522818614),(232,9187550532427432255689),(237,1711473423597674588),(252,1144031965982154816),(270,1459221259950293061),(274,1121522215726686392),(290,12986931216838931570757),(300,13423018073),(320,102765410092817812111900726),(349,126458199531639),(418,13208440772759567261766),(554,1896080320886358066),(560,84),(564,208915598581813),(576,3449143),(593,28413151344704400828833817),(594,3449173),(600,3449175),(602,3416411),(609,3514721),(614,3449191),(616,1044961019980849315),(620,1121528812796190873),(623,210015244501047),(625,1720507011265716318),(629,3416445),(630,14094177263506634489950),(635,4686036009553142448193),(636,139650863120447),(643,14094348405793723768926),(651,1531279404817883209),(656,1144039664039944292),(658,2080894),(687,1121522215793533081),(792,136902687924377),(800,186922882998277),(805,1121523865061073065),(806,3416405),(808,1085496718383702214),(817,210015244263479),(829,1121523865061089461),(830,1585336896212107344),(837,1121523864993988761),(841,7768737351596159853078724267909202),(854,102763085447247168528883785),(858,12986931216839736827929),(859,1121523864994128056),(866,4612109407375801679904),(877,12544673229832528240722),(879,1711436584052072501),(885,1711436585059000412),(888,69520023853916902279889046),(891,139652339515511),(897,38386863157014935160414233),(907,139653413257335),(909,14362935385),(916,1071983720276877513),(926,1121528812863398057),(940,1121514518205628585),(941,1121522214786900121),(948,208915598581820),(955,69520023853918551547347096),(970,314474553264276603171202908252),(992,14362542169),(1000,1121523864993865881),(1003,126456052047991),(1015,115460828353285890276884574),(1016,117659958665270),(1018,1121523864993964185)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1866953,get4 s1866953 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1866953 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x1a402487030b95 0x167416b801b0322 0x10dc292856f0b66 0x15ac0e1804a80ab) (w 0x130c3b486b503a6 0x198c27d850109d6 0x12e3ad82f30602 0x3440e1803d0d89)) (q (w 0x12c2b6859b05ae 0x10dc01180550602 0x1494179875b00a6 0x16e401380128047) (w 0x4e14b85110b76 0x12c40b2831b016d 0x4c33184fd09f6 0x1c5c14b82f30146))) (q (q (w 0x16cc01485ca8027 0xb2416e80130ade 0x6c32581c30e2e 0xc043188023070a) (w 0x30c35a40138a4a 0xc042b5859b0b3a 0x8c00984388047 0x18c429282f30816)) (q (w 0x1adc05080b88027 0xe140098437038e 0x27c2dc40138c62 0x1bdc26f87f10502) (w 0x5e41c282f30092 0x33427d84bf095e 0x149423484ef094a 0x138c29240238026)))) (q (q (q (w 0x141c00281c48053 0x149426f8029086e 0x122c27d80230602 0x4c0bc8525019a) (w 0xbcc00d813c800b 0x1bdc05d86f70a4a 0x4e29282f30092 0x16cc2df80df0f29)) (q (w 0x3842cd85870b76 0x6c1d9807b0602 0x8d400881d10ca2 0x102c00982dd0166) (w 0xdc4002852505e6 0xd541e780088023 0xdc411a87290062 0x1bdc09e40098642))) (q (q (w 0x4d400d80090092 0x1429282f30022 0x1fd409e4009808a 0x1c5c17984370023) (w 0x4d41c085250602 0x102c179808c8027 0x4c09a843701c6 0xc6c01780050012)) (q (w 0x8e2928301052e 0x102c01184370081 0x4d429283010e2e 0x8e00280090026) (w 0xc041798437009d 0x4c011857705ae 0x4e00481350a4a 0x15bc2c484810059))))) (q (q (q (q (w 0x10427b816b09fa 0x1c5c17984ed09f2 0x1400485250602 0xbcc046840b008a) (w 0x8940d0840b008a 0x1b7c2d940058026 0x4400240138b36 0xc0438b82f3008a)) (q (w 0x2409a83810a4a 0xbcc073813c800b 0x4629283010e2e 0x13ec25286410005) (w 0x443e0850709fa 0x1400485250602 0x1732001c135086e 0x172c2e78513004e))) (q (q (w 0xc02284ed09ee 0x2438b8301000a 0x3a001c52505e6 0x13dc2e340058a32) (w 0xba413480050a2e 0x13f425282970602 0x1044206813f096a 0x13ec275802b0712)) (q (w 0x4a002c2f30a4a 0xfd43eb80098036 0x13ec2758005007e 0x145a002c52505e6) (w 0x198c01285c70942 0x1702007c30107ea 0xbcc375800f0012 0x171a004c3410a4a)))) (q (q (q (w 0x82007c5b50cc6 0x1c5c20d82010a26 0x10342088009027e 0x129425f84ef0622) (w 0x3c16a85170c9a 0x149417983010fde 0x160228003000a 0x6c14084d90071)) (q (w 0xb5414f82150b82 0xbcc1fa86f70b6a 0xd9c29282970006 0x144400e4009800a) (w 0x1494180801709be 0x3640e78454801f 0x104419780190066 0x13ac1808297096a))) (q (q (w 0x32008c2f30a4a 0x9642af80970fea 0xa7c16482d50e36 0xbcc20583770022) (w 0xa5c00280030a4a 0x3c27e84a509f6 0xa7c16a85e0801b 0x129414b800305e6)) (q (w 0x1c5c006800f09fa 0xcc12483448023 0xb54122867d0c16 0x640008497043a) (w 0xcbc38b800d0022 0x130c27e84cd000a 0x9a4208813f0a02 0xc0414b84b505d2)))))) (q (q (q (q (q (w 0x3c27d84eb081a 0x962000c2f30a4a 0x1a4c006871b009a 0x41b383210012) (w 0xa5c00784fd094a 0x14001840b05e6 0x167c03c85708003 0xbcc04a81368007)) (q (w 0x1609a84370a4a 0xb5410c809d0eed 0xd6c1c085df006e 0x1ad2004c1bb000e) (w 0x1adc1648579003e 0x1804004867b0d16 0x5b41eb83d50816 0x10dc2e782bb0376))) (q (q (w 0x4d4003830105e6 0x149400283f10002 0xd404280628013 0x1bc435a80d10366) (w 0x134412c85790bbe 0x241bb8043044a 0xaec0dd816d0b22 0xc0417984370b9e)) (q (w 0xfc40008135000e 0x1b12004c525000a 0x1ad4068801f0122 0x1d643e882c90af2) (w 0xc0400483830e7a 0x5b40dd82bb0b9e 0x10dc1f8840b000e 0x14940008135000a)))) (q (q (q (w 0xc040b8400785e6 0xaec2e785a70fa2 0x1ba004c3f107ae 0x1772006c0670196) (w 0x148402386ad0192 0xc0425284c3001a 0x14401584ef09e6 0x15c1648009022e)) (q (w 0x10dc1f9840b0706 0x14940008135000a 0x1b6a004c00705e6 0x129406480390e36) (w 0x33c27785750a42 0x168c2c786df0946 0xfcc1eb804903f2 0x14940008005086e))) (q (q (w 0xdb4004800705e6 0xdb401c400d826a 0x854057829e801f 0xc840448259001e) (w 0xbcc002843707ae 0x4d41b68009000e 0x3e000800d0196 0x26c00186ad0b49)) (q (w 0x76c27784a50542 0x1421b83d704b2 0x32c00382f3026a 0x3140078001001a) (w 0x409a836d001a 0x10c30040038012 0xc0425180cf0af2 0xaec2e785a70b22))))) (q (q (w 0x10dc00380090006 0x4d400283d707e2 0x617985250002 0x2c00c80150549) (w 0x104414b84ef094a 0x10bc09b81d705e6 0x34c230803b0002 0x0)) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h13 h17 h23 h29 h33 h39 h45 h48 h56 h58 h60 h106 h122 h123 h128
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u17 := negOk (f:=f) (i:=17) (fun eq => h17 ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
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
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u45 (R u29 Z3124 29) 45) 57)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1866953 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z1590,(R (R Z3102 u122 122) u123 123),Z4147⟩,⟨(R Z469 u106 106),(R u71 Z2000 71),Z3575,(R Z469 u106 106)⟩,⟨Z898,(R u48 (R u45 Z2385 45) 48),Z3885,Z898⟩,⟨(R Z1294 u58 58),Z2690,Z4030,(R Z1294 u58 58)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1725,(R u128 Z3245 128),Z4167⟩,⟨Z526,(R Z2140 u58 58),Z3707,Z526⟩,⟨Z972,(R u121 Z2516 121),(R Z3933 u60 60),Z972⟩,⟨Z1375,Z2762,(R Z4052 u106 106),Z1375⟩⟩,⟨⟨(R u6 Z256 6),Z1795,Z3320,(R u6 Z256 6)⟩,⟨(R u70 Z676 70),(R Z2219 u123 123),Z3760,(R u70 Z676 70)⟩,⟨(R u70 Z1086 70),Z2594,Z3969,(R u70 Z1086 70)⟩,⟨Z1411,Z2843,(R Z4073 u56 56),Z1411⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R Z1875 u5 5) u33 33) u39 39),Z3427,(R u7 (R u6 Z317 6) 7)⟩,⟨(R u65 Z830 65),Z2259,Z3854,(R u65 Z830 65)⟩,⟨Z1210,Z2657,(R Z4007 u56 56),Z1210⟩,⟨Z1496,(R (R (R u57 Z2929 57) u58 58) u61 61),(R Z4109 u56 56),Z1496⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1613 u64 64),(R (R Z3155 u93 93) u109 109),Z4152⟩,⟨(R (R Z495 u9 9) u15 15),Z2011,Z3614,(R (R Z495 u9 9) u15 15)⟩,⟨Z929,Z2427,Z3897,Z929⟩,⟨(R Z1318 u122 122),Z2700,Z4035,(R Z1318 u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1746,(R u128 Z3292 128),(R u7 (R u1 Z100 1) 7)⟩,⟨Z550,Z2191,Z3713,Z550⟩,⟨Z979,(R u121 Z2525 121),Z3940,Z979⟩,⟨Z1381,Z2780,Z4058,Z1381⟩⟩,⟨⟨(R u70 Z278 70),Z1811,Z3335,(R u70 Z278 70)⟩,⟨(R u71 Z730 71),Z2223,Z3780,(R u71 Z730 71)⟩,⟨(R u70 Z1099 70),Z2620,Z3977,(R u70 Z1099 70)⟩,⟨Z1420,Z2850,(R Z4091 u106 106),Z1420⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u6 Z1915 6),Z3437,(R u71 (R u70 Z343 70) 71)⟩,⟨Z860,(R (R u45 Z2297 45) u61 61),Z3873,Z860⟩,⟨(R u57 (R u29 Z1223 29) 57),Z2676,Z4015,(R u57 (R u29 Z1223 29) 57)⟩,⟨Z1534,(R u121 Z2942 121),(R Z4113 u106 106),Z1534⟩⟩⟩,⟨⟨⟨Z35,(R u65 Z1679 65),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4157⟩,⟨Z510,(R Z2061 u112 112),Z3619,Z510⟩,⟨Z937,(R (R u48 Z2458 48) u64 64),Z3909,Z937⟩,⟨Z1344,Z2748,Z4042,Z1344⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1777,(R u128 Z3299 128),(R u71 (R u65 Z126 65) 71)⟩,⟨Z557,Z2196,Z3719,Z557⟩,⟨Z1002,Z2547,Z3947,Z1002⟩,⟨Z1389,Z2792,Z4062,Z1389⟩⟩,⟨⟨(R u71 Z308 71),Z1826,Z3353,(R u71 Z308 71)⟩,⟨(R u48 Z758 48),(R u48 Z2228 48),Z3817,(R u48 Z758 48)⟩,⟨(R u71 Z1142 71),(R Z2641 u123 123),Z3985,(R u71 Z1142 71)⟩,⟨(R (R u29 Z1450 29) u61 61),(R u128 Z2896 128),Z4097,(R (R u29 Z1450 29) u61 61)⟩⟩,⟨⟨(R u65 Z403 65),(R u70 Z1938 70),Z3510,(R u65 Z403 65)⟩,⟨Z882,(R u48 Z2340 48),Z3877,Z882⟩,⟨(R u121 Z1252 121),Z2681,Z4020,(R u121 Z1252 121)⟩,⟨(R u29 Z1547 29),(R u57 Z3010 57),(R (R Z4120 u60 60) u106 106),(R u29 Z1547 29)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1707,(R (R Z3233 u61 61) u64 64),(R (R Z4162 u56 56) u60 60)⟩,⟨Z519,(R u57 (R u45 Z2076 45) 57),Z3654,Z519⟩,⟨Z947,Z2488,Z3925,Z947⟩,⟨(R Z1370 u123 123),Z2752,Z4047,(R Z1370 u123 123)⟩⟩,⟨⟨Z187,Z1784,(R u128 (R Z3314 u112 112) 128),Z187⟩,⟨Z577,Z2207,Z3735,Z577⟩,⟨Z1043,(R Z2588 u122 122),(R Z3957 u106 106),Z1043⟩,⟨Z1404,Z2833,Z4067,Z1404⟩⟩,⟨⟨(R u71 Z313 71),Z1849,Z3384,(R u71 Z313 71)⟩,⟨(R Z790 u112 112),Z2238,Z3835,(R Z790 u112 112)⟩,⟨(R u71 Z1153 71),(R Z2646 u123 123),Z3995,(R u71 Z1153 71)⟩,⟨(R u29 Z1486 29),(R u57 Z2922 57),Z4101,(R u29 Z1486 29)⟩⟩,⟨⟨Z437,(R u70 Z1950 70),Z3568,Z437⟩,⟨Z894,(R (R (R Z2376 u106 106) u109 109) u112 112),Z3881,Z894⟩,⟨Z1269,Z2685,Z4026,Z1269⟩,⟨(R Z1582 u93 93),(R u57 Z3014 57),Z4126,(R Z1582 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1609 u64 64),(R u121 Z3132 121),Z4148⟩,⟨(R Z472 u106 106),(R u71 Z2002 71),Z3578,(R Z472 u106 106)⟩,⟨Z907,(R u48 Z2388 48),Z3886,Z907⟩,⟨Z1306,Z2691,Z4031,Z1306⟩⟩,⟨⟨Z88,Z1731,(R u128 Z3246 128),Z88⟩,⟨Z527,(R Z2141 u58 58),Z3708,Z527⟩,⟨Z975,(R u121 Z2519 121),Z3935,Z975⟩,⟨Z1376,Z2770,Z4053,Z1376⟩⟩,⟨⟨(R u6 Z257 6),Z1798,Z3327,(R u6 Z257 6)⟩,⟨(R Z682 u77 77),(R Z2220 u123 123),Z3762,(R Z682 u77 77)⟩,⟨(R u70 Z1089 70),Z2600,(R Z3971 u56 56),(R u70 Z1089 70)⟩,⟨Z1416,Z2846,Z4075,Z1416⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z1900 u69 69) u109 109),Z3432,(R u7 (R u6 Z318 6) 7)⟩,⟨Z840,Z2269,Z3861,Z840⟩,⟨Z1213,Z2663,(R Z4009 u60 60),Z1213⟩,⟨(R Z1529 u93 93),(R u121 Z2939 121),(R Z4110 u60 60),(R Z1529 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u65 Z1670 65),Z3158,(R Z4154 u56 56)⟩,⟨Z504,(R u48 Z2022 48),Z3615,Z504⟩,⟨Z931,(R u48 Z2436 48),Z3900,Z931⟩,⟨(R Z1319 u122 122),Z2701,Z4036,(R Z1319 u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1754,(R u128 Z3294 128),(R u7 (R u1 Z101 1) 7)⟩,⟨Z551,Z2192,Z3715,Z551⟩,⟨Z991,(R u121 Z2528 121),Z3941,Z991⟩,⟨Z1383,Z2784,(R Z4059 u56 56),Z1383⟩⟩,⟨⟨(R u70 Z279 70),Z1821,Z3337,(R u70 Z279 70)⟩,⟨(R u71 Z732 71),(R u48 Z2224 48),Z3786,(R u71 Z732 71)⟩,⟨(R u70 Z1100 70),Z2626,Z3979,(R u70 Z1100 70)⟩,⟨Z1421,Z2855,Z4092,Z1421⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u6 Z1921 6),Z3439,(R u71 (R u70 Z344 70) 71)⟩,⟨Z872,(R u48 (R u45 Z2330 45) 48),Z3874,Z872⟩,⟨(R u57 (R u29 Z1229 29) 57),Z2677,Z4016,(R u57 (R u29 Z1229 29) 57)⟩,⟨(R u29 Z1535 29),(R u121 Z2943 121),(R Z4116 u106 106),(R u29 Z1535 29)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1687,(R (R Z3182 u61 61) u64 64),(R Z4158 u56 56)⟩,⟨Z512,Z2064,Z3620,Z512⟩,⟨Z939,(R (R u48 Z2459 48) u64 64),Z3913,Z939⟩,⟨Z1345,Z2749,(R Z4044 u56 56),Z1345⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1778,(R u128 Z3301 128),(R u71 (R u65 Z127 65) 71)⟩,⟨Z561,Z2198,Z3721,Z561⟩,⟨Z1003,(R Z2562 u58 58),Z3949,Z1003⟩,⟨Z1392,Z2806,Z4064,Z1392⟩⟩,⟨⟨(R u71 Z310 71),Z1827,Z3372,(R u71 Z310 71)⟩,⟨(R (R Z760 u14 14) u15 15),(R u48 Z2230 48),Z3823,(R (R Z760 u14 14) u15 15)⟩,⟨(R u71 Z1144 71),(R Z2642 u123 123),Z3989,(R u71 Z1144 71)⟩,⟨Z1481,Z2908,(R Z4098 u56 56),Z1481⟩⟩,⟨⟨(R u65 Z409 65),(R u70 Z1941 70),Z3563,(R u65 Z409 65)⟩,⟨Z886,(R u48 Z2341 48),Z3878,Z886⟩,⟨(R u121 Z1257 121),Z2682,(R Z4021 u106 106),(R u121 Z1257 121)⟩,⟨Z1567,(R u57 Z3011 57),(R Z4121 u106 106),Z1567⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1710,(R (R Z3234 u61 61) u64 64),(R Z4163 u56 56)⟩,⟨Z521,(R u121 Z2104 121),Z3656,Z521⟩,⟨Z950,(R u57 Z2490 57),Z3927,Z950⟩,⟨(R Z1371 u123 123),Z2753,Z4048,(R Z1371 u123 123)⟩⟩,⟨⟨Z188,Z1786,Z3317,Z188⟩,⟨Z578,Z2209,Z3756,Z578⟩,⟨(R (R Z1051 u69 69) u93 93),(R Z2589 u122 122),Z3959,(R (R Z1051 u69 69) u93 93)⟩,⟨Z1405,Z2837,Z4070,Z1405⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1850,Z3386,(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z791 u112 112),(R u48 Z2241 48),Z3837,(R Z791 u112 112)⟩,⟨(R u71 Z1155 71),Z2647,Z4001,(R u71 Z1155 71)⟩,⟨(R u29 Z1488 29),(R u57 Z2926 57),(R Z4102 u106 106),(R u29 Z1488 29)⟩⟩,⟨⟨Z450,(R u71 Z1991 71),Z3569,Z450⟩,⟨Z895,(R (R (R Z2378 u106 106) u109 109) u112 112),Z3882,Z895⟩,⟨(R Z1291 u58 58),Z2687,Z4027,(R Z1291 u58 58)⟩,⟨(R Z1583 u93 93),(R u57 Z3015 57),(R Z4128 u56 56),(R Z1583 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1610 u64 64),(R u121 Z3136 121),(R Z4149 u56 56)⟩,⟨Z474,(R u71 Z2003 71),Z3591,Z474⟩,⟨Z926,(R u45 Z2394 45),Z3895,Z926⟩,⟨Z1309,Z2693,Z4032,Z1309⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1741 u106 106),(R Z3263 u123 123),(R u7 (R u1 Z89 1) 7)⟩,⟨Z528,(R Z2142 u58 58),Z3710,Z528⟩,⟨Z976,(R u121 Z2522 121),Z3937,Z976⟩,⟨Z1378,Z2771,Z4056,Z1378⟩⟩,⟨⟨(R (R u6 (R Z264 u5 5) 6) u14 14),Z1800,Z3328,(R (R u6 (R Z264 u5 5) 6) u14 14)⟩,⟨(R u71 Z720 71),(R Z2221 u123 123),Z3763,(R u71 Z720 71)⟩,⟨(R u70 Z1095 70),Z2615,(R Z3973 u60 60),(R u70 Z1095 70)⟩,⟨Z1417,Z2847,Z4076,Z1417⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z1902 u69 69) u109 109),Z3433,(R u7 (R u6 Z319 6) 7)⟩,⟨Z845,(R (R Z2271 u106 106) u112 112),Z3866,Z845⟩,⟨Z1216,Z2674,Z4011,Z1216⟩,⟨(R Z1530 u93 93),(R u121 Z2940 121),Z4111,(R Z1530 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u65 Z1673 65),(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z4155 u60 60)⟩,⟨Z506,(R (R Z2034 u39 39) u56 56),Z3616,Z506⟩,⟨Z933,(R u48 Z2450 48),Z3901,Z933⟩,⟨Z1322,Z2706,(R Z4037 u106 106),Z1322⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1774,(R u128 Z3295 128),(R u71 (R u65 Z115 65) 71)⟩,⟨Z552,Z2193,Z3716,Z552⟩,⟨Z1000,(R u121 Z2529 121),Z3943,Z1000⟩,⟨Z1386,Z2790,(R Z4060 u60 60),Z1386⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1824,Z3339,(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z735 u77 77),Z2225,Z3787,(R Z735 u77 77)⟩,⟨(R u70 Z1102 70),Z2627,Z3981,(R u70 Z1102 70)⟩,⟨Z1422,Z2856,Z4095,Z1422⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u6 Z1924 6),Z3472,(R u71 (R u70 Z345 70) 71)⟩,⟨Z875,(R u48 (R u45 Z2332 45) 48),Z3875,Z875⟩,⟨(R u121 Z1246 121),Z2678,Z4017,(R u121 Z1246 121)⟩,⟨(R u29 Z1538 29),(R u121 Z2944 121),(R Z4117 u106 106),(R u29 Z1538 29)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1693,Z3211,Z4160⟩,⟨Z513,(R u57 Z2067 57),Z3632,Z513⟩,⟨Z942,(R (R u48 Z2460 48) u64 64),Z3915,Z942⟩,⟨Z1346,Z2750,(R Z4045 u60 60),Z1346⟩⟩,⟨⟨Z161,Z1780,(R u128 Z3303 128),Z161⟩,⟨Z574,Z2200,Z3722,Z574⟩,⟨Z1004,(R Z2565 u58 58),Z3953,Z1004⟩,⟨Z1402,Z2817,Z4065,Z1402⟩⟩,⟨⟨(R u71 Z311 71),Z1834,Z3375,(R u71 Z311 71)⟩,⟨Z766,(R u48 Z2234 48),Z3824,Z766⟩,⟨(R u71 Z1146 71),(R Z2644 u123 123),Z3991,(R u71 Z1146 71)⟩,⟨(R u29 Z1482 29),(R u57 Z2920 57),(R Z4099 u60 60),(R u29 Z1482 29)⟩⟩,⟨⟨(R Z417 u77 77),(R u70 Z1944 70),Z3564,(R Z417 u77 77)⟩,⟨Z889,(R u48 Z2343 48),Z3879,Z889⟩,⟨(R u121 Z1258 121),Z2683,Z4022,(R u121 Z1258 121)⟩,⟨Z1578,(R u57 Z3012 57),(R Z4122 u106 106),Z1578⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z1716 u33 33),(R (R Z3235 u61 61) u64 64),(R Z4164 u56 56)⟩,⟨Z522,(R u121 Z2106 121),Z3670,Z522⟩,⟨Z951,(R u57 Z2493 57),Z3929,Z951⟩,⟨(R Z1372 u123 123),Z2758,Z4050,(R Z1372 u123 123)⟩⟩,⟨⟨Z189,Z1789,Z3318,Z189⟩,⟨(R u70 Z670 70),Z2214,Z3758,(R u70 Z670 70)⟩,⟨(R u6 Z1073 6),(R Z2591 u122 122),Z3965,(R u6 Z1073 6)⟩,⟨Z1408,Z2838,Z4071,Z1408⟩⟩,⟨⟨Z315,Z1852,Z3388,Z315⟩,⟨(R u65 Z821 65),Z2257,Z3840,(R u65 Z821 65)⟩,⟨(R u71 Z1156 71),Z2650,Z4003,(R u71 Z1156 71)⟩,⟨(R u29 Z1490 29),(R u57 Z2927 57),Z4103,(R u29 Z1490 29)⟩⟩,⟨⟨Z453,(R u71 Z1993 71),Z3572,Z453⟩,⟨Z896,Z2382,Z3883,Z896⟩,⟨(R Z1292 u58 58),Z2688,(R Z4028 u56 56),(R Z1292 u58 58)⟩,⟨(R Z1584 u93 93),(R u128 Z3095 128),Z4130,(R Z1584 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z1611 u64 64),(R u121 Z3142 121),Z4151⟩,⟨Z484,(R u71 Z2004 71),Z3613,Z484⟩,⟨Z928,Z2425,Z3896,Z928⟩,⟨(R Z1317 u122 122),Z2698,Z4033,(R Z1317 u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1744 u106 106),(R u128 Z3291 128),(R u7 (R u1 Z99 1) 7)⟩,⟨Z548,Z2170,Z3712,Z548⟩,⟨Z977,(R u121 Z2523 121),Z3939,Z977⟩,⟨Z1380,(R Z2776 u56 56),Z4057,Z1380⟩⟩,⟨⟨(R u70 Z277 70),Z1801,Z3333,(R u70 Z277 70)⟩,⟨(R u71 Z729 71),(R Z2222 u123 123),Z3778,(R u71 Z729 71)⟩,⟨(R u70 Z1097 70),Z2618,Z3975,(R u70 Z1097 70)⟩,⟨Z1419,Z2849,Z4090,Z1419⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u6 Z1912 6),Z3434,(R u71 (R u70 Z342 70) 71)⟩,⟨Z856,(R (R Z2275 u106 106) u112 112),Z3868,Z856⟩,⟨(R u57 Z1220 57),Z2675,Z4013,(R u57 Z1220 57)⟩,⟨(R Z1531 u93 93),(R u121 Z2941 121),Z4112,(R Z1531 u93 93)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u65 Z1676 65),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4156⟩,⟨Z507,(R Z2059 u112 112),Z3618,Z507⟩,⟨Z935,(R (R u48 Z2456 48) u64 64),Z3907,Z935⟩,⟨Z1343,Z2747,Z4038,Z1343⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1775,(R u128 Z3297 128),(R u71 (R u65 Z125 65) 71)⟩,⟨Z553,Z2194,Z3718,Z553⟩,⟨Z1001,Z2541,Z3945,Z1001⟩,⟨Z1387,Z2791,Z4061,Z1387⟩⟩,⟨⟨(R (R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23) u39 39),Z1825,Z3341,(R (R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23) u39 39)⟩,⟨Z739,Z2227,Z3789,Z739⟩,⟨(R u70 Z1103 70),Z2639,Z3983,(R u70 Z1103 70)⟩,⟨(R u29 (R u13 Z1434 13) 29),(R u128 Z2887 128),Z4096,(R u29 (R u13 Z1434 13) 29)⟩⟩,⟨⟨(R u65 Z396 65),(R u6 Z1925 6),Z3509,(R u65 Z396 65)⟩,⟨Z880,(R u45 Z2335 45),Z3876,Z880⟩,⟨(R u121 Z1251 121),Z2680,Z4019,(R u121 Z1251 121)⟩,⟨Z1541,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R Z4119 u56 56) u106 106),Z1541⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1704,(R (R Z3232 u61 61) u64 64),Z4161⟩,⟨Z516,(R u57 (R u45 Z2070 45) 57),Z3641,Z516⟩,⟨Z945,(R (R u48 Z2461 48) u64 64),(R Z3917 u106 106),Z945⟩,⟨Z1356,Z2751,Z4046,Z1356⟩⟩,⟨⟨Z162,Z1783,(R u128 Z3308 128),Z162⟩,⟨Z576,Z2201,Z3733,Z576⟩,⟨(R u29 Z1013 29),Z2586,Z3955,(R u29 Z1013 29)⟩,⟨Z1403,(R (R (R Z2829 u23 23) u39 39) u56 56),(R Z4066 u106 106),Z1403⟩⟩,⟨⟨(R u71 Z312 71),Z1846,Z3380,(R u71 Z312 71)⟩,⟨(R Z789 u112 112),(R u48 Z2236 48),Z3830,(R Z789 u112 112)⟩,⟨(R u71 Z1152 71),(R Z2645 u123 123),(R Z3993 u106 106),(R u71 Z1152 71)⟩,⟨(R u29 Z1485 29),(R u57 Z2921 57),Z4100,(R u29 Z1485 29)⟩⟩,⟨⟨Z421,(R u70 Z1947 70),Z3566,Z421⟩,⟨Z892,Z2346,Z3880,Z892⟩,⟨(R Z1263 u93 93),Z2684,Z4025,(R Z1263 u93 93)⟩,⟨Z1579,(R u57 Z3013 57),Z4125,Z1579⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z1722,(R u128 Z3240 128),(R Z4165 u60 60)⟩,⟨Z525,(R Z2138 u58 58),Z3696,Z525⟩,⟨Z952,(R u57 Z2499 57),(R Z3931 u56 56),Z952⟩,⟨(R Z1374 u123 123),Z2761,Z4051,(R Z1374 u123 123)⟩⟩,⟨⟨Z190,Z1794,Z3319,Z190⟩,⟨(R u70 Z673 70),(R Z2217 u123 123),Z3759,(R u70 Z673 70)⟩,⟨(R u6 Z1077 6),(R Z2592 u122 122),Z3967,(R u6 Z1077 6)⟩,⟨Z1410,Z2839,Z4072,Z1410⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u45 Z1860 45),Z3390,(R u7 (R u6 Z316 6) 7)⟩,⟨(R u65 Z824 65),Z2258,Z3841,(R u65 Z824 65)⟩,⟨Z1163,Z2651,Z4005,Z1163⟩,⟨Z1494,(R u57 Z2928 57),Z4107,Z1494⟩⟩,⟨⟨Z459,(R u71 Z1997 71),Z3574,Z459⟩,⟨Z897,(R u48 (R u45 Z2383 45) 48),Z3884,Z897⟩,⟨(R Z1293 u58 58),Z2689,(R Z4029 u60 60),(R Z1293 u58 58)⟩,⟨Z1587,(R u128 Z3097 128),Z4131,Z1587⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
