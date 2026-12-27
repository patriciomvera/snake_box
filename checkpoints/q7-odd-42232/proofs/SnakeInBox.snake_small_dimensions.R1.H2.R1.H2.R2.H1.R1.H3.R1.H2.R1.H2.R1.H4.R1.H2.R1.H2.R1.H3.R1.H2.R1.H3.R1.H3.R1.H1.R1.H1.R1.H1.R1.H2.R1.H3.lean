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
private def s1866953 : Store4 := (node (node (node (node (node (node (lf 17314136068) (lf 15436144742) (lf 17314136068) (lf 17314136068)) (lf 864788446912544912) (lf 5839167571) (lf 1728691)) (node (node (lf 46732801155093) (lf 126456051843126) (lf 46732801155093) (lf 46732801155093)) (lf 11511025036863824265240) (lf 8389369941) (lf 3383707)) (node (lf 999903581619609750) (lf 35738356260897) (lf 61029942616163) (lf 3547567)) (node (lf 89464347826474012186542088) (lf 99135754527527676485877828) (lf 7315742797) (lf 3391859))) (node (node (node (lf 1613957) (lf 15301640209) (lf 1613957) (lf 1613957)) (lf 11363464596172608782356) (lf 52232641470535) (lf 2072701)) (node (node (lf 87421443301523) (lf 125357748158536) (lf 87421443301523) (lf 87421443301523)) (lf 106115288604825) (lf 122609909481630) (lf 3211543)) (node (lf 12013887651) (lf 12953559201) (lf 131407143297191) (lf 3244363)) (node (lf 8560118009301034123428) (lf 8560226109437932765320) (lf 139104127590605) (lf 3359103))) (node (node (node (lf 368657) (lf 128653061865496) (lf 368657) (lf 368657)) (lf 65424767508503) (lf 122609976533143) (lf 1720444884563640382)) (node (node (lf 31338296188951) (lf 16644751446) (lf 31338296188951) (lf 31338296188951)) (lf 8389107757) (lf 1859683) (lf 3227943)) (node (lf 125906229502117) (lf 55531042086981) (lf 7047028777) (lf 3440987)) (node (lf 4094009381) (lf 5436448837) (lf 140203773485263) (lf 12214255621))) (node (node (node (lf 1187857) (lf 100067638165556) (lf 1187857) (lf 1187857)) (lf 855785096552530070) (lf 5973286937) (lf 17047716032)) (node (node (lf 6789122479188201341064) (lf 17047683198) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8523358271) (lf 13134568226422340206628) (lf 3359031)) (node (lf 100617059360931) (lf 113812943986883) (lf 13355938164705535475786) (lf 3424615)) (node (lf 16040468655) (lf 14966989007) (lf 13577299093589848621104) (lf 17046741118)))) (node (node (node (node (lf 1335443) (lf 16912449543) (lf 1335443) (lf 1335443)) (lf 434227) (lf 14430134419) (lf 8523800631)) (node (node (lf 99516339626131) (lf 139650191573046) (lf 99516339626131) (lf 99516339626131)) (lf 136901614297269) (lf 68725718556749) (lf 3244301)) (node (lf 106113677910173) (lf 35738221944865) (lf 61029808136231) (lf 3162439)) (node (lf 101716168335525) (lf 99135754527527676485861384) (lf 68726792478765) (lf 3539315))) (node (node (node (lf 319495) (lf 16912449553) (lf 319495) (lf 319495)) (lf 99517816152213) (lf 103366625961301253300994070) (lf 1711436585126035516)) (node (node (lf 118208171548823) (lf 138551887888456) (lf 118208171548823) (lf 118208171548823)) (lf 7084382990303170461848) (lf 6376103969) (lf 3375385)) (node (lf 55528357437477) (lf 13624713411) (lf 1071984270166769830) (lf 3424597)) (node (lf 8560118009301034107016) (lf 1663051) (lf 1067481769849749676) (lf 3473791))) (node (node (node (lf 1417373) (lf 98967321215016) (lf 1417373) (lf 1417373)) (lf 65424633159703) (lf 999917878962077846) (lf 14093884494345342271550)) (node (node (lf 84628054252200188107210772) (lf 128658162139236) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 68723570810925) (lf 15504023779) (lf 3424553)) (node (lf 8412526040113556504708) (lf 125907571876035) (lf 136904835915977) (lf 3440993)) (node (lf 11611234469) (lf 14027432139) (lf 1144045712696983758) (lf 688133))) (node (node (node (lf 663569) (lf 117659824472116) (lf 663569) (lf 663569)) (lf 1515577) (lf 136903761928345) (lf 3219847)) (node (lf 7969822190145161576584) (lf 106115691372703) (lf 128108474425541) (lf 3506487)) (node (lf 6715398561535624495238) (lf 127007486189767) (lf 131407546245323) (lf 3391851)) (node (lf 12819226791) (lf 16040714443) (lf 974947) (lf 10200743943)))) (node (node (node (node (lf 1089541) (lf 10200743953) (lf 1089541) (lf 1089541)) (lf 12148170899) (lf 12544200349672429731908) (lf 16712016089)) (node (node (lf 810733704834072708) (lf 125357211287616) (lf 810733704834072708) (lf 810733704834072708)) (lf 136901614297257) (lf 1826911) (lf 3162383)) (node (lf 864779649745617040) (lf 11806208975238779502624) (lf 108203214755541699262988326) (lf 3375433)) (node (lf 128104984289447) (lf 119311039013063) (lf 8389501005) (lf 3219847))) (node (node (node (lf 1368199) (lf 98966247473176) (lf 1368199) (lf 1368199)) (lf 846777897163571348) (lf 103367511432038389123694614) (lf 16980599005)) (node (node (lf 118209782145171) (lf 15435874388) (lf 118209782145171) (lf 118209782145171)) (lf 417835) (lf 6241787937) (lf 3490073)) (node (lf 10773348923201055662084) (lf 14161600707) (lf 57731273498697) (lf 3359063)) (node (lf 129204361715875) (lf 129206375243971) (lf 7449960551) (lf 1105925))) (node (node (node (lf 18119524358) (lf 11274977320) (lf 18119524358) (lf 18119524358)) (lf 93696104703966975552176150) (lf 48934106603593) (lf 17114718399)) (node (node (lf 88520954929301) (lf 128658296356966) (lf 88520954929301) (lf 88520954929301)) (lf 139100905971885) (lf 15772475619) (lf 3195179)) (node (lf 1324114368224616454) (lf 1026930679425286276) (lf 136904835899561) (lf 3539297)) (node (lf 12685025453) (lf 14027432133) (lf 1144045712428351662) (lf 15435874309))) (node (node (node (lf 1712273) (lf 16644472884) (lf 1712273) (lf 1712273)) (lf 35737953558569) (lf 6376104011) (lf 3285391)) (node (lf 12684861589) (lf 140200551833775) (lf 128108474179749) (lf 3391803)) (node (lf 8486322024707295297670) (lf 127008023044291) (lf 9224444023324234498218) (lf 3375473)) (node (lf 1450033) (lf 8781650092566125297862) (lf 811059) (lf 12885426183)))) (node (node (node (node (lf 565253) (lf 12885426193) (lf 565253) (lf 565253)) (lf 1482805) (lf 12544200348022960848916) (lf 17114833147)) (node (node (lf 1252030384833748998) (lf 138551351017536) (lf 1252030384833748998) (lf 1252030384833748998)) (lf 136902151184565) (lf 8523604055) (lf 3326223)) (node (lf 12013838499) (lf 12953575601) (lf 131407277777095) (lf 3490121)) (node (lf 128104984289445) (lf 128107132035269) (lf 130307900350669) (lf 3441021))) (node (node (node (lf 110512261243017) (lf 10201235480) (lf 110512261243017) (lf 110512261243017)) (lf 1499191) (lf 119311441649815) (lf 1139548160517701820)) (node (node (lf 7896026205551422750854) (lf 17046683732) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4362575917) (lf 1585318752055656480) (lf 3178789)) (node (lf 125905424130211) (lf 1613893) (lf 57731273269289) (lf 3490135)) (node (lf 1417261) (lf 1679437) (lf 1648386740300103782) (lf 1089553))) (node (node (node (lf 1433759) (lf 128654135607336) (lf 1433759) (lf 1433759)) (lf 105015777091751) (lf 48934106505241) (lf 17114833089)) (node (node (lf 88520954912905) (lf 16644915306) (lf 88520954912905) (lf 88520954912905)) (lf 1135012671898681500) (lf 15772442787) (lf 3424565)) (node (lf 127004935774371) (lf 56630687899719) (lf 1117020816129196200) (lf 3457381)) (node (lf 15906349229) (lf 15906480325) (lf 7449747505) (lf 2031749))) (node (node (node (lf 12013723795) (lf 109963377180726) (lf 12013723795) (lf 12013723795)) (lf 35737953542169) (lf 1558297154291384394) (lf 3449251)) (node (lf 14966595743) (lf 1144019871287656606) (lf 1044961022799544484) (lf 3440961)) (node (lf 57727649128487) (lf 8486466157489704943750) (lf 9224444022773874507946) (lf 3482023)) (node (lf 11215908654132547092496) (lf 663625) (lf 2056403) (lf 14362001415))))) (node (node (node (node (node (lf 1204359) (lf 15704342535) (lf 1204359) (lf 1204359)) (lf 864788446778294416) (lf 696403) (lf 137454121795762)) (node (node (lf 1243022086067363844) (lf 128655075131446) (lf 1243022086067363844) (lf 1243022086067363844)) (lf 106115288719541) (lf 6241820749) (lf 3227913)) (node (lf 1318945) (lf 35738356228145) (lf 57731273482279) (lf 3178821)) (node (lf 89464347826477860678582280) (lf 99135164195684672269221896) (lf 7315742765) (lf 3424627))) (node (node (node (lf 1105927) (lf 15435874321) (lf 1105927) (lf 1105927)) (lf 11363446580124630417428) (lf 52232641470487) (lf 208915598770268)) (node (node (lf 100615582834835) (lf 126457259802696) (lf 100615582834835) (lf 100615582834835)) (lf 136902151184553) (lf 139652943757470) (lf 3227927)) (node (lf 8338730055520019054755) (lf 12953460897) (lf 1071984270166999238) (lf 3342667)) (node (lf 8560081976655523119240) (lf 8560262138234951729288) (lf 139104127590573) (lf 3383707))) (node (node (node (lf 630801) (lf 16644243480) (lf 630801) (lf 630801)) (lf 34638307680295) (lf 999917878962176198) (lf 1720444884563509310)) (node (node (lf 48930482233367) (lf 138552827412566) (lf 48930482233367) (lf 48930482233367)) (lf 35738221977645) (lf 6913040483) (lf 3260711)) (node (lf 6641602578041397330052) (lf 11953940561512800755716) (lf 136904835916005) (lf 3318163)) (node (lf 7315234853) (lf 6241787981) (lf 140203773485231) (lf 12885426181))) (node (node (node (lf 139273) (lf 105565196386356) (lf 139273) (lf 139273)) (lf 828762948696850582) (lf 136903762043081) (lf 3162371)) (node (node (lf 7969714099905612644488) (lf 139654889193596) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 69823350956087) (lf 13134550210374361710628) (lf 3408183)) (node (lf 127005338427555) (lf 118210990497987) (lf 13355938164705535475754) (lf 3457383)) (node (lf 11745452199) (lf 16040730831) (lf 1657385143260282928) (lf 139271)))) (node (node (node (node (lf 1597587) (lf 16912539772) (lf 1597587) (lf 1597587)) (lf 450611) (lf 117661905731730) (lf 7986798679)) (node (node (lf 99516339658901) (lf 109964048269376) (lf 99516339658901) (lf 99516339658901)) (lf 106115288719529) (lf 16913244364) (lf 3260685)) (node (lf 106113677910169) (lf 96716463925156082222497824) (lf 108203214782563847118798918) (lf 3211591)) (node (lf 92919941079177) (lf 119310502125765) (lf 8389501029) (lf 3252619))) (node (node (node (lf 581639) (lf 16912621692) (lf 581639) (lf 581639)) (lf 103916265447573) (lf 103367511432038939215151126) (lf 1711436585126035516)) (node (node (lf 118209782161559) (lf 139651399532616) (lf 118209782161559) (lf 118209782161559)) (lf 516157) (lf 6376071249) (lf 3408153)) (node (lf 55528894308389) (lf 14161584323) (lf 1071983720075411622) (lf 3473749)) (node (lf 1400875) (lf 7181279307) (lf 1135037413930401964) (lf 3506559))) (node (node (node (lf 1679517) (lf 100066832859176) (lf 1679517) (lf 1679517)) (lf 93694038668630720082395158) (lf 999917328870719638) (lf 17114816735)) (node (node (lf 84628054252196339615170568) (lf 16644866148) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 106115557138605) (lf 15772459235) (lf 3457321)) (node (lf 1368103) (lf 125907840311491) (lf 136904835915945) (lf 3473761)) (node (lf 12684992683) (lf 13758980293) (lf 1144045712696983726) (lf 14362001413))) (node (node (node (lf 1187977) (lf 125356405981236) (lf 1187977) (lf 1187977)) (lf 35737953558581) (lf 136354006221000) (lf 3227907)) (node (lf 7969822190145161560200) (lf 140200686117047) (lf 128108474425509) (lf 3522871)) (node (lf 8486285992611741450374) (lf 127008023060679) (lf 131407546245291) (lf 3457387)) (node (lf 16040452263) (lf 14966972615) (lf 974931) (lf 11274616839)))) (node (node (node (node (lf 73733) (lf 11274616849) (lf 73733) (lf 73733)) (lf 12282388643) (lf 102762089264516544363790356) (lf 16712016057)) (node (node (lf 810733705035423876) (lf 126456722931776) (lf 810733705035423876) (lf 810733705035423876)) (lf 136901614297241) (lf 778327) (lf 3211535)) (node (lf 864779649611399312) (lf 11806208975238511067168) (lf 108203214782563847118569510) (lf 3408201)) (node (lf 128105521160359) (lf 128107132035271) (lf 8389500973) (lf 3375485))) (node (node (node (lf 1630343) (lf 100065759117336) (lf 1630343) (lf 1630343)) (lf 828761849185206420) (lf 119311441748167) (lf 16980598973)) (node (node (lf 118209782210711) (lf 15704342612) (lf 118209782210711) (lf 118209782210711)) (lf 1414164371881738282) (lf 5973352481) (lf 3522841)) (node (lf 10773348927599102173188) (lf 15235342531) (lf 57731273498665) (lf 3408215)) (node (lf 95669055742114) (lf 129206509461699) (lf 8523735147) (lf 1089543))) (node (node (node (lf 1302663) (lf 117659019165736) (lf 1302663) (lf 1302663)) (lf 93696104730989123407757334) (lf 48934106603545) (lf 17114587327)) (node (node (lf 119307280507029) (lf 16644882534) (lf 119307280507029) (lf 119307280507029)) (lf 139100905971869) (lf 15504007363) (lf 3211569)) (node (lf 1324114369164140550) (lf 1026932878448541828) (lf 128108474212521) (lf 3375461)) (node (lf 15906250925) (lf 14832771277) (lf 7449976913) (lf 15436128358))) (node (node (node (lf 10134659219) (lf 138550545711156) (lf 10134659219) (lf 10134659219)) (lf 35737953558553) (lf 6376022091) (lf 3326211)) (node (lf 990895282853224596) (lf 140200551833759) (lf 130307497435301) (lf 3350935)) (node (lf 1384489) (lf 127008023109831) (lf 8781713157805590528170) (lf 3408241)) (node (lf 3288703017) (lf 1712209) (lf 679987) (lf 13422362631)))) (node (node (node (node (lf 1122437) (lf 13422362641) (lf 1122437) (lf 1122437)) (lf 33538661834789) (lf 12544200349672429617172) (lf 16980599019)) (node (node (lf 1252047977019793414) (lf 139650862661696) (lf 1252047977019793414) (lf 1252047977019793414)) (lf 101716973658265) (lf 140202699579599) (lf 3178773)) (node (lf 15235063971) (lf 12953575585) (lf 131407277777063) (lf 3539273)) (node (lf 101716168319113) (lf 119310502109321) (lf 130307900350637) (lf 3473789))) (node (node (node (lf 6198790635083801870468) (lf 117657945423896) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 31339772796951) (lf 122609976631495) (lf 2089087)) (node (node (lf 1253401) (lf 125358687682646) (lf 1253401) (lf 1253401)) (lf 8389140541) (lf 1585318752055590944) (lf 3227941)) (node (lf 125906229436579) (lf 46734412161093) (lf 7047258185) (lf 3539287)) (node (lf 3020251173) (lf 5436448843) (lf 140203773485287) (lf 10200743941))) (node (node (node (lf 1695903) (lf 16644374568) (lf 1695903) (lf 1695903)) (lf 101717107859607) (lf 5973385289) (lf 17114800321)) (node (node (lf 119307817394325) (lf 138554169589866) (lf 119307817394325) (lf 119307817394325)) (lf 1135012671898615964) (lf 1876069) (lf 3473717)) (node (lf 100617059377319) (lf 1468220762355195910) (lf 1925227) (lf 3506533)) (node (lf 8707709976289488486564) (lf 15906611405) (lf 7315726417) (lf 16912449541))) (node (node (node (lf 14161207443) (lf 12214501430) (lf 14161207443) (lf 14161207443)) (lf 31339638497305) (lf 1810525) (lf 3482023)) (node (lf 12819095703) (lf 1144019871287591070) (lf 1062975421309026468) (lf 3473729)) (node (lf 89462576903014139050622984) (lf 1646665) (lf 1941613) (lf 3506545)) (node (lf 106114751783081) (lf 114912858317001) (lf 2056371) (lf 14362402902))))) (node (node (node (node (node (lf 1335431) (lf 2031623) (lf 1335431) (lf 1335431)) (lf 1466419) (lf 712787) (lf 8523800679)) (node (node (lf 1243039678253408260) (lf 16644489270) (lf 1243039678253408260) (lf 1243039678253408260)) (lf 101717107974313) (lf 8389369941) (lf 3178765)) (node (lf 4362346521) (lf 35738356228129) (lf 57731273252903) (lf 3227973)) (node (lf 89464347826477860678565896) (lf 99135754527523827993837576) (lf 68726792478821) (lf 3473779))) (node (node (node (lf 73735) (lf 15704342545) (lf 73735) (lf 73735)) (lf 11363464594523139899412) (lf 52232641372183) (lf 208915598770236)) (node (node (lf 118207768879251) (lf 128656283091016) (lf 118207768879251) (lf 118207768879251)) (lf 136902151184537) (lf 139652943691934) (lf 3277079)) (node (lf 1351717) (lf 7121298999747529801888) (lf 1071984270166999206) (lf 3375445)) (node (lf 8560118005452542083208) (lf 8560262142083443769480) (lf 1135037413930598604) (lf 3408255))) (node (node (node (lf 368645) (lf 138548666662936) (lf 368645) (lf 368645)) (lf 30239992635415) (lf 999917878962176150) (lf 1720444884026638398)) (node (node (lf 48930482233365) (lf 139652339056726) (lf 48930482233365) (lf 48930482233365)) (lf 68723839311925) (lf 7181475939) (lf 3375401)) (node (lf 8412490009117514285188) (lf 11953940565911115702276) (lf 128108608659657) (lf 3375457)) (node (lf 7315365933) (lf 6241755205) (lf 140203773452495) (lf 13422362629))) (node (node (node (lf 270353) (lf 109963242962996) (lf 270353) (lf 270353)) (lf 855785096552431766) (lf 119311441666201) (lf 3187075)) (node (lf 7969822190145161576596) (lf 8523341879) (lf 13134568226422339960868) (lf 3424567)) (node (lf 127005875298467) (lf 127007083520195) (lf 13355938164705535279146) (lf 3506535)) (node (lf 12819226795) (lf 13893198023) (lf 1657385142991847472) (lf 1187847)))) (node (node (node (node (lf 1597603) (lf 17046683655) (lf 1597603) (lf 1597603)) (lf 12282405043) (lf 48933972369429) (lf 7986798647)) (node (node (lf 702645114753925252) (lf 12885590080) (lf 702645114753925252) (lf 702645114753925252)) (lf 136902151184567) (lf 14832730268) (lf 3293453)) (node (lf 106113677893785) (lf 11806208975238779568176) (lf 108203214782563847118798886) (lf 3227975)) (node (lf 128104447402149) (lf 128106595147973) (lf 7315693645) (lf 3449251))) (node (node (node (lf 1122439) (lf 17046683665) (lf 1122439) (lf 1122439)) (lf 103915996881045) (lf 103367511405016791359471638) (lf 1711436585126035516)) (node (node (lf 100615985488019) (lf 14362001492) (lf 100615985488019) (lf 100615985488019)) (lf 499755) (lf 6376071201) (lf 3424537)) (node (lf 55528894341157) (lf 15235326147) (lf 1908841) (lf 3490133)) (node (lf 7181017131) (lf 181426532745291) (lf 1135037413527748780) (lf 3539327))) (node (node (node (lf 1679533) (lf 105564391079976) (lf 1679533) (lf 1679533)) (lf 93696104730989123407855654) (lf 1777753) (lf 17114816703)) (node (node (lf 84628054252200188107210760) (lf 138553766936676) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 106115557138589) (lf 15369789635) (lf 3506473)) (node (lf 56628540153895) (lf 125907840344261) (lf 128108608430249) (lf 3490145)) (node (lf 15906218155) (lf 14832738507) (lf 1076488969238724782) (lf 14362386518))) (node (node (node (lf 1319057) (lf 126455917625396) (lf 1319057) (lf 1319057)) (lf 31339772813353) (lf 119311374549144) (lf 3252619)) (node (lf 10805813397) (lf 140200686117039) (lf 130307766132933) (lf 3178809)) (node (lf 8486322021408760414342) (lf 118211393151171) (lf 138004616011979) (lf 3285391)) (node (lf 16040583343) (lf 16040714439) (lf 974899) (lf 12080021511)))) (node (node (node (node (lf 172037) (lf 12080021521) (lf 172037) (lf 172037)) (lf 12282388627) (lf 12544200349672429731860) (lf 16711884985)) (node (node (lf 1237015) (lf 128655746220096) (lf 1237015) (lf 1237015)) (lf 106115288703145) (lf 1040479) (lf 3244303)) (node (lf 11208532131) (lf 11806208974138999439392) (lf 108203214782563297027211302) (lf 3424585)) (node (lf 128104447402121) (lf 119310502125705) (lf 68726792429645) (lf 3391869))) (node (node (node (lf 40134926082057) (lf 105563317338136) (lf 40134926082057) (lf 40134926082057)) (lf 846776247694688404) (lf 119311441748119) (lf 16980484317)) (node (node (lf 6715326495144419672198) (lf 2031700) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1548349) (lf 1585318752055656528) (lf 3211553)) (node (lf 95119098552483) (lf 14161633475) (lf 7047274569) (lf 3424599)) (node (lf 128654538801323) (lf 113263389532354) (lf 8523735143) (lf 139269))) (node (node (node (lf 1433735) (lf 125355600674856) (lf 1433735) (lf 1433735)) (lf 93696104730988573316399126) (lf 5973401673) (lf 1148555359906676926)) (node (node (lf 101715094462601) (lf 138553901154406) (lf 101715094462601) (lf 101715094462601)) (lf 864795044384964764) (lf 15504007331) (lf 3375413)) (node (lf 96218610196643) (lf 1026932878649892996) (lf 136904835670185) (lf 3391845)) (node (lf 12684992677) (lf 15906513101) (lf 7449944145) (lf 15704342533))) (node (node (node (lf 12013707411) (lf 139650057355316) (lf 12013707411) (lf 12013707411)) (lf 31339772715033) (lf 778323) (lf 3350935)) (node (lf 10805829783) (lf 864796144030826654) (lf 1062977070778040516) (lf 3375425)) (node (lf 26940786663461) (lf 7896134315035445444742) (lf 9224444023324234301610) (lf 3441009)) (node (lf 4362477613) (lf 5436448841) (lf 1666396739890462770) (lf 13422878792)))) (node (node (node (node (lf 1220741) (lf 688145) (lf 1220741) (lf 1220741)) (lf 93089501971846011145191444) (lf 1761367) (lf 17114816747)) (node (node (lf 10256777044238889312262) (lf 13422461000) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 136901614280873) (lf 140202699579551) (lf 3195157)) (node (lf 11476983971) (lf 12953559225) (lf 128108608413863) (lf 3162443)) (node (lf 128104447385737) (lf 8560262142083443769540) (lf 139104127639757) (lf 3506557))) (node (node (node (lf 7379382255801213173892) (lf 125354526933016) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 34638441930775) (lf 122609976631447) (lf 69826975227999)) (node (node (lf 18143619768341) (lf 126458199326806) (lf 18143619768341) (lf 18143619768341)) (lf 4094074925) (lf 1585318751787155488) (lf 3309861)) (node (lf 99517413531813) (lf 55530505183301) (lf 7047258153) (lf 3359067)) (node (lf 3288703013) (lf 5167996997) (lf 131407411994831) (lf 11274616837))) (node (node (node (lf 1695919) (lf 138549740404776) (lf 1695919) (lf 1695919)) (lf 105015642742935) (lf 5973385241) (lf 16980582593)) (node (node (lf 119307280490633) (lf 139653681234026) (lf 119307280490633) (lf 119307280490633)) (lf 1564735) (lf 59930162274341) (lf 3506485)) (node (lf 127005338443943) (lf 1468229558448218118) (lf 61030211084363) (lf 3359079)) (node (lf 11879702695) (lf 8707854109071898132676) (lf 1657385143260479568) (lf 16912523388))) (node (node (node (lf 945853788350218387) (lf 117659958689846) (lf 945853788350218387) (lf 945853788350218387)) (lf 35737953443865) (lf 761941) (lf 3514795)) (node (lf 14966579351) (lf 1144019320927797406) (lf 1062977070777794724) (lf 3506497)) (node (lf 89464347826477860678582308) (lf 44535120453701) (lf 7315742821) (lf 3539313)) (node (lf 106114751766697) (lf 114912791199888) (lf 1859795) (lf 15301640199))))) (node (node (node (node (node (lf 1597575) (lf 2031751) (lf 1597575) (lf 1597575)) (lf 3691421747) (lf 14430134467) (lf 8523800663)) (node (node (lf 99516071190675) (lf 138550679928886) (lf 99516071190675) (lf 99516071190675)) (lf 101717107974297) (lf 8389369933) (lf 3195149)) (node (lf 1297071879269580816) (lf 35738356162593) (lf 61029808365639) (lf 3342661)) (node (lf 97318121824421) (lf 99135754527527676485877768) (lf 59930565189709) (lf 3506547))) (node (node (node (lf 188423) (lf 2031633) (lf 188423) (lf 188423)) (lf 11363464596172608667668) (lf 103367511432038939215151174) (lf 208915598639164)) (node (node (lf 100615985504407) (lf 16644636744) (lf 100615985504407) (lf 100615985504407)) (lf 136901614182553) (lf 6376104017) (lf 3326231)) (node (lf 29140078370853) (lf 13356277955) (lf 1044962122311188646) (lf 3391829)) (node (lf 8560118009301034123400) (lf 8560262142083443753096) (lf 1135037413930598572) (lf 3441023))) (node (node (node (lf 1207006484530069508) (lf 139648178307096) (lf 1207006484530069508) (lf 1207006484530069508)) (lf 34638307581975) (lf 972895731106496662) (lf 14093884494345342271550)) (node (node (lf 84628054144109948558278664) (lf 126459138850916) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 68723839311917) (lf 7181492323) (lf 3408169)) (node (lf 8412526037914533249156) (lf 112713432342723) (lf 128108608659625) (lf 3408225)) (node (lf 11879686315) (lf 7315628109) (lf 140203773452463) (lf 13422862408))) (node (node (node (lf 401425) (lf 12080283700) (lf 401425) (lf 401425)) (lf 855784546461073558) (lf 136903762043033) (lf 3195139)) (node (lf 7969822186296669536392) (lf 106115691372719) (lf 130307766132963) (lf 3473719)) (node (lf 127005875364007) (lf 118211393167559) (lf 138004750246123) (lf 3359083)) (node (lf 16040452267) (lf 14966972619) (lf 1657384043480219696) (lf 1105937)))) (node (node (node (node (lf 873787397950718084) (lf 17046757502) (lf 873787397950718084) (lf 873787397950718084)) (lf 12148170915) (lf 51132995625029) (lf 7986667575)) (node (node (lf 810731505810817156) (lf 117660629778496) (lf 810731505810817156) (lf 810731505810817156)) (lf 101717107875993) (lf 16913244316) (lf 3326221)) (node (lf 864779649745649808) (lf 11806208975238779568160) (lf 108202919607636519910162470) (lf 3342663)) (node (lf 97318121824393) (lf 110514274869385) (lf 7315693613) (lf 3187075))) (node (node (node (lf 1237127) (lf 92369177608216) (lf 1237127) (lf 1237127)) (lf 846777897163571364) (lf 103367511432038939215052822) (lf 16980599021)) (node (node (lf 118208171532435) (lf 15301640276) (lf 118208171532435) (lf 118208171532435)) (lf 516139) (lf 6376005665) (lf 3473689)) (node (lf 10773132750418941878276) (lf 13624729795) (lf 7047274597) (lf 3539285)) (node (lf 163834346438699) (lf 113813212455107) (lf 1957999) (lf 57349))) (node (node (node (lf 918828892453732484) (lf 109962437656616) (lf 918828892453732484) (lf 918828892453732484)) (lf 93696104730989123407855638) (lf 5973401685) (lf 17114718431)) (node (node (lf 84628054252200188107194376) (lf 139653278580836) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 139101174472885) (lf 15369789603) (lf 3522857)) (node (lf 1324087979945549830) (lf 918844288368394372) (lf 136904835899593) (lf 3514795)) (node (lf 11879686309) (lf 15906480331) (lf 1144045712696787118) (lf 15301640197))) (node (node (node (lf 1450129) (lf 128654940913716) (lf 1450129) (lf 1450129)) (lf 31339772813337) (lf 136354006106264) (lf 3260675)) (node (lf 12684894365) (lf 140200686117023) (lf 130307766132901) (lf 3359035)) (node (lf 8486322024707362447494) (lf 127007486173379) (lf 9224444023324234498250) (lf 3342703)) (node (lf 8781505959783715651750) (lf 16040845519) (lf 811091) (lf 12214255623)))) (node (node (node (node (lf 303109) (lf 12214255633) (lf 303109) (lf 303109)) (lf 819754100241744018) (lf 12544182333624451366932) (lf 136904768684216)) (node (node (lf 47832447000599) (lf 16644571200) (lf 47832447000599) (lf 47832447000599)) (lf 106115288703129) (lf 8523604055) (lf 3260687)) (node (lf 11476967587) (lf 12953575613) (lf 128108608643271) (lf 3457353)) (node (lf 97318121808009) (lf 128106595147913) (lf 139104127639781) (lf 3416479))) (node (node (node (lf 79790579942186610048679940) (lf 109961363914776) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 846777897163456660) (lf 122610110881991) (lf 16980484285)) (node (node (lf 7895918115861830975622) (lf 16912449620) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4362575925) (lf 12986931216839938277408) (lf 3277089)) (node (lf 99517145063587) (lf 8338874188302428700867) (lf 7047274537) (lf 3473751)) (node (lf 128654404575394) (lf 128656686547147) (lf 69826438324327) (lf 1187845))) (node (node (node (lf 1695879) (lf 126455112319016) (lf 1695879) (lf 1695879)) (lf 101717107957911) (lf 5973401625) (lf 17114833145)) (node (node (lf 119307280507017) (lf 139653412798566) (lf 119307280507017) (lf 119307280507017)) (lf 1135012671898681516) (lf 15772442819) (lf 3391797)) (node (lf 100616656707747) (lf 1630279) (lf 1049465172316979368) (lf 3424613)) (node (lf 15906218149) (lf 14832738501) (lf 7449944113) (lf 2031621))) (node (node (node (lf 14161191059) (lf 105565330604086) (lf 14161191059) (lf 14161191059)) (lf 35737953542185) (lf 778315) (lf 3416479)) (node (lf 12819112095) (lf 1144019871287656622) (lf 1062977070778040484) (lf 3408193)) (node (lf 57727112241189) (lf 8486430125394151096454) (lf 9224435015574619766954) (lf 3457393)) (node (lf 4362477609) (lf 663629) (lf 2056419) (lf 688135)))) (node (node (node (node (lf 1351813) (lf 14362001425) (lf 1351813) (lf 1351813)) (lf 11363464596172608782372) (lf 48934106488855) (lf 139654890217706)) (node (node (lf 1252047979033059334) (lf 117661166649416) (lf 1252047979033059334) (lf 1252047979033059334)) (lf 136901614280857) (lf 139652943757518) (lf 3162391)) (node (lf 15235080355) (lf 12953559217) (lf 127008828350631) (lf 3195211)) (node (lf 6789194545579406164104) (lf 7969930299079227113608) (lf 139104127639725) (lf 3539325))) (node (node (node (lf 7379454313395251101828) (lf 126454038577176) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 31339772698647) (lf 118211661586583) (lf 1720444884563640414)) (node (node (lf 13745439023113) (lf 128657222615126) (lf 13745439023113) (lf 13745439023113)) (lf 8389107765) (lf 1585317652275527712) (lf 3211559)) (node (lf 125906229469349) (lf 55531042054213) (lf 57731139051561) (lf 3391835)) (node (lf 7315267629) (lf 7315497035) (lf 131407411994799) (lf 12080021509))) (node (node (node (lf 927837191354318982) (lf 139649252048936) (lf 927837191354318982) (lf 927837191354318982)) (lf 855785096552530086) (lf 48933972287513) (lf 17047716088)) (node (node (lf 119307817394313) (lf 16913465468) (lf 119307817394313) (lf 119307817394313)) (lf 4362592311) (lf 13134568226422340206660) (lf 3522869)) (node (lf 127005875314855) (lf 1468229559387742214) (lf 61030076801099) (lf 3408231)) (node (lf 12819243183) (lf 14027448523) (lf 1657385143260479536) (lf 17046683653))) (node (node (node (lf 1220629) (lf 125356540198966) (lf 1220629) (lf 1220629)) (lf 11511056563710617616408) (lf 1024093) (lf 3547567)) (node (lf 14966841503) (lf 1581121) (lf 1892455) (lf 3522881)) (node (lf 89464347790445215167578120) (lf 40136939708425) (lf 8389501035) (lf 3359091)) (node (lf 797232803100295312) (lf 1728595) (lf 1859763) (lf 15435874311))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x239645a844f1181 0x111a473c15f0a4d 0x56429348e98156 0x101c204800e91d7) (w 0x23be33c879891db 0x1a4a478c69300a1 0x23ce02886670f22 0x110a47ac60b0a15)) (q (w 0xb1431248f786d6 0x190247dc58b11f3 0x239a47ec60905ca 0x167402748ff8bfe) (w 0x1e8c370459f8b3e 0x198c3c786849203 0x2481c001008e 0x1432482c6650cc6))) (q (q (w 0x19a434349078b62 0xf3c0274687808e 0x24262b8857903b2 0x2485c6810e49) (w 0x180a486c6690cce 0x242c398490f89a2 0x244e0a6824c9223 0x1d6248ac097049d)) (q (w 0x1fc20a49178cf6 0x23ce47980009233 0x1b9c3b1c7790ec5 0x247626786029237) (w 0x17a48fc7a30d89 0x1e8c3b3492183da 0x149a492c7931247 0x158a493c1590a96)))) (q (q (q (w 0x17a494c4c50afa 0x2482495c5c707da 0xf641a7492187da 0x1c0a496c4f909ee) (w 0x93a497c71d0f1e 0x1b94110830f017a 0x1a0433c86d50dea 0x24c610387a10f4e)) (q (w 0x138a499c4c309c1 0x1e8c3ae4935867e 0x82415f821e926f 0x149c2fe84469273) (w 0x24ee1b5854908c6 0x24f6106828904c5 0x24fe321865b0fbd 0x12a423a84130f91))) (q (q (w 0x1f0c49f8019002a 0x1e8439381050827 0x1c4438986810cee 0x19b4386835f070a) (w 0x24ec3e280510d2a 0x1ed400c80130f5e 0xabe3e587d1055e 0x1f5a23ac403082d)) (q (w 0x25c124814d055e 0x5e40a580c3012a 0xabe34a805082f3 0x24fe35184a98cda) (w 0x1ebc20e8941813e 0x12a436049438f6a 0x1ebc0a9c1530953 0x24f43eb46c18f6a))))) (q (q (q (q (w 0x1b5410ec21d0f7e 0x17d24a2c017002a 0x19a436881af098e 0x1a043bf80510d26) (w 0x1014360860b128a 0x5e43e089430f96 0x25402287b50f5e 0xab4158814b0182)) (q (w 0x5e649d87d6808b 0xd7c34a878b0e19 0x1f141c281af80a2 0x1b3433e871902f2) (w 0x5c00987af030a 0x1f2c3e887b50032 0x19a61b5852682f3 0x1a4e49d85410f89))) (q (q (w 0x25c3e581790fae 0x52c06180c1012a 0x1e343d346c18fa2 0x1f0a4a1c7350da3) (w 0x1b040a94947820a 0x54e02287b50f5e 0x1b1c33b86d70439 0x5c00a8013030a)) (q (w 0xab415880c1012a 0x54c0a685370f82 0x1c62022c14b008a 0x8761c281538cfa) (w 0x1c9c15983090825 0x1a0433b86ef0f42 0xd7c1c287110e26 0x14434a866d0e1a)))) (q (q (q (w 0x1ed400c80130f5e 0x5e43eb893b0f8a 0x924123814d0fa2 0x30c0608095048a) (w 0x5e63e580450296 0x1f6a122c1530d99 0xc2415f87c30cba 0x99414687c2855b)) (q (w 0x142158c2dd060e 0x19b434a87b50f5e 0x5e4184c09f0d46 0x1a0437741798f5e) (w 0x82415689450566 0x1f04158893d0f7e 0x82411142ad8296 0x24f43df8017002a))) (q (q (w 0x1b1c33b86d70563 0x1f043eb82ad030a 0x5c0098179012e 0x1140a580c1012a) (w 0x53434987d0808b 0x25040a587d7012a 0x1143da87af0f96 0x5e62028416808b)) (q (w 0xab600c80150f92 0xac436e867d0e5a 0x25c3e087d70296 0x30c0608095008a) (w 0xac626184e2808b 0x1e82209c47f0c4d 0xa7430b466d8f46 0x190433687108d27)))))) (q (q (q (q (q (w 0xfe434ac5b50712 0x118c32d87c50fbe 0x1b0600c80130c2e 0xdcc21b810100bd) (w 0x132430b85270632 0x1c9a18cc7b70f62 0x106c38986ef8f2e 0x1f6c1fc84850712)) (q (w 0x24ec3e2865d0f92 0x1f0c15186c10fa2 0x6400a8013020a 0x1cb43a786dc8d83) (w 0x1caa4a0c2230e1b 0x105c4a2c7590ef2 0xffc1ab84469293 0x1dfc38985f5070a))) (q (q (w 0x1d4c3aa86810cee 0x6400b801309c6 0x1d5449a87c89297 0xfe41c487130cee) (w 0x253600c80170026 0x25324a7c67d0e59 0x1f143e787d10986 0x1b042aa85510a96)) (q (w 0x25412482470fae 0x1143de814b0186 0xa1413142498f96 0x1b0c0a746c1841a) (w 0x92404f86a50ce2 0x1f12124c0450f5e 0xa8c30b84630a6a 0x19c629681050f86)))) (q (q (q (w 0xa8c0d381fb0631 0xf408181050f86 0x1ec43db80111276 0x14ec3e743198176) (w 0x1f4449d87c50632 0x1f5c296814b0ce2 0x1f2c02287bd012a 0x19fc36f42498492)) (q (w 0x1ebc254814e8633 0x11412480970f6a 0x53e2d78524808b 0x926106828304c1) (w 0x190a254c4910889 0x19dc3af4671892a 0x1b7e3aa850d0d87 0x1a043e4872508e9))) (q (q (w 0x6400a824d0dc2 0x196c4a347b58416 0x93448086d4928f 0x5c00a82070446) (w 0x2546105824c929b 0x1f7a4a9c5430c2d 0x1ed63da8609128e 0x251e00c801508e9)) (q (w 0xc2248fc91f0f41 0x30c06087af0f6a 0x1b52022c7d7008a 0x150c29147b58cda) (w 0x1e5c3ca49558992 0x196c17287de92af 0x1f224adc7c312b3 0x1b7433e872d128e))))) (q (q (q (q (w 0x9843df82050446 0x256c3e0828d0492 0x543eb81050f86 0x30c0608095002e) (w 0x13a022c04505ba 0x1e8c3bf495b8b46 0x1b2a4aec5f50daa 0xaec31346cb8cf6)) (q (w 0x834144826092bf 0x258e15b822692c3 0x5e24b2c4990c85 0x1ef20bcc019002a) (w 0x1e6420949678302 0x88c4b4c6d90cf2 0x81432e87db057e 0xa344b082610f7e))) (q (q (w 0x1f0400b80150fae 0x1c94156496b8f86 0x125c32187a10d02 0xbac3ef896d8c0e) (w 0x1f0c3e0896b05ba 0x30c0228097020a 0x1f5a022c0950182 0xb8c33840c18cae)) (q (w 0x3043ef80c38c12 0xaec16f830e8183 0x1a043d080c10fb6 0x1ab433c86f90d52) (w 0x11400a8013019e 0x1a4a060c7c104e6 0x5343e8496b8aaa 0x25c615b830e92df)))) (q (q (q (w 0x1ef24b9c45d0f91 0x24ec3e88555029a 0x25cc06049758296 0x1b843d186f48183) (w 0x14562db85148dc3 0x1f5a4bbc9370e89 0x188a4bcc7df0cb6 0x1e6432084bf0ba6)) (q (w 0x19dc33c87a10e8e 0x1c9439387290d02 0x1f6c3e484850836 0x6400a87d70cba) (w 0x1ac63a786b092f7 0x1144b9897b12f1 0x25cc304897892e7 0x25e63cb875492e7))) (q (q (w 0xfe41c4497b8e26 0x64009852d12fb 0x26063cb86d692ff 0x259a4acc9590fad) (w 0x5c009852d0aaa 0x1f0c4ac897292cf 0x1bda060c7c10182 0x8e418449599302)) (q (w 0x1e82060c7af0182 0x19f43ce43099216 0x1d22485c72d0c4e 0x1ca425f89738cf2) (w 0x26160f4805e9307 0x33c11389810d55 0x261e00b80150026 0x18fc4c4c66d0e89))))))) (q (q (q (q (q (q (w 0x26361b585229317 0x25924c7c9790d8d 0x57c29249918c0e 0x265626185109327) (w 0x1f443e287cf06b2 0x52c0af85550aa2 0x130c28549978a5a 0x25b24cdc5b51333)) (q (w 0x1ca24cec0c108ae 0x242c0bc499f91de 0x124c213490b890a 0xaec48587c89343) (w 0x196c32b87c30fb6 0xd6410e87649347 0x268c3ef421d932e 0x1d960608457133a))) (q (q (w 0x265e13c82ab130d 0x8924cec8ef0db1 0x1f6c4b4c2bf12d2 0x81400b80150cba) (w 0x265c3e1828d04c2 0x1d9416e89610f7e 0x115c04b87c1012a 0x922022c0450182)) (q (w 0x5c15840c185d6 0x1143eb42b18032 0x1d964ce8626808b 0x23b42234997844e) (w 0x23b63e8851d02ca 0x268e07f81e905f5 0x1b224d2c66d0ea5 0x19fc36746c98f1a)))) (q (q (q (w 0x269e4c782b08d9f 0x1f124d4c2890c2d 0x81c111497d92fa 0xa3414c87c10f7e) (w 0x162c3e7854f0c2e 0x19f43cc86dd0c46 0x106c394872d0cf2 0x5c00a87c9090a)) (q (w 0x11fc25a49ab8032 0xd5c2488448935b 0x1c4c3a38383096a 0x121420d87270cee) (w 0x26ac3e283f90f92 0x26ae00c80150026 0xdda4d7c4850835 0x1c4c4bf49b1864e))) (q (q (w 0x88c2f9841692ff 0x26d624a84b89367 0x4c1fc85350d29 0x1d1a34ac6050032) (w 0x106a4dbc7270f2e 0x12141fc89839306 0x6400a865d0fb6 0x1ef436281809373)) (q (w 0x8bc3d0818d0d02 0xb7418b814b0c86 0x4c124893d041a 0x196c3ef828d002e) (w 0x10941c249bb8a5a 0x19f43d087190c86 0x4c36286cd0d02 0x8724dec6070032))))) (q (q (q (q (w 0x152c3e287d10c16 0x14b400c801312d6 0xac44d2863e843b 0x19d434c49bf8b6a) (w 0x544d7467580a2 0xb143ed46998032 0x27062658602935f 0x19824e1c2b10f9d)) (q (w 0x269c3e749c58c76 0x271e0c089a78fa2 0x272631d82ff0cc1 0x1d64320867b0f51) (w 0x1f4415889cb8b6a 0x14b42a8854b0f9e 0x15244e387bc939b 0x1f144b589750a9e))) (q (q (w 0x5c00987c908b6 0x119c30b852d012a 0x271e02287bb053e 0x259a4e1c9c30fa1) (w 0x14b42a78549134e 0x269e22d87c892cf 0x24f40a589670f8a 0x185c04a89c70f82)) (q (w 0x1143dd829f08ce 0x24dc3a949c78f96 0x16d436f82b0939f 0x1f3c3e882470986) (w 0x14b42a8854b139a 0x1a043d086708dbf 0x7dc0c286c513a3 0xb8c30486df0f7a)))) (q (q (q (w 0x274e29680170026 0x259c3e2869511d9 0x258449e82dd0296 0x1ec400889d30f82) (w 0xa7c2338617012a 0x271c3e580450f76 0x23b60fb81848d2b 0x162c3e785510f7a)) (q (w 0x19e436387990c46 0x1a6439387290cee 0x195c3ed87c9090a 0x5c00986950fbe) (w 0xa7c23386170a5a 0x271c3e580450f76 0x19744d587da8d2b 0x119c04a86950f86))) (q (q (w 0x271c3e580450f76 0xb8c4b087c08d2b 0x14dc476469985ba 0x185a4d5c0170026) (w 0x11543e249c7853e 0x53449e87c093a7 0x259c3de87d10296 0x11543e2896b0a92)) (q (w 0xa7c04a844d0c2e 0x275634a80450f76 0x1a6604a869912d9 0x1d1c1c184250969) (w 0xfe439386770e26 0x1f243e28179090a 0x195c3ed861708d2 0x6400986990fbe)))))) (q (q (q (q (q (w 0x1a6602287bb053e 0x1f14158897912fd 0x152c4b587cf0fa2 0x259a4bfc52d0aa2) (w 0xab24b7c54912de 0x61436386770e4e 0x4c4bf87bd03ee 0x1a64308852d002e)) (q (w 0x12d24ebc9d50d2a 0x12141fc872912e6 0x11a43e487c502f2 0x2766184863e92e7) (w 0x3a408189b90f91 0x1ef44b787c5007e 0x185c4dd87c112fe 0x125c30389d512e6))) (q (q (w 0x197432d87db0fbe 0x2543db87b10022 0x1a5402287bb053e 0x1cc234ac9d70f86) (w 0x244421347318f46 0x1cd63c6873492df 0x190a4bfc943084d 0x104a4ddc60905c6)) (q (w 0x195c3ed89d5858a 0x275e24889bb0fbe 0x1f241ff847d0831 0x6400a89d7088a) (w 0x19f43d087990e5a 0x1b6436e86810cf2 0x1f0c10382230daa 0x5414982a50f82)))) (q (q (q (w 0x1a543df8095002e 0x275e02287bb08ce 0x265e00b8015132d 0x19ec10286db0445) (w 0xac43e0875904c6 0x1f3c3e8814b12ea 0x542a7854912ce 0x1f1233dc52d002e)) (q (w 0x185c3e4867b08b6 0x119c34a87bf012a 0x1f2c4eb80450f76 0x12144cb47598fae) (w 0x1c9c4d94975858a 0x6400b80150dae 0x14b433d897c9367 0x1c4c00c80130c2e))) (q (q (w 0x1d643e489b30cee 0x2543e5846713ae 0x1a543df80450f76 0x125c4dd467b8fae) (w 0x195c4d7830c8eb3 0x4c0fb817b048e 0x14943e84247802e 0x52c0a685af0982)) (q (w 0x108c4a686410bea 0x91c3ef89bb05c6 0x1dfc3d086c70dee 0x1b5436b86810cee) (w 0x1ef4103860f0446 0xa9c30987c10f86 0x5c00a8293054a 0x1a543df80450f76))))) (q (q (q (q (w 0x25363cb86c68847 0x1f44158898f1355 0x153c2a487bd0f9e 0x1f1430b852d0aaa) (w 0x25f6211844d08aa 0x1ef447d85510f9d 0x195c12387db0c2e 0x1bdc3cc87590fbe)) (q (w 0x19dc33c87a10d8e 0x1b5436b86d90d02 0x5c00a82070446 0x91e21186950f7e) (w 0x1f6c162847f132d 0x1f144de8180932f 0x52c4e689670f7a 0x4c130826305ba))) (q (q (w 0x181c2968095002e 0x1a043d0899092cf 0x81411186d505c2 0x265c32b87df12ce) (w 0x1efc00b80150c2e 0x1f044be84230d2a 0xc0425e4247848e 0x89c1fc896d092e)) (q (w 0x1d1c32b86dd0fbe 0x1cb433b87db0cfa 0x1f140bc89b312ea 0x25f412384690f92) (w 0x1143dd8017002a 0x1f42123c6950f7e 0x153c2a487cf137e 0x1f1430b83018a5a)))) (q (q (q (w 0x1cb624b860708aa 0x1c4c33b86d71271 0xc043e283f90712 0x4c39686170a5a) (w 0x181c24b8019002e 0x259e22689728daf 0x1f6c3ef84970dae 0x91c3e1865d0cb6)) (q (w 0x1a543df80450f76 0x91e3eb867b0846 0xab2211c57b0bc5 0x125c4b942ad889a) (w 0x197432d87db0fbe 0x119c3e586990f86 0x1143dd8617089a 0x130c4d3894a8cf7))) (q (q (w 0x25ac3e787d10f8a 0x9c43de85510a96 0x14b404a82410476 0x153c2a489c28477) (w 0x116c1c446958a5a 0x6400987c907f2 0x1d5438c86950f8a 0x1b1c36686770cfa)) (q (w 0x1bb414081f702fe 0x24f434f814b0cca 0x1ebc11d87c1013a 0x11404a80170026) (w 0x1efc33d86110a5a 0x1f2c3eb824704d2 0x1a544e587d08477 0x116c4dc42818a92)))))))) (q (q (q (q (q (q (q (w 0xfc07481030f92 0x8f436f82810f8a 0x1edc3d880110482 0x9a402287bb012a) (w 0x8f632d87df0c22 0x9fc34f878f0dd9 0x8ec3e1823d013a 0x1efc33d80450f5e)) (q (w 0x2763eb824704d2 0xd6415889cf0a21 0x1f3c3e887c50986 0x1ef42a8854b12d6) (w 0x14b4120823f04e2 0x25ac4e9821c8477 0x11440bc423f8c22 0x1d5434a87c50f92))) (q (q (w 0x5fc36386770e4e 0x52c11f87bd03ee 0x4c11d87c1127a 0x18442968095002e) (w 0x3a211dc2690cf6 0xc0410e831b007e 0x125c3968961127a 0x8f43ef87c10c0e)) (q (w 0x27411d87c30cb6 0x1ec4008867b0c22 0x1143dd80950f6e 0x1efc12382690fae) (w 0x8762338616813b 0x1e4a11dc0450f76 0xb14485423d8cda 0x125c18284bc847f)))) (q (q (q (w 0x195c3ef83f912da 0x19dc3a3823f0fb6 0xab43e487c50e4e 0x1f2c30b844d08d2) (w 0x9a402287bb0476 0x90611e8622847f 0x185a11dc2690475 0x8ec3e5849712ce)) (q (w 0x197432d87db0fbe 0x1143dd823f0f86 0xc0c4e6423b84d2 0x16d430283f90bca) (w 0x23ec3ed86570fbe 0x19dc33c87730f32 0x1f1415887550eae 0x152c2aa87cf0fa2))) (q (q (w 0x14b413b87bd0aa2 0x1f6c1048968847f 0x8ec11f87c30cba 0x1f5c04e8017002a) (w 0x52c131409d848e 0x8fe26885228477 0x12e2123c2e51321 0x594131427f8926)) (q (w 0xab62bd84f48503 0x982180c7790e2d 0x55c13143038c02 0x19960aa81a4860b) (w 0x148a33bc34909f1 0xb3c118467986d2 0x158423985f48cf7 0x1e4c34087670efe))))) (q (q (q (q (w 0xd4067467d8c56 0x132427c469984f6 0x150429d88548d3f 0x213c29e88a08daf) (w 0xf5c1a746d78dae 0x1b7e145825e87af 0x2d2376c15f034d 0x12416b471780f2)) (q (w 0xf2c1a942d785b2 0x1e3c38e42d98652 0x4ac13d82228e33 0x191238ec5ed0102) (w 0xeac481472785c2 0x1d560d684790e5b 0x1d9e26f89450821 0x20411047af867e))) (q (q (w 0x25161ac84269217 0x137a4a5c94909bd 0x20420a4967867e 0x11a4b6c40112d3) (w 0x52c28646858d0a 0x1edc03088f292e7 0x81c12740618fca 0x7040de83148f6f)) (q (w 0x1afc3c886668fcb 0xad411746678002 0x25d610585f48d7f 0x137a4bec4930855) (w 0x161e26285870682 0x93a4cbc5850c49 0xcf426f49a785be 0x26be2db850c9357)))) (q (q (q (w 0x17724d9c3f90bcd 0x83411749b987f2 0x23bc3ab49bd8512 0x26fe16f824c91df) (w 0x121420a899f0c55 0x125c31f462b8802 0x16cc4e5c6071387 0x19fe33f86fe939b)) (q (w 0x24a2338c2e10ce1 0x59429346ff8eaa 0x274e0b2852a939f 0x10524ebc47f0c45) (w 0xa4413149db8802 0x277e4d284e093bb 0x18fa4f0c3570741 0x100420849e38b66))) (q (q (w 0x279e19f841093cb 0x10aa4f4c1f70bbd 0x7dc0c149eb812e 0x27ae30789ea93db) (w 0x10424b7c96f13b5 0xd6419f84271222 0x1e024f7c60b0802 0x1ba24f8c7330f2e)) (q (w 0x15e24f9c7390e9e 0x13442b749f58366 0x1eac4a7841093ef 0x1d863c6876093f3) (w 0x1e3437249fb8f4e 0x9344fec7a70dcb 0x280617189bb13ff 0x17d428686c30f01)))))) (q (q (q (q (q (w 0xfe425a46c3829a 0x1432502c45b1407 0x2041114a07829a 0x282e08284b89413) (w 0x118c30b4a0d88ba 0x152423183a4941f 0x5d42ef4a1186d6 0x285619c839e9427)) (q (w 0x1d2250bc12b1265 0x82410f4a198d92 0x2876103821e9437 0x287e2d884c70a15) (w 0x1982510c29301d1 0x1d1a511c617051a 0xb843214a2592ae 0x1e4c34087a1144f))) (q (q (w 0x28ae11e863e9453 0x1dc2516c23d0c4d 0x1e863d08a2f8f46 0x24dc3c94a318bba) (w 0x28d64fd85129467 0x188a51bc5b50c7d 0x1a063ae86810f26 0x189a51cc7310e89)) (q (w 0xad43134a3b857e 0x28fe51c84b8947b 0x1e52520c10513d6 0x1d9410f4795929a) (w 0x253649285628ecb 0x1d32521c57f0c45 0x262425c474d8e9e 0x291e26284e0948b)))) (q (q (q (w 0x102e004800d0815 0x27ac17189f3049d 0x18fa524c09704e6 0x25fe2da835912fe) (w 0x1902523c57d148d 0x151c27c4a4b85c2 0xe02526c4c9027e 0x1de43bb4a4f87f2)) (q (w 0x294e162862694a3 0x18fa52ac5430a49 0x11545014a5793f6 0x18fc36887829407) (w 0x294437d46d18bea 0x296e10b860294b3 0x142c52ec7630e6d 0xa841924a5f884e))) (q (q (w 0x130c2c5896694c3 0x2996106860294c7 0x2c1b880b50895 0x1bae38086ea94cf) (w 0x266a534c78d0e29 0x1ab2340c58b0d02 0x1e343ab46ad8f1a 0x29ae47784e08eaf)) (q (w 0x1ca2536c53b0c46 0x267c20847298f1a 0x162c19f8a6f8c46 0x29ce0fb85e694e3) (w 0x138253ac5850c45 0x182c52f4a778b1e 0x1a5c3b686a494bf 0x109a53cc0510132))))) (q (q (q (q (w 0x1a4253dc5f513e2 0x27c44f546918f1e 0x1314468497592ea 0x3452d49f18986) (w 0x1f244794a5b8016 0x112a53ec81d0fee 0x100c4f34a7f81f6 0x100c2084a8188b6)) (q (w 0x261601889849507 0x1d9a3c0c7810be9 0x26fa3b3c40308b6 0x1eba542c2710416) (w 0x8427c47af8986 0xaec44a492d925a 0x8bc078808c950f 0x113c4f24a898466))) (q (q (w 0x14d42bf85dc9517 0x268a546c3f90b62 0x180413082630ca6 0x1112547c4470892) (w 0x43c07c80f70606 0xe5c547430381da 0xa4c055830301d2 0x12c02682d48607)) (q (w 0xc7418b825e951f 0x25c22c842c9523 0x273e26a89ce9527 0xbda518ca3111f9) (w 0x16a217bc2f900b2 0x99a17cc04b0092 0x181c45e4a9582ca 0x181c4444a9791ae)))) (q (q (q (w 0x183c4624a9990fa 0x21da54cca990c12 0x23f43208a9b85c2 0x2a7e29e89e8953b) (w 0x97a4efc9df13c5 0x16d42864aa182be 0x1c22551c4c30c0a 0x1342d347098f1e)) (q (w 0xd3427a45a58b4a 0x2a964ab87728b4f 0x2aa62ef8aa78c4a 0x1d72555c3b3066d) (w 0xfcc1cf475d945e 0xd8c2214a2f8672 0x2abe2bf88b2955b 0x18fa558c363088d))) (q (q (w 0xf3c2d54ab38b6e 0x2ade4a189ea956b 0x3a255cc0971071 0x177a55dc03908d2) (w 0x148a55ec9c30f42 0x15f44594abf86ae 0x1c163c587049583 0x942561c4c3115d)) (q (w 0xab42ee4ac5812a 0x278c11e8a42958f 0x2a9e55385dc9593 0x1c563c68715070d) (w 0x10ba565c9570e65 0x25c137825113e6 0x1d2a566c2070c1e 0x18923bbc7770ef2))))))) (q (q (q (q (q (q (w 0x17bc26f4acf8afe 0x1264202842695a3 0x11c3a1868c95a7 0x1a4634880508d1b) (w 0x1da227ec34d09f9 0x1e3436c47438f2e 0x52c1ab85268db3 0x2b5601c80ea8ed3)) (q (w 0x12f23b5c7790ed5 0x1e8432047799312 0x2b661fd839e95af 0xc3a56dc03901d1) (w 0x1ae256ec10504f2 0x409886630f1e 0x154430b46638986 0xb6601082d88f1f))) (q (q (w 0x51a0a1c01f0285 0x7c0a24147803e 0x7e00f8148828b 0xd4a0a4c02106a9) (w 0xc40b543538042 0x5c6018817082d7 0x43a0b6c03102d9 0x1bc100410f80da)) (q (w 0x24e00e80928403 0x2e21a7c021069d 0xc40b440b9805e 0x5be018816e82d3) (w 0x2d205bc02f016d 0xcc49040b5805e 0xf6016803c86ab 0xea089c06d0225)))) (q (q (q (w 0x1b4088403b805a 0x446037820280db 0x242037c06f03fd 0x740464091803a) (w 0x7600e808e811b 0xfa038c07107f9 0x841a8402d805a 0x23e0198376807f)) (q (w 0xde20ffc03306e9 0xbc38b42038066 0x8601083d686a3 0x283a1bac0331361) (w 0x187448743778a9e 0x20e00a808286f3 0x249a01bc013006d 0x641a243d789aa))) (q (q (w 0xd0e00c8342868b 0xd7a1aec02b06b9 0xac1ad435f8056 0x546014815086b7) (w 0x27a04cc0270131 0x5c098409f804e 0x4ce00b81328263 0x7e2097c017025d)) (q (w 0x5404241f980ce 0x41e0328106810b 0x24aa04dc0270135 0x14cc50b43fd8066) (w 0x24861538aba8e2f 0x2a8a493c2131529 0x131c28a492b8a5e 0x266e302899a8a2b))))) (q (q (q (q (w 0x198a4d8c60f1525 0x1c5334663802e 0x298e29a8a62942f 0x23ca533c02911e5) (w 0x14c43d74a93804e 0x28063048a008f5f 0x2922536c58b14d9 0x9bc4984a498c1e)) (q (w 0x1a0629786809263 0x2335c66b0001 0x19cc000466f8cde 0x19ce34580468003) (w 0x11a344c689008d 0x1a5c02840478d1e 0x1a2e3c285f480a3 0x17d2347c77f0be9))) (q (q (w 0x1e1c2fa46978f06 0x17d63c485f48eff 0x1aca39cc74f0e71 0x1e8c39e46b38e02) (w 0x1a3e3d1868e8e03 0x1cfa378c7970de1 0x1e5c3c0473d8f2e 0x1a5e3c686968e7f)) (q (w 0x1c7a34ec7910d39 0x1e2c341471f8f22 0x1a8e3c586a28d07 0x19aa35dc78b0d75) (w 0x1db4337466b8f16 0x19ce3b686728cdf 0x1a9a028c76d00a1 0x1bcc00046a78de6)))) (q (q (q (w 0x11e37980468003 0x3a017c02f001d 0x1ec4007405780ae 0x8e011800e8de7) (w 0x3a018c031001d 0x14c00740338066 0x15602a800e80a7 0x3a3a7c7e7001d)) (q (w 0x1fd4007476d9002 0x1e0e407800e8f03 0x3a3c2c807001d 0x1fec00747879016) (w 0xe001805e801f 0x17a002c00500bd 0x9401b4007800e 0x6c01e403780c6))) (q (q (w 0xee00d803a807b 0x1bca00dc01b0059 0x1ecc011402d8022 0x17e3dc874e8047) (w 0x1e02379c7d30ed9 0x1f843c1474f8f8e 0x1e063ec87848edb 0x3a3c1c7dd0f0d)) (q (w 0x181428a400f8f9a 0x1e16297899a8a2b 0x285a3c3c45113dd 0x113c3154789880e) (w 0x1e2e3038abc8c57 0x1e3625d87770bcd 0xc323c8c1291265 0x53412687978dc2)))))) (q (q (q (q (q (w 0x1e8e10582df04e2 0xc523d8c1c90285 0x1e8a3e3c10504fa 0x7342bc47a38c1a) (w 0x153c30b41cd8ade 0xb7c138830c8f9b 0x9dc095821e8fa7 0x185a3f0c2090fb3)) (q (w 0x7540a247e78a92 0x215a3fac2330462 0x4ac49c47fb8a5e 0x20c414988609003) (w 0x1ec608b87b0900f 0x202e01980310a55 0x162c400899d0c49 0x162c4354801857e))) (q (q (w 0x982407ca3b0c46 0xed42bc499b8162 0x23224f7c00d0242 0x20ca50bc57f0b16) (w 0x20ba54ac27d04e2 0x2a5654a884b04e6 0x51200dc06b0035 0x1ae1188237041e)) (q (w 0x83c301811b045d 0x2aee29e88ca9547 0x2e255ec4d30a45 0x11844534adf81fa) (w 0x3f405b4ae19086 0x128c02d849e95c7 0x128e1078602893f 0x14642234ae589b2)))) (q (q (q (w 0x129402c80fd0ba2 0xe1a573c49f07de 0x190a574c3f9006a 0x137a575c60905ca) (w 0x161426f4aed898a 0x16c42b04aef93e2 0x2bac4f1888295e3 0x190c5758a9a95e7)) (q (w 0xb8417288769537 0x2bac302888095eb 0x18144d74af79536 0xfac10149af898e) (w 0x2bee539882e95f3 0x111a57ecaeb1065 0x6ca57fc033005e 0xf9c580c579039a))) (q (q (w 0x58c2954b0380ba 0x79c0f5812282c7 0x2c1e1fb8902960b 0xc32584c53d1099) (w 0x111a585c2df0576 0xe92586caff0666 0x1a587c3e107d6 0x2312588c49b093a)) (q (w 0x1f82589c4950926 0x1c7c1d647e1856e 0x1ed4321471f91e2 0x41a3dac2e10fc2) (w 0x12e4028c0510d6e 0x23ca58bc47d162b 0x1f5e41388050fae 0x21a258cc4931159))))) (q (q (q (q (w 0x19ac3904b1b8926 0x43874b1d875a 0x2c860158b1f86ba 0x19ce08386730d6d) (w 0xac208833f163d 0x1cfc3d246b78986 0x5aa591caeb163f 0x24143814b258426)) (q (w 0x130c5904b278686 0x1fb440a88f29653 0x181c45d4b2b8f7e 0x181c4564b2d919e) (w 0x1d542b14b2f9172 0x2c9a598c7011246 0x11e425a83bd06fa 0x1cf43a68411084e))) (q (q (w 0x1e943d587290e6a 0x204c4794b338f4e 0x93259ac7eb0f7a 0xf045934b378dd6) (w 0x1e8a1bec41106fa 0x124c45d47a383ee 0x1a403284bc9673 0x2cf61fc83869677)) (q (w 0x98259fc09504c1 0x132427a4b418bfe 0x2d160fb89b29687 0x1b425a3c3ed03fd) (w 0x2baa368c4c70b6e 0xb941274ab7956e 0x150c2a788a29693 0x7dc13b830c9697)))) (q (q (q (w 0x2d3e1ac8a5e969b 0x20b440687df11e5 0x2d4e33f87ac96a3 0x10525aac99115ba) (w 0x250c31f4b5788fa 0x113c22a889c96b3 0x2d7651c8a0296b7 0x1a7a337c66f0d49)) (q (w 0x2812352c339024a 0x109a5afc5b51316 0x1d3425a4b219642 0x2d8e4db841096c3) (w 0x2cce22784011665 0x88a5b2c3f91695 0x1a125b3c015002e 0x229238cc3ad0e32))) (q (q (w 0x7dc3e34b6987f2 0x2db6384870296d7 0x50a5b7c0ab04c1 0x2dc627c84f503ae) (w 0x240a5b9c0ab0889 0x212a5bac8230ffe 0x2dde1348293049e 0x12d24b4c45d12d1)) (q (w 0x224a5bcc3f908c2 0x23ca5bdc8910a86 0xeec1d64b7d8fee 0x1ad439181070976) (w 0x1ed4262890d0002 0x2044a08968820f 0xc6415582208d6b 0x9ec04089690e5e))))))))) (q (q (q (q (q (q (q (q (w 0x1ed623e84030412 0x240a4a0c3010d5d 0xd0458e4b7f824e 0x1cf420884c508f2) (w 0x1e9c3d287290d2e 0x28025c0c47d0806 0x4ac2724b83829a 0x16341fb85dc970b)) (q (w 0x2e2601a8388970f 0x2e2e00380030061 0x10aa5c6c097105d 0x25641104b8f8802) (w 0x2e4e0408add1723 0x106a5cac463074d 0xa344194b97867e 0x16cc44a4b99854a))) (q (q (w 0x2e762d988c89737 0x13925cfc5b51125 0xce427d4ba1867e 0x93c49f809a9747) (w 0x10442f78934927f 0x6125d2c33f0a7e 0x2e2a5d3c06300ce 0x111a5d4c16506e6)) (q (w 0x13825d5c46506d6 0x22225d6c68f0ea6 0x23125d7c89b05be 0xadc5c94bb18802) (w 0x190c04a84a89727 0x12a637187a5049e 0x24b25d9c11d0365 0x2ed6264895506e2)))) (q (q (q (w 0x13e25dbc4cb09ed 0x12c41c44bb98672 0xd419f8ba50d32 0xc0448b808108ba) (w 0x1b74358894f0db6 0x1b6e24b8b8e8963 0x21ba5d2c4c909ed 0x16d44364bbb8b66)) (q (w 0x2efe3b1868a977b 0x2f0636e86b10195 0x5400980450195 0x1e743a684b8808b) (w 0x130c29984e29787 0x11c3f18000978b 0x1f8e1d68723008f 0x11fc51d89d10f25))) (q (q (w 0x2c5659d8b14978f 0x240a5e4c47f1475 0x2f425c43c7878e 0x2f36082830e9797) (w 0x82c5a44bcf8576 0x2e4e1048b929693 0x18e25e8c59709f5 0xef41d64bd38b2e)) (q (w 0x1ca439e841108f2 0x100c58b87490e8e 0x2f562a2898c962f 0xac0128b3d0fe5) (w 0xd41af8386967b 0x2f5e0b0825e86bf 0x2f6625e83c30971 0x180a5edc5411711))))) (q (q (q (q (w 0x17725eec21309b2 0x2b721fac3f50b02 0x2f861708bdf856e 0x2dfa5edc3f917b5) (w 0x12d25f1c41b0906 0x103e5bf840f07ee 0x2f9627d87b10aed 0x2f9e146865d110d)) (q (w 0x16cc29284d11129 0xadc5a64be98b5e 0x23da5f5c2e1169b 0x119c51048f788c6) (w 0x11a43f34a218156 0x20643f888f28fcf 0x274437a4bed8f86 0xadc13b81f7061a))) (q (q (w 0x274632e8bed05c2 0x2e2c10a80ad04c1 0xda40b281670f06 0x1524291852506ca) (w 0x26323c1c82b0fba 0x116c45447dd8a92 0xfe42da85dc9057 0x153c2a188a911aa)) (q (w 0x13ec27c857b0a5a 0xce420786970982 0x4940958be3119a 0x9ec040845d0446) (w 0x1f6c41488090412 0x29443d386d90e52 0x103e3d5874d0f52 0x113c5f1c401084d)))) (q (q (q (w 0x2545c74bef86ae 0x1e0c4158b1697e3 0x19d446a84d10e46 0x2f9c2d785b511b6) (w 0x278c16e87b5110e 0x20243218aeb0c7e 0x11f424a82ff1052 0x2ccc1bb88c28f07)) (q (w 0xa944548107119a 0x1d344228479140a 0x1eac20786970e7a 0x11f43c187a70f4a) (w 0x202410484950806 0x274445b86610fb6 0x2ddc3f341078fae 0x130c22788570136))) (q (q (w 0x15dc2cb88551702 0x2164486861b0d42 0x1d54260884f0752 0x11f434b8a0508f2) (w 0x2f840d5882f0806 0x1cf43a6867f0566 0x1eac3d686e50de2 0x82432187a70f4a)) (q (w 0xb843f587bd1026 0x103e32e884d056e 0x103a3c1c2791725 0x41c42e8851092a) (w 0x1a458341078fae 0x28ec51284b4881f 0x19425d47b588fe 0x1cd421847bd80d2)))))) (q (q (q (q (q (w 0x5400b82249057 0x7cc2c985de844b 0x2c1e226861693a3 0x884040881d16f9) (w 0x2f243cc86d9044a 0x2c5e15f820904f6 0x1ef640e84850f79 0x28143ff87e70fe5)) (q (w 0x1fdc3f484850b6a 0x1b6411288f296ef 0x1ef45bb82090f32 0x1e74336874d0c7e) (w 0x2c5c5cc8bc90f26 0x882112c2e5057e 0x125411247bd933a 0x28ea112c2e117da))) (q (q (w 0x8945e3499d933a 0x148a112c1070fae 0x1f742a4885317de 0x2164427885709a2) (w 0x278c50285af0b6a 0x19b43a684950c7e 0x1e643c9879d0e6a 0x89442884851476)) (q (w 0x1f32083c7d7020e 0x120451d422588d2 0x2dde19d8902962f 0x2c5a5bec6d90441) (w 0x186c5e94b8192ae 0x2e660928ba29727 0x1a7a5d1c67f0ea1 0x1a0c3444bc78672)))) (q (q (q (w 0x16342c789028d07 0x2d425f3c5e717a7 0x1d3425d4bef820e 0x2fd651284be97e7) (w 0x25425e6c2e11799 0x4141894bf7829a 0x150c27b4bf984fa 0x2ff6512862297f7)) (q (w 0x1d344ed8bcb171d 0x1eac5e5c7290e6a 0x284c4994bff8f4e 0x276a509c92b0b16) (w 0x1cd43948b8f017a 0xb042c986249803 0x300e19e89028583 0x2caa602c1f30bcd))) (q (q (w 0x1c143444b2b97de 0x84c5eb4705868a 0x121c2c8862297af 0xd7a160c2c10d0a) (w 0x17bc213435f88c2 0x2fbe22a83590a16 0x137a5eac4c917a9 0x30262628c078afa)) (q (w 0x302e1a0858d1709 0x10b2606c4c70e7d 0xe02607c02b004e 0x4ac4104c118676) (w 0x16844ad4c13974e 0x1a403385e492b7 0x305e48b868a982b 0x306641187ff11e5))))) (q (q (q (q (w 0x1fbc3e0881711e5 0x307638684169837 0x14f4523c12b148d 0x20a440488f2983f) (w 0x9e44854c218fb6 0x308e4a7877e9217 0x30963fe88211205 0x309e3c9870108f1)) (q (w 0x1cea614c4811169 0x1eea615c0cd0d66 0x4c04e8b671782 0x1fa44794bc1802a) (w 0x30be24c88ba985b 0x1a403183891035 0xdd61f683749863 0x30ce0028007005d))) (q (q (w 0x2c062fd85ff1601 0x692483c4c7120d 0x195261ac15f0522 0x105261bc49b0b8a) (w 0x120461cc2210e1a 0x298c40e4c3b857e 0x14bc60a87750eae 0x18940e08c0294c7)) (q (w 0x255c49984df0562 0x162c3ba87730eae 0x26e4015852f0986 0x298c2da852f0b16) (w 0x23e40974a638b6a 0x1a3436986bd03f2 0x177c0e083c50d0e 0x284c3118625182a)))) (q (q (q (w 0x294449984df0562 0x1ea43ab876112ae 0x130c2c587a70f4a 0xd6a0fcc5b50a5e) (w 0x305433a870f092e 0x18fc531802b0a5e 0x1a362da860503f2 0x97a35ec02b1205)) (q (w 0x205c40a86d38512 0x209c10282430436 0x1c2c1ad84210d2e 0xf140e086bd121a) (w 0x24ac31186250296 0x255c49984df0562 0x1dd43b987570ec2 0x162c0158a630d1a))) (q (q (w 0xb7431f852f0986 0x16d430281f90c82 0x1dd425385dc8437 0x86c28586810ec2) (w 0x18142da81f90c7e 0x7e62c584c30a5e 0x8bc11980f1009d 0x86e09f859b0b32)) (q (w 0x90e39387a1153d 0x1b6427085f1043d 0xaec312435b8eae 0x291a340c58b0843) (w 0x1dca346c4c5182e 0x1c2e54f86bd92f2 0xd6a340c9570d01 0x1c3e16282770256))))))) (q (q (q (q (q (q (w 0x1e8a509c13f09ed 0xc9c1014a478576 0xb44169804e94c7 0x33418382529807) (w 0x1b2c35986eb0306 0xd44d887370e76 0x25c30583590a72 0x16640274c17829a)) (q (w 0x16c447a4c3d8b36 0x2516305894491eb 0xc3a61fc4971535 0x16f45804c419746) (w 0x27ac48889689887 0x1e4a488c44f0802 0x155430b4c458d1e 0x31265fe8a02988f))) (q (q (w 0x25b4625c9b70971 0x2812626c44f020a 0x313e20089451472 0x3ac07380f5021d) (w 0x314e307891498a3 0x1ee43d9801111e5 0xd6426388f48023 0x1ee60fb87d28f67)) (q (w 0x30720bec1f702f9 0xcfc49a82230bde 0x6a40ee82008fa7 0x12c411148f5834a) (w 0x54c37e42238256 0x307624a8aea8963 0x99262ac2e30499 0x280a62bc15b05ce)))) (q (q (q (w 0x11942224c598926 0xf041e189e498b7 0x317620184148787 0x1b0e2d884c70d85) (w 0x1a3262fc0811875 0x100c62f468d8a7a 0x3186244862298bf 0x1f4a631c7bd0c49)) (q (w 0x1d123e9c12b0a7e 0x319e1288c659202 0x88a536c12b14d9 0x117c5cb42238102) (w 0x11d619f8474972f 0x88436c879914a5 0x31a61628081090a 0x2e2635c54b0c2d))) (q (q (w 0x1902636c0eb01ea 0xb7c4b84c6f8b66 0x40c071497184d6 0x31ce162830c98e3) (w 0x19fc10f824d02ea 0x1e9c3d686d90dca 0xb14171820704d6 0x31d60f1857082eb)) (q (w 0x2cde2fa814d166d 0x31de37b895714a5 0xc3201bc683006d 0x199c0a84683837a) (w 0xb0c093821e82a3 0x31e61fc85e48ccf 0x120420a4c7b83ee 0x12043134c7d8806))))) (q (q (q (q (w 0x320622989ea98ff 0x132c5e84c838806 0x32164ab86f697a3 0xb145544c878c4a) (w 0x7ac0b54c8983ee 0x32360f4816a9917 0x802647c6051655 0x10042164c9183be)) (q (w 0x30d62a58c34885b 0x294a36dc6070db5 0x12144f24c938902 0x25f6202897c992b) (w 0x25a264bca2514a5 0x103a64ccc690be6 0x121464c4c9b8586 0x32608280c89933))) (q (q (w 0x8ea64ec4990855 0x7c4186423b812a 0x1f4c2f88934993f 0x11f420847d38256) (w 0x328e17480b69943 0x31d264ec4051939 0x99a63ac16b03d6 0x25243e94ca58166)) (q (w 0x24e23e9c53f067e 0xc644b14939933a 0x1f4e04087d29293 0x1a224b1c28b04c9) (w 0x240a4cec66b038a 0x1e444814ca78252 0x32a6162862c8f23 0x23ca655c4970969)))) (q (q (q (w 0x8e011805f005a 0x1bec016ca511365 0x8d414e814480bf 0x13442954cad8462) (w 0x32c62fd8230995f 0x24ca659c1c90365 0x7441004cb58b16 0x32de1e583b483a3)) (q (w 0x167a65cc7030685 0x44484459f8022 0x13e008804e9213 0x2c32544c0111511) (w 0x444054b0d8022 0xce00880329017 0xc257fc01115fd 0x4402b40318022))) (q (q (w 0xbe008802e80af 0x152029c01100a5 0x445c540558022 0x2ea60088ba89717) (w 0x30f210dc0110435 0x444ad4c3d8022 0x30ce0088c3292b7 0x240a008c0111805)) (q (w 0x1dc5444c0383ea 0x18345fb4cbb8466 0x1e8c4314bf7917a 0x32f6424886d10c2) (w 0x93c0a68097107d 0x32fe5fb860f049a 0x72660c5b110dd 0x120c6554cc380ee)))))) (q (q (q (q (q (w 0x9ac1264cc587ee 0x1ec5714cc7840e 0xd940b2803295c7 0x1392664c5250a46) (w 0x16b2272c019002e 0xcbc2958169149a 0x83458083cf0652 0x844268820f1016)) (q (w 0x333607e80b49997 0x14922cac5951355 0x133c27d49ab82ba 0x259e2be8966999f) (w 0x7b417e805b0b9d 0x25b6229896c99a3 0x334e14e829f0075 0x1dba66ac54b0d25))) (q (q (w 0x76402746758cea 0x13e407883d90edf 0x133c119822f09ee 0x3c43b74cd7841e) (w 0x2323b7c233045e 0x18143204cd98016 0x98c646826099b7 0x33762be8560991b)) (q (w 0x337e1d28a63074d 0x3ac07480730171 0x101458f896499c3 0x1cfc371891492cb) (w 0x245c3cd8622963f 0x339619f8ce389be 0xcfc2ee86bd09bd 0x255c5214ce787f2)))) (q (q (q (w 0x2a342428ce98ee6 0x33b6240862299d7 0x290a4b3c53b12cd 0x32141874cef890a) (w 0x33ce24a863e99e3 0x29ba67ac6050b6e 0x162c6714a6f8afe 0x33de2c284e099c7)) (q (w 0x64e133819304c1 0x2a2267cc3330405 0x239a67dc23300e6 0xb8c48a48e78a8e) (w 0xab619c82ac922b 0x255c2088cfd8c46 0x33fe3d387a50e52 0x23b601a827d11d9))) (q (q (w 0xa2c5504d018a82 0x98459282649a07 0x164c0fa85de964b 0x341e19c84189a0b) (w 0x1226244833b0821 0x48a684c4710ac1 0xcbc047497392e6 0x16cc56b8a9e9a17)) (q (w 0x34363d380c295af 0x343e3d38735171d 0x8ba688c58f0d09 0x265c27082b5024a) (w 0x1b6a689c585098a 0x83436946db889e 0x326613c8c988da7 0x12142138acb0c45))))) (q (q (q (q (w 0x345630384970802 0x26ca68bcbfd0971 0x29440c28b8909ba 0x1d243a586c914d2) (w 0x4140fb83f9097a 0x346629f803504fa 0x191a68dc61504c1 0x82c53d464793f6)) (q (w 0x1d4c398897c9a3b 0x348622b897c9a3f 0x338a2dcc6750b71 0x94233ac33f090a) (w 0x2b442084d23840e 0x2408a8a8895a3 0x349e19882029a4b 0x2b42694c15704bd))) (q (q (w 0x512568c6ef12f2 0x19b40614d2b822e 0x18245954d2d8d52 0x53e0a5814e9a5f) (w 0x1892698c2e3198d 0xa6c1194d33857e 0x34de15d87b89a6b 0x34e6040826f0441)) (q (w 0x3aa631c2bf18c5 0x2f2c3ce4d3b88ce 0x246464bcb8f32 0x34f61068a8919f6) (w 0x834055828704c5 0x35064a189909a7f 0x6126a1c3350769 0x26b20c2c03504fa)))) (q (q (q (w 0xcac1a749ad892a 0x28761358a1c8657 0x4ec5444d45858a 0x12145454d478012) (w 0xad403f82309a93 0x353614982249a97 0x1cba6a7c2b71439 0x145c54d518d66)) (q (w 0x261603089849717 0xc00380051015 0x19e633c8d5380c2 0x1400180070de5) (w 0x45c65946f380c2 0x342e1f28d0a9967 0x315a5d9c1e31765 0x16ec6574c578516))) (q (q (w 0x58e26a8162995f 0x336a64ec6071939 0x13144b34cdb8b6e 0x1ece29a87b292cf) (w 0x2c0a586c5fd1619 0x14f46054b0387de 0x199e13b86669817 0x3152634c27918d1)) (q (w 0x131466e4c558c12 0x2dd63e88b7499bb 0x2ed24f7c5ff13dd 0x1940284bb597aa) (w 0x317e1048c5e80a3 0x41a48ac6071229 0x114c60041078c76 0x30fe3038c3e9803)))))))) (q (q (q (q (q (q (q (w 0x23ca61dc2091875 0x9c460b4d558056 0x2fbe3058bee982f 0x88a6abc017194d) (w 0x14ec33a42238a7e 0x1b0e30686c28ceb 0x3392673c53b19cd 0x12c2474ce58986)) (q (w 0x1742e5448b8916 0x8544cd448f8b92 0x172e2978cb48b93 0x27ba4cdc55b15dd) (w 0x150c5da49ef8bf6 0x5d6304817495df 0x1b4248ac2731229 0xbfc61f46d18c0a))) (q (q (w 0x30ee2018c3a976b 0x88a22cc459182d 0x14dc361422384f6 0x305e2988ce48d87) (w 0xdf235bc4010d6d 0x1845c5437d8bde 0x6a261fc1eb1717 0xce41d14cb58072)) (q (w 0x356607d835499cb 0xe8c1d283d106a5 0x39a6aec2031ab7 0x43c03680ed0072) (w 0x20413c80c89abf 0x35860ad825e8193 0x11740828c4b12d1 0x287e5df8a1e9ac7)))) (q (q (q (w 0x2efe1ef83c900e1 0x20fa660ccc110d9 0x359643688931932 0xc6194d679162) (w 0x116c5274c3380c2 0x2f3a527c53b067e 0x20c46b4c27305be 0x32f26b5c86310c2)) (q (w 0x188a65ec8630576 0x9ac4d34d6d988a 0x35be2018866934f 0x35c622784930969) (w 0x19226b9c20b10c1 0x1492324c73f0f4a 0x5640d24d7582ce 0x1e643948a829aef))) (q (q (w 0x35ee20784b49af3 0x12e26bec7e308f1 0x82c3474d7f9802 0x18245154d818f26) (w 0x82c12a4d838c46 0x267c311425585ca 0x361e19783b49b0b 0x4ba6c4c0af00a5)) (q (w 0x15142924d8b829a 0x363e2bf886e9b1b 0x2da6c8c5c70ca9 0x4e45824d938016) (w 0x365e05882669b2b 0x1492334c54d0cd1 0xf946c34d998a96 0x53429c85109b0f))))) (q (q (q (q (w 0x366e0f281b28a73 0x6ca34ec69d0d41 0x36762bb856f03ce 0x18400180070045) (w 0x16d4323892a9b3f 0x11544a246478c0a 0x368e0f581689b43 0x36962ff8527157a)) (q (w 0x14926d3caa50bb9 0x18413185271ab2 0x112c23280b49ab3 0x167c2b84da98886) (w 0x11a401d4dab80c2 0x1842a483a1073a 0x36b66428420873b 0x36be0ec81d7046d))) (q (q (w 0x9426d8c4090169 0x240429c8db38be2 0x1dba29cc60d126e 0x4fc50984f907b2) (w 0x17b43ec4db580c2 0x33de2628cf68fb3 0x36de1198137005d 0x36e620284931289)) (q (w 0x1c00280330a51 0x36ee0308b8b0006 0x167a6dec3690a51 0x184484459f80c2) (w 0x13e030804e9213 0xf21aac06106a9 0x18401d403d80c2 0xff603083fc8077)))) (q (q (q (w 0x2c42181c0610605 0x1840034b1180c2 0xe0308002800f 0x2ea2002c0610009) (w 0x18410d4ba980c2 0x30f60308c3c8437 0x424adc06112b5 0x18466b401180c2)) (q (w 0x1dbe030876e99af 0x1a0a030c06119a5 0x16144a641c18382 0x19e2341c4c5132e) (w 0x55c2ac4cd38a8a 0x128432a455982ca 0x37060d880049b7f 0x2d1e2928b470a4d))) (q (q (w 0x25763f084c312b9 0x370e5e68b530185 0x2fe26e2c137045d 0x4742bc4dc783ee) (w 0x150c4aa85251b0e 0x295c4d74dc98b32 0x17ec12f49af8b6e 0x295e17881671b22)) (q (w 0x11f419f8b631ae1 0xa4c148803a96c7 0xc344ac821e9b97 0x15e40e68bb29b9b) (w 0xf1a6e7c5f90bfa 0x31cc47c8a53037e 0x13a0dfc6f90f32 0x98a165c2cd0596)))))) (q (q (q (q (q (w 0x22c11843c782be 0xf0e1e18c109ba3 0x1db2037c1dd00dd 0x12ea608c211041e) (w 0x2934467498b9316 0x374e46b885f10ea 0x112a6eac3670891 0x13ea6ebcb11080e)) (q (w 0x30ca6ecc1410ede 0x97a6edc5c50b8e 0x8ca6eec16705e2 0x17dc2924ddf8276) (w 0x37860b382f11b22 0x2340a2c0490289 0x134c0174de39512 0xa146b04de589aa))) (q (q (w 0x170432a4d61841a 0x73c1004de78c3a 0x104a6f4c1a7034a 0xaec5e786f712ae) (w 0x59c5d4844a9bd7 0x83414283c69bdb 0xc002800e9bdf 0xc019400f800e)) (q (w 0x2aa26f8c37106e6 0xa145504df383ee 0x16f46194df5841a 0x101c3b64df78b7e) (w 0x30cc131476d8812 0x2614106828305ce 0x10242254df985d2 0xea423c4dfb8162)))) (q (q (q (w 0x37fe2788cfa9bfb 0xf1a700c0b11bc9 0xdc4295428b8516 0x239e26488e69c07) (w 0x3292187c2c5061d 0x380c0174ca585e6 0x365c6ed8e059bca 0xa703cca504ce)) (q (w 0xca704cdfb0936 0x30ec44c4e0b86e2 0x29c1324e0d8102 0x17146de4e0f85e6) (w 0xbcc05682669b7b 0x1c1b68dd69c23 0x37ec24e8e089baf 0x384e0fd819e9c13))) (q (q (w 0x383a70ac54d1b79 0xd9447f428f851e 0x56c1324e0f8a9a 0xbcc0034b119622) (w 0x11f44b44e1785e2 0x386e10980529c33 0x85400181671b2d 0x381c22081629c3b)) (q (w 0x14aa703c16704ce 0x381c2ff82131c16 0x127424d8e1d02ce 0x2d366428b4c9c0f) (w 0x387660f857d0e15 0x8a70fc12b09c1 0x387a710c2150426 0x13246694e1f8bd2))))) (q (q (q (q (w 0x388e24d8b8a99a7 0x279a712c6ef0821 0x12747114e278bd6 0x38a616c83a09c47) (w 0x38ae26485470a49 0xda716c61d0ca9 0x4f411b4037820a 0x177415683809c5f)) (q (w 0x2932156ca510602 0x4e449643818672 0x38ce26485471c63 0x38d620480af0895) (w 0x8ca71bc48114dd 0x8440194e398bfe 0x38b271dc603041e 0x4dc6bb4e2d8b76))) (q (q (w 0x13c1658dd09aef 0x287e2638a1e9c7b 0x38fe09f8295046d 0x3906075878f0035) (w 0x15ce2ba85f70ae5 0x9522bac48111a9 0x183c46042558c12 0x12144464e43910a)) (q (w 0x182c4404e458c46 0x183445e4e4790fa 0x20ea723ce470c1e 0x20e2724c8ad08ba) (w 0x3926724844f08ae 0x8bc11a829b0119 0x26964d284de9c97 0x2a5a726c4971181)))) (q (q (q (w 0x352445c4e4f8c16 0x113c4624e51918a 0x131c4634e539172 0x2a5a4f8c9f11192) (w 0x12146274a978c0a 0x395645588b911ae 0x22f272bc4d50c05 0xa741174e59892e)) (q (w 0x397614e8dc49cb7 0x393e7278a971189 0x8ba72fc60b11a5 0x2312730c2cb0506) (w 0x131c4584e559caa 0x397c4604e639166 0x21b45ef883e9cbf 0x131c2864e659126))) (q (q (w 0x3a407680909ccf 0x11544604e6981ce 0xbc40024e6b914e 0x18244404e6d85e6) (w 0x7942b84e6f8c0a 0x16d472c4e7183da 0x236a739c6430c82 0x18244424e758afa)) (q (w 0x285c73a88cc9cef 0x39e60fb88909ceb 0x235a21bc43703fd 0x39ee73788890c1a) (w 0x39f644882c510d5 0xfe1c68327007d 0x39fe025804d05b5 0xe661cc83d10291))))))) (q (q (q (q (q (q (w 0x21cc44c87e110b9 0x3a0e50b86249d03 0x301e4668c0711b5 0x22ac47184c50ce9) (w 0x3a1646788b911ba 0x241a743c20d0cf5 0xa6c1184e89829a 0x25ee4bd8b889d17)) (q (w 0xbd2746c20d0465 0x181446a4e8f80ba 0x33ac4334e9191c6 0x3a4e436886510de) (w 0x1eea74ac57f11b9 0x33ec1314045808a 0x33ac4694e97841a 0x16c452f4e99914e))) (q (q (w 0x235c1ac8401098e 0x297e46e88ab118a 0x3a6e45584511189 0x2fde43e8bf710a5) (w 0xf2e1e58329069d 0x21ca5ddcbbb10e9 0x3a7e4718e9d820e 0x354a74dce9b1171)) (q (w 0x39dc4704ea18b9e 0x236474c88de9cef 0x33ac46b4e99916a 0x237447188b91156) (w 0x121456788b29d47 0x27ec66d4ea58c4e 0x3a9e0268d9c99b7 0x238446f81f911a5)))) (q (q (q (w 0x27944604ea99196 0x3aae3ad894f116a 0x226446a87a310b9 0x17417e4ead910e) (w 0x3ac64af88909d5f 0x14a759c4c319c5 0xaec4314eb580fa 0xadc7564eb7857e)) (q (w 0x3aee10586c29d73 0x38fa730c20d1cc1 0xa147464ebd8596 0x3abe02d8eae9d7f) (w 0x8d411782870119 0x28ec521886e9d83 0x22e408388669d87 0x83c1088afe9d8b))) (q (q (w 0x3b264c48a049d8f 0x21d444d8d63108d 0x8440294ecb9172 0x21ca766c60315ca) (w 0x1b846e34cbd997a 0x3b462d88c889d9f 0x15fc4414ed38afe 0x17fc26c8eb49dab)) (q (w 0x232c60488d889b3 0x77c0ed4c099d56 0xa641184eab83ca 0x3b5e502888a9d6b) (w 0x3b662da85b311a1 0x3ac43138a75150d 0x3b7617088949db7 0x22d276fc2e5110d))))) (q (q (q (q (w 0x21ea770c84308ba 0x3b744c84ee385ca 0xa1c5714ee5917e 0x3b9e300826704be) (w 0x221a6b9c2091ae5 0x84403e4ee985be 0x111c0398afe9dd7 0x3bbe0fc887e9ddb)) (q (w 0x174270dc2151c35 0x4d40914ef180b2 0x16d457588809de7 0x15bc0f385769deb) (w 0x3be616f888c9def 0x202a77dc073005d 0x21520b1cd5302c6 0x3be443d480b9cf2))) (q (q (w 0x39e624288ac9aa7 0x22c44568da11139 0x18040b082669b43 0x223c16f8bf69df3) (w 0x2d9c3df4efd90fa 0x22d422988429dff 0x2dac4464f019182 0xc2781c83910a2)) (q (w 0x18041338b8b1df2 0x22fc4f588409df3 0x22f44f5883e9e0b 0x834142822e9e0f) (w 0xbc01889629e13 0x3bd677a863e92c7 0x23825d8cbb11171 0xb844494e4d9c9a)))) (q (q (q (w 0x3c360a9877a9e17 0x177a787c10710dd 0x30cc1324f118afe 0x32544594f139716) (w 0x222a64ac8db117e 0x2e7c31f4f1585c2 0x15fc5434f17944e 0x30ca78cc6270c46)) (q (w 0x3adc3134f1b814e 0x2a160a68a849e3b 0x104278fc5b51495 0x3b1a20fc401083e) (w 0x28a44af4f218c02 0x3ae675c88989453 0x22b273cce791185 0x3c8e5ad889f08b6))) (q (q (w 0x3c9644982df1101 0x3a34301811b0fe9 0x222208dc20d0512 0x235c42f889b148e) (w 0x23443d188589e4f 0x23f23d1c8951106 0x9d417289ff93fe 0x20c4430814d0b6a)) (q (w 0x3ca6083886d1092 0x22e2795ca331485 0x3bec6464a5f94be 0x3cbe0b3825e9e5b) (w 0x1742793cf2711c5 0x23bc4cb4f319dee 0xb1456748ef9336 0x224c1718880932f)))))) (q (q (q (q (q (w 0x15c0298ea09337 0x81c3464ea180aa 0x15fc4a68ace8d1b 0x2b3e10386c2929b) (w 0x28aa799c85f1112 0xb8c44a4a2b9db2 0x23bc4654f359106 0x18fa477c8d911be)) (q (w 0x3a6c52f4f379db2 0x22544dd888294bf 0x3cee20089449e73 0x210279ec9e31e71) (w 0x21bc45988950192 0x219c09588509e7f 0x13142d98ce69e83 0x393c79b4f438afa))) (q (q (w 0x3d1e242887a9e8b 0x217446682231089 0x173a7a4c8a9116e 0xa641174f4b87de) (w 0x3d267a488729e9b 0x3b02387c70f0f31 0x3641924f4f841a 0x21e4542888a81b3)) (q (w 0x219a7a8c84f1146 0x22cc457888d1c3a 0xfe44544f5390a2 0x3a2448d8a849eab) (w 0x217c46e889b1112 0x11227abce7b11ae 0x21ea7acc033005e 0x22727adc851029a)))) (q (q (q (w 0x18344424f5d87f2 0x5347334f5f91a6 0x214c45e88bf10fa 0x2bd657a8bae9ccf) (w 0x1fd25d7c0111d81 0x133c0174ec18532 0x37ec2258f61899a 0xa5e14b8e3c9ec7)) (q (w 0x227271ec2410c81 0x2b2c5294f65890a 0x3d967b288a89597 0x190c31f85b51335) (w 0x3da604582369ecf 0x3dae27785990edd 0x8cc26684cf1e59 0xba796c20d09f6))) (q (q (w 0xaec6f94f6d8146 0x37660268dd89be7 0x34aa7b7c3630065 0xa428841c98392) (w 0x19c1894d2b8056 0x257c4494f7180ca 0x207c1ac83869ee7 0x218a7bac06900c6)) (q (w 0x84c6944f77944e 0x1a403284be9a53 0x207419f8c309ef3 0xa5409e819e9ef7) (w 0x3dfe200887a9efb 0x230a59bc20b166d 0x7e445b4f8183f2 0x2ab65568ec69f07))))) (q (q (q (q (w 0x3b1e07680ef0461 0x384a78fcf1f1131 0x22c2cf415582aa 0x1e12709c6391d16) (w 0x67411b478593f6 0x3b6a745c29b01ce 0x3cec45d4f8588fe 0x236a7c3c8c7115e)) (q (w 0x3e1c4504f8988fe 0x208c7ba881a9f0f 0x15c465984fa9f17 0x21ea7c6c4cb1ce2) (w 0x3dca7c7cf5b12a2 0x21ca7b9c8b10aea 0x3e4645b88c312da 0x8da7c9c1fd0649))) (q (q (w 0x188a7cac295026e 0x3a27cbceb10b16 0xb6a7ccc0f701f6 0x64a484c9090396) (w 0x64e78980a7041a 0x2bc2789cc3d1f19 0xcdc02b4af1898e 0x20ca7cdc3ed07d2)) (q (w 0x3e7643d886112d2 0x3a3a7cfc2df18a5 0x16c445e4e8f80b6 0x3e8e09f8ebe9f43) (w 0xb527d2c1051081 0x256c31c84fb03aa 0x220c542885885ab 0x20ba7d3c8d1112a)))) (q (q (q (w 0x2144424884d0192 0x218c50488349f53 0xb7c3c14fab911a 0x3ebe33f85f49f5b) (w 0x3ec645985b71171 0x344e4bc89571a25 0x180c64684d71df5 0xa24572820d0236)) (q (w 0x3ed608a80309f67 0x3ede092807f1d19 0x2232738ce7105f5 0x188a6f9c8511be6) (w 0xcfc4554da79b4e 0x3eee77d87f49f73 0x241a6a3c20f1a8d 0x25840a582dd19b6))) (q (q (w 0x139c7964cdb927a 0x16c446e44e789d6 0x133c25144eb9db2 0x3cb67c888448947) (w 0x233a778c05b1de1 0x16d44714f918b6a 0x3efe083886a9f7b 0xe1a7e0c7290835)) (q (w 0x1e5c6634fc39e1a 0x2abe5578df28f2f 0x37ce136827b1065 0x391c733891b17ed) (w 0x2fde03a808c9237 0x8ba733c40f14e5 0x2fde0eb8daf17ee 0x2f827e2cc230821)))))))))) (q (q (q (q (q (q (q (w 0x3c2c3c14fc796a6 0x3f26436883f1126 0x22bc41e82e10f05 0x3f2e448886b119e) (w 0x3c0a7e6c0b11919 0x2a7c4314fcf8cfe 0x37327e8c86b1092 0x1e0c41d4fd38256)) (q (w 0x3f127eac8ad111e 0x21127e2c4c3067e 0x2045cb4fd7989a 0x32625cbc88b106a) (w 0x35542134fd9933e 0x17cc48c82309aab 0xa9c30b4919840a 0x6fe5be81be9fb7))) (q (q (w 0x29c25becf83115d 0x21422f7c6750bde 0x3e0e45788671002 0x3f76135826f1069) (w 0x3e7a3e9c27b0fa5 0x1b847cfc20b04e6 0x223443d8839179e 0x223441c8273115a)) (q (w 0x8925e7cd5310f6 0xb7c4194fdf854e 0x4945dc4fe1906a 0x3f8e20784be9773) (w 0x26427f2c29f0449 0xb847f3cbe116a6 0x32cc2bb4fe99072 0x3fb61e58feb9dee)))) (q (q (q (w 0xda7f7c13b1259 0x1b3c3be4ff183ea 0x3fc65398ff09fe7 0x3fd67ee82731061) (w 0x22f442985371235 0x13e41a48c109237 0xb02608c13f1b6a 0x335a7fbc957120a)) (q (w 0x7ec0b84cd78276 0x335c09f81a9034a 0x14d429b884e9ff3 0xc7e18f81a89ff7) (w 0xcda7fec13f1e12 0x3a7255ac4f5156a 0x22b274ec8e31d22 0x3f544344ab99572))) (q (q (w 0x339e2be8ce69fab 0x211c43a87831135 0x2254673888a9fff 0x400e1e785a8a003) (w 0x223441c8f9f10f5 0x13f40085005915a 0xb847ea44fd8c6e 0x3d5c29b885e9fab)) (q (w 0x3fb427b4f5791ae 0x3fb6265859709ea 0x222c4328783106d 0x311478e4f159e2a) (w 0x55c1788de8a00f 0x165c5db50099a52 0x1940338314a017 0x32d61508cb4a01b))))) (q (q (q (q (w 0x8242428c451475 0x32de1948cb6988b 0x2a5a21ec43d15c5 0x83c6ef4a978c76) (w 0x10de1f5843695c7 0x3fd26efc2831d0d 0x59c5d44e8785fe 0x2d263048b489753)) (q (w 0x36e26d5c61b1b55 0x133c6ca4db988aa 0x36362648d8c9b2b 0x38624e9c4d513a5) (w 0x83c72e4ff58806 0x2a163068a849cbb 0x13aa7b1c5fd1ec5 0x7f47be44eb89fe))) (q (q (w 0x3cee2288f3a9efb 0x2ab2559c6051565 0x81c4d34aad8c02 0x318e1048c62934f) (w 0x367a6b8c47d1ae1 0x346d24d9f800a 0x32622e80c89b4b 0x1f4a719c00d1c65)) (q (w 0x17f426c47d388be 0x3a263068e8889b3 0x3312503c60d140d 0x53429c4cc5889e) (w 0x26be30289ae8a73 0x381a720c2251c81 0x4c01b4e078b8e 0x384e30d8e12806f)))) (q (q (q (w 0x3f32273c4c909cd 0x116c6274fcd842a 0x25963038964989f 0x3d121e1c4510785) (w 0xa6c0c94f458c76 0x3c7e3028f1e8327 0x3ff23cbc26b0f2d 0x11a418142838506)) (q (w 0xdf6015837c8607 0x37224bfc60712fd 0x10045b14dc989aa 0x39ce7278e7296c7) (w 0x3ca266dc60519b5 0x133455a4f299cde 0x12a630484a8956b 0x3fc23c8c4e50f21))) (q (q (w 0x5447940138026 0x365e10a8d969fe3 0x3782708c2151c21 0x135c26c45c78b8e) (w 0x378629b8e8889b3 0xda703c2f11c0d 0x13a4273403780ca 0x13a60048fcc89cf)) (q (w 0x2eba68cc4611a31 0x35840c94baf841a 0x2b5e2be8ad68327 0x39ca5b1c44f16c5) (w 0x3a6c72a4d618c76 0x14ce29987909cab 0x1e462c7812d1265 0x14062f385010bc5)))))) (q (q (q (q (q (w 0x85a499c3d500e1 0x20ba739c00b001a 0xadc104890b0fc2 0x3a6e4ac87e09d13) (w 0x1d3a7e6c5b11165 0x1d3e0018007000a 0x22227fec5b119cd 0x2baa807c84713d6)) (q (w 0x25b4423423d847a 0x2244485883ca023 0x40560828bc2a027 0x20a80bca251409) (w 0x12e448281050d36 0x1d340bc89db181e 0x1e643ce87290e6a 0x113c242840112be))) (q (q (w 0x1cfc51e89188107 0x3e7a34dc6ef12ae 0x138251ec9eb13e6 0x1dd43ab85871aae) (w 0x14bc2be85b113d2 0x20f451e887ea033 0x21346f08876a037 0x407e39a86daa03b)) (q (w 0x7740b850218f4e 0x335c811c1a9034a 0x1b8c1285025827e 0x53413a80971fee) (w 0x255c67e8d489fef 0x2c8a67ec4850dde 0x15445094b238416 0x2df65be88b8a04f)))) (q (q (q (w 0x22ea777ceef110d 0x1cd46aa4f819f02 0x407e80f87489aab 0x11a47edc5551fb5) (w 0x1c2e3858716a053 0x121c25a8a251951 0x296418a502b87ee 0x129c2f1502d8bbe)) (q (w 0x1bec4ab8a511952 0x129e16283150dee 0x300a5facbf51951 0x326c18a4487890e) (w 0x40be10386969937 0x2222574c35915d1 0x1792818c8ab1a9a 0x353445450339806))) (q (q (w 0xfe48195035910e 0x35243868a1ca067 0x13dc27a8339024a 0xb145b5470d858a) (w 0x40e664988e2a06f 0x1b6c4dd8b3b14f1 0x1cd4336874d181e 0x31343cc87930f3a)) (q (w 0x1214227840114a6 0x2e8c25f503b892e 0x40fe6a6883ea07b 0x41067918d4d1c91) (w 0x36d263cc53518f1 0x1e92821c551053a 0x1242d550458d36 0x2df445850478096))))) (q (q (q (q (w 0x25be200896e96fb 0x14dc0fb85b11551 0x224442a88cd1192 0x4fc72d4aa9918e) (w 0x412615282249cb7 0x2aca825c72912d9 0x3e444e54d0f9a1e 0x308c4b44f91919e)) (q (w 0x1ef63de8626a09b 0x413e017803104c5 0x522828c98504c5 0x2ac182505387b2) (w 0x41560f081a6860b 0x415e25e89891565 0x233c4558ffd11b9 0x1eda7fec9f111ae))) (q (q (w 0x400444847b784d6 0x9ac1388848a003 0x416e2be8a9ea0b3 0x346442c505d90ae) (w 0x232282fc8a51082 0x2252830c8c7135e 0x356a831c893135e 0x2342832c3a3065a)) (q (w 0x3ff445c5067a0ba 0x3e945b484bc9ffb 0x222c5468894a0d3 0x222c6758894a0d7) (w 0x215c2a088a2a0db 0xa44623506f9ff6 0x2e2e5c58de8a0e3 0x41ce44687b710cd)))) (q (q (q (w 0x4092834d0691129 0x21ea83ac551053a 0x41de446883904e6 0x155483cc2a70439) (w 0x41f614f821ca0f7 0x224443f8a8510a9 0x22bc7ad8646a0ff 0xf4403850819dc6)) (q (w 0x20e2841c3a50746 0x20da842c45b08c2 0x4216842889d08ba 0x294a843c081019d) (w 0x2d45584fd99fb2 0x2cc6194ab195fe 0x22a42f987d295ff 0x3d2443988cd10ba))) (q (q (w 0x3f622f9c8b7108a 0x81c1114f49890a 0x20d4426889110c6 0x221a111c8771116) (w 0x422644c885d150a 0x69a7b9cf7311a9 0x41445b7508b82b6 0x311a828c0ab0526)) (q (w 0x5c40d34c4788c6 0x423e6c18eeea11b 0x112a848c26f1411 0x3092849c033005e) (w 0x20944814c258f9e 0x22c284ac7d51006 0x28ac3114fb19f62 0x425e3b08a069457))))))) (q (q (q (q (w 0x21aa84cc1eb0af1 0x21b443a887303f2 0x2aa673a8aa8a137 0x221a84ec2a70f1d) (w 0x22a4422885d08b2 0x1ef222cc8c311aa 0x220284fc20704d6 0x13d2777c8891dde)) (q (w 0x1902850c4f903ae 0x7e441e50a39db2 0x81c69c50a5907e 0x3e067c088bc9a73) (w 0x3cce46e8f3310e9 0x13a7bfcf7f10f9 0x428685084f5079e 0x27fa853c1d10351))) (q (q (w 0x133c02b50a98b6a 0x320c41a50ab899a 0x3222856c88f10ee 0x5344ff4c898a6e) (w 0x42c629b89e8a15f 0x2112859c4c70ac5 0x29ac55450a5a14a 0xb1473a89f10c5a)) (q (w 0x29ae7da85268c5b 0x2aa629283ed0a4d 0x42d61f483e50a45 0x42de2938c3f0a45) (w 0x224444a84c52001 0x69a85cc88d2003 0x22ca85dc617072a 0xd946d250bd8b66)))) (q (w 0x152c0ae85269b4b 0x148c0f585cea17f 0x1f4c46750c18a4e 0x22ac43a885f108e) (w 0x81c43f47d39172 0x10c390d6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,27447574532),(1,113261375897747),(2,113261375938718),(3,113262785314974),(7,963883581633183830),(8,139101912670389),(9,61146678563859034025930160958427234313),(13,13423149193),(14,98966248267922),(15,1026919682631049378),(16,121509458256066),(17,13020446866),(22,1914089222240280624),(23,106663500767378),(24,106663836401810),(25,109414427410578),(27,2804197857371571363849),(29,11275534473),(30,13423018121),(31,128108407087301),(34,1261091464453488645),(35,224855228514308),(39,13691617436),(40,35186586877958),(41,106663500832914),(42,106664373272722),(43,113812473921682),(47,1445714860993749040),(48,136901614280841),(53,68915708522567426532245652),(54,105563922088088),(55,97318323159207),(56,14027440332),(65,37783285717944756597170228),(66,151738241974293),(70,85772108734610),(71,1035941177416278210),(72,98966516703378),(73,98966516727957),(76,152835740336151),(77,152837887819799),(78,188421),(79,152837888065559),(90,819742003801809042),(91,963857191877664914),(92,963870386419851410),(96,1148524020133961878),(97,210015244263479),(100,10330559522983360274454),(108,477902286077393011810380193929),(131,92367500525621),(135,105563922088092),(136,105564995944616),(137,105563922071704),(141,619045283687622302266452934804),(151,1315079681447624741),(152,1315106069726691365),(153,1315106070263562277),(161,810742502202319010),(162,1026913085091496093),(163,1026919682362613922),(164,125358017413317),(167,1044962122310475815),(168,459389154841640964),(169,3514697),(170,58337459986447837324140680),(177,589329282504779927391449628818),(180,819750800968704162),(181,1035923583082487970),(182,1035927981128999074),(183,1035927981531660455),(184,1035927981531652258),(186,115759333264081156944863273),(188,1531272257656758277),(190,89464347867014655371427876),(194,732891938021772498227228344345),(201,70427529906895064424325273),(215,459414445756645382),(223,170151984695592949331189513733565575118852),(224,11806208975238511042597),(228,125355802558629),(230,9224444022773874507949),(232,105565801291950),(252,69827377815653),(255,963883583378350274),(256,105564995961004),(257,1035945575865442498),(269,71637525813306903976362153),(270,1121523864993988761),(273,4624884623683449775855265710252096),(274,1121522214787023001),(285,828762948695810071),(286,209465488687159),(287,1071985919501590726),(288,210564866211932),(289,38387453542904983800258601),(290,2695465),(291,210015244443703),(292,869299193969549462),(298,1396185707164516374),(319,1585317652275585056),(320,8523224525002509672598),(321,70126147015729596652134536),(325,8523265057399156056214),(327,9408663729243554046105),(331,7527140876319328665753),(342,70619943362146549295817617253090271302),(343,26575241222),(344,1603338648861581317),(352,1747605571017768964),(357,112163139592373),(362,5132068668962857399554624154140828),(363,138551351550132),(364,15302484165),(379,139650863194294),(380,130307833233565),(384,3481929),(385,616564567426117209834797605013),(386,64986552030362042941857945),(388,3137877),(391,96718677547956825762471968),(396,3547445),(399,70124818832142440005402760),(405,116012168577221),(417,1459221259950293061),(418,1459221260487196741),(423,112163609419970),(424,819753549076562071),(425,125358017388738),(426,131404995747998),(429,1042378157912797450335838183460),(430,179227241021511),(431,6653437518339196800118881259954201),(442,1076486768202145989),(443,1121522215726686392),(444,1148547113099608242),(446,6896266883173733652932181782749188),(448,1040457420152053829),(460,128108407169221),(462,75264155603631956639121576),(481,841898362468581613757310509126),(483,8523224525002509721750),(485,13624737989),(491,1121523314097201315),(506,13577299093040092782665),(510,1148549312122773662),(517,14363025571),(519,44533173764100),(521,25502392380),(527,102762089260012943998222359),(528,208915598770241),(529,1657454962382864432),(534,103367511405016791560798230),(539,1004422027338637506),(542,122609707712663),(556,41875347351332479701162450521068027969),(570,12544240882069075992596),(579,37782363250115786573922308),(580,102763306749625409194270793),(581,2064605),(583,139654017663206),(591,17047478486),(593,1126025815018348707),(595,2535573579909603890387642411778080),(596,8438017250203577189429330403844146),(600,2695489),(620,1058470717673357460),(626,1603340847951945733),(627,70428378623756191166537896),(628,8486470648993630453907),(629,139653681111143),(638,76473118411310324803608740),(640,13577290083641479266352),(650,13208440772759499882534),(665,881445952768804535246619017222),(668,1022569604983119101293452664854),(684,9150634509236559995043),(697,1071986469458493610),(698,1135033556780425301),(707,13134563722822712729677),(714,107599010100150317097787465),(719,139104127639708),(722,138554371817700),(723,8707908163813707981001),(732,4649079464414406639622),(739,9408884439713913954479),(740,968378385838825619),(741,1603350193733672996),(759,4612140932573193478217),(761,76170739251838142358159484),(762,1945619916787433522),(789,4612172455021604470804),(790,2810212437530226257861020729991645998285758500),(803,4685936921015491215398),(804,314472437348890322047164989490),(817,3800475159739217780742),(818,70124486727690471777525896),(819,11363487112521276825641),(820,8523413693780588830886),(821,26642268164),(822,3383679),(823,18723422212),(824,210015244697665),(825,22971951954095916298928132),(826,563005485335879753),(827,8560320698774204211364),(828,71939646596776409353797790),(829,9334921797192333541524),(830,20771581030851994999189903328359710770),(831,3547457),(832,229256563826753),(833,4612181473217049231402),(834,1747438439814529028),(835,1769956437951381508),(836,1783467236833492996),(837,1909591119768469554),(838,35667259736771980530458665),(839,1860051523867394098),(840,26105479174),(841,1121523865061073065),(842,1603418372179566597),(843,1896080320886358066),(844,693273021061307823869334331412),(845,69289741691827889289512570728919769170),(846,2285845),(847,1044962122512498852),(849,3252503),(850,1044962122511458341),(851,3350807),(854,3449113),(856,3514649),(857,3547417),(858,227806659927695040259314450457),(859,6896269359053812223693831361060868),(861,3252517),(862,3023205),(863,828761849185206333),(864,824258248953872534),(865,3948067147619131342889),(868,3449129),(869,3481897),(871,3547433),(872,4685954936513512489010),(873,1121500773102297254),(875,125357748715625),(876,3449141),(877,1540300897388240918),(879,7121298996998348021926),(880,2629943),(882,3449143),(885,3547447),(886,70126220762173494508462216),(887,3416405),(888,3416379),(889,1035941175671111782),(895,492786358643666598805405686761074374787076),(896,3383643),(898,30226244885681620356562948),(900,3187015),(901,33249445000048514886443049),(902,39216931961727912351790934821314158645),(903,943348092852287876447051620393),(906,127243279833567804797796360),(907,13134568225872584024105),(908,3911052058432744062980),(910,93091678890326284491366425),(911,477423346976423942),(915,1720444884026638401),(916,3449173),(918,3947941025936226435076),(920,3383639),(922,3449175),(924,3514711),(926,3416411),(927,1878065922376876082),(929,3416427),(934,3514721),(935,927851486079336520),(938,7017978670445036369236735538806788),(939,3449189),(940,1720444882482896951),(942,3023207),(944,3449191),(945,3481959),(946,37782326334113491792052260),(947,267426484283635825972804657220),(948,1044962122310148135),(949,3481963),(950,1144032517013389438),(951,8744675526429528965284),(955,3023201),(956,1724930340235640864),(959,1927605518277951538),(960,136352462291090),(961,382841706615578649),(962,1724948483184304198),(963,31133566520768538924982345),(964,69823657405494696363671704),(965,4685968450061844799536),(966,32644834475751267180609568),(967,1121522215793655977),(968,13134550211474074542125),(970,3121449),(971,292173496603584993958035849254),(976,3137905),(977,70730646814520908402475068),(983,267426182052153898518723575881),(984,98967523492005),(985,1612347497383649353),(986,563001636374052917),(987,93696104744503220824875030),(988,1441187618913443881),(990,37782326334113491792052244),(995,11806208974138462511129),(998,1121522215793795256),(1001,628942456108199583297639006290),(1003,248),(1004,93091678890315289844949033),(1006,9187550532427432255689),(1008,1387164214929825833),(1009,477423346976653316),(1010,11806208971939237896224),(1011,1121523314298650777),(1018,68915560935102388437794964),(1021,1035920280319205416),(1024,563005482517045289),(1027,9187311813598091051032),(1029,1026926279431847985),(1031,1711493214806974556),(1045,127243796369427315324141590),(1138,16644751449),(1139,1040457421293019305),(1140,7969961829224420925593),(1141,8560329705973257412771),(1142,89464347903048400192700441),(1143,623996741834759945319661207612),(1144,26306805766),(1145,1073790980),(1146,70124781916129697379680392),(1147,9187519002281500098761),(1148,1711436585125814325),(1149,1711436584656052277),(1150,210015244632119),(1151,8560329690579088072873),(1152,3383607),(1153,342297762009759748),(1154,26105397252),(1155,13208400240362920927270),(1156,623997346445266222128456769692),(1157,93090424349585941761245209),(1158,26373832708),(1159,1126029114962755762),(1160,28413151353713248679927833),(1161,767558491468922935149192429609),(1162,93696436884977388666372121),(1163,3481957),(1164,841856053016797495743725871155),(1165,4746653364356808875020817831280696),(1166,1126025815018324131),(1167,3137833),(1168,9187383865151929393302),(1169,3383659),(1170,3121515),(1171,1040435979809480854),(1172,1630363545429123114),(1173,1612358492500041766),(1174,8560320698774137094308),(1175,2711877),(1176,948297735802635907881561923609),(1177,15906513102),(1178,107598235323386772274618404),(1179,3383655),(1180,563000534714720292),(1181,9187518998432269516950),(1182,1121496924677259414),(1183,51509978373943148145705045120749010950),(1184,2695449),(1185,3137879),(1186,103366958029716727928602697),(1187,186922882998277),(1188,15975173132598133424148),(1189,2190757759251544668354817846444052),(1190,4612181473216847904810),(1191,3514709),(1192,11437512784544570728486),(1193,1121523316177961144),(1194,1121527164602982598),(1195,3416445),(1196,2629941),(1197,139104127590556),(1198,292184982837816455373900890153),(1199,208915598639169),(1200,1121500773102297238),(1201,58640023550306512717234322),(1202,572011034584793138),(1203,1603340297994674249),(1204,12544200348022960726041),(1205,1121515067961417897),(1206,12544200349122673680409),(1207,292182262422707962826025648148),(1208,1441187618577883168),(1209,487321903732354662188289109400883055878242),(1210,292183471422314553749837111321),(1211,2941281),(1212,3416421),(1213,883920623368058781716325933081),(1214,1540295949653041174),(1215,38387195225430409788145737),(1216,3416373),(1217,27808540860943397254594580),(1218,113262516822174),(1219,26598581893041405328302085),(1220,3137889),(1221,38387748699813513983033376),(1222,8781695141208057897161),(1223,2924841),(1224,210015244443710),(1225,8781695141208057634985),(1226,108203214755541699464314918),(1227,1711436585058705461),(1228,108203214782563847118823494),(1229,8486367065098930667583),(1230,4021732515176540848132),(1231,3121493),(1232,12618104419557713788998),(1233,1144036913785069735),(1234,14130692406402655993924),(1235,11437512786193771044886),(1236,1121523865061089461),(1237,8781695141208057569449),(1238,1585336896212107344),(1239,4685954937063872380966),(1240,103366367679854926216224793),(1241,1657384043480162352),(1242,1585336893997514784),(1243,2892117),(1244,1657385143260479561),(1245,1720444882952658999),(1246,1121499673590669476),(1247,93696104744499922289967142),(1248,1126029114828538034),(1249,1720444884563640407),(1250,16913006719),(1251,1121523865061073049),(1252,16912474177),(1253,210015244632151),(1254,210015244607575),(1255,1044962120432017571),(1256,13577366648683770519593),(1257,1071983718196240547),(1258,208915598417973),(1259,25502392428),(1260,1535797299841450078),(1261,12544200349672563974164),(1262,9187302805307043135638),(1263,2576158206157978694842831828926500),(1264,8560226109437798056007),(1265,1720444884563615838),(1266,12544200349672563974212),(1267,102762421323925919114084425),(1268,13577299093589848498217),(1269,103366625961301253300871193),(1270,89464347867014655371427848),(1271,8781708638261567971491),(1272,128658297356387),(1273,2810167),(1274,619041959399944847107084877986),(1275,9224444023324234539210),(1276,14130620340011451170884),(1277,3137895),(1278,3137847),(1279,314472437348728171568046686246),(1280,38386863053415099488682022),(1281,1585318752055648329),(1282,1585318752055631945),(1283,108202919607636519910039593),(1284,93090424309049696622772249),(1285,12986931216839938154521),(1286,12986931216839736827929),(1287,1121523864994128056),(1288,9187518998432739565704),(1289,8707908163813707784361),(1290,7969930299079226622021),(1291,128658162294893),(1292,2892073),(1293,1387141674337476644),(1294,11363487116369903132708),(1295,35667259750294326096740402),(1296,9187446923243293974664),(1297,9372081033455318270135),(1298,3121505),(1299,1720444884563509313),(1300,4686036009553142448193),(1301,579425456306221819384417730652),(1302,210564866080828),(1303,7969898772228406386757),(1304,4685968450061844742199),(1305,3121511),(1306,115759001155155279460483110),(1307,1720444884563583070),(1308,2892119),(1309,208915598639157),(1310,28413003779759010407178265),(1311,1544786355409322016),(1312,232760535926521443376855179289),(1313,208915598762076),(1314,1724930340504141856),(1315,563006582632669225),(1316,2576098778990725929654556517875737),(1317,1720444884563640385),(1318,1040457421158785193),(1319,1477236208819576902),(1320,3481969),(1321,1711436584052072501),(1322,9187550532427633672358),(1323,9408879931163934122159),(1324,3023169),(1325,9224389965832370176180),(1326,2941271),(1327,628944270603886789641745793118),(1328,58337681405927365620793497),(1329,1035945575865442501),(1330,1126024165750923445),(1331,2617376772),(1332,3449161),(1333,70126220951332926403158162),(1334,37782658546663396955562025),(1335,37782879880568485488246852),(1336,37782658519639600973627465),(1337,13577290084189959888937),(1338,1711436585059000412),(1339,13134550210374361522212),(1340,243207575561175046),(1341,292183471422314553749837234226),(1342,84),(1343,8191322758108935610527),(1344,1531279404817883209),(1345,1531274456747122756),(1346,1396172513696210985),(1347,1053947874310438973),(1348,6789217068525211025554),(1349,1531274456680013892),(1350,1657393389530570825),(1351,112712828297396),(1352,869298644213711014),(1353,1543634948),(1354,819747501359243321),(1355,126458199531639),(1356,139652339515511),(1357,14094177263506634489950),(1358,14094177263506634489966),(1359,13577299093589647171625),(1360,8523251547150365376681),(1361,9224317896142966136995),(1362,3121521),(1363,4612181473767006535740),(1364,1044962122311262374),(1365,71032730776550515221758147),(1366,8191327264457543295155),(1367,70729244753853575445938260),(1368,4381532852081675465720679040745618),(1369,1720444883825385566),(1370,5111746646184753597102397775700140),(1371,38386863157014935160414233),(1372,963853888778592279),(1373,136354743525417),(1374,1071984270166769859),(1375,1071984270166999111),(1376,128650176143444),(1377,125351238590548),(1378,93697322468299567371010086),(1379,911193995061204237852171108432),(1380,4686036009554014879836),(1381,1544803397839364149),(1382,232759326963731764562383650841),(1383,3948067147619131367465),(1384,1032474637598514425730978979908),(1385,12618144968447101689926),(1386,65289410679062857581273236),(1387,38387748686306561579532329),(1388,65289632134584929007206536),(1389,65289410679062857581273238),(1390,11806208975238779543577),(1391,1004420376862843026),(1392,136352864862297),(1393,1031425481885638804),(1394,1126029113553232035),(1395,9372022477863465451730),(1396,812120101642945084477399179289),(1397,210015244501047),(1398,13134568228071808999492),(1399,9187550532427633582244),(1400,1630362445917511754),(1401,14094366414690984050782),(1402,139650863120447),(1403,14094348405793723768926),(1404,1035950524204638402),(1405,911174649406760341098526679064),(1406,14094132211017686171672),(1407,968387181864665239),(1408,8781708636060866953378),(1409,9224430507026988785826),(1410,8818561578617231671459),(1411,136904768421977),(1412,864783494479126592),(1413,11806479192865420795952),(1414,8375794705192021311634),(1415,8560293671679284551816),(1416,5172566635175655127969315505381526),(1417,17047404639),(1418,106388940528352773294718982),(1419,208915598581813),(1420,14362075220),(1421,117659824545844),(1422,477423346976342020),(1423,2393566995775759166459895710367769),(1424,6936876269129219419158338951774212),(1425,4686004473360634495031),(1426,69520245219352135603650710),(1427,3689691127900639641604),(1428,454917993022414852),(1429,139650057699446),(1430,1144039664039944292),(1431,139652338999380),(1432,562164749229097570219685738810010436157444),(1433,7768455062274475014747260377415684),(1434,1376296),(1435,292184982727135989282577506345),(1436,125358687682655),(1437,193520355442705),(1438,1477290635920343047),(1439,855785096552529943),(1440,1022421581367271574),(1441,1062977070912282820),(1442,13577290084189490126889),(1443,70126220951341722899071142),(1444,1396185707231764502),(1445,1121524415688654920),(1446,1715907196317245481),(1447,2231322579063310946033274303692873),(1448,2080894),(1449,3137857),(1450,38386604799001366425411609),(1451,1531272257522515988),(1452,1544804499096191070),(1453,13422501975),(1454,1544786355409313865),(1455,38387748668288316591480905),(1456,1932095923363184720),(1457,454911396825137225),(1458,1121524415688654929),(1459,1387139475112869893),(1460,128656283091025),(1461,1441187618913329177),(1462,2679109),(1463,7932955736791659724953),(1464,70126147164355531113824418),(1465,8191327264458147291289),(1466,126450682921004),(1467,25692367202218196175208452),(1468,1585318752055533593),(1469,9187527992980496220224),(1470,1144052859254112340),(1471,22971546112217694292983812),(1472,229256563695669),(1473,314467903286622317148817997865),(1474,107598382910851808959569961),(1475,1657385142992019533),(1476,812120101089506725772176728089),(1477,574466444992505083260449308808),(1478,6198790603742216781847),(1479,103367511432038939215175702),(1480,11843079942089057124372),(1481,1139539913710731452),(1482,75264192528649149941842056),(1483,6896514499291329702866778780598325),(1484,1062975421307985957),(1485,1053947874444697664),(1486,1053967665653997668),(1487,1035933475935215680),(1488,107598382910851810100584484),(1489,2892097),(1490,1062977070912282788),(1491,10920940896786378424337),(1492,8523364145387386757278),(1493,8523364151435908554902),(1494,292186494105857024639434637348),(1495,76472085186465617415471250),(1496,139652339056723),(1497,11544125607),(1498,1720475121737195585),(1499,1062978720246833316),(1500,1044961022798503973),(1501,1144042960293060660),(1502,1035926878865449012),(1503,1712331),(1504,5608206545964795052037),(1505,1715923141249400864),(1506,13134545706772720853028),(1507,1044962122512236613),(1508,25502392373),(1509,943345976715540666441251069977),(1510,11806488200064943980569),(1511,7896071254741902925908),(1512,1139539913710534820),(1513,490947885794377732),(1514,1071983720276877513),(1515,855785096552505507),(1516,1585318751787130912),(1517,12101460469257412616217),(1518,1126029113553248419),(1519,1441187619047645209),(1520,1441221704109432857),(1521,103367511432038939215175750),(1522,5071186779644301834546367811715240),(1523,911155304711952479933169713156),(1524,70126220798192942389780544),(1525,1441221704109432873),(1526,1572928),(1527,886468435344661454830715985993),(1528,103368729025237493704482901),(1529,1932095923363119136),(1530,309517654213071934027091845152),(1531,71635791616700342242345112),(1532,11806208975237974138905),(1533,9187541525228378931364),(1534,194072191795292),(1535,948297736872682187540847566873),(1536,1042381179858371087883290550297),(1537,2804197860118739599364),(1538,13577290084189959725097),(1539,881489478931929592753994612804),(1540,614088990058675197269278130244),(1541,13134536690777977167913),(1542,15385116041060580737074),(1543,12618104419557713788935),(1544,5152306512725094710713684308861054),(1545,89468922835185321613008913),(1546,202317522337809),(1547,37782916823603376103792713),(1548,15435874308),(1549,1490998),(1550,25636626487),(1551,1603340297994412073),(1552,2064508),(1553,1535792350696718386),(1554,125351037075500),(1555,1715923141249351754),(1556,16644022365),(1557,103668635911130597608833032),(1558,83564494454788),(1559,1026938371308290143),(1560,12101964889459450740753),(1561,113261375897751),(1562,9187518980837935972488),(1563,9408965504506737057982),(1564,1866199586675567109017255218135060),(1565,4612082381927599218708),(1566,130307900350620),(1567,131405465313438),(1568,13023694084103609974816),(1569,71032915230477703380844706),(1570,4612217497065192308789),(1571,1121514518205628585),(1572,4612172458870365151305),(1573,1535779156154581024),(1574,28413151353713249351016473),(1575,3800452668132514504777),(1576,65289078637662383513960584),(1577,93694961032856553415655449),(1578,93696436785893249061896230),(1579,869295345141883030),(1580,193520221216841),(1581,8191322758109136625814),(1582,1531274456747122708),(1583,4612082381927599218713),(1584,1711436585125978189),(1585,563009330807742484),(1586,2892087),(1587,106692057264824239180267542),(1588,4612068860133399478297),(1589,1121523315305283753),(1590,4381530368342877960579801465110664),(1591,1720444884563615806),(1592,7969682573058819293217),(1593,96718677547956825762471984),(1594,619041354937053067384743846050),(1595,1445724206037213237),(1596,1657385142924681264),(1597,13577299091388744867881),(1598,1531292598688981012),(1599,208915598581820),(1600,103366625956796554161872921),(1601,12617996332616766644249),(1602,3121473),(1603,176480005750844),(1604,37782990633098766778277929),(1605,1076486766054400162),(1606,69520023853916902279889046),(1607,1144013272673935463),(1608,105565935509676),(1609,1711436583582310453),(1610,102767992880216597127168068),(1611,1589839394113069109),(1612,12544348966809523101721),(1613,6490571639102009610058804305641476),(1614,1540300897455366166),(1615,11806713380046446755896),(1616,1531272257522516036),(1617,64684652652883257077194898),(1618,9408807852129016660127),(1619,30528181035036517274271748),(1620,14020088505352482988085),(1621,12987079835627641561168),(1622,616563055272628431878146506900),(1623,1148547113099509926),(1624,1130506872912519316),(1625,11678343333),(1626,70125113998057619821199513),(1627,13826089157),(1628,1747451636102004805),(1629,7785354760954615988376),(1630,76170813002786740494467124),(1631,6288116494233228545185136960225321),(1632,1053968768722395188),(1633,116010557571221),(1634,1585336893661945933),(1635,93696104744503220824875046),(1636,71939646596776409353871506),(1637,5111756551216446610158013136617644),(1638,1004402782663532690),(1639,1062975419295498403),(1640,1144045712696664246),(1641,8781690636507240841374),(1642,1121523315305259177),(1643,1044961019980849315),(1644,107212853936277),(1645,616549454598763710637639794791),(1646,1630363545429123146),(1647,574473699433001613256558190728),(1648,534854781291855223646099546248),(1649,4612154448320549060676),(1650,8560262138234951237701),(1651,4058765636908144566345),(1652,202868284809308),(1653,563008784206307401),(1654,208915598770261),(1655,208915598762069),(1656,14056711752231344865312),(1657,210015244697710),(1658,210015244607591),(1659,13134644789265474297892),(1660,1035952723227951303),(1661,6789217068525211025559),(1662,126039077015523860566171733),(1663,7768737351596159853078724267909202),(1664,10920801290145732263961),(1665,8523265061247782371497),(1666,13577366648683770683437),(1667,12544673229832326889492),(1668,109411845445267746617811037),(1669,126457461932231),(1670,230905965191223),(1671,2576158205855599620943441021280278),(1672,14315164349088433045508),(1673,1032497610030232486351093956709),(1674,38388006945220047791628358),(1675,4612172458870365159456),(1676,3726665681390839078937),(1677,9187455934292383121558),(1678,292183471422314553749837234231),(1679,1607849944063598614),(1680,1540295949585424406),(1681,93696104703966975753502742),(1682,6789217068525412442264),(1683,1035945576201044167),(1684,855785096552456355),(1685,13208400238713586335751),(1686,154489907060791),(1687,1144013272673935415),(1688,93696437024588977114882086),(1689,208915598770229),(1690,6678523088336269287572),(1691,1441220604597821481),(1692,11363577188362450542617),(1693,75263565199712663867916424),(1694,69520023853918551547347096),(1695,968374537346662553),(1696,188574767702078),(1697,116012302827723),(1698,11363757335096324431908),(1699,1031425481885638808),(1700,1531292598621872196),(1701,828761849184362517),(1702,1121522214787014809),(1703,1387144423049437220),(1704,2793753),(1705,105565330767935),(1706,1042381179858353073484579602436),(1707,3726584599003481112582),(1708,574474002033287802400930152614),(1709,70126110225834137408258184),(1710,4706088549382000488639504825467016),(1711,534850852578098393427893010582),(1712,1720501515855061054),(1713,28413151344704400828833817),(1714,841868747033046883917617741909),(1715,102767181034307480946974822),(1716,1441220604597821465),(1717,96721149938648736873816116),(1718,37783285781001199164211250),(1719,12080275508),(1720,193519885656144),(1721,12215287859),(1722,8781695141208057634991),(1723,70126220762172394527023240),(1724,1715922041469313092),(1725,106388940528352771952394244),(1726,856686547188105200011514839044),(1727,8539765988591790237092289893277721),(1728,1715936335791538231),(1729,38388006954238242632466487),(1730,187475122028636),(1731,13691871431),(1732,968380583385489559),(1733,88255385108873683681992741),(1734,1071983720276762790),(1735,1053941277240696884),(1736,9408965504507206680751),(1737,963877533245440151),(1738,8818575089416113823907),(1739,968378385771577491),(1740,9187550532427431878822),(1741,105014904578210),(1742,75566571647587285130903714),(1743,13825851550),(1744,103371644043204978560106578),(1745,1076460377775333538),(1746,70126220838741285646262440),(1747,4612181473767006634064),(1748,549710364954050971720331018386),(1749,9335124487216131555484),(1750,176480005750849),(1751,1067454278904684692),(1752,7933050311282644942999),(1753,93696104897622309620465686),(1754,70126147164348934111248553),(1755,480376352508952907938293514386),(1756,188023401275465),(1757,8781695141206715383966),(1758,9408884439712907468966),(1759,77078245444443837547659422),(1760,1058459173606678686),(1761,4685765761687112572953),(1762,6936804533563976655011),(1763,1441187619047546905),(1764,619045284056678809521241235619),(1765,136901614297225),(1766,160950945671164982053787009060),(1767,1071985918092066983),(1768,6936804533563976556697),(1769,76774021236715481591087144),(1770,8191327264457946112150),(1771,9408807858725817925782),(1772,69219341984065531151794349),(1773,1148549312122437783),(1774,9408879910273146044591),(1775,1139516820879220884),(1776,1612347497383387177),(1777,4624845006277499011747154968617106),(1778,127008827957394),(1779,1148547112495603902),(1780,70124781916130796891324552),(1781,562985691710423065),(1782,571995401465880107155968999574),(1783,1040432131384615062),(1784,8523364145386782736542),(1785,819738698890780713),(1786,1040435979809628329),(1787,1076489519061254295),(1788,927847638929694901),(1789,999917328065290387),(1790,1558357077809397842),(1791,576949276579006072513992261783),(1792,1040456322922242199),(1793,8781690634858913095846),(1794,71939609631197679930499218),(1795,9408879931715770310831),(1796,9408807860375689478291),(1797,1040449724778561682),(1798,623979811486182958878882701337),(1799,8523301092793580413097),(1800,1148518521434792083),(1801,626468692387718947242868285593),(1802,9408879922918737649830),(1803,1148531167764930743),(1804,1531270608053510169),(1805,106664910282911),(1806,4058765636905929711657),(1807,107598788757237480561221673),(1808,13020618931),(1809,1148540514955804839),(1810,15384998937023700680772),(1811,102763085447247168528883785),(1812,70126110189806440102281352),(1813,1071983720276500646),(1814,1148547113099706558),(1815,6936804533563641110676),(1816,70126147164357731076612259),(1817,1040457421427122339),(1818,999917328065093779),(1819,4612167951971733094468),(1820,1022418282630906004),(1821,9224389965832638709941),(1822,38388006990268140102582334),(1823,8449478083853298245780),(1824,75264081852675110420553876),(1825,136353804632183),(1826,1711473419906547776),(1827,126458199982199),(1828,14362542169),(1829,56826192044975907480502418),(1830,139654621479007),(1831,139653413519479),(1832,12544930002084048117828),(1833,139652339056729),(1834,76775276011683138864390238),(1835,1126026914529951907),(1836,1035945570563047519),(1837,9187509976388265722025),(1838,1121499673456353443),(1839,136354878636151),(1840,918840439138066596),(1841,128658296299604),(1842,96722551936234335073255486),(1843,911156513748385002812845637636),(1844,65288783471741156182868104),(1845,136353804779609),(1846,1148531167496429731),(1847,126456052047991),(1848,628949106528620766933215076510),(1849,107214598996147),(1850,138554170441837),(1851,139654621216887),(1852,138552827158614),(1853,139653413257335),(1854,8412580087704446599229),(1855,138552223989949),(1856,93096586134129691843330149),(1857,1711496516563083324),(1858,9372081025208712495230),(1859,810731500172943415),(1860,93093486900937887264022581),(1861,576945347238037414244772921492),(1862,828762948898160788),(1863,113812339941558),(1864,1144052859253260407),(1865,8634112164373608767540),(1866,1144042956669296749),(1867,6789226077373867524248),(1868,1135043461244567752),(1869,1445711010085642281),(1870,9372081023006467752060),(1871,9372080995517871390838),(1872,76775423662211220420968594),(1873,9372081025208846712958),(1874,208922913775676),(1875,75566571647587285332476066),(1876,1144052860462088420),(1877,8707723493685574607012),(1878,76170813002786739688800316),(1879,139651869827254),(1880,14020552422295805395036),(1881,4612154449420262015044),(1882,9187347846801680384148),(1883,105565196886077),(1884,76170813002786739688800309),(1885,481941790480850985),(1886,8449527626197978390676),(1887,824258248953856148),(1888,616563055457095872614973587604),(1889,1711496513341857884),(1890,1144013272673861716),(1891,828761849185181853),(1892,1724930340504117321),(1893,628931575037827164803481436242),(1894,75566534713557944435646623),(1895,1400655222401212441),(1896,309517654766546326476800041001),(1897,37782879934619926011486249),(1898,1053942376752324662),(1899,106392851688459662871142464),(1900,128658296529007),(1901,14020579463689275416668),(1902,1053947874444656703),(1903,1135007170179334207),(1904,16644243545),(1905,100064081641535),(1906,14094366432287532245098),(1907,67405510600343111440179366),(1908,1135007169977524287),(1909,945855437617660051),(1910,65289927305006456960729237),(1911,9372081023009689092150),(1912,139654017630367),(1913,68310876628332994337489059),(1914,14094348400292474568798),(1915,9224435015574619766959),(1916,522472963416333114554352582802),(1917,106663500767381),(1918,767592345487634866357978972216),(1919,1387207645035118597),(1920,136353804386393),(1921,11806780990671746138172),(1922,6937163505070396479972924734455863),(1923,6937153601550082178916327031980087),(1924,846777347407683748),(1925,1035933475935141951),(1926,3023177),(1927,8633886966796497371242),(1928,13577366648683972329520),(1929,75566645434565228834054300),(1930,60453375341187267537051720),(1931,14094348405790032707678),(1932,1711496514147164252),(1933,927842140230459543),(1934,1711473423597674588),(1935,14094447484981834907751),(1936,972895730032615603),(1937,14362935385),(1938,1035933479626129471),(1939,76776087740475581834526846),(1940,69519950053424309927403570),(1941,197370726670428),(1942,102767992790125915969388636),(1943,8523251547150365376687),(1944,5152351081589192621469306923368650),(1945,628944268832846218586112188498),(1946,8633941017688607113279),(1947,14094366441079263117406),(1948,115461049714214774791553118),(1949,12618036868861838139465),(1950,115461049714214774791651422),(1951,693317151244620865557622358038),(1952,810740298682105893),(1953,572015983326830665),(1954,14094366441085101662302),(1955,100063947497526),(1956,562996687028002841),(1957,1144045712696926382),(1958,9187347846801680384164),(1959,6936800029963409653906),(1960,767592344971126032294111789128),(1961,70730573027543514052673620),(1962,138551887888465),(1963,76775423657688928290668670),(1964,8191327264457073377426),(1965,819747498071064615),(1966,13422461009),(1967,136354878374007),(1968,125909316329618),(1969,8449631224934608453815),(1970,138551887634504),(1971,115460902140262185115238494),(1972,6936804533563037032601),(1973,71637525831346041698820274),(1974,873798943896707223),(1975,968384434159239314),(1976,1441187619047669777),(1977,1711506412302499942),(1978,99139812883294132015538193),(1979,115459500133639150486929460),(1980,193520221224977),(1981,99139296374458968636465169),(1982,7121258459103539544200),(1983,117659958665270),(1984,9298194966422597132374),(1985,8412526037911848255544),(1986,1711496516563632253),(1987,846820508518507127098233831512),(1988,138554169442397),(1989,99140403674553777119756305),(1990,75566645439072129210941631),(1991,767577836680365726217831694392),(1992,14094456511970688139351),(1993,58337681405931763935813792),(1994,7121289988698977624212),(1995,1711493215612280924),(1996,7969853728537095381128),(1997,72241656596165144261968018),(1998,102765410092817812111900726),(1999,1396163717603188761),(2000,1035945569489346646),(2001,1031424932129874068),(2002,1053925882802479137),(2003,767593555003750291345859592298),(2004,693304457080739010985521905686),(2005,762629099280648200405175910436),(2006,382841706145816601),(2007,1445720358149308466),(2008,1144042963648503892),(2009,5071218966085360156933259036893352),(2010,106663836426386),(2011,828762948897120277),(2012,9371846778645937561669),(2013,564559297605601783394453438615),(2014,1144052852139614311),(2015,8412526037911982751844),(2016,15532572889613376978964),(2017,111527244178577625526616072),(2018,2393579379407761440904856046477362),(2019,1724948480633774105),(2020,69520318988296986347487317),(2021,9371972915724689801316),(2022,128650310377556),(2023,15975745151330104803388),(2024,911192784770118380792467783732),(2025,2048684320914489877800726166896681),(2026,64684615709838469648531521),(2027,5111543591372332512756638648115253),(2028,4612100396326712680473),(2029,1121515067961319577),(2030,864774695164502069),(2031,1121522214786900121),(2032,864791194214326296),(2033,106388866723337888543588356),(2034,1121522214786998425),(2035,4685864843628096430105),(2036,5608382203394773229621),(2037,9224435015574619766949),(2038,9335178530412063137992),(2039,70126147164357731076710563),(2040,1409417222),(2041,3023145),(2042,186922681409561),(2043,170160791662710666608345223474274369585156),(2044,4706088549683383258194587176738952),(2045,109962437927015),(2046,9371999958216396570750),(2047,76773873905984761328476222),(2048,70730573063578904248885312),(2049,1067481769849741484),(2050,11437945201585510613076),(2051,475423381359686180939787550770),(2052,631419544817460075943246979208),(2053,1139539913912131748),(2054,1441187618913452049),(2055,6937213013000561428338879849226322),(2056,841875999111981818428124733493),(2057,6247546716616676226088411494522930),(2058,14056842373115092148249),(2059,1715923141249376329),(2060,2170472873767814413648524046630918),(2061,4624840045749751652637436447178817),(2062,108205945224981113943679040),(2063,1589840493289316374),(2064,1724948482110431254),(2065,574473698252265855907775398024),(2066,574473699912481836888856273032),(2067,9187541524128665608361),(2068,136902687924377),(2069,37782916783063831625080885),(2070,272379453477128789761997537312),(2071,15532689988701045317685),(2072,76775977055486095714222134),(2073,7464199112387333043551136674529284),(2074,76171514145678780992651318),(2075,11806479192865219354649),(2076,114857324944355597084008501),(2077,38388006990255494175137845),(2078,1445706063827042336),(2079,75264118804719400387395608),(2080,1121522215659429977),(2081,9187509997278986649769),(2082,63640522709741996829671390722728304722),(2083,138554371817629),(2084,1121522214787096729),(2085,15532572889063621042201),(2086,292183471348514063905391525913),(2087,7158165463548002844818),(2088,75263565298804501731590297),(2089,130307430351045),(2090,72241877839982844467003528),(2091,38387342839918694712868896),(2092,810740296265965623),(2093,13577299093039891357737),(2094,911193388347269187059439149121),(2095,579416390875329314302190141505),(2096,579425460032473121775883632678),(2097,579425458704307548468393017382),(2098,70126110275381979847901320),(2099,911194599560746277256253186113),(2100,871580517196917573517977567320),(2101,111229809381597867122942016),(2102,70729540009845145385738304),(2103,126457260343401),(2104,1121515067961434281),(2105,767580859437636610112960782358),(2106,75264118804708954893262984),(2107,864791194214498361),(2108,1121523864993865881),(2109,1121514518205505689),(2110,1121523864993964185),(2111,93700163600222567883661412),(2112,68915487089551256534630484),(2113,8560262140983932141704),(2114,13423018073),(2115,693273021504043199034315448328),(2116,93701049043938105942311015),(2117,70124486763723117825433736),(2118,4706088536082561923127191480320136),(2119,41875306707263044884159240678641746012),(2120,93090424304546096995401753),(2121,8191322758108666937490),(2122,128649974612012),(2123,127243501266566929411661865),(2124,75566534713553545113976999),(2125,9372081023009689075764),(2126,1121522215793533081),(2127,37782326356633689086402580),(2128,8560320698774338437276),(2129,14094366441079263117374),(2130,9298194966418436382744),(2131,574462213641455967616080576648),(2132,314472437090473754536112963622),(2133,125909316788370),(2134,846815671486918953697689641024),(2135,2576158206762293841521630492639273),(2136,13577299093589781389353),(2137,13355938164705535516714),(2138,1044962122311262411),(2139,8560329705973794521246),(2140,8634103157175159210048),(2141,616564264678144460515865600166),(2142,128651384184916),(2143,9187519004479382216873),(2144,76775423666717570975252678),(2145,1026920782679015475)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1866953,get4 s1866953 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1866953 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21a27a3cf471f39 0x1a3443950c592d2 0x1a36466888710ba 0x149a863c3690739) (w 0x173a864c0310066 0xd5429245cf83da 0xcda865d0b7130a 0xa943f350cd86de)) (q (w 0x22dc22788c2a19f 0x434e5ce88cea1a3 0x231286ac5b31149 0x233a808c8b92022) (w 0x149286bc85f153e 0x14920f3c1e303ce 0x22aa0f0c1e103ba 0x148a86cc8cf0a76))) (q (q (w 0x109a86dc3eb07de 0x18fa86ec87d1efe 0x26dc5014a2d945a 0x437e46188a913b6) (w 0xea870c6e50f6d 0x4194223861701aa 0x13242fe836b08c6 0x17141b78522a1c7)) (q (w 0x439e5528a72a1cb 0x43a673c4c519cd 0xa7485d50e99d8e 0x43ae14f87e6a177) (w 0x22744578d191071 0x2252876c88d10a2 0x16fc2bc505fa0be 0x15ec27a8e74a1df)))) (q (q (q (w 0x42b6856888ca1e3 0x42da6f1cde30fe9 0x2a82879d0b5065e 0x43d60af82911ab2) (w 0x2dc40a1804d069d 0x16fc4d550f7925a 0x115c29b8ae89357 0x43e6162821e95d3)) (q (w 0x35aa3aec75d18f5 0x1e7c36c867f21f2 0x415287ccd730f32 0x338a5c5cb8b187e) (w 0x121c4d94ce38a7a 0xfe43a38773097e 0x41563ab85ca890f 0x43ee8378a7310ad))) (q (q (w 0x247284fc2c5213d 0xfe487d491d8426 0x43fe13b882ea1fb 0x420a880c2f10ca9) (w 0x57c6f44a6394c6 0x44161098e56a207 0x441e4508b791079 0x2fe2884c15d0a51)) (q (w 0x21140fb8f9f0dc2 0x442e44388c310ba 0x4392530c10b14c1 0x26cc43250e589a6) (w 0x21e43dc884ea21b 0x3a04466510f9116 0x3a064c089571db6 0x3b6e26984d500a5))))) (q (q (q (q (w 0x2352888c53b1195 0x36d2889c86d057e 0x75427b429b8536 0x7564ad804f0c72) (w 0x231a88ac01b01c1 0x338288bc8d114ea 0x15218ec31d0642 0xcda02ac4d309aa)) (q (w 0x1314466432186ca 0xf0425a511991b6 0x1dac57843c5878a 0x3a0a88dc57f0f36) (w 0x2b6a492c561124a 0x1d40114adb8542 0x23344cc88d480eb 0x23345e2885c9333))) (q (q (w 0x202c3e38890978b 0x204a741c83d10aa 0x99a88ec8151826 0x58617881610426) (w 0x36f288fc10517e9 0x1534884512182be 0x390c68e8884a213 0x8346ee4d1d9182)) (q (w 0x183c53d4ddd8512 0x448e35e89b29c87 0x390a584cb091121 0x28f44254e438416) (w 0x14f44295125905e 0x267c6a451279176 0x2f3e5e788b6a253 0x33da88bc575222d)))) (q (q (q (w 0x26aa6abc53d1aae 0x29e2895c4d10a96 0x131453d512d804e 0x44c615c8686a25f) (w 0x300c34382b90619 0x2efc71451339ee2 0xfd61fa90329c53 0x36a288bd11711a9)) (q (w 0x259c448513586c6 0x2c89a51379116 0x229c19f88caa26b 0x444688888a6a273) (w 0x20da55dcabb10b5 0x44dc44a513b820a 0x44f616f8882a26f 0x1fe270ac15f1c29))) (q (q (w 0x10b60158027085a 0xff2715c15f1c55 0x239c0af8e2b051e 0x4fc27e8f08851f) (w 0x385c001904e87fb 0x21c7d1400385e6 0x22a467388cc9c2f 0x22046c09116a09f)) (q (w 0x5340c14d8193e2 0x219c5ef8838a22f 0x4740b4513f911a 0x450e7928e64a283) (w 0x44fa62dc0a918b5 0x44cc47851459aa6 0x41ce839887aa267 0x33ba3aec75d140d)))))) (q (q (q (q (q (w 0x29646e3511ba236 0x227429d8da6a28f 0x452645b88af1eba 0x452e16f826b0495) (w 0x442a557caaf116d 0x32143144ee99dd2 0x2144885c2bb1a6e 0x29ba8a6c8b710f6)) (q (w 0x132471d514f8672 0x31862c88c60a2a3 0x454e52883f314e5 0x284a2c3c5871aad) (w 0x170c8804d578a8e 0x45560a084f6a203 0x277e26289df11c1 0x13142be89a513c5))) (q (q (w 0x44e689c88b4934b 0x3ee645c8fb9119d 0x27ba8abc4c90c05 0x1e40178c330b86) (w 0x110c223849b093a 0x17402c8dbe80f3 0x15e40908b011b36 0xab439b41218c3a)) (q (w 0x25141ac853507f2 0x1d3c202849308aa 0x402007c00f0de6 0x2182379c64f0ca2) (w 0x31dc186474f9a66 0x38ea4f7c2c503ee 0x45c3d88e0b0812 0x342c1e5854709f6)))) (q (q (q (w 0x132c2b78571065e 0x17446858ef6822f 0x3fb408b83ed0a32 0x45e265861b0b2e) (w 0x17462aa829d1821 0x19fc3a387e51fc5 0x117435a872f0dde 0x1f7c082847d1fea)) (q (w 0x226c42388b9101a 0x100c608c875040e 0xa8c1348dbf9172 0xa741488889054e) (w 0x38160528e049c77 0x22ac77bc45b1171 0x15c408e852a9fc7 0x110c2ab85fd0eda))) (q (q (w 0x211c248846720fa 0x2e2450285af06ae 0xc043a38c7b149e 0x1bbc47088c514a2) (w 0xfe42088b630e56 0x22ac467840308fa 0x1db630d885f21b2 0x1fc5d881031a75)) (q (w 0x22e420d8411097e 0x1db269dc74b0e56 0x1db645c8fb91fc6 0x1d1c1c48037097d) (w 0xde39586ef0602 0x2c4a1c4c47d1171 0x614502884720fa 0x1dd43bd86c90e9a))))) (q (q (q (q (w 0x13d4092857b1366 0x150426485430d3e 0x2c4c6274fe383ee 0x406446b5159918a) (w 0x14f44a58fb921d6 0x203426d84c50afa 0x2ec445c807f105a 0x3f8c52f50199ca6)) (q (w 0x150445c8b1308fa 0xce47e087489fc7 0x23144558fe31406 0x22e423e8b131ca6) (w 0x43ac6a68f569f83 0x238480c88cf1f82 0x226c03f885f11ba 0x13242a284f49f83))) (q (q (w 0x2a840af8d589fc7 0x2e280cc5fb0bee 0x6928adc2030016 0xbc05c813702ae) (w 0x3e067c088c4a2bb 0x22d44698d0f1181 0x456a687c8d911c2 0x456e0b8805d00b2)) (q (w 0x38be1658e2f009d 0xe941d1810d07a2 0x457e150803915aa 0x7ec0d389850649) (w 0x5c28b0c05d00b2 0x45840d3832504ba 0x230468f85caa2c3 0x237c72f88d31196)))) (q (q (q (w 0x458e23487d69a3f 0x1e6439a897d1181 0x149a8b2c8df0826 0x7ec0d35167830e) (w 0x3e4c027516982ba 0xe8c1e88f938596 0x2b541b2808b074a 0x28407d810b00a6)) (q (w 0xa8401c8d7722c6 0x263405c40538a9a 0xf8c1a490651326 0xe941d180871df6) (w 0x14c619836922be 0xe42a68d7722d2 0x4582029d1630542 0xd1c165804f03fa))) (q (q (w 0xd9c6ad43d19df6 0x335c332800522ba 0x422a332c00d026e 0xd8c61980b903f6) (w 0x3bec1e883a306c2 0x21c04580d10cca 0x14c8b182a10072 0x10fc220909287a3)) (q (w 0x56c8ad80a506c6 0x7ec65a81a7026e 0x457c02982a10072 0xc8c0d34665a2c6) (w 0x457400480a302e2 0x1994619836706c2 0xe41e88ad522be 0xf4602991630542))))))) (q (q (q (q (q (q (w 0x3aa45898e131a1d 0x347a332c8e51c8e 0x25ac47286650cb2 0x8a40928ff9012a) (w 0x4f402783d3045a 0x2a466f80a72046 0xe4029808b00b6 0x458c150810b15aa)) (q (w 0x1004721466587a2 0x3bbc5be8f81089e 0x3572687c65b1626 0x29c7fc8665001a) (w 0xe41e8805b0152 0xf4602991630542 0x4dc10782cf1c95 0x4dc1078e4a8ccb))) (q (q (w 0x347c15a91649a3f 0x19944728e5f012a 0x25f451c8d709a3f 0x2d5a6aec8b51182) (w 0x155468f4d778806 0x35764728d5c9a3f 0x18e42fb85f9066d 0xe7c1f98d5c9c27)) (q (w 0x25468f8efb068e 0x3ec7c985551cbe 0x1dcc7d085de9a3f 0x22d4201873f14f6) (w 0x66472588d9040a 0xc9458989f103e2 0x14b416786590b3e 0x29ee2bd88e51cbe)))) (q (q (q (w 0x24dc3cc89d71331 0x22d24ccc7250e52 0x15e42d789991aee 0x3aa42d2861d0366) (w 0xf74472857b14f6 0x13402c8e5f0a5a 0x23824ccc0fb1f26 0x2c4c6ce8a7b95e6)) (q (w 0x1c9432c86310cda 0x397c2458403082a 0x3445a88e508f6 0xcbc006899907b6) (w 0xe341c98cf90406 0x3e4c0268d1f06ae 0x42c56a807f0116 0xe402d80a101f6))) (q (q (w 0x154c02991630542 0x25f2050c3d10aaa 0x230423e8493147e 0xe3608188b511ca) (w 0xa8401c80a119c2 0x155472f9163012a 0x2b52050c05307a2 0x458c04a82a1071a)) (q (w 0x14c1e885551cbe 0xd1c1b0839e871b 0x34a44b181931f26 0x3aa46ae82eb07e6) (w 0x458c04a82a10072 0xf442aa8e5f0aa6 0x22c05080a300a6 0x2b620c9c38d01a2))))) (q (q (q (q (w 0xc941a38df906c2 0x3bec09e8199009e 0x64c16786651e9e 0x28c1c6808b01a2) (w 0xa848b183d10142 0xad447740a18072 0x3aa424d8de7045e 0x3bec09b81551866)) (q (w 0x22c7c983471e42 0x458c150803915aa 0x155402980a90a5a 0x2841e885530672) (w 0x64e7908db68147 0xd1c0b88f7d009d 0x64e02e8193001a 0xd1c017813702a9))) (q (q (w 0x4340c98c331c5e 0xa8401c80a301a2 0x2ac052805322c6 0x8ba051c0a10152) (w 0xd9c1cf83fb0596 0xbc09b81551866 0x3447c941939e42 0x38ba1c6c2a10116)) (q (w 0xa841c68ad5021a 0x104c6034393a2c6 0x17721edc97912ae 0x104c46646318ee6) (w 0x18c44bc895709c2 0x63415a81ef0b5e 0x34471c8231024a 0x3462ff84c10a5a)))) (q (q (q (w 0x1d84469890711b1 0x52c46f84130f32 0xc9415a822d033e 0x39d40db80d115aa) (w 0x30cc19b81fb09ae 0xe4c02683fb0792 0xd8c203839f07e6 0xe40518193001a)) (q (w 0x29429691630542 0x2ac7af85530152 0xf442aa80530142 0x30cc17684a48147) (w 0xcb489a839f07c2 0x2a405591630072 0x346050840706c6 0xcdc1e483df076d))) (q (q (w 0x43456a422d8732 0x5c2196c2a10116 0x13c09e8f7d1d56 0x8b41cf83470596) (w 0x341b1840701a2 0x14c1e885530072 0x458c19680a10156 0xe4e24d8442845b)) (q (w 0x25ca1dbcd811161 0xf6c3af83b70bfa 0x392c1ff85af056a 0x126c1c981b507e2) (w 0x5540268c331d52 0xe6401f82d906a6 0xbc0c981370672 0x27c42d2822d1e42)))))) (q (q (q (q (q (w 0x29429682a10072 0x2ac7af85530152 0xf442aa80530142 0xfe0519163065a) (w 0x101c18b8dc5005d 0xd9c24d8393155a 0xbf20c9c2ed1866 0x101c017813702aa)) (q (w 0x2a405580a50542 0xd8c0688336836b 0x13c01783470762 0x7a40cf8f7d026e) (w 0x64c0da82fd03f6 0xcb405582a10072 0x28405480a522c6 0x13a01fc0a3007e))) (q (q (w 0x5c41cf8f7d068e 0x1294051c05d07c2 0x196405480ab0072 0x294332802f06c6) (w 0x14c050832d007e 0xd8c2038da922c6 0xcb401f8665005e 0x28405280ab0152)) (q (w 0xf4c709403fa2c6 0xe7c1fd8bbf1266 0x11f46044053868e 0x154c2aa88e5116a) (w 0x24cc50a8cb50a5a 0x7ac0f1805d1b56 0x78c0ed803902e2 0x398465a854d02e2)))) (q (q (q (w 0x3df472585ff03fa 0x1124029804f027a 0xcb43328023059e 0xa8401f80e7010e) (w 0x287c46940a18072 0x15e446c88b50806 0x8142fd81eb03c6 0x32d4725819f0a5a)) (q (w 0x391c199832f06ae 0xb3c32e836518ae 0x42c1b0800703f6 0x1994011836315b6) (w 0xfc0738087065a 0x3472068c0390542 0x186c4f888b50806 0x34409f82290c06))) (q (q (w 0x196432e8b1311ca 0xcc41b1836506ae 0xd840038c570666 0xcb433280230216) (w 0xe415080e7010e 0x286050803f15b6 0x3461b183610941 0x153405186590949)) (q (w 0x4f40fe8cb5175e 0x2840688053009e 0xcb416786650046 0xe415080e7010e) (w 0x14e01f8adb0216 0x1284050c407088d 0x3467fc8d5a8147 0x34fc06885550f01))))) (q (q (q (q (w 0x21c58680310cd2 0xe4150803f01ce 0x4dc0aa800481a3 0x128405180d0800b) (w 0xfc56d810b000a 0x147b780390542 0xa8407380870942 0xfc56d810b0072)) (q (w 0x232c23e8eb28147 0xce446988b511be 0x154c2a68555073e 0x2c3c1f583e10a5a) (w 0x28e02980390146 0x11f46bb84931895 0x34647288b51182 0xe415080e700fe))) (q (q (w 0x55601f8adb0206 0xc741918e5d2119 0xe40aa855520e2 0xfc56d810b0542) (w 0x7f465a415580ba 0xe941fd804f027a 0xcb401c854d06d2 0x28c01f8dd502aa)) (q (w 0x11241b18f5882ab 0x3444f88d0e8327 0x78c02783d50ae6 0x69c7fc813d187e) (w 0x40c03f8cdf2046 0x1c62b81fb06ae 0x64c0198365065e 0x28c0aa810b000a)))) (q (q (q (w 0x39c043832d00a6 0xfc56d80390542 0xce2aa80d0800f 0x64c081807f000e) (w 0x2b6c0858155000a 0xa8407380870146 0x420a003c03f0072 0x140c980070066)) (q (w 0x40c08580a302aa 0x39c56d807f010e 0x458c01f82a10072 0x230c23e827e800b) (w 0x21c0114007916e 0x17fc30083368067 0x13c4ad85a6807f 0xd941a483a080a7))) (q (q (w 0x239c17483548147 0x7a068c4c91326 0x5560d381a503fa 0x393446c8401225d) (w 0x64e45a88cb1182 0x2e3a0edc5af0c7d 0x3f425041e994f2 0xa865d99098845b)) (q (w 0x43d216ccfb7082d 0xd5c67242ed8a96 0x6fe16281be85fb 0x358a18ec3970035) (w 0xc8e435840308fa 0x22da196c6531621 0x22ba199c47f08fa 0x11f445a434788fa)))))))) (q (q (q (q (q (q (q (w 0x22e4104890a86a7 0x162c1ad43618db2 0x211a1adc12b0a7a 0x184427a4393a052) (w 0xe6651e8888872f 0x36e21cfc141009d 0x2dba1d8c7110e62 0x39a21dbca210636)) (q (w 0x100c45c43c98156 0x1ca477b8ca107a3 0xf4e1bd8fb91172 0x34821edc58d1a21) (w 0x2f7a1efc0970c1e 0x2f8443b43fb96a6 0x2d2426bc8611066 0x1e9c3d686e50cfe))) (q (q (w 0x25c22d3ced9153a 0x1b844d346319722 0x21d4444810512e2 0x39ec2d3889b108e) (w 0x21dc2d987268cd3 0x1b8679e8f390c12 0x135c30482e50499 0x1e9c3d686e50cfe)) (q (w 0x2de2126cd730dc2 0x3f422146e1892a 0xb8c87087a68ebf 0x3ef431f47819376) (w 0xadc31848e591c6 0x4144da4631840e 0x1d3420d888d1072 0x19043d387ab0e52)))) (q (q (q (w 0xaec31448ef8c12 0x109c31488c292c7 0x1e9c3d2873512ae 0x2bd44a849738c86) (w 0x20ec505888e92a3 0x252e19f894a9333 0x26d6454833f1199 0x22b250acc7d082e)) (q (w 0x2f8a53cc4050806 0x2b5624b89911286 0x22245da847d1489 0x28f443d8105147a) (w 0x20e46e188b895b3 0x2e2256dc88d10f6 0x25c6154af394d2 0x230c08283df006a))) (q (q (w 0x217444c88871152 0x27f47cf4b0d908a 0x1cc6f147598eb2 0x11fc4714b118fea) (w 0x15402b8dba9723 0x3e7a02ac4d51db6 0x41425c87490dca 0x20f480a8eb0975f)) (q (w 0x3e9444a4bb59122 0x301e24a88e297c3 0xf7a604c3df1079 0x27da615c7490e6a) (w 0x62487b49f78c3a 0x13242a18aef022a 0x30ce4aa837117aa 0x312e24c840512fd))))) (q (q (q (q (w 0x27b41c3850918f1 0x1d2c3648a6914a2 0xd408284bf0e92 0x315e0fb853507f2) (w 0x21ea1d8c3b115d1 0x2a5462b8ae988fa 0x21e441984611096 0x2d865b087aa9943)) (q (w 0x22e265ac2910f1d 0x33e603f8ce5882a 0x211c44d84531479 0x343e44488c51172) (w 0x29248928b83107d 0x2e0c45e4a498416 0x2e0c4174d1190a6 0x2e0c4584d1d907e))) (q (q (w 0x292468e845310a2 0x2bfa524c20b1a22 0x432410989271b2a 0x13245548e2b1b2e) (w 0x239c1b8815f0a8e 0x13cc01d83a695ff 0x368c2934b83827e 0x347626489551a23)) (q (w 0x430268fcdad1615 0xdac50887dd07c6 0x163c02f83109a43 0x300c34886850572) (w 0x43d202fc2e10a76 0x152c1068def1c02 0x2dbc07b90e89ab7 0x357614f820d1442)))) (q (q (q (w 0x83c1a88e0b0ebd 0x25ec4b34351841a 0xcfc29f845d07f2 0x25ee24a8a048ebf) (w 0x9246c0c1651621 0x365610682990da6 0x22aa602c5831809 0x302c4814da39e2a)) (q (w 0x1e9c6e687570586 0x4ac17189bb040e 0x42da161c27703ee 0x3f62605c44101fa) (w 0x368c32b88a91eca 0x36a64458865106e 0x36d24dac9b51505 0xf8c1d24dad841a))) (q (q (w 0xef45934db7a106 0x100c4fc80c29b77 0x327424c8b5893f3 0x8244ae4b598c0e) (w 0x1e9c2f8909692bb 0x370e0a6864113fe 0x375623e84030d69 0x8020e3c1c70345)) (q (w 0x13242934de383a6 0x132c5f24e018a8e 0x16c48584be58b2e 0x2b0656088ae9c27) (w 0x390e450857d1149 0x2ac0ca831d0891 0x41f42338d5d1a7e 0x41423084be863b)))))) (q (q (q (q (q (w 0x6145cc8b889c97 0x2e662c589d6830b 0x2a02726c4ef1ed1 0x11f45bc8e5f936e) (w 0x22542688b9e9cc3 0x420a754c9e30c7e 0x397c5024eab961e 0x2a5c51b88bc9cbf)) (q (w 0x3ace1fc8b629d63 0x396c81488cf1156 0x31ac4a981c89cb7 0x117423e88ee9db7) (w 0x235c45888811db2 0x115c5d748ef907e 0x8c25d7c8411106 0x18143214ef78512))) (q (q (w 0x3cf619f88369e43 0x22427a7c06d01e5 0x22ba7acc8bb2036 0x3a247a04f5fa026) (w 0x86415b821f1ebe 0x3d061798d9e9d13 0x3d7e4858d3910ed 0x3d9642c82911105)) (q (w 0xc044f687690709 0x369a3b4c5410d96 0x41a7b7c3f908fe 0x348c3f74f7d8a96) (w 0x367a691c0270052 0x15e27dbc49d0936 0x16642cd8d871b36 0x1346c34fd98c3a)))) (q (q (q (w 0x3f642b8856f1b36 0xdc470d4fd98c3a 0x239c1aa80fb04c6 0x2bfe7158aff02be) (w 0x382270dcbb30af1 0x38227fcc51f02ce 0x329413382f11be2 0x2c426a85ff1ff2)) (q (w 0xbcc8908d9e9c13 0x250c64e4ff985e2 0x4540b450139322 0x406e0a589fe82d3) (w 0x21f2832c28716dd 0x396c7e0508b8416 0xa7c31982311172 0x186c2fd88c511c2))) (q (q (w 0x44246cf4e5b8c32 0x3f0624d849d06d6 0x1642e38e070941 0x367a703c52d00ba) (w 0x2aec0af8e151c22 0x372c8414abba222 0x147c13086d70c2a 0x384417980ad02be)) (q (w 0x132455d85ff1b3e 0x381c29684d300aa 0x185c6e58b0e9c23 0x14f45da88cc9b97) (w 0x3eec74086ab1f52 0x18541308333012a 0x196c6e5844d08d2 0x14b432a84910cae))))) (q (q (q (q (w 0x233459c8bb49d03 0x275c5128d70976b 0x14f4429885d10a2 0x39d41f883f3176a) (w 0x194c32b8e290666 0x1f9c30b803b089a 0xda474082eb04b2 0x17fc2fb86d71b7a)) (q (w 0x2aec70484d509a2 0x14b426980550992 0xf212cce111c0e 0x31ac881826301ae) (w 0x196c0af8e150522 0x132455d8e1104b2 0x14b42ff84d300aa 0x39f431340559c0e))) (q (q (w 0x14f442e42599732 0xb143ec4bb5919a 0x4147e8883d105e 0x12d425c85d50bb6) (w 0x1cd4528874d084e 0x1e643cd879d0db2 0x966202849304b2 0x176e41e853d105d)) (q (w 0x176c23f845704b1 0x2c2432b8bb5224e 0x9844b0828d0526 0x85455d82f3015a) (w 0x1b5c664898d0cf2 0x148c1ab89931c0e 0x40da02ac52d00aa 0x214c12cca53190a)))) (q (q (q (w 0x230c73c883b10d2 0x22047cf883e8bb7 0x3ee472847d99126 0x42608480f29577) (w 0xa546d78ebd0b59 0x2ed62b485229613 0x230424c8405156d 0x2ade4708843110a)) (q (w 0x14640cf81fb1995 0x151c2d282950a3a 0x2e4462488c4833f 0x147658988ab11c6) (w 0xc7a2a3cdf91be9 0x2ada18fc2950a96 0x151c32e85a59e02 0x83c1088ea09993))) (q (q (w 0x19646644ccb8bfe 0x1cc14585a49993 0x196414a867b011a 0x332a6dec04b0cba) (w 0x36f42ff8601219a 0xf641e7859d1992 0x2fdc2d44cc98cb2 0x8342d245a985f2)) (q (w 0x16942648db48b4b 0x197416782950b52 0x2ada2d2ccc90cb2 0x8c198852702be) (w 0xa541178603026e 0x1964780862f059e 0x167c04484d10cba 0x43cc62145a98b4a))))))) (q (q (q (q (q (q (w 0x2ada5fbc4d11b3e 0x196478085a9041a 0x4245fb45a98cba 0x8c47ca82110046) (w 0x167c4d585a90213 0xb3c14a85a509a2 0xa5408445a58c6a 0x13444d5859f059e)) (q (w 0x16a607f8a7e8213 0x1ca41a9841b1169 0x76e0ed88e094ff 0x1e9c0ed849511c1) (w 0x63c841844d14fe 0xce40a485a9064a 0x149c02d8569066e 0x382c73b8bf70a46))) (q (q (w 0x1804107820d0046 0x196432e82cf052a 0x13444d585970b3a 0x424076808900fe) (w 0x8a076c59f0c6a 0x180c09b8149880e 0x42404480ed045e 0xb3c14a84d10b3e)) (q (w 0x232076c62f0c6a 0x10246da867b05f2 0x42614a85fd0c02 0x112c222836b08dd) (w 0x76e73b8a7a831f 0xd4c45a845d18b9 0x76c3d387291086 0x3bec145818f0922)))) (q (q (q (w 0x19ec301807f09a6 0x18bc55186590cba 0x1e220c7c2cf052a 0x382c860805b21b6) (w 0x17fc10682111996 0x3b40848aa3031e 0x196416782950b4a 0x2b8455b40ed8c5e)) (q (w 0x196432e80ed0a9a 0x377c0398ca28213 0x1ce0848def1bea 0x3794084c4070c05) (w 0x151c058813700ae 0xb3c1068def1e12 0x8bc300835080af 0x3ec07a83250332))) (q (q (w 0x2d61678295016a 0x18041078e0b088d 0x8c70580a081eb 0x2d407a822f026e) (w 0x3bb2050c2cf052a 0x102433d86030a2e 0x284004800b0422 0x1534237807300ae)) (q (w 0x197414a862f01da 0x1354019867a80af 0x2302039c5ff09a6 0x14ac2d788e116b2) (w 0x2ac04a836f1e46 0x140af8def0a8e 0x33840da86028143 0x2d614a80d301f6))))) (q (q (q (q (w 0x2d4074810908d5 0x1414a819d0452 0x14ac2d48984816b 0xd5c0c940e99c16) (w 0x3d61028e7701db 0x14ac0ca8f991309 0x3a42358f2301ea 0x8bc6688eaf0c02)) (q (w 0x1414a831b016a 0x2d604380230142 0x5740c88a611b3d 0x232c89c89a481eb) (w 0x39dc58988d911c2 0x21c33280230142 0x196432e829500e6 0x14296808b12b6))) (q (q (w 0x36c223410980ae 0xcdc1e78f93071a 0x2d40848e0b080e 0xa54039865d059e) (w 0x1994011862f0cb2 0x22c4ad9053010e 0x430205ac057000a 0x382c06dc5231f36)) (q (w 0x81407680da8213 0x4247918e770c06 0x3b64ad905301b7 0x232c46c911113bd) (w 0x101c1178b13024a 0x39dc05a80ed0c02 0x256c33280230142 0xb3c2bd808b010e)))) (q (q (q (w 0x15c03980050cba 0x2863178659052a 0x6742358c6d1d15 0x332c01f80db1c16) (w 0x400c82986010422 0x38fc1188f951bbe 0x18bc0508daf046e 0x1432e82cf0cb2)) (q (w 0x1ce14a805700e6 0x434045863501e5 0xb3c02b80730b3e 0x22c71f85ac80af) (w 0x1ce0258049059a 0x45243d387291369 0xccc589863f1c7a 0x30a471e40a18a3a))) (q (q (w 0x28205ac8df11c2 0x3ec54c80e5089a 0x15e42d783550b76 0x83401f8d9b1c16) (w 0x8c401182dd09a2 0xc947ca8cb1000a 0x43bc6cf40db852a 0x229a076c4d11b36)) (q (w 0x4264658c2914e2 0x636291818d0a55 0xa5406d82110461 0x18fc1208ede81b7) (w 0x14741998b130142 0x151c22684391532 0x38407585af0b76 0x65c29285271552)))))) (q (q (q (q (q (w 0x15ec06d8199030e 0x36bc002905309a2 0x38bc1e78237187a 0x28614a805700e6) (w 0x382c2048e051dd5 0x44ac32f8e2d0942 0x367c07685bf02ba 0x36e7ca82951962)) (q (w 0x3b602e85bd13e9 0x3e5465884d101b6 0x1cc71783cf1b5e 0x284085829500ae) (w 0x16f42df8d9e81b7 0x28408580db031a 0x2862688295046e 0x2d206dc19922cd))) (q (q (w 0x105205ac2dd0a96 0x452486f818f9b0a 0x3e642268b130666 0xc9405a85270316) (w 0xffc2038a9901b6 0x4dc11480230c06 0x1fc00284d1052a 0x3b3205ac10b010e)) (q (w 0x2d41178601007e 0x16fc6cf84d1052a 0x16bc2b385690b76 0x1cc61e90530af6) (w 0x151c050800500ae 0x36e08488de816b 0x197a084c8b514f2 0x57407a8d9f05de)))) (q (q (q (w 0x2d4291852b0a96 0x8ba05ac05709a2 0x56401883b3007e 0x2d42de818d0a56) (w 0x30f482984d1052a 0x21c002805700e6 0xa5411740318142 0xcbc006815d1602)) (q (w 0x7ec06c403f8062 0x7345808d9b033e 0x15c14a85fb0af2 0x8bc197800d09a2) (w 0x284268803f0a4a 0x188a01fc2950062 0x18fc3d289571852 0x1a4c58988df11c2))) (q (q (w 0x148454c81a501ba 0xfc2d785bb0a32 0x28402b82950af6 0xc41b7854706e2) (w 0x13442b38602807f 0x3667ae84b4816b 0x1eac394874d082a 0xccc28e86430f4e)) (q (w 0xb747cc844d1626 0x367c0c5818714c2 0x29e426889ab0a4a 0x152c735810881eb) (w 0x2d41bc8a9901ea 0xdbc2a3803f0452 0xa542bd83710662 0x1402b8073187a))))) (q (q (q (q (w 0xc601880a100fe 0xfe45a840301b5 0xc4011820f1b89 0xc614a80a1010e) (w 0x1445a845b114d 0x1f3a01fc005007e 0x30f401f408789ca 0x230a01fc05700e6)) (q (w 0x2aea050c8c5145a 0x189451687990e52 0x3acc46640b59626 0x452405080b51152) (w 0x437205ac3331626 0x1e4c39a866d15d6 0x25cc76f86250f32 0x16bc29183570a3a))) (q (q (w 0x29e45898333016a 0xc5c2268df51532 0x152c30b90790cb6 0x30f401882b5007e) (w 0xa542bd800500e6 0x2312002c4d100ae 0x2a6421390dd15d6 0x284516900e8063)) (q (w 0xc41ab85230b5e 0x1e643c987350cda 0xc653c8a990c4a 0x221c76f8d411901) (w 0x211445b88e31186 0xccc53c8b130062 0x18944da88b68063 0x1e9c3d2872912ae)))) (q (q (q (w 0x233473088b6807f 0x279c7ae40739152 0x100c43d40a1896a 0x2bac43f88790142) (w 0x1e643ce87290e9a 0xfc57e80730c4a 0x3984467403f8666 0xfc42388b91156)) (q (w 0x245c29d8ba0807f 0xcfc20184110e56 0x28624a88ce80e7 0x22e205ac4951155) (w 0x28405a8073092a 0xf418f8125007e 0x196c199803108c6 0xad414a8617089a))) (q (q (w 0x30f42a583171bea 0x134402b857b059a 0x1ddc2f14031800a 0x22dc45c8f5d135a) (w 0x3d542f1403f889a 0x188c471407399da 0x29443cc807281b7 0xfc20d872b0e52)) (q (w 0xce401e81a903e2 0x1242d68a4d0692 0x8a4011808d0b5e 0x44ac2bd82111602) (w 0xccc2a58617089a 0x75c2d6403f80fe 0x2c2401f822f0436 0x397432d8057052a))))))))) (q (q (q (q (q (q (q (q (w 0x221a01fc0050062 0x1e6406d8623183a 0x105439287290cda 0x8f2039c3330806) (w 0x22e443d8623092a 0x43d403f8073116e 0x152c268857b195a 0x166402683331cba)) (q (w 0xc841b8846c80e7 0x18041088023066e 0x15c01f83d900e6 0x185c226865b09a2) (w 0xc472e82950a96 0x361c5da4005800a 0x14018c4d1079e 0x134407640058a96))) (q (q (w 0x16ec70d8cae807f 0x180465d405789a2 0x211c5ac883a80e7 0x3b686d90b6811b) (w 0x3d642385b31081 0x4262238c0b0885 0x42e09a81c71de5 0x4d66f480591715)) (q (w 0x11fc09bcc2713ad 0x8ac5838414830f 0x1224481418b80fe 0x646201845f031b) (w 0x1a7c27b83d90edd 0x34c67d41938992 0x8347468193191a 0x5ac36940d399ae)))) (q (q (q (w 0xa24646805901f6 0x267c63e4195841a 0x2ad20cccced032f 0x299419b862f0ada) (w 0x2dc01184350872 0x83464681411352 0xa2466b813f032a 0x3d744d6419d89ea)) (q (w 0x35dc6d0419f9172 0x1cd43948a791e46 0x71e47288d4836b 0x42420ebc3610f31) (w 0x12546c141db840e 0x219479d886883f7 0x8a6103904c8437 0x226c115c3f91c95))) (q (q (w 0x218c1158864847b 0x131c11442419062 0x21dc44a860d0453 0x1ddc25a428b9126) (w 0x316451c8944852b 0x22744568a791e46 0xbe62018eca85df 0x3b5a18dc40b1cad)) (q (w 0x25a437787471ac6 0x20f419188908643 0xc8c72f8da28647 0x20cc2018d628647) (w 0x30c462432f90c2 0x16d44e14351911e 0x222c627889286a7 0x3b2444f4361911e))))) (q (q (q (q (w 0x358c41d435186a2 0x228c72f88c6871b 0x8ac6238da888d7 0x1bbc44487470522) (w 0x100c13c8ff51822 0xcba250c89b108e 0x16bc3ee432f9376 0x182431f8f671d52)) (q (w 0x118c838832f10ee 0x19b43a38a051b52 0x26a197c7250dde 0x3e7430487810cde) (w 0x1eec20e846320e2 0x145e20189690fd2 0x20c228ccc470079 0x2194814851d941a))) (q (q (w 0x2bfc4354521940a 0x151e3028e2710da 0x22a445081f91145 0x15a6302846a8acf) (w 0x255c50a8d4b18fd 0x15b63a487470e52 0x19ac39086ff0759 0x1d0c5288479182a)) (q (w 0x18fc3d287a90e7a 0x100c30285b51a56 0x130c1a080190ec2 0x394c71d8c468b4b) (w 0xe8c01c900e8b53 0x1a221d1c55520e2 0xbe4746812514ee 0xd5c1d18469201e)))) (q (q (q (w 0x1d5c62388c5084e 0xd0419c80190e6a 0x16a420a807f105a 0x19aa1a0c7290806) (w 0x393c00c8341101a 0x16944558e3b188e 0x13fc26186570cba 0x23fc1e34341867e)) (q (w 0x7b485d85288747 0x3ec09e82fb1922 0x37bc6fa815f19f6 0xf1e8758555041a) (w 0x16a63f38c471a1e 0x420a17cc47d05f1 0x2c6af805b0406 0xe42aa8e691242))) (q (q (w 0x40a417c45ad88d2 0xd0420842f985fe 0x233c3a4852f0e52 0x343c08283fd0972) (w 0x235c23e9029108e 0x197444d85550b52 0x311c462844f0802 0xa746238b13053a)) (q (w 0x197444d43419172 0xd0458982f907fb 0xbe645c8e3b188e 0x45621a0cb5d1b71) (w 0x15ec0c245a988fa 0x16fe0fb854114e6 0x168c0d481e10401 0x217c6ab829d027e)))))) (q (q (q (q (q (w 0x226c2a184c90b7e 0x2a0446741e190ea 0x1b245348a5103c2 0x8ac3a4874b0e52) (w 0xdec44d803d108e 0x1db20f0c45b07f2 0x259c53988dd0af6 0x3ee469d891714a2)) (q (w 0x150c42f801b119e 0xa7c83e852d0a96 0xdec1fc845b03c2 0x148a0f0c8751136) (w 0xdac01d90e31b6e 0xbe42a490eb08c6 0x78643a81e11156 0x1f1c155c2ab1b8d))) (q (q (w 0x2c4c25c87510cfe 0x226c0fb810508ba 0x16c02e82fa8c6b 0x211c0f086348cbf) (w 0x31ec44d466590be 0x19be02884be8cd7 0xed20a4c4090291 0xf3e2b88579079e)) (q (w 0x15da344c5fd080e 0x17e42fe857107d2 0x1db60a491568e43 0xfdc481858f0a65) (w 0x20343ef88c51ae2 0x1cac48b88d7105a 0xc72299c6ef0e8e 0xa4c5b78d3f1346)))) (q (q (q (w 0x102c08d458f841a 0x396c2998cf90fea 0x8e442f9031119e 0x22e423e84030526) (w 0x1d2462c4533841a 0x23142998db90e6a 0x22e423e88d70b1e 0x3426a8b468a67)) (q (w 0xfac07e8d9e9183 0x238657987489197 0x3672472c54f00a5 0x8aa47fc00d066a) (w 0x152c83c49219882 0x186c2a18fec928b 0x268e3d08a4a92e7 0x186c7f549ab98f6))) (q (q (w 0x453444649c38996 0x13e41cd803c93bf 0x279e2a890250f1e 0x8a4fac29f1ba1) (w 0x17ec1088d9d0652 0x1c41f18954942b 0x8ba051c0a306ca 0xccc13f439f873e)) (q (w 0x41478186fd0e9a 0x415a13fc839111a 0x19fc8a24a61892a 0x298432b88b894ef) (w 0x22c441c8f5d020a 0x4145304a7b911a 0xddc83c8f5d1072 0x3b8a53fc5511162))))) (q (q (q (q (w 0x31ea551c2dd1b2a 0x28944b14ab58a82 0xdac2e29082956f 0x101c7f7846317aa) (w 0x380255dc4c90292 0x168c8aa4ae186ae 0x2bce04480228b47 0x2c1e10880890469)) (q (w 0x2c2604582870461 0x8a5a3c6e51a19 0x31525aec20f0422 0x186c7f64b47968e) (w 0x292654a8a4896df 0x211a52fcb1314bd 0x124c89246358c6a 0x102c2514ba1909a))) (q (q (w 0x256c31b8f688947 0x18de264813f1aae 0x13d47f590b5196d 0x2ed630d85972016) (w 0x2d7a5fbd13b1115 0x11f481e4c0b892a 0x215c79281051b8e 0x150c41f8b651126)) (q (w 0x133c7f74c118aa2 0x328443b4c1d801a 0x15044d54c279102 0x2f541f190829357) (w 0x118c2a78a1106d6 0x112402d8db087c7 0x284675590830886 0x23d24e0c61b1381)))) (q (q (q (w 0x393461e48f5827e 0x310619c90f09853 0x1b245348a510b7d 0x6a40e988f49887) (w 0x132414e813f1aae 0x23d62498c4e83a7 0x9d439d86eb1691 0x273239dc09713d6)) (q (w 0xcec6014c4fa042 0x125423e8b6098db 0x2d845134c7b8ce2 0x320613a90ae96c3) (w 0x299488081491dcd 0x26cc2c091329943 0x1b9c3728a510df2 0xd4028458185be))) (q (q (w 0x35c41fb91329947 0x9c416f87450dea 0x32b62498a408deb 0x248250ac20f1429) (w 0x2fe2490c10504e6 0x2d4e170867116a6 0x20e2658cd110a45 0xd247cd4cbb9e7a)) (q (w 0x33260118d9f19a6 0x367c1f7846f0885 0xc92665c1491992 0xebc165804f1d8e) (w 0x37fc6ec833700de 0x5240118ccb0a46 0x59c0b28ba91b3e 0x2ac058820d04ba))))))) (q (q (q (q (q (q (w 0x117c71b406f8166 0x214442e8859067e 0xc964278855105e 0xebe432896710cd) (w 0x7dc43285412219 0x23dc1f781089753 0x426231854906d6 0x25d2665ca0b10c5)) (q (w 0x25d6456887b1cc6 0x2252668d11508d9 0xba670c8830186 0x135c444402f815a) (w 0x135e03e8022815b 0x2b6e44682b715b5 0x226a4fcc47d13f1 0x26ea1ccc8470732))) (q (q (w 0x21a4447887d07f6 0x22321fdcaf51076 0x2144458886712ba 0x257445e4cf9915e) (w 0x22ec434888f10a6 0x30663e88c1892bb 0x343622d833f13f1 0x22fa687cee31171)) (q (w 0x20e24d7c8bd135e 0x100c4284d118806 0x350620188ae9a77 0x22c26a5c4031139) (w 0x1fcc4794d578806 0xa6afc81b0f8a 0x1f8441840039cda 0x360e41e882f106a)))) (q (q (q (w 0x366e44d8607111d 0x44da6cec4951135 0x22426d8c4c909a2 0x11f44318a8103a6) (w 0x36de2a5888d1fea 0x119c01e88351116 0x32c26dec4630dde 0x32c610682111c16)) (q (w 0x226c43b8b9b1461 0x180c11886190512 0x256c0a482d31962 0x13d460e8b6f0af6) (w 0xce403f889116f6 0x218c20884151502 0x15042018ff508fa 0x13fc6d88dbd109a))) (q (q (w 0x119c41a844d111a 0x25e4231888b07f2 0x18145af495b8dde 0x226c6dec49516f7) (w 0x256c449865708fa 0x256e231888b111a 0x226c43b86091539 0x37467118f4a9b8b)) (q (w 0x256c3d286571b89 0x37662d78dd10886 0x226c3d28b9b11f9 0x36fa6efc87712b6) (w 0x1bdc0568e8718aa 0x3ffc45c4dbf8dc6 0x31ec3048f9c9bf3 0x3c541fc840308fa))))) (q (q (q (q (w 0x41dc24a824c98f7 0x36fc3778df918f6 0x180c1028af51bbe 0x1f2126c44d0cae) (w 0xe5c1a7804b0126 0x25cc12685fb0c5e 0x37c432e878f015e 0x52c0af815d0312)) (q (w 0x38cc0a4802320f2 0x15441b8892d027e 0x286a03ec36b0992 0x219c15b914512b2) (w 0x23f40564093911a 0x1b543368af51ffe 0x30b2056c9810dee 0x1b74358804517be))) (q (q (w 0x260437b82b7201a 0x16bc32b80ac815f 0x375443140ad8126 0x31b4189424d906a) (w 0x1d44394867f0822 0x1fb423e84bf0e92 0x4145048d6f102a 0xd3e1fc8d731dfe)) (q (w 0x1ac64198d4f1061 0x282443082df069d 0x28241a7c8651ae6 0x2b47d589598d62) (w 0xa440498d73210a 0x295401e813504d2 0x49409f807d06e6 0xdac2648371125a)))) (q (q (q (w 0x430203ec55120f2 0x1e24301805b0c32 0x41dc04940ad9ce6 0x36fc3778df918f6) (w 0x38d40928ddb15ea 0x11340568023125a 0x37446b984430896 0xf45b781d31bb2)) (q (w 0xf5c0a581490212 0x149c4aa90bf11ce 0x19742a8907900fa 0x3864436407d8992) (w 0x3fd443740ad907e 0x195c46e47899082 0x11f46b1849517bf 0x2254420886f0806))) (q (q (w 0x31b632b82f8985b 0xcba250c6570941 0xcbe23e84a1092a 0x12545af8517106d) (w 0x2b425088350c0a 0x1286201847d1fea 0x145e459908514f5 0x49431d900b18da)) (q (w 0x1f4433809315b6 0x154483c865d20ee 0x41d414e851894f7 0x1b4228cc55120f2) (w 0x19fc2488e650806 0x428c04a87ad088a 0x118c6b985a7185a 0x31b47378c4704d2)))))) (q (q (q (q (q (w 0x28422d3c65715ea 0x66c7f5834d1b0e 0x132c2cb900b09ea 0x311c23185a70c36) (w 0x29ec32e855120f2 0x31ea0cdc07d0a32 0x377c54e87a70e52 0x421431d8e6f1db2)) (q (w 0xb7c3c1834e95b7 0x25621a7c6d90d62 0x35bc34746b19ae6 0xb7c8a180af098e) (w 0xd3c37c86b10daa 0x2b2057d0851ae6 0x1b742f5860d129e 0x93484286b1015e))) (q (q (w 0x3f7443140af9ae6 0x1834611424d9d0e 0x218c4498ff50806 0x3ebc186434f906a) (w 0x20fc7f082b70c1a 0x1a2a358cfad1a22 0x21943068c7914a2 0x1ac46b7886d1982)) (q (w 0x68c26081f1069e 0x30b40578125125a 0x10240cd803d16de 0x14641268a7b1ae6) (w 0x154483c865d00fa 0x1a5c26380ac815f 0x2a741ff87a70e52 0x31b42d38e6f1db2)))) (q (q (q (w 0x4e4805892d185a 0x19742a89079099e 0x1f428c8a7b1ae6 0xd3e4db822a8273) (w 0x218443c8ae91fea 0x66c05788771066 0x29ec09c81490046 0x19742a890790a32)) (q (w 0x365c01140af80fa 0x69c6f481df17ae 0x41e41488c47007a 0x2be32e8551015e) (w 0x14d423e8a0b106d 0x1254834890714fe 0x1f432e855120f2 0x11341488c470296))) (q (q (w 0x8c10a89c1196a 0x1d3405781570292 0x1e943d5876112b6 0x197476c86410f4e) (w 0x8544e08cb500fa 0x8c2e482dd0292 0x69e14880af02ae 0x14d411e8977120d)) (q (w 0x211c45588dd08fa 0x154483c81a71172 0x311c32b814b0cba 0x8c10a89c10522) (w 0x69e05781570292 0x125423e85b31315 0x234446b83f9020a 0x224c451883f1162))))) (q (q (q (q (w 0x19742a89079034e 0xa44623865700fa 0x52401182151382 0x19120d3c0af02ae) (w 0x11f42d984bf1312 0x235c1fc8105092a 0x228c41f88b111a2 0x1fc7d141df9126)) (q (w 0x1ca47fa841510ea 0x22ac23e823d0e92 0x77c30288b9108e 0x270416e81a70bd6) (w 0x52401182150b92 0x55c32b8c47089a 0x154483c8291196a 0x69e057807d0cba))) (q (q (w 0x237443a847d0451 0x222445c884707a2 0x154483c86571cf6 0x77e03e81a70a32) (w 0x129422580950cd1 0x5c402e8059011e 0x62449685fd099e 0x19742a8907904d2)) (q (w 0x1f40d38519015e 0x146456d8a7a82e3 0x154483c807d034e 0x18ec32e81710f1e) (w 0x8a62678e3082e3 0x4e40d381490335 0x4e60ef8171034e 0x402c0c48c4716dd)))) (q (q (q (w 0x2b2057c0af0aa2 0x22c46ab886d065e 0x69c28c80af0272 0x1f432e855120f2) (w 0x41d414e8dac815f 0x11f41a741398aa2 0x355c45180ad02e3 0x626449883f1162)) (q (w 0x1d1c23e832f0481 0x41e401e81390dde 0x1f405784cd0aa2 0x2944563419b8cba) (w 0x904208874b0672 0x219423e83f90a6a 0x6240cd84a11982 0x2bc266803d0272))) (q (q (w 0x41e4842865d00fa 0xdfc06741398aa2 0x1d243a586ad055a 0x4141fc822b1306) (w 0x145c20181388337 0x1f432e855120f2 0x111c07e8ab080fb 0x118c1b182910886)) (q (w 0x101c006800b188e 0x13d419489c28017 0x2c03e85972016 0x154483c80af099a) (w 0x111c1088ccc80fb 0x5244e08a650886 0x184c30881171a8e 0x2dbc265861b0cae)))))))) (q (q (q (q (q (q (w 0x12941f3856e815f 0x110c22380fd15ce 0x2f941ba856e822f 0x165c265861b1a16) (w 0x845478b928273 0x101c30d8be50656 0x12c1e682d48043 0x2f443d88721076a)) (q (w 0x45c20380210796 0x195c32e86110272 0x165c5b78543015e 0x8603e861b0996) (w 0x2be423847d1b79 0x1dd43648a690309 0x45e1fc81f7156a 0x45c42f8a6110b1))) (q (q (w 0x45e08284eb07f2 0x20e209ccda31139 0x125419040af815e 0x2234431889b030b) (w 0x421409c80af022e 0x69e3028106822f 0x1d345bc8e4b1b39 0x13ac1fc85dd0ef6)) (q (w 0x77e0c48139015e 0x22ca16acc8f0711 0x259c41b43298f12 0x21aa197cff5107a) (w 0x10cc2914375875e 0x360a1bfc5fd0c22 0x9348428f8318be 0x1b643a68f9d0482)))) (q (q (q (w 0x3c743cc879d0e52 0xaa44a985f3075f 0x195c199865b07fe 0x274a1bfc65106fe) (w 0x36621e6ce6d06e6 0x19441e6837f02b2 0x3c621bfc1490bfa 0x413c46d43e7a1f2)) (q (w 0x494049900107ce 0x16bc13482010346 0x36646358d911c5a 0x43d408584330876) (w 0x152c71983d702b2 0xf40a486010bfa 0xdfc32b83330cb6 0x29444f440938bf2))) (q (q (w 0x3d4c31182230f36 0x38b42d783251cea 0x17cc36b83330caa 0x127432781628217) (w 0x102420385fd0876 0x24b42198a6a82c7 0xaa4085854312a6 0x102420383ff0bfa)) (q (w 0x58c04986570cb6 0x24e2fc837f186e 0x367c04981651949 0xdfc61b81631b22) (w 0x24e0a486010bf2 0x30fc0598d1b0891 0x42e2038601011e 0x58e30a825b0891))))) (q (q (q (q (w 0x1ab479f8ed31f51 0x41b40d1ca530f32 0x42140d1425ba10a 0x624749825b111a) (w 0x9e462b41a3a0de 0x22dc42e88a908ba 0x68c44c884510e6 0xfb40b18261012a)) (q (w 0x18040ab810b0b82 0x195c19986550292 0x17e432d80930312 0x1174040819a8217) (w 0x21cc45b85f31152 0x367a0b1c899108a 0x58c0d185c10b86 0x9a4309829120de))) (q (q (w 0x99c12f8ca5012a 0x195c2d783330216 0x18042fc85fd0caa 0x3be2085c0930cb6) (w 0x42c24e849b087a 0x1a22085c409080e 0x68e0a485f91b82 0xa2a12dcceb1081)) (q (w 0xc966d4825b1ac6 0x21144398321116d 0x14d42bf8f6e86ff 0xc9444e88b31f9a) (w 0xccc0d1837f1d26 0x12441ff86570c9e 0x196c0498189093a 0x41dc62b43258216)))) (q (q (q (w 0x22344288839113a 0x9e40cd862c87cf 0x36a412d80810516 0x6241998e9307ce) (w 0x66e8378611089a 0x66c44c8a9502c5 0x2c145c5812520de 0x16bc01e80590b86)) (q (w 0x184430a86570666 0x1b6450e8f9c8337 0xb1452987990e52 0x20c462b88648877) (w 0x24b41d7443d9092 0x58c21e843b024a 0x41bc0c48333152a 0x24b409286b482c7))) (q (q (w 0x21dc111827b040e 0x223441a8863109a 0xed20b1c33302c6 0x378c1008577009a) (w 0x4d47da811d0352 0x18440cd85cd02c6 0x195c01e844d0c2a 0x383443141358b5e)) (q (w 0x21120b1c88d106a 0x20e441e8837182e 0x21cc7d688b68337 0x88e44c8845110e) (w 0x421412689a702c5 0x1d347ce82410c1a 0x1e643ce87290dca 0x112404a82231e3a)))))) (q (q (q (q (q (w 0x195c1998189026a 0x17f404783250caa 0x52430085f907fe 0x24c32d8409080e) (w 0x40bc74941358216 0x21cc7fa88b6864b 0x131c19283af908a 0x62430687290652)) (q (w 0x211411588a8864b 0xa2c41a44a19132 0x9042508a53111a 0xa2e19987490f32) (w 0xa2c39483251f39 0x126c6f386570666 0x196c1ff810b026a 0x96c422410b8126))) (q (q (w 0x2abc104890b106e 0x1e0c8a44135856e 0x4d465a8e750336 0xca42d886d90666) (w 0x3a4c439419b8e52 0x4024308819a84b7 0x195c01e81350522 0x1ca419485b10db2)) (q (w 0x14bc11488a0826b 0x66e29685351ff6 0xa2e44689691069 0xa2c16e819b0269) (w 0x4d632b83330e52 0x4d47ce860d205d 0xccc19484c704b6 0x4d639481890cae)))) (q (q (q (w 0x66e4228969116d 0x1e7c331867f0381 0xb1450e8a530d2e 0x81c69189130336) (w 0x1b6439483330516 0x6420e0c60d0dca 0x21944398921058e 0x1efc431883110ce)) (q (w 0x9340e088150fda 0x70639483331f3a 0x21cc75b8a2518fd 0x90619988670482) (w 0xce465d8f131079 0x421420a84110102 0x1e7c33f913f04b7 0x3cc120819b1e3a))) (q (q (w 0x70417982d700da 0x194416e8729026a 0x62432b848b0666 0x1e6478e84a080db) (w 0xccc03681358e92 0x196c049810b0cae 0x101c0a485f907fe 0x117c0b1406d9986)) (q (w 0x24e44688351116 0x22e445886051d89 0x20fc0d388468217 0x9f442441c19062) (w 0x9e4426432590c6 0x20c2192c32504f6 0xc96192883521fe 0xbb228bd0a5108d))))) (w 0x2352176c6010bfa 0x32ec41e45a79e3e 0x173684289690822 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,27447574532),(1,77076621919279674402685102),(2,75264377086174523431493801),(3,12987642852653688094752),(5,9187446933141247565976),(7,38552277399016250396054620101862998126),(8,139101912670389),(9,61146678563859034025930160958427234313),(13,13423149193),(14,98966248267922),(15,1026919682631049378),(16,76473745627645823600361624),(17,13020446866),(22,1914089222240280624),(23,873798943896756375),(24,1067482319874220235),(25,873797844385079445),(27,464162430310304853234579246152192750878760),(29,11275534473),(30,13423018121),(31,75566534736074293841854626),(34,1261091464453488645),(35,224855228514308),(39,13691617436),(40,35186586877958),(41,76473118411324069504188572),(42,9408911461312080830569),(43,77078245430942384246014124),(47,2576116106523981880721115489288196),(48,136901614280841),(53,68915708522567426532245652),(54,77078208447371249028858008),(55,2765606863578567952976865716068954398189215895),(56,14027440332),(57,950360688592978072),(58,106664641708181),(60,5172596346039567391845507430629555),(62,1139547610292084905),(65,37783285717944756597170228),(66,151738241974293),(67,1603406818918072325),(70,76774685436600122687553558),(71,1035941177416278210),(72,98966516703378),(73,76169706198141216529842232),(76,152835740336151),(77,152837887819799),(78,188421),(79,152837888065559),(80,139653278367839),(81,616564265785084223924054024328),(86,102767180980248888899969106),(87,1143997875148627992),(90,139651399278664),(91,963857191877664914),(92,963870386419851410),(96,1148524020133961878),(97,210015244263479),(100,10330559522983360274454),(104,70126220964840976305021097),(105,574473397238305076012289163428),(108,12987408599500219678804),(109,14020669548871533035612),(116,4827785482279489260633876944142482),(118,8560329705974935371934),(122,1144042958414012440),(131,92367500525621),(132,75264450855133672457781449),(133,1144040761270272084),(135,105563922088092),(136,105564995944616),(137,105563922071704),(139,190086924690258817955526634936567918231656304825040978),(141,619045283687622302266452934804),(144,631421359792798656455024992428),(151,1315079681447624741),(152,1315106069726691365),(153,1315106070263562277),(154,126946509119374703629369436),(155,4612172458870365110346),(156,9371846814935123427400),(161,810742502202319010),(162,1026913085091496093),(163,1026919682362613922),(164,14430134434),(167,1044962122310475815),(168,459389154841640964),(169,3514697),(170,4706083587042561680726951894204552),(176,1148518522038804630),(177,76169410996177444190814264),(180,819750800968704165),(181,1035923583082487970),(182,1035927981128999074),(183,1035927981531660455),(184,1535774207076999193),(186,115759333264081156944863273),(188,1531272257656758277),(190,89464347867014655371427876),(194,495234048839380984782727323673),(195,563009333358116938),(196,8486403099397064949862),(197,6896635829505803285660771889619026),(198,56494725339962520670703347772027879428),(199,37782916774056632907350036),(200,6896328775943756378828550348783620),(201,70126220964836027831566500),(202,75264118597542821405933727),(203,1715940183411171348),(204,563009332955488276),(205,102767992510871948719964213),(206,338959789730653725859252977242252063735954),(207,12987651852156428550228),(209,8781708643209840279710),(211,92367500402741),(215,459414445756645382),(218,15533194455638904389652),(223,20770505944285039661141363574922330116),(224,9371981916326069469208),(227,115461787854220088893685854),(228,125355802558629),(230,9224444022773874507949),(232,105565801291950),(233,616564265785084217325641867400),(234,626473226302449032197855346844),(235,115159555831772164546535449),(237,11363577185613537116185),(239,42207735519531204902191191540561150044),(240,42208120932364765800479966652049039412),(243,1044962122311000235),(244,56826890376897711427547095607728537606),(252,69827377815653),(253,4686036005156035461175),(255,963883583378350274),(256,105564995961004),(257,1035945575865442498),(269,846815671782057824739752845364),(270,1121523864993988761),(273,9298023804345708118140),(274,1121522214787023001),(276,8560320684480083075235),(277,1585317651268771865),(278,122609909481623),(285,828762948695810071),(286,106394843936837215688663065),(287,1071985919501590726),(288,9298059838640285220916),(289,38387453542904983800258601),(290,2695465),(291,210015244443703),(292,869299193969549462),(294,864790094702649399),(298,1396185707164516374),(300,4612100385330790998041),(301,3791467005666426608616388520502998098342723637),(319,623979814437963765043664945212),(320,8523224525002509672598),(321,70126147015729596652134536),(325,102765778901565510716489781),(327,9408879935012157595801),(330,1661879945720954960),(331,7527140876319328665753),(333,70126147164347284642406553),(336,75566534713553545113993383),(341,1441187618980438041),(342,70619943362146549295817617253090271302),(343,26575241222),(344,1603338648861581317),(352,1747605571017768964),(353,172880225806040496199299194936402215223300),(357,112163139592373),(362,1144013272673738845),(363,138551351550132),(364,6896474882491059329170697871720485),(374,1121523314969731241),(375,7896107240104320008276),(379,139650863194294),(380,9372085537052864880766),(382,8560262138230789955653),(384,3481929),(385,616564567426117209834797605013),(386,64986552030362042941857945),(388,3137877),(391,96718677547956825762471968),(396,3547445),(397,1126026914798387363),(398,75263823593758878449705113),(399,616563962151496614033208148104),(400,495234047621895875917896917017),(401,5152296600438813762275221149810773),(402,864790095777169465),(404,1531352528247259242),(405,116012168577221),(406,631416825582965710564839727254),(407,881516075078474100315121164341),(409,2064477),(416,463922444840394825),(417,1459221259950293061),(418,1459221260487196741),(419,15301640285),(423,1535778055367696409),(424,5152261938117713384284970134708279),(425,1720444884563583063),(426,131404995747998),(429,127244054655354699497513001),(430,179227241021511),(431,6653437518339196800118881259954201),(432,569517102982186681409940922432),(442,13135108711159484473396),(443,1121522215726686392),(444,1148547113099608242),(446,6896266883173733652932181782749188),(447,5111662454171015952928722188468306),(448,1040457420152053829),(452,17046683741),(454,4340812017366551575537931973566517),(457,9372067496263928496152),(459,9187541524128665903300),(460,5152207463314343043877434244653138),(462,75264155603631956639121576),(463,69218530291297490912559260),(465,70126220825224439517225110),(471,1531362423851909244),(472,463918595274252313),(475,616559126448195638618487988360),(481,841898362468581613757310509126),(482,1585318751787130949),(483,5152348603289970945714263476838569),(484,534855083523314641897801269384),(485,13624737989),(486,77077802691061419875950755),(487,75566645434563580237725866),(488,17046683731),(489,1896155096401559625),(491,1121523314097201315),(493,1747456585581592580),(495,188022327271449),(497,9187519006129790722184),(499,4056957344717743253893179763261524),(506,7464199113295060425930236290449412),(509,5152261935699493197516793648496726),(510,1144053410284159040),(517,14363025571),(519,44533173764100),(521,25502392380),(527,102762089260012943998222359),(528,208915598770241),(529,1657454962382864432),(534,12618536781614682906631),(539,1004422027338637506),(541,3691844252222539999807949502849060),(542,33234351144345350304748274019744546868),(556,41875347351332479701162450521068027969),(565,69521647243914795977244757),(570,12544240882069075992596),(579,566250629934633497835182782543433817964548),(580,102763306749625409194270793),(581,2064605),(583,139654017663206),(591,17047478486),(592,106394770185926005780086876),(593,1126025815286784163),(595,2535573579909603890387642411778080),(596,8438017250203577189429330403844146),(600,2695489),(619,7748506307153129291924),(620,1058470717673357460),(626,1603340847951945733),(627,70428378623756191166537896),(628,8486470648993630453907),(629,139653681111143),(638,76473118411310324803608740),(640,13577290083641479266352),(650,13208440772759499882534),(651,9372081023009688846360),(652,75264118804727096902328489),(654,871564194927023959197761413172),(656,7140024729032849414150507119255604),(665,345768926677929678605798059615356917366872),(668,1022569604983119101293452664854),(675,31059307373868760849282497622936356599826016182324),(684,9150634509236559995043),(691,9298194966421657608264),(692,569521334222262612380302934101),(694,480520577399116956525842649723072437461074),(697,1071986469458493610),(698,1135033556780425301),(704,423329044983642429470858341473548727533572),(707,7220847336252419068362902609199110),(711,76775976992457145233875097),(714,107599010100150317097787465),(719,139104127639708),(721,9335097462319832539309),(722,8539208911343203529246405464596549),(723,14094447505876917936252),(724,9371909829040854966345),(726,41376886852913438849285380995168805014),(732,4649079464414406639622),(735,500950148459608887295319423394952459395097),(739,9408884439713913954479),(740,968378385838825619),(741,1603350193733672996),(742,841868142865158848004783489077),(743,1144045712696787135),(744,628948804038870900102707617918),(749,76170222652925487799255105),(759,4612140932573193478217),(761,76170739251838142358159484),(762,1945619916787433522),(789,4612172455021604470804),(792,2398328961401501253652),(794,628938224572556903032837283881),(795,76473081517812830998700185),(803,4685936921015491215398),(804,314472437348890322047164989490),(815,139651869835455),(817,3800475159739217780742),(818,345768926677932154485323097426212397162548),(819,11363487112521276825641),(821,911200642787702649615985221673),(822,3383679),(823,106388866723357681900519430),(824,210015244697665),(825,22971951954095916298928132),(826,563005485335879753),(827,8560320698774204211364),(828,71939646596776409353797790),(829,9334921797192333541524),(830,20771581030851994999189903328359710770),(831,3547457),(832,229256563826753),(833,4612181473217049231402),(834,1747438439814529028),(835,1769956437951381508),(837,1909591119768469554),(838,5111731775790901457245139251322962),(839,1860051523867394098),(840,26105479174),(841,1121523865061073065),(842,1603418372179566597),(843,1896080320886358066),(844,693273021061307823869334331412),(845,69289741691827889289512570728919769170),(846,2285845),(847,1044962122512498852),(849,3252503),(850,1044962122511458341),(851,3350807),(854,3449113),(857,3547417),(858,227806659927695040259314450457),(859,6896269359053812223693831361060868),(861,3252517),(862,3023205),(863,828761849185206333),(864,824258248953872534),(865,3948067147619131342889),(868,3449129),(869,3481897),(871,3547433),(872,4685954936513512489010),(873,1121500773102297254),(875,125357748715625),(876,3449141),(877,1540300897388240918),(879,7121298996998348021926),(880,1585336893997391897),(882,3449143),(885,3547447),(886,70126220762173494508462216),(887,3416405),(888,3416379),(889,1148549307357716630),(890,8356568183963395862095072749207556),(895,492786358643666598805405686761074374787076),(896,3383643),(898,30226244885681620356562948),(900,3187015),(901,33249445000048514886443049),(902,39216931961727912351790934821314158645),(903,943348092852287876447051620393),(906,127243279833567804797796360),(907,13134568225872584024105),(908,3911052058432744062980),(910,93091678890326284491366425),(911,477423346976423942),(915,1720444884026638401),(916,3449173),(918,3947941025936226435076),(920,3383639),(922,3449175),(924,3514711),(925,314465182982266348834113527833),(926,3416411),(927,1878065922376876082),(929,3416427),(934,3514721),(935,14020345250115876651062),(938,7017978670445036369236735538806788),(939,3449189),(940,572004985794387993),(942,272378244514564312920536571945),(943,3948058142070351929369),(944,3449191),(945,3481959),(946,37782326334113491792052260),(947,267426484283635825972804657220),(948,578518576063269344388405465291939526287368),(949,3481963),(950,9224412494277209637026),(951,8744675526429528965284),(955,3023201),(956,1724930340235640864),(959,1927605518277951538),(960,38387748627739974543253526),(961,382841706615578649),(962,1724948483184304198),(963,31133566520768538924982345),(965,4685968450061844799536),(966,32644834475751267180609568),(967,1121522215793655977),(968,13134550211474074542125),(970,3121449),(971,292173496603584993958035849254),(976,3137905),(977,70730646814520908402475068),(983,267426182052153898518723575881),(984,98967523492005),(985,1612347497383649353),(986,563001636374052917),(987,93696104744503220824875030),(988,1441187618913443881),(990,37782326334113491792052244),(995,11806208974138462511129),(998,1121522215793795256),(1001,628942456108199583297639006290),(1003,248),(1004,93700237387198861648117847),(1006,9187550532427432255689),(1008,1387164214929825833),(1009,477423346976653316),(1010,11806208971939237896224),(1011,1121523314298650777),(1018,68915560935102388437794964),(1021,1035920280319205416),(1024,563005482517045289),(1027,9187311813598091051032),(1029,1026926279431847985),(1031,1711493214806974556),(1045,127243796369427315324141590),(1120,8560329699376321839267),(1125,122608902586519),(1136,874017103053775739517132939289),(1138,76473745600622575628943516),(1139,1040457421293019305),(1140,7969961829224420925593),(1141,8560329705973257412771),(1142,89464347903048400192700441),(1143,42207735519528786681490952527978938388),(1144,26306805766),(1145,1073790980),(1146,463921344993206345),(1147,9187519002281500098761),(1148,1711436585125814325),(1149,1711436584656052277),(1150,210015244632119),(1151,75566571647587285735071916),(1152,3383607),(1153,342297762009759748),(1154,26105397252),(1156,623997346445266222128456769692),(1158,26373832708),(1159,1126029114962755762),(1160,28413151353713248679927833),(1161,767558491468922935149192429609),(1162,93696436884977388666372121),(1163,3481957),(1164,841856053016797495743725871155),(1165,4746653364356808875020817831280696),(1166,1126025815018365091),(1167,3137833),(1168,27807987368539297279303705),(1169,3383659),(1170,4746648385695395645709978817871932),(1171,1040435979809480854),(1172,1630363545429123114),(1173,1612358492500041766),(1174,8560320698774137094308),(1175,2711877),(1176,948297735802635907881561923609),(1177,15906513102),(1178,107598235323386772274618404),(1179,3383655),(1180,563000534714720292),(1181,9187518998432269516950),(1182,1121496924677259414),(1183,51509978373943148145705045120749010950),(1184,2695449),(1185,3137879),(1186,1121523315238051993),(1187,186922882998277),(1188,15975173132598133424148),(1189,2190757759251544668354817846485012),(1190,4612181473216847904810),(1191,3514709),(1192,767599598230850743701644697638),(1193,1121523316177961144),(1194,1121527164602982598),(1195,3416445),(1198,4665518774182414040760486934003794),(1199,208915598639169),(1200,1121500773102297238),(1201,1711436585126035521),(1202,572011034584793138),(1203,1603340297994674249),(1204,12544200348022960726041),(1205,1121515067961417897),(1206,12544200349122673680409),(1207,292182262422707962826025648148),(1208,1441187618577883168),(1209,9335174026812368658632),(1210,38884584360810976459424075809846607897),(1212,3416421),(1213,1585336893997490249),(1214,1540295949653041174),(1215,38387195225430409788145737),(1216,3416373),(1218,113262516822174),(1219,26598581893041405328302085),(1220,3137889),(1221,38387748699813513983033376),(1222,8781695141208057897161),(1223,2924841),(1224,210015244443710),(1225,8781695141208057634985),(1226,108203214755541699464314918),(1227,1711436585058705461),(1228,871574472272491419320879611990),(1229,8486367065098930667583),(1230,4021732515176540848132),(1231,3121493),(1232,12618104419557713788998),(1233,1661898089407823937),(1234,38387748686308213263155268),(1236,1121523865061089461),(1237,4686004479956294836265),(1238,1585336896212107344),(1239,579425459515964287711613468710),(1240,103366367679854926216224793),(1241,1657384043480162352),(1242,841875397453310394282336256085),(1244,1657385143260479561),(1245,1720444882952658999),(1246,1121499673590669476),(1247,93696104744499922289967142),(1248,1139539913710649522),(1250,16913006719),(1251,1121523865061073049),(1252,16912474177),(1253,210015244632151),(1254,210015244607575),(1255,1044962120432017571),(1256,13577366648683770519593),(1257,1071983718196240547),(1258,208915598417973),(1259,25502392428),(1260,1535797299841450078),(1261,12544200349672563974164),(1262,9187302805307043135638),(1263,76169411005193440880984148),(1264,8560226109437798056007),(1265,1720444884563615838),(1266,12544200349672563974212),(1267,41376886890059195519062468845632782488),(1268,13577299093589848498217),(1269,103366625961301253300871193),(1270,89464347867014655371427848),(1271,37782326356634788665139241),(1272,128658297356387),(1273,2810167),(1274,9187325324955051335833),(1275,9408911464061330055370),(1276,4685869358223242829879),(1277,3137895),(1278,3137847),(1279,314472437348728171568046686246),(1280,38386863053415099488682022),(1281,1585318752055648329),(1282,1585318752055631945),(1283,108202919607636519910039593),(1284,93090424309049696622772249),(1285,12986931216839938154521),(1286,12986931216839736827929),(1287,1121523864994128056),(1288,574469468155680921612702646408),(1289,8707908163813707784361),(1290,71335294344899594626162860),(1291,128658162294893),(1292,2892073),(1293,1387141674337476644),(1295,35667259750294326096740402),(1296,9187446923243293974664),(1297,9372081033455318270135),(1298,3121505),(1299,1720444884563509313),(1300,4686036009553142448193),(1301,579425456306221819384417730652),(1302,38388006990268139163058236),(1303,7969898772228406386757),(1304,4685968450061844742199),(1305,3121511),(1306,115759001155155279460483110),(1307,1720444884563583070),(1308,2892119),(1309,208915598639157),(1310,28413003779759010407178265),(1311,1544786355409322016),(1312,232760535926521443376855179289),(1313,208915598762076),(1314,1724930340504141856),(1315,563006582632669225),(1316,38219645765132467596139619426383700023),(1317,1720444884563640385),(1318,1040457421158785193),(1319,1477236208819576902),(1320,3481969),(1321,1711436584052072501),(1322,9187550532427633672358),(1323,9408879931163934122159),(1324,3023169),(1325,9224389965832370176180),(1326,2941271),(1327,76775423657701024126189672),(1329,574473699433001612156710985864),(1330,1126024165750923445),(1331,2617376772),(1332,3449161),(1334,37782658546663396955562025),(1335,37782879880568485488246852),(1336,37782658519639600973627465),(1337,13577290084189959888937),(1338,1711436585059000412),(1339,15975745159028565803092),(1340,1753171),(1342,84),(1344,1531279404817883209),(1345,1531274456747122756),(1346,1396172513696210985),(1347,1053947874310438973),(1348,6789217068525211025554),(1349,1531274456680013892),(1350,1657393389530570825),(1352,869298644213711014),(1353,1543634948),(1354,819747501359243321),(1355,126458199531639),(1356,139652339515511),(1357,14094177263506634489950),(1358,14094177263506634489966),(1359,13577299093589647171625),(1360,8523251547150365376681),(1361,41376907169982945343406780769616166975),(1362,3121521),(1363,4612181473767006535740),(1364,1044962122311262374),(1365,71032730776550515221758147),(1366,8191327264457543295155),(1367,76170960576731628891340884),(1369,1720444883825385566),(1370,1657385140911349801),(1371,1589839395187032129),(1372,963853888778592279),(1373,5172631013196961042336521116885128),(1374,1071984270166769859),(1375,1071984270166999111),(1376,128658162163796),(1377,125351238590548),(1378,93697322468299567371010086),(1380,4686036009554014879836),(1381,1544803397839364149),(1382,232759326963731764562383650841),(1383,3948067147619131367465),(1384,1032474637598514425730978979908),(1385,12618144968447101689926),(1386,38387748600730473420341310),(1387,38387748686306561579532329),(1388,628928549550149895735067811865),(1390,11806208975238779543577),(1391,1004420376862843026),(1392,1040457419346722887),(1393,1031425481885638804),(1394,1126029113553232035),(1397,210015244501047),(1398,13134568228071808999492),(1399,9187550532427633582244),(1400,1630362445917511754),(1401,873797844385112213),(1402,139650863120447),(1403,14094348405793723768926),(1404,1035950524204638402),(1405,911174649406760341098526679064),(1406,14094132211017686171672),(1407,8523427204578330206377),(1408,8781708636060866953378),(1409,9224430507026988785826),(1411,846776246755106963),(1412,6936800029964349186201),(1413,11806479192865420795952),(1414,41875022798114082322805790409522610232),(1415,8560293671679284551816),(1416,564556275180358766082416378007),(1417,17047404639),(1418,106388940528352773294718982),(1419,208915598581813),(1420,14362075220),(1421,117659824545844),(1422,477423346976342020),(1423,2393566995775759166459895710367769),(1424,6936876269129219419158338951774212),(1425,4686004473360634495031),(1426,69520245219352135603650710),(1427,3689691127900639641604),(1428,454917993022414852),(1429,139650057699446),(1430,1144039664039944292),(1431,139652338999380),(1432,562164749229097570219685738810010436157444),(1433,7768455062274475014747260377415684),(1434,1376296),(1435,292184982727135989282577506345),(1436,125358687682655),(1437,193520355442705),(1438,1477290635920343047),(1439,855785096552529943),(1440,1022421581367271574),(1441,1062977070912282820),(1442,13577290084189490126889),(1443,4685765759488022167590),(1444,1396185707231764502),(1445,1121524415688654920),(1446,1715907196317245481),(1447,2231322579063310946033274303692873),(1448,2080894),(1449,4686004455215605293081),(1450,38386604799001366425411609),(1451,1531272257522515988),(1452,572017631721873430),(1453,13422501975),(1454,13020602547),(1455,38387748668288316591480905),(1456,38387748627754820165042241),(1457,454911396825137225),(1458,1121524415688654929),(1459,1387139475112869893),(1460,128656283091025),(1461,1441187618913329177),(1462,2679109),(1463,1139539913912131784),(1464,70126147164355531113824418),(1465,8191327264458147291289),(1466,126450682921004),(1467,25692367202218196175208452),(1468,1585318752055533593),(1469,4685936917167066488905),(1470,1144052859254112340),(1471,22971546112217694292983812),(1472,229256563695669),(1473,4807505549462647410159650086363288),(1474,107598382910851808959569961),(1475,1657385142992019533),(1476,812120101089506725772176728089),(1477,591805464076872770557117186184),(1478,6198790603742216781847),(1479,103367511432038939215175702),(1480,139654889193565),(1482,75264192528649149941842056),(1483,6896514499291329702866778780598325),(1484,25502392421),(1485,1053947874444697664),(1486,1053967665653997668),(1487,1035933475935215680),(1488,475423987409169095482833256488),(1489,2892097),(1490,1062977070912282788),(1491,10920940896786378424337),(1492,111228554912882678810705961),(1493,8523364151435908554902),(1494,292186494105857024639434637348),(1495,579410950118638065931665465409),(1496,139652339056723),(1497,11544125607),(1498,9335110974768318030050),(1499,1062978720246833316),(1500,1044961022798503973),(1501,1144042960293060660),(1502,1035926878865449012),(1503,1712331),(1504,5608206545964795052037),(1505,1715923141249400864),(1506,881489478710298447891770408996),(1507,1044962122512236613),(1508,25502392373),(1509,943345976715540666441251069977),(1510,11806488200064943980569),(1511,9298122889035202625620),(1513,490947885794377732),(1514,1071983720276877513),(1516,1585318751787130912),(1517,12101460469257412616217),(1518,1126029113553248419),(1519,1139547610626900074),(1520,1053947876122378273),(1521,103367511432038939215175750),(1523,911155304711952479933169713156),(1524,70126220798192942389780544),(1525,1441221704109432873),(1526,1572928),(1527,886468435344661454830715985993),(1528,103368729025237493704482901),(1529,1932095923363119136),(1530,309517654213071934027091845152),(1531,900825488791502881),(1532,11806208975237974138905),(1533,9187541525228378931364),(1534,194072191795292),(1535,948297736872682187540847566873),(1536,1042381179858371087883290550297),(1537,2804197860118739599364),(1538,13577285580590332354601),(1539,139654889177183),(1540,12618599850701969088567),(1541,4686004476109279371337),(1542,15385116041060580737074),(1543,12618104419557713788935),(1544,5050896940585660465171495192821845),(1545,89468922835185321613008913),(1546,202317522337809),(1548,1884262),(1549,1490998),(1550,1044961021054591139),(1551,1603340297994412073),(1552,2064508),(1554,125351037075500),(1555,69520614190261856655048758),(1556,586854611610386775795960291481),(1557,194069641224217),(1559,1026938371308290143),(1560,12101964889459450740753),(1561,616566079173813651914056171687),(1562,9187518980837935972488),(1564,1866199586675567109017255218135060),(1565,4612082381927599218708),(1566,130307900350620),(1567,131405465313438),(1568,9298212983020935028805),(1569,70623776737561638649762909401962061849),(1570,4612217497065192308789),(1571,1121514518205628585),(1572,4612172458870365151305),(1573,572013783431176265),(1574,28413151353713249351016473),(1575,572015982387306518),(1576,65289078637662383513960584),(1577,93694961032856553415655449),(1578,93696436785893249061896230),(1579,255043456633595228583803297817),(1580,193520221216841),(1581,8191322758109136674969),(1582,1531274456747122708),(1583,4612082381927599218713),(1584,208915598581837),(1585,563009330807742484),(1586,2892087),(1587,106692057264824239180267542),(1588,4612068860133399478297),(1589,1121523315305283753),(1590,1139547608412659838),(1591,1720444884563615806),(1592,7969682573058819293217),(1593,96718677547956825762471984),(1594,619041354937053067384743846050),(1595,1445724206037213237),(1596,1657385142924681264),(1598,1531292598688981012),(1599,208915598581820),(1600,2576158206762293841521080401207321),(1601,12617996332616766644249),(1602,3121473),(1603,176480005750844),(1604,37782990633098766778277929),(1605,1076486766054400162),(1606,69520023853916902279889046),(1607,1144013272673935463),(1608,105565935509676),(1609,1711436583582310453),(1610,102767992880216597127168068),(1611,1589839394113069109),(1612,12544348966809523101721),(1613,6490571639102009610058804305641476),(1614,1540300897455366166),(1615,11806713380046446755896),(1616,42374213549945236149938798869202911394),(1617,2693512887679949283334),(1618,9408807852129016660127),(1619,30528181035036517274271748),(1620,14020088505352482988085),(1621,12987079835627641561168),(1622,27808540869951695819825177),(1623,1148547113099509926),(1624,574474002033395887142451085474),(1625,11678343333),(1626,1121522215793647785),(1627,13826089157),(1628,1747451636102004805),(1629,900803495136370712),(1630,76170813002786740494467124),(1631,6288116494233228545185136960225321),(1632,1053968768722395188),(1634,1585336893661945933),(1635,93696104744503220824875046),(1636,4685803663293585918154418714558610),(1637,871567822737500471213221642265),(1639,1062975419295498403),(1640,537330661960730806152038891668),(1641,8781690636507240841374),(1642,1121523315305259177),(1643,1044961019980849315),(1644,107212853936277),(1645,616549454598763710637639794791),(1646,1630363545429123146),(1647,574473699433001613256558190728),(1648,14094366420192233250922),(1649,4612140935871996657705),(1650,102768066180737060792057876),(1651,495454789661532233),(1652,202868284809308),(1653,563008784206307401),(1654,208915598770261),(1655,208915598762069),(1656,14056711752231344865312),(1657,210015244697710),(1658,210015244607591),(1659,13134644789265474297892),(1660,569521333927353424920846172242),(1661,6789217068525211025559),(1662,126039077015523860566171733),(1663,7768737351596159853078724267909202),(1664,10920801290145732263961),(1665,8523265061247782371497),(1666,13577366648683770683437),(1667,12544673229832326889492),(1668,109411845445267746617811037),(1669,126457461932231),(1670,4685927905018734190647),(1671,139650191228991),(1672,10201227288),(1673,1032497610030232486351093956709),(1674,38388006945220047791628358),(1675,4612172458870365159456),(1676,3726665681390839078937),(1678,616564265785084220624243851426),(1679,4612172442925030367280),(1680,5152348604197809184221282709348488),(1681,11437801045707048001543),(1682,6789217068525412442264),(1683,1035945576201044167),(1684,855785096552456355),(1685,13208400238713586335751),(1686,154489907060791),(1687,1144013272673935415),(1688,93696437024588977114882086),(1689,208915598770229),(1690,6678523088336269287572),(1691,1441220604597821481),(1692,11363577188362450542617),(1693,11274969128),(1694,69520023853918551547347096),(1695,968374537346662553),(1696,15301640275),(1697,116012302827723),(1698,11363757335096324431908),(1699,1031425481885638808),(1700,1531292598621872196),(1701,13422452808),(1702,1121522214787014809),(1704,2793753),(1705,105565330767935),(1706,1042381179858353073484579602436),(1707,15435874387),(1708,574474002033287802400930152614),(1709,9187518998431061680297),(1710,75263565235754107149688968),(1711,1638472),(1712,1720501515855061054),(1713,28413151344704400828833817),(1714,841868747033046883917617741909),(1715,102767181034307480946974822),(1716,1441220604597821465),(1717,96721149938648736873816116),(1718,37783285781001199164211250),(1719,12080275508),(1720,193519885656144),(1721,12215287859),(1722,8781695141208057634991),(1723,186922882998292),(1724,1715922041469313092),(1725,106388940528352771952394244),(1726,856686547188105200011514839044),(1727,8539765988591790237092289893277721),(1728,38386083223296327902744487073223475351),(1729,93095700690414153785081880),(1730,187475122028636),(1731,13691871431),(1732,968380583385489559),(1733,88255385108873683681992741),(1734,1071983720276762790),(1735,1053941277240696884),(1737,963877533245440151),(1738,5050891988523308798280730473201816),(1740,9187550532427431878822),(1741,1144031965982154816),(1743,13825851550),(1744,103371644043204978560106578),(1746,70126220838741285646262440),(1747,4612181473767006634064),(1748,75263011833430244648984648),(1749,9335124487216131555484),(1750,70126147164348934245490857),(1751,1067454278904684692),(1752,107602921363891129823174720),(1753,93696104897622309620465686),(1754,70126147164348934111248553),(1755,6896635829203682457171213223985177),(1756,188023401275465),(1757,3689686624301012271108),(1761,2576158206762330919660661235965993),(1762,14094456492184780521536),(1763,1441187619047546905),(1764,619045284056678809521241235619),(1765,75264192564682345410011319),(1766,160950945671164982053787009060),(1767,1071985918092066983),(1769,76774021236715481591087144),(1770,3136198723250170396697),(1771,9408807858725817925782),(1773,1148549312122437783),(1774,9408961000904961990831),(1776,1612347497383387177),(1778,127008827957394),(1779,1148547112495603902),(1780,70124781916130796891324552),(1781,562985691710423065),(1782,571995401465880107155968999574),(1783,1040432131384615062),(1784,8523364145386782736542),(1785,819738698890780713),(1786,1040435979809628329),(1787,1076489519061254295),(1789,999917328065290387),(1790,1558357077809397842),(1792,1040457421292904614),(1793,8781690634858913095846),(1797,1040449724778561682),(1799,8523301092793580413097),(1801,13577290085840770834473),(1803,8449433044007928406163),(1806,4058765636905929711657),(1807,107598788757237480561221673),(1808,13020618931),(1809,1148540514955804839),(1810,15384998937023700680772),(1812,8560316182530193145992),(1813,1071983720276615337),(1814,1148547113099706558),(1820,1022418282630906004),(1821,1144051206966288510),(1822,38388006990268140102582334),(1823,8449478083853298245780),(1824,75264081852675110420553876),(1825,1053967670552928328),(1826,1711473419906547776),(1827,126458199982199),(1828,14362542169),(1829,12986922203042607013913),(1831,139653413519479),(1832,12544930002084048117828),(1833,139652339056729),(1834,76775276011683138864390238),(1835,1126026914529951907),(1836,1035945570563047519),(1839,454915245585637449),(1840,454915245115777049),(1841,128658296299604),(1843,911156513748385002812845637636),(1844,65288783471741156182868104),(1846,1148531167496429731),(1847,126456052047991),(1848,628949106528620766933215076510),(1850,138554170441837),(1852,138552827158614),(1853,139653413257335),(1855,138552223989949),(1857,96722478149251443165265980),(1858,9372081025208712495230),(1859,810731500172943415),(1860,6247546716617266756074955438727218),(1862,828762948898160788),(1863,113812339941558),(1864,1144052859253260407),(1866,1144042956669296749),(1867,6789226077373867524248),(1868,1135043461244567752),(1869,1445711010085642281),(1870,9372081023006467752060),(1871,9372080995517871390838),(1873,9372081025208846712958),(1874,208922913775676),(1875,75566571647587285332476066),(1877,8560293671678881874056),(1878,76170813002786739688800316),(1880,14094348417884660416598),(1882,9187347846801680384148),(1883,105565196886077),(1884,76170813002786739688800309),(1885,481941790480850985),(1886,8449527626197978390676),(1887,824258248953856148),(1888,616563055457095872614973587604),(1889,1711496513341857884),(1890,1144013272673861716),(1891,828761849185181853),(1892,1724930340504117321),(1893,628931575037827164803481436242),(1894,75566534713557944435646623),(1895,1400655222401212441),(1896,309517654766546326476800041001),(1898,1053942376752324662),(1900,128658296529007),(1901,9187518998980884521125),(1902,1053947874444656703),(1903,1135007170179334207),(1904,16644243545),(1906,14094366432287532245098),(1908,76170222661932687054307393),(1911,9372081023009689092150),(1912,139654017630367),(1914,14094348400292474568798),(1915,9187325326054764462228),(1917,106663500767381),(1918,767592345487634866357978972216),(1919,1387207645035118597),(1921,11806780990671746138172),(1922,6937163505070396479972924734455863),(1923,6937153601550082178916327031980087),(1924,846777347407683748),(1925,1035933475935141951),(1926,3023177),(1927,8633886966796497371242),(1928,13577366648683972329520),(1931,14094348405790032707678),(1932,1711496514147164252),(1933,927842140230459543),(1934,1711473423597674588),(1936,1720444883556876350),(1937,14362935385),(1938,1035933479626129471),(1939,76776087740475581834526846),(1940,69519950053424309927403570),(1941,197370726670428),(1942,102767992790125915969388636),(1943,8523251547150365376687),(1944,5152351081589192621469306923368650),(1945,628944268832846218586112188498),(1946,8633941017688607113279),(1947,14094366441079263117406),(1948,115461049714214774791553118),(1952,1148531167496429742),(1953,572015983326830665),(1954,14094366441085101662302),(1955,102765410092817814326493238),(1956,562996687028002841),(1958,9187347846801680384164),(1959,66498004475292510978244756),(1960,767592344971126032294111789128),(1963,76775423657688928290668670),(1964,4624919286004549640364786031722578),(1965,819747498071064615),(1966,13422461009),(1967,762629099354133433325755711513),(1968,125909316329618),(1969,8449631224934608453815),(1970,9187532492732100952104),(1971,115460902140262185115238494),(1973,71637525831346041698820274),(1974,873798943896707223),(1975,563010433809449033),(1976,1441187619047669777),(1977,1711506412302499942),(1978,99139812883294132015538193),(1979,115459500133639150486929460),(1980,193520221224977),(1981,99139296374458968636465169),(1982,9187528014422650830901),(1983,117659958665270),(1984,9372081023009689354326),(1985,8412526037911848255544),(1986,1711496516563632253),(1987,846820508518507127098233831512),(1988,138554169442397),(1989,99140403674553777119756305),(1990,75566645439072129210941631),(1991,767577836680365726217831694392),(1992,14094456511970688139351),(1995,1711493215612280924),(1996,7969853728537095381128),(1998,102765410092817812111900726),(2000,1035945569489346646),(2002,1053925882802479137),(2003,767593555003750291345859592298),(2008,1144042963648503892),(2009,5071218966085360156933259036893352),(2010,106663836426386),(2011,140202699579566),(2012,1144039663100477509),(2013,564559297605601783394453438615),(2014,1144052852139614311),(2015,8412526037911982751844),(2016,77077802691065819533222057),(2017,111527244178577625526616072),(2018,2393579379407761440904856046477362),(2019,1724948480633774105),(2020,69520318988296986347487317),(2021,9371972915724689801316),(2022,128650310377556),(2023,15975745151330104803388),(2025,2048684320914489877800726166896681),(2026,64684615709838469648531521),(2027,5111543591372332512756638648115253),(2028,631421359792812173850775642274),(2029,1121515067961319577),(2031,1121522214786900121),(2032,864791194214326296),(2033,1062976521022021828),(2034,1121522214786998425),(2035,4685864843628096430105),(2036,5608382203394773229621),(2037,9224435015574619766949),(2040,1409417222),(2041,3023145),(2042,186922681409561),(2043,170160791662710666608345223474274369585156),(2044,77077581330124838779936937),(2046,9371999958216396570750),(2050,11437945201585510613076),(2051,475423381359686180939787550770),(2053,1139539913912131748),(2054,1441187618913452049),(2055,6937213013000561428338879849226322),(2056,102768066577086815899713589),(2057,572005537026654230),(2058,14056842373115092148249),(2059,1715923141249376329),(2060,9261310487121687404713),(2061,413510360870016807735688355890),(2062,108205945224981113943679040),(2063,1589840493289316374),(2065,574473698252265855907775398024),(2066,574473699912481836888856273032),(2067,9187541524128665608361),(2068,136902687924377),(2069,37782916783063831625080885),(2070,272379453477128789761997537312),(2073,7464199112387333043551136674529284),(2074,76171514145678780992651318),(2076,114857324944355597084008501),(2077,38388006990255494175137845),(2079,75264118804719400387395608),(2080,1121522215659429977),(2081,9187509997278986649769),(2082,63640522709741996829671390722728304722),(2083,138554371817629),(2084,1121522214787096729),(2085,15532572889063621042201),(2086,292183471348514063905391525913),(2088,75263565298804501731590297),(2090,1896084169512755236),(2092,810740296265965623),(2093,13577299093039891357737),(2094,911193388347269187059439149121),(2095,579416391760845112723389587550),(2096,579425460032473121775883632678),(2097,579425458704307548468393017382),(2098,7932955736241769693337),(2099,911194599560746277256253186113),(2101,111229809381597867122942016),(2103,126457260343401),(2104,1121515067961434281),(2105,767580859511702828277870084118),(2106,75264118804708954893262984),(2107,864791194214498361),(2108,1121523864993865881),(2109,1121514518205505689),(2110,1121523864993964185),(2111,93700163600222567883661412),(2112,68915487089551256534630484),(2114,13423018073),(2115,693273021504043199034315448328),(2116,93701049043938105942311015),(2117,117659958689843),(2119,41875306707263044884159240678641746012),(2122,128649974612012),(2125,9372081023009689075764),(2126,1121522215793533081),(2127,4612100385330925314068),(2128,8560320698774338437276),(2129,14094366441079263117374),(2131,574462213641455967616080576648),(2132,314472437090473754536112963622),(2133,125909316788370),(2134,103371053648305536340049984),(2136,13577299093589781389353),(2137,13355938164705535516714),(2140,8634103157175159210048),(2142,128651384184916),(2144,76775423666717570975252678),(2145,1026920782679015475),(2146,841863910886650214578112839705),(2147,75264155603635255375331496),(2149,8560329705973794463902),(2151,1121523314298724505),(2152,138552827412569),(2153,1144042963514286180),(2154,1053952272491208776),(2155,911200644116057382903918460993),(2156,1144039663100477545),(2157,1044962122311393487),(2161,75264192600717190279798952),(2162,1148545463832142019),(2163,14056905430106408230953),(2165,1121523314298626201),(2166,68916151280446844412084308),(2168,9298212983020935741549),(2170,75264192600716638376313001),(2171,574473397570418532980345864354),(2172,7728073482979138322497494090973220),(2173,911193389528122017104993583169),(2174,911193389528122017104993525825),(2177,574474000778877679640929181832),(2178,1126026914529992867),(2179,106393884742188473999147100),(2181,4612172457769041322025),(2183,96721445131591013085282364),(2185,1135033562014990397),(2187,732891939128536614101915607048),(2188,1135035764259651683),(2189,563008784206307402),(2190,89468923177520469366997009),(2191,309517654213071934027091845145),(2193,1607844447579086896),(2194,3691814541660453434537133342203944),(2196,1715940183344062532),(2197,1121525515335098537),(2198,29688424751120),(2200,14499483151245609402372),(2206,1053942375476895807),(2207,11806780997268815904830),(2208,819750801170038951),(2209,96722551936235436464341094),(2211,1661864000788701209),(2213,93694149344590463200706582),(2214,76169042007228585484124225),(2215,59544208783974657811980370),(2216,75566387153116153976996021),(2217,15680673774355847061545),(2228,70126220802706440843501704)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1866953 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x255c0c882c70c4d 0x332c3a487470e52 0x21d4439845d092a 0x218c418886710ca) (w 0xccc40a87ed0f7e 0x40e44cf89688323 0x23b2316c8471136 0x1cba334cab51fe6)) (q (w 0x2ad2344cb571292 0x3d423e8495052a 0xfe43448081105e 0x42f43348850852b) (w 0x61214ac2951072 0xa54446883508fa 0x3fd20c2c325210a 0x22e4423889b02e2))) (q (q (w 0xaa20c2c18502e3 0x10fc2e78617124e 0x149c52a8aa90866 0x3ed40c2852d20de) (w 0x5241ff85fd024a 0x1b409c8409080e 0x77c2bd8116830b 0x14b42a1818905aa)) (q (w 0x17f40108185125a 0x45e036840707fe 0x61623e84950645 0x20e424a8d1910a1) (w 0x1f4c7e58185111a 0x325c06c41df8272 0xccc4468495116e 0xb5680b8a52852b)))) (q (q (q (w 0xdfc16a83211069 0xccc8428295092a 0xa5431688b8852b 0x1f408b42958666) (w 0xffc0368139052a 0x34a416e8f20822f 0x21ec17682910312 0x12f43a2866d0186)) (q (w 0x20e47ae8495020a 0x45c0ef8185111a 0xffc842813902e2 0x212208bc06d0292) (w 0x1f43a4874b1886 0x117423e81850456 0x219443a819107f2 0x45c431883110ce))) (q (q (w 0xeb208bc06d0bfa 0x8a209cc541180a 0x4e442481718aa2 0x448287230d0a) (w 0x294420884790676 0x1d2c43587290e7a 0x2de473087490e8e 0x21d41fc847d092a)) (q (w 0x1efc418886710ca 0x61684288150fda 0x5241eb843318d5 0x11ac2b48a368323) (w 0x19b40c8849508fa 0xa8c0b885cd0e4a 0x11f4203814907fe 0x213c38e8b2a83bf))))) (q (q (q (q (w 0x1d1c5029107106e 0x173439786ef0632 0x2d94092892c8453 0x2cac2f686050d6a) (w 0x9ec3778747096a 0x421441b884f1fea 0x8a623e84950452 0x3fd437787471409)) (q (w 0x1a1214ac49508fa 0x448287230272 0x294420884790676 0x1d1c3a587290e7a) (w 0x20bc50283f90e92 0xa543f488110f76 0x125423e90850452 0x61408b85fd03be))) (q (q (w 0xffc0a4840700da 0x4e632e83328003 0x22c4146816504bd 0x182430282dd10f6) (w 0x1d14336863f0c8a 0x1254842813901b2 0x3df470f885083bf 0x14946cc88af0a5a)) (q (w 0x15bc6e7857b1b92 0x1d5c39e84790752 0x17f406c87490e8e 0x4e424a85f907fe) (w 0x16bc85e85b51162 0x45c300800103be 0x101c0368185210a 0x45a000c3ff0292)))) (q (q (q (w 0x28ec60340d98cba 0x12d4394879901b2 0x1d1c1c488ab07f2 0x6144238ff50dde) (w 0x22e41ff8149080e 0x6842806d0002 0x64206ccb771711 0xd6c3cc41178546)) (q (w 0x4e613b88fb058a 0x61610382e31b99 0x119c20482930791 0x2bbc609893e83bf) (w 0x5dc2d786c90dca 0x190437c81250052 0x5d463981850f2e 0x9b4103841d058a))) (q (q (w 0x5d617181f70c12 0x21d45de82e31b85 0x183427f88631092 0x77c182801a82ef) (w 0x40a486010526 0x1dd45e989b2830b 0x226c46783d303ee 0x22ac3ef880d105a)) (q (w 0xb0a0efc6d710be 0x1fcc3e2881b016a 0x343442742299a1a 0x30c1848a80852b) (w 0x8a614a822910ca 0x22840508ec90185 0x397c43f42298452 0x11f41148879092a)))))) (q (q (q (q (q (w 0x125472f422983be 0x8a4445889108fa 0x1824762422983be 0x77e0ef822910f6) (w 0x21ec55a87a10185 0x8a6446889d10a2 0x19b455a80c31095 0x28143a5874514a2)) (q (w 0x21e214ac49508fa 0x29542d782951a5e 0x8a42a1892d1f6a 0x24b47da8a550b5e) (w 0xab43d442958a86 0x116c1fc8dc50a82 0x8a414a888b109a 0x149c1ab8a550b5e))) (q (q (w 0x2d442a1892d1f6a 0x1fc63841df83be 0x1cac3a58415097e 0x77c73d8b2a8453) (w 0x17f420384090cba 0x3e9a0efc657030a 0xa563728697098e 0x29443728ac50451)) (q (w 0x448c60f42298eea 0xab62a081f70afa 0xb5625e8a3913d5 0x2af2182c6090f01) (w 0x1d7c42f431986e2 0xc8e42388ab119e 0x23721adc29118d5 0x782191c8b90646)))) (q (q (q (w 0x31bc77241e188fa 0x217c5a288aa86ff 0x3d0c45f43c99136 0x32c221fc89f1176) (w 0x73c00f4569841e 0xf400fcc350dda 0xa4480c8c47220a 0x4244c6462d8a96)) (q (w 0x19a6249887c8213 0x20cc430827910ed 0xa4400f424d849a 0x23040aa401f8a96) (w 0x1a26151866082ab 0x11f419f853f0ecd 0x273c0a481088d63 0x1f9a35ac36b21c6))) (q (q (w 0x18747d9471d8526 0x382c22089268e43 0x84c10a80e88883 0x2dcc07f905106aa) (w 0x3a623388e906e6 0x41421aac5c90881 0xd5407f80e90bfe 0x119c5b988e906e6)) (q (w 0xa040a440e98526 0xa4c05580e90c02 0x149c2d7901a81d3 0x3fe2a4836b131a) (w 0xa0600683711a39 0x4241aac0a51bc9 0x2eb2220c5491756 0x2c523afc2070256))))) (q (q (q (q (w 0x1d9e24b86ef0e8e 0x5b2035c2d300d5 0x11fc0fd416d822a 0x1e0641587a683f7) (w 0x6c2748d5d1cd1 0x42a23c4c0ab0526 0x343c43d88b10416 0x181c46147979172)) (q (w 0x19823e9c8e31d3e 0x1a24635482ba19e 0x106c5dc81da8d13 0x391220dc7290db2) (w 0x27f42d348c18842 0x21122d3c8d52112 0x221c461885d0e76 0x34dc42b473b91c6))) (q (q (w 0x2e7c33f85b51102 0x241e3118e3d0f3e 0x1e5a485c5751161 0x242c2408e7b1eb6) (w 0x3c9c73d85a7120e 0x9a414c828915ea 0x82c7de8c808b4f 0x21744228edf110e)) (q (w 0x1e5e73d88e311aa 0x39ec483c4951de9 0xccc31187930cda 0x242c1e88ce49217) (w 0x1e5c31187990e52 0xccc03f8089033a 0x198416582970462 0x185c3b7844d09e6)))) (q (q (q (w 0x132c82185a71ed6 0x166c61e85990af6 0x2fc12840898b2e 0x1b9436482750302) (w 0x6765898e54817f 0x2fc423907d08d2 0x217c0928537029a 0x105403f8ebd046e)) (q (w 0xf4446b88891172 0x113416582991cf6 0x1e4c33689070e52 0x185c19986230f32) (w 0x31f205fc2991cf6 0x421420a45a7a10a 0x253c48583d11172 0x1fc19986230f3a))) (q (q (w 0x153c2778c29046e 0x8142cb857b017e 0xb2c14c8089041a 0x30a43cb40bf8b32) (w 0xb2c14c85970aa2 0xeec59347978b32 0x11e450284b50822 0x301c394873d0e9a)) (q (w 0xccc3d387a50f56 0x1e5c30b844d11fa 0x22dc44385b50806 0x1f6c471880911aa) (w 0x165c26d8299017e 0x165c3308089041a 0x2fe0fb8b528113 0xeee42b883f1126))))))) (q (q (q (q (q (q (w 0x15e23cbc53714e5 0x18740d98d9f0b82 0xbc41508ca0920f 0x1ec0118335120e) (w 0x3dac66b8195191a 0x180c821859b0512 0xa8626580890c3a 0x29442d789b91ea1)) (q (w 0x1e643cd86550dca 0x2e456f862301f6 0x391c199807b1d5a 0x8748378cd1056a) (w 0x27d47b58ec70c2e 0x22c14b829f1fca 0x30f42cc85970af6 0x187430190430b36))) (q (q (w 0x2e615084cb0112 0xf8414bce8f1bcd 0x2be414b407180e2 0x1c41d083310406) (w 0x335c279814908da 0x16643b786170cb6 0xa84044861d0c06 0x132c82180b90076)) (q (w 0x48e09181488407 0x15ac66f8b8302de 0x379c32a86150b86 0xa84044861d0c06) (w 0x132c82180b90076 0x337c24e81a2852f 0x3ab2483c6150c9e 0x2c1c3cc82b50c4a)))) (q (q (q (w 0xd2454180230e52 0x241a485c4f90672 0x180c14b8615161e 0x410c05c803b0c3a) (w 0x80c14c80710996 0xa5e2cc80890542 0x1e647b986232111 0xccc39287291202)) (q (w 0x20e46f5888c920f 0x34dc4174927916e 0x19fc22e8833106a 0xad475686250f3e) (w 0x1064208807f046a 0xce41998907124e 0xec2bd8b83074e 0x13cc69383a09293))) (q (q (w 0x128c5e783331216 0x3a3c4a4844d08c6 0x15ec038829705ba 0xffc61e85990b2e) (w 0xa84044861d0c06 0x132c82180b90076 0xa5e101829904d2 0x3bf43ec83591341)) (q (w 0x1e6437287351ea2 0xccc7248b0d0c46 0x180c1ff81491c8e 0x9a414c8297183a) (w 0x410c2cb857b0406 0xa8426580890c3a 0x184c7b540b98172 0x63c45640b98172))))) (q (q (q (q (w 0x291c447418f9186 0x80e46188bd10a6 0x347a14bc6690926 0x3ba454a82a183ee) (w 0x1fc440c8ff68743 0xe844498899106a 0x20c43b43a19c8e 0x391c5d083a1110e)) (q (w 0x80c43e4083852e 0x105400a80830407 0x39241998bcf120e 0x20e10c8a790cb6) (w 0x21da14bc3e71161 0x2a5441a884d04ea 0x1e6428387148743 0xfe47b780351ada))) (q (q (w 0x100c30688c1210a 0x20d4446884d1116 0xf9e19988931132 0x347c374874d0941) (w 0xccc8428c11150a 0x13ce1d081f70a9e 0x217416f8deb105d 0xf9c8a684f30a0f)) (q (w 0xccc296854f184e 0xb7c6f544f38742 0x422416f8ece8e2b 0x141c15088d5108a) (w 0xd245ca42a18742 0x309c15083e68a0f 0x1c4279850720de 0x15ec01d80830cb6)))) (q (q (q (w 0x83410280890b32 0x2e410782110046 0x3bc61440718b2e 0x22c233821d01d6) (w 0x25f2041c29f187a 0x3843cc80950e6a 0xad40778ead0c4a 0x8461068e470116)) (q (w 0x3d447c5842d090d 0x255c3728a690e6a 0xf9e72386230f32 0x23548448c65000d) (w 0x13ce2498360890f 0x40c0bc848707ce 0x22c245821101e6 0x241c791906f0036))) (q (q (w 0x80c106833313be 0x6c041865b041a 0x15ec038829f1fca 0x2e40448c3d0b2e) (w 0x1704379800e80e3 0xf2c09085af0b86 0x146406f80d709f2 0x279c3c78fdf0aa2)) (q (w 0x1c414e9075027e 0x834044859b0996 0x115c656400f8172 0x21e4445847f00e3) (w 0x116444c4083906e 0x2e62ed888e8113 0x1b947a8845512f9 0x3adc31440df8e6a)))))) (q (q (q (q (q (w 0x22a41d888448243 0x222a108c8d510ba 0x27b222cc9b913d2 0x111a243c7990d92) (w 0x13b4193861704ae 0xbcc0598b2484af 0x13b600e8f4f00b2 0x2dc42a786130f12)) (q (w 0xb5c10a802304ae 0x30f4265860317ba 0x196c2cb848b001e 0x42c441a42578c3a) (w 0x3c0c208845d105e 0x1ca4528867f1ace 0x4843cc879b0f3e 0xadc81645079d6e))) (q (q (w 0x217444c81f70a6e 0xccc283887311aa 0x4144224507864a 0x322441a46299132) (w 0x10640628831105e 0x19fc6b38f030822 0x4843cc879f0e52 0xce428386291d6e)) (q (w 0x350c6e783a70b5e 0x3d3c02d8ca51266 0xccc245857b05ae 0x7401d860107fe) (w 0x6146a6854f0812 0x30f42cc859704ae 0xe92062c65b001e 0x19542bc8fd9177e)))) (q (q (q (w 0x1742e08b030366 0x166c2658b7114c6 0x95e2a7861d001e 0x95c1d2c40b1239) (w 0x20da12bc61d018a 0x19fc781896d18b2 0x1e743cf87290e9a 0x10f465482c50f32)) (q (w 0xec444543a7864a 0xe9e1d38835109a 0x2e412b81890422 0xccc007857b0076) (w 0x31482085970cb6 0x95e279888c8423 0x25f403f809501cd 0x275c3cc8735036a))) (q (q (w 0x2a944d944f38926 0x13ce00d84f28a0f 0x188c42b8b6521cd 0xccc12b84f30c16) (w 0x141a279d06f0c2e 0x223c4eb86f383ee 0x13cc3ecc853113e 0x23d481a44f3a0de)) (q (w 0x235445b88c31183 0x8441498d4d09e6 0x15ec32d80c52082 0x31611c85970666) (w 0x84646a88c1116d 0x2a0c19c861116e1 0x1e6439487351b42 0x29e4226849313ae))))) (q (q (q (q (w 0x84623683330422 0x41bc10887d91185 0x15ec26583a50cb6 0x8e430e800f0b2e) (w 0xb5c2764211818a 0x119c32d861509d2 0x122c0078c3d0422 0x3232108c0c50b2e)) (q (w 0x854301807b0c2a 0xe945b883490046 0x314108854f08c6 0x31630e800f0996) (w 0x241c0b182a11f39 0x3c2bd83250666 0x11a422680c50b2e 0x58e32d846314f2))) (q (q (w 0x26cc1c3801307cd 0x3e2c21283f90786 0x29443a68f511406 0x1e743728a6901be) (w 0x391c09087990f36 0x80c12b8eb902f2 0x196c4838cbd13be 0x4e837844d0666)) (q (w 0x235446188f51151 0x165c2bd801281bf 0x4e0b180c5001e 0xc9404982a1184d) (w 0x58c00984670cb6 0x3142cb800f0af6 0x1e64654821a8027 0xd8439287290e62)))) (q (q (q (w 0xccc17780df1506 0x35e465440939e46 0x235443688b11126 0x212c5a2887882c7) (w 0x223c89489d68407 0x14dc42942119132 0x95c44742a1917a 0xccc049816284af)) (q (w 0x13cc05c40939e46 0x22da05ccf231186 0x3c8c19984f301be 0x2241d3818882c7) (w 0xccc30980b902c6 0x2bea044c54f1e46 0x32a4634879b14a2 0x267c14540b9887a))) (q (q (w 0x2e4431816393ae 0xa5c1928da907f2 0x211205cc1890666 0x2174454889918ae) (w 0x180c10290850172 0xccc03683250312 0x12fc183893e80db 0x18347bc83f91366)) (q (w 0x213c3338e668173 0x416477f80b910ca 0x29443a68b3d0406 0x1e7436c86e514d2) (w 0x2e64eb87990f36 0x140439481f30319 0xfe43cc8d6d0452 0x275c136814d0c1a)))))))) (q (q (q (q (q (q (q (w 0x1f0c42688771116 0x218c44687f11032 0x63605d801b0172 0x2d946548aa521f5) (w 0x8a62a7886d1126 0x6362a7852d031a 0x7dc53984b31935 0x183477f8ba91a46)) (q (w 0x294433f820320b2 0x1e6c3cf86d90dca 0x2232101c9d70f32 0x80c05c42978806) (w 0xccc05d8403116e 0x100414b8d111a76 0x63422d910e8173 0x2e4044806d083a))) (q (q (w 0x1b6433f8f5f0452 0x3adc09087990f3e 0xccc65e89df1d72 0x196c2a7852d1ae6) (w 0x1874007857b0996 0x1b600980c50b2e 0x367c62d86010245 0x3ca044c5c10ad6)) (q (w 0x22432a82f501ee 0x22630e816f1f6e 0xfdc25581bd1af9 0x542ad8aa70bbe) (w 0x3adc3b2857b18c6 0x49c20740b99ae6 0x176418a87f1109a 0x124407181030976)))) (q (q (q (w 0x85c32a838f014a 0x180c0d881e500f2 0x1641da81a30af2 0x18742cc84cb00ba) (w 0x1d34631807f002a 0x116c88783490f3a 0x15ec090879f0cfe 0x224a091c5af1d6e)) (q (w 0x5be44088570f72 0x12e420681230171 0x29424880e30206 0x1e410b8655071e) (w 0x15e430181b103ca 0x1642e183b50346 0x16641a4808900ba 0xb5c245861d187a))) (q (q (w 0x1e6c5288c6300fe 0x1e743a687930e02 0x13e419c8a8b1dfa 0x132c6b98765024a) (w 0x1e6437289df120e 0x15ec199812104d2 0x165c65e8eb91d6e 0x196c00786170552)) (q (w 0x1e6062801300da 0x13e4496832b14b5 0x26fc28190068113 0x34ec425884d0c1a) (w 0x5bc04480790a6e 0x1e7c09286e50cfe 0x3adc09087650f32 0x9a432d8cbd1d72))))) (q (q (q (q (w 0x4c6b9806d0c2e 0x132c30e8333018a 0x3c2cc85970af6 0x1b66b98f288027) (w 0x4c73d800f1655 0xddc6c2901080f3 0x75a044cd4d051a 0x22444d8623058a)) (q (w 0x211c47188b90902 0x2962cb857b1a9a 0x6142488b73108d 0x1d342d48a051fea) (w 0x188c3cc879d0e52 0x1204455887511ae 0x119c0ce40b991c6 0x1ca463e8081108e))) (q (q (w 0x2e422686230f32 0x21d405288b90902 0x4c007857b11c6 0x142052c0790b2e) (w 0x10b47588bc32076 0x11342338e4f1626 0x1e4c33687990e6a 0x410403f8c7c8173)) (q (w 0x19840868a2101d6 0x1ca419982930172 0x25ec41b40b98f32 0x1e743a680b9018b) (w 0x169a05cc3330c46 0x1ca405c80bb0102 0x15ec19986230f32 0x1e42cb8013187a)))) (q (q (q (w 0x3c085801b014a 0x3c08540b98026 0x1ca405640e38026 0x69c6ab8ced0f32) (w 0x15ec05c8d4d01c6 0x1e60528079001e 0x18143c9866d19e5 0x21b45de886719da)) (q (w 0x294007857b00f2 0x165c009800f1d3a 0x1e629a8bee8027 0x316425e847f0c51) (w 0x22aa052c49307f2 0x12d41fc88a3146e 0x1e4c3ce866d0e9a 0x2c4c727847f13ae))) (q (q (w 0x2045de81fa8173 0x3142018c7d1e8e 0x3fd442340e3a10a 0x42140cf80e310ea) (w 0x1d3433082a306ee 0x188c3cc879d0e52 0x38e199855120f2 0x20e44468f5d223d)) (q (w 0x275c53b879e81d7 0x165c00780e30cb6 0x4c2a890790af6 0x10442598500821b) (w 0x198c19c87e503ea 0x81c0928d6d09f2 0x3444419843b0c1a 0x294433f8c990fd2)))))) (q (q (q (q (q (w 0x1e643cd879f0e52 0xa5c0b1412193ae 0x1e643948d648247 0x5cc09189d70242) (w 0x35aa090c24d0aa2 0x43409089d7190a 0x15ec26580e30cb6 0x4c2a89079001e)) (q (w 0x71a071c5970666 0x326a086ce91180e 0x9e425f83f71806 0x43432d88990c52) (w 0x1bbc336867f0e8e 0x11747fa87250e5e 0x20a443988b7108a 0x58e19987db1012))) (q (q (w 0x9e441b85351edd 0x6a42d781250eca 0xbcc24e82010caa 0x747a7812300b2) (w 0x18743018205042a 0x62416b82411d6e 0xf4148848b0cc2 0xccc83c8163030a)) (q (w 0x1660628846803b 0x21d443285471815 0x16420180ad1fea 0x1d3400e865b033e) (w 0x188c3cc879d0e52 0x32d4148844d08c6 0x41e4199816301c6 0x166c2cb857b0996)))) (q (q (q (w 0x4c2a8800f187a 0x1ca460090c4803b 0x2c4c72787991786 0x3cb418481c6818b) (w 0x28dc45840e39c9e 0x1e4c33680c51172 0x29e405d80e30c46 0x3165898e4f0666)) (q (w 0x20ec423866d06a5 0x188c1128793107e 0x211205cce4f0172 0x2e445b80df044a) (w 0xccc30b844d018a 0x2e62a882a30cb6 0x1f143f9902b164d 0x95c791809310ca))) (q (q (w 0x48429040938666 0x28140498fdf215a 0x1e6439a833309b6 0x1c8a049c79d0e9a) (w 0x30041d680990d4e 0x1cd44cc813712fa 0x1e743a683c50972 0x2663cc87290822)) (q (w 0x2194213837d1889 0x281404c8d4d113e 0x1d3439a84db096a 0x105400a82390f3a) (w 0x29e43cc87292082 0x24e05c83330126 0x1ca4056860b1331 0x2663ce874d0f32))))) (q (q (q (q (w 0x281444f860b1145 0x391c82080991a9a 0x2663ce874d14f2 0x21cc06f8fdf0335) (w 0x1e6439480990126 0x24e05c833314f2 0x230c44c8fdf1fad 0x24c311887301be)) (q (w 0x230a049c0b90666 0x124c41d40998926 0x31653c8b1b12d2 0x14d42448c031365) (w 0x22f440f87f9113e 0x3c8c20a80150926 0x29440628fdf04ae 0x188c3cc879b0e52))) (q (q (w 0xccc53c80930132 0x282c41c40938172 0xbbc3a68fdf1c92 0x22b431184930f3a) (w 0x24c45b88b1111a 0x156c00e80b90666 0x15ec2cb800f0026 0x204434401d8996)) (q (w 0x26e2049c83b0332 0x7b40d140b98f42 0x612062c65f05f6 0x253c7fa40df8f9a) (w 0xadc10482210dba 0x216a071c2790102 0x237c6948c3b04f6 0x38c44b865905d6)))) (q (q (q (w 0x22d44388ee10102 0x2ac6a380df1086 0x61206fc4350292 0x1194421412186ee) (w 0x225c1b384490f06 0x58e2ac892c8247 0x48445a88710246 0x17f407882330247)) (q (w 0xb7420484071f6a 0x388c1308e6d05d6 0x37c131814902c2 0x8bc09141898c02) (w 0x101c7da85fd0312 0x388c73682eb05ba 0x1024131814902c2 0x48e30080df04c2))) (q (q (w 0x21c444b80e31085 0x119400d40e3916a 0x43c07180e101ca 0xbac0ab81210122) (w 0x98409182f30812 0x52430080df04c6 0xd9c23284488123 0x6c6ae816281c7)) (q (w 0x388c048807301c6 0x55c7da82eb1cda 0x37c131826102c2 0x18042048149080e) (w 0x156466b40918bfa 0x5ac70b802281bf 0x38c6f6846701be 0x375c4c28e23088a))))))) (q (q (q (q (q (q (w 0x2ac69f82f305e2 0x37e106809120ca 0x22d446f819718fd 0x11bc30890a6821f) (w 0x37b4646813f045e 0x83404880c1088a 0xf402e805b1a8e 0xaec08740c181be)) (q (w 0x23b2087c89711be 0x229c46f8c7f0f2a 0x22d442d88971086 0x43c03f8231056a) (w 0x11344aa852d00de 0x110c30c8ddb21ca 0x4fc1b68a6502d6 0x33ec01190ab024a))) (q (q (w 0x83404880c10162 0x17402d80df1a8e 0x2a2409f816a80df 0xd9c7b18dfb1992) (w 0x24402d805d00de 0x16e06f8d47041a 0x56c67d800304c1 0x37b2001c20d027e)) (q (w 0x33ec69e826105e6 0xbcc4c2406f841a 0x237c88d88d88183 0xcdc1d488b511a6) (w 0x8c1bb83630692 0x367c52b80df1a8e 0x3d84532861d0c32 0x98405980910b92)))) (q (q (q (w 0x43e02d80c1041a 0x2264090c27d18ad 0x2174454865b0666 0x48e46f88d5108a) (w 0x213c0abc27d02f9 0x29443a6906b0456 0x1e643cd879d0d92 0x41bc74c865b1e32)) (q (w 0x2104675883682c3 0x310c44941639072 0x196c3cc879b07f2 0x215c45188d31486) (w 0x11fc30e816111a2 0x24453286190246 0x58c41f416181be 0x186406f812302c2))) (q (q (w 0x3d840488a650c3a 0x421410682610b92 0x367c52b810f01be 0x49406082610166) (w 0x24402d800300de 0xe0a580df041a 0x17247b0864b14c9 0x127424d898504c2)) (q (w 0xe10680910006 0x16e4588fcd155d 0x45c1468aff0c59 0x2da037c0e91ab6) (w 0x1ec01140098012 0x1de03b802280f7 0x3882011c0b10045 0x16ec4fb40919c1e))))) (q (q (q (q (w 0x2de1068b088163 0x1e42060c44f1a29 0x8248a540df8a5e 0x45e3068912821f) (w 0xd4a006c00d02e1 0x2d747dd41238c0a 0x58e3048b2282c3 0x25420b5c5371da1)) (q (w 0x9ac31841718472 0x62613b89ee82fb 0x3bd20c6c60913fd 0x115c52041979cde) (w 0x68e22b82d4833b 0x1ada0d3c44f15a9 0xbfc74441b182f2 0x75e12690f8838f))) (q (q (w 0xfea0f2c55b1249 0x182407f41ed8c76 0x7d6074878881ff 0x423a0c7ca79031d) (w 0x391c4ba42018c42 0x8563068d548407 0x22c206cc45f01b1 0x231c45188d50cea)) (q (w 0x15fc2d98f6e842f 0x3f607e8df68453 0x3bea12bc3d90b55 0xba16ac4d309aa) (w 0x26a450842eb82ca 0x25ac01d854906d6 0x1c3c47c42f588c6 0x12543028f16860f)))) (q (q (q (w 0xb8c0a6818c8613 0x13da1a9c277040e 0x4fc2bd84cb0aa2 0x3c743118f191f2e) (w 0x12045e58b9886c3 0x1694208437d8926 0x14bc09187a70e52 0xe3e24a847d0806)) (q (w 0xe962498a3f1b71 0xe921d3ca250455 0x8ec28a43c388fe 0x1e9c39a8761085e) (w 0xd4a11dc60b1566 0x4940ed43538b6a 0x12fc48c8c6683b7 0x39c08180ef012a))) (q (q (w 0x39e14f8e4118a2 0x39a077c47d11e9 0x312a073c41500fe 0x119c0fa43e788a2) (w 0x45c2f88a0683eb 0x291418443fb8a6e 0x35440654309892a 0x1a946804407882e)) (q (w 0xd426486cb0ed2 0x300c5f3440984fa 0x29ca206c53b07f2 0x3ec00444258a82) (w 0x59412f893d085f 0x1c221ac289041a 0xf045764071880a 0x23c416385b90d0e)))))) (q (q (q (q (q (w 0xf06189831505c6 0x10ee11584090e95 0x33f221ec45b0bdd 0xa8c01d44658992) (w 0x31aa237c37707c6 0x284401d849b8546 0x2bfa24ec46306d6 0x356c31644ab8522)) (q (w 0x13a62a48a228967 0x3232276ccfd0e8d 0xba46cf44f39622 0x161461242e785ce) (w 0x23ac0a445018b12 0xd5407645038bfa 0x140c22384430152 0x3b628184468153))) (q (q (w 0x109a1aac9fd048d 0x1456202847f1596 0x8c12e84d30a55 0x181c569425d93a6) (w 0x151e1378c5e8a43 0x21922acccf10c4d 0x2284427888b060e 0x212c18388068b0b)) (q (w 0xc1e05d82a7053e 0x200c41287d511e5 0x61c2af8d6c8b13 0x41a0c3c47f080a) (w 0x157e31d88631b36 0x3efa2d3c54b1325 0x387a2dcc63b165a 0x1e6442987570a7a)))) (q (q (q (w 0x162c0838d330c0e 0x21a43038b2a8b87 0x18ec3e985b90b86 0x170e6538cf68b73) (w 0x172684586c310f9 0x21642efc27b18bd 0x17be459884110de 0x219444e8c5f106d)) (q (w 0x214462f882e8be3 0x9d4430462d9092 0x2c7a318cdf31062 0x83c18d46598c1e) (w 0x1dc0a28cd8841f 0x1de30187f500e6 0x19620a2cb4d132d 0x15fc0b5431b880a))) (q (q (w 0x218482c817682d7 0x1e620bbc86310da 0x321469b43d387a6 0x216413883fa8cc7) (w 0x1b943b0889511a2 0x428c71e87a70afe 0x3cac80e43fb9db2 0xfec4cd82e31e6a)) (q (w 0x3b546748e1287f7 0x21dc42588811106 0x5ac59a43fb87f6 0x22fc6a681f482d7) (w 0x199e306860b1106 0x26cc2c885932129 0x216429b81f7114a 0x5ae0b585888d0f))))) (q (q (q (q (w 0x212431d853702ed 0xfe40d1417790da 0x1a9e1068ef68b13 0x1ade44c847f0269) (w 0x3c62361c5431575 0x1adc2b486c306f2 0x255c3a580a5111e 0xe1c389830114d2)) (q (w 0xdec00d895506ae 0x118442680350176 0x11fc1fc85430992 0x15fc6d343799132) (w 0xde42d785bb112a 0x226433083f908fe 0x17f42204379912e 0x24aa220c549131a))) (q (q (w 0x2fd235bc12313f6 0x11841fc81050afe 0x20fc43688d11146 0x21bc64b822a8d87) (w 0x12ca36ec841114a 0xad435344b38956 0xd0c49783ac8e1f 0x125423c8b79078a)) (q (w 0x1b845ed885e875b 0x1bbc180874700b2 0x1c8e20184110e56 0x21440cf854111c1) (w 0x67e39188391eba 0x189c3118c611339 0x227420887290f32 0x1fcc3e2881b1a96)))) (q (q (q (w 0x2e641d64723833e 0xeb63a087991486 0x16cc4f185e91661 0xea41ee857b163a) (w 0x1e4c336870108f2 0x1a9c15a82cb18fe 0x3fd463e886500fe 0x1fcc19c83ad0e52)) (q (w 0xfdc1f9881b0f8a 0x12e4082888b096a 0xf7603f870e875b 0x3fd463e862710ca) (w 0x1d243a3872912ae 0x227441b8723075a 0x122c05a88ab1a96 0x205438c43ad8c42))) (q (q (w 0x3fd463e807f0d4e 0x1c6440e87048e33 0x1c1615a801908f2 0x16d4381870906bd) (w 0x100c31f8541068a 0x164438285eb1a76 0x188c5218b99038a 0x255c39e866d0c4e)) (q (w 0x1d1c3a2872914d2 0xfe424a89ad0e92 0x290c0e28704868b 0x255c39e86270c46) (w 0x2de43a487470e52 0x184416690a086bf 0x3404011889b066e 0x8cc0a481250896))))))))) (q (q (q (q (q (q (q (q (w 0xa246a386a71ec6 0x21d403f8357041a 0x29a47fa8c7d070e 0x119c22687290d92) (w 0x150401a88b907f2 0x132c1cb42cd90be 0x1e64311857b1d2a 0xcfc1af8491059a)) (q (w 0x22e47dc83d10676 0x67c19c841d068a 0x118c233847f075a 0x150c0e042cd889a) (w 0xad42bd84f50d4e 0x189c31184cb00fe 0x1ca44ab884118fa 0x15043a487470452))) (q (q (w 0x20e44178a05107a 0xb3442384951976 0x11341d6819f0672 0x67e23f846708c6) (w 0x3b0a0e0c5431685 0x189c78c82b51d6a 0x150460280d88453 0x20b43ef880d10be)) (q (w 0x1e6453488dd1172 0x3a54311879b14a2 0x11fc23188ab07f2 0x34e2166c467108e) (w 0x411c66c42bf857e 0x284c18f8e3f16ba 0xafc43a8db5027e 0x1d3411e82cd0546)))) (q (q (q (w 0x13243cc879d0db2 0x3a8c44486230a86 0x211c4558e951d0a 0x119c01e86211172) (w 0xa0211ec47f08c6 0x3ef446a42818a86 0x23542d888da857f 0x1f447338892859b)) (q (w 0x4a432d88570ffe 0x1e6c3ab8a5119ee 0x231c42b8b990f32 0x155429685b111ae) (w 0x39d42a482cd1db2 0x196c7d3431f8a9e 0x1e6437288830c1a 0x15542a788c91732))) (q (q (w 0x22fa19bc54911a2 0x2104459862b0606 0x216444a81f70f8e 0x1fc4de82b50aaa) (w 0xcdc32d82891d1a 0x138438b812510de 0x1e643cf87570cfe 0x232446888591732)) (q (w 0x1554296831f11ba 0x152416689f11db2 0x2292181c54f1cea 0x85a18fc8a30b62) (w 0x19d47e6421793e2 0xb3410b85b11192 0x85e18189f1063e 0x2dd219bc65b09d5))))) (q (q (q (q (w 0x29bc528833b180a 0x22c44eb845b0f36 0xd1623f857f1aae 0xcdc468885716ca) (w 0xc0c18f82cd0a5a 0x235a19bc2170aa2 0x1184090435f89d6 0x1e6c5288686872f)) (q (w 0x267475243ad94a6 0x29443cc879718c2 0x534073872b0e52 0x3574233888304e2) (w 0x100c22d80ef117e 0xeb443788b30cce 0x225423f83971082 0x200c3ea882510b2))) (q (q (w 0x39e1fc801b0b62 0x39c468834510ad 0x85c2a8833707f2 0xc0c29682cd063e) (w 0x26cc3f98e6681cf 0x228467b812903ee 0x1d5c52880871366 0x7dc4eb87990f36)) (q (w 0x1314358888c810f 0x21e04388911116 0x446445486b1116d 0x21e73a8087119a) (w 0x2154262867510a1 0x21c10bc85d109e 0x1e643ab85c2810f 0x13146718a75067a)))) (q (q (q (w 0x152c2968086866f 0xcf607385430606 0x16141a2c5071485 0x22a41568872875b) (w 0x7dc1d684eb919a 0x218c2628a6c875b 0xeb444888991116 0x141e23f8898875b)) (q (w 0xeb4283847f09d5 0x2e6210bc217075b 0x229442c88950de6 0x14b419e88db1192) (w 0x150c73a854b0606 0x259c45c433d81ce 0x150c1818e8489d7 0x6ba2c2c5b301ce))) (q (q (w 0xe1c59e8c591ef2 0x1e643ce8a690e9a 0xd41fc847f1486 0xcf432d8584835f) (w 0x1ca454088b2867b 0x229423f86230f32 0xc0c19e88db1192 0x39e07385431cea)) (q (w 0x152c42f86b11171 0x13142be85491156 0x23741af854321a6 0x231c2d888c88607) (w 0x3f3407788be867b 0x195c07345858b62 0x27cc62943038606 0x170e418886107be)))))) (q (q (q (q (q (w 0x224a315cfcd1161 0x39a333c8950b62 0x116c5b040e78cba 0x2e6c24a8b6908fa) (w 0x15242d988a501ce 0xc0c85e83031db2 0x3a473080f481cf 0x16cc45f88a51106)) (q (w 0x1524304863d0c0e 0x18ec76c854321a6 0xc0c85e80e70606 0x1bbc16c84e281cf) (w 0x371c42c42d992f2 0x3ce476e8ee51ab6 0x1d445dd866d0cfe 0x117425c8d630e8a))) (q (q (w 0x3d47d2849508fa 0x2e6c2d98ed90c76 0xc0e85e84030cba 0x11046708ec921a9) (w 0x19742d985af01d2 0x3b64181847d092a 0x1c7c23c44e3a17a 0x27e439e874d078a)) (q (w 0x338444187a50f56 0x125420188251006 0x148231ec44f08fa 0x2e7439a895506ae) (w 0x2da462c8b630e92 0x113c31e871d21aa 0xc0c23e84e3117e 0x16cc76c85af217a)))) (q (q (q (w 0x2724181c65d1736 0x7cc2c989b289c7 0x1e6467641f38a82 0x32ac25c85d31802) (w 0x310231ec4970c0e 0x1a6c64a8ced0982 0x1d243a3872912ae 0x3e2430384010c7a)) (q (w 0x236c23188bf217a 0x185c22685b30606 0x39c2718b9b0532 0x255c3ea82c08d0f) (w 0xc0c46d86910e8e 0x26b42d988251006 0x185c226868716d2 0xc0c46d80e70532))) (q (q (w 0x3d42718b9b0b66 0x45487b42c18c76 0x13242378aef14aa 0x138c5cd8199142e) (w 0x18f445f83190102 0x11741608bbb1f12 0x236c31d80f5217a 0x39c2d785b30606)) (q (w 0x164484a46879db2 0x9bc3de81990592 0x1a1c0378883040e 0x1174040863d117e) (w 0x2e6c76c90bd1f12 0xb045dd80f509c6 0x16cc18188db0c76 0x1d24394832881eb))))) (q (q (q (q (w 0x3d62d982c101ea 0x2e74160c4650e8d 0x3e241fc843d1956 0x39c226846921aa) (w 0x16cc18188db1db2 0x22fc635846581ea 0x3d415385b31db2 0x3d407382a7043a)) (q (w 0x254c21e90d289c7 0x5d45cd82a51f12 0x11045dd888321aa 0x16bc83e846701d2) (w 0x236c76c863b01ce 0x216407a80bb0606 0x2eea0bac5b309c6 0xc0e31d80e7138e))) (q (q (w 0x119418182191e1d 0x5d445f860701ea 0x3d685e85b309c6 0x19c20bac07f0331) (w 0x438c4c643039f8e 0x195424884ba88cb 0xc3c18a82dd0bb2 0xc3e2d782c5020a)) (q (w 0x1e743cf874d0cfe 0x21bc44a8a5304f2 0xc3e13c830e89c7 0x118c18f906f035d) (w 0x215c0738617089a 0x442c44046878b62 0x15fc2d8847f0512 0x964660469b8cce)))) (q (q (q (w 0x11fc41f86870d36 0x9662d888570cce 0xa4c1348d1f1101 0x215c0fb8259043a) (w 0x199c2d8857f01ce 0x41c47928dea84b3 0x3304361827908c6 0x41e441f866708fe)) (q (w 0xe9c18f468781ce 0x1a1c14e8c4713ae 0x39c12c9079107e 0x199c2bf85b108fe) (w 0x353487e831e84b3 0xcf4528867f02de 0x294c09c879b0f3e 0x15fc333847f058a))) (q (q (w 0x280a0b7c85711a2 0x124c3ce831f0e9a 0x185c45e89d708d2 0x39c660829f20fa) (w 0xe9e468857f08fe 0x11fc62c821d1f41 0xc7a343c0e711a2 0xa9c3a686872052)) (q (w 0xe9c529816f0f3a 0x12e20b7c66708fe 0x22f422b8493156e 0x5bc41f8259020a) (w 0x199c23f88d10afe 0x255c5438ea482df 0xd7c32d85b10e8e 0x196c1af425981ea))))))) (q (q (q (q (q (q (w 0x311c42c43a781ea 0x35a43e388bf1eca 0x12e433f85d90926 0x3a9422e879f097e) (w 0x22945f08a870c56 0x9641d386670456 0x9662d8884108fe 0xe9e2c284691149)) (q (w 0x10f4233909d0679 0xe9c4d4433d8b0a 0x1e8c0b58cc120fa 0x2a1c33380e704b2) (w 0xcf418f416b8b62 0x18ac23f816b2052 0x3d41af865b04b2 0xd7c32d816e82d7))) (q (q (w 0xb320b5c16b01ea 0x3d41af816b0cae 0x5be07a8bde82d7 0x8ac4648bd51149) (w 0x5bc46d847f1732 0x1bdc37e89570e9a 0x210444a816b0b5e 0x5bc89e8bf882df)) (q (w 0xa2414e885903ee 0x26320b7c841112a 0x11fc36e84e30bee 0x96642088950b5e) (w 0x5bc12c865711b5 0x3d446e816b01ce 0x11fc89e818882df 0x2164437865711b6)))) (q (q (q (w 0x5bc07482a7053e 0x5ac07a88dd112a 0x1e6c2a0802c82df 0x212c3a7887903ee) (w 0x29645d4402d85be 0x15fc0fb8145061a 0x9a475b802d166a 0x16bc0b5844101d2)) (q (w 0x5bc2bf829f054e 0x13246198524805b 0x217415688cd028b 0x39c01688a910e6) (w 0x1104153829f02de 0xeb2016c5af02d6 0x21342bf8541028a 0x39c01688991116))) (q (q (w 0x1104153829f02de 0x233a016c5af02d6 0x22ac42f82ad028a 0xb432b88751136) (w 0x3d422082a7053e 0x5bc0b580e70b5e 0x96612289ec805b 0x150401a83f9070e)) (q (w 0x22ac1ab814b08c2 0x2f544aa885f0a4a 0x252a156c07d0992 0x118445c83d10102) (w 0x15f426288ab21b2 0xc7e6368464859b 0x211c15682cd21a5 0x5bc13488751136))))) (q (q (q (q (w 0x3d40b5802d063e 0xcf632b85af01ce 0x226c42382ad0645 0xc7c19e829d0cae) (w 0x5ac07a80e70b5e 0xcda156c02d04d2 0x1f7c40690d30902 0x150445c88e3105a)) (q (w 0xab471d885f1156 0x108218fc0f502de 0x117c18f84090f36 0x238c74a889b1156) (w 0x211c71d885f1172 0x3d40b582ad005a 0x16bc71d846501ce 0xc7e07380f502d6))) (q (q (w 0x1d3433f822b221d 0xaec4b1879d0f3e 0x21342a08378866f 0x15fc19b433d9116) (w 0x2174230843a866f 0xcde19e83371152 0x7dc2a085810495 0x20cc4178fe10416)) (q (w 0x20d43dd87e9106e 0x3b3c125435f9022 0x21a125c2df0416 0x5ac17a80878dae) (w 0xa74156802d02de 0x111404a835e86f3 0xa241348615066e 0x14940a58bd5053a)))) (q (q (q (w 0x25548a8864b0992 0x16bc1bc83330632 0xb40b7816b01ce 0xeba1afc31f055a) (w 0x245c4a7879b0c46 0x23da1bcc3330eb6 0x85c1b584631d56 0x16bc01d82a900aa)) (q (w 0x39d40b7816b01ce 0xb4156831f06be 0xaa67e088f6842f 0x3ae84280eb116d) (w 0x1e641d3c6230941 0xeb637787290e8e 0xeb407584030b99 0x85c1548375075f))) (q (q (w 0x5ac2d78e7506f2 0xab4199802d02de 0xd7c0a2835f063e 0xb60b580e70b5e) (w 0x56408a8aef010d 0x17f40a485250fba 0x16bc0b782ad005a 0x185a016c16b01ce)) (q (w 0x21e2fe85230866 0x37c40ae8c5d13bd 0x39d41308101075a 0x40630c864d0666) (w 0x3d445c81e11d09 0x44c080414582d6 0x51426b807f15e6 0x8645ae86031a4a)))))) (q (q (q (q (q (w 0x119c2268525010e 0x10e43ee8319086e 0xb407385af0a46 0xcbc075408782d6) (w 0x9041bc83ad0652 0x512075ce750666 0x237442390d3059a 0x3aa080c46701ea)) (q (w 0x1f7404381010cae 0x21e0b585af08ce 0x111432a80fb2195 0x185a075c52306e6) (w 0x21e073802d010e 0x39c30b84630201 0xccc1d74101805a 0xdd419441139cea))) (q (q (w 0x20f20a2ce7506f2 0xc520aec43d0456 0x9cc0828cf70bae 0x57443c88371142) (w 0x19fc15a8d5b024a 0x8c43fa82330e9a 0x188c03f879d0f3e 0x36c420189b5082a)) (q (w 0x5761d684d50bfe 0x14ec68987470455 0x20e444688af113a 0xccc2ff815d116e) (w 0x229433a88da82bb 0x13040ae88b31192 0xeb40898145089a 0x40432b8e750666)))) (q (q (q (w 0x21c10e861708c6 0x21e073816b005a 0x245c3a6879b074d 0xccc73a80870eb6) (w 0x185c23181010cae 0x21e073802d043a 0x2254452822b1081 0x20bc1fc84248203)) (q (w 0xaec6da8337221e 0x1e6c52884c903ae 0xcf2089c79f0cfe 0xf444588351b6e) (w 0x38ac0e981d6828b 0x2d74001811282bb 0x5142bf815d21ee 0x1e74394874d0202))) (q (q (w 0x2f5401e8f190f32 0x2bbc08a8125043a 0x198419984c90a4a 0x16bc18c802d010e) (w 0x902080c16b01ce 0x1ca442e819b03a6 0x22a420187490876 0x226442288b70942)) (q (w 0x2f5401e83330202 0x1134073821d0b5e 0x5ac016808712a6 0x217c23e843a8203) (w 0x226c45c88ab108e 0x1134080865700fa 0x21c5ea8953043a 0x3d407385af005a))))) (q (q (q (q (w 0x7cc6e9402d82d6 0x29bc24483390d0a 0x294434884031fea 0x290c3cc879b0e52) (w 0x238c5c888471172 0x20343ef882d1156 0x3d4842865b11ba 0x19745ea84db09fe)) (q (w 0x21e2d7816b005a 0x39c04382a50439 0x196c7424087805a 0x197404380f50203) (w 0x311c8714113805a 0x16bc0898145931a 0x20c2089c16b01ce 0x17bc0d7883d1002))) (q (q (w 0x195c2f9862d0be2 0x13fc07a90850646 0xa8c36b829904d2 0x39c146849d010e) (w 0x5ac0168113054a 0x13e408a8b70805b 0x44e2648a12810f 0x33f405d87470cdd)) (q (w 0x2314471846d07f2 0x20344558b911172 0xbfc264865b12a6 0x19740168f2301ea) (w 0x4040b580e70546 0x3a12080c0f50cba 0x57607a865b0cba 0x1d1c1c38ca3097d)))) (q (q (q (w 0x238c67e83570e26 0x197426489551722 0x57445583f90a82 0x203445c885f118a) (w 0xbfc79181010cb6 0x5ac07a80e70b5e 0x15741e44101805a 0x1d2c39e8a5108f2)) (q (w 0x2c4c1c48c590e8e 0x217c2a08a79118a 0x40446e802d1156 0x2a645f1415d81ea) (w 0x1cd44aa8e2b06ae 0x31645b18749119e 0x22e40ae8b130712 0x11541fc816b0b5e))) (q (q (w 0x3d4455802d118a 0x97c0e78c9082bb 0x57c14886ed0bfe 0x275a0b7cc350b4e) (w 0x161c65c419b8afe 0x35c40d7c5d50d22 0x1e741d587570e9a 0x15fc67781370f32)) (q (w 0x213c4548a6f0926 0x1fcc40d889d113e 0x15fc1a24137914a 0x11e42ae8424839f) (w 0x1d1c3a5873d14a2 0x73c461809918b2 0x75e1fc81f70a82 0x21746778a2518b1)))))))) (q (q (q (q (q (w 0xccc0eb885110a6 0x316416088c883af 0x22cc46d88bf14e2 0xccc791813703ae) (w 0x17fc06b89dc826f 0x169c0af816f08da 0x289452141d786b6 0x222c44c84931406)) (q (w 0xccc09b8895111e 0x4040eb8a79026f 0x16bc073816b005a 0x29e20f0c15d0cae) (w 0x115405241f3805a 0x85e3ce874d014b 0x124c23f8a43175d 0x195c0f98083042e))) (q (q (w 0x85e080815d03c2 0x26442286290b11 0x85c156c8a9110e 0x5740f0802d0cae) (w 0x29210bc1f30202 0x85c43b88351856 0x78432b82ad0106 0x7cc080802d02ba)) (q (w 0xd5c4aa88908107 0x1cd44ab842714ea 0x316430787490e8e 0x141c43b849308aa) (w 0x29644a888b1132 0x17f42ff803309ad 0x148c55e811f10d6 0x2541ab852912aa)))) (q (q (q (w 0x10ac21389d51732 0x1d243a3873512ae 0x1154249847f18b2 0x255c76a89d6823f) (w 0x316408f87470c1e 0x7cc052808308fe 0x5740f080e70cae 0x20e2d7816b0202)) (q (w 0x275c3cc87351641 0x3c8c052c4930c1e 0x22943e288790afe 0xb40f084ff0106) (w 0x3162041c1f302d6 0x47e39a87490666 0x85e4668b63116d 0xd5c08fc11f084d))) (q (q (w 0x1154307821712aa 0x22a4443809907f2 0x5740f086570106 0x7cc2d7816b005a) (w 0xce452688ba8107 0x4dc4568a6f14e2 0x230c44f88bf1e46 0x2f1c59c41379cf2)) (q (w 0x22b425a8a6f14e2 0x1d943a681251e46 0xb1413582070f3a 0x39e446188bf13aa) (w 0x85e44f83f9111e 0x21f410b813710d1 0x78432b81f30106 0x39c0b5802d02ba))))) (w 0x29c445d40838202 0x40644f88c3115a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9187446938639141339288),(1,77077470577593456098975911),(2,75264377086174523431493801),(3,12987642852653688094752),(4,963859941059395735),(5,9187446933141247565976),(6,1121522214719791267),(7,9187546031027096690869),(8,139101912670389),(9,9187546031027096690856),(13,13423149193),(14,1121526615115612389),(15,616563963442741677045356707976),(16,76473745627645823600361624),(17,968380584794800279),(22,136904902893679),(23,873798943896756375),(24,1067482319874220235),(25,873797844385079445),(27,464162430310304853234579246152192750878760),(29,11275534473),(30,13423018121),(31,75566534736074293841854626),(34,1261091464453488645),(35,224855228514308),(39,13691617436),(40,35186586877958),(41,76473118411324069504188572),(42,9408911461312080830569),(43,77078245430942384246014124),(44,106394843972880306358886424),(45,76170960747881612763267156),(47,2576116106523981880721115489288196),(48,136901614280841),(53,626466575439337518188859728020),(54,8486322028005897207935),(55,9187518998431732785321),(56,414378998836420633),(57,950360688592978072),(58,106664641708181),(59,5071166969881929764687240672592024),(60,108211478923908318638039113),(61,116011497177239),(62,1139547610292084905),(65,136904902770799),(66,151738241974293),(67,70126147164355531113824423),(68,345768261658211793854780854358972870393909),(70,76774685436600122687553558),(71,1035941177416278210),(72,1040442027123564713),(73,529892744084398623710346133589),(76,138552827412575),(77,152837887819799),(78,188421),(79,152837888065559),(80,139653278367839),(81,616564265785084223924054024328),(82,2535568626335799864121053847937028),(84,70126220906306276246757529),(86,102767180980248888899969106),(87,1143997875148627992),(88,1148547663124029642),(90,139651399278664),(91,846777347407585433),(92,1724939137671037001),(95,572022028224503833),(96,4686036004055114489926),(97,210015244263479),(98,76775460483633527330955422),(100,10330559522983360274454),(104,70126220964840976305021097),(105,574473397238305076012289163428),(108,446467747088419376751492587428562327355396),(109,14020669548871533035612),(111,1603338098971156525),(113,8191322756459869184150),(115,136904903041135),(116,1121523315238166681),(117,42374213557374691287207193833260114130),(118,70126220906306276246757526),(119,56630687998025),(122,136904902172783),(126,1076489519061786775),(127,41376907165037835015958206011352211506),(128,623990696467656926468720214098),(131,92367500525621),(132,75264192600716640524058825),(133,1144040761270272084),(134,1720514712545575036),(135,11437274089915827929110),(136,105564995944616),(137,8707908164913420738729),(139,93695551328666912121307177),(141,619045283687622302266452934804),(143,623957446579894540568676081734),(144,31133234452343167551610905),(145,210015244574807),(151,1315079681447624741),(152,1315106069726691365),(153,1315106070263562277),(154,126946509119374703629369436),(156,563005483121025065),(161,810742502202319010),(162,75264413966151873445044408),(163,1026919682362613922),(164,14430134434),(167,1044962122310475815),(168,459389154841640964),(169,3514697),(170,315820422585928471962648985248386061222024),(171,89464347867006408832876569),(176,68915929883496310778380439),(177,572011035054719031),(180,819750800968704165),(181,136904903016559),(182,1035927981128999077),(183,616566079210716134616211988616),(184,93701122830879208891670566),(186,671105071203418197),(187,69520318997319581516685364),(188,1531272257656758277),(190,292764215905878036),(194,9187446938639141363892),(195,309520677228687332238892392498),(196,4612100385331395076137),(197,6896635829505803285660771889619026),(198,38387453335714659312222246),(199,76170222328624528891756564),(200,9187518998432940753065),(201,70126220964836027831566500),(202,75264118597542821405933727),(203,1720501513707577438),(204,563009332955488276),(205,25502392427),(206,28413151353711600083591193),(207,76775977001476988872228989),(209,28412966863751764668317721),(211,4686004467312716464190),(215,3969702804967120258242678235702048836011819014),(216,841829755743873562462625898567),(218,15533194455638904389652),(223,20770505944285039661141363574922330116),(224,1121526065091354820),(227,762639979170302874848474865714),(228,125355802558629),(230,9224444022773874507949),(231,4612167960768295804976),(232,105565801291950),(233,616564265785084217325641867400),(234,626473226302449032197855346844),(235,5050909320894186673864547805618345),(237,11363937490076535529497),(239,76473745537563934441504936),(242,564538440904766506322016944188),(243,1044962122311000235),(244,56826890376897711427547095607728537606),(246,529896371968909834191821848662),(250,75263565271787852105318553),(252,69827377815653),(253,572025879535648823),(255,963883583378350274),(256,4624840038194887689318279810891868),(257,4746653364356808541742350643904537),(263,1126026914798411939),(264,76170222706935693482426432),(266,8539149487198449816577431746772996),(269,846815671782057824739752845364),(270,1121523864993988761),(273,9298023804345708118140),(274,1121522214787023001),(276,114857140395878658226495580),(277,1585317651268771865),(278,122609909481623),(285,30575956024755574660910441292234416198),(286,628948804223297816139804950653),(287,1071985919501590726),(288,9298059838640285220916),(289,38387453542904983800258601),(290,2695465),(291,210015244443703),(292,869299193969549462),(293,19647110851794501602844694),(294,864791196094103609),(298,1396185707164516374),(299,1135037413930344620),(300,99437985878835346062753800),(301,3791467005666426608616388520502998098342723637),(302,71939609631215274062962839),(319,623979814437963765043664945212),(320,75264155698215245193855144),(321,70126147015729596652134536),(325,102765778901565510716489781),(327,9408879935012157595801),(330,69955369931538905528429991303811055666),(331,12885581888),(333,70126147164347284642406553),(336,1035945573314535510),(340,631424684449505579675942461609),(341,1441187618980438041),(343,26575241222),(344,1603338648861581317),(351,1144052859253260399),(353,172880225806040496199299194936402215223300),(357,112163139592373),(362,127008827957397),(363,138551351550132),(364,567621563980157533320260621684831863586884),(371,113262651236535),(373,8523269560998045147287),(374,1121523314969731241),(375,7896107240104320008276),(378,9187518998432269639832),(379,139650863194294),(380,9372085537052864880766),(382,8560262138230789955653),(384,3481929),(385,572022028224602137),(386,4685896368825018261526),(387,41375974065238602427810568990454456374),(388,69520318749579265713045536),(391,58492522817034449453758996862642593817),(396,1071984270166909123),(397,29621892593281207156228121),(398,75263823593758878449705113),(400,495234047621895875917896917017),(402,864790095777169465),(404,1531352528247259242),(405,116012168577221),(406,631416825582965710564839727254),(409,2064477),(416,463922444840394825),(417,1459221259950293061),(419,15301640285),(423,1535778055367696409),(424,5152261938117713384284970134708279),(425,4685936901221664596009),(426,170982581657655),(429,1121523315305275561),(430,179227241021511),(432,14020646997890933170268),(443,1121522215726686392),(446,37783285749470503878959129),(447,115461049813299464151941182),(448,1040457420152053829),(452,17046683741),(454,4340812017366551575537931973566517),(455,4685936921015088767061),(457,9372067496263928496152),(459,3800443650486422544409),(460,5152207463314343043877434244653138),(462,75264155603631956639121576),(463,69218530291297490912559260),(464,864791195288797241),(465,70126220825224439517225110),(466,3800443658734236409888),(472,463918595274252313),(475,616559126448195638618487988360),(477,69520318934253790819172454),(480,146465975748360768014840725508255612465093399697843995345898487812),(481,4612149937573357756448),(482,1585318751787130949),(483,5152348603289970945714263476838569),(485,13624737989),(486,77077802691061419875950755),(487,75566645434563580237725866),(488,17046683731),(489,1716011111306739785),(491,1121523314097201315),(493,1747456585581592580),(494,1121496924676399125),(495,188022327271449),(497,9187519006129790722184),(499,572013783364051017),(506,7464199113295060425930236290449412),(509,4746653357707716867149705836937308),(510,1144053410284159040),(515,1785062519713513823463338049437704),(516,8620598555554103434512632549548057),(517,14363025571),(518,911154397095219049424268345348),(519,44533173764100),(521,25502392380),(525,573074058151969510975167429217673099288596),(527,102762089260012943998222359),(529,1657454962382864432),(534,12618536781614682906631),(535,963875334557728919),(538,75264155630643657657573528),(541,4706091025559735154246752248602649),(542,563005484933226569),(543,70730573126633698219442261),(544,9187550532426693943449),(556,111228554966926976736886825),(565,69521647243914795977244757),(567,75264155698215245596598424),(570,12544240882069075992596),(579,115154021533825525333934088),(581,2064605),(583,139654017663206),(589,1121523315305357481),(590,616564265785021171879466418328),(591,17047478486),(593,1126025815286784163),(595,2535573579909603890387642411778080),(596,8438017250203577189429330403844146),(597,9187519006129790574761),(600,2695489),(601,75264155635162100826185880),(619,7748506307153129291924),(620,1058470717673357460),(626,1603340847951945733),(627,70428378623756191166537896),(628,76776087826065417513279671),(629,13135225764062966882377),(630,106696263901689793770872917),(633,4665518765115138356766541893353624),(638,76473118411310324803608740),(640,1026889441832951884),(641,8560329699926816112809),(643,138551350763584),(650,309520676601407950743493156917),(651,9372081023009688846360),(652,75264118804727096902328489),(654,871564194927023959197761413172),(656,1540300897455366214),(665,345768926677929678605798059615356917366872),(668,1022569604983119101293452664854),(675,4612082381927532109849),(684,37782326356634788933599264),(687,7896071253643465056320),(691,9298194966421657608264),(692,70126220951342271379693736),(694,480520577399116956525842649723072437461074),(697,1071986469458493610),(698,1135033556780425301),(711,76775976992457145233875097),(714,107599010100150317097787465),(719,139104127639708),(721,9335097462319832539309),(722,8539208911343203529246405464596549),(723,9187550532427431993513),(724,9371909829040854966345),(726,41376886852913438849285380995168805014),(732,9298185951524479631487),(735,500950148459608887295319423394952459395097),(737,450664581569963124040046903346),(739,9408884439713913954479),(740,64684246446167281873076265),(741,1603350193733672996),(743,1144045712696787135),(744,628948804038870900102707617918),(749,76170222652925487799255105),(751,4612082381927397793817),(759,70728802032010650830323800),(762,1945619916787433522),(788,1135012669415194657),(792,819754098428944425),(794,628938224572556903032837283881),(795,76473081517812830998700185),(798,7139722655038393930340332129132569),(803,4685936921015491215398),(804,314472437348890322047164989490),(812,242662544862056434120058617881),(815,139651869835455),(817,1715940181867421737),(818,345768926677932154485323097426212397162548),(820,117659958763574),(821,911200642787702649615985221673),(822,3383679),(824,210015244697665),(825,22971951954095916298928132),(827,8560320698774204211364),(828,71939646596776409353797790),(829,9334921797192333541524),(830,20771581030851994999189903328359710770),(831,3547457),(832,229256563826753),(833,4612181473217049231402),(834,1747438439814529028),(836,9372081033455251161257),(837,1909591119768469554),(838,5111731775790901457245139251322962),(839,1860051523867394098),(840,26105479174),(841,1121523865061073065),(842,1603418372179566597),(843,1896080320886358066),(844,693273021061307823869334331412),(846,2285845),(847,1044962122512498852),(849,3252503),(850,1044962122511458341),(851,1121499673590669460),(854,3449113),(856,3984951637365402181673),(857,3547417),(858,75264192600710592270360744),(859,572013784303591462),(861,3252517),(862,3023205),(863,828761849185206333),(864,824258248953872534),(868,3449129),(869,3481897),(871,3547433),(872,4685954936513512489010),(873,1121500773102297254),(875,125357748715625),(876,3449141),(877,1540300897388240918),(879,7121298996998348021926),(880,1585336893997391897),(882,3449143),(885,3547447),(887,3416405),(888,3416379),(890,8356568183963395862095072749207556),(895,492786358643666598805405686761074374787076),(896,3383643),(901,33249445000048514886443049),(902,39216931961727912351790934821314158645),(903,1121496924677111869),(906,562985691307761689),(907,13134568225872584024105),(910,1121523314298642585),(912,5172631014103618509052995293323432),(915,1720444884026638401),(916,3449173),(918,3947941025936226435076),(920,3383639),(922,3449175),(924,3514711),(925,42208100563284548323368556241298849874),(926,3416411),(927,1878065922376876082),(929,3416427),(934,3514721),(938,7017978670445036369236735538806788),(939,3449189),(940,572004985794387993),(942,272378244514564312920536571945),(943,2393591759715180745846248884838441),(944,3449191),(945,3481959),(947,844313493581999386120316715014),(949,3481963),(950,9224412494277209637026),(951,8744675526429528965284),(955,3023201),(956,1724930340235640864),(959,1927605518277951538),(960,115759001083088338164432918),(961,382841706615578649),(962,1724948483184304198),(963,31133566520768538924982345),(965,4685968450061844799536),(966,32644834475751267180609568),(967,1121522215793655977),(976,3137905),(983,267426182052153898518723575881),(984,98967523492005),(985,1612347497383649353),(986,563001636374052917),(987,93696104744503220824875030),(988,1441187618913443881),(990,37782326334113491792052244),(995,11806208974138462511129),(998,1121522215793795256),(1001,9372081014210374729852),(1003,248),(1006,9187550532427432255689),(1008,1387164214929825833),(1009,477423346976653316),(1011,1121523314298650777),(1018,68915560935102388437794964),(1021,1035920280319205416),(1029,1026926279431847985),(1031,1711493214806974556),(1045,9372081033455251038361),(1125,122608902586519),(1138,76473745600622575628943516),(1139,1040457421293019305),(1140,7969961829224420925593),(1143,42207735519528786681490952527978938388),(1144,26306805766),(1145,1073790980),(1149,1711436584656052277),(1150,210015244632119),(1151,75566571647587285735071916),(1152,3383607),(1153,342297762009759748),(1154,26105397252),(1156,623997346445266222128456769692),(1158,26373832708),(1159,1126029114962755762),(1160,28413151353713248679927833),(1162,93696436884977388666372121),(1163,3481957),(1165,4746653364356808875020817831280696),(1167,3137833),(1168,27807987368539297279303705),(1169,3383659),(1171,9298023787846590513208),(1172,1630363545429123114),(1173,1612358492500041766),(1174,8560320698774137094308),(1176,948297735802635907881561923609),(1177,15906513102),(1178,107598235323386772274618404),(1179,3383655),(1180,563000534714720292),(1181,9187518998432269516950),(1182,1121496924677259414),(1184,2695449),(1185,3137879),(1186,1121523315238051993),(1187,186922882998277),(1190,4612181473216847904810),(1193,1121523316177961144),(1194,1121527164602982598),(1195,3416445),(1198,4665518774182414040760486934003794),(1199,208915598639169),(1200,1121500773102297238),(1202,572011034584793138),(1203,1603340297994674249),(1204,12544200348022960726041),(1205,1121515067961417897),(1207,292182262422707962826025648148),(1208,1441187618577883168),(1209,9335174026812368658632),(1212,3416421),(1213,1585336893997490249),(1214,1540295949653041174),(1215,38387195225430409788145737),(1216,3416373),(1219,26598581893041405328302085),(1220,3137889),(1221,38387748699813513983033376),(1223,2924841),(1224,210015244443710),(1225,8781695141208057634985),(1226,108203214755541699464314918),(1228,871574472272491419320879611990),(1232,12618104419557713788998),(1233,1661898089407823937),(1234,38387748686308213263155268),(1236,1121523865061089461),(1237,4686004479956294836265),(1238,1585336896212107344),(1239,579425459515964287711613468710),(1240,103366367679854926216224793),(1241,1657384043480162352),(1244,1657385143260479561),(1245,1720444882952658999),(1246,1121499673590669476),(1248,1139539913710649522),(1250,16913006719),(1253,210015244632151),(1254,210015244607575),(1255,1044962120432017571),(1256,13577366648683770519593),(1257,1071983718196240547),(1258,208915598417973),(1259,25502392428),(1260,1535797299841450078),(1261,12544200349672563974164),(1263,76169411005193440880984148),(1264,8560226109437798056007),(1266,12544200349672563974212),(1268,13577299093589848498217),(1269,103366625961301253300871193),(1270,89464347867014655371427848),(1272,128658297356387),(1276,4685869358223242829879),(1278,3137847),(1280,38386863053415099488682022),(1281,1585318752055648329),(1282,1585318752055631945),(1283,108202919607636519910039593),(1284,93090424309049696622772249),(1286,12986931216839736827929),(1287,1121523864994128056),(1288,574469468155680921612702646408),(1289,8707908163813707784361),(1290,71335294344899594626162860),(1292,2892073),(1293,1387141674337476644),(1295,35667259750294326096740402),(1296,9187446923243293974664),(1299,1720444884563509313),(1300,4686036009553142448193),(1301,579425456306221819384417730652),(1302,38388006990268139163058236),(1303,7969898772228406386757),(1304,4685968450061844742199),(1305,3121511),(1306,115759001155155279460483110),(1307,1720444884563583070),(1310,28413003779759010407178265),(1313,208915598762076),(1316,38219645765132467596139619426383700023),(1317,1720444884563640385),(1318,1040457421158785193),(1319,1477236208819576902),(1320,3481969),(1321,1711436584052072501),(1324,3023169),(1326,2941271),(1327,76775423657701024126189672),(1331,2617376772),(1332,3449161),(1335,37782879880568485488246852),(1337,13577290084189959888937),(1340,1753171),(1342,84),(1344,1531279404817883209),(1345,1531274456747122756),(1346,1396172513696210985),(1349,1531274456680013892),(1350,1657393389530570825),(1352,869298644213711014),(1353,1543634948),(1355,126458199531639),(1356,139652339515511),(1357,14094177263506634489950),(1358,14094177263506634489966),(1359,13577299093589647171625),(1360,8523251547150365376681),(1361,41376907169982945343406780769616166975),(1362,3121521),(1364,1044962122311262374),(1365,71032730776550515221758147),(1366,8191327264457543295155),(1370,1657385140911349801),(1372,963853888778592279),(1374,1071984270166769859),(1375,1071984270166999111),(1376,128658162163796),(1377,125351238590548),(1380,4686036009554014879836),(1382,232759326963731764562383650841),(1383,3948067147619131367465),(1384,1032474637598514425730978979908),(1387,38387748686306561579532329),(1388,628928549550149895735067811865),(1390,11806208975238779543577),(1392,1040457419346722887),(1393,1031425481885638804),(1394,1126029113553232035),(1397,210015244501047),(1399,9187550532427633582244),(1400,1630362445917511754),(1401,873797844385112213),(1402,139650863120447),(1403,14094348405793723768926),(1406,14094132211017686171672),(1408,8781708636060866953378),(1413,11806479192865420795952),(1416,564556275180358766082416378007),(1417,17047404639),(1418,106388940528352773294718982),(1419,208915598581813),(1420,14362075220),(1421,117659824545844),(1427,3689691127900639641604),(1428,454917993022414852),(1429,139650057699446),(1431,139652338999380),(1432,562164749229097570219685738810010436157444),(1433,7768455062274475014747260377415684),(1435,292184982727135989282577506345),(1436,125358687682655),(1437,193520355442705),(1438,1477290635920343047),(1439,855785096552529943),(1440,1022421581367271574),(1443,4685765759488022167590),(1444,1396185707231764502),(1445,1121524415688654920),(1447,2231322579063310946033274303692873),(1448,2080894),(1449,4686004455215605293081),(1450,38386604799001366425411609),(1451,1531272257522515988),(1452,572017631721873430),(1453,13422501975),(1454,13020602547),(1455,38387748668288316591480905),(1456,38387748627754820165042241),(1457,454911396825137225),(1459,1387139475112869893),(1461,1441187618913329177),(1462,2679109),(1463,1139539913912131784),(1465,8191327264458147291289),(1466,126450682921004),(1469,4685936917167066488905),(1470,1144052859254112340),(1471,22971546112217694292983812),(1472,229256563695669),(1474,107598382910851808959569961),(1475,1657385142992019533),(1477,591805464076872770557117186184),(1478,6198790603742216781847),(1479,103367511432038939215175702),(1480,139654889193565),(1483,6896514499291329702866778780598325),(1484,25502392421),(1489,2892097),(1490,1062977070912282788),(1491,10920940896786378424337),(1495,579410950118638065931665465409),(1496,139652339056723),(1497,11544125607),(1498,9335110974768318030050),(1499,1062978720246833316),(1502,1035926878865449012),(1504,5608206545964795052037),(1506,881489478710298447891770408996),(1508,25502392373),(1510,11806488200064943980569),(1514,1071983720276877513),(1516,1585318751787130912),(1521,103367511432038939215175750),(1524,70126220798192942389780544),(1525,1441221704109432873),(1526,1572928),(1528,103368729025237493704482901),(1529,1932095923363119136),(1531,900825488791502881),(1533,9187541525228378931364),(1534,194072191795292),(1535,948297736872682187540847566873),(1536,1042381179858371087883290550297),(1537,2804197860118739599364),(1540,12618599850701969088567),(1541,4686004476109279371337),(1542,15385116041060580737074),(1543,12618104419557713788935),(1545,89468922835185321613008913),(1546,202317522337809),(1548,1884262),(1549,1490998),(1550,1044961021054591139),(1551,1603340297994412073),(1552,2064508),(1554,125351037075500),(1559,1026938371308290143),(1560,12101964889459450740753),(1564,1866199586675567109017255218135060),(1566,130307900350620),(1567,131405465313438),(1571,1121514518205628585),(1572,4612172458870365151305),(1574,28413151353713249351016473),(1575,572015982387306518),(1578,93696436785893249061896230),(1580,193520221216841),(1584,208915598581837),(1589,1121523315305283753),(1590,1139547608412659838),(1594,619041354937053067384743846050),(1595,1445724206037213237),(1596,1657385142924681264),(1601,12617996332616766644249),(1603,176480005750844),(1605,1076486766054400162),(1606,69520023853916902279889046),(1607,1144013272673935463),(1609,1711436583582310453),(1614,1540300897455366166),(1615,11806713380046446755896),(1621,12987079835627641561168),(1623,1148547113099509926),(1625,11678343333),(1626,1121522215793647785),(1627,13826089157),(1629,900803495136370712),(1631,6288116494233228545185136960225321),(1634,1585336893661945933),(1635,93696104744503220824875046),(1639,1062975419295498403),(1641,8781690636507240841374),(1642,1121523315305259177),(1643,1044961019980849315),(1645,616549454598763710637639794791),(1646,1630363545429123146),(1651,495454789661532233),(1654,208915598770261),(1655,208915598762069),(1657,210015244697710),(1658,210015244607591),(1659,13134644789265474297892),(1660,569521333927353424920846172242),(1662,126039077015523860566171733),(1663,7768737351596159853078724267909202),(1664,10920801290145732263961),(1665,8523265061247782371497),(1666,13577366648683770683437),(1667,12544673229832326889492),(1668,109411845445267746617811037),(1669,126457461932231),(1670,4685927905018734190647),(1672,10201227288),(1675,4612172458870365159456),(1678,616564265785084220624243851426),(1680,5152348604197809184221282709348488),(1681,11437801045707048001543),(1682,6789217068525412442264),(1685,13208400238713586335751),(1686,154489907060791),(1687,1144013272673935415),(1688,93696437024588977114882086),(1690,6678523088336269287572),(1692,11363577188362450542617),(1693,11274969128),(1694,69520023853918551547347096),(1696,15301640275),(1697,116012302827723),(1698,11363757335096324431908),(1699,1031425481885638808),(1700,1531292598621872196),(1701,13422452808),(1702,1121522214787014809),(1705,105565330767935),(1707,15435874387),(1708,574474002033287802400930152614),(1709,9187518998431061680297),(1710,75263565235754107149688968),(1711,1638472),(1712,1720501515855061054),(1713,28413151344704400828833817),(1716,1441220604597821465),(1719,12080275508),(1720,193519885656144),(1721,12215287859),(1722,8781695141208057634991),(1723,186922882998292),(1725,106388940528352771952394244),(1727,8539765988591790237092289893277721),(1728,38386083223296327902744487073223475351),(1729,93095700690414153785081880),(1731,13691871431),(1732,968380583385489559),(1733,88255385108873683681992741),(1734,1071983720276762790),(1735,1053941277240696884),(1737,963877533245440151),(1738,5050891988523308798280730473201816),(1741,1144031965982154816),(1743,13825851550),(1744,103371644043204978560106578),(1746,70126220838741285646262440),(1747,4612181473767006634064),(1749,9335124487216131555484),(1750,70126147164348934245490857),(1751,1067454278904684692),(1753,93696104897622309620465686),(1756,188023401275465),(1757,3689686624301012271108),(1763,1441187619047546905),(1765,75264192564682345410011319),(1770,3136198723250170396697),(1773,1148549312122437783),(1774,9408961000904961990831),(1776,1612347497383387177),(1780,70124781916130796891324552),(1781,562985691710423065),(1783,1040432131384615062),(1784,8523364145386782736542),(1786,1040435979809628329),(1787,1076489519061254295),(1790,1558357077809397842),(1792,1040457421292904614),(1793,8781690634858913095846),(1801,13577290085840770834473),(1806,4058765636905929711657),(1807,107598788757237480561221673),(1808,13020618931),(1810,15384998937023700680772),(1812,8560316182530193145992),(1814,1148547113099706558),(1820,1022418282630906004),(1825,1053967670552928328),(1828,14362542169),(1829,12986922203042607013913),(1831,139653413519479),(1832,12544930002084048117828),(1833,139652339056729),(1835,1126026914529951907),(1836,1035945570563047519),(1839,454915245585637449),(1840,454915245115777049),(1841,128658296299604),(1847,126456052047991),(1848,628949106528620766933215076510),(1850,138554170441837),(1852,138552827158614),(1853,139653413257335),(1855,138552223989949),(1857,96722478149251443165265980),(1859,810731500172943415),(1862,828762948898160788),(1864,1144052859253260407),(1866,1144042956669296749),(1867,6789226077373867524248),(1869,1445711010085642281),(1870,9372081023006467752060),(1873,9372081025208846712958),(1875,75566571647587285332476066),(1877,8560293671678881874056),(1882,9187347846801680384148),(1883,105565196886077),(1885,481941790480850985),(1887,824258248953856148),(1888,616563055457095872614973587604),(1889,1711496513341857884),(1890,1144013272673861716),(1893,628931575037827164803481436242),(1894,75566534713557944435646623),(1895,1400655222401212441),(1898,1053942376752324662),(1901,9187518998980884521125),(1904,16644243545),(1911,9372081023009689092150),(1912,139654017630367),(1917,106663500767381),(1918,767592345487634866357978972216),(1921,11806780990671746138172),(1922,6937163505070396479972924734455863),(1923,6937153601550082178916327031980087),(1924,846777347407683748),(1925,1035933475935141951),(1926,3023177),(1928,13577366648683972329520),(1931,14094348405790032707678),(1932,1711496514147164252),(1933,927842140230459543),(1934,1711473423597674588),(1937,14362935385),(1938,1035933479626129471),(1942,102767992790125915969388636),(1943,8523251547150365376687),(1944,5152351081589192621469306923368650),(1945,628944268832846218586112188498),(1947,14094366441079263117406),(1952,1148531167496429742),(1954,14094366441085101662302),(1956,562996687028002841),(1958,9187347846801680384164),(1960,767592344971126032294111789128),(1963,76775423657688928290668670),(1964,4624919286004549640364786031722578),(1966,13422461009),(1971,115460902140262185115238494),(1974,873798943896707223),(1975,563010433809449033),(1976,1441187619047669777),(1978,99139812883294132015538193),(1979,115459500133639150486929460),(1980,193520221224977),(1981,99139296374458968636465169),(1982,9187528014422650830901),(1983,117659958665270),(1984,9372081023009689354326),(1985,8412526037911848255544),(1986,1711496516563632253),(1987,846820508518507127098233831512),(1989,99140403674553777119756305),(1990,75566645439072129210941631),(1991,767577836680365726217831694392),(1992,14094456511970688139351),(1995,1711493215612280924),(1996,7969853728537095381128),(2000,1035945569489346646),(2003,767593555003750291345859592298),(2008,1144042963648503892),(2009,5071218966085360156933259036893352),(2011,140202699579566),(2016,77077802691065819533222057),(2017,111527244178577625526616072),(2018,2393579379407761440904856046477362),(2020,69520318988296986347487317),(2021,9371972915724689801316),(2023,15975745151330104803388),(2025,2048684320914489877800726166896681),(2026,64684615709838469648531521),(2028,631421359792812173850775642274),(2029,1121515067961319577),(2031,1121522214786900121),(2032,864791194214326296),(2033,1062976521022021828),(2034,1121522214786998425),(2035,4685864843628096430105),(2036,5608382203394773229621),(2037,9224435015574619766949),(2040,1409417222),(2042,186922681409561),(2044,77077581330124838779936937),(2046,9371999958216396570750),(2050,11437945201585510613076),(2053,1139539913912131748),(2054,1441187618913452049),(2055,6937213013000561428338879849226322),(2056,102768066577086815899713589),(2057,572005537026654230),(2058,14056842373115092148249),(2060,9261310487121687404713),(2062,108205945224981113943679040),(2063,1589840493289316374),(2065,574473698252265855907775398024),(2066,574473699912481836888856273032),(2067,9187541524128665608361),(2068,136902687924377),(2073,7464199112387333043551136674529284),(2074,76171514145678780992651318),(2079,75264118804719400387395608),(2081,9187509997278986649769),(2082,63640522709741996829671390722728304722),(2083,138554371817629),(2084,1121522214787096729),(2085,15532572889063621042201),(2086,292183471348514063905391525913),(2090,1896084169512755236),(2093,13577299093039891357737),(2094,911193388347269187059439149121),(2095,579416391760845112723389587550),(2096,579425460032473121775883632678),(2097,579425458704307548468393017382),(2099,911194599560746277256253186113),(2103,126457260343401),(2104,1121515067961434281),(2105,767580859511702828277870084118),(2106,75264118804708954893262984),(2107,864791194214498361),(2108,1121523864993865881),(2109,1121514518205505689),(2110,1121523864993964185),(2111,93700163600222567883661412),(2112,68915487089551256534630484),(2114,13423018073),(2115,693273021504043199034315448328),(2122,128649974612012),(2125,9372081023009689075764),(2126,1121522215793533081),(2127,4612100385330925314068),(2134,103371053648305536340049984),(2137,13355938164705535516714),(2140,8634103157175159210048),(2144,76775423666717570975252678),(2145,1026920782679015475),(2147,75264155603635255375331496),(2151,1121523314298724505),(2152,138552827412569),(2153,1144042963514286180),(2155,911200644116057382903918460993),(2157,1044962122311393487),(2165,1121523314298626201),(2166,68916151280446844412084308),(2168,9298212983020935741549),(2170,75264192600716638376313001),(2171,574473397570418532980345864354),(2177,574474000778877679640929181832),(2178,1126026914529992867),(2181,4612172457769041322025),(2185,1135033562014990397),(2187,732891939128536614101915607048),(2190,89468923177520469366997009),(2194,3691814541660453434537133342203944),(2197,1121525515335098537),(2198,29688424751120),(2200,14499483151245609402372),(2207,11806780997268815904830),(2208,819750801170038951),(2209,96722551936235436464341094),(2211,1661864000788701209),(2214,76169042007228585484124225),(2215,59544208783974657811980370),(2217,15680673774355847061545),(2228,70126220802706440843501704)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1866953 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x244434690291089 0x4de443860f0432 0x196c42280711131 0xccc09b887321d6) (w 0x5ac0418887116e 0xb404c80f511c6 0x36ec23c413791b6 0x1ccc377873d13ca)) (q (w 0x434445b8333084e 0x4dc26d895506ae 0x202444380990c1e 0xb4041837b0fb6) (w 0x21d209bc5af02d6 0x57617c86651fca 0x8640f0ca991655 0xe2417c865d02ba))) (q (q (w 0x5ac07a86571172 0xe620aec083005a 0x1974875884708ae 0x15f429e875f10ea) (w 0xbe4869885f098a 0x23744448a991626 0x20c016816b01ea 0x101409b865702ba)) (q (w 0xe246268664826f 0x1c7444d88471172 0x238c58982f90cba 0x4dc041802d02d6) (w 0x3fe46fa415d81ea 0x1a9c15a8b6b10ba 0x1ca433f89db00fe 0x31343a4875110e6)))) (q (q (q (w 0x26445b8333000e 0x18a438e884508ae 0x196c32b88990e3a 0x5ac073813702ba) (w 0x44b2003c083005a 0x19fc2148b3b16d6 0x1e743cf87350e9a 0x11fc7248f1d0f32)) (q (w 0x25843018eb707fe 0xd5c1b288cb1c42 0xbfc2d785231aea 0x4de248871d0472) (w 0x2d0428f86151d55 0x17ba0aec5ff04ce 0x3adc1ce827f229e 0x1884041816b1196))) (q (q (w 0x29e411683e105fe 0x174003847f005a 0x8b408d8dcb089a 0x17f4264815d05aa) (w 0x1c0168655026e 0x16bc073871d0076 0x360a08dc16b0106 0x19fc19c8b6b010e)) (q (w 0x1e643cf8a6f0db2 0x3924761827f0bde 0x18840168a7908fe 0x5ac2d7852505fe) (w 0x258400382bb01ce 0x19e41b28165005e 0x17dc29185251aea 0x16bc073871d0236))))) (q (q (q (q (w 0xfc2017c16b0106 0x38a4329879b22a6 0xda402a8e751f0a 0xbc41798d9f19a6) (w 0x16bc38e803b005e 0x1884041816b01ce 0x1884330800705fe 0x292017c00705fe)) (q (w 0x20ca02aca791ca6 0x1e7c33f8b6b1616 0x7dc17f8f190576 0x20cc80a8a428237) (w 0x29209bc8830cd2 0x2ebc0ce857f0f76 0x1c23f811a82bb 0x46e17f802f0742))) (q (q (w 0x21fc464860f030d 0x2920cecb392186 0xc1c43380a5889e 0x14f427287e721d6) (w 0x1d5c1bd84ff0272 0x453209cc9d70f32 0x363404383391516 0x39c2d7819d0992)) (q (w 0x1884041802d02d6 0x275c3cc872908fe 0x43ac0038139000e 0x46c53c816b0106) (w 0x1c32043c02d005e 0x3b546c788b30992 0x21c2bd857f1cea 0xbc003862101ce)))) (q (q (q (w 0x5ac041811b21d6 0x21241038186805f 0x183c038882f21d6 0x21e23f84930afe) (w 0x345a08dc95713ad 0x1c744178457020a 0x124c23f80871096 0x5ac01788590afe)) (q (w 0x2132017c0070106 0x2232043c85f0cb6 0x29620287c3014a 0x124c307820b030d) (w 0x222432d88768273 0x67632d8894830f 0x61c09c81f391ba 0x4e6003802f01ea))) (q (q (w 0x2f41ce83570851 0x276c6b884b907e6 0x1ca439a874d0672 0x1e7441a8e490422) (w 0x1c74249888d0f32 0x188432d850713ae 0xf140d740bd94f2 0x20341bd8b131ae2)) (q (w 0x2cfa0c3ca6f105a 0xd9417384291c42 0xfcc1ce90c706ae 0x367a0d7c28d096a) (w 0x3cbc12f826105d6 0x431c1b282e71c42 0x61a108c28d073a 0x1e643ce87570e9a)))))) (q (q (q (q (q (w 0x2e4406d88b91ca6 0x7cc3108a79017a 0x1c01780870272 0x3d40b5802d0106) (w 0x3a542bf819c810f 0xbc04380bd81ea 0x244550402f800e 0x572043cff90522)) (q (w 0x40a472481370926 0x29e4043837b09fe 0x29443b40db88fe 0x1c1bd84ff017a) (w 0x20c01780870cb6 0xb406d80e702d6 0x5ac041802f000e 0xda417340a581ce))) (q (q (w 0x57c0488d030a52 0x13fc02a40bd8cc2 0x3a543ef837b005a 0x188401780bd1112) (w 0x39c0b58083000e 0x1e05280f50b5e 0x21a416282df0ab1 0x9cc082847f005f)) (q (w 0x17642ea83c080ab 0x19fc52684bf1176 0x1e7c19c87570e9a 0x392453787990f3a) (w 0x15453c88ad13ae 0x13fc41d810504e6 0x15fc3fc87cb103e 0x40a4447847f117e)))) (q (q (q (w 0xb4003808302d6 0x154885885280ab 0x11fc45f857f111e 0x2daa02ac02d000e) (w 0x1fc33f86a7056a 0x11344eb818f0f3e 0x176c41d88531352 0x15443e871d010e)) (q (w 0x15fc23f865b111e 0x20c0b580e70c42 0xb407a88c5117e 0x195c4614055800e) (w 0x3d400388c500aa 0xe5c0574007805a 0x197444d853300ab 0x235c46e8ebb1112))) (q (q (w 0x22ac2a8885f1d46 0x150c2a7838907a2 0x226c0fa80548107 0x1561c488ab10be) (w 0x116c0418f330cba 0x3a8c45583d114be 0x150c2a8854f11ae 0x435c44d40838a5a)) (q (w 0x1c5c4bc87730cba 0x34f2052c85f119e 0x12445898125063a 0x1dc43ab8b3109c2) (w 0x203444d8a9f0eea 0x13142be882d0fbe 0xa2442f838907a2 0x29443a865d015f))))) (q (q (q (q (w 0x1ac4455854911ae 0x13142be852d10be 0x15547fe40a5919e 0x235a05ec0830a96) (w 0x222445585491d76 0x2f442f80a50d62 0x1c1e889d711c6 0x20c46784c50afa)) (q (w 0x33bc471408391ba 0x19748758664814b 0xff205ec2f90432 0x217c05e88751c3a) (w 0x36e67388ab05f2 0xec76583e31625 0x1122073c38907a2 0xdac06a90c107de))) (q (q (w 0x1f9c0f08bd507c6 0x197407384691a9a 0x233c26482f9017a 0x1c46e838901b6) (w 0x104419c81c0817b 0x46472b87290c5e 0x77c87b892d0eea 0x217c44d8281156a)) (q (w 0x251432e907d01d2 0x39e455845b0992 0x7042bd8c030bc5 0x294454183390676) (w 0x226c3a4874b0e52 0x2034462865d18b2 0xfe41c4882d0fbe 0x10ec1fe413788b6)))) (q (q (q (w 0x1f4073885f108e 0x2f4455845b026e 0x237400380db119e 0x222205ec38907a2) (w 0x197444d80550eba 0x16a429a807d10be 0x131c00388ab1ffa 0x15646e80bd11ae)) (q (w 0x1cbc33f82b70f8d 0x353443a884712d2 0x226c0fb8f571352 0xbe442f84630cba) (w 0x3d5c6a6863481b7 0xe241e880db0cba 0x15417c885f017a 0x1c2c057887481b7))) (q (q (w 0x14dc003889b1eae 0x23742be88d710be 0xbe406d88cf0cba 0x29402ac0bd00aa) (w 0x1e3a041c8dd0106 0x20c45c40a5853a 0x238c1be88468107 0xbe4814844d1172)) (q (w 0x393c3d988ab12d6 0x1d52057c8c511ae 0x1f7c4068b911626 0x22aa05ecbb1105a) (w 0x188405e40db89d6 0x15602a88b8817b 0x2bc2a580bd11c6 0x1e4c38087990ec2))))))) (q (q (q (q (q (q (w 0x1e6c3b588cf1252 0x2be00388dd0106 0x233c0578c4701b5 0x20c3cc875711ba) (w 0x12cc75140af853a 0x311c2338149047a 0x13042e840bd91c6 0x2c4c62c8b311156)) (q (w 0x2e4405e88c51762 0x20b43ef880d000e 0x20c3ce874d0f26 0x2bc2a88cd7014a) (w 0x2374471857f053a 0x2be057855100aa 0x6ba05ec0550cc1 0x2c4c728900f0672))) (q (q (w 0x2f432e88e31722 0xf4469088c508a6 0x1e6439a87290992 0x153c041879d0e9a) (w 0x2bc7f2803b108e 0x2c4c6bf40bd9172 0x231472780551722 0x22244d4844d08c6)) (q (w 0x22e405e88d71bc2 0x1d343cc876111ba 0x2bc42f80830f3a 0x2f67f288470a9e) (w 0x1504471857f1371 0x36c32e866a81b7 0x1c05e88ab0a82 0x20c3cd8a5111ba)))) (q (q (q (w 0x240a057c0af10be 0x337440683ab105a 0x2bc4678929035a 0x2374041879b0ed6) (w 0x235a057c7df000e 0x22248088de108de 0x19842bf80892092 0x307c4678b9111c6)) (q (w 0x1e643b087290eae 0x2bc43a88dd0106 0x22e47fa83928113 0x21d404187990e52) (w 0x226044885f015e 0x119c00084b30479 0x22e45c88a051626 0x150446b885f0d12))) (q (q (w 0x22445589b9151a 0x1d343cd8a51000e 0x15fc05780830f3a 0x152000c8dd11c6) (w 0x20a044c0010aa2 0x2044c08907a6 0x2944003866b0cba 0x22442f85410f36)) (q (w 0x153c02a40898106 0xbe442f8c1f119e 0x21d400080891156 0x20c3cc8757015e) (w 0x436c071400191ba 0xdac69090c101aa 0x21846c781fa80ab 0x1c6a68fe510e6))))) (q (q (q (q (w 0x3f6c82483fa8107 0x2266a68e6f08d2 0x236c46a82070da1 0x20c4158089206a) (w 0xdec201849508fa 0x15fc0fd40838002 0x353443d88b71166 0x60418001000e)) (q (w 0x15c42bb83e90769 0x83421a80768107 0x9f406640778512 0x1fc3534089820a) (w 0x2f65798eb4815f 0x3562cc8c3d0596 0x3232004c00902c1 0xa6406dc2631a4a))) (q (q (w 0x364c00440e3841a 0x2614c82e901c6 0x1e62071cd251621 0x36945ae40e7a0aa) (w 0x26043f04137841a 0x39c5cc41398d8e 0x174659808281cf 0x13d465b834d0692)) (q (w 0x186c80585971fd6 0x1bd4419405d8996 0x12e44cc8105224a 0x10b423e8b131676) (w 0x1d340229005215a 0x19b435686e50e6a 0x2a641bf87a70f56 0x5767248a791626)))) (q (q (q (w 0x524301416b95ea 0x61e09d8b5102d6 0x7bc6cf8d8909ad 0xf8c1b3816d091e) (w 0xec2a784631422 0xbdc57a8b5102ba 0x44413481870bf2 0x2bcc75a82310d4e)) (q (w 0x23941698fe516ba 0x168c02e813b036e 0xd8c50841118a9e 0xe840b5415d88c6) (w 0x3f9401d815d16a2 0x364a0aec54f00ba 0xa240ca8c8d08c6 0x19740ae820d1352))) (q (q (w 0xec09d81110146 0x168c472804b1fca 0x384c425404b8a9e 0x29447d3820b203a) (w 0x1ea43728761052a 0x39ec4778a9d0f4e 0x180c25183ff07c6 0x17407a8fe50076)) (q (w 0x13dc2bd833916a2 0x2bd411a8af300fe 0xd245ae822f0532 0xb4c02589bd09f2) (w 0x18bc2a785a311ca 0x12e2a7804b09ee 0x246c5248ad91065 0x28e7248a791626)))))) (q (q (q (q (q (w 0x12544258d3b02c5 0x28441ab850b0a6e 0x3e9c80e80a308c6 0xeec3d386e50ec2) (w 0x39ec1d08af5153a 0x28e5a880f50076 0x10ac4478b6b10a5 0x1e9c3d687350cfe)) (q (w 0x2341188f17056a 0x3bec53c8b131c9e 0x32342268463012a 0x197405189a90512) (w 0x17fc26484cd099e 0x17407a804b0982 0x12e5a88fe50a9e 0x2a6411284c900a9))) (q (q (w 0x2cac6a6854f1cde 0x3f542af405596a2 0xf8c7e4810a811b 0x2cac3028607011a) (w 0x17402a803b16a2 0x12e32e804b0a9e 0x2cca02ac38d10d1 0x1e9c394844f02f2)) (q (w 0xd341a48082811b 0x12c33040838f62 0x446798856e8147 0x5762a784c91a41) (w 0x132c27b808309e9 0x1ca41998f2c8107 0x230c46d89cd0f4e 0xdac4e7814882d7)))) (q (q (q (w 0xddc727416d8212 0x4124036828d1656 0x12740f0406d96a2 0x5e605190cf0a9e) (w 0x21a442985df1075 0x39245958607165e 0x1b4867817902da 0x132c051854f16a2)) (q (w 0x13c57986a680db 0x335c1a683490596 0x25520c3c54f0532 0x8441c889330b7a) (w 0x5044a981871fc6 0x153c09b82990326 0xe2c06a8fe2831f 0x254c0c78d1d06ca))) (q (q (w 0x153c14c8cd7026e 0xb2c05e804e81ab 0x5041a68349142a 0x35400984f709ea) (w 0x132c2a7829919ae 0x1b6051806d0027 0x3a740bc816d0fa5 0x4c265804b0a9e)) (q (w 0x221a036c06d0146 0x217443988db159e 0x255c5218328817b 0x3563d387a50e52) (w 0x33ca0bccb131e8a 0xa3473d80f501aa 0x45a8817906ee 0x12c051833300da))))) (q (q (q (q (w 0x100c14680bc82f3 0x22dc0b588d506ee 0x40518b5102f2 0x24a05ec04b00da) (w 0x3544e588bf0afe 0x2d440b580f50902 0xec05e815d1c92 0x24e025806d0002)) (q (w 0x3564598b2f1591 0x5ac58983330126 0xec5a880bd02ba 0x24e025806d0002) (w 0x3f8c10883d50b55 0xa640c98141030e 0x230a05ec54f026e 0x1cd44ab84270c46))) (q (q (w 0xe2c3d387a521e2 0x2a6468e863f06ae 0x2f41998e491626 0x2d4407a84c912a6) (w 0x335c025806d0002 0xa641bb8a790a9e 0x378205ec0a30126 0x221c24c8c8314ba)) (q (w 0x236c42288c311aa 0x220a0aec85d116e 0x1cd44ab8a431e0a 0x39247a287a70f4a) (w 0x2c4c1998a7902ba 0x10ac11488c282bb 0x32346c980951df6 0x255c0ae820d032a)))) (q (q (q (w 0x3d143d387a50e6a 0x2a5c1998e491626 0xddc66b8a79017a 0x1b400080930532) (w 0x2d442a7804b0146 0x23341c788d48003 0x3e04199844f1456 0x2c4c54b8e7516fa)) (q (w 0x1d340d788868097 0x1eac04b83390e6a 0x313c30389a50f4e 0x230c422853d139a) (w 0x217446688b711b6 0x1b61998a791c92 0x1fc54c84351d81 0x1ca433684150c7e))) (q (q (w 0x35431187990f26 0x29e4589833300da 0x433c7248e7501ea 0x1b65a880010096) (w 0x191454c82dd1b29 0x1b2049cb510c7e 0x432e804b026e 0x2c4c049404b96a2)) (q (w 0xb944b7887c80db 0x2c4c19986431546 0x8447608a9900fe 0xd5c1c583911a4a) (w 0x1b42d785230a4a 0x113432e8a0f16a2 0x134414c861708d2 0x1054456406d826e)))))))) (q (q (q (q (q (q (q (w 0x29e45898333084e 0x8447608a9900fe 0xd5c1c583911a4a 0x283c32e85230a4a) (w 0xa6430b8469089a 0x22ba049c13709a2 0x1ca420a88b71732 0x29e43d289570f4e)) (q (w 0x28b439d40bd8666 0x2f403f8eb5056a 0xccc53c8b511532 0x3561738d94817b) (w 0xa6430b844d0179 0x16bc2de80d51626 0x1e9c39487350126 0x432e813700da))) (q (q (w 0x185c2348a0f0096 0x1e9c0cb404b8532 0x2d4477789eb0e6a 0x2582036cb131f02) (w 0x83400486d301c6 0x12c28b8a7900da 0x283c30b844d08d2 0x26000865d0532)) (q (w 0x231c3b587010dfd 0x23443e888230ffe 0x17ac302879b0f26 0x1e9a025ca2b0c46) (w 0x235408689a50b4a 0x12c46688db1d22 0x2df429680f51cea 0x152432e84950666)))) (q (q (q (w 0x12e5a880010012 0x11e45c381290fc5 0x169439e8a51178a 0x1e9c3d287a90eae) (w 0x235415f810d0806 0x1b63ed885d119a 0x240a049c1f91831 0x255c5288c6113a2)) (q (w 0x16d431f87a50f52 0x21543fe87cf0c0a 0x1b40498821118e 0xccc24a804b0ab6) (w 0x14b42a4865d16fa 0x260008b510012 0x7e42c585750c45 0x349406286d28097))) (q (q (w 0x21fc64188ba80db 0x42b2049cc2f107a 0x198205ec88f0932 0x3c6c13040c58012) (w 0x2db41ae40e39e5e 0x2f8c1de8b290686 0x125c40f410d88f2 0x4de5c0881c8253)) (q (w 0x20ba0aec9571791 0x864318884b04de 0x5e6151878e82d7 0x22ea0c3c60b1125) (w 0x73401f418f8986 0x52419881ff07ca 0x37dc131403f8c06 0x209a0cec4d10a56))))) (q (q (q (q (w 0x3f422341af8a86 0x13441b8852b0886 0xc2c548881881fb 0xd5c1c3871b0cfe) (w 0xad416e80fb033a 0x26f43698289127a 0x18c0328069041a 0x11d440e40fb80ce)) (q (w 0x3dec03f87130dde 0xb7c185419d9036 0x18920dbc06700ca 0x206416788290b16) (w 0x1c6c4ab867f036e 0x205c7bd82b50e26 0x152440d812501f6 0x16bc51841b78a5a))) (q (q (w 0xd5c2958caf16a2 0x1a4618838709ba 0x73640d84d100c6 0x19c034858b0bcd) (w 0x2d4407e812883bf 0x20a432b86111676 0x29a43a5877503be 0x18045ae81cd0602)) (q (w 0x8d207ec5490a5a 0x6dc07e8125033a 0x2e9c09280fb102e 0x10c0d78c250a5a) (w 0x209c2a4881b0082 0x1b340a98f7a81f7 0x309429680fb01fb 0x206c0208043035e)))) (q (q (q (w 0x60a07dc8270a92 0x18c07d814b01fa 0x6bc612852d00ce 0x152440d80410086) (w 0x3f488e40fb904e 0x3094296817301f6 0x206c0208043035e 0x207207dc8270a92)) (q (w 0x4a640d80fd88b6 0x3ec41381538a92 0x6764de881681f7 0x26cc3b989571731) (w 0x209c2a4881b0b16 0x309429680671052 0x6de0208043035e 0x9c40e6c65d1031))) (q (q (w 0x20745b1881e83bf 0x206413e881101d2 0x205c0f0c0690cba 0x30942a4881b03be) (w 0x3ec0208043035e 0x447207dc827036e 0x136c0b988150272 0x209c32e88190a7a)) (q (w 0x12ec5d18f708273 0x195c5a8849505c2 0x194034863908f6 0x67616f819c835f) (w 0x19fc5d38313024a 0x179c3ba877d0d92 0x19403481af0af6 0x53c60a41af80ce)))))) (q (q (q (q (q (w 0x1bec3648a510306 0x134403380630df2 0xad40d7414f81f6 0x186c09c814f201a) (w 0x209c32e88190a7a 0x11a40f0881a8273 0x9c430b8811102e 0x206409c826904fa)) (q (w 0x4e607d88270cba 0x3ec0a7c4d11769 0x207209cc1391042 0x26b20d7c9390902) (w 0x20740dbccfd0e8e 0x11345a8819f103e 0x9b44a9865b102e 0x5cc03481af04d2))) (q (q (w 0x20a407d882709a2 0x1dca0d7c1250272 0x6bc40a41df82ba 0xc540ae86f6835f) (w 0x6bc40c82c504ee 0x20a440a806700ca 0x77c2f041af8272 0x162c29e85250b5e)) (q (w 0x3ec268806700d2 0x51c08a81391052 0x10c02081af184a 0x1b1a08ac81502e6) (w 0x166c27b41af82ba 0x79c08a811d0366 0x13da0d9c4d101f6 0x45407d84d10ad6)))) (q (q (q (w 0x77c0d9852483bf 0x206a0d9c0fb09a2 0x179c40f85410fba 0x57408387730c0e) (w 0xc42bc861d105a 0x19c03484f70af6 0x20a407d84d102e6 0x77e08a88150272)) (q (w 0x1dcc4ab8ced1039 0x13dc2d7857b0bc6 0x1344033806903be 0x45409c882901f6) (w 0x1dca08ac1b3104e 0x20a440a8137826e 0x162c29e85e70272 0x1a40208115184a))) (q (q (w 0x4e441480670086 0x6ce15d900c822b 0x207424284ed1ef1 0xec1f1881f08ae) (w 0x206c0efd0eb1022 0x5cc29e85411042 0x20a408a80fb09a2 0x13440ef41e18272)) (q (w 0x41f467e881e83bf 0x10ec7bc88110e8e 0x3f440c84d1090a 0x20a408a81df1036) (w 0x20740b980fb0272 0x179c340877281fb 0x78407e8c250b16 0x19c02180690082))))) (q (q (q (q (w 0x209c40c81391052 0x77e0f0882681fb 0x786226847f1ef1 0x4c0e083391861) (w 0x179c2bd858b1042 0x1d243a58a6914a2 0xa6430b844d03c2 0x77c413806700d2)) (q (w 0x4e4414811501fa 0x2062009c17301f6 0x3ee15a82cf201a 0x259c41085430325) (w 0x15042f287750eae 0x1f9c40d881d000e 0x42540338069053e 0x4c41380410086))) (q (q (w 0x14b45d2882081fb 0x178c60a857b0afa 0x92208ac06700d2 0x8bc40b8819062e) (w 0x9a413a827d012a 0x1dd435680cf018e 0x204403f806300ca 0x1c08a40c781fa)) (q (w 0x4560208043212a 0x31e4138013018e 0x67209cc2cf1e99 0x1df433f8f7101f6) (w 0x4e440c811504fa 0x6ca07dc8270026 0x1df433f881904fa 0x4e60098829022a)))) (q (q (q (w 0x4e414c81530c2d 0x2044063844d01f6 0x452063c82701fa 0x206480686fb14a2) (w 0x8d41348299056a 0x4c41380c70466 0x14042648bfa818f 0x403207dc0430af6)) (q (w 0x3f61628277190e 0x113c2428bfd1ef1 0x3a440f881d0273 0x9b413d88171022) (w 0x1c09b85e282a7 0x3ec009806700d2 0x20540208043212a 0x180a07dc013018e))) (q (q (w 0x209bc32b0c5e 0x5cc09b81938cae 0x20b209bc5a10992 0x4dc27b419d8cae) (w 0x208426485430d3e 0x4543ba8757183e 0x20540208043212a 0x3ec4148013018e)) (q (w 0x304c4c78c1e818f 0x3ee0218041184a 0x3f8a063c0c7104d 0x294454183390846) (w 0x12dc3a4874b0e52 0x1c23e8493089e 0x207c033806500d2 0xdac4138137903a))))))) (q (q (q (q (q (q (w 0x28640bd41b38026 0x2064408827d1ae2 0x5b432d8d4d103e 0x52c0b4881d0002) (w 0x209c4aa852703d6 0x5cc033806300d2 0x6cc2a284c9024a 0x1dd42f24169818e)) (q (w 0x19c03486c90367 0xd5c7e18c1483bf 0x52c30b8527089a 0x77c5d3817f04d2) (w 0x209c2a180070a82 0x1a426481691036 0x494009806700c6 0x29a40d94169818e))) (q (q (w 0x20620d9c06700d2 0x9f440a881701aa 0x1f9c408827b04ea 0x16bc0d983871036) (w 0x149c2928aa906ae 0x5a40b9806300d2 0x3561348617089a 0x24f44088275102d)) (q (w 0x51c3fa81610066 0x52c06a84d509a6 0x5cc033806302fe 0x9a40b480c7024a) (w 0x10c0b48c250a7a 0x125441640d58082 0x14f467b88290cae 0x1b344bc874d1676)))) (q (q (q (w 0x185c22680d50d8e 0x31c0928013212a 0x1040218169184a 0x24d440e40d584d2) (w 0x15f42f087750eae 0x14b42a480071036 0x494033806901aa 0x5a461284c5018e)) (q (w 0x1040218013212a 0x1c2be85e081ab 0x1a45d386c90eea 0x104021909500ce) (w 0x31c09280d50a7a 0x1040218169184a 0x54a063c8270026 0x206432e88290afe))) (q (q (w 0x10c009909504ee 0x73a06ac8270082 0x19c32e8829090a 0x206c40e8541028f) (w 0x10402190950fce 0x209c134801302a7 0x83440b82711032 0x58606380d5102a)) (q (w 0x205c0b082751021 0x31c06a8815041a 0xb7c8a3881081ab 0x586063820d102e) (w 0x23f40b4c65b1059 0x1dc40b0866d1032 0x209c003857f0bc6 0x4c84a806700d2))))) (q (q (q (q (w 0x83440b80410086 0x18245a94161818e 0x197432b8819105a 0x584414882700ce) (w 0x31c10688171022 0x305452c831282c3 0x6ce033806505be 0x15040d981471031)) (q (w 0x43ac40d881d000e 0x83440b8161104e 0x1040218013212a 0x54a0a3c0d5018e) (w 0x4da0a9c013054a 0x14f440d882108de 0x4de0a980130a82 0x20b4414857f0f15))) (q (q (w 0x586033865b0cba 0x15ec6188f0d0bc1 0x49434f84f70672 0x206c0ef8461174e) (w 0x150c0b0881f0212 0x204409b800701f6 0x4254033806902a6 0x17fc02080430026)) (q (w 0x205406a80c70c02 0x403207dc827028e 0x4543be867f056e 0x20640a3881501aa) (w 0x356413801301f6 0x10c84a857f01f9 0x20640a388150082 0x75207ec01301f6)))) (q (q (q (w 0x12407e8829091a 0x4642a18143009a 0x1c70e80d51042 0x104021909502e6) (w 0x205406385fb0bfe 0x209c07d8819028e 0x11447ba40138026 0x34c4d440c7903e)) (q (w 0x100c2b640d38512 0x3ee092817e81ab 0x19c031826d222d 0x104021801316ea) (w 0x172c35e85e681fb 0x19c034812b0b16 0x10c0098b750a6e 0x9a430b41098082))) (q (q (w 0x2dd429b81af174e 0x153c02080430026 0x1a08ac1091042 0x179c2f2857b176e) (w 0x403208cc06700d2 0xa3440c812b858a 0x3f440b87cd04d2 0x1dd43be86c90cfe)) (q (w 0x14dc08a81250232 0x104021801316ea 0x42608488210a9e 0x2044199904b0e91) (w 0x11a40f0881f103a 0x426310810908c6 0x204440e827b210d 0x1942268f8b08ce)))))) (q (q (q (q (q (w 0x29a4356801300c6 0x20422f8698822b 0x206c0328811103a 0x129209bc1090d5a) (w 0xfac0fa80f90cb6 0x6145b98a2111d2 0x45409b881d018e 0x1b2453480fd102e)) (q (w 0x10c0098b750a6e 0x6c40d82190082 0x2062063c1730212 0x20b423f8a530cb6) (w 0x1dd43cc85e50b6a 0x14dc0338069018e 0x104021801316ea 0x9c418e8816818f))) (q (q (w 0xb746e383131022 0x11fc25d84910caa 0x20b430e865b1032 0x17942d780070b6a) (w 0x1a437c87490eea 0x2dd429b806700ca 0x205402080430026 0x117440e40f9818e)) (q (w 0x162c4108fe51022 0x179c08d877281fb 0x1a425f812901fa 0x3f623f806700ca) (w 0x9a408c8125174d 0x2dd429b83770a9e 0x1b2402080430026 0x3ec27d410981f2)))) (q (q (q (w 0x30c41c383390a12 0x132c084881b0252 0x2e642f388210af6 0x1d1c3a5895714a2) (w 0x18c034800701fa 0x4c5ba853700ce 0x31c40a80410086 0x3ee07c8a690d92)) (q (w 0xa240c1814d102d 0x14dc033806304d2 0x104021801316ea 0x369a063c0c7102a) (w 0xddc612858b01f6 0x4c5ba853700d2 0x1b2406380410086 0x1792063c47f01f2))) (q (q (w 0x3de43a58a5101f6 0x1a423f80c70252 0x4c5ba853700ce 0xf0a063c0410086) (w 0x2dd4032881b0252 0x207c02080430026 0x33f440e40f9818e 0x209441084cb0a9e)) (q (w 0x12ec2bf858b0e8e 0x1a423f84930f1a 0x207c07c806700ca 0x4c5ba8537018e) (w 0x20a2063c0410086 0x305207cc0c70cba 0x14dc30285b51346 0x4c020804316ea))))) (q (q (q (q (w 0x20a40ce80f91032 0x206a009c827018e 0x264c1ab854d070e 0x208c0af84d10a56) (w 0x1a42d985b5104a 0x16bc009881300c6 0x31e5288301182a 0x8bc2ff867716b9)) (q (w 0x208a07cc553027e 0x204c1ab83591c02 0x196c41340fb8026 0x113463540fd905a) (w 0x178c3bd874d1ef2 0x16bc2dd90950afe 0x19c02180690082 0x42641380131026))) (q (q (w 0x12fc3a3895706c1 0x204c032806908b6 0x11fc40e80fd0026 0x3f7c4104115904e) (w 0x1c409c88110b16 0x21c0a28817103e 0x42440e81151036 0x206400988130a96)) (q (w 0x209c416847f01fa 0x205463b812a8213 0x4c4098269053a 0x206423f8109104e) (w 0x195c41440fd81fa 0x3f6413882d01fa 0x24ec40e9085210d 0x93c40f814b012a)))) (q (q (q (w 0x1ab43728915198e 0x81c30483130df2 0x204440c881705c6 0xa9c1518291102a) (w 0x18c0328269053a 0x4c409882700ce 0x2504067410981fa 0xcfc29d80811862)) (q (w 0x2514612881b1022 0x194020807d188e 0x31ac22680630086 0x18e0098813104e) (w 0xd5c17183a3102d 0x1b6c2138f71012a 0x1d243a887350cfe 0x181c2498401097a))) (q (q (w 0x1940348063103e 0x152c32e881901fa 0x209c0848c6b089a 0x2082031c0131026) (w 0x31c213853b01f6 0x12f43a4874b0e6a 0x207c30384930802 0x40a4233815f1036)) (q (w 0x9e41358811102e 0x3f4032806900c6 0x2074635844d1032 0x42400988130cba) (w 0x1de44c84063904e 0x31e03280690926 0x9cc61884b10625 0x205c408833f0a76))))))))) (q (q (q (q (q (q (q (w 0x356c4a28c251036 0x31c40f807d188e 0x2074031881505c2 0x19746358819089a) (w 0x10c03280410212 0x4c409882700ce 0x271407e406381fa 0x2062067c06305fe)) (q (w 0x4c40980cf0936 0x76c40a40fb904e 0x2084264811309ee 0x255c676857b087a) (w 0x1d1c408881b0db2 0x78423384630e92 0x205c40e848501f6 0x152c067881900de))) (q (q (w 0x20a40098813104e 0x130455f40cf80c6 0x16bc39a86970a42 0x113c6b8898b0e92) (w 0x19403484810932 0x4c40988270a96 0x18c41480fd0c0e 0x33c40f8401040e)) (q (w 0x5743a340fb903a 0xd6c031882903c2 0x4c40980fb102e 0xb9440b4063904e) (w 0x113406382dd1bea 0x207c03188150d26 0x204c413854b019e 0x209a031c0fd0026)))) (q (q (q (w 0x1ddc63c40c78cba 0xddc3c7881b03c2 0x19c0fc85b51042 0x18c5ba80131026) (w 0xa8c41380410086 0x20a40098813104e 0x19e4138169018e 0x11f422d80371501)) (q (w 0x2dd4298801300d2 0xcfc020804300c6 0x4c6238812806f 0x257c41440c7904e) (w 0x20843a3807d12ae 0x206c22d80371ef2 0x204c40e847d018e 0x19c40c88270026))) (q (q (w 0x2074040817c806f 0xa4440a8811102e 0x206401b829d054e 0x4c409806500ce) (w 0x2fc42d64037904e 0x113c184819c80cf 0x10c5ba806508fa 0x207401b881f0082)) (q (w 0x73441382ff00c6 0x196c03340c7904e 0x206c39a846912d6 0x113c6b883a50e92) (w 0x182c03280690926 0x10c5ba8037103e 0x4c40982a70082 0x20a441380630902))))) (q (q (q (q (w 0x19e408881d018e 0xe46a482fd17c5 0x1ca439a855508d2 0x35c41d287491036) (w 0x204c0328069089e 0x10c5ba860b0026 0x31c41484810082 0x19c4168499103a)) (q (w 0x207c41380631022 0x2bc40a4013806e 0x189c7fa8d77056a 0x1d1c3948957103a) (w 0x12ec22b88170e92 0x101424981a308fe 0x207c413806500d2 0x4c0638829006e))) (q (q (w 0x1ca4201825a8027 0x4d416b80f3124e 0xccc12680750482 0x119c01f8ecd0916) (w 0x38b407582dd01ee 0x1f740a48fb71be2 0x148c30e86570632 0x2eca01bc4d10b76)) (q (w 0xc46c38571009a 0x148c30e86031602 0xc626885bb0a4a 0xe624984571599) (w 0x20dc020c39503a5 0x1d245cc8a03107a 0x2684399873512ae 0xd5c2a58cd5089a)))) (q (q (q (w 0x183c202847f0926 0x392428a40439066 0x124c30780431062 0x20d441d8833108a) (w 0x44ac0ac80370cae 0x169c29183570a4a 0x152c2dd865b09a2 0x113466a802e8087)) (q (w 0x35a2017c10504e6 0x37aa026c7510cfe 0x26642488e2d05ba 0x11fc038802f009a) (w 0x14948958159006e 0x16ec32d84d10b4e 0xbe02182730a96 0x2e6444580411121))) (q (q (w 0x255c3a48cd51406 0xe4399873510c6 0x223c283849307be 0x52c2918357005e) (w 0x169c2928159006e 0x16ec32b912b0cb6 0xbe021854b09a2 0xea44eb857b0161)) (q (w 0x1d1c4ab873d08f2 0x11fc08284570972 0x3dfc334887710fa 0x44ac0ac8037005e) (w 0x196c26885a70a4a 0xbe021854b0b76 0x221c20284571479 0xbc46188990132)))))) (q (q (q (q (q (w 0x14940ac80370086 0x195c895865b0b4e 0xbe2a584d10b76 0x24b201bcb991141) (w 0x47a01cc4f9064e 0x26444388a90c1e 0x180401840419186 0x187489587e7007e)) (q (w 0x16ec29281590a46 0xbc153854b09a2 0x23f4334863e805f 0x10e5cc80928063) (w 0x37bc6ac82d50461 0x8340af8df5050a 0x18e23e88ac809b 0x17e42fe807709e5))) (q (q (w 0x48a032c2890c02 0x203458980678f02 0x1074013802b0cae 0x1a640284050c16) (w 0x18742b7847f1bf9 0x1c42da880c80e3 0x131c2d78803003a 0x144428987fd0982)) (q (w 0x1cdc39e8763132a 0x202424984310e66 0x9c015880500d2 0x101430584ff0052) (w 0x9c24c806680d3 0x19e01584050c16 0x3f7c3f48a0d0fed 0x14dc3fe87f30fd6)))) (q (q (q (w 0x1fc423f852f1406 0x1d2432b865b1012 0x201424984310e6a 0x10140348067101a) (w 0x19e013802b0c16 0xa7409f80031d2d 0x1a62a890790a32 0x1e643948ff50fed)) (q (w 0x11fc03487ed14a6 0x202427f865b0fe2 0x154483c87e900fa 0x1fa2034c0670ff2) (w 0x20242a890791e92 0x1fca038c7f700fa 0xddc24a807596be 0x120403887f10546))) (q (q (w 0x1a440686050fee 0x19c3fc807d1012 0x12542db8a2c80e3 0x11fc26582b51006) (w 0xa7409f8dad1e12 0x181403887ed0a32 0x15444048069101a 0x19c3fc84ff00fa)) (q (w 0x1fe41bb807480d3 0x34b4044407180ce 0xa6414487f10fde 0x41f43f4845d00e2) (w 0x19c3fc8025004e 0x1c624a80690fd6 0x1254038854f00e9 0x1c4459e40718fee))))) (q (q (q (q (w 0x1fbc22d82710a72 0x1fcc00d8d5d0fee 0x1fe4013802b1fca 0x14dc32d87f100ce) (w 0x1fba03ac0690fd6 0x24044d48d2b1b66 0x1b142a78463126e 0x9f41cb89ed0fe6)) (q (w 0x1fc429b80750fd2 0x9c038880d0cb6 0x19c3fc8029004a 0x1fca038c0690fd6) (w 0x1fc43f48377072e 0x1fbc32d80750512 0x1c4302860d101a 0x1a43f580670ff2))) (q (q (w 0x28d4525407188fe 0x1fc42da85370c0a 0x202432b865d101a 0x1fac014802b00e2) (w 0x18ec595407180d2 0x1d603880690c0a 0x14dc13b848714a5 0x196c40487f108fe)) (q (w 0x1fb403a880d0cae 0x9403487eb00e2 0xcb404740698052 0x111c222807187d6) (w 0x119c83d80ab030a 0xc3c3f587e90522 0x196c3f882190e2e 0x1d343ab858b08fe)))) (q (q (q (w 0x13fc3cf867f0f3a 0x18744ca860d0fde 0x1e643b0850f005a 0xac32b88091732) (w 0x1a43fe852f0986 0x1d603387f90052 0x311c3f98a4f0fed 0x17f448440778056)) (q (w 0x3a3407880770e42 0x1d43f689bd0512 0x16bc01687ef0c3a 0x1d844ca850f0c1a) (w 0x39c3cc812514d2 0x196c404852f1732 0x13fc014802b0cae 0x1ff426180670ff2))) (q (q (w 0x292c3f8402d80d2 0x20243b1865d0f52 0xa40fc85b51256 0x203430280690ffa) (w 0x2022016c805005a 0x196c106867b033e 0x2243f6807f0fe2 0x1bbc3598ff5082a)) (q (w 0x9401387130e36 0x100c10e87e9089a 0x150c3fb895308fa 0xb43ff84ab0fd6) (w 0x254c2268377167a 0x2cf2033c02d0ffe 0xb43ff8953089a 0x49413a818080d3))))))) (q (q (q (q (q (q (w 0xce4526869f0fd6 0x1b3c7fa84110fda 0x1a4389871b0dde 0xa401280670fde) (w 0x8743f4844d06ee 0x1fdc4a9847d0806 0x19e01687ff0a86 0xce452685410fd5)) (q (w 0x1ffc7fa84110fda 0x1a623e8403005a 0xfe43f583810705 0x1ffc012802b0a82) (w 0x12ac3f54075805a 0x32c137827b0fde 0x1acc03a87ed0102 0x1a4395872f0602))) (q (q (w 0x1fcc012802700ce 0x1fa43fb844d06ee 0x1ffc4a98543043a 0x16bc5774067805a) (w 0x1e9c0bd8641024a 0x94c37386e50d96 0x94013860905c6 0x1fc40fb82690052)) (q (w 0x1fac01687ff0532 0x1faa034c067053a 0xa743f487f10496 0xa4013829f0532) (w 0x43a03ac06704d2 0x1fc452987990dca 0x1d43f68029004e 0x1de32d847f0fde)))) (q (q (q (w 0x1b82047cc930fed 0x11bc3f487f308fe 0x1d3404787f1054a 0x348c37186e912ae) (w 0x1fb403b880d0c12 0x9a401687ff00ea 0x1fb203ac7ef00ce 0x1a424a8077860a)) (q (w 0x195c32e880d0fe2 0x1d440487ef004e 0x22420486ae80d3 0x94013846100eb) (w 0x150c264816d0fe6 0x3a43f484ab0fd6 0xa343f8802d0ffe 0x1fa2033c06700d2))) (q (q (w 0x9f42d787f30882 0x29444f689e91366 0x275c3cc879b0d92 0x1ffc014802503ee) (w 0x14f4404858b005a 0x1272034c0670ffa 0x23e2a490cf09d2 0x24e23f843d0fed)) (q (w 0x1fcc04cc0670ffa 0x1a43f8865b011e 0x1a6404802d0ffe 0xaa204cc0991011) (w 0xa8c6c486611bb6 0x140c07683d70016 0x1fcc1b58a0f0152 0x1a43f5854b0132))))) (q (q (q (q (w 0x2022005c02d0ffe 0x2c23187f30126 0x1fca005c0670ffa 0x118c3fb87e91cc2) (w 0x125403387fd08ce 0x1a60058657101a 0x19c3fe8e610fed 0x2c32b880d092a)) (q (w 0x30c48f89ec8127 0x25143f787eb04e2 0x14ec04987e901d2 0xb43ff8029004a) (w 0x195c40680670ffa 0x19e005865d0fe2 0x3a487580770fdd 0x1fc401687ff004e))) (q (q (w 0x195c40684950cba 0x1de03387f30016 0xc143f7835b0d69 0x152403b82f50fda) (w 0x125403480670fe6 0x203401687ff004e 0x2c32e87f10cae 0x14fc12c83848017)) (q (w 0x114401480250056 0x1fdc19f800b0ff2 0x152c236869280cf 0x2043f680670fd6) (w 0x94013833f080e 0x10041bd802d0ffe 0x2c3fc87f708a2 0x17b450440678176)))) (q (q (q (w 0x1cc434f8c0f024a 0x1aac35483391302 0x9c04080cb080e 0x100401687ff004a) (w 0x74c03a87ea80d3 0x1ff42a180690fda 0x9401382ff00ce 0x1fdc228802d0ffe)) (q (w 0x2ec01e800b0ff2 0x11b44a9406786f6 0x1a43f6829900eb 0x1fe401687ff0a86) (w 0x1a605d87f70016 0x26c42f482d90fdd 0x1c4c3888731181e 0xa6403bc53b070a))) (q (q (w 0xcfc20380810fda 0x19c3f880690ffa 0xdec01280270056 0x1fe43fb84510802) (w 0xac03b40678016 0x1fe42288401004a 0xcfc03382690016 0x57c0aa40698fee)) (q (w 0x1fc43f587ef0a96 0x1fb413c827b04de 0xb43ff87fd00d2 0xdec05d803d0016) (w 0x9a403a806704d2 0xb43ff80bb00ce 0x16aa033c37b0016 0x36bc01c866100ae)))))) (q (q (q (q (q (w 0x17ec06e83cb07b2 0x2934089813f0c6e 0x150c264829b03a6 0x5fa01cc29f12a6) (w 0x34c38d81250d9e 0x9c42a087ef167a 0xbfc01c87eb03ee 0x11441bd8029004a)) (q (w 0x150c00587f90fee 0xb43ff80670fd2 0x20240db880c80af 0x2c3fc865d0cb6) (w 0x1ffc2a184c90fee 0x91459e4069805a 0x7dc03ac5410306 0x1fc401c80570fd6))) (q (q (w 0xa401283f900d2 0x1fe43fb845106f6 0x1ffc03387e90016 0x9dc03a4057805a) (w 0xdec014802503ee 0xc043a58d7080eb 0x1042498c4880ef 0xdec32b828f0666)) (q (w 0xce40e0857b0802 0x19c3f480770706 0x1fdc22883f9004a 0x1ffc015800b0ff2) (w 0x165c4014041805a 0x1044068661189e 0x1dc1c183390382 0xac1fc80750fd6)))) (q (q (q (w 0x1fdc2288025004e 0xbfc02b87ed0ff2 0x10601687ff0016 0x1043f883f900d1) (w 0x2c3fc87f708a2 0xfe403b8a4e8083 0x124c21440578056 0x2c02b87f880cf)) (q (w 0x1063fb80410ffa 0x9c064871d0fd1 0x1043f9802d0ffe 0xf1a02bc7f70d52) (w 0x1fa404487eb010e 0x15c3f690eb0512 0x1fe40128027089e 0x1043f985490016))) (q (q (w 0xbfc354802d0ffe 0x115c06640578fee 0x94013810504e6 0x1a6013897c804b) (w 0x1ce4034844f0fed 0x81c13582510dd2 0x943f490eb0fda 0x9c02b87ef0c1e)) (q (w 0x1fe401687ff0052 0x1aa402087f30016 0x272c2e98caa804b 0x197440484850182) (w 0x1e9c01287f10e8a 0xac2278be30e6a 0x2c3fc84970c0e 0x1fc432d880d0fee))))) (q (q (q (q (w 0x113c0334025804a 0x9439887f70802 0x9c015800b0ff2 0x34ec5ab400b900a) (w 0x2c479402590a2 0x2c58a40278026 0x98c217825e8053 0xb6227838e8057)) (q (w 0x20c2020c493111d 0x4c53340578eb2 0x1a60098a9280cf 0x1a1203ac00b1665) (w 0x2c34840778026 0x4c15740938026 0x4c47840998016 0x2c48240a98016))) (q (q (w 0x2c6005890c815f 0x142060c00b081d 0x2c48140518016 0x4c59840c38026) (w 0x4c60140c78016 0x2c59340c98016 0x2c00990328197 0x33e0098214819b)) (q (w 0x3ae005801307e9 0x3ce009800b0585 0x3ee0058013037d 0x7a207ec00b02a1) (w 0x17a084c00b0026 0x3fc202fc0130016 0x2dfa087c00b0026 0x35ea08ac0130016)))) (q (q (q (w 0x4c1ed41198016 0x47e00991308237 0x1032091c00b0ecd 0x362094c00b0026) (w 0x1cb206cc0130016 0x232095c0130016 0x4c339400b8016 0x215c0fc88548027)) (q (w 0x21541a9886a811b 0x215a09ac8c71122 0x3964458889301e6 0x164406140f38fa2) (w 0x4e60c788bc826f 0x16b20a1cac31161 0x2544298145854e 0x1edc1a9883b06a2))) (q (w 0x21a47fa847d05c6 0x2d4445e88ad111e 0xb8c83941479626 0x546215844f111a) (w 0x5dc09a84c301e5 0x3ce5a881450146 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1144051209919340712),(1,77077470577593456098975911),(2,75264377086174523431493801),(3,16712024175),(4,9372067496265539559592),(5,115759001110113784890581077),(6,1121522214719791267),(7,9187546031027096690869),(8,139101912670389),(9,2804193353771474157572),(13,13423149193),(14,1121526615115612389),(15,616563963442741677045356707976),(16,76473745627645823600361624),(17,968380584794800279),(18,1531316238188609556),(19,4),(20,12986931216839938146328),(21,64684320575458385446854808),(22,572013784303591509),(23,1148554809949610153),(24,14094276342698436640878),(25,873797844385079445),(27,1711493216149151816),(28,616563963479711732984316240025),(29,11275534473),(30,13423018121),(31,5071191731404532763042662936101026),(32,117660629852224),(33,7708162469291173705444100724990037),(34,1261091464453488645),(35,224855228514308),(37,114857251058300662884114517),(38,8560329685081529950377),(39,13691617436),(40,4295237656),(41,76473118411324069504188572),(42,4340881359538249755243891917471809),(43,54407270264861706359857204),(44,106394843972880306358886424),(45,76170960747881612763267156),(46,1139539913912131785),(47,38387121357381073843257348),(48,136901614280841),(49,14362058838),(50,5050884556652496768608234735157400),(51,319492),(52,188420),(53,626466575439337518188859728020),(54,23204115255306453077197344148880429790403623108760),(55,9187518998431732785321),(56,42373807872039277996684193814401065110),(57,950360688592978072),(58,948297737094052125823640182788),(59,213310356422660),(60,108211478923908318638039113),(61,116011497177239),(62,1139547610292084905),(65,619041354937062076235480727720),(66,151738241974293),(67,77078208523943437877567657),(68,84628054292737532555870216),(70,8486529186988934799400),(71,628949711471127900269726736577),(72,1040442027123564713),(73,389),(76,396),(77,152837887819799),(78,188421),(79,152837888065559),(80,139653278367839),(81,9372067511659239309480),(82,1121522215793631401),(84,392),(86,102767180980248888899969106),(87,3186692),(88,3219460),(90,139651399278664),(91,846777347407585433),(92,1724939137671037001),(94,103371053648305536340320320),(95,572022028224503833),(96,5436178436),(97,5100634116),(98,9372081033453237608616),(99,8376907545761727842981900853067780),(100,41785804333060),(101,450401749011308548),(102,111225234156658247762190340),(103,1042376646386529518625174773764),(104,70126220964840976305021097),(105,75264192591685799487275172),(106,58657297045790644107158526577523490901),(108,6652887867218544732801505735942148),(109,569508035411300779773693984918),(111,1603338098971156525),(113,69823066997088299727077529),(115,68726389776420),(116,1121523315238166681),(117,111225234170184439807090692),(118,70126220906306276246757526),(119,56630687998025),(121,2832533599670488205866089492680469242977214519),(122,136904902172783),(124,8449514112650518634665),(125,309504657153562302308400922628),(126,56077777690628),(127,41376907165037835015958206011352211506),(128,623990696467656926468720214098),(131,92367500525621),(132,846786653651262990050719612952),(133,1144040761270272084),(134,258939178969824880185609509640998705835994112164667396),(135,21),(136,628949106528620769134520156362),(137,8707908164913420738729),(138,342302711490060292),(139,93695551328666912121307177),(140,12986931216839937982468),(141,213312571482116),(143,1769956439361036292),(144,31133234452343167551610905),(145,103065612009521409438515224),(148,13577258543598935744516),(149,58828905611268),(151,1315079681447624741),(152,1315106069726691365),(153,1315106070263562277),(155,68726791962628),(156,1035953272982888534),(161,126459138826324),(163,462835531749661578788483594785109876326455),(164,14430134434),(167,1139539913912148197),(168,3813849410988882263979949854209264091235016726),(171,89464347867006408832876569),(174,27985420341),(177,572011035054719031),(181,819747501359177781),(183,616566079210716134616211988616),(184,93701122830879208891670566),(186,671105071203418197),(188,1121522215793729705),(194,9187446938639141363892),(195,1035933475398148160),(196,4612100385331395076137),(197,6896635829505803285660771889619026),(198,38387453335714659312222246),(200,9187518998432940753065),(201,1139547610291970216),(202,75264118597542821405933727),(203,1720501513707577438),(204,563009332955488276),(205,25502392427),(207,76775977001476988872228989),(211,4686004467312716464190),(216,841829755743873562462625898567),(218,15533194455638904389652),(224,1121526065091354820),(227,762639979170302874848474865714),(228,125355802558629),(232,105565801291950),(233,616564265785084217325641867400),(235,5050909320894186673864547805618345),(242,564538440904766506322016944188),(246,529896371968909834191821848662),(250,75263565271787852105318553),(252,69827377815653),(256,4624840038194887689318279810891868),(257,4746653364356808541742350643904537),(263,1126026914798411939),(269,846815671782057824739752845364),(270,1121523864993988761),(273,9298023804345708118140),(274,1121522214787023001),(277,1585317651268771865),(285,30575956024755574660910441292234416198),(287,1071985919501590726),(289,38387453542904983800258601),(291,210015244443703),(294,864791196094103609),(298,1396185707164516374),(299,1135037413930344620),(302,71939609631215274062962839),(321,70126147015729596652134536),(325,102765778901565510716489781),(331,12885581888),(336,1035945573314535510),(341,1441187618980438041),(344,1603338648861581317),(357,112163139592373),(364,567621563980157533320260621684831863586884),(371,113262651236535),(374,1121523314969731241),(375,7896107240104320008276),(378,9187518998432269639832),(384,3481929),(385,572022028224602137),(386,4685896368825018261526),(396,1071984270166909123),(397,29621892593281207156228121),(400,495234047621895875917896917017),(402,864790095777169465),(404,1531352528247259242),(409,2064477),(416,463922444840394825),(417,1459221259950293061),(419,15301640285),(423,1535778055367696409),(426,170982581657655),(429,1121523315305275561),(443,1121522215726686392),(446,37783285749470503878959129),(463,69218530291297490912559260),(464,864791195288797241),(465,70126220825224439517225110),(472,463918595274252313),(475,616559126448195638618487988360),(483,5152348603289970945714263476838569),(486,77077802691061419875950755),(487,75566645434563580237725866),(494,1121496924676399125),(495,188022327271449),(499,572013783364051017),(517,14363025571),(521,25502392380),(525,573074058151969510975167429217673099288596),(527,102762089260012943998222359),(538,75264155630643657657573528),(541,4706091025559735154246752248602649),(543,70730573126633698219442261),(556,111228554966926976736886825),(565,69521647243914795977244757),(591,17047478486),(593,1126025815286784163),(595,2535573579909603890387642411778080),(596,8438017250203577189429330403844146),(601,75264155635162100826185880),(620,1058470717673357460),(627,70428378623756191166537896),(638,76473118411310324803608740),(641,8560329699926816112809),(651,9372081023009688846360),(654,871564194927023959197761413172),(656,1540300897455366214),(675,4612082381927532109849),(687,7896071253643465056320),(691,9298194966421657608264),(692,70126220951342271379693736),(697,1071986469458493610),(711,76775976992457145233875097),(714,107599010100150317097787465),(719,139104127639708),(721,9335097462319832539309),(732,9298185951524479631487),(735,500950148459608887295319423394952459395097),(737,450664581569963124040046903346),(739,9408884439713913954479),(740,64684246446167281873076265),(743,1144045712696787135),(762,1945619916787433522),(798,7139722655038393930340332129132569),(803,4685936921015491215398),(804,314472437348890322047164989490),(812,242662544862056434120058617881),(815,139651869835455),(817,1715940181867421737),(820,117659958763574),(822,3383679),(824,210015244697665),(830,20771581030851994999189903328359710770),(831,3547457),(833,4612181473217049231402),(837,1909591119768469554),(839,1860051523867394098),(841,1121523865061073065),(842,1603418372179566597),(843,1896080320886358066),(846,2285845),(847,1044962122512498852),(849,3252503),(850,1044962122511458341),(851,1121499673590669460),(854,3449113),(858,75264192600710592270360744),(859,572013784303591462),(861,3252517),(862,3023205),(863,828761849185206333),(864,824258248953872534),(868,3449129),(873,1121500773102297254),(875,125357748715625),(876,3449141),(877,1540300897388240918),(879,7121298996998348021926),(882,3449143),(885,3547447),(887,3416405),(888,3416379),(903,1121496924677111869),(906,562985691307761689),(910,1121523314298642585),(912,5172631014103618509052995293323432),(915,1720444884026638401),(916,3449173),(922,3449175),(924,3514711),(926,3416411),(927,1878065922376876082),(929,3416427),(934,3514721),(939,3449189),(940,572004985794387993),(942,272378244514564312920536571945),(944,3449191),(945,3481959),(949,3481963),(950,9224412494277209637026),(951,8744675526429528965284),(955,3023201),(959,1927605518277951538),(961,382841706615578649),(962,1724948483184304198),(963,31133566520768538924982345),(976,3137905),(983,267426182052153898518723575881),(986,563001636374052917),(988,1441187618913443881),(990,37782326334113491792052244),(995,11806208974138462511129),(1003,248),(1006,9187550532427432255689),(1009,477423346976653316),(1018,68915560935102388437794964),(1021,1035920280319205416),(1029,1026926279431847985),(1031,1711493214806974556),(1139,1040457421293019305),(1140,7969961829224420925593),(1149,1711436584656052277),(1150,210015244632119),(1151,75566571647587285735071916),(1152,3383607),(1156,623997346445266222128456769692),(1159,1126029114962755762),(1160,28413151353713248679927833),(1163,3481957),(1168,27807987368539297279303705),(1169,3383659),(1171,9298023787846590513208),(1173,1612358492500041766),(1176,948297735802635907881561923609),(1182,1121496924677259414),(1185,3137879),(1186,1121523315238051993),(1187,186922882998277),(1190,4612181473216847904810),(1193,1121523316177961144),(1194,1121527164602982598),(1195,3416445),(1198,4665518774182414040760486934003794),(1199,208915598639169),(1200,1121500773102297238),(1202,572011034584793138),(1204,12544200348022960726041),(1205,1121515067961417897),(1208,1441187618577883168),(1209,9335174026812368658632),(1213,1585336893997490249),(1214,1540295949653041174),(1215,38387195225430409788145737),(1219,26598581893041405328302085),(1220,3137889),(1224,210015244443710),(1225,8781695141208057634985),(1228,871574472272491419320879611990),(1236,1121523865061089461),(1237,4686004479956294836265),(1238,1585336896212107344),(1239,579425459515964287711613468710),(1241,1657384043480162352),(1244,1657385143260479561),(1245,1720444882952658999),(1246,1121499673590669476),(1248,1139539913710649522),(1253,210015244632151),(1257,1071983718196240547),(1258,208915598417973),(1259,25502392428),(1260,1535797299841450078),(1261,12544200349672563974164),(1263,76169411005193440880984148),(1264,8560226109437798056007),(1266,12544200349672563974212),(1272,128658297356387),(1276,4685869358223242829879),(1278,3137847),(1280,38386863053415099488682022),(1282,1585318752055631945),(1283,108202919607636519910039593),(1286,12986931216839736827929),(1287,1121523864994128056),(1289,8707908163813707784361),(1293,1387141674337476644),(1295,35667259750294326096740402),(1299,1720444884563509313),(1300,4686036009553142448193),(1301,579425456306221819384417730652),(1303,7969898772228406386757),(1304,4685968450061844742199),(1305,3121511),(1307,1720444884563583070),(1310,28413003779759010407178265),(1313,208915598762076),(1318,1040457421158785193),(1319,1477236208819576902),(1320,3481969),(1321,1711436584052072501),(1324,3023169),(1332,3449161),(1337,13577290084189959888937),(1340,1753171),(1342,84),(1344,1531279404817883209),(1345,1531274456747122756),(1346,1396172513696210985),(1350,1657393389530570825),(1355,126458199531639),(1356,139652339515511),(1357,14094177263506634489950),(1358,14094177263506634489966),(1359,13577299093589647171625),(1362,3121521),(1364,1044962122311262374),(1365,71032730776550515221758147),(1366,8191327264457543295155),(1370,1657385140911349801),(1372,963853888778592279),(1374,1071984270166769859),(1376,128658162163796),(1384,1032474637598514425730978979908),(1387,38387748686306561579532329),(1390,11806208975238779543577),(1392,1040457419346722887),(1393,1031425481885638804),(1394,1126029113553232035),(1397,210015244501047),(1400,1630362445917511754),(1402,139650863120447),(1403,14094348405793723768926),(1406,14094132211017686171672),(1416,564556275180358766082416378007),(1417,17047404639),(1419,208915598581813),(1420,14362075220),(1421,117659824545844),(1429,139650057699446),(1431,139652338999380),(1435,292184982727135989282577506345),(1436,125358687682655),(1443,4685765759488022167590),(1444,1396185707231764502),(1445,1121524415688654920),(1447,2231322579063310946033274303692873),(1448,2080894),(1449,4686004455215605293081),(1450,38386604799001366425411609),(1452,572017631721873430),(1453,13422501975),(1454,13020602547),(1455,38387748668288316591480905),(1456,38387748627754820165042241),(1457,454911396825137225),(1459,1387139475112869893),(1461,1441187618913329177),(1463,1139539913912131784),(1465,8191327264458147291289),(1469,4685936917167066488905),(1474,107598382910851808959569961),(1475,1657385142992019533),(1477,591805464076872770557117186184),(1478,6198790603742216781847),(1479,103367511432038939215175702),(1483,6896514499291329702866778780598325),(1484,25502392421),(1497,11544125607),(1502,1035926878865449012),(1504,5608206545964795052037),(1510,11806488200064943980569),(1516,1585318751787130912),(1521,103367511432038939215175750),(1524,70126220798192942389780544),(1525,1441221704109432873),(1526,1572928),(1529,1932095923363119136),(1531,900825488791502881),(1535,948297736872682187540847566873),(1536,1042381179858371087883290550297),(1540,12618599850701969088567),(1541,4686004476109279371337),(1542,15385116041060580737074),(1548,1884262),(1549,1490998),(1550,1044961021054591139),(1552,2064508),(1554,125351037075500),(1559,1026938371308290143),(1564,1866199586675567109017255218135060),(1567,131405465313438),(1571,1121514518205628585),(1578,93696436785893249061896230),(1580,193520221216841),(1584,208915598581837),(1589,1121523315305283753),(1590,1139547608412659838),(1594,619041354937053067384743846050),(1601,12617996332616766644249),(1605,1076486766054400162),(1606,69520023853916902279889046),(1607,1144013272673935463),(1614,1540300897455366166),(1615,11806713380046446755896),(1626,1121522215793647785),(1629,900803495136370712),(1631,6288116494233228545185136960225321),(1634,1585336893661945933),(1639,1062975419295498403),(1642,1121523315305259177),(1643,1044961019980849315),(1645,616549454598763710637639794791),(1646,1630363545429123146),(1658,210015244607591),(1660,569521333927353424920846172242),(1662,126039077015523860566171733),(1663,7768737351596159853078724267909202),(1664,10920801290145732263961),(1666,13577366648683770683437),(1667,12544673229832326889492),(1668,109411845445267746617811037),(1669,126457461932231),(1670,4685927905018734190647),(1672,10201227288),(1682,6789217068525412442264),(1687,1144013272673935415),(1688,93696437024588977114882086),(1690,6678523088336269287572),(1692,11363577188362450542617),(1693,11274969128),(1694,69520023853918551547347096),(1696,15301640275),(1697,116012302827723),(1698,11363757335096324431908),(1699,1031425481885638808),(1701,13422452808),(1702,1121522214787014809),(1705,105565330767935),(1707,15435874387),(1709,9187518998431061680297),(1710,75263565235754107149688968),(1711,1638472),(1712,1720501515855061054),(1713,28413151344704400828833817),(1719,12080275508),(1721,12215287859),(1723,186922882998292),(1728,38386083223296327902744487073223475351),(1733,88255385108873683681992741),(1735,1053941277240696884),(1737,963877533245440151),(1738,5050891988523308798280730473201816),(1741,1144031965982154816),(1743,13825851550),(1744,103371644043204978560106578),(1749,9335124487216131555484),(1750,70126147164348934245490857),(1756,188023401275465),(1763,1441187619047546905),(1770,3136198723250170396697),(1774,9408961000904961990831),(1776,1612347497383387177),(1780,70124781916130796891324552),(1781,562985691710423065),(1783,1040432131384615062),(1786,1040435979809628329),(1793,8781690634858913095846),(1807,107598788757237480561221673),(1808,13020618931),(1810,15384998937023700680772),(1820,1022418282630906004),(1825,1053967670552928328),(1828,14362542169),(1829,12986922203042607013913),(1831,139653413519479),(1839,454915245585637449),(1840,454915245115777049),(1841,128658296299604),(1847,126456052047991),(1848,628949106528620766933215076510),(1850,138554170441837),(1852,138552827158614),(1853,139653413257335),(1855,138552223989949),(1857,96722478149251443165265980),(1859,810731500172943415),(1862,828762948898160788),(1869,1445711010085642281),(1875,75566571647587285332476066),(1883,105565196886077),(1885,481941790480850985),(1887,824258248953856148),(1889,1711496513341857884),(1890,1144013272673861716),(1895,1400655222401212441),(1901,9187518998980884521125),(1904,16644243545),(1911,9372081023009689092150),(1912,139654017630367),(1918,767592345487634866357978972216),(1921,11806780990671746138172),(1923,6937153601550082178916327031980087),(1925,1035933475935141951),(1928,13577366648683972329520),(1931,14094348405790032707678),(1934,1711473423597674588),(1937,14362935385),(1938,1035933479626129471),(1947,14094366441079263117406),(1952,1148531167496429742),(1954,14094366441085101662302),(1960,767592344971126032294111789128),(1964,4624919286004549640364786031722578),(1966,13422461009),(1971,115460902140262185115238494),(1974,873798943896707223),(1975,563010433809449033),(1979,115459500133639150486929460),(1982,9187528014422650830901),(1984,9372081023009689354326),(1985,8412526037911848255544),(1987,846820508518507127098233831512),(1990,75566645439072129210941631),(1991,767577836680365726217831694392),(1992,14094456511970688139351),(1995,1711493215612280924),(1996,7969853728537095381128),(2000,1035945569489346646),(2003,767593555003750291345859592298),(2008,1144042963648503892),(2009,5071218966085360156933259036893352),(2011,140202699579566),(2016,77077802691065819533222057),(2018,2393579379407761440904856046477362),(2021,9371972915724689801316),(2023,15975745151330104803388),(2025,2048684320914489877800726166896681),(2026,64684615709838469648531521),(2028,631421359792812173850775642274),(2031,1121522214786900121),(2032,864791194214326296),(2034,1121522214786998425),(2035,4685864843628096430105),(2036,5608382203394773229621),(2037,9224435015574619766949),(2042,186922681409561),(2050,11437945201585510613076),(2057,572005537026654230),(2060,9261310487121687404713),(2063,1589840493289316374),(2065,574473698252265855907775398024),(2066,574473699912481836888856273032),(2067,9187541524128665608361),(2068,136902687924377),(2079,75264118804719400387395608),(2081,9187509997278986649769),(2082,63640522709741996829671390722728304722),(2083,138554371817629),(2086,292183471348514063905391525913),(2093,13577299093039891357737),(2094,911193388347269187059439149121),(2095,579416391760845112723389587550),(2096,579425460032473121775883632678),(2097,579425458704307548468393017382),(2099,911194599560746277256253186113),(2103,126457260343401),(2104,1121515067961434281),(2105,767580859511702828277870084118),(2106,75264118804708954893262984),(2107,864791194214498361),(2108,1121523864993865881),(2109,1121514518205505689),(2110,1121523864993964185),(2111,93700163600222567883661412),(2112,68915487089551256534630484),(2114,13423018073),(2125,9372081023009689075764),(2126,1121522215793533081),(2127,4612100385330925314068),(2137,13355938164705535516714),(2140,8634103157175159210048),(2144,76775423666717570975252678),(2165,1121523314298626201),(2166,68916151280446844412084308),(2170,75264192600716638376313001),(2177,574474000778877679640929181832),(2178,1126026914529992867),(2185,1135033562014990397),(2197,1121525515335098537),(2207,11806780997268815904830),(2208,819750801170038951),(2209,96722551936235436464341094),(2211,1661864000788701209),(2228,70126220802706440843501704)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1866953 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e9c39481b100e9 0x3684213847d026b 0x25434b80f31e46 0x1ca40a38151013a) (w 0x1e9c372873514f2 0x3ce5a88b131ece 0x11e42c985910fc5 0x255c1998a430c46)) (q (w 0x7404141458e7a 0x54e04e80268107 0x21d20aac7591121 0xbc47a041599eee) (w 0x5a62a0888a82c3 0x1fea0b6c541113d 0x47c05441778a7a 0x5a60b4884c823f))) (q (q (w 0x21a20bdc14b17d1 0x15e431886100ae 0x22fa0becc0910fd 0x22ec447885315ae) (w 0x5360a68b4682ff 0x33d20c0c2ab16d5 0x124c45e40b98172 0x63e3bb89b88307)) (q (w 0x30a0cecef105f5 0x8c64641a38b06 0x84c01540239c42 0x24e04986b88057) (w 0x6be148854b2031 0x222095c1ad0255 0x146c6454089813e 0x2b9204fcbb30ae6)))) (q (q (q (w 0x1cd403c41ad8816 0x2dbc2e740798ec2 0x239c0af83ed04ca 0x6c62a184c91326) (w 0x408a0d9c07d0145 0x7740e981d1137a 0x154414e81a50352 0x32d40fa41a5827e)) (q (w 0x16aa0dbcd4d08ce 0x13e40ec834b001e 0x38e411b8b5d204e 0xf406e80391a6a) (w 0xa7409f80a5034a 0x95a006c551001a 0x7f45268113000a 0xf414181a9204a))) (q (q (w 0x19742a8813f20f2 0x18f2002c29906ee 0x163402f40dd8e8e 0x14ec115874715a2) (w 0x7a02fc105067e 0x242dc401fa20a 0x1af45c2400996a2 0xf74313411394e6)) (q (w 0x6fe35180988353 0x7364618b991175 0x213a0e7c36d1555 0x2220e8c4591372) (w 0x22fa01ac035037e 0x11dc0f240898926 0x6fe15d8b39098a 0x9920eac49310a5))))) (q (q (q (q (w 0xf406b81d70ca2 0x57c1ad80872206 0x7662a582910b8e 0x25341d581bb0185) (w 0x15fc00385e90ac2 0x1e6c3b582c50112 0x81c1358b671a8a 0x1b6424881d90cd2)) (q (w 0x10458d89d50f32 0x1ae20edcb13005e 0x6e40eec131015e 0x13dc82383d9009e) (w 0x13042628b390d3e 0x1c31084710cfa 0x772027c1250112 0x13c66e85650376))) (q (q (w 0x35141038b6703b6 0x1e6c36c876b04d6 0x15fc16289d50f32 0x152c0b980411636) (w 0x19a40178089000e 0x13e2488b1303b2 0x4cc16381bb0d05 0xe6c0064133825e)) (q (w 0x152c34981d30d3e 0x6fe73a81be83a7 0x1c020862103a6 0x13c589802f0112) (w 0x74c09f81be83a7 0x22400380410c42 0x13e0278b13005e 0x362a099cfa10265)))) (q (q (q (w 0x6fe306850d1a0a 0x6f42f384af0621 0x195416e812f058e 0x22430e81bf0b5e) (w 0x130c0b984910266 0x19fc3cc876101ce 0x294404c86bb0f3e 0x136c31081cd0f36)) (q (w 0x13c0c180410a5e 0xb6a099cb130b16 0x3c409786210372 0x4cc33489bd1d7e) (w 0x5cc07380990d76 0x124c10c804f0306 0x26409280e68133 0x9a04cc04f0306))) (q (q (w 0x23ec3cc87570562 0x10404c8b1b0a5e 0x13da04cc04f0306 0x4c2097c4cb003a) (w 0x1dac85981bb0126 0x60c4eb81730f36 0x4940978089000e 0x13c04c8b390aa2)) (q (w 0x49409780890afe 0x26459c8551009e 0x62c71c84f88127 0x3e40d288ad0736) (w 0x154414e80a519ae 0x9e406484a6825f 0x4fc0974131820a 0x40a441d81311636)))))) (q (q (q (q (q (w 0x2bc444f83ab08e6 0x1ca4528876b151a 0x15fc4eb87990f36 0x60c02080070112) (w 0x1f2c02780991672 0x22b2097c6211cf2 0x19a465a844d1506 0x1e6439486d91a8a)) (q (w 0x13d458d833914a6 0x4bc265801d1426 0x1043108e790126 0x13c04c8b390aa2) (w 0x9dc253401d8926 0xb1c060404f83ee 0x2c6c7f2883b16d6 0x12bc3e5816d009e))) (q (q (w 0x19fc2f18f110926 0x290c3cd879f14a2 0x740ea81f7000e 0x11fc044857f0082) (w 0x1d0c6848622809f 0x2a7c262877312ae 0x2242bf804f1672 0x740ea8041000e)) (q (w 0x12bc15d8310809f 0x29cc2d7865505ba 0x1e7c528867f153e 0x14f423f86230f36) (w 0x7dc2488b390b16 0x1874020801d03aa 0x189a044cb13009e 0x3e32049c6f712ae)))) (q (q (q (w 0x3f6419c8955001e 0x12b445684a31506 0x1ca40fb80930622 0x62458d80890996) (w 0x1874248865505ba 0x7543108e79009e 0xaec5898041003a 0x2a9431340998082)) (q (w 0x20ec7f2889f156a 0xaec0fb80930f8e 0x39e4044804103aa 0x7404c85af0c42) (w 0x179425783148113 0x1e6c3cf8a510cfe 0x2c6c162827714a6 0x16bc2dd82a10112))) (q (q (w 0x7dc3108e790132 0x10400e81d51626 0x4da00ec493009e 0x124c3e586230b26) (w 0x7623f801d0f32 0x7600e865b1625 0x702027c2b71871 0xcec06140898af6)) (q (w 0x72c6a185768127 0x242416d876f0b82 0x26f411980f11cfe 0x2662fe820d0c3a) (w 0x2061c1e32281 0x1e1431f40f182f2 0x2dcc474849106ae 0x4c61aa8b48825f))))) (q (q (q (q (w 0x1a08dc0af0235 0x1052099c5af047e 0x43e39986ef021e 0x158a047c08f0cc1) (w 0x248c095c5610256 0x344423e8fc4826f 0x421441b8839107a 0x11f41a78a808317)) (q (w 0x20c4432886710d6 0xbb40d7801e8373 0x10444a38092803f 0x24843a482b90e52) (w 0xb7c23e84030456 0x3f12049d0851abe 0x195c5a841af8c1a 0x29440038ab48377))) (q (q (w 0x196c0cf8952837b 0x11b41ad41bf851a 0x118c047406f80de 0x153c30e8082811f) (w 0x1d2416481188107 0x9bc20d87cb0f7a 0x72e10384851222 0x72c41d812313b5)) (q (w 0x1d1c0144123890a 0x48c040883b19fa 0x3744e54029890a 0x20cc43e800b19fa) (w 0xa626d84850052 0x218467e87331905 0xb2a06ec83110d2 0x48e07c8a4d069a)))) (q (q (q (w 0x1324091802901b9 0x2c45f40dd85fe 0x132c5158f370afe 0x136c5a884850052) (w 0x41146c740299532 0x13042658a2b1e6e 0x33fc0cb4123890a 0x37453c80290246)) (q (w 0x1134231801d1532 0x121417f80f10546 0x19847ef855516a2 0x188433040298c42) (w 0x1cd44ab804281bb 0x21f2021c7a70f4a 0x2bf4575887f06fa 0x10c54c8b51092a))) (q (q (w 0x3741518a0f1c92 0x40a4014855516a2 0xf3a021c0010053 0x3142dc40dd823a) (w 0x10c0148b510c42 0x462021c621011e 0x66437781c30e8e 0x2044b48bc11baa)) (q (w 0x121428b816b08ba 0x3bbc10384950806 0x3045f940f18c42 0x164c2c887ab0026) (w 0x53410087cf0c7e 0x9b460c81f90b6a 0x81c07880bb011a 0x40628eef2136))))))) (q (q (q (q (q (q (w 0x125473d8621090a 0x4e014804316a2 0x255c3a68a05006d 0xa624287a50f56) (w 0x1e743a68a051abd 0xde5a88495090a 0x7145cc8c611849 0xdc24286270c46)) (q (w 0x1f0405840138026 0x2d4424a80a915d6 0x106400a8144806f 0x12542018621090a) (w 0x1e9c39487a516a2 0x28141a14043806e 0x10c00c80470e0e 0x1eac3a6801309b6))) (q (q (w 0x11e41df8627038a 0x188c24a84030e7a 0x2d4401b87a512ae 0x28144324013890a) (w 0x2d4402c84951fea 0x1d343cc8729006f 0x25ec2b340438f3a 0x10c0748467213a)) (q (w 0x10e5a8879d0e9a 0x22840508b7b118d 0x3a4233804b213a 0x4c3108b51090a) (w 0x1ca45bd80ac808f 0x100c2428a050e92 0x3fd2025cb51092a 0x20dc30285b513b2)))) (q (q (q (w 0x125402588a310ca 0x61402180470966 0x18842428291188e 0x1982021c01316a2) (w 0x203c023c621037e 0x12e0218013090a 0x189c0258c8f2225 0x10c5a88621090a)) (q (w 0x231c2c58e1e8097 0x181442b886d1696 0xa4c10e852d1656 0x181451b405996a2) (w 0x12545028059015a 0x4c5a884850806 0x1e6439487570086 0x1e743a687930cda))) (q (q (w 0x20441b40438096 0x23c01b405990ca 0x1ca43a6804301d2 0x188402587990f3a) (w 0x2d4201bc013090a 0x174c0ba4043892a 0xb7418b86450d4e 0x35433084b51b2a)) (q (w 0x421402180470052 0x12146ad80e9011e 0xa241068b510c42 0x27a023c013006e) (w 0x129436984431a16 0x26a427381cf05ce 0xa240118149032a 0x50427784f10c3e))))) (q (q (q (q (w 0x139c69e81490c06 0x155c33083b71a8e 0x3140cf801b1352 0x8e144820d0c42) (w 0x11aa002c0050019 0x311c002856716f6 0xa2402384950046 0x2d443108485006e)) (q (w 0x1e1c7c840058026 0x18842b3802908d6 0x43c36d400d890a 0x358416e8961012a) (w 0x29e40098b51090a 0x2ffc3108f81089e 0x113c00690290a2e 0x7424286211f02))) (q (q (w 0x365a88005152e 0x32d46d6844d0245 0x86400e800d0aa2 0x2d4454b80130512) (w 0x2812006c00514f2 0x228c45e8095203e 0x18fc16e85b512c2 0x6a2011ca971ac2)) (q (w 0x1e9c3d281b512ae 0x8c00e8013090a 0x1884242800d018a 0x4c002801d16a2) (w 0x190c2f58100801b 0x2c444b082dd1322 0x83421a846d12a6 0x222011cf230512)))) (q (q (q (w 0x255c20886230672 0x28143a487470e52 0x17ac3038101113e 0xa65a88621090a) (w 0x25541f980d51359 0x127c1d9836f07e2 0x1b4c07181651eda 0xb742d780f512c2)) (q (w 0x8c01486430c7e 0x83400e8b51090a 0x3c8c00680130512 0x8e0028621018a) (w 0xad4353807f1aed 0x1e9439489570c4e 0x31479180230f4e 0x140098621090a))) (q (q (w 0x152c18b804c8047 0x3401186611bea 0x1912006c0130c42 0x13443c980070cda) (w 0xb9c0688aa9101e 0x8e2a5815f05ba 0x29c06b91691b3d 0x17fc0488aa900de)) (q (w 0x198401186df04ca 0xa44635815f0a96 0x2caa011cb510c42 0xa3430b844d0052) (w 0x34242801d0046 0x22014c013000a 0x7401180290002 0x1884002800d090a)))))) (q (q (q (q (q (w 0x2631086610026 0x188400485430b71 0x1400e800d0046 0x262428b510026) (w 0x132c2a8844d19fd 0x3c747618b2b02f2 0x2d4454b800d090a 0x255c002800914f2)) (q (w 0x3fd408440238f4a 0x2c5c3cc87290e6a 0x188484d8f81089e 0xa65a88a970472) (w 0x16d44518d4d0159 0x1e74394874d140a 0x18fc5de8b170f32 0x29e45a88a97090a))) (q (q (w 0x7400680090052 0xa40118013000a 0x1400e800d0012 0x3a425940058026) (w 0x1c45b9400985da 0x6e4431400d91d2 0x20ec6a6889e8027 0x182c81f88a28047)) (q (w 0x61c44740298046 0x52412e844a806f 0x11e0b083cd06e6 0x258436980031b01) (w 0xe144820d0012 0xc0b085c5008d 0x3f02001cddd1f6e 0xdac28184430c9e)))) (q (q (q (w 0x2132023c54b08c6 0x2f8a025c82f0e2a 0x12d44cc83f313c2 0x3aec452404d9c92) (w 0x1be43c88a3109e 0x6600c80150831 0x100c3cc8729004e 0x2fb415d84850c4e)) (q (w 0x341a002c0050cb6 0x4ec5718ccf00fe 0x21a45f5885280e3 0x224a044c6071b36) (w 0x236445888f07ce 0x2232047c9430a41 0x6dc737409f800a 0xfe45b040a1952e))) (q (q (w 0x22c422d847d092a 0xbfc7f280a11146 0x151c43840a991a6 0x2b64428843116a) (w 0x12f2062c20d121d 0xfa461f40d18182 0x3562bb85711de2 0x88c0028ee10159)) (q (w 0xe7a056c24d124e 0xa1c1068011016e 0x2de10680da8023 0x89a06dc1370ee1) (w 0x1ad200ac015002e 0x13200bc5490012 0x1cd43a689e50672 0x272c3d387ab0e52))))) (q (q (q (q (w 0x13623e8e490c0e 0x2664600802d1079 0x1554507844d0972 0x1254148902920e2) (w 0x38e5a8860508fa 0x2d7c2da8b59113d 0xc8441b40f188fa 0x181424a8b5f10ca)) (q (w 0x48441c40f58806 0x4064468851113a 0x227a047c08f1321 0x22ec45680631cbe) (w 0x4661ab81328213 0x1cd433685210c7e 0x47630387490e8a 0x136026847d1331))) (q (q (w 0x1cd43a6897d1331 0x2152090c7a70f56 0x48e0bb88c70a6e 0x1ea435b8a5120cd) (w 0x3d148319061135e 0x4de0918b51000e 0x4ee4298ab5113d 0x1140a380690855)) (q (w 0x1ca435686e50e6a 0x3d9c724824d0f4e 0x2d4460d860901e6 0x11627f8b1314f2) (w 0x3f2034c47d1119 0x219c1038d31008a 0x1b940a8809d08fa 0x1a44dd87a70e6a)))) (q (q (q (w 0x306c53c860f16a2 0x26a022c17300c6 0x41cc56e80850d3a 0x2fda042c88d10ce) (w 0x3ce25a84b907f2 0xf7c42941418e8e 0x1d7444e4145905e 0x22c47318851111a)) (q (w 0x66c5198de0828f 0x1408088b08293 0x4068428c210666 0x3bf2064c0c91365) (w 0x82c65f8b49171a 0x421401a414d9836 0x2a1460d81f51072 0x257c3cc86ad0dca))) (q (q (w 0x2234428889d08fe 0x308201ac005083a 0xaec5a881518cae 0x7dc6e387c705c2) (w 0x18142da89aa82c3 0x125423e8b5e82d7 0x3620bac605111a 0x54206cc1270602)) (q (w 0x195c080409f813e 0x193c0b7412783ea 0x152c043803d03b2 0x331408f87b882df) (w 0x1d3433f8835105e 0x1eb404e8ab9012e 0x306c54d81310f56 0x9a414e829f0512)))))))) (q (q (q (q (q (q (q (w 0x2d443038493083a 0x3fac16889bc812f 0xcc2cf833511fe 0xa7c4b987f50116) (w 0x17e42fe820d21d6 0x1844860417785da 0x197c17d83571f32 0x24f44b0852102ce)) (q (w 0x2d643d380950e6a 0x6c0bb80071396 0xa7c2fe840b05da 0x2d4420e90eb1e46) (w 0x2af401941798cae 0x3e6407b861101c2 0xbec00d83570b9e 0x14840b281670cbe))) (q (q (w 0x1cd449e89611bde 0x272c5ac87a7012a 0x43ac791829f000e 0x243a019cb51083a) (w 0x8340bc80330c36 0x11f47ae40338cae 0x404a070c4bd0972 0x2d440198af502a6)) (q (w 0x10748758f230cae 0x5f43878e828067 0x213c0c0888a81ef 0x1fc07b8cbb067e) (w 0x1cd433f89db1506 0x3cc3a487510e52 0x11b466a90ed08fa 0x10740198e490926)))) (q (q (q (w 0x185c32b809681ef 0x13408c842682a7 0x1074303810f023a 0x6ec23e85490926) (w 0x10740198e4914f2 0x27e439e810c809b 0x2f404e87a502c6 0x43c64e863f1836)) (q (w 0x195c5a883c70c0e 0x18401d83950266 0x124c27f847d009a 0x10740198e4914f2) (w 0x3dc2a4815306f6 0xf1c05f8850809b 0xa2432b8b51165e 0x20e44468a3d1836))) (q (q (w 0x29e424980f7009a 0x13620e80331c92 0x195c04b80f90001 0x54c236805305a6) (w 0x1342a184c90b46 0x4012000c41d0066 0x43ac3308f0302de 0x1d3433f8c59113a)) (q (w 0x1e643ce879f0dca 0x1444682bb12be 0x10740008c210666 0x308400288ad0003) (w 0x249a019d0eb05ea 0x13661080051aa6 0x306c025866312bd 0x14e610847f0742))))) (q (q (q (q (w 0x41f4001c0030cc1 0x354c83b8dea80c3 0x41f4030888d1072 0x277a030cc21000a) (w 0x1423f88af0b16 0x1842a585431842 0x25c6ae8002812f 0xcc030854b0036)) (q (w 0x46108005115a 0x6e32b80428007 0x335423680390212 0x2f32019c0010006) (w 0x19fc5ec8039823e 0x26ec3d587ad0e9a 0xe2021c273020a 0x1254021403984e6))) (q (q (w 0x43ac1e3883b1836 0x195c2268b510066 0xc3e5829d19aa 0x2d4a019c001111e) (w 0x223c0fb863b1532 0x25cc68688ba8087 0x227c45689ab000e 0x2a64021883b21d6)) (q (w 0xc01988531836 0x10e000888f0c76 0x186c062820f02ed 0x186875813b000e) (w 0x274c2f485af1355 0x3141ff817705b2 0xcfc527861b06ae 0x227c14488bb087e)))) (q (q (q (w 0x3c8c456885302da 0x1dd4534877321d6 0x223c019804300c2 0x1c9a04bc0010006) (w 0x150c5b780071626 0x1843b8866d012e 0x4001888f21d6 0x10e021863b0066)) (q (w 0x1d3445680631419 0x20ec6e38b130dfa 0x223c31d82e10086 0x6ec000803310a6) (w 0x15f482f40018006 0x390c1fc85e51016 0x2242019c6d703a2 0x1c9c41a888b1cc2))) (q (q (w 0x11f407987450cda 0x195c5a8849521da 0x400182f5210a 0x18623e80f28087) (w 0x95404a844b0922 0x634372874d20ee 0x52c1b887a70f56 0x37a41028b5d11fa)) (q (w 0x180c60d8af516a2 0x644259802f2256 0x186c021829d0a96 0xbd401e908509a2) (w 0x20e2017c0010006 0x384079810508fa 0x23f424a87ab0e9a 0x195c60d90b916a2)))))) (q (q (q (q (q (w 0x421414e81910966 0xc017800105ea 0x19143d080328087 0x42e45a882e1092a) (w 0xbd401780430cae 0x25ea017c0010006 0xce5608e4308fa 0x281400c811b1141)) (q (w 0x214200cc4950806 0x10e446889d1356 0x744021847d0031 0x1eac3948a510e9a) (w 0x182447e87a70f52 0x14b432b8c1b16a2 0x41f4875894501d2 0x660008003005e))) (q (q (w 0x1eac3a680610085 0xbe24a90850c7e 0x223441c8d011139 0x1ca43648025082e) (w 0x1c9c0344025a10a 0x943a487a701e6 0x1a9c0e0807f0672 0x34c319862f024a)) (q (w 0xbc2f586091836 0x1db430c8b51092a 0x15a417a9085183a 0x1f42a184c920fa) (w 0x6600080030032 0xdcc5ae80dd007d 0x186c09983190a4a 0x16bc00384d10fba)))) (q (q (q (w 0x3a3476d8578804b 0x2bac03f83a91836 0x1cf4336841508f2 0x1d243a387450e52) (w 0x43b423e840301e6 0x184c8428b51092a 0x8430d854b0c22 0x16bc00384d10fba)) (q (w 0xc0008019004a 0x8ba01fc0030cae 0xacc70182b516ba 0x82c0d580c30392) (w 0x22c03540619836 0x1846d580498092 0x125454d87a50de2 0x306c57a8b510c12))) (q (q (w 0x150c14f80e90cae 0x1344012854b007e 0x400c85af000e 0x1afc15940018006) (w 0x22c2001c1ab0392 0x2ab40014019a102 0x4442b7857707de 0x11e40b183a90982)) (q (w 0x167c00c847d0806 0x1e94378873d0092 0x186c105849515ee 0x198460d8af50aae) (w 0x483e84670b1e 0x392001cb51053e 0x25403f810308d2 0x404c4ed84b91ea2))))) (q (q (q (q (w 0x4e4227847d140a 0x1b943a681630032 0x1eac53c8b130e52 0x2d4414f8d610f4e) (w 0x306c00080031c9e 0x28a4446401995ea 0x966108333000a 0x31d40ca8e710da5)) (q (w 0x3ecc0d6859f0bfa 0x2c4c012861b0092 0x40018e4f0032 0x11aa001cb51053e) (w 0x36847c3847d005a 0x3c5c08487a70e6a 0x3c8c7278b51092a 0x40a42c7801994f2))) (q (q (w 0x130c450403f8002 0x50c23e8a0508d6 0x58c2018a7c8093 0x2bdc3d5874d0092) (w 0x40a424a803f1836 0xe5a880010006 0x352c69d816b1aad 0x3a9c0084061852e)) (q (w 0x1c423c8f510752 0x186c14f847d140a 0x1cf43d386e50e52 0x3c5c3d5874d0f4a) (w 0x409c03080a1092a 0xc7f284cb001e 0x10a030c00116a2 0x3f9403088b10b6a)))) (q (q (q (w 0x3c8138b510142 0x9400184cb0002 0x2d4400180a1092a 0x165406440038002) (w 0x29445781430b16 0x41f423380350a5a 0x1cd45288db9115a 0x257c3cc879b0eae)) (q (w 0x22c444687c9113a 0x46108333000a 0x22c458c82ee801f 0xc32b800e804b) (w 0x49404c8720801f 0x22bc2c580e713be 0x30646108333000a 0x3c11290290cae))) (q (q (w 0xe001829f0002 0xe840a689fd15ed 0x12e2007cb5115ea 0x20e40828e49003a) (w 0x22344af879d0e9a 0x311c7814061800a 0x257c3cf867f00c2 0xccc002888d0576)) (q (w 0x1b4588406b9842 0x195c05b8fb30166 0x186c1068c4706ee 0xc000828900d6) (w 0x1762a7805c80db 0x1960d680651f65 0x392464e80630241 0x15e2038c7a70e6a))))))) (q (q (q (q (q (q (w 0x2ecc06a859d1a86 0x186c2fe8073027a 0xd1c49588b080e7 0x1adc457408b88fa) (w 0x22c4cc84151162 0x1cc30184d900fe 0x56c32f819d05f6 0x25436089610296)) (q (w 0x1ca43b0874d00e2 0x2c4c78b87a70f56 0x19432b8b511c9e 0x1b453c8e4900ba) (w 0x4001806b0c36 0x2d82032c20d0512 0x22c44468f5d0c0a 0x1eac3a680f280db))) (q (q (w 0x1b423586051e2e 0x1b65a88495210a 0x41407089890c85 0x22c441c82e10c0a) (w 0x1254842847d00d2 0x27046c9807a80e3 0x2dc0ca81010042 0xc2658d472086)) (q (w 0x19410682890002 0x2d44038806c80e7 0x1c632b833280db 0x3d743ce874d1c95) (w 0x3e5c4468839113a 0x1c432b8c21000a 0x4001807300da 0x1483b406580ca)))) (q (q (q (w 0x306a026cc21009a 0x18340c540718126 0x1c453e4073907e 0x19460d820b00e6) (w 0x2242038c0010006 0x1c4449888b035e 0x42140328c1b0416 0x29f4201847d0006)) (q (w 0x2c4c00740718002 0x13401090750cae 0xc01e800100ca 0x130c783400f80e2) (w 0x2c4c0b18f59021e 0x311c724865716a2 0x41dc1d0847d0806 0x13402e8c1b04d2))) (q (q (w 0x4007800300ca 0x251c03381708043 0x190c3d387290dca 0x2d4457a8e7b092a) (w 0x1940268c1b0cae 0x1c600080210006 0x20bc30684c3166d 0x25ac41f883d1fc2)) (q (w 0x100c038844d08ba 0x194026805d1836 0x84000800f0006 0x21447678f8e80e3) (w 0xc6c456846312d6 0x20e46a981430c1a 0x8403888b1111a 0x82c026800f00ba))))) (q (q (q (q (w 0x400180651836 0x1c0918a068007 0x1b9c3b1800f93e2 0x82c0018001022e) (w 0x21446a983a11836 0x29e458c82028043 0x25ac6238839089a 0xc0008021053a)) (q (w 0x2542828cda8043 0x2d6411d82e10c8e 0x22b458c8b511f62 0x22bc035844d0cae) (w 0x25ac62388b3111a 0x83414480030002 0x29640b040218042 0x1c2be8a9f00bb))) (q (q (w 0x223441c88af10a2 0x8601080031166 0x137c1ab8463145d 0x287c0a2857d0bba) (w 0x48c0078fa720fe 0x1a5c3ba80070076 0x1a2c3b1868f0ea6 0x17d4375877f0e72)) (q (w 0x183400089f10416 0x8420180031836 0x195c0188b50801f 0x1e9c007829d188e) (w 0x306c105860d0d2e 0x1c201800113e2 0xc01080051842 0x1eac3a680e2801f)))) (q (q (q (w 0x393c5a88f170f4e 0x462386571626 0xc614480051842 0x1e9c3ab8695004d) (w 0x2d4424a86051e2e 0x34940158657141e 0x83401880b71622 0x14610800f0512)) (q (w 0x4172007c0010042 0x2344449800700ba 0x231c00088570006 0x15f406340218002) (w 0x11f45068745000e 0x311c4588d570306 0x224c4f882890042 0x234441f88c70fa2))) (q (q (w 0x860008003001e 0x311c6ab86591179 0x416a015c20b053a 0x215c4688007228e) (w 0x306c79282730056 0x224c463883f0042 0xc00089f1001e 0x860008c18801f)) (q (w 0x12c02981491129 0xae1d08c1b1842 0xc01586570145 0x1aa015c021001e) (w 0xa7407c813f09fa 0x1aa018c00f0a9e 0xc401582890326 0x181460c400f801e)))))) (q (q (q (q (q (w 0x432b8b51005e 0xae0018007001e 0x16a017c457106d 0x3c001800120de) (w 0xae0158c21000a 0x692018c461113d 0x3c01e855119ae 0x1eba015c02b053a)) (q (w 0x1a444a88910afa 0x224c445888d052e 0xf600281508077 0xac000800f00da) (w 0x14c42be818e8097 0x22cc41c88af1c96 0x12c458889d1eba 0xac842803b000e))) (q (q (w 0x12e0008003001e 0x14c42be80db01d5 0x22c444e88b30f92 0xec025847d068e) (w 0x27c4003800f210a 0x3e001802b0002 0x39d40028f6f1139 0x306a015c0071842)) (q (w 0x2d4401f80b502c6 0x352c00189f1001e 0xc01586570002 0x28c43a680328077) (w 0x12543938c1b0f56 0x42e432b8b51007e 0xfe4001802b000e 0x14b42a8800f0076)))) (q (q (q (w 0x224c0ba81ba8057 0x68c09540338002 0x1dcc00887430772 0x22fc09d85c9098e) (w 0x1c07788530f96 0xcc01585570006 0x453c800f004a 0x2d4460581468067)) (q (w 0x7d432b8c1b1cf6 0x1c00780210066 0x4015852d0006 0x336c04a80f08043) (w 0x1ccc0658e248067 0x128c6468095171e 0x124c0198b510c32 0x440118f230772))) (q (q (w 0x1bc10681f50052 0x22743e288a51a96 0xa7c05d80211146 0x136c2968003001e) (w 0x46000802b0aae 0x44610800500b5 0xc000852d0056 0x69c065841e8023)) (q (w 0xfdc04e889f0e52 0x3c426d8b5f0f4e 0x23405482e116c2 0x645898e4f0c7e) (w 0x14610865716a2 0x4483e80251e46 0x40018007001e 0x22b458c8b4e8023))))) (q (q (q (q (w 0x6644e8f2314f2 0x10c05c85511581 0x195c5a8858f1cde 0x398c29a801920fa) (w 0xccc458889d1166 0x3c000801108fa 0x90a008c003000e 0x214432b8b51092a)) (q (w 0x223402d88af1582 0x40a41128003000e 0x4423486170a5a 0x66000800f053e) (w 0x25416e86db02fd 0x1e9c49e86d30e6a 0x4dc7278f450296 0x12540b18c1b0b1e))) (q (q (w 0x100c610865716a2 0xc4f88019000a 0x44814829f044a 0xba000c00f0002) (w 0xc441d400388aa 0x3a6c5f540038006 0x21a444788531176 0x4540338156801f)) (q (w 0x1b243a6812317b2 0x2dac4c386f90dfa 0xadc249810508ae 0x195c3da8c208023) (w 0x20fc7858fe68033 0x332010c893117a 0x5740a04025970e 0x195c610801d08fe)))) (q (q (q (w 0xb845aa40038006 0xa442a583a2803b 0x40a423e851c8053 0x254014886d0436) (w 0xd5c39a874d0db6 0x2cac0d387a70f56 0x2d4430382e1144e 0x2c6c434886710c6)) (q (w 0x1461086570002 0x87a015c00110ce 0x1b6420881c70d4a 0xbe15b82090e52) (w 0x20ec4478081009d 0x130487a40318412 0x157c6cd8091209a 0xac1048001106a))) (q (q (w 0xce5a88a790a92 0x190c047813512c9 0x358c17086070f76 0x2d44589803300aa) (w 0xac10480010cae 0x1846108e4914f2 0x21c7e740338e3a 0x7425c8b510ea2)) (q (w 0x2c6441c82b7020a 0xac019888d115a 0xce38e8e490a92 0x20e415b801d0375) (w 0x11f4199806900c6 0x76015871d0066 0xce4468fe91159 0x2cac2af86071fa9))))))))) (q (q (q (q (q (q (q (w 0x308432b800116a2 0x74236835b000a 0x150c0a781bc8077 0x214c44f800f0df6) (w 0x2cac2af86070112 0x2e2a007cb510002 0x6c455480d7014e 0x57c2a582930992)) (q (w 0x23c084403f86b6 0x9941ab82dd1626 0xfc00f80d70052 0x152c0af835b03ae) (w 0xa4c01e8b51001e 0x40028c210076 0x92007c01d1e46 0xfc52888af0a76))) (q (q (w 0x289c0eb87a90b5e 0x2cbc08386611efa 0x1f24446802b16a2 0x22b4249801d113a) (w 0x3c8c0158019001e 0x22b4249801d1eba 0xc5a84019801e 0x7400780190066)) (q (w 0x20c19440038056 0x1bdc44e8729181a 0x445b583b10df2 0x20e442882b70c16) (w 0x82444688ad1162 0xf4000832514f2 0x1d2406f80d0801f 0x4143458697122e)))) (q (q (q (w 0x20e40a188af0c16 0x124c01e87c91162 0x39240018a790412 0x9e401840118056) (w 0x4441d88ad00c6 0x467248a790056 0xdc44884c32099 0x224c41a888d00d2)) (q (w 0x29e401582090022 0x195c03540118006 0xa440088cb508da 0x3e001802b001e) (w 0x27426180751331 0x1eac09086970e9a 0x3c5c010847d0f4e 0x2d447278b130066))) (q (q (w 0x29e40158209001e 0x2a007ce490006 0x6ec23e8f17005a 0x1461080030926) (w 0x8c814895c8017 0xc53c8001113e 0x2d7a008c00f0176 0x4432b8b511626)) (q (w 0x14610847d0016 0x393a005c0031832 0x14610800b0cae 0x25fc0dd400b8006) (w 0x22c41a084550666 0x35348148cf88023 0x2c643058011113a 0x3c00588ad1162))))) (q (q (q (q (w 0xe000800314f2 0x308402d80831f05 0x219c446885104ee 0x214429b86570002) (w 0x118c8388ec50017 0x13fc0018001113a 0xa44623889c801f 0x49c00140118006)) (q (w 0x2d44008800b0033 0x2e00784ff0c0a 0x2c1bd84ff0031 0x3e00084ff0216) (w 0x6dc233812f115d 0x22342da83031072 0x6145a8860510ce 0xc000800b06f6))) (q (q (w 0x2ac233800c8023 0x1d1c725400d8522 0x195c610833302ba 0x3c008800d1072) (w 0x13fc1bd8001030a 0x223400583f90006 0x16fa005c00110ce 0x29a452881c70992)) (q (w 0x1be437d86c90db2 0x3c0c428889d1eba 0x5c41c9085064a 0x82415b80e90012) (w 0x2c433888d1162 0x20ba005c0030002 0x1dd40408059156a 0x421415b802f1872)))) (q (q (q (w 0xfe406c400f8412 0x21340b48dd50e56 0x3c41a828b1116 0xc9484282091782) (w 0x3e23e84030002 0x2194424843b1061 0x4214000800f10c6 0x30844b980070a86)) (q (w 0x2c00b847d000a 0x1e00180e90012 0x100c23e801b0641 0xc00b80051842) (w 0x46c089400f8016 0x20bc41b8cbb07f2 0x2f040078835107a 0x1b5c19290850412))) (q (q (w 0x3a40048017000e 0x1c00980010006 0xc00b80e90002 0x1c32b806c800f) (w 0x14610800300fa 0x4bc45040098016 0x11ac30285b516be 0x2dcc006849116a2)) (q (w 0x308403e800908ce 0x2c003847d000a 0x260018001030a 0x7d407a812716a1) (w 0xc00080091832 0x26005800708fa 0x3f4a006c03d0015 0x3c2c15b827703ee)))))) (q (q (q (q (q (w 0x21b444988c710ae 0x2cac0d985ed0c0a 0x118c838800d16a2 0x1461080070012) (w 0xe00080030016 0x16d426184030c91 0x1eb433f9143227e 0x2bd46b9849515ee)) (q (w 0xc60d8b510c12 0xc146b740078002 0x1cfc04a8491052e 0x130407684430952) (w 0x35cc07f836b0a06 0x9342aa8af508c6 0x2d443048b2b20f6 0x2600180011836))) (q (q (w 0x1c05681b31f95 0x4595907b0012 0x306c5a8860915ea 0x21411040078006) (w 0x219c446860d04d6 0x1b9433f8d531162 0x104c3cc879f0db2 0x31b461080051d6e)) (q (w 0xc6b98c1b008e 0x1c31d841d0002 0x219c0c488508013 0xb7c000800508fe) (w 0x544005c0031836 0x1c04f8009000e 0x195c4a2804c800f 0x1bdc04240098006)))) (q (q (q (w 0x9ac0ae80fb0dc6 0x3adc433888d0f92 0x10740008d73000a 0x306c5a8860915ea) (w 0xc0c41c400d8006 0x3e3048867111a 0x42143c18cbb13f1 0x2514007807d1f96)) (q (w 0x2d4457a800d1842 0xc60d80070012 0x296401c40118002 0x20c402f84830252) (w 0x421400887bf10ca 0x2514007807d1f96 0x245a8800d1842 0x40018c1b000e))) (q (q (w 0x2a740bd81708023 0x2d44304866d1202 0x1da009c0031836 0x34e424180af057a) (w 0x4c39286d5172e 0x443e18863106a 0x25141268fcb001e 0x2d440068c2100fa)) (q (w 0xc60d854b0012 0x2232004c0070002 0x195c61080050016 0x2d42006c0090017) (w 0xc60d80011a5e 0x3064004800d001f 0x350415880668013 0x14b4024850d0d2e))))) (q (q (q (q (w 0x41e43ab87610e9a 0x2bdc2da87a70f56 0x2d440368b2b092a 0x183400380011ae6) (w 0x2427f80031836 0x1b9433f8084801b 0x22343cc879f213e 0x3adc2098d5310ce)) (q (w 0x46108333000a 0xc60d860d083a 0x3600686570012 0x24003803502a1) (w 0x1f483c804c800f 0x3600680030aa2 0x183400680071655 0xc60d80010012))) (q (q (w 0x26005800e800f 0x219a005c0cf01f9 0x40a443283f916c6 0xb7c0048d730b86) (w 0x1c43480031836 0xf4433400d8002 0x2b84436400f8002 0x219c5ad821b17c6)) (q (w 0x1e9c814814b0e6a 0x2d440ac80571402 0x35cc006886b001e 0x21a43078b1b0012) (w 0xc60d8001000e 0x2d4423e8b60801b 0x219c0028c210cae 0x40a443283f908aa)))) (q (q (q (w 0x2c6c307800d1d0e 0xc60d800110d2 0x286a006c009000e 0x154415381a1024a) (w 0x3924200800a801f 0x2e12387a70066 0x52c18681f1001e 0x27450086d90cfe)) (q (w 0x91c09887a70f5a 0x1c0008d730926 0xadc16f800902e6 0xc60d800d04d6) (w 0x3c33f8c9e8023 0x1c57581ed0f5a 0x4415b82df0012 0x1b9462a814b0db2))) (q (q (w 0x3413580011ae6 0x2bac3d380031836 0x3e0018c1b092a 0x228407e85b500f1) (w 0x280441e87a72052 0x30bc3e78155048e 0x1c0008d731176 0x34135800902e6)) (q (w 0x3e00780031836 0x394226804516c1 0x18ec0048007054e 0x254110807f0c12) (w 0x35cc06084931692 0x286c09686e50002 0x40c36c8015001e 0x91c3d6867f12e2))))))) (q (q (q (w 0x306c006826b056e 0x1c249800b0006 0x315400a800902e6 0x1b6437280011ae6) (w 0xc60d826b056e 0x2c4350400b801a 0x5457589310136 0xadc36c82df0c12)) (q (w 0x3413586e51692 0x125400580031836 0x2c3d386708017 0x2e0018c1b0c12) (w 0xadc3cc841302a1 0x2e0058b51001a 0xadc36c8015004d 0x306c006826b0016))) (q (q (w 0x3604f800b8006 0x115425e80bb00a1 0x40a444583f90082 0x91c3d5874d0012) (w 0x2c447800d16a2 0x260018c1b000e 0x306c446847d1221 0x1c020888f10c6)) (w 0x2441a80030002 0x197461040018016 0x1f5c53e8001000a 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z869 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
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
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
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
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u45 (R u29 Z3124 29) 45) 57)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1866953 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3968,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,(R Z1213 u120 120),(R u57 Z2067 57),(R u121 Z2944 121)⟩,⟨⟨Z437,Z4071,Z437,Z437⟩,(R Z1399 u60 60),(R u45 Z2335 45),Z3341⟩,⟨(R Z735 u77 77),Z1590,Z2595,Z3620⟩,⟨Z975,Z1820,(R u56 Z2756 56),Z3835⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4001,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1292 u58 58),Z2181,Z3158⟩,⟨⟨Z501,Z4106,Z501,Z501⟩,Z1418,(R (R Z2430 u109 109) u112 112),Z3424⟩,⟨(R u65 Z835 65),(R u128 Z1629 128),Z2639,Z3665⟩,⟨Z999,Z1848,Z2796,Z3880⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4027,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1332,Z2214,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z533,(R Z4129 u60 60),Z533,Z533⟩,(R u29 Z1490 29),Z2488,Z3501⟩,⟨Z889,Z1710,(R u56 Z2666 56),Z3737⟩,⟨(R u6 Z1074 6),(R u6 Z1918 6),Z2846,Z3909⟩⟩,⟨⟨⟨Z315,Z4048,Z315,Z315⟩,(R Z1371 u123 123),(R u48 Z2241 48),(R u128 (R (R Z3314 u112 112) u120 120) 128)⟩,⟨⟨Z574,(R Z4166 u60 60),Z574,Z574⟩,(R u29 Z1538 29),(R Z2563 u58 58),Z3572⟩,⟨Z935,Z1773,(R Z2721 u61 61),Z3787⟩,⟨(R u71 Z1146 71),(R u71 Z1993 71),(R u56 Z2882 56),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3975,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 (R u29 Z1223 29) 57),(R u121 Z2106 121),(R u57 Z3012 57)⟩,⟨⟨Z453,Z4076,Z453,Z453⟩,Z1405,Z2346,Z3375⟩,⟨Z768,Z1601,Z2613,Z3642⟩,⟨Z979,Z1825,Z2762,Z3841⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4011,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1303,Z2192,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z507,Z4111,Z507,Z507⟩,Z1422,(R u48 Z2439 48),Z3432⟩,⟨Z858,(R u65 Z1673 65),(R Z2645 u123 123),Z3710⟩,⟨Z1003,Z1852,(R Z2802 u120 120),Z3884⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4032,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1342,(R Z2221 u123 123),(R Z3237 u61 61)⟩,⟨⟨Z550,Z4148,Z550,Z550⟩,Z1499,(R u121 Z2516 121),Z3510⟩,⟨Z896,Z1722,Z2681,Z3760⟩,⟨(R u70 Z1089 70),(R u70 Z1935 70),(R Z2853 u120 120),(R Z3917 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4053,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1375,Z2269,Z3320⟩,⟨Z578,Z1566,Z2570,Z3578⟩,⟨Z945,Z1778,Z2729,Z3803⟩,⟨(R u71 Z1153 71),(R u71 Z2000 71),(R u57 Z2920 57),Z3943⟩⟩⟩,⟨⟨⟨⟨Z35,Z3979,Z35,Z35⟩,(R u121 Z1252 121),(R Z2138 u58 58),(R u128 Z3095 128)⟩,⟨⟨(R Z472 u106 106),Z4095,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1410,Z2382,Z3382⟩,⟨(R Z790 u112 112),(R Z1611 u64 64),Z2618,Z3652⟩,⟨Z984,Z1830,(R u56 Z2767 56),Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4016,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1318 u122 122),Z2196,(R u128 Z3187 128)⟩,⟨⟨Z516,(R Z4117 u106 106),Z516,Z516⟩,(R u29 (R u13 Z1445 13) 29),(R u48 Z2450 48),Z3437⟩,⟨(R Z868 u17 17),(R u65 Z1681 65),Z2650,Z3716⟩,⟨Z1043,Z1884,(R u56 Z2807 56),Z3896⟩⟩,⟨⟨⟨(R (R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23) u39 39),(R Z4037 u106 106),(R (R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23) u39 39),(R (R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23) u39 39)⟩,Z1346,Z2225,(R u128 Z3246 128)⟩,⟨⟨Z554,Z4153,Z554,Z554⟩,Z1525,(R u121 Z2525 121),Z3519⟩,⟨(R (R Z921 u17 17) u23 23),(R Z1743 u106 106),Z2688,Z3764⟩,⟨(R u70 Z1097 70),(R u70 Z1944 70),(R Z2857 u120 120),Z3927⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4060 u60 60),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1380,(R u45 Z2278 45),Z3324⟩,⟨(R u70 Z676 70),Z1578,Z2583,Z3591⟩,⟨Z950,Z1786,Z2748,Z3826⟩,⟨Z1163,Z2005,(R u57 Z2927 57),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3989,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1269,(R Z2142 u58 58),(R u121 Z3132 121)⟩,⟨⟨(R (R Z495 u9 9) u15 15),Z4100,(R (R Z495 u9 9) u15 15),(R (R Z495 u9 9) u15 15)⟩,Z1414,(R u45 Z2394 45),Z3390⟩,⟨(R u65 Z826 65),(R u128 Z1622 128),Z2626,Z3658⟩,⟨Z990,Z1837,Z2785,Z3876⟩⟩,⟨⟨⟨Z187,(R Z4021 u106 106),Z187,Z187⟩,Z1322,Z2205,(R Z3209 u122 122)⟩,⟨⟨Z526,(R Z4122 u106 106),Z526,Z526⟩,(R u29 Z1483 29),(R (R u48 Z2458 48) u64 64),Z3488⟩,⟨Z875,Z1693,Z2657,Z3722⟩,⟨Z1057,Z1905,(R (R Z2832 u23 23) u39 39),Z3901⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4043,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1353,Z2232,(R u128 Z3294 128)⟩,⟨⟨Z564,(R Z4159 u60 60),Z564,Z564⟩,(R Z1530 u93 93),(R u121 Z2532 121),Z3566⟩,⟨Z928,Z1754,(R Z2698 u120 120),Z3780⟩,⟨(R u70 Z1103 70),(R u70 Z1950 70),(R u56 Z2869 56),(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4065,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1387,(R (R u45 Z2297 45) u61 61),Z3333⟩,⟨(R u71 Z721 71),(R Z1583 u93 93),(R Z2591 u122 122),Z3616⟩,⟨Z958,Z1798,Z2752,Z3830⟩,⟨(R Z1184 u23 23),(R u56 (R u48 Z2028 48) 56),(R u121 Z2940 121),Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3969,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1215 u120 120),(R u57 (R u45 Z2070 45) 57),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R (R Z442 u9 9) u14 14),Z4072,(R (R Z442 u9 9) u14 14),(R (R Z442 u9 9) u14 14)⟩,Z1402,(R u48 Z2340 48),Z3353⟩,⟨Z739,Z1592,Z2598,Z3632⟩,⟨Z976,Z1821,(R u56 Z2757 56),Z3837⟩⟩,⟨⟨⟨Z88,Z4003,Z88,Z88⟩,(R Z1293 u58 58),Z2183,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z503,Z4107,Z503,Z503⟩,Z1419,(R (R Z2431 u109 109) u112 112),Z3425⟩,⟨Z840,(R u128 Z1633 128),(R Z2641 u123 123),Z3670⟩,⟨Z1000,Z1849,Z2797,Z3881⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z4029 u60 60),(R u6 Z257 6),(R u6 Z257 6)⟩,Z1333,(R Z2217 u123 123),(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z534,Z4130,Z534,Z534⟩,Z1492,(R u57 Z2490 57),Z3503⟩,⟨Z892,(R Z1716 u33 33),Z2675,Z3756⟩,⟨(R u6 Z1076 6),(R u6 Z1920 6),Z2847,Z3913⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4050,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1372 u123 123),Z2257,Z3317⟩,⟨⟨Z575,Z4167,Z575,Z575⟩,Z1541,(R Z2565 u58 58),Z3574⟩,⟨Z937,Z1774,(R Z2722 u61 61),Z3789⟩,⟨(R u71 Z1148 71),(R u71 Z1994 71),(R (R u56 Z2883 56) u64 64),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3976,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 (R u29 Z1229 29) 57),(R (R Z2112 u106 106) u109 109),(R u57 Z3013 57)⟩,⟨⟨Z459,Z4090,Z459,Z459⟩,Z1406,(R (R (R Z2376 u106 106) u109 109) u112 112),Z3376⟩,⟨Z771,Z1608,Z2615,Z3644⟩,⟨Z980,Z1827,(R u56 Z2764 56),Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4012,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1307,Z2193,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z510,Z4112,Z510,Z510⟩,(R u29 (R u13 Z1431 13) 29),(R u48 Z2440 48),Z3433⟩,⟨Z860,(R u65 Z1675 65),(R Z2646 u123 123),Z3712⟩,⟨Z1004,(R u45 Z1860 45),(R Z2803 u120 120),Z3885⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4033,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1343,(R Z2222 u123 123),(R u128 Z3240 128)⟩,⟨⟨Z551,(R Z4150 u60 60),Z551,Z551⟩,Z1518,(R u121 Z2519 121),Z3512⟩,⟨Z898,Z1725,Z2682,Z3761⟩,⟨(R u70 Z1091 70),(R u70 Z1938 70),(R Z2854 u120 120),Z3919⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4056,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1376,(R (R Z2270 u106 106) u112 112),Z3321⟩,⟨Z579,Z1567,Z2571,Z3579⟩,⟨Z947,Z1780,Z2730,Z3806⟩,⟨(R u71 Z1155 71),(R u71 Z2002 71),(R u57 Z2921 57),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3981,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u121 Z1257 121),Z2139,(R u128 Z3096 128)⟩,⟨⟨(R Z473 u106 106),Z4096,(R Z473 u106 106),(R Z473 u106 106)⟩,Z1411,(R u48 (R u45 Z2383 45) 48),Z3384⟩,⟨(R Z791 u112 112),(R Z1612 u64 64),Z2619,Z3653⟩,⟨Z986,Z1831,(R u56 Z2768 56),Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4017,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1319 u122 122),Z2198,(R u128 Z3188 128)⟩,⟨⟨Z519,(R Z4118 u106 106),Z519,Z519⟩,(R (R u29 Z1450 29) u61 61),(R u48 Z2453 48),Z3439⟩,⟨(R Z869 u17 17),(R u65 Z1682 65),Z2651,Z3718⟩,⟨(R (R Z1051 u69 69) u93 93),Z1890,(R u56 Z2808 56),Z3897⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4038,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1347,Z2227,(R u128 Z3247 128)⟩,⟨⟨Z557,(R Z4155 u60 60),Z557,Z557⟩,Z1526,(R u121 Z2528 121),Z3546⟩,⟨(R (R Z924 u17 17) u23 23),(R Z1744 u106 106),Z2689,Z3775⟩,⟨(R u70 Z1099 70),(R u70 Z1946 70),(R u56 Z2862 56),Z3928⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4061,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1381,(R u45 Z2287 45),Z3327⟩,⟨(R Z682 u77 77),Z1579,Z2586,Z3613⟩,⟨Z951,Z1789,Z2749,Z3827⟩,⟨(R u56 Z1176 56),Z2011,(R u57 Z2928 57),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3991,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1274,(R Z2143 u58 58),(R u121 Z3136 121)⟩,⟨⟨(R (R Z496 u9 9) u15 15),Z4101,(R (R Z496 u9 9) u15 15),(R (R Z496 u9 9) u15 15)⟩,Z1415,Z2425,Z3412⟩,⟨(R u65 Z828 65),(R u128 Z1623 128),Z2627,Z3660⟩,⟨Z991,Z1840,Z2786,Z3877⟩⟩,⟨⟨⟨Z188,Z4022,Z188,Z188⟩,Z1325,Z2207,Z3211⟩,⟨⟨Z527,Z4125,Z527,Z527⟩,(R u29 Z1485 29),(R (R u48 Z2459 48) u64 64),Z3491⟩,⟨Z880,Z1704,(R u56 Z2659 56),Z3724⟩,⟨(R u6 Z1063 6),(R u6 Z1909 6),Z2843,Z3903⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4045 u60 60),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1356,(R u48 Z2234 48),(R u128 Z3297 128)⟩,⟨⟨Z566,Z4160,Z566,Z566⟩,(R Z1531 u93 93),Z2541,Z3568⟩,⟨Z929,(R (R Z1768 u33 33) u39 39),Z2700,Z3782⟩,⟨Z1105,(R u70 Z1951 70),(R u56 Z2871 56),Z3935⟩⟩,⟨⟨⟨(R u65 Z409 65),(R Z4066 u106 106),(R u65 Z409 65),(R u65 Z409 65)⟩,Z1389,Z2329,Z3335⟩,⟨(R u71 Z729 71),(R Z1584 u93 93),(R Z2592 u122 122),Z3617⟩,⟨Z972,Z1799,Z2753,Z3831⟩,⟨Z1194,Z2038,(R u121 Z2941 121),Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z3973 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1216,(R u57 (R u45 Z2076 45) 57),(R u57 Z3010 57)⟩,⟨⟨(R (R Z443 u9 9) u14 14),(R Z4074 u60 60),(R (R Z443 u9 9) u14 14),(R (R Z443 u9 9) u14 14)⟩,Z1403,(R u48 Z2341 48),Z3372⟩,⟨(R u48 Z758 48),Z1593,Z2604,Z3635⟩,⟨Z977,Z1823,Z2758,Z3839⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4005,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1294 u58 58),Z2188,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z504,Z4108,Z504,Z504⟩,Z1420,(R (R Z2432 u109 109) u112 112),Z3427⟩,⟨Z845,Z1634,(R Z2642 u123 123),Z3707⟩,⟨Z1001,Z1850,(R Z2800 u120 120),Z3882⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4030,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1336,(R Z2219 u123 123),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z540,Z4131,Z540,Z540⟩,Z1494,(R u57 Z2493 57),Z3508⟩,⟨Z894,(R Z1718 u33 33),Z2676,Z3758⟩,⟨(R u6 Z1077 6),(R u6 Z1923 6),Z2849,Z3915⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4051,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1373 u123 123),Z2258,Z3318⟩,⟨Z576,(R u29 Z1547 29),(R Z2567 u58 58),Z3575⟩,⟨Z939,Z1775,(R Z2724 u61 61),Z3791⟩,⟨(R u71 Z1150 71),(R u71 Z1997 71),(R (R u56 Z2884 56) u64 64),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3977,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 Z1246 121),Z2121,(R u57 Z3014 57)⟩,⟨⟨(R Z469 u106 106),(R Z4091 u106 106),(R Z469 u106 106),(R Z469 u106 106)⟩,Z1408,(R (R (R Z2377 u106 106) u109 109) u112 112),Z3378⟩,⟨Z777,(R Z1609 u64 64),Z2616,Z3645⟩,⟨Z981,Z1828,(R u56 Z2765 56),Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4013,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1312,Z2194,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z512,(R Z4113 u106 106),Z512,Z512⟩,(R u29 (R u13 Z1436 13) 29),(R u48 Z2442 48),Z3434⟩,⟨Z863,(R u65 Z1676 65),Z2647,Z3713⟩,⟨(R u29 Z1013 29),(R (R (R Z1875 u5 5) u33 33) u39 39),(R Z2805 u120 120),Z3886⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4035,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1344,Z2223,(R u128 Z3241 128)⟩,⟨⟨Z552,Z4151,Z552,Z552⟩,Z1519,(R u121 Z2522 121),Z3514⟩,⟨Z907,Z1731,Z2683,Z3762⟩,⟨(R u70 Z1093 70),(R u70 Z1940 70),(R Z2855 u120 120),Z3920⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4057,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1377,(R (R Z2271 u106 106) u112 112),Z3322⟩,⟨(R u70 Z670 70),Z1569,Z2579,Z3581⟩,⟨Z948,Z1783,Z2734,Z3823⟩,⟨(R u71 Z1156 71),(R u71 Z2003 71),(R u57 Z2922 57),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3983,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u121 Z1258 121),(R Z2140 u58 58),(R u128 Z3097 128)⟩,⟨⟨Z474,Z4097,Z474,Z474⟩,Z1412,(R u48 (R u45 Z2385 45) 48),Z3385⟩,⟨(R u65 Z821 65),(R Z1613 u64 64),Z2620,Z3654⟩,⟨Z987,Z1834,Z2770,Z3874⟩⟩,⟨⟨⟨Z161,Z4019,Z161,Z161⟩,(R Z1320 u122 122),Z2200,(R u128 Z3198 128)⟩,⟨⟨Z521,(R (R Z4120 u60 60) u106 106),Z521,Z521⟩,Z1481,(R (R u48 Z2456 48) u64 64),Z3470⟩,⟨Z872,(R u65 Z1684 65),(R u56 Z2653 56),Z3719⟩,⟨(R (R Z1054 u69 69) u93 93),(R (R Z1900 u69 69) u109 109),(R u56 Z2811 56),Z3899⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4041,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1348,(R u48 Z2228 48),(R Z3263 u123 123)⟩,⟨⟨Z561,Z4156,Z561,Z561⟩,(R Z1528 u93 93),(R u121 Z2529 121),Z3563⟩,⟨Z925,(R Z1745 u106 106),Z2693,Z3776⟩,⟨(R u70 Z1100 70),(R u70 Z1947 70),(R u56 Z2865 56),Z3929⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4062,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1383,(R u45 (R u13 Z2289 13) 45),Z3328⟩,⟨(R u71 Z717 71),(R Z1581 u93 93),(R Z2588 u122 122),Z3614⟩,⟨Z952,Z1794,Z2750,Z3828⟩,⟨(R u56 Z1178 56),(R u56 Z2023 56),(R (R (R u57 Z2929 57) u58 58) u61 61),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3993 u106 106),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1290,Z2170,(R u121 Z3142 121)⟩,⟨⟨(R Z498 u9 9),(R Z4102 u106 106),(R Z498 u9 9),(R Z498 u9 9)⟩,Z1416,Z2427,Z3413⟩,⟨(R u65 Z830 65),(R u128 Z1626 128),Z2630,Z3661⟩,⟨Z993,Z1846,Z2787,Z3878⟩⟩,⟨⟨⟨Z189,Z4025,Z189,Z189⟩,Z1328,Z2209,Z3228⟩,⟨⟨Z528,Z4126,Z528,Z528⟩,(R u29 Z1486 29),(R (R u48 Z2460 48) u64 64),Z3495⟩,⟨Z882,Z1705,(R u56 Z2660 56),Z3733⟩,⟨(R u6 Z1069 6),(R u6 Z1912 6),Z2844,Z3905⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4046,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1365,(R u48 Z2236 48),(R u128 Z3303 128)⟩,⟨⟨Z568,Z4161,Z568,Z568⟩,Z1534,Z2560,Z3569⟩,⟨Z931,(R (R Z1769 u33 33) u39 39),Z2703,Z3784⟩,⟨(R u71 Z1142 71),Z1952,(R (R u56 Z2880 56) u64 64),Z3936⟩⟩,⟨⟨⟨(R Z417 u77 77),Z4067,(R Z417 u77 77),(R Z417 u77 77)⟩,Z1392,(R u48 (R u45 Z2330 45) 48),Z3337⟩,⟨(R u71 Z730 71),(R Z1586 u93 93),(R Z2593 u122 122),Z3618⟩,⟨Z973,Z1800,(R u56 Z2754 56),Z3832⟩,⟨Z1200,(R (R Z2061 u112 112) u120 120),(R u121 Z2942 121),Z3965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R Z3974 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u57 Z1220 57),(R u121 Z2104 121),(R u57 Z3011 57)⟩,⟨⟨Z450,Z4075,Z450,Z450⟩,Z1404,(R u48 Z2343 48),Z3373⟩,⟨(R (R Z760 u14 14) u15 15),Z1595,Z2606,Z3641⟩,⟨Z978,Z1824,Z2759,Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4009 u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1295 u58 58),Z2191,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z506,(R Z4110 u60 60),Z506,Z506⟩,Z1421,(R u48 Z2437 48),Z3430⟩,⟨Z856,(R u65 Z1670 65),(R Z2644 u123 123),Z3708⟩,⟨Z1002,Z1851,(R Z2801 u120 120),Z3883⟩⟩,⟨⟨⟨(R (R u6 (R Z264 u5 5) 6) u14 14),Z4031,(R (R u6 (R Z264 u5 5) 6) u14 14),(R (R u6 (R Z264 u5 5) 6) u14 14)⟩,Z1339,(R Z2220 u123 123),(R Z3236 u64 64)⟩,⟨⟨Z549,Z4147,Z549,Z549⟩,Z1496,(R u57 Z2499 57),Z3509⟩,⟨Z895,Z1720,Z2677,Z3759⟩,⟨(R u70 Z1086 70),(R u6 Z1925 6),Z2850,Z3916⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4052 u106 106),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1374 u123 123),Z2259,Z3319⟩,⟨Z577,Z1565,Z2568,Z3577⟩,⟨Z942,Z1777,Z2728,Z3801⟩,⟨(R u71 Z1152 71),(R u71 Z1999 71),(R (R u56 Z2885 56) u64 64),Z3941⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3978,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u121 Z1251 121),Z2122,(R u57 Z3015 57)⟩,⟨⟨(R Z471 u106 106),Z4092,(R Z471 u106 106),(R Z471 u106 106)⟩,Z1409,(R (R (R Z2378 u106 106) u109 109) u112 112),Z3380⟩,⟨(R Z789 u112 112),(R Z1610 u64 64),Z2617,Z3651⟩,⟨Z983,Z1829,(R u56 Z2766 56),Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4015,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1317 u122 122),Z2195,(R u128 Z3186 128)⟩,⟨⟨Z513,(R Z4116 u106 106),Z513,Z513⟩,(R u29 (R u13 Z1442 13) 29),(R u48 Z2444 48),Z3436⟩,⟨(R Z866 u17 17),(R u65 Z1679 65),(R u56 Z2648 56),Z3715⟩,⟨(R (R (R Z1027 u5 5) u17 17) u23 23),Z1879,Z2806,Z3895⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4036,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1345,(R u48 Z2224 48),(R u128 Z3245 128)⟩,⟨⟨Z553,Z4152,Z553,Z553⟩,Z1520,(R u121 Z2523 121),Z3515⟩,⟨(R (R Z919 u17 17) u23 23),(R Z1741 u106 106),Z2687,Z3763⟩,⟨(R u70 Z1095 70),(R u70 Z1941 70),(R Z2856 u120 120),Z3925⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4058,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1378,(R (R Z2275 u106 106) u112 112),Z3323⟩,⟨(R u70 Z673 70),Z1570,Z2580,Z3589⟩,⟨Z949,Z1784,Z2747,Z3825⟩,⟨Z1158,(R u71 Z2004 71),(R u57 Z2926 57),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3985,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1263 u93 93),(R Z2141 u58 58),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z484,(R Z4099 u60 60),Z484,Z484⟩,Z1413,(R u48 Z2388 48),Z3386⟩,⟨(R u65 Z824 65),(R u128 Z1617 128),Z2623,Z3656⟩,⟨Z989,Z1835,Z2784,Z3875⟩⟩,⟨⟨⟨Z162,Z4020,Z162,Z162⟩,(R Z1321 u122 122),Z2201,(R u128 Z3199 128)⟩,⟨⟨Z522,(R Z4121 u106 106),Z522,Z522⟩,(R u29 Z1482 29),(R u48 Z2457 48),Z3472⟩,⟨Z873,Z1687,(R u56 Z2654 56),Z3721⟩,⟨(R (R Z1055 u69 69) u93 93),(R (R Z1902 u69 69) u109 109),Z2817,Z3900⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4042,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1351,(R u48 Z2230 48),(R u128 Z3291 128)⟩,⟨⟨Z562,Z4157,Z562,Z562⟩,(R Z1529 u93 93),(R u121 Z2531 121),Z3564⟩,⟨Z926,Z1746,(R Z2696 u120 120),Z3778⟩,⟨(R u70 Z1102 70),(R u70 Z1949 70),(R u56 Z2866 56),(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4064,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1386,(R u45 (R u13 Z2291 13) 45),Z3331⟩,⟨(R u71 Z720 71),(R Z1582 u93 93),(R Z2589 u122 122),Z3615⟩,⟨Z955,Z1795,Z2751,Z3829⟩,⟨(R u56 Z1181 56),(R u56 (R u48 Z2025 48) 56),(R u121 Z2939 121),(R Z3957 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3995,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1291 u58 58),Z2179,(R (R Z3155 u93 93) u109 109)⟩,⟨⟨(R (R Z500 u9 9) u15 15),Z4103,(R (R Z500 u9 9) u15 15),(R (R Z500 u9 9) u15 15)⟩,Z1417,(R (R Z2429 u109 109) u112 112),Z3422⟩,⟨(R u65 Z834 65),(R u128 Z1628 128),Z2636,Z3663⟩,⟨Z998,Z1847,Z2788,Z3879⟩⟩,⟨⟨⟨Z190,Z4026,Z190,Z190⟩,Z1330,Z2211,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z529,Z4127,Z529,Z529⟩,(R u29 Z1488 29),(R (R u48 Z2461 48) u64 64),Z3500⟩,⟨Z886,Z1707,Z2663,Z3735⟩,⟨(R u6 Z1073 6),(R u6 Z1915 6),Z2845,Z3907⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4047,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1370 u123 123),Z2238,(R u128 (R (R Z3311 u112 112) u120 120) 128)⟩,⟨⟨Z571,(R Z4165 u60 60),Z571,Z571⟩,(R u29 Z1535 29),(R Z2562 u58 58),Z3570⟩,⟨Z933,(R (R Z1772 u33 33) u39 39),Z2712,Z3786⟩,⟨(R u71 Z1144 71),(R u71 Z1988 71),(R (R u56 Z2881 56) u64 64),Z3937⟩⟩,⟨⟨⟨Z421,Z4070,Z421,Z421⟩,(R Z1398 u60 60),(R u48 (R u45 Z2332 45) 48),Z3339⟩,⟨(R u71 Z732 71),Z1587,Z2594,Z3619⟩,⟨Z974,Z1803,(R u56 Z2755 56),Z3833⟩,⟨(R Z1212 u120 120),Z2064,(R u121 Z2943 121),Z3967⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
