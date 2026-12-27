import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s1954235 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3441003) (lf 155653) (lf 155653)) (lf 100617059360931) (lf 140200551866551) (lf 131407546245291)) (node (node (lf 1695879) (lf 1089660) (lf 1695879) (lf 1695879)) (lf 7449485359) (lf 647239) (lf 8389566565)) (node (node (lf 18143619768341) (lf 128653061865496) (lf 18143619768341) (lf 18143619768341)) (lf 34638441930775) (lf 121510330785941) (lf 17249009856)) (node (node (lf 8191210140627843104918) (lf 16644915306) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399583387) (lf 15504007331) (lf 3359035))) (node (node (node (lf 172037) (lf 3252619) (lf 172037) (lf 172037)) (lf 89464347826477860678582308) (lf 11806208975238511067168) (lf 130307833036972)) (node (node (lf 10109040946669330530323) (lf 12885426183) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 3288719401) (lf 7181279307) (lf 136904835801273)) (node (node (lf 7969822186296669536392) (lf 102266661453876) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 828762948696850582) (lf 188024407769110) (lf 3178765)) (node (lf 2617548835) (lf 68723570860085) (lf 130307766132933) (lf 3375433))) (node (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (lf 1400875) (lf 9445602264933595480224) (lf 131407411994799)) (node (node (lf 83417800140907063963435012) (lf 10201735192) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3959840803) (lf 14832771277) (lf 1007675)) (node (node (lf 2214830101) (lf 12214829110) (lf 2214830101) (lf 2214830101)) (lf 101717107974297) (lf 8389369941) (lf 3375385)) (node (lf 55528088969251) (lf 864795044787617948) (lf 131407277777095) (lf 3359063))) (node (node (node (lf 1286277) (lf 12214255621) (lf 1286277) (lf 1286277)) (lf 3020251173) (lf 1613893) (lf 958563)) (node (node (lf 1677910035) (lf 15704342545) (lf 1677910035) (lf 1677910035)) (lf 93091568025198314593337364) (lf 8781650092566125297862) (lf 141304358985967)) (node (node (lf 2214846487) (lf 139650862661696) (lf 2214846487) (lf 2214846487)) (lf 136902151184537) (lf 1859683) (lf 3522857)) (node (lf 8412490009117514285188) (lf 69823216672815) (lf 860261) (lf 3490145)))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 1204357) (lf 1204357)) (lf 8486285992611741450374) (lf 140200551833759) (lf 131407411765419)) (node (node (lf 927837191354318982) (lf 1105937) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702699) (lf 6912860231) (lf 7852564533)) (node (node (lf 10330428900450345598984) (lf 98967321215016) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 34638307581975) (lf 119311307415701) (lf 3219847)) (node (node (lf 2214830105) (lf 17047683198) (lf 2214830105) (lf 2214830105)) (lf 102816351084699) (lf 57731139018789) (lf 3277119))) (node (node (node (lf 1220741) (lf 3375485) (lf 1220741) (lf 1220741)) (lf 89464347826477860678565896) (lf 141300197744829) (lf 7449960551)) (node (node (lf 14161191059) (lf 15301640199) (lf 14161191059) (lf 14161191059)) (lf 4362477609) (lf 113813212455107) (lf 136904768684216)) (node (node (lf 3959660571) (lf 126455917625396) (lf 3959660571) (lf 3959660571)) (lf 35737953558581) (lf 16644776088) (lf 3293453)) (node (lf 6644097059) (lf 68723570810925) (lf 1062977070778040516) (lf 3490121))) (node (node (node (lf 756683911430455428) (lf 1089543) (lf 756683911430455428) (lf 756683911430455428)) (lf 10994520702001000833058) (lf 5033730115) (lf 140203773452463)) (node (node (lf 117108257235091) (lf 12080783412) (lf 117108257235091) (lf 117108257235091)) (lf 12148170915) (lf 15906611405) (lf 1711436586065756252)) (node (node (lf 10805813403) (lf 125356808634426) (lf 10805813403) (lf 10805813403)) (lf 136902151184567) (lf 14832795852) (lf 3490073)) (node (lf 55528894308389) (lf 35738356244535) (lf 1071984270166999238) (lf 3490135))) (node (node (node (lf 1679517) (lf 12885426181) (lf 1679517) (lf 1679517)) (lf 12684992683) (lf 6778626117) (lf 974899)) (node (node (lf 3691175955) (lf 1015825) (lf 3691175955) (lf 3691175955)) (lf 101716973740197) (lf 14295916691) (lf 141304358756543)) (node (node (lf 4228112407) (lf 16644735060) (lf 4228112407) (lf 4228112407)) (lf 1531963) (lf 6778806307) (lf 3375413)) (node (lf 56627600613411) (lf 96114251527134608588390430) (lf 136904835916005) (lf 3391845)))) (node (node (node (node (lf 1335431) (lf 3506545) (lf 1335431) (lf 1335431)) (lf 26940786663461) (lf 9371806279240076607646) (lf 8781713157805590528170)) (node (node (lf 401425) (lf 11274616839) (lf 401425) (lf 401425)) (lf 11745452199) (lf 126457663250566) (lf 1040503)) (node (node (lf 119307280507017) (lf 116559507521576) (lf 119307280507017) (lf 119307280507017)) (lf 93696104703966975552176150) (lf 972894631594852500) (lf 3350935)) (node (lf 106113677910173) (lf 9224227824150619963546) (lf 13134550210374361710628) (lf 3440961))) (node (node (node (lf 73735) (lf 3473789) (lf 73735) (lf 73735)) (lf 97318121808009) (lf 106115557171361) (lf 8523735143)) (node (node (lf 14161240211) (lf 15704580202) (lf 14161240211) (lf 14161240211)) (lf 797232803100295312) (lf 113263389532354) (lf 8389615723)) (node (node (lf 102815008792731) (lf 139650057355316) (lf 102815008792731) (lf 102815008792731)) (lf 35737953558553) (lf 190223699492890) (lf 3260687)) (node (lf 15235063971) (lf 106115557187757) (lf 1062977070777794724) (lf 3244363))) (node (node (node (lf 237573) (lf 1089553) (lf 237573) (lf 237573)) (lf 129205167038635) (lf 13356277955) (lf 24696963176)) (node (node (lf 117108525703317) (lf 12483436602) (lf 117108525703317) (lf 117108525703317)) (lf 12282388627) (lf 7449731147) (lf 14020088513050675216444)) (node (node (lf 10805813397) (lf 12483264570) (lf 10805813397) (lf 10805813397)) (lf 106115288703145) (lf 14966964382) (lf 3277089)) (node (lf 125905424130211) (lf 35738356211759) (lf 1071983720075411622) (lf 3440987))) (node (node (node (lf 385041) (lf 15301640197) (lf 385041) (lf 385041)) (lf 15906250925) (lf 125907840311491) (lf 13651140118578578866226)) (node (node (lf 100615582834835) (lf 92369177608216) (lf 100615582834835) (lf 100615582834835)) (lf 103915996881045) (lf 1531287651155091524) (lf 1153061709118554334)) (node (node (lf 12819112095) (lf 128658162139236) (lf 12819112095) (lf 12819112095)) (lf 32439015923739) (lf 7181459523) (lf 3506485)) (node (lf 56628540137507) (lf 140200686117051) (lf 128108541542568) (lf 3359079)))) (node (node (node (node (lf 1597603) (lf 3424627) (lf 1597603) (lf 1597603)) (lf 26940786647049) (lf 96716463925156082222497824) (lf 130307900350669)) (node (node (lf 1712273) (lf 12214255623) (lf 1712273) (lf 1712273)) (lf 16040452263) (lf 1477237857080344584) (lf 974903)) (node (node (lf 119307280490633) (lf 16644374568) (lf 119307280490633) (lf 119307280490633)) (lf 100617327796375) (lf 22951804950) (lf 3514795)) (node (lf 864779649745649808) (lf 35738222026805) (lf 128108474425541) (lf 3178821))) (node (node (node (lf 1122439) (lf 3383707) (lf 1122439) (lf 1122439)) (lf 8560081976655523119240) (lf 141300197630113) (lf 8523735087)) (node (node (lf 46730922074131) (lf 1106044) (lf 46730922074131) (lf 46730922074131)) (lf 3959857203) (lf 13758980293) (lf 1040507)) (node (node (lf 102265051635858) (lf 125356540198966) (lf 102265051635858) (lf 102265051635858)) (lf 31339638497305) (lf 1024093) (lf 3178773)) (node (lf 12013887651) (lf 106115557138605) (lf 108203214782563847118798886) (lf 3424597))) (node (node (node (lf 9887797121271134814212) (lf 11274616837) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 129205167022243) (lf 13624729795) (lf 202317522337840)) (node (node (lf 7822122132367603810436) (lf 14228267092) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1482805) (lf 16040714443) (lf 14093884496544902529086)) (node (node (lf 14832345237) (lf 126456722931776) (lf 14832345237) (lf 14832345237)) (lf 136901614280873) (lf 23623073824) (lf 3408169)) (node (lf 99517413531813) (lf 34638576148511) (lf 57731273498665) (lf 3375457))) (node (node (node (lf 1433745) (lf 15704563818) (lf 1433745) (lf 1433745)) (lf 8707709976289488486564) (lf 1026932878448541828) (lf 1859795)) (node (node (lf 819738705199775878) (lf 105563317338136) (lf 819738705199775878) (lf 819738705199775878)) (lf 846776247694688404) (lf 121510599237843) (lf 1148555359906676926)) (node (node (lf 14966579355) (lf 128658296356966) (lf 14966579355) (lf 14966579355)) (lf 105016045559987) (lf 15369789635) (lf 3424567)) (node (lf 127004935774371) (lf 140200686117039) (lf 13355992209000575549514) (lf 3506535))))) (node (node (node (node (node (lf 286725) (lf 3457387) (lf 286725) (lf 286725)) (lf 127005875298467) (lf 140200551866543) (lf 138004616011947)) (node (node (lf 1433759) (lf 17046683653) (lf 1433759) (lf 1433759)) (lf 3154468903) (lf 6912860231) (lf 8389566549)) (node (node (lf 31338296188951) (lf 16644243480) (lf 31338296188951) (lf 31338296188951)) (lf 31339772698647) (lf 117112149942421) (lf 3162371)) (node (node (lf 1318945) (lf 15704490090) (lf 1318945) (lf 1318945)) (lf 105015911276715) (lf 15772442819) (lf 3391803))) (node (node (node (lf 303109) (lf 3449251) (lf 303109) (lf 303109)) (lf 89464347790445215167578120) (lf 11806208974138999439392) (lf 1067481769849749676)) (node (node (lf 10134659219) (lf 12886007872) (lf 10134659219) (lf 10134659219)) (lf 4362477615) (lf 7181295691) (lf 140754200363224)) (node (node (lf 7969822190145161576584) (lf 105565196386356) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855785096552431766) (lf 136903762026649) (lf 3195149)) (node (lf 2885984291) (lf 68723570860077) (lf 130307766132901) (lf 3408201))) (node (node (node (lf 2751668233) (lf 3539327) (lf 2751668233) (lf 2751668233)) (lf 58827831877675) (lf 9445602264933327044768) (lf 140203773485263)) (node (node (lf 83418980732527781374738436) (lf 11274616849) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3959840787) (lf 15906513101) (lf 17114816747)) (node (node (lf 6241394717) (lf 139650191573046) (lf 6241394717) (lf 6241394717)) (lf 136901614297269) (lf 6241820701) (lf 3408153)) (node (lf 55528894275619) (lf 851282596235411612) (lf 131407277777063) (lf 3408215))) (node (node (node (lf 1417349) (lf 12214902838) (lf 1417349) (lf 1417349)) (lf 4094042157) (lf 5704818755) (lf 958515)) (node (node (lf 30238650343447) (lf 15704662122) (lf 30238650343447) (lf 30238650343447)) (lf 93091568007182266614972436) (lf 14027440272) (lf 141304358985919)) (node (node (lf 4228128799) (lf 125358553464916) (lf 4228128799) (lf 4228128799)) (lf 136901614182553) (lf 6913040483) (lf 3162411)) (node (lf 8412526040113556504708) (lf 69823216672799) (lf 7047258153) (lf 3514795)))) (node (node (node (node (lf 1335429) (lf 3441009) (lf 1335429) (lf 1335429)) (lf 8486322024707362447494) (lf 7084410014100092207262) (lf 129207851638955)) (node (node (lf 1187857) (lf 1187975) (lf 1187857) (lf 1187857)) (lf 11879702695) (lf 127007486173379) (lf 7852433461)) (node (node (lf 10330428900450345582600) (lf 100066832859176) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 93694038668630720082395158) (lf 121510330671253) (lf 3227907)) (node (node (lf 4362346525) (lf 17046683772) (lf 4362346525) (lf 4362346525)) (lf 7010609527555859234970) (lf 64328208785445) (lf 3309887))) (node (node (node (lf 1351813) (lf 3391869) (lf 1351813) (lf 1351813)) (lf 97318121824421) (lf 141300197744825) (lf 8523735147)) (node (node (lf 10403111059) (lf 15301927012) (lf 10403111059) (lf 10403111059)) (lf 91880723694654925561987088) (lf 129206509478091) (lf 1153058409375531192)) (node (node (lf 3959676955) (lf 128654940913716) (lf 3959676955) (lf 3959676955)) (lf 31339772813353) (lf 6241738779) (lf 3162383)) (node (lf 11208532131) (lf 68723570810909) (lf 1062977070778040484) (lf 3539273))) (node (node (node (lf 237585) (lf 1106053) (lf 237585) (lf 237585)) (lf 10994736874783114616866) (lf 6644342851) (lf 1076488969238724782)) (node (node (lf 99516339626131) (lf 12214255633) (lf 99516339626131) (lf 99516339626131)) (lf 12148170899) (lf 8707854109071898132676) (lf 1711436586065756220)) (node (node (lf 10537361557) (lf 126456320278586) (lf 10537361557) (lf 10537361557)) (lf 101717107875993) (lf 14832795804) (lf 3522841)) (node (lf 55528894341157) (lf 35738356244527) (lf 1071984270166999206) (lf 3539287))) (node (node (node (lf 1679533) (lf 12885991488) (lf 1679533) (lf 1679533)) (lf 15906218155) (lf 6778691653) (lf 1007715)) (node (node (lf 3691241495) (lf 1187964) (lf 3691241495) (lf 3691241495)) (lf 101716973740181) (lf 116562394103954) (lf 140204578824415)) (node (node (lf 10551816850933027127318) (lf 14228095060) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 33539064422427) (lf 7181492323) (lf 3391797)) (node (lf 30239724216359) (lf 106115691405495) (lf 128108608659625) (lf 3424613)))) (node (node (node (node (lf 1597575) (lf 3539313) (lf 1597575) (lf 1597575)) (lf 31338833174565) (lf 1581121) (lf 9224444023324234301610)) (node (node (lf 1187977) (lf 11275395112) (lf 1187977) (lf 1187977)) (lf 12819226795) (lf 7047012421) (lf 8523800631)) (node (node (lf 119309428007063) (lf 125355600674856) (lf 119309428007063) (lf 119309428007063)) (lf 93696104730989123407757334) (lf 990909030104334484) (lf 3416479)) (node (lf 106113677910169) (lf 9224218816401005428890) (lf 107598678058756990325784612) (lf 3473729))) (node (node (node (lf 188423) (lf 3506557) (lf 188423) (lf 188423)) (lf 128104984289445) (lf 141300197728441) (lf 7449927759)) (node (node (lf 7748434236364146507923) (lf 2031623) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 864788446912544912) (lf 1053955576194228418) (lf 1024123)) (node (node (lf 102814874558611) (lf 102266795671606) (lf 102814874558611) (lf 102814874558611)) (lf 31339772715033) (lf 1810525) (lf 3293455)) (node (lf 11476983971) (lf 106115557187741) (lf 1892455) (lf 3342667))) (node (node (node (lf 368645) (lf 1187973) (lf 368645) (lf 368645)) (lf 102816082649251) (lf 13624713411) (lf 202317522337840)) (node (node (lf 117110136316053) (lf 12885426193) (lf 117110136316053) (lf 117110136316053)) (lf 12550824099) (lf 14966989007) (lf 1711436585662906428)) (node (node (lf 12684894365) (lf 139650460008506) (lf 12684894365) (lf 12684894365)) (lf 106115288703129) (lf 17047478430) (lf 3309861)) (node (lf 99517413499043) (lf 35738356211743) (lf 1908841) (lf 3473755))) (node (node (node (lf 647185) (lf 15301910628) (lf 647185) (lf 647185)) (lf 12684992677) (lf 125908377182403) (lf 2056419)) (node (node (lf 100615985504407) (lf 98966247473176) (lf 100615985504407) (lf 100615985504407)) (lf 846777897163571364) (lf 1531274456545656852) (lf 1153061709118554302)) (node (node (lf 14966595743) (lf 16644866148) (lf 14966595743) (lf 14966595743)) (lf 67623924883483) (lf 7181459491) (lf 3522869)) (node (lf 56628540203047) (lf 106115691372719) (lf 136355080077480) (lf 3408231)))) (node (node (node (node (lf 873787397950718084) (lf 3473779) (lf 873787397950718084) (lf 873787397950718084)) (lf 57727649128485) (lf 11806208975238779568176) (lf 130307900350637)) (node (node (lf 1204243) (lf 12214919222) (lf 1204243) (lf 1204243)) (lf 16040583343) (lf 180326886850568) (lf 141303956185305)) (node (node (lf 119307817394313) (lf 11275305000) (lf 119307817394313) (lf 119307817394313)) (lf 105015642742935) (lf 22952198166) (lf 3547567)) (node (lf 864779649745617040) (lf 68723839311931) (lf 128108474425509) (lf 3227973))) (node (node (node (lf 1237127) (lf 3408255) (lf 1237127) (lf 1237127)) (lf 8560118005452542083208) (lf 7121298999747529801888) (lf 69826438324327)) (node (node (lf 46732801122323) (lf 17046683655) (lf 46732801122323) (lf 46732801122323)) (lf 3557187603) (lf 14832738507) (lf 8523833403)) (node (node (lf 102265185853586) (lf 126456051843126) (lf 102265185853586) (lf 102265185853586)) (lf 35737953443865) (lf 761885) (lf 3195157)) (node (lf 8338730055520019054755) (lf 106115557138589) (lf 108203214755541699262988326) (lf 3473749))) (node (node (node (lf 1286289) (lf 11275378728) (lf 1286289) (lf 1286289)) (lf 837765199746654370) (lf 14161600707) (lf 24696913968)) (node (node (lf 7822230220957683957892) (lf 15302008932) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 64324987297813) (lf 14966972615) (lf 1720444884832141374)) (node (node (lf 14832607389) (lf 128655746220096) (lf 14832607389) (lf 14832607389)) (lf 136901614280857) (lf 23623073824) (lf 3424553)) (node (lf 125906229469349) (lf 69823216705591) (lf 860263) (lf 3408225))) (node (node (node (lf 1695889) (lf 2031621) (lf 1695889) (lf 1695889)) (lf 1433647) (lf 1026937276964839556) (lf 1859763)) (node (node (lf 819742003801809030) (lf 116558433779736) (lf 819742003801809030) (lf 819742003801809030)) (lf 846777897163456660) (lf 119311307530437) (lf 141304358969537)) (node (node (lf 12819095703) (lf 16644882534) (lf 12819095703) (lf 12819095703)) (lf 105016045559979) (lf 15369789603) (lf 3473719)) (node (lf 100617059377319) (lf 140200686117023) (lf 13355992209000575549482) (lf 3539303))))) (node (node (node (node (node (lf 548883) (lf 3285391) (lf 548883) (lf 548883)) (lf 127005875364007) (lf 140200551866527) (lf 130307900137643)) (node (node (lf 1695903) (lf 17046741118) (lf 1695903) (lf 1695903)) (lf 4228243495) (lf 843847) (lf 8389566517)) (node (node (lf 10330428900450345598996) (lf 10201563160) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 65424767508503) (lf 121510599237829) (lf 3187075)) (node (node (lf 2214846489) (lf 139653681234026) (lf 2214846489) (lf 2214846489)) (lf 105015911276699) (lf 15772442787) (lf 3440955))) (node (node (node (lf 565253) (lf 3187075) (lf 565253) (lf 565253)) (lf 89464347826474012186542088) (lf 106115691421881) (lf 130307430383788)) (node (node (lf 10403094675) (lf 14227767303) (lf 10403094675) (lf 10403094675)) (lf 3288703017) (lf 7181262915) (lf 140754200363192)) (node (node (lf 7969822190145161560200) (lf 116560312827956) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 855784546461073558) (lf 14564360344) (lf 3244301)) (node (lf 6644080675) (lf 68723570860061) (lf 128108474179749) (lf 3424585))) (node (node (node (lf 79790579942186610048679940) (lf 57349) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 58827831894059) (lf 9445602263833815416992) (lf 140203773485231)) (node (node (lf 86321931657363) (lf 11275477032) (lf 86321931657363) (lf 86321931657363)) (lf 12282405043) (lf 14832738501) (lf 17114816699)) (node (node (lf 4093878293) (lf 105565599039546) (lf 4093878293) (lf 4093878293)) (lf 106115288719529) (lf 8389369933) (lf 3424537)) (node (lf 29140078370853) (lf 864795044384964764) (lf 128108608413863) (lf 3424599))) (node (node (node (lf 1679493) (lf 12482723845) (lf 1679493) (lf 1679493)) (lf 4094009381) (lf 6778560579) (lf 1007735)) (node (node (lf 2080579607) (lf 2031633) (lf 2080579607) (lf 2080579607)) (lf 93091568025196665124454420) (lf 14027423888) (lf 141304358887647)) (node (node (lf 2080595991) (lf 126458065109076) (lf 2080595991) (lf 2080595991)) (lf 9150449853405433594024) (lf 7181475939) (lf 3260715)) (node (lf 8412526040113757855876) (lf 96111964126363120197550110) (lf 7047258153) (lf 3539297)))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 1597573) (lf 1597573)) (lf 8486322024707295297670) (lf 9371810785588751483038) (lf 9224444023324234498250)) (node (node (lf 139273) (lf 10200743943) (lf 139273) (lf 139273)) (lf 12819243183) (lf 113263053914246) (lf 13724936101521842143284)) (node (node (lf 119307280507029) (lf 102265856147496) (lf 119307280507029) (lf 119307280507029)) (lf 93696104730989123407855654) (lf 990910679573217476) (lf 3252619)) (node (lf 4362346521) (lf 9224227824150620029098) (lf 13134604255219359170628) (lf 3375425))) (node (node (node (lf 1613957) (lf 3416479) (lf 1613957) (lf 1613957)) (lf 128104447402149) (lf 141300197744817) (lf 7449960527)) (node (node (lf 12013723795) (lf 15435874311) (lf 12013723795) (lf 12013723795)) (lf 106114751783081) (lf 129206375243971) (lf 2056315)) (node (node (lf 3959644179) (lf 16644472884) (lf 3959644179) (lf 3959644179)) (lf 31339772813337) (lf 190223699640394) (lf 3211535)) (node (lf 11476967587) (lf 95507501207548606221221916) (lf 1044961022799544484) (lf 3162443))) (node (node (node (lf 368657) (lf 139269) (lf 368657) (lf 368657)) (lf 102815948431523) (lf 5033746499) (lf 1144045712696787118)) (node (node (lf 117110136283283) (lf 12215001142) (lf 117110136283283) (lf 117110136283283)) (lf 12550856883) (lf 1695823) (lf 14020088513050675216444)) (node (node (lf 12684861595) (lf 128655343566906) (lf 12684861595) (lf 12684861595)) (lf 136901614297257) (lf 14832730268) (lf 3277083)) (node (lf 88253503491431971867082756) (lf 35738356244511) (lf 1044962122311188646) (lf 3359067))) (node (node (node (lf 918828892453732484) (lf 14227767301) (lf 918828892453732484) (lf 918828892453732484)) (lf 11879686309) (lf 97926681115943859833552900) (lf 1007667)) (node (node (lf 84022336846697872777953286) (lf 17046683665) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 99517816152213) (lf 1744981) (lf 140204578693311)) (node (node (lf 10805829787) (lf 139652204838996) (lf 10805829787) (lf 10805829787)) (lf 34638576115739) (lf 6913024067) (lf 3424565)) (node (lf 56628003282983) (lf 106115691405487) (lf 136904835915945) (lf 3457381)))) (node (node (node (node (lf 1335443) (lf 3359091) (lf 1335443) (lf 1335443)) (lf 57727649128487) (lf 35738356162593) (lf 9224435015574619766954)) (node (node (lf 1319057) (lf 12080021511) (lf 1319057) (lf 1319057)) (lf 16040452267) (lf 180326886850628) (lf 974951)) (node (node (lf 88520954912905) (lf 126455112319016) (lf 88520954912905) (lf 88520954912905)) (lf 93696104730988573316399126) (lf 990910679573102740) (lf 3449251)) (node (lf 106113677893785) (lf 9224227823600260169882) (lf 13134604255219358924836) (lf 3522881))) (node (node (node (lf 319495) (lf 3539325) (lf 319495) (lf 319495)) (lf 128104447385737) (lf 141300197728433) (lf 7449927727)) (node (node (lf 1220629) (lf 2031751) (lf 1220629) (lf 1220629)) (lf 1466419) (lf 5167996997) (lf 8389615675)) (node (node (lf 102815008776339) (lf 105565330604086) (lf 102815008776339) (lf 102815008776339)) (lf 35737953542185) (lf 761941) (lf 3326223)) (node (lf 12013854883) (lf 103916399665325) (lf 61029808136231) (lf 3375445))) (node (node (node (lf 630789) (lf 10200743941) (lf 630789) (lf 630789)) (lf 129204361715875) (lf 14161584323) (lf 202317522337840)) (node (node (lf 117110136348821) (lf 12886089792) (lf 117110136348821) (lf 117110136348821)) (lf 12550824083) (lf 13893198023) (lf 2089087)) (node (node (lf 14832378013) (lf 116561118134336) (lf 14832378013) (lf 14832378013)) (lf 136902151184565) (lf 2883676) (lf 3227943)) (node (lf 125905692565667) (lf 69823350956087) (lf 7047274597) (lf 3490139))) (node (node (node (lf 9961593105864873607174) (lf 15435874309) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15906218149) (lf 125908377247941) (lf 2056403)) (node (node (lf 100615985488019) (lf 100065759117336) (lf 100615985488019) (lf 100615985488019)) (lf 846777897163571348) (lf 1531287651155091476) (lf 1153061709118423230)) (node (node (lf 10671579287) (lf 15301836900) (lf 10671579287) (lf 10671579287)) (lf 94905178124558541550665770) (lf 15504023779) (lf 3359031)) (node (lf 88858040197222780681601030) (lf 106115691372703) (lf 1925227) (lf 3424615)))) (node (node (node (node (lf 1089541) (lf 3506547) (lf 1089541) (lf 1089541)) (lf 31338833158153) (lf 11806208975238779568160) (lf 130307833233612)) (node (node (lf 1543675923) (lf 12482723847) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 180326886834184) (lf 141303956185273)) (node (node (lf 6789122479188201341064) (lf 139649252048936) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 855785096552530086) (lf 188024407769110) (lf 3383707)) (node (lf 864779649611399312) (lf 33539064504365) (lf 130307497681093) (lf 3260741))) (node (node (node (lf 1368199) (lf 3441023) (lf 1368199) (lf 1368199)) (lf 8560118009301034123400) (lf 9445602264933595545776) (lf 140203773485287)) (node (node (lf 29139004497941) (lf 17046757502) (lf 29139004497941) (lf 29139004497941)) (lf 3959873587) (lf 15906480331) (lf 1007723)) (node (node (lf 1286173) (lf 128655075131446) (lf 1286173) (lf 1286173)) (lf 106115288719541) (lf 8389369941) (lf 3227925)) (node (lf 1351717) (lf 864795044787683500) (lf 108203214782563847118569510) (lf 3490133))) (node (node (node (lf 1417361) (lf 12080021509) (lf 1417361) (lf 1417361)) (lf 1053937981860438178) (lf 14161633475) (lf 974965)) (node (node (lf 1237015) (lf 15435874321) (lf 1237015) (lf 1237015)) (lf 93089501971846011145191444) (lf 16040714439) (lf 1720444884832075838)) (node (node (lf 8117414157133615939732) (lf 16644571200) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288604825) (lf 2883616) (lf 3457321)) (node (lf 125906229502117) (lf 69823216705583) (lf 7047274537) (lf 3440993))) (node (node (node (lf 1302663) (lf 2031749) (lf 1302663) (lf 1302663)) (lf 3288719403) (lf 1630279) (lf 1728691)) (node (node (lf 819742003734659206) (lf 125354526933016) (lf 819742003734659206) (lf 819742003734659206)) (lf 1499191) (lf 119311307530389) (lf 17249059064)) (node (node (lf 14966579351) (lf 15436054630) (lf 14966579351) (lf 14966579351)) (lf 105016045559963) (lf 15772475619) (lf 3506487)) (node (lf 127005338443943) (lf 105015911309487) (lf 138004750246123) (lf 3359083))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3375473) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6715398561535624495238) (lf 140200551833775) (lf 131407411962027)) (node (node (lf 1695919) (lf 1187847) (lf 1695919) (lf 1695919)) (lf 7449600047) (lf 6912794691) (lf 7852564565)) (node (node (lf 10330428896601853558792) (lf 139648178307096) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 34638307680295) (lf 121510599237781) (lf 3195139)) (node (node (lf 4362346527) (lf 2031740) (lf 4362346527) (lf 4362346527)) (lf 105015911211163) (lf 1876069) (lf 3277117))) (node (node (node (lf 1122437) (lf 3219847) (lf 1122437) (lf 1122437)) (lf 89464347826477860678582280) (lf 106115691421873) (lf 1957999)) (node (node (lf 12013707411) (lf 14228185172) (lf 12013707411) (lf 12013707411)) (lf 4362477613) (lf 12175328513094859710530) (lf 140754200232120)) (node (node (lf 1269787) (lf 125356405981236) (lf 1269787) (lf 1269787)) (lf 1515577) (lf 136354006204568) (lf 3260685)) (node (lf 2886000675) (lf 68723839311925) (lf 130307497435301) (lf 3457353))) (node (node (node (lf 684626317392527492) (lf 1105925) (lf 684626317392527492) (lf 684626317392527492)) (lf 58827831861283) (lf 4765294659) (lf 140203773452495)) (node (node (lf 99516071190675) (lf 12080021521) (lf 99516071190675) (lf 99516071190675)) (lf 12550840499) (lf 15906480325) (lf 16846250171)) (node (node (lf 6241624093) (lf 116560715481146) (lf 6241624093) (lf 6241624093)) (lf 106115288719513) (lf 8389369885) (lf 3473689)) (node (lf 55528357437477) (lf 1564735) (lf 131407143297191) (lf 3473751))) (node (node (node (lf 1417373) (lf 12483338298) (lf 1417373) (lf 1417373)) (lf 11611234469) (lf 5704884293) (lf 974947)) (node (node (lf 3691192343) (lf 2031761) (lf 3691192343) (lf 3691192343)) (lf 93091568025198314593222676) (lf 14295916739) (lf 141304358887615)) (node (node (lf 4228112411) (lf 128657088397396) (lf 4228112411) (lf 4228112411)) (lf 9150449853405433495704) (lf 6778806339) (lf 3211569)) (node (lf 1368103) (lf 96114251527134608856825886) (lf 860201) (lf 3375461)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 9371810785588483047582) (lf 9224444023324234498218)) (node (node (lf 270353) (lf 10201653272) (lf 270353) (lf 270353)) (lf 16040468655) (lf 126457193447558) (lf 8523800679)) (node (node (lf 119307817394327) (lf 105564391079976) (lf 119307817394327) (lf 119307817394327)) (lf 93696104730989123407855638) (lf 990910679573217428) (lf 3260675)) (node (lf 87045020344130017658339344) (lf 9224227824150620029082) (lf 13134604255219359170596) (lf 3408193))) (node (node (node (lf 1105927) (lf 3441021) (lf 1105927) (lf 1105927)) (lf 128104984289447) (lf 141300197744801) (lf 7449960495)) (node (node (lf 14161207443) (lf 15436144742) (lf 14161207443) (lf 14161207443)) (lf 106114751766697) (lf 129206509461699) (lf 8523849851)) (node (node (lf 10404224882845128286226) (lf 12080611380) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35737953558569) (lf 190223699640346) (lf 3244303)) (node (lf 12013838499) (lf 106115557187765) (lf 1062975421309026468) (lf 3195211))) (node (node (node (lf 630801) (lf 1187845) (lf 630801) (lf 630801)) (lf 129204227498147) (lf 6644392003) (lf 1144045712428351662)) (node (node (lf 99516339658901) (lf 12482723857) (lf 99516339658901) (lf 99516339658901)) (lf 12282388643) (lf 5302214727) (lf 1711436586065559612)) (node (node (lf 14832345243) (lf 16644522042) (lf 14832345243) (lf 14832345243)) (lf 136901614297241) (lf 17047478478) (lf 3440927)) (node (lf 99517145063587) (lf 69823350956091) (lf 1071984270166769830) (lf 3391835))) (node (node (node (lf 253969) (lf 14228168788) (lf 253969) (lf 253969)) (lf 12685025453) (lf 117111747289283) (lf 811059)) (node (node (lf 87421443301523) (lf 17046839422) (lf 87421443301523) (lf 87421443301523)) (lf 103916265447573) (lf 64327135043605) (lf 140203773386943)) (node (node (lf 10805829783) (lf 126459138850916) (lf 10805829783) (lf 10805829783)) (lf 34638576050203) (lf 6913024035) (lf 3473717)) (node (lf 56628540153895) (lf 106115691405471) (lf 136904835899561) (lf 3506533)))) (node (node (node (node (lf 1597587) (lf 3391859) (lf 1597587) (lf 1597587)) (lf 31339370061861) (lf 35737953509409) (lf 9224444022773874507946)) (node (node (lf 1450129) (lf 12080701492) (lf 1450129) (lf 1450129)) (lf 12819226791) (lf 180324605132808) (lf 7986798647)) (node (node (lf 119307817394325) (lf 128654135607336) (lf 119307817394325) (lf 119307817394325)) (lf 101717107859607) (lf 22952198214) (lf 3482023)) (node (lf 725166411895472272) (lf 1548349) (lf 130307766132963) (lf 3547567))) (node (node (node (lf 581639) (lf 3359103) (lf 581639) (lf 581639)) (lf 6789194545579406164104) (lf 141300197728417) (lf 8523735119)) (node (node (lf 29138736029715) (lf 1015815) (lf 29138736029715) (lf 29138736029715)) (lf 3691421747) (lf 6241755205) (lf 8523833451)) (node (node (lf 86871888846994) (lf 116560447045686) (lf 86871888846994) (lf 86871888846994)) (lf 35737953542169) (lf 761933) (lf 3473683)) (node (lf 15235080355) (lf 103916399665309) (lf 108203214782563847118798918) (lf 3391829))) (node (node (node (lf 630829) (lf 10201636888) (lf 630829) (lf 630829)) (lf 129205167055019) (lf 15235326147) (lf 24696963120)) (node (node (lf 6641530511650192507012) (lf 14227767313) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 6863008549520194945170) (lf 14966972619) (lf 1720444884832141422)) (node (node (lf 12684861589) (lf 125357211287616) (lf 12684861589) (lf 12684861589)) (lf 101716973658265) (lf 23623073824) (lf 3375401)) (node (lf 125906229436579) (lf 34638576148527) (lf 7047274597) (lf 3318163))) (node (node (node (lf 1302673) (lf 15436128358) (lf 1302673) (lf 1302673)) (lf 15906349229) (lf 954875284410613892) (lf 2056371)) (node (node (lf 711652314142883974) (lf 102264782405656) (lf 711652314142883974) (lf 711652314142883974)) (lf 828761849185206420) (lf 1531287650685190164) (lf 1153061708313116862)) (node (node (lf 12819095707) (lf 139653278580836) (lf 12819095707) (lf 12819095707)) (lf 94905178124558541550665754) (lf 15772459235) (lf 3408183)) (node (lf 100616656707747) (lf 140200686117047) (lf 61030076801099) (lf 3457383)))) (node (node (node (node (lf 73733) (lf 3277173) (lf 73733) (lf 73733)) (lf 89462576903014139050622984) (lf 11806208975238779502624) (lf 130307833233580)) (node (node (lf 1812111379) (lf 12483354682) (lf 1812111379) (lf 1812111379)) (lf 35737416622121) (lf 1663051) (lf 141303956054201)) (node (node (lf 7969714099905612644488) (lf 100067638165556) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 855785096552530070) (lf 188024407769110) (lf 3178761)) (node (lf 1335331) (lf 33539064504349) (lf 125909316706469) (lf 3342661))) (node (node (node (lf 1630343) (lf 3473791) (lf 1630343) (lf 1630343)) (lf 8560118009301034107016) (lf 9445602264933595545760) (lf 131407411994831)) (node (node (lf 46732801155093) (lf 10200743953) (lf 46732801155093) (lf 46732801155093)) (lf 3691405347) (lf 14027432133) (lf 8255266875)) (node (node (lf 1946378261) (lf 16644489270) (lf 1946378261) (lf 1946378261)) (lf 101717107974313) (lf 6241820749) (lf 3277079)) (node (lf 29139809902627) (lf 864795044787683484) (lf 128108608643239) (lf 3539285))) (node (node (node (lf 1679505) (lf 12080685108) (lf 1679505) (lf 1679505)) (lf 1053944579064430763) (lf 8338874188302428700867) (lf 1007733)) (node (node (lf 30238247673875) (lf 15436226662) (lf 30238247673875) (lf 30238247673875)) (lf 93091568025198314593337380) (lf 16040845519) (lf 1720444884563640382)) (node (node (lf 1302559) (lf 12885917760) (lf 1302559) (lf 1302559)) (lf 136902151184553) (lf 23623073824) (lf 3506473)) (node (lf 6641602578041397330052) (lf 69823216705567) (lf 7047274537) (lf 3473761))) (node (node (node (lf 1433735) (lf 1015813) (lf 1433735) (lf 1433735)) (lf 3288719399) (lf 581699) (lf 137454121795762)) (node (node (lf 1253401) (lf 126454038577176) (lf 1253401) (lf 1253401)) (lf 34638441930803) (lf 121510330785989) (lf 17249059008)) (node (node (lf 14966841503) (lf 139653412798566) (lf 14966841503) (lf 14966841503)) (lf 103916399648939) (lf 15504007363) (lf 3522871)) (node (lf 127005875314855) (lf 105015911309471) (lf 131407546245323) (lf 3391851))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14424c6c1cf05ed 0x7fc2e6498f88e6 0x115c229860c9323 0x265638a882e9327) (w 0x1c244cbc72d00e9 0x1c1c413872c9333 0x1a542db499b80ea 0x267e1d386ca933b)) (q (w 0x268634983db0db1 0xe3a4d1c67b1321 0x16da4d2c2c7075e 0x20e43ba49a78fe2) (w 0x1c0c41287209353 0x1a4d5c00700b2 0x18a42dc47038e06 0x1c263848722935b))) (q (q (w 0x1cb639689af80b2 0x185c13b84bd00d9 0xb5400d49b18c1e 0x17bc0ef49b385a6) (w 0x1ed24dac5af0b52 0x15f433f49b78e3a 0x26de4db87c09373 0xc3a4ddc46b09e1)) (q (w 0x1c5c3f649bd81ce 0x27060ad838e937f 0x1a4e1c0b505c5 0x7c40f9899b9336) (w 0x1fde40787f683e3 0xc342dc89c58ef6 0x27262bd867e938f 0x272e3f888390ead)))) (q (q (q (w 0x1a144cf49cd8442 0x274614d8088939f 0x17e23fec8390ff9 0x17b42e649d38aca) (w 0x15942fd49d583f2 0x276612c861693af 0x276e32484dd0111 0x11da4e8c4dd13a1)) (q (w 0x27762d685ab098e 0x1e663d688250f31 0xb8420e8101061d 0x1c543b4878d0ef2) (w 0xadc41b883d0e3a 0x277e35e86708203 0x153425d84c90c29 0x158c2c749e182b6))) (q (q (w 0x1a1c235859293c7 0x279e41c87f093cb 0x27a615c83a105bd 0x9243a688050ec9) (w 0x1440018001025e 0xd0c190400180a6 0x14e43d8051858a 0x926012801f0939)) (q (w 0x15d4338868910e1 0x145c23e85cd0ac2 0x1c4c3d182488ecb 0x14442e82dd0ed6) (w 0x79c011802110f6 0x14c42e424990c2 0x122428b405385ba 0x121424c49eb8d2a))))) (q (q (q (q (w 0x854073824893db 0xdac1b8810301ba 0x8560b282830002 0x1d64389876b00a5) (w 0x8c010801f0452 0x1f14411883c80a7 0x1bec20d88688493 0x27c60c6886893df)) (q (w 0x27bc35289f38692 0x1e3c3b286911106 0x1c7438987c1102a 0x217416e87690ed6) (w 0x14c2e9887b00a2 0x8443a80e710c2 0x79c08180dd0046 0xdcc1b5837106de))) (q (q (w 0x8540b282830002 0xdce1fb888286df 0xdc408180dd00a5 0x21840b2800106d6) (w 0x8541b781ef0bba 0x1ea2000c1e70506 0x85624c80538e32 0x1d7a1b5c5e90d45)) (q (w 0xe8443f436f80a6 0x1d961a486a686e3 0xdd24f7c71d0f01 0xdc416e49f586e2) (w 0x217401180210572 0x198c17349f780a2 0xd2435242dd85ba 0xb44167801a93f3)))) (q (q (q (w 0xc8c1e389f493f7 0x14442e82b90692 0x1da438e878113e2 0x27cc19049f593ee) (w 0x79c4fa8865059a 0x219435a887e93e7 0x27d61a48321059a 0x27f644186af10fd)) (q (w 0x27cc4f8c9f513e1 0x4073886110f6 0x60f3810301ba 0x1b324f9c5630b25) (w 0x208c40549f58a72 0x280641c883693ff 0x1aa2501c9bf0edd 0x28043d04a0586b2))) (q (q (w 0x282641687b6940f 0x27f2505c7e30ee1 0x203c3dd49fd8df6 0x283e27b8a0d8fda) (w 0xb8a508c7190f79 0x1dca509c82d0ed6 0x27ac03a47738e36 0x7d43aa870d0e5e)) (q (w 0x1e043e083750506 0x211416e87690e3a 0x213401180210006 0x268c23e84988007) (w 0x7d6012801f0bda 0x7d443a86c10005 0xb743b587130f46 0xb341e3886506e2)))))) (q (q (q (q (q (w 0xc84191885d056a 0x8443d834d00a2 0x218442c81e70046 0x220c34886d883eb) (w 0x172c41b86270dce 0xc3b488750e3a 0x1a94432837105ba 0x217415a867b059a)) (q (w 0xd3402883230642 0x79c011802110f6 0x7d42e9886110b2 0x594081800101ce) (w 0xd3443d400381ba 0x21640f383c70646 0x27c443d41f590c2 0x39c43081f50006))) (q (q (w 0x606e81e70002 0xc7a001c3730645 0x1fca0fac2c5067a 0x1fa42dc83738e26) (w 0x1b141f889a48e1b 0x21161aa86a48eab 0x2136012802109ed 0x9724d1c82d1055)) (q (w 0xd7c35249eb835a 0x1d7250ac5ed13e3 0xe6c3664a178e2e 0xb141a1831e9433) (w 0x287627b886c9437 0x21d250fc47500d9 0x126442c848503fe 0x288e166831e9443)))) (q (q (q (w 0x220a512c21f10b1 0x1ad435788650802 0x28961178a24944f 0x1db438a882f0d95) (w 0x1a141d082e31453 0xad4166886510fe 0xd2450d831f10ba 0x2184011802110f6)) (q (w 0x20dc36d4a2b90d2 0x28be3b48a2d8e3a 0x21d443885d513c5 0x28c601181ff03b6) (w 0x28c442c85e70449 0x2174162805105e6 0x28c6011801f13d2 0x11bc25484e708bd))) (q (q (w 0x824036801b0afe 0x76c0ee80cd01aa 0x14417a82f303ae 0x21c4436847d058a) (w 0x1a04341851710ba 0x742148a310d0a 0x211c1f983f50112 0x1a441f58865109e)) (q (w 0x28c61a483f71106 0x12642428a1510e9 0x174c11288591467 0x94011801f0d4a) (w 0x1f9c3e28a31146b 0x1c543ab87690f42 0x1b6c41b883d0e3a 0x1a4443d834910fe))))) (q (q (q (q (w 0x28ac1e383f71106 0x21fa515c86910c2 0x6345158a378d66 0x374081800101ce) (w 0x28ae15482288003 0x28e62e98023003e 0xb1c51dc6c5071d 0xe9c1cd885d10ca)) (q (w 0x20e43c64a3d872e 0x279c3ec4a3f8eea 0x1d263f187489483 0x1fa2521c9a90ead) (w 0x174c24e4a45905a 0x1daa523c025003e 0xd543534a49905a 0x2936524878e9497))) (q (q (w 0x1562527c3430d4d 0x1c644194a518a72 0x1f72529c7bd0d9a 0x1ee42af8a558e2a) (w 0x296614b808894af 0x42c16e8a490e85 0xb760118021003e 0x1b5c52dca010fb1)) (q (w 0x297e32386f094bb 0x1b6a530ca450eb1 0x10044324a638d22 0x28f643f8a3d0736) (w 0x49c20e8a631106 0x1bec531888294cb 0x28ea532ca6510d2 0x21fa533c2cd0802)))) (q (q (q (w 0x28f2534c8650736 0x8945104a3d824e 0xd0c0f386a50ba6 0x94011801f00a2) (w 0x29ae0ff85ca9443 0x298a511c3eb1445 0x42c3a0871d106e 0x1a92536c01f0042)) (q (w 0xc8c14e81e7144a 0x21a41a483f7087a 0xe5c5368883147a 0x2994510885d05ba) (w 0x20dc3c8875d0f4e 0x1d1c38e87150e2e 0x7c08587410e8a 0x1bfa512c0230042))) (q (q (w 0x1f642ae4a3d8daa 0x29b641b871d14cb 0x28ca537c6910db6 0x28ce2e98025003e) (w 0x27b6012801f13d9 0x16462c886610b29 0x27b443a85e910e2 0x9401186a50ba6)) (q (w 0xc9c2cac7e70f42 0x29c62b185ba93db 0x17bc43a8871090a 0x29ce2e981e703fe) (w 0x18c453ac5630b6d 0x21d4438848514ef 0x1a9450a85d30bde 0x45374a798d22))))))) (q (q (q (q (q (q (w 0x29f63ec8a5094f7 0x145a53fc9950f71 0x1c743e08a81890a 0x21d4541c69514fa) (w 0x217442c805103fe 0x21a443f83370676 0x1fe2542ca250df6 0x1a545398485042a)) (q (w 0x1a9443a85d3042b 0x217442c805103fe 0x9400f83370676 0x1a5443a4a87864e) (w 0x1a9442c85ed14e6 0x1c7442e87f10672 0xfdc4f68a1b0646 0x220c5428a8710d2))) (q (q (w 0x374512832714f6 0x289607388610002 0xb74539c3a710fd 0x1db2542c33714f7) (w 0x28a41724a89932a 0x21fc3428a8b8742 0x219415a80230042 0x21a41a48a23063e)) (q (w 0xf1c50d885d150a 0x39c43080dd144a 0xfdc0fa40018002 0x9401189f2944b) (w 0x28dc000887a93e7 0x28de54486cc8003 0x28043f342e785ce 0x1d6e411875a950b)))) (q (q (q (w 0x1aa23b0c71b0ec1 0x179c1144a8d8686 0x291e3d18a46951f 0x1f6a52aca550f49) (w 0x13ca548c7b7105a 0x8443f854114ae 0xf1c50d44f3804a 0x157254ac85d1527)) (q (w 0x42c3a287150fba 0x89254bc01f0042 0x8b438e88590eae 0x79c36d82f3106e) (w 0x14416283c70852 0xd24011801f03ea 0x2a662e986fb1106 0x1a141d08a2913d1))) (q (q (w 0x2a643544a9b8046 0x1a444328a9b10ba 0xd2443f88831446 0x2a5c0c688690df6) (w 0x10045344a9790c2 0xf1c20e8a631106 0xb741cc886494d3 0x286c18f885d059a)) (q (w 0x1d0438e883714d2 0x42c3a287150f22 0x2a5216ec01f0042 0x220c4328a631536) (w 0x21a437d8a2310fe 0x1d0438e883705ba 0xb76010801f0216 0x1da43f387c51461))))) (q (q (q (q (w 0x20f438e87150eae 0xf1c0f38a63106e 0x2a6c42e81f500a2 0x288c43f888310ca) (w 0xb740c688690df6 0xb764308a970d3e 0x1d5e3488a2d0ead 0x1e9c5108a7b10b9)) (q (w 0x42c3a387170eba 0x1d760c68021003e 0x29e442c87570449 0x79c38e88830fe2) (w 0x1442ca83c707ee 0x174c00f802303ea 0x1d7443483490d4a 0x39c43080dd05ba))) (q (q (w 0xf1c1b883768b2b 0x1e8c51a81e70646 0x1c7438987810eb2 0x8417187690ed6) (w 0x288c43282b90046 0x79c4fb43718692 0x1c4c3f8876b0b76 0x12743d087a30e3a)) (q (w 0x21c42f48875090a 0xdc432e86610d12 0x288c4328025003e 0x21741a486a50ba6) (w 0xb743ae88690b2a 0x37407388610002 0x17b410a887485bb 0x8562e98025003e)))) (q (q (q (w 0x20dc38e87a10939 0x21a437d888314c6 0xf1c10a88590676 0x9400f8a1b00a2) (w 0xdc619386a90ba6 0x18c44f98a850dad 0x21d443886850d22 0x17b42f7887f1106)) (q (w 0xce443488590df6 0x174c1b8885d066e 0x29f21b8c3270d52 0x298c2cac8370e3a) (w 0x1d5e1e384011106 0x175c11f81db10e1 0x1e8420f8499053a 0x107e012801f0f1a))) (q (q (w 0xddc33785db0b75 0x107c38e87810fe2 0x21941cd8047090a 0x213c423801d0eae) (w 0x21fc34a83c70d36 0xcec42c81ff10ea 0x107e0f3832701fe 0x21a437d8a6f1105)) (q (w 0x286c02883c7083e 0x1f6c2ae437186e2 0xb9420fc76b0e26 0x219434282b90742) (w 0xcdc4348a2310fe 0x8c010837110ba 0xf1c5314371864e 0x20dc50d83f71106)))))) (q (q (q (q (q (w 0x2a1c43489ed0e3a 0x218416e810306e2 0x1d5e06e800101ce 0x158c34487e90b25) (w 0x1e8c43a88710e26 0x28cc50a85d30bde 0x216401280230d4a 0x1d5c42e83390ebb)) (q (w 0x40c1b88a8710d2 0x406e82dd064e 0x21fa000c0e710c2 0x42a16eca1b144e) (w 0x1dac3898743031a 0xb7442e833705c6 0x8400f89fd10d2 0xdc6336865f0046))) (q (q (w 0x21940f386bb0005 0x21a41a48a23146a 0x1d643d1810b031a 0xb8c3b587130e86) (w 0x197c0118021003e 0xb7442e83710cda 0x1d74434400390c2 0xc19383370672)) (q (w 0x41b882dd10ba 0x606e80e710c2 0xe03a87110e69 0xb7616383af05e5) (w 0x1e221b8c4850b6d 0xf94388c731100a 0x443d43e580ea 0x1cd60c181228003)))) (q (q (q (w 0x1fb436c8717107d 0x21c443a89f30c62 0x1d5e2e985ef0bda 0x27ca3aec9e70fcd) (w 0xc242b186310e1a 0x17b43ab887110ea 0x28aa386c5d30bde 0x1d5e011801f0bba)) (q (w 0x1a9a3c0ca3910b1 0x144430478986b6 0x27de3ed855493db 0x1504510c7b70e26) (w 0x289e291886d109a 0x482518c87f0d52 0x29145234a338092 0x17b4438887513e6))) (q (q (w 0x28ca51ac5d30bde 0x1edc426886d01a6 0x291a519c7590e26 0x21b442687b70e26) (w 0x1a943538a398a46 0x34c279886c94d3 0x12409181210306 0x289c3548a3509e7)) (q (w 0x213c423801d10fe 0x442a835b01ba 0x29ee41c87c094f3 0x1aa253ec68110fd) (w 0x29f44384a8786b6 0x34c09080490bde 0x3744278847003a 0x29f6000885506b6))))) (q (q (q (q (w 0x2a56436868310fd 0x21545438a7d94fa 0x2a52543ca790002 0x21545438a958a46) (w 0x1f1253cca790002 0x92428b4a879046 0x1b6a54cca63152f 0xb9a54dc69307aa)) (q (w 0x291a173c0230042 0x8c01082b71426 0xc24539841a9427 0x8c00f82a9043e) (w 0x1dac38987590f1e 0x21a442c82b705c6 0xd3c1b0836310c2 0x442a80230042))) (q (q (w 0x21fa10fca7910ba 0xc2638a882f133e 0x21fc1d3853905cd 0x27a2173ca7910ba) (w 0x1e8c43287130ed6 0x284c430849d1446 0x8c00f86a90ba6 0x21a443f8a27004a)) (q (w 0x442a80dd05ce 0x21ec10f8a7910ba 0xb9e342887e843f 0x21ec53c885d043e) (w 0x1c4c3d1849c843f 0x289e513887e9427 0x28c60008a3110a9 0x4840a881710331)))) (q (q (q (w 0x13ca523c0490246 0x211c00e83050e1a 0x442a80dd109e 0x1bec441869b064e) (w 0x27cc3ae85ba89e7 0x21c443a8563090a 0xcbc42c85ef0bda 0x1d762e983050606)) (q (w 0x21641548a330445 0x218402881e7042a 0x8c00f801d0eba 0x215406e884f108e) (w 0x28c434d85d30002 0x1240914a33864e 0x286c0288215085e 0x28cc43484f310c2))) (q (q (w 0x211c00e8a310d36 0x442a80dd109e 0x217410f832710f6 0x28ce500882889e7) (w 0xc9c5184a738d92 0x27cc18487ea9463 0x17bc2f6887110ea 0xc262e9833510b2)) (q (w 0xc14195870d10b1 0x219415c8a8a860b 0x220c18288611446 0xc2443486fb10fe) (w 0x37401180211462 0x87c43d84f3064e 0x215454a86a8860b 0x29f2184c3270002)))))))) (q (q (q (q (q (q (q (w 0xb9c42e44f38d36 0x21ec182830909e6 0xc9c35242e7843e 0x1c743e08516860b) (w 0x28e419386a68613 0xc160008855060a 0x16ec0f3830313d9 0x12743d0871d0fe2)) (q (w 0x21c42f48875090a 0x21b4345868710ba 0x1a9435385d30a46 0x215406e8025003e) (w 0x198432e83270002 0x21ec10f82e7060a 0x1d641548a8e843f 0x2164171876b0e26))) (q (q (w 0x7c1ad836310ba 0x442a80230042 0x27f4434866d0cbe 0x21ea173c87b043e) (w 0x197c0008855144e 0x15f42e44303843e 0xc0e18186a8860b 0x148c50e44f390f6)) (q (w 0xb9e17384f28e1b 0x17bc43a875710b1 0x1fb42c988710bd2 0x1d5e38987170eb2) (w 0x9401187b70f76 0x28d402447b78ba6 0x13dc43680d30242 0x211c0128021003a)))) (q (q (q (w 0x442a80dd109e 0xb9c3db869d0d36 0x197c33589fd10d2 0x1dba3dbc87b043e) (w 0x2174171876b0eae 0x8417385d30f6e 0x19ac32f80250046 0x87c4fe88690cda)) (q (w 0xd6c35242e790f6 0x1a8c3de870c8eaf 0x217417187710e32 0x9401180210eae) (w 0x21a2386c66d0cbe 0x1d641b083630f02 0xb8c3b587130d4e 0x1c3451c878910ba))) (q (q (w 0x19b432f80230042 0x21ec000885505ce 0x85452342e7843e 0x1d744308a1b00a2) (w 0x211c00e84f30d36 0x442a80dd109e 0x21a417383270cbe 0x85643d821f13fa)) (q (w 0x21ec17383270605 0x164c50987e88607 0xc0c2e985ef10e2 0x85442e833510b2) (w 0x197c0128023003e 0x27f443482e70cd6 0x29a210ac87b043e 0xb9c19382150cbe))))) (q (q (q (q (w 0x442a887b043e 0x87e1ed8a62842b 0x1e9a173c1e70ba1 0xabc11f4303901e) (w 0x1c3635c8a9a89e7 0x1d7619c80430215 0x21cc3b5c5750b59 0xb42ef85e510ee)) (q (w 0x244a3c0c5d30056 0x8f23d3c5e70bc2 0xc5c17b47b783fe 0x19c1de43178356) (w 0x20943d643bd877e 0x1eb6501858e877f 0x4b425284a11355 0x91c297852d0252))) (q (q (w 0x283427842478486 0x1c1438148598b1a 0x1c16507858c8e07 0x1632391c9990e45) (w 0x2fc27a486988d6 0x26662f0886890e3 0x1072390c72100b1 0x2f417049ed8732)) (q (w 0x28361ac823e93fb 0x201c41c8695134d 0x283e24289a78ca2 0x238c2b286290baa) (w 0x287607383109427 0x1d2513c0e70a39 0x28c6316872d8e5a 0x1722383c8270e0d)))) (q (q (q (w 0x1a644ef4a358c4e 0x23344648689056e 0x8e411f81ff06b2 0x284c46f88e70bda) (w 0x238c2b280970126 0x1d124efc817037a 0xaa4084865b13fe 0xd5446688d501ce)) (q (w 0x23424ffc3270686 0x1adc35f88ef0802 0x284c36588ea9427 0x3341cb80f71436) (w 0xd0c16282f705e6 0x284e29180771116 0x1b2c15a839705e5 0x235251cc6b10ce2))) (q (q (w 0x27fe1aa89ff031a 0x1a644ff8a3911d5 0x238c2b28a13119a 0x23244158817037a) (w 0x10c2c4858b0392 0x11ac46c85231182 0x23322c5c9df118a 0x15942c649ff8d32)) (q (w 0x20e43a04a1391c6 0x1a0447547758eea 0x162c2f28a131473 0x162e4ef88c50fd2) (w 0x1fa616482cb0035 0x277e29984610a25 0x233407383c9061d 0x1632509c2b5058a)))))) (q (q (q (q (q (w 0x162c4734a4788d2 0x24c1a6823e8b17 0xaa432d4a69812e 0x17b434a88de94f3) (w 0x27fa53eca79118a 0xb1417949ff94d2 0x29e44624a698686 0x20240de8a7d13fe)) (q (w 0x1784473858b0e26 0xfdc37d844293ff 0x1a6434888cd11de 0x1faa53ec097012a) (w 0xd5453e4995932a 0x23bc1fb88cc94fb 0x110c46f868f0d2e 0xd7c11f869b0bda))) (q (q (w 0x29f446481c9118a 0x25404989ff11aa 0x27fe47381bd012e 0x174c2f689ad11bd) (w 0x24c11b823f03ce 0x8443294a7d812e 0xc3410b86529517 0x1b644774217857a)) (q (w 0x2a2c10b88cd07ee 0x11ac24e4217878e 0xccc460852311b2 0x84432d421d843a) (w 0x233415e821d061a 0x85c31588ef07ee 0x25434d8443078e 0x20243d18777012e)))) (q (q (q (w 0xb7446886bf1076 0x29f446281c91192 0x1c4c3f988e713fe 0x238c0de85650b16) (w 0x23bc3158650842f 0x202410b86a50df6 0x238c2c5871311ce 0x159453e88c50bca)) (q (w 0x1c4c3f981bd11c6 0x85e4ff88e70b16 0xd5446281c91191 0x85e473821706be) (w 0x23040f382b71439 0xd341b18239119a 0x25c04981c9118a 0x8763508327037a))) (q (q (w 0x178c2c689950d95 0xe5c47586b10d02 0x41a547c8e30aca 0x1b143794a958086) (w 0x2a3c2c48a78953b 0x39c54a80b505f2 0x20243a181bd058e 0x23341ac88c5064e)) (q (w 0x23241ad88c10686 0x27fc10b88d5043a 0x239c2c587130eee 0xf2415e89bc8b13) (w 0x2334460858911a2 0x874464834306b6 0x162c3898777064e 0x85c46a89ff11ce))))) (q (q (q (q (w 0x10640c688c0843b 0xc3406e8211023a 0x233419783c9061e 0xbec15a82c5072e) (w 0x6f404a809305ee 0x42c10c84188b13 0xc7c1e3818d0676 0xbcc46683970833)) (q (w 0x2a5450980dd01ce 0x162405a81bd0676 0x284e46a88c511a2 0x1eec38b87ed0b19) (w 0x11ac2f287048e2f 0x230429188d90d0e 0x23442c480b51426 0x23140e488c911aa))) (q (q (w 0x16262b281bd14fa 0x11ac2a08a5309ed 0x1c16340852311b2 0x37407384191199) (w 0x1c14460833b152a 0x2d41cb88eb0d62 0x162416382f705e6 0x29f446281c91192)) (q (w 0x27fc10b88d5043a 0x1ddc3c787f311ce 0x6f42c587130e86 0x1b2a10bc8e30aca) (w 0x1e5210ec6810d62 0xf3c36d44198e36 0x162e0c6855c8b13 0x1b22382c2030ba1)))) (q (q (q (w 0x1c5441787138a72 0x1a04358858f0fd6 0x238c2b2821711d6 0x1c6e1ac86a48e2b) (w 0xc8238ac5e10e29 0x18ac36b47ed869a 0x284e1a687b693ff 0x1c4a529c0970126)) (q (w 0xaa43294a7d8d62 0x1c743e0851a951f 0x1f0634c80e70e3b 0x4da54ac0e70a35) (w 0x2a7e03b805b0162 0x89a550c68b10e1 0x1a6454a4aa38552 0x145c4db84f0952b))) (q (q (w 0x2a9634a848508d6 0x2a9e3e1882d102d 0x1f24554c7e30ef9 0x196c38c88109557) (w 0x1ec03b85508e33 0x2abe2be860c955b 0x72416f8a0313c9 0x208c3fa4ab18d0e)) (q (w 0x1de255ac83d1567 0x2ade41e87799046 0xdcc40b4ab9861a 0xdce0f786710b72) (w 0xb8a55dc1ef0b71 0x6342ac4abd817e 0x27fe35b89fe957f 0x278a560c6070729))))))) (q (q (q (q (q (q (w 0xd9a561c6890392 0xbe21b2c36501a6 0x1c643f04ac5819a 0x2b1e15b82de8e33) (w 0x1f6a564c5ed1189 0xfac4684acb9346 0x2b3e51986d6959b 0x492568ca330d99)) (q (w 0xb1c1c74ad381a6 0x2b5e41c880695ab 0x2b6e3288ad9906e 0x1dcc16f4add8dae) (w 0x279c4144773906a 0x2b8653d87d895bf 0x1b3250cc6b51431 0x110a571c6b50742))) (q (q (w 0x2541fb8ae58692 0x1562573c6fb012e 0x63454a8ae995c2 0x2bb635986c895d7) (w 0x24c1ad852315a5 0x16c2a64aef812a 0x1bec4734af180be 0x16a42e0845e95e7)) (q (w 0x2bde35886c895eb 0x1d23f0c7e30fc1 0x15942c7472f8e5e 0x5400c84ea95f3) (w 0x2bf6555830e95f7 0x121457fca970dad 0x2be2581c6311603 0x18f447182170bc2)))) (q (q (q (w 0x2c1e1e786d8960b 0x1ef63de8a0b05c1 0x15d40ed85eb0b59 0x2c26163867e9417) (w 0x176c585c4850929 0x2032586c8230f4a 0x11f428b4b0f901e 0x2c4e56d89fe9623)) (q (w 0x2c561d386850d99 0x19fa58bc5e90b95 0x2c6e2bb8b198d8e 0x183258ec3c70639) (w 0x2ad436b4b1f8c4e 0x203c40686509643 0x2c9656d86da9647 0x1e543cb87e50ab1))) (q (q (w 0x2c9e3ec85548f2b 0x2a6c41bc8371072 0x2cae12385fa9653 0x16dc596c7f70f8d) (w 0x7241714b2f8a2e 0xd761ae843a9663 0x19fa599c6270c1d 0x2cde2ba8b35858a)) (q (w 0x27ee429888b13f5 0x1dfa59cc7f70b6d 0x33417a477f8f2e 0x20bc3bc830e9677) (w 0x2cfe41187a4967b 0xadc58a83291679 0x2d0637d86a6967b 0x20fa3d4caa90f51))))) (q (q (q (q (w 0x208c3a24aa99672 0x1fae41187ea8e8b 0x178436489950b1d 0x18f437849958d02) (w 0x1ee641187b89673 0x1b245a1ca7f09e1 0x1fa25a2c68308d6 0x1b223f4c8531116)) (q (w 0x1abc36b4b478d5e 0x2d2e15b89bc9693 0x145a5a6c82f0da1 0x10041924b4f965a) (w 0x2d4e15c82de96a3 0x3b439888050e7d 0xb428940ed80ea 0x2a9c28b473f8052))) (q (q (w 0x114c2594aa78ce2 0x2d5650182de8967 0x8925abc8250e55 0x2d545614a6194c2) (w 0x1a244b14b558392 0xadc4994b598d16 0xf452c4b5b8572 0x205e40b867094b3)) (q (w 0xaf45aec3c90619 0x16b25b0c32f16bf 0x256a4eec9dd005a 0xc7a5b1c94d0736) (w 0x3625b2c3f501e6 0x2d9e17b82f302ae 0x18a45b4c5db0ca1 0x10cc214831c96d7)))) (q (q (q (w 0x2dbe14a825c96db 0x2682554caa90db1 0xf8c36d4b7195b6 0x39c57e8a2696e7) (w 0xc9257ec6630cba 0x1a444bf4b758406 0x2de634c893296ef 0x2dee34c86911285)) (q (w 0x2a3a5bec3cf1269 0x1fd42dc4b7f8bc6 0x1a4431885631046 0x79c4b68965105e) (w 0x1bec2f686b50d96 0x293c502896b16da 0xbcc0868947072e 0x1fd616282f705ba))) (q (q (w 0x25945c0c1ff0639 0x2d245318631078e 0x1bec4b5896d0d5e 0x17543fa8b669707) (w 0x7fc50d89650146 0xbdc4378b6d0852 0xb14179896b0d02 0x4345b347f58686)) (q (w 0x16e25c2c2f70146 0x1a3c31886cb15be 0x14451281e712da 0x174c4b28563170a) (w 0x1fd435286a7142a 0x251c35a839710de 0xbcc4b5868105ba 0x16e23fac343058a)))))) (q (q (q (q (q (w 0x2e162b1868f0c62 0x187630e806b0c3d 0x26c230fc6c30c1d 0x2e1e1ca838d029a) (w 0x1b2c5c4c9a31011 0x2225c6c6531717 0x1bcc37a84df02fa 0x1fc25c7c6c50df6)) (q (w 0x2e463288ad795ae 0x2e4e41187c50a35 0xd145c1cb83107a 0x17544b14b958d1e) (w 0x2e6635786ca972f 0x24941cb8b5912d6 0x8b411787f5087a 0x7ec4b48b8f12da))) (q (q (w 0xd1451182cd063a 0x1a944b188d9114e 0x2e143f9882d1056 0x2e3c4b68b9512c6) (w 0x25a446c88a703f6 0xc740f381ff12ca 0xb341a28a2301ba 0x2d662f786a48feb)) (q (w 0x259406e8b950fea 0x7ec5c7896d03fe 0x25a446c88a7063a 0x1fd616683451446) (w 0x25b434780dd1705 0x288c0fd8969171e 0x7fc4b288d9114e 0x2e0e1a282cd063a)))) (q (q (q (w 0x1fd45c18b59172d 0xc740ff896512d2 0x10f23fac345059a 0x194c365829d072e) (w 0xb725c1c6310d5e 0x2941c74b8f83b6 0x2e5e12c838c972b 0xf9a31dc63b0dad)) (q (w 0x18cc31a80750e22 0x18ac182896687cf 0x20ac36543058c4e 0x1b2a388c397105a) (w 0x92454a4b9b9466 0x2e7e07388fa973b 0x17225d0c6b30e25 0x2e5400d4ba388fa))) (q (q (w 0x6cc1c64b959366 0x6b40f14ba5836a 0x1e6e410879a974f 0xaac02c87090ecd) (w 0x1c1e38380068e13 0x2bda5d4c5450d91 0x14e45d5c9ff1466 0x19425d6c6c712ce)) (q (w 0x116c5ca4b8b9716 0xebc16382f50cfe 0xe3c058867e972b 0x126a058c9b30036) (w 0x202c02288230f4a 0xa74412865b0e3e 0x64c03a843b0e56 0x11f4245808902be))))) (q (q (q (q (w 0x236443780b101fe 0x229c46b886d114a 0x1f0a395c57d0d8e 0x26ce36687a59346) (w 0x1abc1cb85390a2e 0x2ebe37d896d12d6 0xcb41888aab0a3d 0x2ec615b869901ce)) (q (w 0x1a1447d8baf0e55 0x7e45ca89251762 0x172c23e81e703fa 0x17b4363857d0b92) (w 0x18dc315896512ce 0x21bc31386390c62 0x1a641af820f114e 0x25b44b587f5126e))) (q (q (w 0x2b6c5a4472b8df6 0x25b44b5872b172b 0x1fd449b86990df6 0x1bcc3138b2e8e57) (w 0x12142b186990d8a 0x20ac4038b82965f 0x1fcc3f8882d1072 0x1214597896d14ee)) (q (w 0x17b44b189650d02 0x1fd449b86990bde 0x1fc61af872b12d6 0x1cae3f8872b13e1) (w 0x1fc6406880f0fbd 0x60c53bc65b0aba 0x2cbe21e843f053a 0x1a144b18b8f1249)))) (q (q (q (w 0x64c2924b838d02 0x1f5c3944baf8112 0xeac170472980b2 0x151402c40bd817a) (w 0x1b2c36483ab0752 0x151c1d586cc9767 0x1274223846c976b 0x2d5c03a4bb78936)) (q (w 0x2dcc3918bb296af 0x1c8e35786370c72 0x25a2395c72b12d1 0x122c5d74bb38df6) (w 0x2e940fe86a90162 0xd7c21d85cb0b92 0x174c45388d910de 0x15f436389690e56))) (q (q (w 0x18c4315896512ce 0x2ebe3138bb312da 0x186430684b90b51 0x174c2f089631773) (w 0x236443783b100da 0x259c2be86c70766 0x25b431889650c56 0x2ebc39586271766)) (q (w 0x2c4228876a975f 0x2e9411585e112c6 0x229c43785cb0b92 0x259c363857d0ba6) (w 0x25b4318862b12ca 0x1cac5d784351766 0x28544b440b18c4e 0x2c439585db12ca))))))))) (q (q (q (q (q (q (q (q (w 0x2ebe2f089628163 0x1db23ffc82d0ffd 0x2d645d7476d9046 0x79c23e85cc975f) (w 0x200e40788029767 0x10ec0c18a6d1691 0x1fd449b86930162 0x25ac37d896d06be)) (q (w 0xe5c5cd8b4894db 0x1a1434986af14da 0x2e3c4b5896d124a 0x1fd449b835f0df6) (w 0x1cac2f089630162 0xd7c5d74a6d92d2 0x29b64b48a6d0e56 0x20fc407880d0cad))) (q (q (w 0x25ac4b686931692 0x258c1af8b590df6 0x29b414e85e112d2 0x1cac3fa89370162) (w 0x203c4068b688163 0x18c435786d9107e 0x25b434983c712d6 0x2c41f5893707e2)) (q (w 0x20f4531472b92ca 0x2c9458883048feb 0x17843fa88230f8a 0x1cac2f683c712c6) (w 0xfac49b86930d5e 0x2c41f8896d12d6 0x20f439186d88feb 0x1c8e3578693105e)))) (q (q (q (w 0x1b42a480c502b9 0x149400d838704a2 0x122c0fc86171772 0xc142e5896709aa) (w 0x10a443786270c56 0x2e0c3498bad085e 0x1fd42ba842b0d52 0x25b439585ed12d6)) (q (w 0xfb41f7808907e2 0xfac49b88a711b2 0x29f44b340c58162 0x2c442f685c90c7e) (w 0x1b6441d882d1056 0x1c8c41187c5018a 0x1fd42ba8b8f124a 0x22944b58b830d5e))) (q (q (w 0x2241e388d710da 0x229c46c83ed07de 0x24dc1f8896d0d26 0x1cac058842b07d6) (w 0x25a43958a1512d2 0x31603583c48163 0xc160c683370839 0x1aa2391c2cd1701)) (q (w 0x12e4259472b8bde 0x77e01581de8967 0x78a0f0c02b03c1 0xb423d41e38056) (w 0x11e6016847888f7 0x832104c03d0411 0x2540cc420d807a 0x79601581e48333))))) (q (q (q (q (w 0x11da159c0970565 0xec07e4477805a 0x81e01e820681fb 0x3e2105c03d0415) (w 0xec07d40f98076 0x3de01d80f681f7 0x65a3e2c03f13a1 0xe40234197812a)) (q (w 0x67604a819c808f 0xac20cdc0950335 0xa406d42b1812e 0x36601480d881b7) (w 0x139206bc02901ad 0xe402444e58132 0x124601f84908093 0x1232247c03f091d))) (q (q (w 0x264271448d807e 0x138e2f68a528133 0x2e9a3fac35505b9 0x1abc4e7480d84ce) (w 0x20ae36189b8901f 0x112060c0210181 0x16044ea4045803e 0x11b6012846c93a3)) (q (w 0xaaa0e6c0230399 0x1aec4d042ab8122 0x30e01080c29343 0x276a0c7c08f031d) (w 0x1a144f449d5807e 0x27a62ec8ac293b7 0x2d92529c68515c5 0xb3c5ba4a6d868e)))) (q (q (q (w 0x27c62f789f09587 0x87a571c5d51709 0xb3c18b4b118d76 0x2c963488b48862f) (w 0x2ee25a4c699144d 0x1a145da4b658aee 0x2dce3498b7296d3 0x267a05ec6850179)) (q (w 0x1a1c552499f8d02 0x7c601a81f0954b 0x2d5257ac57f15e9 0x17945584b558d12) (w 0x2dd63488b949563 0xf9a5c1c6c7170d 0xcb408043e78c62 0x91e35f82468203))) (q (q (w 0x27662c286c713b1 0x1a385c70b000d 0x1c9c02c40078e1e 0x16639280588e1f) (w 0x1d2392c73100e9 0x1cdc05040758e66 0x5ae3a7816a8143 0x19c2393c81b0ce1)) (q (w 0x20643384731902a 0x19c640e86708e67 0x1f22346c81f0d19 0x1f8c3ea47378fc6) (w 0x1d2e3cb874a8e9f 0x1cc23cbc8390f99 0x20b43c147319072 0x1f2641687ce8f07)))))) (q (q (q (q (q (w 0x1cca3e6c82d102d 0x20943b147339046 0x1cee413873a8ec7 0x1cf23d7c8270f5d) (w 0x2084385473d9042 0x1e76402879c8e17 0x1c3a003c805000d 0x2014392470f900a)) (q (w 0x1d63eb80748e4b 0x6a01dc03b0035 0x211c00d40818102 0xbe017801a8f9f) (w 0x6a01cc0390035 0xfc00d403d807a 0x1f603e801a807f 0x6a03fc07f0035))) (q (q (w 0x222c00d47d59112 0x1f8e44f801a8faf 0x6a402c8930035 0x22bc00d48159156) (w 0x2066447801a902f 0x6a40dc8970035 0x22f400d481d9162 0x208645a801a903f)) (q (w 0x6a411c8b90035 0x228c00d48259136 0x6e453801a904f 0x222007c00f0111) (w 0x4c04440118022 0x22642580888027 0x11604680310089 0x122023c027008d)))) (q (q (q (w 0xac4064049804e 0x1f3e00e87ce901b 0xe2017c849005d 0x21443ea4039804e) (w 0x1f5e42987d68fab 0x1f8a044c8530111 0x216c40247e390ce 0x20564398814900b)) (q (w 0x206240bc877102d 0x217c40d481990ae 0x207643c881c9037 0x208240fc885103d) (w 0x2204411482190fa 0x209643188249047 0x6a413c86b104d 0x17645aa401b90de))) (q (q (w 0x20b651f841a8bb3 0xf2419781ef061a 0x99c0ef4839857a 0x63419d8422908f) (w 0x20e634b88389097 0x214e306826b0c2d 0x22061e4832f0835 0xae419a81c905bd)) (q (w 0x222e23c850c9113 0xbdc17a827303c1 0x276a449c0cd111f 0xd3c48f48978392) (w 0x6b4423489b91e6 0x227e0d9831c908f 0x228e30688530c49 0x229e01f803d0ba1))))) (q (q (q (q (w 0x22ae015802905f5 0xe8435a8a29112d 0x22c635a86c8915f 0x224e00a82cb1125) (w 0x22d6229846f1145 0x19fa45cc5391161 0x143245ec2cb09d2 0x1432514c51102b2)) (q (w 0x185a5aaca290a9a 0x2afc47b4b858962 0xcec19788f4970f 0x242c19888f0971f) (w 0x24c0244b95971e 0x2e9e2bf85c88093 0xc425d6c17d01f9 0x5f407b4baf9556))) (q (q (w 0x139c2c1867e976b 0x1ad435789529773 0x154c042854e9777 0x154e164867e8a9f) (w 0xa417b4bbd8b0a 0x10c24d4bbf8056 0x251454d89329783 0x2f1638a88da9787)) (q (w 0x2f1e10f89ff1279 0x2df636d821f16f9 0x2f261e783db1269 0x23fa269c4d30131) (w 0x153439f4bcb96d6 0x117a5e6c06500c2 0x96a5e7c4db09ae 0x135c5e8c61710a6)))) (q (q (q (w 0xeec17a4bd3810e 0x9645c14bd581aa 0xf241cd841a97af 0x2df65be8bc297b3) (w 0x22225e1c2bd0619 0x15a44cd48898732 0xf3c517888897b7 0x2f7629a8554945f)) (q (w 0x2f6a5efc39d1355 0x1c2c3d84bdb8ace 0x14d450489ba8f63 0x63c387875097c3) (w 0x2f865f089f697c7 0x11ac2c84be58a6a 0x2fa63e6883a97cf 0x2f725f5c2cf0411))) (q (q (w 0xf740764bed8fb6 0x280436d821f17df 0x146c26785550fb2 0x1f645ee4bf18a2e) (w 0x2ec0958bf114f6 0x13d4297852d017e 0x14d45f68a090f92 0x179423485908177)) (q (w 0x1a9a5f6c4cf094e 0xd3c3524bf186c2 0x2fd6348896c97e7 0x1ff63cb87fd1655) (w 0x1b6a595c7e10aa9 0x2f944b54bf7906e 0x2fee53d8b2697f3 0x2fe44ba4bfd8a2e))))))) (q (q (q (q (q (q (w 0x2ffe154883897f3 0x110a600c08f0ab9 0x8a42ae829d0306 0x2cba3acc7590fb6) (w 0x1d645248b53072e 0x174c48283390086 0xd2435386a50a46 0x28bc1ed895f1282)) (q (w 0x1d660e486c11316 0x2d4c04e83390185 0x14dc390839d05ca 0x163a597c2b90a76) (w 0x300e1a486a50ba6 0x30c1ce873d00b1 0x2a540748b5305c6 0x14dc60189430656))) (q (q (w 0x8540e482b90a76 0x2fc2601c88912c2 0xaa420d4bf18a46 0x3845ef8b52980b) (w 0x241428d8bdf8672 0x257c5f8876d150e 0x262c5318a2f107a 0x15a445b88e910fe)) (q (w 0x14dc29d81c90ace 0x146c36d8c02980f 0x1da439b883b1802 0x19c43e687e70fb2) (w 0xae42768c070e62 0x4b43d88bec9807 0x14bc2968037042a 0x2a1c3e485170a36)))) (q (q (q (w 0x159c41e883b0fd6 0x2c9a10ac5650ad2 0x85439947b18e62 0x300c4c58a63107a) (w 0xae436081c90eb2 0x1a9a3acc92f1236 0x29e25f6c523069e 0x2fc44824c038bc6)) (q (w 0x85429d853717be 0x1ccc28d85670ad2 0x257c41e876d150e 0xae40e48a2f14c6) (w 0x23a443f891b1316 0x1d641e3892f116e 0xf7439642158d82 0x8544c3475987be))) (q (q (w 0xa8432c421597f2 0x85610a8974945f 0x117a5efc5750b51 0x19425fcc4e708e6) (w 0x20fc587862b0bce 0x2cbc0e28720980f 0x1ce42aa853b0a6e 0x17a42e44b2f8e06)) (q (w 0x13742464c098aea 0x30361ed830e9817 0x303e19a83991809 0x25f2608c56b141d) (w 0x210a609c5e91606 0x298c1828c158832 0x148c1e78399120a 0x305e4fc86a312be))))) (q (q (q (q (w 0x2a5435185231209 0x250410f883d150e 0x24bc4c58c13182e 0x304e10a86c1130e) (w 0x259446e88ad0175 0x14d427a40bb8bd2 0x2ee58180ba982f 0x2ff260cc2490dad)) (q (w 0x6ac4ee4c1b8a6a 0x6f43b54c1d8032 0x29742aa4c1f88c2 0x91c1ba4c218c62) (w 0x26023c2c7850fa2 0x2ec4fc4c238c56 0xf3c4a0895f130e 0x14d441b86db043e))) (q (q (w 0x304c4b5892f1316 0x212a05dc6c1042a 0x9d40ef42158552 0x1552609c5ad0b52) (w 0x7a44cd4c258a6e 0x15c43e641e983da 0x309e0c6810883db 0x30a646e88ad0e59)) (q (w 0x1272615c1c90b21 0x186c2d74c2d8086 0xb9c1124c2f8aee 0x4c007803c85cf) (w 0x11060b984409863 0x30ce1cc81870839 0x30d66008be30ab1 0x86e328821b0cad)))) (q (q (q (w 0x30de1ce81c516a5 0x30e61b0834911e9 0x25c261dc62b12b5 0x18c44ac4c3d8c56) (w 0x1ef63de84f4987f 0x31064b083c91285 0x96a5f7c3df17dd 0x159c3834c438366)) (q (w 0x18ac4954c458ad2 0x31263188928988f 0x1c9a625c5651255 0x63c2ae4c4d8fee) (w 0x3146239850c989f 0x41a629c1bf1355 0x6010801f0002 0x155200fc09d0a35))) (q (q (w 0x1f842ac4c558a8a 0x444104c579066 0x316e181849498b3 0x294c516ca2d1051) (w 0x2cac4194c5d8a72 0x14e4630ca5318bf 0x206a632c0bb18c7 0x232400780130022)) (q (w 0xe6c0c6841c98cf 0x27e42f48c4898d3 0x13445ed873298d7 0x14bc296812d06da) (w 0x2e8441788290f2e 0x2f6e4d18ba086db 0xf3c6344c6d9076 0x303615e8c0c98df)))))) (q (q (q (q (q (w 0x126a638c9a30d91 0xf744cb4c738902 0x18e45174c7587be 0x31ac1b6892698ef) (w 0xf7c1ee83cf1246 0x87c36d86d7123e 0x14e4463889510ba 0x24c429c892d14e6)) (q (w 0xda405d8bbb18ca 0xae41cf89fc8177 0x112c25a84a686db 0x1ccc3e484f10a5a) (w 0x2f743ee87db0f72 0x27fc31b8c750f5e 0xdc018849a873f 0x27f63c1878e8897))) (q (q (w 0x35a632c14b0a25 0x1d42635c14b014a 0x126263cc18f0e4a 0x179c6164c7b8086) (w 0x146c0968bee98fb 0x14dc54387c90a5e 0x313c4d787dd0fb6 0x1d4463a83cf0d76)) (q (w 0x2fbe1ef83dd0e4a 0x129c3e187c90a61 0x30c002812d003e 0x15c1ce81c505ca) (w 0x87c15c8bef083e 0x31d43d7873b13fe 0x1c943a883cf031e 0xf7c1ee86d70c6e)))) (q (q (q (w 0x14ba002c6bb0db6 0x161433f401f8252 0x15720c7c2cf00af 0xc12172c5550286) (w 0xe761e783058732 0x144c5db80b51661 0x16423085330f36 0x10c6128c2d0aaa)) (q (w 0x1f8441e8b3f0eda 0x107e19c84ed1082 0x13c200fc53b003d 0x1bf405d472588c2) (w 0x11f40e482e68177 0x1cee0c2872c85cf 0x92a3a8c55d184a 0x1ce43b1870303da))) (q (q (w 0x30244ba41ed8186 0x30b424d846908fa 0x10c61287dd167e 0xdb461b89ae8497) (w 0xb9c5db47638672 0x1dbc50b83030936 0x1e7c021824b0ec6 0xc63a897d0afa)) (q (w 0x18dc31889830bce 0x27fc1ef83dd0c4e 0x13b435d86db0dae 0xce443f88e9116e) (w 0x67c0708b2e8497 0x139c22388230a36 0x107c616849b09d2 0xdb461b80430bce))))) (q (q (q (q (w 0x1db459f8a870fc2 0xce4125883d1082 0x23a445b84ed0572 0x1e5c3ec424b90fe) (w 0x1400f82e505cf 0x23a445b84ed0d76 0x1605d824b10fe 0x146c2ae80dd0e69)) (q (w 0x210454387e10092 0x148c1b08005107a 0x1605d824b120a 0x4a4096829f03d9) (w 0xddc1ce841b037e 0x2d4c1708c3706ea 0x210c3b687830832 0xcd436d883d1076))) (q (q (w 0x144af83cf0732 0xae427688b710fe 0xe7c36b40058d76 0x2ee35d82b90db6) (w 0x2ea0f6c0dd0a35 0x20dc29a88e9116e 0x246c002896b0a6a 0x2ee53d87a0800b)) (q (w 0x14e4529424b8a3e 0x31721b6c9a3053f 0x23c2ad439f87b6 0x16631800487bb) (w 0x1b6a1efca8905c1 0x14f4529441f9736 0x1d8e2308c2c8e6b 0x1d8a3cdc47f0a2d)))) (q (q (q (w 0x2ec24a4763967e 0x2cbe38c85548f3f 0x262a598c5e70cb5 0x315c5294bb7800a) (w 0x30de29c855497df 0x318e4198c4f8fc2 0x2edc5dd83a10d96 0x12e423c4bb786d2)) (q (w 0x6342104c7588a6 0xaa459844218676 0x24ba63fc9091663 0x2b2c3644c81976e) (w 0x2b8c54589e29907 0x32161d186ca9517 0x22c42a285470eb1 0x18dc35d885d190a))) (q (q (w 0x196a458c895118e 0x31543ac8c87854a 0x20cc58787e105ca 0x225442e88b11062) (w 0x320431b85e7118e 0x2b745db89311212 0x24c448485e70d76 0x151c39d4759976e)) (q (w 0x1cee2aa8c550aba 0x1b6c458cc4f1081 0x2edc49887590d76 0xe9436647599902) (w 0x2ea43904c818a8e 0x31ba5d4cc851902 0xcc28e4c6f8676 0x20243284c89806e)))))))) (q (q (q (q (q (q (q (w 0x323604886589917 0x27fa393c9bf0e4d 0x2a1c54a4a85950a 0x32460e48af8991f) (w 0x1e5c2964c938bc6 0x9bc1584c959052 0x4243a587ca992f 0x18dc2408afe9933)) (q (w 0xa4016851495ff 0x44009803a9937 0x19dc33d8bd0993b 0x26b62b589ac97a3) (w 0x143c288815b143d 0x327e337858e943f 0xaec1704ca185be 0x19b405e42bb816e))) (q (q (w 0xd3411d40bd96d2 0x11fc28e4ca383fe 0xc3c1428310994b 0x15fc2c0881c850b) (w 0xe8429e87bc994f 0x203c0e647bd8d16 0x1ca43b387530556 0x12dc13f8147135e)) (q (w 0x323432982650342 0x2b8c54586c90d96 0x2c3c4f1858d13e6 0x20fc3f58ab31346) (w 0x1abc340883d1076 0x73631885d50ac6 0x1b5a132c3430639 0x1abc3478631039a)))) (q (q (q (w 0x9fe1d486ca839b 0x2b8c36c81e71639 0x102407b42ab8d1e 0x16ec0f3831d0642) (w 0x55c03644b78d2a 0x186c30c82f305ee 0x10041c6472983b6 0x2b645bf47538d8a)) (q (w 0x27ce33782de8ecf 0x2a2e3f5876d1941 0x1a242b287271921 0x2c7652288088e4f) (w 0xe9c19a81c91515 0x76c2d54c8d8d02 0x32a61cd8bfe9943 0xf9e186816907cd))) (q (q (w 0x279c4d485b90622 0x17640f787e7074e 0xadc2ea856313d2 0xe3c13483948bb3) (w 0x32b635986d09957 0x121e24384891335 0xc4a244c0bb0935 0x1dfc1138109082a)) (q (w 0x1f1c3e58a170e96 0x12142ef80431692 0x10560f780e70d2a 0x1a5428e8b2d0b75) (w 0x1a40338622995f 0x32c606982f48c47 0x18640364cb386b6 0x18a44ce4cb58c36))))) (q (q (q (q (w 0x32de34a8a80933b 0xc3c3bc87910839 0x2a5265cc69901ce 0xc3c65dc77d0e6e) (w 0x47265ec69901ce 0xa4013819301e6 0x1ae429a8b28997f 0x330629a85589653)) (q (w 0x4740c18c830ab1 0x1504014802706c2 0x21c2641c6af0d06 0x10fa661ca95136e) (w 0x320c07e816f07de 0xb5c661885706c2 0x1504005800905b2 0x22aa662c8630d06))) (q (q (w 0xa3c04448ab86aa 0xd8408e843d0326 0x2eb426f8cc310ae 0x22141f886f50de6) (w 0x22ac40d82d7198a 0x9c006800b0012 0x1a0c2a086770052 0x64c2a848ab90c6)) (q (w 0x137c6618857023a 0x2437a86f3175a 0x21bc33b8029004e 0x3316431867d0e7e) (w 0x215c54381ed1905 0x1abc3668cc3105e 0x7b634c86830a82 0x33141b08cc31031)))) (q (q (q (w 0xb5c1bc81ed110a 0x218c341854105b2 0x3441188ab072e 0x1cfc43780090016) (w 0x1cc441441ed8cfa 0xde665b881685af 0x13c423588730bd2 0x2c00487b9150e)) (q (w 0x1ad43684c83801a 0x150434182c710ce 0x1b44641882e8da3 0x7b442f83550d4a) (w 0x1a0c2a088ab072e 0x24005800d1046 0x7b633e873f10de 0x1abc364854118bd))) (q (q (w 0x15040f686fb110a 0x2c00688230d06 0x19f439f886f0012 0x1b461d386d283db) (w 0x28643f182c71036 0x22ae006800b0012 0x17bc32d82a91009 0x2401585ad0ba6)) (q (w 0x19ec016800d0016 0x320c23588729907 0x20c43dc8b0f09e2 0x1a0c2a088ab105e) (w 0x21ac33e873f10de 0x2c006882303da 0x15045a241ed8012 0x206c63088669157)))))) (q (q (q (q (q (w 0x15040f682c5059a 0x2439f886f1046 0x7b633e800d0016 0x1bd2630ca870a2d) (w 0x1532641c3f10df6 0x7b4662c06100ca 0x331e5fd8cb683db 0x1742664c5e90b59)) (q (w 0x137c2a84ccb891a 0x2f863438be0999b 0x21c60c68a5710e1 0x17b443987271009) (w 0x2c00485d30bd2 0x5bc0cc4a57801a 0x33460928121199f 0x2672669c6991379))) (q (q (w 0x2d224cec4850ad6 0x158c24286710e6e 0x335e154888099ab 0xaca66cc3630d4d) (w 0x336e11d823f0516 0x337603180270056 0x337e2b385690e05 0x157a670c6af1629)) (q (w 0x1aec5834ce38312 0x150439f801a960f 0x3400580090a66 0x339e12b860e99cb) (w 0x21da674c6490111 0x15942b1881d0c7a 0x33ae006800b0012 0x5160a3814509e9)))) (q (q (q (w 0x10740a1814109e9 0xf346194141828a 0x51614782b08287 0x51e314856b06e5) (w 0x2c00481ed1041 0xebc1c641ed801a 0xadc3f1885f06e7 0x340058009057a)) (q (w 0xa7432a43cd83da 0x216c405835f046e 0xaf40a3c1470e66 0x1b1441188670d02) (w 0x2c004802b0d5a 0x1a5c2b58027001a 0xac0a34c338baa 0x175434b856b004e))) (q (q (w 0x51c3408822828f 0xfc443382bd0d7e 0x2c0048c330dea 0x21cc43e86fb001a) (w 0x205c26f862710c6 0x191c106800d0012 0x22432188790016 0x33b631085ae828f)) (q (w 0x2c00486fb1041 0xfc43f14cef801a 0x2c00482bd079a 0xd5417b43cd801a) (w 0x217a679c85f19e3 0x7b4193832b177e 0x271e34b81ef138e 0x271c42d89f11041))))) (q (q (q (q (w 0x340058009078e 0x205c2b586f50c4e 0xf3400680090016 0x205c2ed887919de) (w 0xf36006800b0012 0x51c1e6867319d9 0x137c323864304ba 0x2c032802b0112)) (q (w 0x51e4318063005a 0x2c0068c331041 0x18842d788730012 0xb4032802b0ce6) (w 0x21e414c862700c6 0x2c32488170c8a 0x208a1e6c00d0012 0x3400580090d62))) (q (q (w 0x33bc2a886f4938f 0x51c04383f9079a 0xf0c21f414790c6 0x60407c8113177e) (w 0x7b403180610012 0x149c6618cf28227 0xac08981931032 0x1a0c43181ed0052)) (q (w 0x2c006882310de 0x10c417c41138012 0x2064661885f05ee 0x2c004802b0326) (w 0xf360f68029001a 0x3e409283611041 0x9c08983cd0302 0x21bc34188630052)))) (q (q (q (w 0x24005800d1046 0xa40158cf08227 0x2fc3de43cd83da 0x2f3429c81128a4f) (w 0x1b8437588230272 0x2c00486750d8a 0x51c1fd8061001a 0x9c1b0811c8227)) (q (w 0x178c39341398052 0x295c3b588730dd7 0x21dc31e8879138e 0xadc016802b03de) (w 0x2400683cd1036 0x33ac1b847278016 0x8ec40b88730ba6 0x216c50a89f106be))) (q (q (w 0xcb418881e70e4e 0xac1e6881b056e 0x9c006800b0012 0x39c34c86fb0c4e) (w 0x1f1c3e587f70efe 0x5cc09c8819152a 0x2437d86f502fa 0x4e61fd800d0016)) (q (w 0xac17b843305f1 0xeb2393c1ed0052 0x20821d6c70f0f0e 0x240a381130272) (w 0x44e431800d0016 0xbe439384250ded 0x7b4014802b05ee 0x51e075851a8273))))))) (q (q (q (q (q (w 0x1e1452b8a8706f1 0x2fc42b83610d4a 0x2c00e80090f7a 0xe844288849001a) (w 0x2f3443786990d6a 0x21f437886c310f2 0x3409c881b056e 0x219c1e3800b0012)) (q (w 0x1c3e67786f707e2 0x27c443788ab10e5 0x21f442b885b17e2 0x1bc2393c32d0656) (w 0x339438747878cea 0x3409c881b0e4e 0x1ad43c3800b0012 0x33bc37b83f110ce))) (q (q (w 0x3400580091046 0x21da09cc11310c6 0x60c5f7470f8b9e 0x149c42b8361087e) (w 0x208c5e6853910de 0x3400583cd1036 0x19d415b87270012 0x206c43383c30d5a)) (q (w 0x1bec1e68a9d0de6 0x34411806300c2 0xc423c3c0090016 0x79c5d747bd8efe) (w 0x218c3c38820938f 0x24005800d0226 0x79c2e888768f0f 0x1ccc18685610ad6)))) (q (q (q (w 0x212400e87850ef2 0x2d3252bc2bd10a2 0x20745e985610e66 0x1a1439383a114ae) (w 0x136c43386b5057a 0x3400586990a72 0x109417c47278012 0x224393885f05ee)) (q (w 0x1bb41f883f907f6 0x208c3c383c70dd2 0x2401581130272 0x7b4014800d0016) (w 0xf34410411390c6 0x4e6006800b0012 0x2409c8c5d1035 0xf6c349800d0016))) (q (q (w 0x221443386bb10c6 0x2c00688230226 0x49c1c741398012 0x1ae436d852f078e) (w 0x1bb610385d0879b 0x1c9e34283df0d95 0x22143c3c6af1155 0x26a43ec48ab8226)) (q (w 0x1584664887694af 0xac53d8731196e 0x1a4c2a08b27005a 0x22143578863056e) (w 0x1fd440d86850226 0x34015813910fa 0x22ac439800b0012 0x7bc2428bb08e63))))) (q (q (q (q (w 0x41c3ba83109157 0x1942a68c9a8eeb 0x7244ca4b4d80c2 0x1b341cb83cc97df) (w 0x2a1c4d187c9107a 0x19d428d85390f86 0x20640738cc50e7e 0x1cc400d8b4d0a46)) (q (w 0x1a4c0f686af0d0a 0x206c4318113110a 0xac09c887d0fea 0x208c0058009001a) (w 0x44e004800b001a 0x218c15b83291971 0x3441183a7031a 0x44c43580090016))) (q (q (w 0x265c2408a268273 0xc4465281a10e0e 0x1de454382bb05be 0x2144424801d0eda) (w 0x6860738699056e 0xca40d087dd14a1 0x208c1d38685031a 0xf44004800b001a)) (q (w 0x44c435813907a6 0xf141c7413990c6 0xaee2f686a88343 0x22121e6c16f01f9) (w 0xf241ea87e31476 0x3f40ba830f02f6 0x34005800901ba 0x44c435832903da)))) (q (w 0xf464318699056e 0x1cc619483c913d9 0x314a39fc4810a2d 0x3ac18749ed838a) (w 0x1a6415b832907a6 0x1d7 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,153935386189829),(1,15089787958356128956422),(2,628927947817533868759673430069),(3,14794586003383372529668),(7,927837191354343568),(8,927837191689978000),(9,927848737300267152),(13,954869784503271508),(15,190223699370013),(23,106663500726279),(28,106663500726409),(29,873787398286360708),(30,873790147803627652),(31,896322989347455108),(34,145138219417609),(35,10201727113),(36,1376393),(40,1121496924677259414),(41,3514697),(43,1126029113553207459),(44,14610163604140780027908),(58,14942214005766452543494),(62,873787398823231620),(63,873794545850138756),(64,932351786366419076),(68,113261375897733),(76,1712334),(80,15643064168782196015123),(88,954869236425367636),(93,2810185),(94,114859316620719919984779289),(96,10182836931263069331474),(97,10182981046451145187346),(98,923343489412268188),(107,810733705035423890),(108,954848893111279762),(109,954862087519248530),(117,1396151622304178207),(118,1582161660512826952449269436645382),(123,86871620378770),(124,100065759912082),(125,100066162573463),(126,100066162565266),(128,7768455067109108246926667681275929),(137,12953501829),(156,100064484040729),(160,841895945059655224072612544541),(161,11806208973589243666463),(162,131403519197352),(163,188024407646239),(181,15495544262687186960406),(199,1126029113553248419),(203,88521290514584),(204,105563922088092),(205,105563922088088),(206,105563922071704),(208,5071077827318879516736628261617818),(230,69827377815653),(239,810742502202319010),(240,1026915284316102818),(241,1026919682631049378),(242,1026919682631073957),(244,17115392637100354808231985657279463428),(246,1466501),(248,2089281327771555914135819929124868),(250,869299193969549462),(259,819750800968704162),(260,1035923583082487970),(261,1035927981531660455),(262,1035927981531652258),(266,1441187618913329177),(267,1053961619547922469),(269,202317521821733),(270,1711436585059000380),(271,1720444884831658039),(291,856686849345624487141763497988),(292,3137879),(293,180877582188566),(306,9187334333254019203238),(319,14020088513050674896941),(322,93696104703966975552249878),(335,208915598368821),(341,63477898356985089610048785162835910757),(344,97318457409704),(345,105564995961004),(349,1121523315305283753),(363,14056968488200189001778),(366,869297544769216676),(370,2883613),(371,2892123),(385,3481929),(386,11806208975238712434713),(388,27716927558),(395,6752323574330410852500),(430,58337681405927365620793497),(434,74961259993875254596665493),(437,1153058409308528856),(438,229256563482677),(439,2695465),(440,13208400242012188368994),(441,75564985024913520991813802),(444,1540357529418350738),(462,11806488200064876847129),(463,38388007008286933369937973),(470,1541621604640814286542195166150660),(478,105565801365684),(479,3187019),(486,100066363891858),(488,11437828102495560310837),(494,23623073809),(495,115154464233165297031725076),(498,1582186424452580546205703156662278),(499,28317910118355443368521985416112884873071251554310),(522,3800322043949963616281),(524,3547457),(527,38388007008286937195200572),(528,11806208975237974138905),(544,77379480572492335946268831),(549,22012559367),(566,11953940565911115702338),(571,116561924366530),(572,125358017388738),(573,125358554316997),(579,2089263990565602016948735816286212),(580,188573224058888),(582,13826056386),(583,15436669122),(584,15436726471),(601,128656686538949),(603,487326722305566030802094494511378922750022),(617,1827025),(625,1121523313090568337),(626,1712332),(633,70124818809618394554597512),(659,37782068075192860230959129),(679,2080991),(681,1126024165750907043),(708,14093884496544902160443),(709,23622852633),(712,1603338648727093284),(714,25703718944),(748,170160791662745329836361002827617564491782),(782,15906717924),(783,9408911464061330014378),(785,130307833233565),(797,14093884496544902504551),(824,15790962431128886853682),(838,14757953769649577033780),(872,14020088509750529499189),(885,36876591411788274305744937),(886,589329282504743889796995547298),(897,14351864145614343290884),(898,8781690634857772146851),(899,14499438098204019703812),(900,1541621601013594069809542570573828),(901,14647012050793696116740),(902,210015244263479),(903,8781695123062088835174),(904,1878104956851929204),(905,208915598884980),(906,128657424261221),(907,12581201933008072622148),(908,23690281008),(909,1153058409375244457),(910,27716927510),(912,14315015698961427202052),(913,8523251548799699968169),(914,1531332182986686549),(915,37783433138757914365149204),(916,4807512977101702409210746941603972),(917,1121522215793655977),(918,1582216129875072045039775274549252),(919,14610172612439680614406),(920,11806208973589176557600),(921,15532708014096953131058),(922,1711436583582261301),(923,3514711),(925,7139717689070960115410335992692740),(926,3252501),(927,22952198223),(930,3449113),(932,3514649),(933,3547417),(935,3514715),(936,7139601313035786873713573201231876),(937,9408686257138436554922),(938,1148524020402397338),(939,1153058409375244441),(940,9371756729744275439675),(941,3449129),(942,10330415394599735599124),(944,3547433),(945,1896123751997972505),(946,1153058408301600951),(947,1724939137200955433),(949,1044962122512498852),(950,3449141),(953,115154464233165297031725092),(954,2393462999139871937875617673019400),(956,3449143),(959,3547447),(960,8926339113),(961,3416379),(962,571694649324557965884052447931441430446084),(963,69827377799253),(964,1153058408301502617),(970,21542699040),(971,3383643),(972,2711877),(973,22952198211),(974,3285317),(975,188573224058948),(978,3121495),(979,15302197353),(980,2695479),(982,11400610312290661318692),(983,3219787),(984,4501537042519412146226),(987,70126220762173494508462216),(988,3449173),(990,130870573657116822674391062),(992,27716411417),(994,1076469725167599760),(996,3416411),(998,15385134061507276718130),(999,106663500726277),(1002,106663500726289),(1003,106663500726417),(1008,3514721),(1009,873800593164091450),(1012,106664776065169),(1013,3449189),(1014,9187302805307043135638),(1016,3023201),(1018,1121502422638174372),(1019,3481959),(1022,68623870008747078466885314909317414916),(1023,3416427),(1025,3481963),(1026,873790697559441448),(1030,125356406562981),(1031,1711437685778292789),(1034,1026927378541199460),(1035,1035934577795940454),(1036,873787398353469464),(1037,873797294629208116),(1038,1053948976305422442),(1039,1144020968852832382),(1040,136352462291090),(1041,106663500726396),(1042,873798394140835894),(1043,873803891698974784),(1045,1148547113099608242),(1046,11474167581912007639088),(1051,3137628),(1052,31132238202054700417024041),(1058,1153058409375342773),(1059,98967523492005),(1061,11806208974138462511129),(1062,186924762046469),(1065,9224444022773874507949),(1068,35062686146509022262108228),(1076,13134604255219359170645),(1080,4280059002999940751385),(1088,96716463916148333144834089),(1092,93091568209850847520530473),(1093,68916889258320926755881154),(1095,68915560935102388437794964),(1097,8412674665499403288723),(1099,93091900251240875556249641),(1101,9187311813598091051032),(1103,7010591510958326505635),(1105,75566645434564681091612874),(1107,71939609680752668994322564),(1109,463901001746030617),(1111,37783211962478264041513001),(1112,3137661),(1114,619041959399953867503096602819),(1116,208915598835771),(1118,1126024165952233619),(1222,6789217068525546659988),(1223,8449581680390569484436),(1224,8560329705973257527465),(1225,9224444023324234260675),(1226,4612235513113841729572),(1227,14462598659850004201478),(1228,1603345245797105749),(1229,1582191371073917402547305542893572),(1230,196819762872423),(1231,14020088513049668362293),(1232,1720444884026351671),(1233,3416445),(1234,9224241336049013792922),(1235,495453140528414790),(1236,3383607),(1237,1541626551262151142884897198227460),(1238,13208400240362920927270),(1239,14499483139698522718212),(1240,5071191731404348128952244067500164),(1241,12655029451596168396860),(1242,5050904368227150619115949481279620),(1243,2810197),(1244,1126029114962755762),(1245,1531287651759128661),(1246,93696104730989123407855641),(1247,3481957),(1248,75566018042581648525205658),(1249,93092785762508758556491812),(1250,2941239),(1251,103671550775930616767987734),(1252,1126025815018324131),(1253,2941225),(1254,108504929485408270180204580),(1255,1711436586065338421),(1256,1121523314097201315),(1257,13355992209000575574090),(1258,9408915964909761839248),(1259,13355992209000575574058),(1260,1071985917487964323),(1261,11363757331797856657444),(1262,8560320698774942400676),(1263,959382179283705925),(1264,9224430507026854420650),(1265,13134604255219493412900),(1266,13134550210374361849892),(1267,3383655),(1268,1603338098971156521),(1269,1053937981860438181),(1270,12629004730224578821920678820347691012),(1271,3383611),(1272,1153058409174016169),(1273,93091568200840899285393444),(1274,1711436586065756220),(1275,3407964),(1276,1153058409375342775),(1277,106664910282897),(1278,2629947),(1279,210015244697707),(1280,3383679),(1281,2924853),(1282,1121523865061073065),(1283,3137865),(1284,3416405),(1285,1040457421158785193),(1286,75264192375509168277454984),(1287,60480119693410),(1288,3514709),(1289,75264192600692998406480008),(1290,1153058409308233897),(1291,3481897),(1292,14020088509750529499195),(1293,1121500773102297238),(1294,93696104703966975552176153),(1295,4645206653716252189627536037249156),(1296,2793564),(1297,869297544769233046),(1298,1148524020133961878),(1299,1540295948444819481),(1300,972894631594852509),(1301,89464347867014655371411464),(1302,1715941285204770878),(1303,1657385142991577129),(1304,18445208847524088707027657206951624708),(1305,3137917),(1306,1044962122311188591),(1307,11400650854583918886972),(1308,9731743845),(1310,17248551039),(1311,2629943),(1312,2941281),(1313,2548009),(1314,3416421),(1315,13134604255219359170637),(1316,3416373),(1317,1153058408301600949),(1318,2629941),(1319,1153058408301519029),(1321,1711436584052023349),(1322,2892105),(1323,2892087),(1324,927846537807249552),(1325,3137889),(1326,1589840495638397038),(1327,9445881521098727342287),(1328,107900466575597107100811272),(1329,210015244730430),(1330,3375136),(1331,1148521271623344282),(1332,1121499673590669476),(1333,8781695141208057634985),(1334,869295345343127705),(1335,69827176153120),(1336,108203214755541699464314918),(1337,1724947384947867740),(1338,108203214782563847118823494),(1339,6979715104),(1340,202317119365161),(1341,3383639),(1342,208915598835819),(1343,3121493),(1344,22952198247),(1345,8389451808),(1346,196271349350507),(1347,3449175),(1348,3121461),(1349,1042380575764436679594187595812),(1350,1121523865061089461),(1351,1657385142991724585),(1352,2892117),(1353,1121496924677128255),(1354,22951682073),(1355,25703661638),(1356,572024230804766782),(1357,1720444884831707191),(1358,1153061708312854715),(1359,14161240209),(1360,1531274456545533977),(1361,89464347867014655371427848),(1362,56631627579477),(1363,4501537042519411966002),(1364,2576168112700718207387145727426622),(1365,2810167),(1366,1826961),(1367,9224444023324234539210),(1368,250093509754444113242552156201),(1369,3449191),(1370,3137895),(1371,3137847),(1372,115759000938956105846243366),(1373,886400735498763035597200613417),(1374,762606126184761796834097397785),(1375,193520221036569),(1376,619042261631404247767808622746),(1377,1040435979809480854),(1378,7859159751647963676819),(1379,93091568025198314727579684),(1380,1121524415823224872),(1381,3121505),(1382,869299743725068346),(1383,1715941285204770926),(1384,14130768977492932526140),(1385,65289853400927223680278664),(1386,9224227824150620053658),(1387,3023207),(1388,3137905),(1389,25703596136),(1390,572024230805094504),(1391,3121511),(1392,2892119),(1393,1612358492500041766),(1394,77380439803184168507408544),(1395,1148554807130644625),(1396,23019094048),(1397,50581897404441),(1398,208915598835804),(1399,1121513417351569553),(1400,1810577),(1401,141304358510737),(1402,591806673925196236353848246467),(1403,1711436585663029340),(1404,13134604256868827963428),(1405,14228807843),(1406,4316853399310570020889),(1407,69827176611919),(1408,572024230805094503),(1409,69827176611943),(1410,881490385810775306391895572581),(1411,14093884494345342033979),(1412,1126024165750956213),(1413,180326887120964),(1414,28253675588),(1415,3481969),(1416,210015244214327),(1417,572022031244943464),(1418,14020088513049064382517),(1419,9187550532427633672358),(1420,1058470171340398770),(1421,1058471820607840434),(1422,3023205),(1423,9224435015574619766895),(1424,1616862093402620014),(1425,28522168424),(1426,210015244755054),(1427,3375196),(1428,69824693149751),(1429,3514460),(1430,2941271),(1431,6980075568),(1432,24696594473),(1433,9224435015574619504751),(1434,1126024165750923445),(1435,9224412494276874133685),(1436,9445881521098995851486),(1437,7859159753297432559763),(1438,2535603293492750608089669339357206),(1439,3449161),(1440,1148554808674230456),(1441,1715935235877281860),(1442,563017030409355349),(1443,1711437685778710620),(1444,188021186420761),(1445,93696104730989123407880217),(1446,14497259653),(1447,24093048902),(1448,9408681751339450286230),(1449,93091568025199964062130212),(1450,972894631594918084),(1451,14351918195407746891782),(1452,1153058409173942441),(1453,102266795630643),(1454,767558490066956874748384395302),(1455,93696104744501571624558630),(1456,93696104744501571557335078),(1457,8633941019887496151101),(1458,9224444022774277382349),(1459,524942193923226595085950009476),(1460,1711436586065240093),(1461,24696938599),(1462,9482495752530923241638),(1463,1076488965346123938),(1464,4686022494356884643895),(1465,1720444884831625247),(1466,69827377873000),(1467,139653412741222),(1468,102266796171322),(1469,17047142519),(1470,115459500160690985425125494),(1471,1657385142790397993),(1472,8523251547150365376681),(1473,4827795385798881102874204657811588),(1474,619041959399944849308121579690),(1475,12987345580991273508922),(1476,3121521),(1477,4612235521360984342588),(1478,37783433390989183734480944),(1479,819738699427684393),(1480,24092983400),(1481,28253798422),(1482,819747501359243321),(1483,75566534551416262752616611),(1484,1711437685778710588),(1485,1724947384947867708),(1486,25703145497),(1487,954846689523851287),(1488,25502392436),(1489,1071984270166999111),(1490,9224227824150619938979),(1491,1071984270166769859),(1492,960756323050554004450878554116),(1493,4686036009554618966108),(1494,122607761547410),(1495,103669742715787666243502102),(1496,315282214042779673),(1497,1044962122310148135),(1498,122605748281490),(1499,76773431130065104401817653),(1500,1126029113754673330),(1501,139650460000379),(1502,1126029113553232035),(1503,101167217918085),(1504,1477237857080123417),(1505,93696104730990772742447142),(1506,128658163048593),(1507,115461049669148541612638267),(1508,864791192536604731),(1509,1657451116910960664),(1510,14295908485),(1511,8338932739496235008195),(1512,71939757146614470708412578),(1513,619041959399944858654171676834),(1514,7859182271295569412253),(1515,4827795385798881102874204188049540),(1516,96718677547955176495046704),(1517,27985420404),(1518,2883669),(1519,1062977070912282820),(1520,6778749013),(1521,1541621599501957116888347532460036),(1522,7785455701),(1523,1603338648727232548),(1524,14130755464495027208242),(1525,8486326531056171548839),(1526,1153058408100192409),(1527,37783433323428591448793129),(1528,1153058408100274329),(1529,1153058409375260825),(1530,139652204781652),(1531,572024230804947006),(1532,8449626716386306343107),(1533,2809948),(1534,7919599686),(1535,3800322046149255421993),(1536,2883601),(1537,202316918038569),(1538,11806208975238779568169),(1539,210565000421417),(1540,1121527164602982598),(1541,16040648898),(1542,93696437024585678647123990),(1543,11806208975238712434729),(1544,60480321028199),(1545,70126147164355531113824418),(1546,3137857),(1547,186924762046484),(1548,1544804499364692078),(1549,7919542342),(1550,8560320698774942179491),(1551,1044962122511458341),(1552,572024230805037148),(1553,136355146358895),(1554,2883661),(1555,10330469446041131466760),(1556,4665206772184756009858194104090628),(1557,13134550210372348321833),(1558,1477237856945905689),(1559,1058471819668201636),(1560,62266099929281262238433412),(1562,7139635984424568453294281191522308),(1563,2883709),(1564,1121502422502916120),(1565,1053947874444697664),(1566,1053967665653997668),(1567,1035933475935215680),(1568,9371810780636921716795),(1569,837765199746654375),(1570,14499595759925105573892),(1571,1053941277374930996),(1572,1035926878865449012),(1573,1053941275630002228),(1574,13245311748956968730674),(1575,3514493),(1576,8449599696438547857603),(1578,23623344205),(1579,25569230880),(1580,74961001748459372992938128),(1581,233653200797764),(1583,3121244),(1584,28253798470),(1585,3121277),(1586,8117526774614708166811),(1587,927840490963058740),(1588,96718677547956825963823129),(1589,98966449619093),(1590,25703719028),(1591,96718751605150747711578137),(1592,1878069772278464604),(1593,180326886924296),(1594,15302484165),(1595,1657394488840413225),(1596,1582186419313723367543556622385158),(1597,12101532525202183102489),(1598,180324470693913),(1599,1657423630193664052),(1600,14020088513050674946077),(1601,9408965514402811355323),(1602,14020088513050674946093),(1603,202317119201321),(1604,22952198151),(1605,27918188648),(1606,127244054668888038971973673),(1607,28253282329),(1608,107598678072269438676541481),(1609,13134604256868626243625),(1610,209465153126474),(1611,103915728519336),(1612,12654718653737749102600),(1614,62266099888742817472839812),(1615,13134604255219358785572),(1616,8707908163813707784361),(1617,75264192600692997936677000),(1619,1053969321632612458),(1620,4612149924927094841385),(1621,9224227823600260194458),(1622,1711436585662906428),(1623,3837386691973973590038),(1624,7859159753297432559769),(1625,9187437918794227794073),(1626,8744815162755311075460),(1627,2801767),(1629,20871307289),(1630,279253966913945625),(1631,7121271975399308599429),(1632,23623016480),(1635,843868),(1637,8781690634858309107878),(1638,16040845470),(1639,105563922071703),(1640,65289078637662383513960584),(1641,11437260579666835947545),(1642,302093037177419970027303878681),(1643,11806208974139200823337),(1644,1153058408301404313),(1645,70124781916129697379680392),(1646,1044940679015637125),(1647,14352021807335429160964),(1648,14020097521897586565173),(1649,193520220741657),(1651,75566645439072129009541295),(1652,9408915964910231601285)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1954235,get4 s1954235 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1954235 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1abc29e8a2d19c1 0x28b614a808887a7 0x1f8a51dc29b081d 0xa443074a51871e) (w 0x1e3c4d18b149867 0x31763238ce898a7 0x1074398839714a1 0x7b4006800b0012)) (q (w 0x44c43588630652 0x18c03081a0883b 0x24410473183da 0x26aa528c00d0016) (w 0xdd4233846304c2 0x5042788b530352 0x1db439989ef0832 0x20bc41488350f72))) (q (q (w 0x742a086b514a6 0x1a2c1cc88511092 0x2f0c18780e91046 0xca4006800b0012) (w 0x218c1e48699056e 0x208a0d4c11310d6 0x6a43bb89a30e6a 0x6a6006800b0012)) (q (w 0x3f45d6817b0de9 0x6a45a6801a84c3 0x118e004800d0016 0x6c23185231041) (w 0x3400580090352 0x10720d4c13910ae 0x60c0cc817102da 0x9c18780dd023e)))) (q (q (q (w 0x21ac19480610052 0x4e442b82b70226 0x68220ec8630d32 0x1840cc817102da) (w 0x5b636281ed00c6 0x18c03083c507a1 0x2ac21e8c2d90226 0x265c3b58873188a)) (q (w 0x7bc0f584cd10ee 0xc3c186808901d2 0x7ae1e38403080a 0xb6403180610789) (w 0xac0f544638226 0x2144424802d003a 0x28b200ec699056e 0xe3c1c684df02f2))) (q (q (w 0xe9c00e8a9d0dea 0x21bc40284631046 0x148c34f86a106c6 0x3ac1e8811f023a) (w 0xca40f68029004e 0x4e442b886310d6 0x1f8c528816d0d8a 0x24006800b0352)) (q (w 0xde200ec11305b2 0x47434f8a9d18ba 0xa401380fd023e 0x29440b6813910ae) (w 0x3400581a90fc6 0x1cdc08982d90012 0x6820f5c01d0efa 0x18434f86f502f2))))) (q (q (q (q (w 0x68636281ed00c6 0x44c16c81750e61 0x2c0d487e30d8a 0xde60f58009001a) (w 0xde408f81a10239 0x4e442b8029004e 0x6a43f18a5102da 0xb64004800d0016)) (q (w 0x2d320d0c1eb0226 0x189c54741eb8a46 0x136c65b870e86f3 0x81c3c083790de2) (w 0xd8c34f86a1100a 0x22407e811f023a 0x1cdc0d08403080a 0x743bd877d161e))) (q (q (w 0x1f8c3628a5102da 0x3400580090352 0x44c4358029004e 0x7609c885705b2) (w 0x208c5e683d310dd 0x3400580090cea 0x7459488848113 0x21ac43e852310de)) (q (w 0x218c09c88570226 0x1de441e870c8273 0x2214089886b10c6 0x1c34442416d803a) (w 0x218c089886b003a 0x1064044841c8343 0x4e40b681a11086 0x1a6400e888507aa)))) (q (q (q (w 0x76089886b10c6 0x2efa044c53d1959 0x7442f81ed064e 0x108c29c87948273) (w 0x2064154818d1046 0xd641ad8397100a 0x2401582f705f2 0x7b4014800d0016)) (q (w 0x7442f811310d6 0x2c00488210272 0x1abc411401d801a 0x44e006800b0012) (w 0x18c03286c70c41 0x5b64d1878e8273 0x216c1a685ef19b9 0x273c41a8419181e))) (q (q (w 0x219c17c86b51036 0xfdc200886b0782 0x18c03080290056 0x208c43e801d03da) (w 0x686004800b001a 0x17bc0d4c6fb19b9 0xde600e834d16b2 0x16c42d685770c41)) (q (w 0x18c01680650056 0xa641488b8487a3 0x2c0328209010e 0x1bd21e9c6c3001a) (w 0xc941a7869d176a 0x188436183d3063a 0x18c03280090b2e 0x17a41bc801d03da)))))) (q (q (q (q (q (w 0xd0c17b43d387a2 0x740f680290056 0xaa41d38b8c883b 0xa6410444638d0a) (w 0x1bec18e86f308cf 0x1ac423188270692 0x19cc2bb88790c52 0xb401583d30b5e)) (q (w 0x107440d801d03da 0x174c1bc88051046 0x21f41e885e9102e 0xde600680090016) (w 0x6861bc83c70341 0x16e41c687110fe5 0x2e121bcc5610ce6 0xde42d786210272))) (q (q (w 0x82404382990522 0xd241f5831d03ce 0x1d6423187e3104e 0x201440b868f0c62) (w 0xf442e985ef0bd2 0x1a140d088850226 0xb4032802b1046 0x206c00e81ed00c6)) (q (w 0x24006887d083a 0x43c07b402d8016 0x43e2428cae80cb 0xc74192834f01ed) (w 0x4e614b82088227 0xaca0d0cb2d0a39 0x1b6c4424379851a 0xf4600e83c707ee)))) (q (q (q (w 0xac1e9c5ed1945 0x2efa20ec01d004e 0x1a4428d470f83da 0x17242e989e48e23) (w 0x21dc62e86f30ce6 0x1464333869508fa 0x1c4444286fb0a36 0x7244138857197e)) (q (w 0xb443983350672 0x24006870f1036 0x7418f80dd0016 0x1a92398c32703da) (w 0x26ea0d4c3270352 0xb443986870a82 0x2400688231412 0x5c40cc47358016))) (q (q (w 0x13c23bec31b023a 0x1bec35247818a82 0x2c62e84668f2b 0x110c0b780f69087) (w 0xce442d81a9045e 0x34387881b1032 0xc7c37d800b0012 0xc9c0f683f7063a)) (q (w 0x22e441141a9803a 0x21dc62e8a9d10ce 0x6a465f851b0d2a 0xfdc37d831f01ba) (w 0x7b4006800b0012 0x7401688730d0e 0x1cd43e1832710fa 0x3740f3810e9093))))) (q (q (q (q (w 0x740f6831f063a 0xb443985d70ac6 0xac1bc823690a3 0x472015c063004e) (w 0x1024015831b0332 0x740308029004e 0x215c20e881710a2 0x21ac19a833710b6)) (q (w 0x21f4387881b1092 0x2c004800d064e 0xc7c06e87109093 0x215e193801d03da) (w 0xcd442d877d0055 0x184014802710d6 0xc9c387881b003a 0x9e0058009001a))) (q (q (w 0xfac43386bb07a1 0x298a014c885003a 0x9c1f588670d76 0x1f0c00e8857078e) (w 0x212444287351076 0x1aec1f587e28057 0x18c40f382ab063a 0x107440b806195c6)) (q (w 0xce419b885b104e 0x2124442802b1032 0x206c39a87f31076 0x2c004887d0e1e) (w 0x21cc00e81ed001a 0x2212015c327005a 0x10740d4881700c2 0xce419b885b104e)))) (q (q (q (w 0xb443981ed1032 0x744148a011566 0x20bc43e870f1036 0x2400683270056) (w 0x1a4401440618016 0x7401383f7110a 0x10744288816804f 0x2c004873110b6)) (q (w 0x1840138327001a 0x1fac5438a0110fa 0x9e015882f1052 0x1bec41181cd1109) (w 0x21cc006800b0012 0x1fdc25b4029805a 0x145c31887c7110a 0x740f68485134e))) (q (q (w 0x1a542b181eb0012 0x205c01688730baa 0xce442d802b883a 0x1c3c40d81eb1032) (w 0xc9c006800b0012 0x24013801b1042 0x1b6a013c00d0016 0x63462b40618d72)) (q (w 0xe9c29c86d30353 0x208c01688730d12 0x2064387881b10d6 0x240058a5103d6) (w 0xf1c18f42ab801a 0xf4628d806101ba 0x21bc25bc53517c1 0xaae01688730556))))))) (q (q (q (q (q (q (w 0x159e23285670b25 0x205c014c0290d49 0x340058009083a 0x210c0b784428e63) (w 0x5bc03247358df6 0x19600486ab0886 0x1cd44428b751045 0x740f6831f063a)) (q (w 0x3439888050bca 0xb4439800b0012 0x11f428e46ab8c4e 0x199c41785c9150e) (w 0x14e44ca86c90ac2 0x1abc35580dd0392 0xac403286fb110a 0x21dc0f6831d040a))) (q (q (w 0x288c1f580630052 0x201401388af0fc6 0xb443986890e62 0x208c00e870f1036) (w 0x24005800d0556 0x14c585402790fa 0xb4439846b0fde 0x107440b85630b1a)) (q (w 0x34387881b0d12 0x21cc235800b0012 0x174c6154029805a 0x196016887308d6) (w 0x1fbc508853509e1 0x11ac014880500ca 0x1c3c40d86890ba6 0x21cc0058009001a)))) (q (q (q (w 0x240154029805a 0x3da015c00d0016 0x2418e832107ea 0x110a032c01d03da) (w 0xc6c041816f0562 0x74031800901ee 0x2edc348888480c7 0x288c18f886707ee)) (q (w 0x1a6c015806500c6 0xa400d81eb169a 0x24387881b0d12 0x740f6800d0016) (w 0x9c155802d10e6 0xa614c8c32804f 0x2c00480271041 0xa41044027801a))) (q (q (w 0xae1a488208053 0x21cc3e18a4513d1 0xd0c40d8805005a 0x2c00e802714a2) (w 0x18e65b8009001a 0x24031834d1041 0x9c00e800d0016 0x9c015882680c7)) (q (w 0x24006800b003a 0x19635989ce8057 0x20140f5c5e31919 0x2c004887d083a) (w 0x21dc0168873001a 0x20bc032402d80c6 0x2c0158823005a 0x3da015c009001a))))) (q (q (q (q (w 0x19ac2c7402d82ea 0x18f437940638d96 0x217c1a1882080cb 0x3400580090056) (w 0x339a004c01d004e 0x2e363857d0c82 0x1c8a006c3450645 0xb8a00ec34507d6)) (q (w 0x26aa013c1c9193e 0x146a015c1c70382 0xd640f041c181ca 0x205a0e3c2f505f2) (w 0x7b63138631114e 0x1742155c57d0ba1 0x19dc17a43458c7a 0x7b600481ec883b))) (q (q (w 0xaca355c26704b5 0x12e4258470f84de 0x1cd631386508e63 0x30423bec6b90dad) (w 0x11e23f9c5db0c52 0x29042ae481b898e 0xd1633d83449087 0xe422ecc32b0bb1)) (q (w 0x26c2424c15b029e 0x2403648518012 0x215e00489b480db 0x2e0a42dc00916cd) (w 0x24453485f8012 0xfe004803e90c7 0x20201ec0090079 0x2401d40818012)))) (q (q (q (w 0x1f6004807c8077 0x2f5a03fc00900fd 0x2461848678012 0x21be0048a1e90d7) (w 0x32d2394c0090e51 0x2464e48738012 0x21de22385168013 0x2312153c2a70e59)) (q (w 0x8da43cc1e7046e 0x25c04982390d42 0xbdc054885a90fb 0x248c5ff8920910b) (w 0x229e4848929123e 0x27ca457c6291255 0x5ec07b48b98cc2 0x26ae33e831d0642))) (q (q (w 0x150e0c585430ab1 0xc3229fc53f0aa9 0x20624d8c2b70652 0x23040088013001e) (w 0x26d60578bb49033 0x279606680d5026d 0x17441038a0b0c49 0x2f4425e845308b2)) (q (w 0xb2443182c5058e 0x25024f9c2cb0afa 0x287e4af895116ba 0x4400780131049) (w 0x1af43fe4a2d919a 0x290637d8a148ffb 0x32042a28c850e11 0x19241fc86f294a3)))))) (q (q (q (q (q (w 0x291e3408a469563 0x1b2594c1fd0b95 0x24ea596c4c902b6 0x15dc2be8939039a) (w 0x2d9e2bd85ae969b 0xa6c20880850c99 0x2e0e3a788408823 0x20925c2c5ed1409)) (q (w 0x1b25c6c2d305aa 0x55c2638bbf84ee 0xbdc17985ab0b5a 0x1b25e6c2c90af6) (w 0xbcc5ebc3b5076e 0x55c5df4be1858e 0x18525dfc2f705e6 0xdd2618c6c704b2))) (q (q (w 0xaf444089fd93fa 0x5c06c48818792 0xc8409c831e9867 0x19636180648273) (w 0x189262ec34d0d49 0xcf417a4c858bd6 0xa244f582f29937 0x26941c5843b0d8e)) (q (w 0x19c64d814b02a2 0x23aa144c3eb067a 0x34c28749a5839a 0x48c05180fc93d7) (w 0x29ec39f4c9d824a 0x19fc27487d6993f 0x328e16686c71772 0x25404980771939)))) (q (q (q (w 0x2bc056867e993b 0x32965d28206815b 0xf0a5f4cbe900c1 0x26f2656c44307e2) (w 0x206a65ac7cd0eee 0x1a5c2ec4cb988ae 0x32fe22b84788bb3 0x330e4df88310d91)) (q (w 0x1b62662c5411549 0x2c744344cc9956a 0x268c57b48698ca2 0x33765b585411012) (w 0x33864038a0113fd 0x23ac2ba8cdd11bd 0x23aa66ec57711c6 0x266266eccdd0d06))) (q (q (w 0x331447549998d0e 0x339e2a08af699cb 0x237c2be88e311d6 0x16344df883119ca) (w 0x1a1c2b085e108d6 0x337666e88db19cb 0x238c2ed8629141d 0x15842ba857711be)) (q (w 0x143422b847919d3 0x19e402f8cdd11b2 0x11ac27b4cdd95e2 0x33ae05a868911b2) (w 0x79c021887d1189 0x1a5424285bb0936 0x78c67585231182 0x2f142be858511be))))) (q (q (q (q (w 0x161c66e856100ba 0x28443f389e705b2 0x144a3f3c7ef00a6 0x23aa4f3c679197e) (w 0x1a2423584f10a82 0x279c46c87ef1422 0x17c57885870fce 0x16ec56f86d28fcf)) (q (w 0x1640f385470756 0x1194462870b10fa 0x16344f481cb0386 0x12144758a4713c6) (w 0x160c0f187d70136 0x22c02e884f0b0a 0x161c66e8561110e 0x1a543f3868905b2))) (q (q (w 0x85c2c741c391be 0x1a7c34d823e8a8f 0x151c2be81c293cf 0x33742b086890fce) (w 0x1f9e5438a808387 0x331446f4a11907a 0x16142c187d6948f 0x23642898bc5019a)) (q (w 0x70c4648cbf19ca 0x3374578867900be 0x2c920e1c5e10b0e 0x16da540c7f7107e) (w 0x1a3c5894adf9566 0x70c67488da9627 0x330e661858c8387 0x337617b80a310b5)))) (q (q (q (w 0x239a20bc4170cb5 0x19b44de41c38386 0x19b650089a90db6 0x189c30782591945) (w 0xaa421149bd8386 0x26462f589909947 0x339635a839b0d95 0x29ca674c2d30fad)) (q (w 0xcec5154ceb8d06 0x33b62f38a2b8086 0x110a677c0dd1435 0x138c1a48759159a) (w 0x2b3636a8097012a 0xc8a678c5e90d49 0xa9a5f5c31f17d6 0x221c045884f0546))) (q (q (w 0xa9e3638ad48547 0x49409180a301b5 0x33ce04a809300b6 0x5a636d81690a35) (w 0x1f5a45ac4731169 0x13a427384b113b2 0x232267ac07b00be 0xb8605a82e101a6)) (q (w 0x13ec23989fb0cfd 0x83411b4cf78386 0x19b45324cf98bda 0x1a4c1ea818d0662) (w 0x148c1b18c9c94cb 0x33ee4668a651182 0xa8c5ab86390cb1 0x61c02284810e3e)))))))) (q (q (q (q (q (q (q (w 0x157429f849d092a 0x201c3c687a10282 0x221c04587b50fb2 0x11f42f685c8808b) (w 0x32dc28b862711be 0x70c5008a7b0dbe 0x11420b855c8283 0x11ac0a087d9100e)) (q (w 0x1a4c1ea80ff0bc2 0x2364343820f119a 0x2994460404599f6 0x11647388cd008a) (w 0x50646f8a110dbd 0x24c11f81ab0479 0x28cc5a342a3812e 0x14fe29c870d082f))) (q (q (w 0x29e2386c70d1199 0x2314386883f161e 0x11446285e3008a 0x1d9c35c86d8808b) (w 0x1c7e0d581e08e1b 0x1a043638a7d11c5 0xe5c0de82f28ecf 0x159410e8a118b1e)) (q (w 0x138c473421d8d02 0x1c36022870d118a 0x23aa132c2c504c9 0x1c340a047678ece) (w 0xe540d981128283 0x13a42738a9f0fae 0x44e16680770cea 0x268c08987670cfd)))) (q (q (q (w 0x1ae40e186d71076 0x9a089c045059a 0xd3446088c5017e 0xc7c6338327069e) (w 0x2a1c38880dd1436 0x1df441e87eb0eda 0x1ec08988d90d0e 0xb341e3807900ee)) (q (w 0x5041e788d1008a 0x44e2b185b8804f 0x9e348802711cd 0x50601385d511bd) (w 0x50427185e51189 0x9e4738045004e 0x23aa0a0c6ff17d9 0x50446c870d8f0e))) (q (q (w 0x11447384130daa 0x1d9e5658b468283 0x1e1e0c682a914ed 0x29f64628a778bca) (w 0x114271863111bd 0x230453e88e7004e 0x1a1c4dd40278282 0x50600b80d6808b)) (q (w 0x222e00b84e91115 0x26ee5f88a4b01ad 0x2ff24d2c9a511bd 0x1a444758a7d8a72) (w 0x17843138b74953f 0x70c34d88eb0b92 0xc44521822499f7 0x19b43b482de9487))))) (q (q (q (q (w 0x110c22283c7072e 0x290c0f385cd0d42 0x2b3446680e7056e 0x7242f283390086) (w 0x11f467d8a15118a 0x1dc03d8c67153e 0x70c04b809500f2 0x23044d2802711aa)) (q (w 0x1c3446c86910a46 0x290e23e8a7c8cdb 0x2694475869119f6 0xe5c5cd8a6294fb) (w 0x2542218445078e 0x23ac53e86af012e 0x9c46a866d06aa 0x2334500821e8cdb))) (q (q (w 0x1b2c50d88d11052 0x1abc1cb8429075e 0x98c39d421f91d6 0x2c3c3f086cb0cb6) (w 0x20ec41f88411346 0x87c21d83c714c6 0x2dd407b86370c72 0x2540458077109e)) (q (w 0x23ac3578887012e 0x222c57788c106aa 0x2bc438688d90cda 0x23542f0805f0b0e) (w 0x1b1c4de421f804e 0x32742f68bb711a2 0x319c36a83610d52 0x238c03d807900ee)))) (q (q (q (w 0x139c23c49bd8c56 0x2dd253ec5150a1e 0x35c2f08691137a 0x26ec10f88eb0c4a) (w 0x2694336888b14fa 0x161c02e805b00be 0x2364578802711aa 0x9e4738a390e1a)) (q (w 0x23544628a4111cd 0x234210fc3310666 0xb141668c671112 0x19b603c807700f6) (w 0x29e2386c89711d5 0x11f424d8b3f1016 0x23540f381c30ba2 0x179401388ef15ce))) (q (q (w 0x239c27188c50086 0x2d410b8a7c912f 0x2664085822911b2 0x202c3f587450eb6) (w 0x238c15485650cb2 0x10c44b86270c7a 0x23140c685e50676 0x239c57384e311aa)) (q (w 0x2bc401388ef00be 0x323c40548978b0e 0x233431389a58ca2 0x2b244734897912e) (w 0x172c59f849b0086 0x70c44b85d108fa 0x28e42c749bb83ce 0x238c2b2865b0422)))))) (q (q (q (q (q (w 0x10c24d87a3148a 0x1bec55686f08423 0x17b44628a7911aa 0x1b0c0f381c30b96) (w 0x2314108802711de 0x174423e85cb0bda 0x202c0f381c3112e 0x266a108c8e71376)) (q (w 0x22c42780e301be 0x178410840e3910e 0x1634232802a8423 0x37c2a28a510b1e) (w 0x1b2464082810cce 0x196c3288bc30616 0x26fc58789a9105e 0x213c3b787690eda))) (q (q (w 0x1a0415e88870116 0x310c30f40df8d6a 0x11f452585d1042e 0x1c34112849b1192) (w 0x8440e180790086 0x233410f86fb0bc2 0x9c47788e715ce 0x161c02e805f0c4a)) (q (w 0x2904477421791a2 0x2c1410b4281804e 0x20bc3f5875b167e 0x292c22283970d96) (w 0x37c38688c906aa 0x234447586810d6a 0x25c04a83c707e2 0x1bec20985e10422)))) (q (q (q (w 0x23bc57388cd043e 0x239c14088c5004e 0x7245308c9081bf 0x238c1aa8c670d12) (w 0x1dc03d80650886 0x1bec04b809500f2 0xa04462802711de 0xa04462804301be)) (q (w 0x23bc57388cd043e 0x239c2f08211004e 0x1d6c405865a81bf 0xcec02182a9044e) (w 0x172422c848c842f 0x1ec361863d0c1a 0x150466142818386 0x1432185c68108d6))) (q (q (w 0x12342738451178a 0x2d453e454580f6 0x1fac3a28547020a 0x172431386511016) (w 0xc2c46c80e70a8a 0xa0447185650d62 0x87c47586250d02 0x23142f684e3119a)) (q (w 0x37c46a818d042e 0x17402f85e111ce 0x2bc401388ef0386 0xc4206fc2110b0e) (w 0x6ac42d4105856e 0x222c06b4211802a 0x21f423588d914fa 0x87e2c3805b00be))))) (q (q (q (q (w 0xc3c18a821310f1 0x1b2c073882f0ef2 0xf1c15e83970d6a 0x2334222869511a2) (w 0x2b9c1aa87f50886 0x237c04b80950126 0x23bc0de868101be 0x210c2dd4213804e)) (q (w 0x8dc34a81e7090a 0x158c04b809306b2 0x17c435242818baa 0x85a18ac0df0b0e) (w 0xc541a188cd03de 0x23540c68281118a 0x1a044f181bd0426 0x37c46f88eb0baa))) (q (q (w 0x85e5a785ba8427 0x79c140c4850d2a 0x319c4f488c5043e 0x1dc03d8af10426) (w 0x278c0de80ff00f2 0x23ac2ea86810b1a 0x239c06f88df0ac6 0x9c57988ee8427)) (q (w 0x1f9c3c843158426 0x1a5417983970846 0x105446644238cfa 0xaa419d84230686) (w 0x121410b4423831a 0xd6411b81e7042f 0x25c0498423118a 0x158c10b44238d2a)))) (q (q (q (w 0x87c0f382178d2a 0x108c63389e9118a 0x3fc03c807700f6 0x1c0457888d5037a) (w 0x158c2c68213062a 0x1754475868113c6 0x20e210fc0df11be 0xb1c46688d10736)) (q (w 0x72415488c9058a 0x25c04989e68847 0x143466288d88a8b 0x19fc21188c50a8a) (w 0x23543808af1043e 0x6f40e18213062a 0x1a042c6846113c6 0x237c2b188eb0baa))) (q (q (w 0x1ff4414421381be 0x238c31485390d92 0x1ab436286c311a2 0x221c045884f0426) (w 0x23ac340802711de 0x37e06f88df0ac6 0x1b42109c3f10de5 0x1a045d0421f8a72)) (q (w 0x1c4c35988ea862b 0x23ac06f89bf1062 0x7dc18e40df9472 0x151650484f08847) (w 0x11122a3c4e901f9 0x25402e805b195a 0x151c08f461f812e 0x25404980770a1e))))))) (q (q (q (q (q (q (w 0x1c060d681e08a8f 0x36a386cc430c1d 0x16c091811d0a46 0x37c46080950126) (w 0x1ad44cf40db91ce 0x19b43b6882f11d6 0x36c18c8237118a 0x235463388d103c6)) (q (w 0xb1416682cf05a2 0x17403d8ae7069e 0x25c049807900ee 0x230401388ef0b0e) (w 0x36e4738a3901be 0x8dc2f681b50419 0x23140de8363047e 0x20bc3b6888905be))) (q (q (w 0x25c049807919ca 0x239c51c80df1182 0x36c4668329056a 0x33e411f4123874e) (w 0x25c049807906c6 0xc6647380df1182 0x26fc41785e300c5 0x72416f876f0eda)) (q (w 0xb4c0f18319118a 0xca41d3812311a2 0xad451c858700ba 0x1dc63380db119a) (w 0x187a031c07b00f2 0x23bc03188d506c2 0x239c06f88c1004e 0x18c46a412391d6)))) (q (q (q (w 0x23bc47581230df6 0x472031c8e7004e 0x254049807701fa 0x18c1ad82cb01b6) (w 0x25606f88c111ce 0x18f41a2845917a1 0x26fc2c6856311be 0x179423584f70f76)) (q (w 0x28e401388ef0e2a 0x2bbc46c87e9058e 0x2d406f88c111ce 0xbb418c8207118a) (w 0xb2403c80db012a 0x5b466b412380c6 0x23ac46a839b19ca 0x230409187890df6))) (q (q (w 0x23bc4738a3901be 0xb1c46888cd004e 0x2541768319118a 0x18e06d80630592) (w 0x196c5f382190939 0x20243dd88c5137e 0x151427885ed0f46 0x1504552846b11be)) (q (w 0x2bbc3ab88d90ba6 0x239c51c80df1182 0x19ac38b409591d6 0x17842358b4509e2) (w 0x230429188d90a82 0x36e4738a3901be 0x7242f18a8b105d 0x235446283a70da2))))) (q (q (q (q (w 0x1504193836106c6 0x37c46088d919e6 0x1dc04a8c671472 0x239c06d807b00f2) (w 0x19ac3d6412391d6 0x231439382e10392 0xd8c15b80b5074e 0x151c46a85d3064e)) (q (w 0x2fc435186a7119a 0x230406d812317da 0x239c5788a3901be 0x1dc04a8c6711d6) (w 0x231204ac07b00f2 0xd8c417812383d6 0x1ec6338cf30da2 0x37c460807900ee))) (q (q (w 0x36c37d88d51472 0x25447588d90a82 0x7ae01388ef11ce 0xd6c35485d30cb5) (w 0x23ac06d80df1182 0x25437d88d50552 0x866473802711de 0x1b24369866b1421)) (q (w 0x28e410c88091346 0x174c46c854100c6 0x37c460835b0d52 0x239c0f588eb01b6) (w 0x26fc4188aec80c7 0x23642a08a3900c6 0x17b4523406391d6 0xd6c3548063118a)))) (q (q (q (w 0x37c46088d903d6 0x18e47388eb01b6 0x23544758a39043d 0x9c47780950df6) (w 0x239c0318aef18ce 0x1e403b80df1182 0x33d438641eb80f6 0x189c11b850d0d86)) (q (w 0x19440de846111c6 0x158c4f1858d16d6 0x1aa42e985ed11be 0x25c049807906c6) (w 0x28e406f88c10386 0x17402f862515e2 0x23bc47580db0b0e 0x1fac4738063004e))) (q (q (w 0x7ac4188b0f105e 0x319c0f5882f0246 0x23ac46a806315de 0x230447380950df6) (w 0x1ec01388ef01be 0x87a013c07900ee 0x1a1453c88091346 0x25637d8bf080c7)) (q (w 0x36e46f863116e9 0xd8447786a90bd2 0x236c03188d5012a 0x2bbc6338523004e) (w 0x18e03d807900ee 0x9c46d836b01b5 0x172c3638ca481b7 0x18c431588df11c6)))))) (q (q (q (q (q (w 0x10cc2158b750c4e 0x1a4c3ac88d101b6 0xd2446681c311de 0x1dc1aa8c670d0a) (w 0x1a8a06dc07b00f2 0x235206dc0db0df6 0x230406d80df8f0e 0x38a06dc8c500c6)) (q (w 0xa840df84470906 0x8941888c2d0936 0x1d6c3bc8b3f044e 0x1a5c0f782b70086) (w 0x48e319873a81c7 0x196c32882a1054a 0x233407187dd1016 0x23541aa834918ce))) (q (q (w 0x36c2f488df0f0e 0x1dc427807b064e 0x236c443808b00f2 0x231403188c1004e) (w 0x22c427812281b7 0x17a4354408b910e 0xa84152808a81c7 0x1f74405865b0ca2)) (q (w 0x2cfc242849a8117 0x18c46080430116 0x36c07188df0117 0x36e01388db118a) (w 0x23ba091c7bd0ff5 0x2b9c35683c714c6 0x81c6098b351436 0x6423984e701ee)))) (q (q (q (w 0x30242e5848d002e 0x29e432888d50c4e 0x1e8459f8a011016 0x1e403b807b0936) (w 0x18c46080430386 0x237c01388db0bd2 0x23ba0dfc8c50116 0x16a43108b750c7a)) (q (w 0x1724313805d00be 0x17a40e181bf08fa 0x236c462808b11be 0x2b9c06f41eb804e) (w 0x37c5ba88ee81bf 0x172431380631182 0x9c46d85e90386 0x16ac2fe862080c7))) (q (q (w 0x81c0da81ab0cfe 0x17240f584fb00c6 0x17a40df847d0b9a 0x17c06d808b11be) (w 0x236c0e1807900ba 0x81a031c8c5004e 0x18c473408b836a 0x1aa2031c8c50bce)) (q (w 0x230406dc52306c6 0x1b5c41e8a87152a 0x138c60488cd0c4e 0x1ec246869111ce) (w 0x18c01388db0bd6 0x37e00b88ef0d5e 0x38c502836301ad 0x9c46d85eb00b6))))) (q (q (q (q (w 0x142450580d6837f 0x236c02d81bf0a46 0x12344e841bf804e 0x6fc28984730fae) (w 0x9c46d807b15e2 0x18c06f81bf91ce 0x7ae0ed8a0c81bf 0x86634986af073d)) (q (w 0x86446882d519d1 0x239a10cc9fb119a 0x13a43eb848d13a2 0x18c03d80df09ce) (w 0x1ec24685cc81bf 0x9c46d85eb0386 0x273c1d38772843f 0x239c52088d50652))) (q (q (w 0x319c0de8685056e 0x18843588ca10b56 0x12342e4863d11c6 0x17c10f81ff119a) (w 0x1e403b805d00f6 0x9c46d85eb0386 0x6fa02ec0df00c6 0x18c02e801709ce)) (q (w 0x17e1ab82f680bb 0x24c0f540df81a6 0x9c46d85ef012e 0x7ae4d18712837f) (w 0xc7c1e38a631076 0x25c049823d041a 0x9c46d85ef00ba 0x239c0df8c670d0a)))) (q (q (q (w 0x1ec03c807700c6 0x2a6a10fc01511de 0x23341d383d50202 0x1a141af834d11aa) (w 0x1e403b81bf18ce 0x86410f410180f6 0x35c00b80a30202 0x6fc633805b1182)) (q (w 0x1e403b806311ce 0x237c477868f00f6 0x17bc06d42e180ba 0xd1601388db0633) (w 0xe7e15c856b154d 0x23444718695090a 0x29c33f86c50d86 0x16c06b82e109d2))) (q (q (w 0x1a1402e88df0386 0x1e403b81bf18ce 0x239c031834500f6 0x23441cf88e280b7) (w 0xb8634a86c50d86 0x268c1af8b1511a9 0x145c3eb87c30546 0x17bc29c84e709d2)) (q (w 0x1e403b81bf18ce 0xe7e01388db00f6 0x24c0e881b50471 0x6d601388db012e) (w 0x23544ed8a89139d 0x8e4468835f037a 0x1f5c10682d5047a 0x33dc466832d036a))))))))) (q (q (q (q (q (q (q (q (w 0x25c04982e10cfe 0x319c34285ef0386 0x1ec03c8077037e 0x11cc28783451182) (w 0x1a54242839f0a26 0x16c031805d11be 0x9c46d88e715e2 0x147c0f587c28127)) (q (w 0xa8c3eb821f01ba 0x24c47781010432 0x12141cf851308e6 0x17446f805b0d2a) (w 0x319c34285ef15e2 0x1ec03c8077037e 0x239c03183451182 0x9e359802711b6))) (q (q (w 0x2e8202dc39b19ad 0x1a0c2a0805d98be 0x9e01388d900c7 0x23aa03bc6af1535) (w 0x9245314027804e 0x100418e40798a3e 0x1174258407b859a 0x10c19d82288127)) (q (w 0x18c435c8b00812f 0x281c61641018d1e 0xe9c5a18088836b 0x6fe169867e8113) (w 0x70e1ea81ef1361 0x8661d38329158d 0xc7210fc3db1785 0x1efa114c33d07ee)))) (q (q (q (w 0x4443542a38e96 0xd160138a5885c3 0xe7e48c81ff12f5 0x209a016c0ab0059) (w 0x9c008800f0026 0x3c0098816888f 0x329a241c0270022 0x6b435544e38afa)) (q (w 0x151e2ce8cb88a8b 0x2fe22c6c2911885 0xb343a9459d8af2 0xaae31e82aa8c3f) (w 0x2222336c5851861 0x1a4403046ab8d12 0x1b4e2b2899880c3 0x2bda386c5db1339))) (q (q (w 0x137c5e947158d02 0x7e360801e8e2f 0x9fa368c6850da1 0x1a4439f47278d0a) (w 0x1d4e34c8b4a8e7f 0x2af22c4c6bb0b11 0x1a444ff47698d16 0x1dce43a8c288edf)) (q (w 0x31e23c3c4571169 0x1a2454547ad811e 0x149e15c85268f7f 0x2f1a184c6950611) (w 0xd40f447d78d76 0x1636a800483d3 0x10523f3c68b10e1 0x8c0154415865e))))) (q (q (q (q (w 0xae2f0830a8047 0x21a2185c6811985 0x1a42a547e98bc2 0x1a2464945498a92) (w 0x1d4e19687528a97 0x2ea2002c2d90009 0x1a1c3f448278d6a 0xb8601382e08fd3)) (q (w 0x5ec3e248398532 0x4c00788229087 0x1bca427c0270022 0x5f441c48698c8a) (w 0xe540d9820890d7 0x55c1e24871869a 0x7ee0fd831c90f3 0x2243ec8af1251))) (q (q (w 0x1252004c027001e 0x31a2443c5e108d6 0x102a444c3310792 0xe6c453488b82f6) (w 0x243244bc9231242 0x1b22453c9490392 0xaf448f42d785ae 0xaf416b48af9242)) (q (w 0x2d1c3498ace916b 0x3bc03e48c18d5e 0x1d9e3b3855481df 0x1be2462ca5b14c5) (w 0x5c07b48c98c92 0x20c043848d119b 0x23562f685ca91a3 0x236626a84590961)))) (q (q (q (w 0x121434a81a10e19 0x7bc2ef85ba8343 0x1fe439b8cb68b77 0x236e149825a8ff3) (w 0x262a46fcafb1779 0x1b7a471c6b90d66 0x1e7c28e48e787aa 0x23ae14c82068f3f)) (q (w 0x23be33d85cd174e 0x172a4cccb890ca1 0x9c19085cd1086 0x26760b68ce49087) (w 0x26ee13b827505f5 0x9cc4dec15b0781 0x276e0138bd693a3 0x2aa24f3c6850009))) (q (q (w 0x197432f86310bb6 0x131c5df49e98cc2 0x9c0ed8ca10b5a 0x131c264851293f7) (w 0x3162506c679140f 0x143a508c0270026 0x54c0aa8cb10cfa 0x1844c54a3981a6)) (q (w 0x21460138850948f 0x1f12036c02700d9 0x9c02347c5804e 0x275601389d4808f) (w 0x4a42fc02710bd 0x9c0074013804e 0x460138010801f 0x21ba433c02710cd)))))) (q (q (q (q (q (w 0x9c394486f804e 0x21ce01388728e53 0x2f82528c0271799 0x9c5df4a59804e) (w 0x9e0138b2c94c3 0x249a4fac6b313e9 0xc7253ec6810d0a 0x136c2e84a8987d6)) (q (w 0x19d433c86470df2 0xbcc1b282f89517 0x2a7e250872c86cb 0xec61d983b100d9) (w 0x2a9633e80d505f1 0x42554c5510df1 0x75c2d74aad84aa 0x2b1e29c86ce957b))) (q (q (w 0x2b262e58c0b0b99 0xbca566c2a90841 0x268c3674ae7839e 0x23640d9861695df) (w 0x18642f48c090b96 0x9a6134825e95e3 0x7de4d581f70079 0x293620d8a4d05bd)) (q (w 0x19e430b88530b19 0xee40364af38cea 0x33c17a43b98776 0x2c161fd86f29603) (w 0x207a596c28b0561 0x156a5a1c2cb0592 0x1b1437c455b94ba 0x29842d74a5d8802)))) (q (q (q (w 0x101c18e4b4b83ba 0x75c17b4b9b840a 0x232433985ca9753 0xac25dbc205080e) (w 0x19c0f04bbf84da 0x216e42d80d9178b 0x8f411d826d0565 0x138425f845e978f)) (q (w 0xcfc5c044a98952 0x18fc0044bcd858a 0x241904bd38c82 0xd14162833d07e6) (w 0x4c40f4bd787ea 0xfac1c74be1801e 0x26462ba899097cf 0xd2c20480f30645))) (q (q (w 0x144c086850c97f3 0x144451480d69817 0x101c204801281af 0x30c629a8aa09853) (w 0x163a621cbc11209 0x3166333865d0392 0x31e62ba85eb0b95 0x17442e785750be5)) (q (w 0x320636186f88be7 0x1d603a878b07d1 0x282a1f4c1d905f5 0x7444ee478b88c2) (w 0x324e33d82f69923 0x2c02640c63d1901 0x2f8264ec06d0772 0xd4417d4be18022))))) (q (q (q (q (w 0xf644cb4ca583b6 0x1cac02443d787ae 0x19cc30843d9824a 0x14f44be46118c26) (w 0x5d405580fc8c27 0x5ec0ba8394994f 0x18ac2718816995b 0x24fa0f6c1ed0c62)) (q (w 0x1a5449d44e38d32 0x1a0c4b148178d32 0x1a545bb4cb98d02 0x330e3c0896c96ef) (w 0x1ac635786b11309 0x33164c287f312fd 0x331a5e5cbcb1201 0x335e4b6897f0a82))) (q (q (w 0x33964c187f312f9 0xbca674c5810cfd 0xd645734cf386b2 0x33d61a98cb095cf) (w 0x33de35786b71305 0xee467cc33d05e5 0x24a418288fe99f7 0x16e267ec94b12b2)) (q (w 0x1c344954cff8ad6 0x24a43fc8d019252 0x25240e6894a9a07 0x341653e875912a6) (w 0x341e20484070021 0x32e44ba868712d5 0x1a3c349893a9973 0x33de67b898a9a13)))) (q (q (q (w 0x33da685c68312d1 0x101400846b18d62 0x94c0dd4cf78806 0x2be2129c2d3052e) (w 0x30546374af98d02 0x3436154895698df 0x261c687c6851259 0x240c07381a09a23)) (q (w 0x6864bd8981127e 0x34244a1869712fd 0x255c1d389269a27 0x345e34889889a2b) (w 0x1bb24d6c1ef1359 0x114424646ed8bda 0x31be63785889a33 0x346e4ba8689125d))) (q (q (w 0x248268ec33d111d 0x29f468d48a7914e 0xbda68fc7591a37 0x21c2054d21858a) (w 0x262c347897c8817 0x349638689589a47 0xbe2000c00110a9 0x114c23b4d278772)) (q (w 0x311c4984d298972 0x2544002892e988f 0x34ae27284e0800b 0x34b634286831249) (w 0x34b44b5868b125d 0xee41658ac48d17 0x261c14f892c958b 0x276c17c4d2d929e))))))) (q (q (q (q (q (q (w 0x25cc34089869a5f 0x25f45ff891a9a63 0x34ce4a8894112be 0x248a69ac3b905e9) (w 0x34ca69bc3a10736 0xb1468e4d398732 0x1d6468289509a3b 0x34ee1a08d209a0b)) (q (w 0x1bc267dc2c519f5 0xee46524d3d8536 0x260c386897c9a7f 0x350e07388f69a83) (w 0xbe26a2c33f1a41 0x27a26a3c15902b6 0xb2c03e49e9890a 0x24ba6a4c67f177a))) (q (q (w 0x27a44944897912e 0xb1c69749e99262 0x25043a989049a5f 0x94430a4d4b925e) (w 0x353e166867e9a9b 0x25e26a8c35505e9 0x24126a9c6310c56 0x25444af892f060a)) (q (w 0x35560e4892e860b 0x49444983cd0241 0x25441ed8940879b 0x355e1ed89369127) (w 0xc9418e83411369 0x2d6c45749b58cfa 0x2d6e1e48940915f 0x18526acccb712f9)))) (q (q (q (w 0x24ca127c585049e 0x24e26adc94507aa 0x7641794d5d839a 0x193e041864e9abf) (w 0x18c44a58b111275 0x183414a86149ac3 0x35961a882f69ac7 0xea6b3c3c912a9)) (q (w 0x34344894d698146 0x359e6b389369a1b 0x2592685cd0b130d 0x8041924d6b996e) (w 0x32dc49d4d6d8cfa 0x35c61d389449adf 0x35ce4ac8ca31229 0xbca6baca9511fd))) (q (q (w 0x1b5a6bbc2c5067e 0x31044a94d619ac2 0x2ae055803a9883 0x1f5e3eb89ff1299) (w 0x24826bcc0f30011 0x2d8269bcd371ae2 0x18c45834b6183de 0x349c16488209ae3)) (q (w 0x23142aa4821958a 0x2b1669c895e918b 0x348433f81b1111d 0x19fa0d8c2c50686) (w 0x32a44a141af835e 0x254c4bf891d12c2 0x25e45ff89169953 0x1d625ffc95b127a))))) (q (q (q (q (w 0x34e64a989310d0a 0x35ee4848abb123d 0x16da69ccd391315 0x24a44958b6b15ae) (w 0x35f6330865d0d0a 0x18c44d0832b1571 0x24bc4a0889303de 0x22bc4a8897d1236)) (q (w 0x36066b481389aff 0x262a6c1c2050639 0x1a0c4a04ca99952 0x12143cf4d85926e) (w 0x36262a089669b0f 0x362e16383af19e9 0x245a6c6c2590729 0x24ea651c95b1946))) (q (q (w 0x262a6c7c95907aa 0xadc3754d918c56 0x35566aa891a9b27 0x1b5a6cac24d0375) (w 0xb4c6c64d979aa6 0x2e5e1698b969b1b 0x24f26ccc5990cfd 0xe3254dc95b1536)) (q (w 0xe844964d9b93b6 0x24dc50e88fa8743 0x3496692895a943b 0x936169824d0729) (w 0x10ea646cc8d105d 0x158c1b84115822a 0xb1c1338d9a9b3b 0x7bc49b4d9b9a5e)))) (q (q (q (w 0x2f246204d9f9222 0x36861aa888e9793 0x368e2bc857b0075 0x143428980d30a51) (w 0x2e361668b8c9b4b 0x3272508c00f1421 0x29cc36c4c9d86a6 0xffc1fe80109b4f)) (q (w 0x2f9e1668be69b53 0x1b6c36b86311b1d 0x257c31888e69b57 0x36ac357897d1282) (w 0x36be1d88be69b5b 0xbea0f4c0b703d1 0x18645304db1819e 0x15ec6c04db38b46))) (q (q (w 0xb142d782f70af2 0xee078803a9b03 0x76c2bb87290b5d 0x1ca60358b4a81e3) (w 0x2be25a5cbd7063d 0x99c3804af98392 0xe34128806c8e03 0xee416283eb0512)) (q (w 0x161416988669b6b 0x252c50c89589b6f 0x108e16784229b73 0x8da31dc6b70c75) (w 0xc4a0ecc35103b2 0xa4c1c746b78efe 0x11060bf84409b77 0x36526dec2d30725)))))) (q (q (q (q (q (w 0x7344b54d9585a6 0x5440a982f49b7f 0x257c6b889509b83 0x370e12c81ba9ae3) (w 0xd5c092823505f5 0x100c6db807e846b 0x36266c489829b8b 0x16ba56fcadf105d)) (q (w 0x184c6dc4dc78a8a 0x27142dd4db992ca 0xabc21d49c596c2 0xfe41fd884e9b93) (w 0x34d61a88d34909f 0x372e1a881cf05f5 0x192e04280830c95 0x334a6e6cb6317fd))) (q (q (w 0x2142054dcf8792 0x35160ed8d448817 0x24026e8c18d1201 0x2d8448b4dd399a6) (w 0x37564bc895b127a 0x375e4868a8f1289 0x376607383330621 0xe6c5478b890d9d)) (q (w 0x313662685ba9bb7 0x8726abcd57128d 0x35a210eca451346 0x6c433f81390b06) (w 0x37761a18bbd058a 0x19c26efc1ab0079 0x1adc3e546718e6e 0x1ade5a480e70666)))) (q (q (q (w 0x34c1ad85230799 0x1cde05a8d20879b 0x26643644de1837a 0x378e6b4888e9333) (w 0x259a6e6cdcd1299 0x165c6c04de58fe6 0x18a44c245978b36 0xd545a0459b9aa6)) (q (w 0x324c4dd85ae9b03 0x15ec2a94de783ba 0x37a626486248aa7 0x25da327c0850c9d) (w 0x18c44c54deb8c62 0x2b1656289509bdb 0x23d2416c82d1361 0x33ba6f7c32b0672))) (q (q (w 0x30541ce4cef878e 0xc244038658873b 0x24245bf89229be3 0x1d644a54df3924e) (w 0x2940a580d89beb 0x37de139806c81b3 0x373a6dfcdbf12c5 0x1a926e7c2bd0662)) (q (w 0x28fc6e74df98686 0x24dc47d8c691bf7 0x255447d833112aa 0x23d2198cd67126e) (w 0x66a6b3c8f90792 0x5540c0417182e2 0x37fe20586f89bfb 0x15166b185450c29))))) (q (q (q (q (w 0x1c0a700c1d713b9 0x209c2b6856f0172 0x28244d187cd09ea 0x92458840b98a82) (w 0x15b60eb8a508493 0x35dc2b7c435047d 0x348c002482783b6 0x35d449d4a519316)) (q (w 0x35de31989969aeb 0x1cc2013c277004d 0xb245d4473188a6 0x380e26d848c9753) (w 0x2e5a6c6c6c71b19 0xda45e44b978d8e 0xa2616282889793 0x1882606c6931819))) (q (q (w 0x16043824e058992 0x2b9e1648ae68e0b 0x36d25b0c69716c1 0x1b1c6a64db58d8e) (w 0x166e2d9859a9a9b 0x37120ecc2af03b1 0x1a3c31d4dc58c8a 0x23be00c88ee8c77)) (q (w 0xdc22ddc6970b75 0x1a0c3c043718d2a 0x26b634b89ac8f03 0x2aea6cdc06b1b35) (w 0x1a546ce4abb8d2e 0x165e2ba85969b3b 0x2dc24e2c6971389 0x1a4457f4b718d76)))) (q (q (q (w 0x2fa63488be895ff 0x1ada6b8c68f1ae1 0xca441646b78d32 0x209e19e8826905b) (w 0x2bc2581c6911605 0x2ddc36d4af18b02 0x341668d8d049c0f 0x1e12684cd091afd)) (q (w 0xedc14447858d7a 0x2ede3248bb68513 0x36724d6c5dd1359 0x16642cb4d7f8bae) (w 0x2fa635c8be88b2f 0x381a64fc691193d 0x1ad46ed4d9d8daa 0x72e0e589e29bb7))) (q (q (w 0xb3c6838d6d0cfd 0x18a44b34d6d8022 0x194418488069c0f 0x38261b18b588613) (w 0x382e4838a951285 0x21a2706caa1120d 0x2c0c4c543f987f2 0x176c1b848698cd6)) (q (w 0x1f1c2308c5a9c1f 0x2dfc56b8aba98b7 0x19c454a4b7f8baa 0x1ce40604e11857a) (w 0x150c2ac8703031a 0x322443b82c30582 0x1f84426878109ea 0x20cc3dc8a870e66)))))))) (q (q (q (q (q (q (q (w 0x1a0c35a8a19105e 0x2aac6e740c18a82 0x23f449c82c1952a 0x243c4d689348a87) (w 0x1ce654387108e07 0x2a1c65b4781907a 0x1504366884d905e 0x21de330866b0736)) (q (w 0x8fc11d828b0419 0x26b60ed856d041b 0x39c05c87770621 0x2e60f786b50666) (w 0x255a50cc54118e1 0x1aec4c54c71839a 0x17bc65046bb8d6a 0x36fe6df896c9c27))) (q (q (w 0x36da6aecd5d1281 0x1b6c36b83c70c4e 0xc7c43883249c2b 0x315c3684871859a) (w 0x2f062428bc09c2f 0x852473c8e71315 0x32ac12e4215874e 0x28b45c68b509c33)) (q (w 0x2d4617080130012 0x1b25c6c5db0cb1 0x296417a81dd019e 0x27ea70dc2c713b6) (w 0x386a70ec5ef06b2 0x2b5c5474e1f86b6 0x388624285ba95af 0x370a2a0c54115d5)))) (q (q (q (w 0x388e2bb82c703ae 0x18826f2cde512c9 0x2592712c06900ce 0x239c4a04dbf9b7e) (w 0x3d450d48e792be 0x1abc47340f587fe 0x100421148e78dae 0x256c6e88ca28847)) (q (w 0x33ce0ed8cf29947 0x1a8c6e8c3610a49 0x25dc6f58b249c4f 0xf7e1ef86cc9c53) (w 0x65a55ccab90db1 0x11ea715c43d02a6 0x9dc1e2447b898e 0x38be147823c9c5b))) (q (q (w 0x24220f2c27503c9 0x7ea718c329065e 0x2d620fdc2cd07fa 0x179c48a4e33869a) (w 0xb845e34e358bb6 0x1441a28a1a9c6f 0x17bc1ac89ac9c73 0x15e16980569c77)) (q (w 0x257c48d81c31281 0xe4a0e1c97d125e 0x15ec0df4dbb9b76 0x246c5b08940837f) (w 0x25f25b0c95112be 0x7bc4874db99b72 0x38fe5598aba9c7b 0x1892720c2990c2d))))) (q (q (q (q (w 0x249a721c06900ce 0x24a4498892f039a 0x391e1f886f49c8b 0x2502724c3630e55) (w 0x25f4482891b082a 0xadc19483de882b 0x250c6ae893a9c97 0x16b413a85a89abb)) (q (w 0x393e63889589c9b 0x31c66c783d518e1 0x1ade24281ef0d6d 0x394647f81cd11f9) (w 0x1b2729c6af1b4d 0x395672685a9097a 0x78a72bc0191825 0xb41ca4e5984ea))) (q (q (w 0x28ce5198b989cb7 0x2ae220fc6af083d 0x38947164b998c62 0x7360e689589cbb) (w 0x2ae272fc5dd08c5 0x7bc3fb85b90cd6 0x38c415b877b0bba 0x24bc0e1891b1bda)) (q (w 0x25f44c5895f1282 0xaa40f7882c8387 0x250c498891d074e 0x2a3a335c97f12c2) (w 0x3944482477b8bba 0x7ee1a681fa905b 0x17320e6c1cd1a29 0x172268ac5cb09ba)))) (q (q (q (w 0x1722730c4d909aa 0x1c8a731c5cd1072 0x18ac4b34723869a 0x172414c864c9ccb) (w 0x364c49742998b9a 0x364e4ba89411236 0x399e01e803f0b99 0x172a14dc29b0c99)) (q (w 0xd1673183450f8a 0x30164b08c051239 0x135626c84d50e09 0x25da062c0690189) (w 0x38344b64c3d987a 0x250c3a989069c1b 0xa542e547539262 0x38641ca42958522))) (q (q (w 0x136c26f85c89c33 0x257c1ea89409cd3 0x1abc56886d69cd7 0x39b651084f495a3) (w 0x38626e8cdd10d49 0x39be041807d05aa 0x2322738cb8914f1 0x15943f448c98806)) (q (w 0x246c53b89048fd3 0x15f43264e7392be 0xf403f8e670b9e 0x190430b4e75807e) (w 0x216e42d888e9cef 0x2e0273cc5e71219 0x39ee0ff834d1086 0x304c0ef806b08ed)))))) (q (q (q (q (q (w 0x1234731447793ba 0x2ca63208b289cfb 0xccc07381230b75 0x48e242869503de) (w 0x2d225e0c5dd1781 0x1a141ef4e7f890a 0x322e5228c8a87bf 0x23e448781231269)) (q (w 0x148c66c4e8192b2 0x31d42a3861699b3 0x37c22a3cc750c22 0x2b842ae4e83890a) (w 0x22266fd88889d0b 0x14426fdc0471c75 0x20e47174e878192 0x17541854e2f9c6e))) (q (q (w 0x3a2e5708b489d13 0x3a3671a8a791229 0x2722725c3a71c95 0xcd447849c9859e) (w 0x3a4620386f89d1f 0x2f1a749c02d0649 0xb3c6744e9583fe 0x3a661698ce89d2f)) (q (w 0x152a6ffc6471bfd 0x1082355c6ab1406 0x24141548dcf147e 0x280e4a0891b12a2) (w 0x399a1aec19306b9 0x11cc0df867f05aa 0x11a43964a3f8aea 0x246c547895e8e5b)))) (q (q (q (w 0x3a762f089729d37 0x12cc2d48e251ca9 0x27ea259c5751cc2 0x388448b4e6186ae) (w 0x12408e4e2192f2 0x260c2b289749d3f 0x192c0bb86f89d43 0x25d453a897c9d47)) (q (w 0x158c56f86c894eb 0x3434425895695bf 0xc92425c8fd1226 0x8062038201059e) (w 0x187a686c18d1c2d 0x15f41a24e1784ba 0xd1604180871902 0x2e6e1a182c51735))) (q (q (w 0x196a553c699154d 0xaf45534b1d963a 0x23c4160890a954f 0x251c198896a9d4b) (w 0x30643b80c09d4f 0xee413b81530785 0xf0e21e84430762 0x21de2be85ed1651)) (q (w 0x398a076c03301d9 0x31e2731c5e90aea 0x2fe44ea4c7983fe 0x27564c881ff18f2) (w 0x303a517c62f145d 0x1afc1e5824513fa 0x97215cc3990572 0x1604447426784ce))))) (q (q (q (q (w 0xf2e0d982068733 0x1afe4be8a531251 0x2fe64ac8a8f1229 0xf7a56bcad71575) (w 0x17844cc43df865a 0x3aa665c896b12c6 0x280e4a88b5b1405 0x37fa5adc5ed0e35)) (q (w 0x5b43674dff8df6 0x24dc488839b00b6 0x20720b6c96b128e 0x2076009800f0022) (w 0x3282755c4010de9 0x19147484ead8bd6 0x25b423589769d23 0x58c0b0830e9d5f))) (q (q (w 0x21c0418aa882c3 0x6e45e888db02c7 0x1f1a0dcc6c30c2e 0x120c65b85db1646) (w 0x1b9437381809553 0x24cc14f891e8dcb 0xaa4629841a9d63 0x19f46284c53874e)) (q (w 0x3ad629c8aea9d67 0x204275bc53512d9 0x179c5974b2b9656 0x273455d4eb98552) (w 0x4924e6c32f03de 0x3541ad85231472 0x3aee18c80491473 0x146a75ec35517a9)))) (q (q (q (w 0x2dec073855515c2 0x250c23985130a66 0x2f5433e82c51686 0x3aec48380d506aa) (w 0x3afe75a898a9687 0x3aec48382c51286 0x241a760cb4312c2 0x2d0c4b08ebb1d7e)) (q (w 0x4246778c689d87 0x1f743f287450832 0x262c4a985390ab2 0xbd419d804313b6) (w 0x250c6a28343123a 0x354034818d1d86 0x2d0c4b08ebb120e 0x13a440f4b439d82))) (q (q (w 0x14d475c481f89ce 0x31a64b0891d12da 0x19cc5c081ff1085 0x5c07e48438cee) (w 0xee41f4806c9703 0xee46e4806c87d3 0x305c53f8ba099df 0x2e8253fcd0b12d2)) (q (w 0x261c29a8c5798ae 0x25aa6e4cd0b12d2 0x19f422f4cc19982 0xfd43e24ec18cf6) (w 0x1f162ba8a6b1322 0x8f411d82af03c5 0xabe0be8550847b 0x23da720c58d1c81))))))) (q (q (q (q (q (q (w 0x3b0e49989211762 0x39ea6f0cde109ed 0x17b43524ec58bda 0x14e429a896a9d8f) (w 0x338e29d8ce29d93 0x1efa765c47d1811 0x1b23dfc1c90bc6 0x29ec65b4ecd83ba)) (q (w 0x7bc0824ecf8f42 0xf9c4a1897f1a26 0x1b244cc882f0ef2 0xcac15b88ed1176) (w 0x1a144a181ef1a26 0x39fa1f3c97f0bba 0x5546674ed1950e 0x4940908515199f))) (q (q (w 0x13a47434ed38a46 0x357c0364e878a46 0x3b5656d877c9abf 0xe3a76bcdbb081d) (w 0x1b5a43cccab10f2 0x3b66471898b1bda 0x25d276dc39b0d9d 0x350c1894edd88d6)) (q (w 0x2f246ad43139786 0x5dc51d4bc39882 0x12625e4c393071a 0x2cfc61640bb8176) (w 0x10c0738c989883 0x257c4a0818d152a 0x262a64cc9051236 0x2e7403b4d5b94ca)))) (q (q (q (w 0x223c051885a9dbf 0x3b8629c898a90b7 0x356e4af8d5b1281 0x24e203cc69100f1) (w 0x1a0428d88fd01ce 0x356e6ad89049dc7 0x23f2772c24506e9 0xe5c5684ee7952a)) (q (w 0x2ee445e88629dd3 0xb1c2be86c71b6e 0x2df454d83c70c4e 0x153254dc6db0dae) (w 0x1b0c5574b7d80ce 0x3bae262854c955f 0x2c0a540ca8106e1 0x16d45c64b038d5e))) (q (q (w 0x2cfc5878aa30936 0x157c3ee87df0eb6 0xaa42ed8043031a 0x2e367678bc08b6b) (w 0x15325e0c6310ef9 0x1b147234ecf88ea 0x144c01385ae9c8f 0x1caa776c4e708e6)) (q (w 0x13d44b64eef869a 0x23ae47585cc9de3 0x2f62779c5751812 0xaf44a0499d933a) (w 0x13c250fca1f12a2 0xb144fd4bd99dba 0xe4433b838a9deb 0xe4635e86ea8717))))) (q (q (q (q (w 0x39c73f8aab0209 0x19c2375c1ef0656 0x12dc40a4ef7856e 0x3c009803f1cc6) (w 0x178456d4ef98022 0x440078013102a 0x398c34881ed0efa 0x44009800f007e)) (q (w 0x2471c83cc83db 0x4c008800f0072 0xaac1c8881c9df7 0xfc731881505c2) (w 0x1a640098011001e 0x1aac3f14391856e 0xe4440e844716a2 0x205417082ab012a))) (q (q (w 0x398c1078efb18ce 0x44009800f007e 0xe440f68be08723 0x3c77c801b1032) (w 0x209200dc0110026 0x152c54a8c67144a 0x4c00487eb150e 0x28c2004c011001e)) (q (w 0x19446438a2f030a 0x202c00f855d184a 0x1f8c00487d10fba 0x29dc22386fb1c8e) (w 0x7b45f082ab103a 0x1f3c01782e10036 0x20542f085510faa 0x3c009803f1cc6)))) (q (q (q (w 0x2a5440c40098022 0xd341b18a87145a 0x29043288e371016 0x17b473a85cf0c4e) (w 0x20542f08009100a 0xfc01c82e11cc6 0x26008800f0026 0x1f742aa85391045)) (q (w 0x242418cb7150e 0x26008800f0026 0x3e3488c190e21 0x4634a8b4f0b79) (w 0x2ae441e866f1c7d 0x2842009c1ef0db2 0x18a43bd401b8012 0xe62d18db0805f))) (q (q (w 0xfe564845b0b99 0x7b636f86650db9 0x24f2170c58b11fd 0xbd21c8c90115d6) (w 0x149450244478686 0x1aae043840e8907 0x1b7609d819b02b9 0x102c37984df0de9)) (q (w 0x255c2a189488817 0x1b7e204801a8a87 0x24f23bdc6c30de5 0x12623e7c917069a) (w 0x285c1818aa31766 0x14e44cc47d58bce 0x20162f787948fc7 0xa1e36b82870db5)))))) (q (q (q (w 0x185a40ac6950a2d 0x1e0403048198b1a 0x20760d582068f03 0x2eda411c01701ad) (w 0x174c04380830aa2 0xc840888046904b 0x7fc1a682bb1d2a 0x15d474e87a71482)) (q (w 0x209641285d30cf6 0x145a4fcc6fb13f1 0x373c47f4a118d22 0x28b64a589591276) (w 0x382a517c53d12d1 0x330a4dbce0d136e 0x14a428a4a319d5e 0x13a42738862969f))) (q (q (w 0x131c6b28513039e 0x15f46f4862513e6 0x218e2f583511376 0x131c28984e71995) (w 0x19040fe8de90c4a 0xd444dd857d010e 0x73c03e46418bd6 0x22f433e84e71aca)) (w 0x18fc2fe85130036 0x37a43128863098e 0x17ac1a889bb0afa 0x6418c82)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,153941828894725),(1,15089787958356128956422),(2,56221692196621356771491956),(3,14794586003383372529668),(4,136903023509662),(5,1062978720179380399),(6,7121298996997744017558),(7,69827176546326),(8,495453140528185382),(9,21103969179244283554915478006930006057),(13,13825851550),(14,1040437629345521833),(15,23220150301),(17,2048711556803578913924463196241926),(19,15906611389),(20,619041354937053067384743846050),(21,563017030409404501),(22,10403119255),(23,1657383493657174057),(28,586854006999718366107749556377),(29,873798943896707223),(30,106663836401810),(31,1044962122311295142),(34,186923755470933),(35,1245321),(36,1376393),(40,1121496924677259414),(41,3514697),(43,1126029113553281187),(44,14610163604140780027908),(45,11806479192865622122537),(46,8389558364),(47,6678523088336269287572),(48,25636626494),(49,1024085),(50,1153061708111863998),(54,13691617436),(58,2555776748051376639547262783062022),(59,1720444885033033783),(60,572024227583475734),(61,1148520721666203814),(62,106663500832914),(63,106664373272722),(64,113812473921682),(68,37783211921960161851744309),(69,819753550150434983),(73,116012302827723),(74,1148554808472903833),(75,89464347867010257324900377),(76,1712334),(80,15643064168782196015123),(85,106663500800151),(86,137454121312403),(88,954869236425367636),(92,11419297443522526141143726061446041386438640058372),(93,1544791851490902024),(94,114859316620719919984779289),(96,37783285758476052389650484),(97,10182981046451145187346),(98,112712828297396),(107,65289853518029061671288978),(108,116558635663509),(109,1121523864859648153),(111,7859128224800700661913),(113,1121523316177961144),(117,1396151622304178207),(118,193134968324319696343904960528),(119,873787398823288983),(120,71032841393951917171163305),(122,9187320822455136936083),(123,86871620378770),(124,100065759912082),(125,100066162573463),(126,100066162565266),(128,1040487),(130,93696104703966975753502742),(135,468430992672342038),(137,108203214782563847118823462),(138,477902286077393011810380193929),(145,3800470662187575484441),(156,69520023853916902279889046),(160,878300893853974677),(161,11806208973589243666463),(162,131403519197352),(163,188024407646239),(176,93696104703966975552135199),(177,1148555359906414767),(180,14094852773213834756127),(181,15495544262687186960406),(182,524942798422984831457911537729),(184,105565935378584),(199,1126029113553248419),(203,88521290514584),(204,105563922088092),(205,105563922088088),(206,105563922071704),(208,1117021365884862616),(212,209463139639321),(215,1126024165750775971),(216,619045283687622302266452934804),(218,1724935836451282969),(220,631421359792798649856881483948),(223,1126025815018397859),(224,188024407449625),(225,5152301549780750329694386312364094),(227,616563055272628431878146506900),(229,107598678058758090038616109),(230,569521333927353402381327401021),(236,7121258459103539544200),(239,810742502202319010),(240,1026915284316102818),(241,1026919682631049378),(242,1067478468093345957),(244,140209296483155817754774280879816640167940),(245,229256563998836),(246,210015244632126),(248,2089281327771555914135819929124868),(250,869299193969549462),(251,63777995150135236364533906),(253,1121499123834806441),(256,1148518522038804630),(259,819750800968704162),(260,1035923583082487970),(261,1035927981531660455),(262,574473698252265855907775398024),(264,64079857656643871671869592),(265,9445881521099196866747),(266,11806479192865219354649),(267,57181517684774),(268,93091900318798168434581540),(269,202317521821733),(270,1032497610030232486351093956709),(271,93696437024585678647124006),(276,9408708772937415934118),(282,576945347238037414245242708116),(286,4706083587042561680726951894204552),(291,856686849345624487141763497988),(292,188574767472695),(293,180877582188566),(294,9224227823599924568218),(295,9224435015573008916643),(297,8338788611661627687075),(304,9445881521095438426258),(306,1121500773102297254),(307,1053937981793280162),(308,1053946229137195179),(319,14020088513050674896941),(320,57181517660198),(322,93696104703966975552249878),(323,1720444884832141359),(324,869297544702107805),(330,1044962122311000235),(332,76775423666717570975252678),(333,1144045712696787135),(335,208915598368821),(337,2793753),(339,8670825501939333505178),(341,1148547113099509926),(343,14966964375),(344,97318457409704),(345,105564995961004),(348,3947895998188773302313),(349,1121523315305283753),(352,35738087776281),(363,37783433399999681121714226),(366,869297544769216676),(368,1585393522872991809),(370,2883613),(371,2892123),(385,3481929),(386,96721149956663135383289918),(388,60480119693382),(389,37783433336941040001318980),(393,767579045015889507946433273894),(394,25502392421),(395,6752323574330410852500),(396,1121522215592206489),(408,64080152809038354181685307),(418,9408897951063156179119),(430,58337681405927365620785305),(434,5030565002197725974164590453653668),(437,1153058409308528856),(438,229256563482677),(439,2695465),(440,1612349146718330978),(441,75564985024913520991813802),(444,105565935509676),(453,855787295844155546),(456,8633895965198249590849),(460,571997215297214292179675316372),(462,14130777953352280350745),(463,1116993324109840424),(464,1116991672023490619),(470,1541621604640814286542195166150660),(472,112163139592379),(476,112163139592373),(478,105565801365684),(479,3187019),(481,77379997130867645116514480),(485,819750801170038951),(486,616563056194970140812250390664),(488,115465034174906452214276214),(489,9187518980837935972488),(491,118477608298068373619736582),(492,75264081852675110420553876),(494,23623073809),(495,2535603285633552143932917880659988),(498,1582186424452580546205703156662278),(499,345765103788262841748071801468834699190313),(500,61662338072320388378099860),(508,9445881521098995540143),(517,77380661420827578235044022),(520,9372022478411073536182),(522,8486322021407753470017),(523,1724948484660822108),(524,3547457),(526,1130506872912519316),(527,4686036009554618597436),(528,11806208975237974138905),(529,9408681751889541669027),(544,9445737374571684036767),(547,9187325326054764462228),(549,22012559367),(561,37783433363964284818071593),(563,1076486766054400162),(566,11953940565911115702338),(571,574473397570472576175874310306),(572,125358017388738),(573,130307430449349),(577,9187523500381287293080),(579,2089263990565602016948735816286212),(580,188573224058888),(582,13826056386),(583,15436669122),(584,15436726471),(596,589327771199949475862355165379),(601,1053969871657541835),(603,827477),(617,1827025),(618,1040445327000658083),(625,16644489335),(626,1712332),(633,70124818809618394554597512),(659,4612068856835065946137),(671,572025879937949751),(672,562996687028019225),(673,8412580091006807113828),(674,75566571647587285131018405),(675,9224444022774008684714),(676,1810644),(677,1603340297994412073),(679,2080991),(681,1126025815018348707),(685,4686022498755334078496),(691,13134604255219358916644),(694,1044961019980849315),(695,636371305011517603738155253896),(708,1720444884563271739),(709,23622852633),(710,102266125508775),(712,1603338648727093284),(714,25703718944),(715,70428378623756191166537896),(717,139653681111143),(718,1031441426213814467),(730,3800443646087772053529),(733,13208332681418425950249),(748,2535556246632068606639091914768390),(761,9150657044278133719206),(776,1071986469458493610),(777,126450683060309),(782,15906717924),(783,1148521271623344298),(785,130307833233565),(797,210015244607591),(800,4807512978312362366891740032737428),(805,131407344877727),(807,139654017630367),(821,42207654295803906700856413770868506686),(822,1062978718233223331),(824,12655015938598263078962),(837,14228553845),(838,14757953769649577033780),(853,9371878340133253464222),(856,17047568507),(859,463904850170945561),(861,17046659131),(863,14020561422896446799931),(872,1711436584052072501),(873,195720251220053),(878,4462605538604829501632010700095634),(879,1148531167496429742),(882,77682892826165798889537686),(885,4353895502397200211993),(886,5050909321196418182810300444950690),(896,125355802558629),(897,108205945224981113943679040),(898,1071983718196240547),(899,14499438098204019703812),(900,1541621601013594069809542570573828),(901,14647012050793696116740),(902,24025849959),(903,105565801291950),(904,22952271894),(905,208915598884980),(906,1711436585059000412),(907,75566534713565092133683362),(908,23690281008),(909,1153058409375244457),(910,27716927510),(911,1026915284316119205),(912,14315015698961427202052),(913,9187518984687434784937),(914,1531332182986686549),(915,1711436586065240109),(916,69219341984065531151794349),(917,1121522215793655977),(918,16783085645583277417460280062726160388),(919,14610172612439680614406),(920,13826089157),(921,15532708014096953131058),(922,24698019944),(923,828762948898160661),(924,28253872150),(925,7139717689070960115410335992692740),(926,3252501),(927,22952271951),(930,3449113),(932,3514649),(933,3547417),(935,3514715),(936,7139601313035786873713573201231876),(937,93701122785877303921459262),(938,1148524020402397338),(939,1153058409375244441),(940,9371756729744275439675),(941,3449129),(942,10330415394599735599124),(944,3547433),(945,1896123751997972505),(946,1153058408301600951),(947,69827377922140),(948,93090424309049696622772249),(949,1044962122512498852),(950,3449141),(951,25636626539),(953,569483248557709473859642834972),(954,2393462999139871937875617673019400),(956,3449143),(957,1153061708313223358),(958,210015244697710),(959,3547447),(960,8523333654),(961,3416379),(962,69786640224335381848774259066278035460),(963,9224444022773002051779),(964,1153058408301502617),(965,1040457420152053829),(970,1148554809747972280),(971,3383643),(972,2711877),(973,22952198211),(974,3285317),(975,531481935332540438),(978,3121495),(979,15302197353),(980,2695479),(982,193137990638882247014594314246),(983,3219787),(984,4501537042519412146226),(987,70126220762173494508462216),(988,3449173),(990,130870573657116822674391062),(991,15532613406614914244649),(992,27716411417),(994,70126220964840976305021097),(996,3416411),(998,15385134061507276718130),(999,9187532492732100952104),(1002,8620598555553992663971799094337544),(1003,14094366416893698367606),(1008,3514721),(1009,563017031416135784),(1011,414377899324776473),(1012,60480321003605),(1013,3449189),(1014,9187302805307043135638),(1016,3023201),(1017,876647),(1018,1121502422638174372),(1019,3481959),(1020,2941031),(1022,8376907545459164319644072468856836),(1023,3416427),(1025,3481963),(1026,9408960999806121476265),(1030,125356406562981),(1031,1711437685778292789),(1034,22952075334),(1035,15436529783),(1036,619041959399944847107890184359),(1037,130307430326466),(1038,819750800968704165),(1039,1144031417501761662),(1040,614082642312588481869745782932),(1041,65289853518029062678151320),(1042,1148544913807695977),(1043,636371306339701190894801985672),(1045,1148547113099608242),(1046,1035953268822368280),(1051,3137628),(1052,131405465313438),(1057,9261310487121687404713),(1058,1153058409375342773),(1059,98967523492005),(1060,9224367436838580076701),(1061,96722478149251443165265980),(1062,3121255),(1063,1148531167630712956),(1064,75566645434563579096678556),(1065,9224444022773874507949),(1067,616565474637103347060052426914),(1068,35062686146509022262108228),(1069,4624914331826504083257258937614487),(1071,71939757254703061325463722),(1075,71939757254703061325463715),(1076,139646299070563),(1077,1076482920313839767),(1079,69218973125759544814043284),(1080,5071218964572726958226647071015062),(1081,130307900350620),(1083,1121525515335098537),(1084,619028055092636659757889044629),(1086,1053968768722395188),(1088,302077016844076556262427672617),(1090,64080853794336300875415704),(1091,180326685646918),(1092,562985691509088281),(1093,7084410014100092207255),(1095,68915560935102388437794964),(1097,837769594772881471),(1099,69520319015335080343437364),(1101,9187311813598091051032),(1103,7010591510958326505635),(1105,75566645434564681091612874),(1107,8412553066109567713317),(1109,463901001746030617),(1111,102266796671027),(1112,3137661),(1114,309521886412797387749083013175),(1116,11363640238757300838436),(1118,1126024165952233619),(1120,4686036008454704562231),(1122,69827176398910),(1124,9408965504507206656175),(1126,107212988154007),(1128,109413152260247),(1130,9187550532427431878822),(1132,13691871431),(1133,860289794953273506),(1135,1126029113687449763),(1137,2080891),(1139,115461787583977723173716078),(1141,591805464999363104327379255458),(1143,70126220825230486764150952),(1222,6789217068525546659988),(1223,8449581680390569484436),(1224,1040457421293019305),(1225,9224444023324234260675),(1226,4612235513113841729572),(1227,14462598659850004201478),(1228,4612235521360984342620),(1229,1582191371073917402547305542893572),(1230,37783211800348677456191536),(1231,14020088513049668362293),(1232,1720444884026351671),(1233,3416445),(1234,60480119300121),(1235,495453140528414790),(1236,3383607),(1237,7785354762053322211474),(1238,574473699912481836888856273032),(1239,14499483139698522718212),(1240,93696104744503220824875046),(1241,12655029451596168396860),(1242,8228198220861722239142),(1243,76774611784754908965339189),(1244,1126029114962755762),(1245,1067454278904684692),(1246,995401083450245292),(1247,3481957),(1248,75566018042581648525205658),(1249,93092785762508758556491812),(1250,31133455732202860324511785),(1251,103671550775930616767987734),(1252,1126025815018365091),(1253,2941225),(1254,2231322579063310815410740550508580),(1255,1711436586065338421),(1256,995401083450245285),(1257,13355992209000575574090),(1258,9408879935012157595801),(1259,13355992209000575574058),(1260,1071985917487964323),(1261,112162871140533),(1262,8560320698774942400676),(1263,959382179283705925),(1264,9224430507026854420650),(1265,13134604255219493412900),(1266,959366237036699797),(1267,6198678034646481461301),(1268,9371981916322646179892),(1269,8117540287063797440665),(1270,12629004730224578821920678820347691012),(1271,3383611),(1272,1153058409174016169),(1273,589331096225663323305812541612),(1274,208915598835772),(1275,3407964),(1276,1148554809747972279),(1277,70126147164348934111248553),(1278,97020798308884142606401578),(1279,210015244697707),(1280,3383679),(1281,6863008542921312927809),(1282,1121523865061073065),(1283,1067470223769706644),(1284,3416405),(1285,1040457421158785193),(1286,1067477920552427668),(1287,60480119693410),(1288,22952271942),(1289,75264192600692998406480008),(1290,1153058409308233897),(1291,3481897),(1292,1878069772278464597),(1293,1121500773102297238),(1294,6288071918720407966795179556749350),(1295,767580859659285791367617773606),(1296,2793564),(1297,869297544769233046),(1298,1148524020133961878),(1299,1540295948444819481),(1300,972894631594852509),(1301,10920940901734180749337),(1302,93700237387201062685048934),(1303,136353669947485),(1304,102768066640170196032004212),(1305,1724948484660822076),(1306,1044962122311188591),(1307,11400650854583918886972),(1308,9187437914944326279304),(1309,9372022455321329320094),(1310,17248551039),(1311,619040145863654989422258593979),(1312,1148554809680863401),(1313,13355688054),(1314,3416421),(1315,210023767572542),(1316,3416373),(1317,1153058408301600949),(1318,2352920464969264934159934936186916),(1319,1153058408301519029),(1320,76775275885571357000302708),(1321,1711436584052023349),(1322,2892105),(1323,2892087),(1324,918837140670292132),(1325,3137889),(1326,1148548761762881719),(1327,9445881521098727342287),(1328,8744675526429528965284),(1329,210015244730430),(1330,69823350890521),(1331,1148521271623344282),(1332,1121499673590669476),(1333,8781695141208057634985),(1334,869295345343127705),(1335,69827176153120),(1336,108203214755541699464314918),(1337,1724947384947867740),(1338,886434589775233926849236893766),(1339,55529699614745),(1340,202317119365161),(1341,3383639),(1342,125356406186101),(1343,136353669947412),(1344,4686036005155767115874),(1345,8389451808),(1346,196271349350507),(1347,3449175),(1348,7121285486749557342374),(1349,9408879925118163730598),(1350,1121523865061089461),(1351,1657385142991724585),(1352,2892117),(1353,1121496924677128255),(1354,22951682073),(1355,25703661638),(1356,572024230804766782),(1357,63475322562768668357368282440853799018),(1358,1153061708312854715),(1359,17780006657277244793562698656725909508),(1360,1531274456545533977),(1361,89464347867014655371427848),(1362,7859263338287885222045),(1363,4501528025422673436727),(1364,1035941175671111790),(1365,2810167),(1366,1058459173606678686),(1367,9408911464061330055370),(1368,9445881521098727104687),(1369,3449191),(1370,3137895),(1371,3137847),(1372,2576168112700718018210119968768038),(1373,108202919607636519910039593),(1374,8707894651363544965283),(1375,193520221036569),(1376,619042261631404247767808622746),(1377,1040435979809480854),(1378,69520319015335079537770549),(1379,208915598884924),(1380,1044962122311155878),(1381,3121505),(1382,1441187619047546905),(1383,1715941285204770926),(1384,38388006990271438771683388),(1385,65289853400927223680278664),(1386,9224227824150620053658),(1387,33249297426094275942604841),(1388,3137905),(1389,25703596136),(1390,572024230805094504),(1391,20771662180299868196784403212772540486),(1392,2892119),(1393,1612358492500041766),(1394,77380439803184168507408544),(1395,1121499673456353443),(1396,23019094048),(1397,50581897404441),(1398,208915598835804),(1399,1878069772278267964),(1400,619045284056678809521241235619),(1401,8781708641010212880551),(1402,591806673925196236353848246467),(1403,1711436585663029340),(1404,107599010113662765448470569),(1405,14228807843),(1406,4316853399310570020889),(1407,8523825231),(1408,6936804533563976556697),(1409,8523849831),(1410,9445881521099196866719),(1411,14093884494345342033979),(1412,1126024165750956213),(1413,180326887120964),(1414,28253675588),(1415,3481969),(1416,210015244214327),(1417,572017632997081191),(1418,14020088513049064382517),(1419,9187550532427633672358),(1420,1058470171340398770),(1421,1058471820607840434),(1422,23958716464),(1423,9224435015574619766895),(1424,1616862093402620014),(1425,28522168424),(1426,210015244755054),(1427,3375196),(1428,8671014676765800259753),(1429,3022940),(1430,97318323159207),(1431,6980075568),(1432,24696594473),(1433,9224435015574619504751),(1434,1126024165750923445),(1435,9224412494276874133685),(1436,9445881521098995851486),(1437,7859159753297432559763),(1438,2535603293492750608089669339357206),(1439,3449161),(1440,1148554808674230456),(1441,76775977055519084754739326),(1442,563017030409355349),(1443,1711437685778710620),(1444,188021186420761),(1445,62266800982128803282567318),(1446,8670992131822984339510),(1447,9150575969589102051476),(1449,93091568025199964062130212),(1450,972894631594918084),(1451,14351918195407746891782),(1452,1153058409173942441),(1453,1153058409308135593),(1454,767558490066956874748384395302),(1455,93696104744501571624558630),(1456,93698835407627663031894119),(1457,8633941019887496151101),(1458,9224444022774277382349),(1459,1062975419295498403),(1460,1711436586065240093),(1461,24696938599),(1462,9482495752530923241638),(1463,1076488965346123938),(1464,572017632795385911),(1465,1720444884831625247),(1466,69827377873000),(1467,17047535735),(1468,102266796171322),(1469,17047142519),(1470,14832730285),(1471,33249260523598929268760617),(1472,107214598815895),(1473,3137883),(1474,1121523315305259177),(1475,12987345580991273508922),(1476,3121521),(1477,4612235521360984342588),(1478,6912548889),(1479,819738699427684393),(1480,24092983400),(1481,28253798422),(1482,819747501359243321),(1483,1058450378654703779),(1484,2576168112700459763793088035045414),(1485,9408961000904961990831),(1486,25703145497),(1487,954846689523851287),(1488,25502392436),(1489,1071984270166999111),(1490,9224227824150619938979),(1491,1071984270166769859),(1492,1031425481885638804),(1493,4686036009554618966108),(1494,122607761547410),(1495,103669742715787666243502102),(1496,315282214042779673),(1497,1044962122310148135),(1498,122605748281490),(1500,1126029113754673330),(1501,139650460000379),(1502,1126029113553232035),(1503,97318457376933),(1504,210015244697703),(1505,1144019870952112191),(1506,1026913085091496093),(1507,70124781916130796891324552),(1508,5152351081587569096297995543396522),(1509,1657453321169076248),(1510,1040435979809628329),(1511,8338932739496235008195),(1512,71939757146614470708412578),(1513,1076489519061254295),(1514,7859182271295569412253),(1515,927847638929694901),(1516,12544812859015041876053),(1517,27985420404),(1518,2883669),(1519,1062977070912282820),(1521,1541621599501957116888347532460036),(1522,7785455701),(1523,9224241334949502181530),(1524,572020930927640626),(1525,69520245219352135603650710),(1526,1153058408100192409),(1527,37783433323428591448793129),(1528,1153058408100274329),(1529,1153058409375260825),(1530,139652204781652),(1531,572024230804947006),(1532,111229661771603285281407078),(1533,2809948),(1534,7919599686),(1535,579425458704555281633075757115),(1536,2883601),(1537,202316918038569),(1538,792358399016495303203293200440),(1539,210565000421417),(1540,1121527164602982598),(1541,8117526774614708134039),(1542,11437553315291949621270),(1543,11806208975238712434729),(1544,60480321028199),(1545,70126147164355531113824418),(1546,3137857),(1547,186924762046484),(1549,7919542342),(1550,8560320698774942179491),(1551,1044962122511458341),(1552,572024230805037148),(1553,136355146358895),(1554,2883661),(1555,10330469446041131466760),(1556,1148531167764930743),(1557,13134550210372348321833),(1558,1477237856945905689),(1559,1058471819668201636),(1560,186922681409561),(1561,954870333856481429),(1562,7139635984424568453294281191522308),(1563,2883709),(1564,1121502422502916120),(1565,1053947874444697664),(1566,1144042963514286180),(1567,1035933475935215680),(1568,1896072622291361817),(1569,12101748727673526992937),(1570,14499595759925105573892),(1571,1144042960293060660),(1572,1035926878865449012),(1573,1053941275630002228),(1574,2474746160557424380961121165000745),(1575,3514493),(1576,8449599696438547857603),(1577,309521885453336992541565165609),(1578,23623344205),(1579,68727262117920),(1580,13134617766018240913449),(1581,188579465461830),(1582,1153058409375260841),(1583,3121244),(1584,28253798470),(1585,3121277),(1586,8117526774614708166811),(1588,1144030866470928510),(1589,98966449619093),(1590,25703719028),(1591,38388006990243397802205209),(1592,569521333927362409580582133815),(1593,180326886924296),(1594,15302484165),(1595,1657394488840413225),(1596,1071983720276615337),(1597,12101532525202183102489),(1598,180324470693913),(1599,1657423630193664052),(1600,1148547113099706558),(1601,9408965514402811355323),(1602,8744806156658789417129),(1603,202317119201321),(1604,22952198151),(1605,23958765672),(1606,115154796472741747224911913),(1607,28253282329),(1608,70126147164364328146378915),(1609,1022418282630906004),(1610,209465153126474),(1611,103915728519336),(1612,7084369471805827547192),(1613,7121289989799294681236),(1614,7527140876319328665753),(1615,27717001295),(1616,8707908163813707784361),(1617,792352354387397244354023620664),(1618,8449478083853298245780),(1619,12215083159),(1620,76775275912596254239293566),(1621,9224227823600260194458),(1622,9224214307853038772375),(1623,3837386691973973590038),(1624,7859159753297432559769),(1625,9187437918794227794073),(1626,2474746160557239751383100902752281),(1627,2801767),(1628,15302557813),(1629,20871307289),(1630,279253966913945625),(1631,125359560949957),(1632,193528274583584),(1634,139653682086014),(1635,843868),(1636,13245334269154263154750),(1638,16040845470),(1639,121508921090199),(1640,65289078637662383513960584),(1641,11437260579666835947545),(1642,302093037177419970027303878681),(1643,1144040763417411709),(1644,1153058408100077721),(1645,70124781916129697379680392),(1646,64079857656643871470452887),(1647,14352021807335429160964),(1648,202868419117163),(1649,23622557721),(1650,15705358460),(1651,1711436585663029333),(1652,1126026914529951907),(1653,1724947384947671125),(1654,1333101226581327897),(1655,505137873709823067874733064348),(1656,1153058409308528824),(1657,9187509976388265722025),(1658,7859182273494592667801),(1659,1148531167496462499),(1660,7121289989799294681252),(1661,918840439138066596),(1662,792351145461658709914391724094),(1663,108203214782565496453390374),(1664,1612417324895600692),(1665,128658296963124),(1666,76775276074725840690413686),(1667,1148531167496429731),(1668,69520097636390697002066044),(1669,16644735093),(1670,563000535318700057),(1671,136351522463861),(1672,16644472949),(1673,139653413257335),(1674,1044962122311262374),(1675,17047683191),(1676,13826056389),(1677,15302295669),(1678,68915892985504563731906708),(1679,9371972909126814449723),(1680,828762948898160788),(1681,139653412782199),(1682,1612417324895699008),(1683,7527140876319328600212),(1684,14228742341),(1685,8781650092016168157382),(1686,208923853799604),(1687,918837140468826260),(1688,16644866165),(1689,69520319015335079537770556),(1690,7527140876319328641172),(1691,864793395117137981),(1692,9371783757942464954486),(1693,824258248618221716),(1694,9445881521098123108527),(1695,8449527626197978390676),(1696,196828286730364),(1697,837753097467387927),(1698,1031424932129874068),(1699,995395035397914781),(1700,75566534713557944435646623),(1701,11437801079798351495230),(1702,8707921672961711890605),(1703,1126024165750956215),(1704,9187347846801680384148),(1705,128658296529007),(1706,810740300225749029),(1707,7822257256847622438975),(1708,22953115772),(1709,1144019870683431036),(1710,1144040764491612214),(1711,61662153604879651886669980),(1712,115460902113240587351048310),(1713,9224435015574619766959),(1714,7121258461852318597268),(1715,7084369463003761303576),(1716,106663500767381),(1717,188031925125204),(1718,631424986238126017978182123670),(1719,188031924879414),(1720,14094177265705657794663),(1721,792351145461577602233971179552),(1722,1540357528612962406),(1723,118478825963314075041660934),(1724,927842140230459543),(1725,59486644655632043297550292272284450868),(1726,579425458261576690648008687686),(1727,196819964190821),(1728,1148554808674230453),(1729,8523251547150365376687),(1730,116560447316022),(1731,531481937547132950),(1732,128657088397405),(1733,959372836052836505),(1734,1058450378587398298),(1735,8486367065098930667583),(1736,139646299136107),(1737,564555670680510410432195772523),(1738,8338770589565932830883),(1739,14094366441079263150198),(1740,9224421501476128989362),(1741,9224227823600461521044),(1742,1720501510016548926),(1743,7822239234750920949799),(1744,616563055457095872614973587604),(1745,125909316329618),(1746,9150575969590041936053),(1747,314474553411886589506304573502),(1748,927846539149631651),(1749,115460902140262185115271286),(1750,14094348405793723768950),(1751,9224290877294182326426),(1753,71637525831346041698820274),(1754,8670888555082895777973),(1755,1071985916682657955),(1756,114856439320532364592840806),(1757,9224218816401005469850),(1758,9224218816400468500634),(1759,1144040764491858004),(1760,828761849185181853),(1761,71032730672951778725888163),(1762,9408897930169482076306),(1763,71335072983970160691232939),(1764,16644735008),(1765,7121289988698977624212),(1766,579425458704573303732327915626),(1768,9445854489604418863297),(1769,767593552125670840301001302066),(1770,6288126402590722386705281780105275),(1771,111228259792032085591261242),(1772,93696104699460626541756441),(1773,37782990615078320954892329),(1774,5071218966085360156933259036893352),(1775,106663836426386),(1776,841854844054084406161070129189),(1777,564559297605601783394453438615),(1778,128658297225300),(1779,8449491592453157134484),(1780,130307430523052),(1781,1144039657127600228),(1782,139646299136103),(1783,819738698890780713),(1784,495453140528185392),(1785,111229587984633591405330484),(1786,628943060054600556546077130854),(1787,112162870960284),(1788,1153058409375260853),(1789,75264118804708954893263000),(1790,67103537305263849730162838),(1791,5213210693125566087811246516027574),(1792,70126147164364328146477219),(1793,14966907074),(1794,130307833176236),(1795,1053958868487168084),(1796,1153058409173819545),(1799,196819964190818),(1800,36876591452319022087331865),(1801,9187541524128665608361),(1802,115461086585174478713471094),(1803,631420149132809441467375648930),(1804,619040748813742612264443461786),(1805,8449527622899644932249),(1806,9187509997278986649769),(1807,9187509985184761421977),(1808,108207494967656087592648759),(1809,8671001141774642364579),(1810,15906717853),(1811,9445854489604083163321),(1812,14094456511972164558948),(1813,633883637795502613714926026904),(1814,1067458677488124060),(1815,591805464076872770557117186184),(1816,810740296265965623),(1817,1153058409173934249),(1818,15436415081),(1820,9187406390848056967318),(1821,75264118804708954893262984),(1822,7084306385671010312231),(1824,619041052373430647621349114023),(1825,15906668701),(1826,1144040764491595828),(1827,1153061707239137467),(1828,1121522215793533081),(1829,309521886338902306918762979348),(1830,1044961022799544493),(1831,8486529200183074332736),(1832,8486529178192841777176),(1833,38388006990271438771683390),(1834,8560320698774338437276),(1835,70126147164355532120555688),(1836,1067478468093321378),(1837,75564874330933331311657111),(1838,1067481767433707700),(1839,37783433363963735062257705),(1840,70126147164347284642406553),(1842,1053958869560975444),(1843,8560329705972988919954),(1844,1044962122311393487),(1845,864791192537104447),(1846,63777849122836),(1847,619040748961330080599998980250),(1848,209463944945705),(1849,864783497633431653),(1851,75566534736084739202343082),(1852,102265856532538),(1853,75264192600716638376313001),(1854,8560329705973794488478),(1855,188023401013273),(1856,569510453225987959791118975026),(1857,60480119693360),(1858,2809888),(1859,1121513418358202515),(1860,37783433332437440373948484),(1861,194068500373529),(1862,1657451117984661569),(1863,6198790591647723200536),(1864,9408965506706229878959),(1865,7010587004609114628248),(1866,574474000778877679640929181832),(1867,1126026914529992867),(1868,1126026914530025635),(1869,13577668421745984258152),(1870,16644866153),(1871,6789158511833712345236),(1872,128658162286691),(1873,77078245426438236204687515),(1874,6715371531134921302056),(1875,7822284280648101462100),(1876,8412670127810150105172),(1877,9445881521098123075767),(1878,8707903660214080413865),(1879,1144039663905783877),(1880,14020363265617588887606),(1881,8449599696438547734707),(1882,68723839262745),(1883,139652204839005),(1884,6174548009),(1885,9187509990132160897177),(1886,9187437921543006863517),(1887,1143983578947182617),(1888,909835989534924979),(1889,56221766037654587409121318),(1890,9187519004478375608489),(1891,1153058409308160169),(1892,1736797),(1893,1121527164602982471),(1894,1031436477001932956),(1895,1031445824998514844),(1896,231454110310425),(1897,616558522096002325091254960264),(1898,69826908110952),(1899,42208059943998700112592529993692856474),(1900,1720514703954722919),(1901,14020088513049064382523),(1902,125352647761989),(1903,572025876515315737),(1904,17046683741),(1905,103371570112087109447630965),(1906,777463220856599546766528233519),(1907,1540356427087642679),(1908,57126431012800783123857500),(1909,14832672924),(1910,69219342060632772667801748),(1911,1121522215793647785),(1912,102768066568065322322722836),(1913,616564265785084220624243851426),(1914,70126147164348934245490857),(1915,103669890568996971142897717)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1954235 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd444dd8d3f0c49 0x35940e78e6690c7 0x2d4633e84e909ce 0x34d401384c70a25) (w 0x218a5dbc35105ea 0x15f43208b51140e 0x171c023823a8c83 0x1ac25e89f308be)) (q (w 0x218e2be8b290cfa 0x13ce036804709e5 0x17fc2e44a07898e 0x281c43184f296a3) (w 0x3342be83511cce 0xbb416480d501a6 0x2e7458844f38c82 0x240c49f894f10c7))) (q (q (w 0x19f46d24b9d9312 0x190406a854d17c3 0x30662f5861d0bda 0x170411b82ad13e5) (w 0x17ac30e83510b8a 0x20403f801a98cf 0x30642648be080ff 0x11c0ec40818bda)) (q (w 0x1e1c32085c301a6 0x131c23c861d190a 0x20633b80810bd6 0x2042798a0b0c39) (w 0x34c1768a0683b3 0x11cc263862307d2 0x20473384f303b2 0xd4433d82c90596)))) (q (q (q (w 0x2f541dc8d5e8103 0x14a428641d986a2 0x131c1a88cb10992 0x13ce04084e703b2) (w 0x2522311cee117f9 0x1a0477189390492 0x92429c8b468493 0x20bc41e86db1126)) (q (w 0x2dec3118517150e 0x19fc73d86ad0d8e 0x11f430e882b09e6 0x12f42bf84e708be) (w 0x32c40ec84c71416 0x1fa124c3510102 0x17b4294407d80fa 0x1f427382490a1a))) (q (q (w 0xbcc65880cd039e 0x131c264835105ea 0x2f3203fc08103b2 0x15bc422424997ae) (w 0x2e72279c3510bda 0x924279861d1056 0x122c06982f1008e 0x15fc273845f176e)) (q (w 0x131c50584bd00fa 0x1fc1d7808103b2 0x334274851289e7 0x109c0328b9c8adf) (w 0x7dc0238237086a 0x180430188d50cfe 0x160406f81bb0c3a 0x13cc00c81f9039e))))) (q (q (q (q (w 0x282c1a8807f075e 0x76426384c90ade 0x3454326407f8102 0xd7400d40818b96) (w 0x189206fc1fd045e 0x19c1dd80cf194a 0x1ee45ec41cf80d2 0x1b5c6d38ea9107a)) (q (w 0x238c65c86231d92 0x189c31e8b7b03b3 0x3b0446d847d0c2e 0xf1c2be82c7058a) (w 0xfbc00d41f780fa 0xa4e46d8293046f 0x372c20e81f705e9 0x6a0fbc3510876))) (q (q (w 0xeee2be82931cee 0x109e4b98a2f1689 0x8b62e4822d0ba1 0xd440fb82cb05e9) (w 0x1b5c20b889283ef 0xe2c3118ec903b2 0x5ec0ba88e316f6 0x180423e82490036)) (q (w 0x345408e86270c7a 0x8ac11885cb0b9a 0x15f40fb82ad0466 0x26ec03f8cb908f6) (w 0xfa425e82fb10e6 0x32020ecc351039e 0x21dc21e86fd0aa2 0x107400d83bb055a)))) (q (q (q (w 0x37220fbcdcb06a2 0x21c31f89f3038e 0x26ec6e5807f03ee 0x73c1f484bd10e6) (w 0x7640c9818306a2 0x7de1f7838c83b3 0x238c7648e6d1d51 0x189c31e80b51972)) (q (w 0x76403f81cf10e6 0xfec37e84448463 0x8bc06f801b0326 0x17242e885ed03fa) (w 0x37e2be83510462 0xf42578ec105e5 0x18fc11685d103f2 0x11ec2be835101be))) (q (q (w 0x31c03f81cf10e6 0xd44179403d83b2 0x37c1638bd081bf 0xf422c801903fa) (w 0x319c156811481bf 0x185c4298bd10526 0x15f41a88677058e 0xbcc22c848b0032)) (q (w 0x7642be80df0b96 0x1b2206fc351007a 0x1b5c41d89a3145e 0x238c65c89871312) (w 0x2dec11d8119140a 0x189c31e85c10b8e 0x21cc03f835101be 0x122c12481d9039e)))))) (q (q (q (q (q (w 0x17f433f40df807a 0x109c4b441158afa 0x2fdc31141fd930e 0x8ac1ae83c71d92) (w 0x15f459485cb0036 0x8ac2f681fc8457 0x2dec2be867f0d5a 0x29fc4c341fd9056)) (q (w 0xbb408a81fc8457 0x116c245824901be 0x76403f81cf10e6 0x8aa01ec03d08fa) (w 0x31c01e807d15ce 0xf603f81d9016a 0x25a44c386b3084d 0x37e03f81cf10e6))) (q (q (w 0x2b4441787b91461 0x2f944ba411593ea 0x3b2465c8ea9022a 0x3184417411591c6) (w 0x188c54c889313ea 0x45431385c908fa 0x10a45e68b7b11c6 0x37c2f688450df6)) (q (w 0x32e401e8397075e 0x15f403f81cf10e6 0x37e3f88656807b 0x4562f685250d51) (w 0xf601e807f06a2 0x15f425e88d916a1 0x18f440c82aa83b3 0x19f444241fd8afa)))) (q (q (q (w 0x8b613a81e08457 0x8be483862b1201 0x16a40ee847500d9 0x5bc0ae42318b56) (w 0x92601680f70467 0xa4e5e380831c5d 0x14e4156cc951741 0x1b1c12c8dbc86bb)) (q (w 0x16ac2638a608777 0x16b220bc5750ed6 0x35a466e8da308e6 0x105c09c810d0146) (w 0x4362b682c51a42 0x20c0bd820904c9 0x105e16283430272 0x105c16280f70271))) (q (q (w 0x10761a1856d03b6 0x2a1c3dc8c171ad5 0x10d676c897c884f 0x73221ec6b11b2d) (w 0x28c06b41cd874e 0x35e66389648147 0x11ee1698afb19d1 0x306a279ca211541)) (q (w 0x1c841df84a7099e 0x25621dfc4b50892 0x5dc207456f998e 0x331a207c393071a) (w 0x1f742aa45c78a6a 0x482311c5390c07 0x1906291835b01a6 0x193615485e30441))))) (q (q (q (q (w 0x1ac6068815b0a1d 0x143c442c4c50a21 0x235633c89db05de 0x1aa42158433172d) (w 0x12f425849738d46 0x185225ec60f0c2e 0x19d433c860f09b2 0x281e163839293e7)) (q (w 0xdaa355c0850d55 0x16aa510c5e91ba2 0x6400a8ddf0b86 0x2b2468c8e569463) (w 0x1f253fcd150b9a 0x304c16a8a9988e6 0x1b1c2bb80571636 0x250c75f89609543))) (q (q (w 0xd34573c35f120e 0x3632594c9770632 0x30141e38b97029a 0x21cc4e788350832) (w 0x19b25a2c961074e 0x15dc2d489f30e62 0x34541f34b4784b2 0x6c77085ad103a)) (q (w 0x2e5c0fb84fb07da 0x104c1a483b112e6 0xc9c2bb86b3168a 0x19f448e86c706d2) (w 0x207c5a3861904b2 0x2ca44c582d91542 0x3b842aa481f92ee 0x2ca641987e112e7)))) (q (q (q (w 0x2d164a9898b053e 0x2d1e4c58ee100b9 0x2d4600c85811591 0x395216ac2d500f9) (w 0x2bbc3ed4b9d8bd2 0x3b245e3cc37176f 0x2f864b5865f072e 0x23ec5f2cc410fb9)) (q (w 0xd5417a80c7186e 0x25a5fbc2cb0bce 0x106c47d87910eb6 0x1a9204bc32706b6) (w 0xf3c04b8c058dfe 0x2fdc4aa839b0552 0x1b0c363896d128e 0x25e2f385e912d6))) (q (q (w 0x6c56480f51039 0x2d942a28d630c7e 0x75c03e8be1012e 0x118425c8471037a) (w 0x384c2d485ab1222 0x1a2c65c86190bd2 0x198450740978afa 0x384c48885df01eb)) (q (w 0x25c30c89650aee 0x1df25f0ccb90d16 0x198432e8371156a 0x16ee3fc85ba97ef) (w 0x2bc0288485126e 0x12b403e82cb0cfe 0x25b436180290c1a 0x19845f086270c62))))))) (q (q (q (q (q (q (w 0x384c488809712ca 0x1a2c0eb85770c32 0x16d44aa4be19972 0x23ec115832706aa) (w 0xbdc05484ea982f 0x352433e8c1706b6 0x358c30686430036 0x15dc70989110d86)) (q (w 0x30844b644eb92ca 0x12e42388ec909d6 0x197432f8be10b5e 0x15dc30c809712ca) (w 0xcc204bccb90d16 0x5b2198c96b06b6 0x25541988b590a72 0xda44b58cb90cbe))) (q (q (w 0xac2275c68b058a 0x2d6621f8445051a 0xd544f882fb02a2 0x19c65c868b09d6) (w 0xd0c1aa833089d7 0x264c3138a0e8663 0x1b44398965185e 0x13ac2e985e900fa)) (q (w 0x1a9405386770592 0x198419882fb05e6 0x13ae65c868b012e 0x1e443bc8b9f061d) (w 0x24dc48883c7159a 0xc9c1a18359071e 0x34bc4aa88fb01b2 0x1b1c70f8a59058e)))) (q (q (q (w 0x25c331865d0fea 0x3bca52cccb90d16 0x21cc22880cf022a 0x15dc2f485ab0ed6) (w 0xbec053807d058a 0x251c19882f30592 0x4563458cb914b2 0x26b62f780471359)) (q (w 0x25b43188d571571 0x367c19989550df6 0x23ec4d6891102da 0x1a2c331865d0cbe) (w 0x2b364b289371972 0x25546c08b7112d9 0x264c0b6869b0c4e 0x176c6178e130b56))) (q (q (w 0x2b34067806d10e6 0x24dc08a89651d92 0x19dc16282c900fa 0x13ac17d82f3014e) (w 0x197c52c89470662 0x32e42bb868b012e 0x4561ad8b00814f 0x57408e81750275)) (q (w 0xd540b8413b832a 0x4cc17a8ad502ba 0x25920b8c1150196 0x3bca275c911171a) (w 0x19fc22d8525151a 0x32e42bb868b09d6 0x287252cc6c711f6 0x23ec331865d1976))))) (q (q (q (q (w 0x296403e4a1d926e 0x75c363854902e2 0x25c0ee806d022a 0x32e434580a703b6) (w 0x2b3629280e294b3 0x29644a3833109d6 0x1b408a88fb03b6 0x25c65c80a703ba)) (q (w 0x17a427543318d16 0x76c08a88fb0662 0x32e405381dd00da 0x2872198c0970d16) (w 0x4ec49b88fb0666 0x3b246cf816d12aa 0x1b432f89650a92 0xb1c488809703ba))) (q (q (w 0xbb416582e9058a 0x29c0ed80490662 0x1e209dccb90d16 0x25b408e8d5701ba) (w 0x1e632f8795032a 0x1e437f863d0371 0x1a9423e84590a4a 0x4ec2f480e31de6)) (q (w 0x1b40ed85770092 0xb14163809703ba 0xb2c03e82ed05d2 0x1a2c05381d70662) (w 0x3b2466340799972 0x25b209dc965014f 0x2c5c313863d160e 0x1de45008b5d03ce)))) (q (q (q (w 0xcbc02d87910f1a 0x251c2bb86630cba 0x4ec488895513b6 0x1e41dc896b1972) (w 0x2bca198c68b012e 0x18f42e485cb11b2 0x37e437f86c3166a 0x4ec2f483311b0a)) (q (w 0x276c1dc8cb90aee 0xcc604b868b00f2 0x114409d81fd0dfd 0x19dc2d689dd1a52) (w 0x76c2f7871b04ee 0xee41988e131c3a 0x32e42bb807913b6 0x379403cc0970d16))) (q (q (w 0x41c0c281e8812f 0x25a209dc3390212 0x3740074097812e 0x25a437d8a2083d3) (w 0x1dba198ccb9012e 0xd5456644eb980e 0x1f8461b896a8f1b 0xcc44b6876f1082)) (q (w 0x1e64b4807912ce 0x2a3a198c47d1321 0x2b2c76d4a1d8bce 0x197c4b58ec90aaa) (w 0x244252cc07912aa 0x3b242ba8e1d1d72 0x29644a382c71972 0x1e44aa809712d2)))))) (q (q (q (q (q (w 0x25e57d81be80f3 0x3bcc23b848b1a31 0x1a2a52cc5751826 0x90c2fd407980f2) (w 0x1f2565c6610cbe 0x2a52580c2c90596 0x1c6a583c0e7175e 0x13bc0834b5d8bde)) (q (w 0x2dc62e3897e89df 0x243a5cfc17f0aa1 0x30225d7c90d1d4a 0x12145164be18c4e) (w 0x28b654385170ef2 0x16d25ffcbff1299 0x251447b890d172a 0x642bd8e00980f))) (q (q (w 0x30660ed8cda982f 0x25f201cc03910e5 0x306e03c8683102a 0x1f74620cec90aa9) (w 0x25f42428c1b150e 0x306e03c86830bd2 0x3ab411f82711831 0x9c62ba835903b6)) (q (w 0x1e434180a712f9 0x1f543a584ee9833 0x2d2402187c70f96 0x24144af847d01ce) (w 0x21146c28ef3064e 0x305c6fc86a50eae 0x246c60c85751836 0x291a277c0790d06)))) (q (q (q (w 0x302450d83c70dce 0x146c23e80dd1de6 0x1f645438a010a2e 0x197476485550fba) (w 0x1e43418c1b182e 0x33ba03cc4ef1832 0x34fc0e78411022e 0x3bd415d8795007a)) (q (w 0x3ab450584c706b2 0xf62ba8e1d058e 0x46431e89bb0c41 0x149401e82710dfe) (w 0x27742638451174e 0x76c15d8ead1416 0x15d403c8b5b06b2 0x2f8201ecc1b1832))) (q (q (w 0x2ad455d407988fa 0x198424285ba822f 0x2a545558c0c839f 0x1a2a208c0e70666) (w 0x2ae201eccb9007a 0x16ee19984ef83de 0x1a2e59a89b51d21 0x1fc62aa87f11439)) (q (w 0x10824dac719157d 0x10861e78589182a 0x33e2475c8eb0b91 0xf46854aab858a) (w 0xb34596831c807b 0x1b1437d8212965b 0x2f8674f85248427 0x249a606c35905e9))))) (q (q (q (q (w 0x2cc03e4c159896 0x30661ed8cd28167 0x25b260dccb71229 0x541044c4b9aae) (w 0x2ed618f831d176a 0x12523a2c7450211 0x136c38244958902 0x5fc2a8840b0e2e)) (q (w 0x15f4032863d1672 0x319e34889609673 0x24a254fc4a3153d 0x2afa618c8ff1862) (w 0x15ec6484c859522 0x30c429a8c849923 0x30c64ac88ff12ca 0x321632186450035))) (q (q (w 0x325648485b511e5 0x24123f1c6b30fc5 0x2422652c95f157e 0x243a65cc9230676) (w 0x32e665c8339066e 0x32e447c8e8f11e5 0x20b641689069973 0x330e33e86791d89)) (q (w 0x257a665cd7112f9 0x17bc6484cd39c9e 0xe9c3df882e9923 0x29323dfc335133e) (w 0x4a4cfc2b707aa 0x24244988c4907aa 0x4e34b85b31246 0x260a14bc2970415)))) (q (q (q (w 0x152a35ec6b30d7a 0x29362f382a9163a 0x157458ecae11529 0x240465d8dd299b7) (w 0x26361ac898c9977 0x33762bf858100f9 0x33be4b08a791239 0x10fa67cc34d0575)) (q (w 0x9b40f14d0b82e6 0xaea0f1c3d30f6e 0x24c269ac52306c6 0x78a6a4c92307aa) (w 0x8f20f1c5ed069a 0x10b45e6423d96a2 0x2cec66e442d8f6e 0x73420f4b3b8cf6))) (q (q (w 0x120439d41cd98e2 0x25dc340898a8903 0x33760698cd098e3 0x14d423585e510b1) (w 0xb7e51b82de8a6b 0x1d5c52c8c1d14fd 0x38242f485750a46 0x21662f48bf306d6)) (q (w 0x206e3c3881b0c19 0x206a51bc5391181 0x1b1c6a7481b98ea 0x30760698d3a94b3) (w 0x3f263ac4e700f9 0x148c569816f1d0e 0xbda69dc64106b6 0xb2c23a8cb11bee)))))))) (q (q (q (q (q (q (q (w 0x5bc69d80fd079a 0x12451c8ad30c82 0xf36069835b0a46 0x117a320c2c71631) (w 0xa345df4b1988de 0xc840db8138851b 0x214c0fe4d3b8cf6 0xb4c16a4d578afa)) (q (w 0x2d165a2893085ab 0x259435d82bd1731 0x251c4b68c4b126e 0x1aec5dd89509733) (w 0x357e58189528d77 0x21a43fcc7f91c1d 0x224c6a548698c62 0x345668a82929acb))) (q (q (w 0x25f45b08ab71995 0x36747648a72956f 0xa3421f4a73807a 0x33ac625428d888a) (w 0x3b244718a731ac2 0x246c2088904888b 0x312e4c589511282 0x252c49d805b1229)) (q (w 0x20d461f84190c62 0x2592665c6c91b4e 0x367c5cc46138c26 0x332c309853d1a26) (w 0x2f0c6548d13156e 0x238c19383550686 0x38746028613807a 0xaf46f685ba956f)))) (q (q (q (w 0x246c48288931282 0x344c4c5895112fa 0x2e663188aba8b77 0x1ee47788d130889) (w 0x10742dd86c9105e 0xbd476480b50196 0x298455b83b9193a 0x15dc70e86131b66)) (q (w 0x238c30d88730c32 0x111466b4613807a 0x28046b044459a26 0xb142224ab79052) (w 0x3b2441b44458c26 0x25f44a086311342 0xb14222898b12a2 0xaa421044458c26))) (q (q (w 0x252c48a88ff12b2 0x20fc3188b228843 0x3aec71a84211b3a 0x344c5e186ff16ba) (w 0x3012210cb4311c6 0x108416283431b66 0x306a210c44510e6 0x19846ba8d6f1732)) (q (w 0x2a1c55989a30d92 0x16ec6b0883d1076 0x38d42d385130a66 0xb1417d8d131d76) (w 0xd541dc8d3f0cfa 0x3545a184211d7a 0x238c4398619088a 0x20f436484348843))))) (q (q (q (q (w 0x2d47648427105e 0x36d401e82f51a26 0x238c4398ebd06aa 0x1084163861913b6) (w 0x2e5c129840e888b 0x1b1c2bb825903ae 0xb1c58d4253858e 0x1b222ddc4210b4f)) (q (w 0x20de764861398be 0x1f45dc8b99807a 0x1b1c4718ad50266 0x241a654cd5b058e) (w 0x29cc4a189611d6a 0x31d2539cd5b11c6 0x32a41e38a73117a 0x94c70f88730b76))) (q (q (w 0x1b1c30c89db088a 0x29e2129c5770842 0x32c20e44458bba 0xd0c5348db305ea) (w 0xb1c4ed8e1f04a6 0x32e43986190842 0x96c00486430c2d 0x390434542538d86)) (q (w 0x387c22e8253080e 0x4e4057841d00fa 0x36cc530856d082e 0x387430d86190686) (w 0x15dc06586c30cfe 0x1be4587873484a7 0x1acc364817b1062 0x2bc69980fd175a)))) (q (q (q (w 0x2f841cb803d1d92 0x37043548ebb1c6a 0x32741ad81151b66 0x21cc30c8e1f019e) (w 0x1b0c33f8e1d0c36 0x45612985770196 0x96e45e8bb900f9 0x1b0c354856d0a4a)) (q (w 0x10762bb81150196 0x20bc6dc8aed16c1 0xf43da87b91352 0x1adc49a44219d92) (w 0x16ee4ac88f9121e 0x2662345c1d70375 0x3b2471a8c990d66 0x82c345825b007a))) (q (q (w 0x1b0c31386450c02 0x28b4417420b8aee 0x3b2464c86b30d92 0x1ade12d8817007a) (w 0x2b1a39ac8171459 0x34cc3598735105e 0x75c60b8aa5072e 0x107419383550d6e)) (q (w 0x1b0c33f8e1d10e6 0x45412985770196 0x185c0bf8aac883b 0x82c35b86f30de2) (w 0x1b0c33f840b0126 0xc9c1aa86190aee 0x32c20e8db30d3a 0x45412985771c3a)))))) (q (q (q (q (q (w 0x24202838c8127 0x1b0c32286430c02 0x109c4178aec82ff 0x10541c3815d016a) (w 0xf42a48ec90c2e 0x6c12d84d70b76 0x10142018e230336 0x2a7437883c7052e)) (q (w 0x15dc3618e1d10e6 0x5fc109811504a6 0x32c049861913b6 0x116c22e84e08417) (w 0x96c2a4817100fa 0x100c3748e230036 0x38744398297080a 0x94c2bb86c30cfe))) (q (q (w 0x24c27289db02fe 0x5c610586190196 0x24ec47f8aeb12b1 0x2e5c12d8ec9198e) (w 0x94c2bb86c302e2 0x276c0bf8213022a 0x24e04980cb0c32 0x280c5ca82a91339)) (q (w 0x228446980b8822b 0x4544ac895f11f2 0x15044a240b9902e 0x2e605c895111ee) (w 0x250449a80c11275 0x205c5d780b91266 0x3a9c21084f50042 0x3602010cec9007a)))) (q (q (q (w 0x8616c80210a4a 0x23e448783331269 0x1acc0b640b9972a 0x8406540c192d6) (w 0x24c16382c5056a 0x47434d82608043 0x1b0c01c815307b2 0xe61ad8873019e)) (q (w 0x47441780dd1725 0xe5c0a98d3313ea 0xb1c40b80cf007a 0x329c08e4115858a) (w 0x3044aa416d82ba 0x2d8452b8cc08183 0x5b40c18c5712fa 0x33c2a4803d022a))) (q (q (w 0xb141638ec90092 0xd6c02480390f2a 0xb1406588730042 0x2d62010c0930596) (w 0x252a01cc3550df6 0x19847408edb180e 0x1acc39a882f15da 0x55401c80b91932)) (q (w 0x144c2918533004e 0x8406a84730a22 0x19f4065861b10e6 0x1f416382c5056a) (w 0x8604982c90596 0x191432186e51551 0x53469481b90c4e 0x46417d83190b5a))))) (q (q (q (q (w 0x2d742f7811b0222 0x38ec0ed89ad0e56 0x21cc2bb802106b2 0xb1c16280cb0c36) (w 0x95444540218126 0x5540dd83bb023e 0x139c03e8027029e 0x28a474385150cfa)) (q (w 0x148c35185a30b42 0x21cc2bb80d1012a 0x24e65b8d748073 0x24c065ca870c45) (w 0x246c3758904819f 0x33c497897d1282 0x12401082970072 0x7bc0084039902e))) (q (q (w 0x25f44a0891b090a 0x344291811e8023 0x4562428308819f 0x45449486850fc5) (w 0xe437986270022 0xe636180211c6a 0x24d208ac9cf18fd 0x248c47c890f0dd6)) (q (w 0x1acc08a411b92b2 0x1f1c4d18b0f0236 0x46e40b80930f86 0x46e08d841512bd) (w 0x35ca056c0ad01f1 0x20d45438419196e 0x34dc34289f5105e 0xc9c1dd8897158a)))) (q (q (q (w 0x11cc27486a900fa 0x52428a850f0b42 0x3440c1815502a6 0xe437d811b0a46) (w 0x363207cc8730042 0x139c03e80fd02f6 0x47e6538aa109d2 0x1acc0b6cd370d9d)) (q (w 0x225c2998ac502e3 0xef45c9815d105e 0x374653869d023e 0x12407c80cf024a) (w 0x46c29180d1102e 0x21cc01080390df6 0x10640b883048073 0x15543ed87e51346))) (q (q (w 0x246c5c68904819f 0x14e406740f992fa 0x135c37c8a5d078e 0x33e36186170962) (w 0x1db45878b531bad 0x1a144fa882f1062 0x24245c688f28237 0x34dc08d811f9252)) (q (w 0x1b9c0048325195a 0x33c31386450c86 0x6f40d581ad01f2 0x27e435185ad1972) (w 0x1b0c01086190aee 0x363208dc07d1c6a 0x1a145c541258262 0x34dc3598e35023e))))))) (q (q (q (q (q (q (w 0x190c6838009024a 0x2ed2098c6270c8a 0x102437986f90d3a 0x1a745f5417f8106) (w 0x32dc67e420b8de6 0x20bc41a8a870832 0x34dc08f868513ea 0x80410583c70802)) (q (w 0x3e4098817f01ee 0x13a403e867d0d86 0x1bec3b2420b89ce 0x21cc105811a84a7) (w 0x19f401c82530042 0x3b4a08dc4e709d2 0x21cc08d80d1069e 0x46e01c82530092))) (q (q (w 0xc9457984d70e61 0x82e33e86c30df2 0x92410584090db9 0x1004433420b877a) (w 0xd3c07c81310416 0x168427f85030d52 0x13a4273807d0236 0x8443985770cfa)) (q (w 0x2a6208dc03904a6 0x19fc0c78a2905a2 0x1b0c43985770236 0x12bc614411b8072) (w 0x82e36181b90de6 0x190c2ff84910b39 0x11cc609869b0416 0x19fc0c782d100fa)))) (q (q (q (w 0x8430d857714b2 0x82e08d80390d86 0x1a6c3508bb50de9 0x27e409880f88493) (w 0x19143218d070492 0x33c07c41318d86 0x15dc4fc85ad035a 0x33e03e80210c32)) (q (w 0x35b426b840115e5 0x1bc437989ab01ee 0x33c34d86a102fe 0x139c27d807d0262) (w 0x148c105867d09d2 0x8443985770236 0x241201cc0390d86 0x1b42067c95f031a))) (q (q (w 0x46e65c8c9518be 0x46c47c8b8d121d 0x3b240108c3101f2 0x48208dc03904a6) (w 0x109c28d80b501ba 0xf45d0882f150e 0x5fe5c4865a8263 0x2452098c0490261)) (q (w 0x199434a86c91ce2 0x3b2401e856f0262 0x331c4be41319c6a 0x46c1a781310417) (w 0x46e01c8ec904a6 0x2a1c5878b311835 0xf45d0882f1062 0x3b242b78ec90416))))) (q (q (q (q (w 0xfdc15883c28263 0xd3c09886fb07f2 0x1b0c30d86190a4a 0x333208dc11b0072) (w 0x320c10983b10882 0x6e433f42498df6 0x333438b84d715f6 0x1b0c1fc84410036)) (q (w 0x190c1fd80088373 0x1bec1fc86f10dea 0x5438b42558d86 0xfec5f0801b01fa) (w 0xac45ac844302ae 0xfe40ca836104aa 0x98629286c30df6 0x225c5628c5f02e1))) (q (q (w 0x922130cec904c2 0x92637d83f90562 0x18642bb82610262 0x1b0c010861b10e6) (w 0x2562098c11b0072 0x25f449489650112 0x1184044c0a7007a 0x3b242bb82d31826)) (q (w 0x4c435186fb0072 0x115460942618042 0x29e4485429788ee 0xb2c10c8c7e8597) (w 0x20bc418876d161e 0x25c14b42199742 0x98433f80210072 0x49204bc5770d86)))) (q (q (q (w 0x646e2800919ee 0x1acc1564125802a 0x1b0c124426192be 0x22676480888493) (w 0x1acc15681c5077d 0x24a448a89650432 0x94053897d11ba 0x15bc40b803d0112)) (q (w 0x924012c5d31d92 0x4f430d86190bea 0x46c01c802110e6 0x2e247464089812e) (w 0x25e49489590da2 0x4435989b30125 0xe5c21286f30c4e 0x95415883610372))) (q (q (w 0x9437d83f91682 0x186c2bb85f50ba6 0x1b0c0108873027a 0x46c01c8ec9007a) (w 0x16b2008c0890262 0x34dc16f81bd0e4a 0x108444b8ac50d66 0x1a8c19386fb0182)) (q (w 0x22445780110d52 0xf4764811b0262 0x4601085770072 0x18c41ea8e5f1215) (w 0xe66a4891e804b 0x19aa044ce6b1315 0xe9c20f40a79a26 0x4c49440c18d0a)))))) (q (q (q (q (q (w 0x118a009ce310182 0x247c485893b0c62 0x4e0538d130026 0x30615b832b09dd) (w 0x2564491890f126a 0x70c0538013187e 0x24d2009cd1311c6 0x363c3188025146e)) (q (w 0x22401c868511c6 0x440108e350026 0x20c45878cee804b 0x2240128961139e) (w 0x8471a80130072 0xf9a009c01111c6 0x238c498891d1dc2 0x29e29c8612804b))) (q (q (w 0x312456e411b8d0a 0x344c47180250236 0x2b7208dc3691c6a 0x46c4c5897d1bda) (w 0x8471a8d1311c6 0x46e00984130022 0x2e841ed86851241 0x34e46848ab71d62)) (q (w 0x344c47180210236 0x944c5411b8022 0x9463686da804b 0x344c47180210eb2) (w 0x4408d80130826 0x31246648d7a8027 0x198434289311252 0x344c47180210026)))) (q (q (q (w 0x4e0088e350236 0x250448d8ded0181 0x4c4c5892f12fa 0x4468988e30042) (w 0x1a145a340138236 0x30649880259316 0x317a08dc0110042 0x238c41b41319d92)) (q (w 0x10ea0dcc011007a 0x36bc1d88149165a 0x1df20e1c34907d6 0x70c74d88071402) (w 0x37b452885dd0d8e 0x6e4691897d1236 0x8430d88730c32 0xf408d80130022))) (q (q (w 0x1d646af8df48373 0x1b1c0e1421996ee 0x864342811e8387 0x3b5208fcbed01f2) (w 0x86432e86851892 0x2fdc52842199c6a 0x70c10c897d1bda 0x46c010861b1c6a)) (q (w 0x186443980110026 0x45461f8b748387 0x20ec41f89a3161e 0x2ee4274807d1c2a) (w 0x2ddc36382cd1a9e 0x2fb408f80f91c6a 0x238c01085770dfe 0x4400981b90236))))) (q (q (q (q (w 0x4044be40118386 0x2a1c04940139316 0x3e640b8dab107a 0x3e4498881f1689) (w 0xc64010858711c6 0x13ec395835f1dde 0x139c03e81d10b5a 0x442f7857709d2)) (q (w 0x45629c826081f3 0x23d408dc539157d 0x20cc3bc87e11362 0x127c08a89cf105e) (w 0x6ec4ec83c703ce 0x49412c864310be 0x2a546b341158d0a 0x35bc0828d430626))) (q (q (w 0x1de4543823903ce 0x27d4041882f0566 0x4541de8d370dba 0x205c023867d0d0a) (w 0x248c75a88f2822b 0x452092c91f023f 0x1e7a08ac1250d66 0x241424285db01ce)) (q (w 0x3e408a897d1282 0x1cac40b832706be 0x13ec28184ff1dde 0x1f40e885ad08c2) (w 0x15dc27484e70632 0x17bc010861b10e6 0x3ad447b40f98022 0x49616a8b1a822b)))) (q (q (q (w 0x1a1449881011251 0x6e629c8c5f1742 0xd7c40280130042 0x14e406741bb8022) (w 0x1f740e1c5550aba 0x24c11cca870433 0x14e40b841bb8376 0x1f6c54389a31ab2)) (q (w 0x296401081c30fba 0x3e60dd80f90aee 0x3e44fc81b90025 0x442f780210376) (w 0x10d2008c0110632 0x1b2410540f99a46 0x5c6764803d0262 0x3b240b886b30415))) (q (q (w 0x154474841718022 0x6e636180870106 0x27ca0ddc171130d 0xcec2da424990e6) (w 0x23fc515895884c3 0x5407e42ad922a 0x3de00a80f681fb 0x4da00ac015026d)) (q (w 0x26c03e4017802e 0x2be057807c8137 0x1f209bc2d100f9 0x13a403e40a5814a) (w 0x2a6054807c8563 0x1f2063c0c700f9 0x4d403e40c98192 0x4ce099807c826b))))))))) (q (q (q (q (q (q (q (q (w 0x4da03ec0cd00f9 0x139c15840cd859e 0xac62738c50826f 0x1df2165c63d155d) (w 0xb244c642d18d22 0xc26164868a860b 0x39ba0e5c5d50395 0x1a0c67343b1826a)) (q (w 0x51e34c8146877f 0x30621e1c6b51db5 0x6464843e7857a 0x102e31e8d5687f3) (w 0x1c4a20ac68f1781 0x2c046f1441d807a 0x10863428e4a883f 0x314a212c1791d45))) (q (q (w 0x1a1c29a4435866a 0x11562b18b7e8883 0x10f223bc6931571 0xca44cf443d8daa) (w 0xb7e34282de89d3 0xab214bc137052d 0x1b5447342ad9c6a 0x14d634c8e1089df)) (q (w 0x262a213c03d084d 0x1a0c50c454190d2 0x16d605c8c988a93 0x80c2ddc1370cfd) (w 0x28043b745bf8b7e 0x33822ffcaf71052 0x18ac3f186510cba 0x1b144c489870c27)))) (q (q (q (w 0x188e4a786c71302 0x25ec322c39f0b99 0x188c2e9870d0bce 0x345c339851708fa) (w 0x1dbc41e8ab3150e 0x1b1c4c086c51312 0x179c3224665929e 0x19164bd86730ba6)) (q (w 0x19cc7308d11146d 0x240a335c9870cee 0x3a7448c866b152a 0x20f4543862b0bce) (w 0x260436289890ede 0x199449f894f0d8e 0x34b2311c6230ba6 0xc9c41d89fb1346))) (q (q (w 0x79c31384771342 0x19cc35685cd0b92 0xf6c15e83690cee 0x2a5c03046658c46) (w 0x199423e86d51a2e 0x1996311893f07b6 0x20414d88d10649 0x346422c8af50bfa)) (q (w 0x210c26e8ac90696 0x1994535839f0c8a 0x176c2f3897b1232 0x19dc33a86731d3a) (w 0x25ea040c6d50ba6 0x179c48c429b8bb6 0x240c293892c873f 0x210c193834b067e))))) (q (q (q (q (w 0x138c45a433f92d2 0x1ab4517833f127e 0x1cbc1eb8ee48697 0xaf615e870b0e0e) (w 0x32821ebcc63130d 0x1f428944e380fe 0x2574271839e8a4f 0xf5c69685390786)) (q (w 0xda433985db12f6 0x3a744c385d30c46 0x39841d082bc87af 0x240c095812d0946) (w 0x1ab454a852f0a5a 0x22cc47286770ce6 0x24fc2b8857310f6 0x188c1cf833f0696))) (q (q (w 0x20bc5438e9d0ba6 0x1b24414879713de 0xf5c01e86ad145e 0x26244c386c31302) (w 0x15ac3fe42bd8102 0x20a415e897b0c52 0xf5c01e8a2f0d92 0x21ec45988e50d5a)) (q (w 0x261c36189810c46 0x8c2040c0811312 0x2eec36442bd90e6 0xd2e3598950867f) (w 0x2e1a1d0cc8d139d 0x14e402289471a6a 0x20cc3f087b912a2 0x25444e7882f129e)))) (q (q (q (w 0x1aa21ebc9210696 0x2ba465b456b8a46 0x268c18a89508ae3 0x32da2b9ca950f86) (w 0x15e403e45fd95c2 0x3bd46a2856d0c47 0x19960c68cda8c8b 0x1554335c53912a1)) (q (w 0x121440a8a870fba 0xa8c08346839296 0xa8e276803d09ee 0x285c3ea8c1f19d9) (w 0x13de19d80430aea 0x29e2343c58b11ed 0x6ac0ef468b9cf2 0x1ad6313877c83bf))) (q (q (w 0x3b0a35bcba30a2d 0x17242e5847d03ce 0x189c315894d0afa 0x1c9c24046d18d06) (w 0x268c3f082850a3e 0x20ec4208779150e 0xcb43688b25107a 0x233c44e8921115e)) (q (w 0x350c34888f710ca 0x148c0a042859266 0x1b465de807c8903 0x14436ec17b01ed) (w 0x4dc2df86e5863a 0xd0c162850d0cea 0x74c4de46eb951a 0x16fc17a8d2116da)))))) (q (q (q (q (q (w 0xb1433a81370a02 0x19fc2bf807c83a7 0x2332386c2c51d2e 0xb1418e805102f6) (w 0xcec55140518686 0x117c25d854c8e2f 0x19cc51480510b8a 0x2a340e985110e1a)) (q (w 0x1a0c1a18a4f0dd6 0x1b9610186e48e4b 0x74c288872500fa 0xb145468a4f0dd6) (w 0x2f1a375c6830686 0xbd41cb89510696 0xd0c162866b0a0e 0xd0c16286e48e4b))) (q (q (w 0x13ac1fb89528dcb 0x25244a68a77128a 0x122c22f8b9d095e 0x2afa3b2c6831c72) (w 0x254c4a28a6314b6 0xc6c3b2840907ea 0x7fc486866b078e 0x197457644098d06)) (q (w 0x1f6c54389a30a36 0x3744a885550fba 0x19cc02884091436 0x354386807d0d5a) (w 0x1c9437281370a26 0x1a0c33588f70dd6 0x14540e985108813 0x148c5f680d3151a)))) (q (q (q (w 0x74e1a186830812 0x2b4c07984370331 0x32cc02481211472 0x34d42918bed01a6) (w 0x2512079c343058a 0xc0c1dc87df157e 0x39e40f08c2d08ea 0x6661398461121a)) (q (w 0x2f343db842d06f1 0x1b940cc85ed16b6 0x19ac17a8d2104e6 0x11c47b81d3058a) (w 0x666341834301e6 0x23dc6168a550aa9 0x243407984610cd6 0x6642848b851cf2))) (q (q (w 0xcfa0ccc68303a6 0x254434081d398be 0x1552139c9490cd6 0x15b4475847d1d16) (w 0x19ac13985e90aea 0x664499820f0d06 0x254408a89448813 0x66449984090df6)) (q (w 0x2bac4a2411591ee 0x102633586831482 0x2c9423e857d1469 0x28044a88b490fae) (w 0x15543ee87d9150e 0x17b45bc840912a6 0x24cc3358115121a 0x45634188f70332))))) (q (q (q (q (w 0x24cc67885731291 0x23dc08a86830332 0x23dc3358aea822b 0xd544a281991266) (w 0x34d41e64115822a 0x4563418199022a 0x2c544188b0f0d15 0x19ac4a289510696)) (q (w 0x34d448681151242 0x2dcc39641998d06 0xeac3f58a011856 0x18e441788290752) (w 0x266419f82df0c6e 0xd2c4a48d1b114e 0x254c0718e7912a2 0x22740cc809506c2))) (q (q (w 0x148c3358865119e 0x2484499832b115e 0x1a0c69a890d022a 0x25141548b2e8333) (w 0xcfe73c890d0cd6 0xcfc04a81d312a1 0xd3c07189490d12 0x1a0c69a85230332)) (q (w 0x66608a89210cd6 0x253437d83f700c9 0x1a0c4ca856504e6 0x25241a589510cd6) (w 0x1c820e9c115114e 0xb8c05b8cdf08d2 0x1fac3b685910b1e 0xb7c41783a90756)))) (q (q (q (w 0x2194467889d0d92 0x2544342834b0cd6 0x23dc08a89210672 0x74c45785e30332) (w 0x252408a890d114e 0x8f40ff828483a7 0x17b45208953008e 0x45434181d306be)) (q (w 0x74e1a589510332 0x19ac139cb1d0aa9 0xcfe499819911ee 0x304c59f84610939) (w 0x29fc2aa82030fba 0x243473c833f0086 0x66447b81150cd6 0x1a0c0e985e90aea))) (q (q (w 0x189c5008b24867f 0xa142aa8c790fb2 0x17a419f8a4112a6 0x1a0c4a8834b03a6) (w 0x74e0cc81150cd6 0x2512142c9c71529 0x66447b81d319da 0x664343433f8ec2)) (q (w 0xcfc3f281d3128a 0xcfe08a88a7121a 0x251434183d71291 0x4560e98115067e) (w 0x31e41a680471a29 0x19ac575893303fe 0x74c4a2819911ee 0x1a0c08a85750bd2))))))) (q (q (q (q (q (q (w 0x2afc27b87de867f 0x251447b866b0753 0x1a0c08a85e903a6 0x4560cc833f121a) (w 0x25420ccc54913ed 0x135c5cf41d380c6 0x1941fb8b38867f 0x4540e9894687af)) (q (w 0x2ac0ba8016822b 0x74c0ba801483a7 0x6cc13382dc82eb 0xc740ba838b0522) (w 0xa2419e83eb1446 0x2d2a0e9c3af058e 0xfd400d4267858a 0x2a7c296440987e6))) (q (q (w 0x16461a08cb08ae7 0x14e41ae85f705ad 0x17de56c82d085af 0x32b4561466b951e) (w 0x96426a8da90036 0x1b1c00581370cda 0x2e2be82cd14b2 0x347a26ac5ed14d5)) (q (w 0x1a0e08a86d50d22 0x247a343c4511825 0x1a2e6f788f30666 0x30ca375c6991969) (w 0x223c11580a9178a 0x48c484422b8cfe 0x35da091c91f11e6 0x38f46c746358c6a)))) (q (q (q (w 0x1de4188830f07aa 0xc3e6898dad107a 0x5d2188c1570715 0x14f418547258296) (w 0x25dc4bf8eaf0ac6 0x245a396c8e31316 0x19944794765888a 0xe523b7c91f1246)) (q (w 0x287449a477d8d8a 0x15ec31147b59216 0x19ec7768b008c47 0x201e5f281c28fab) (w 0x70a223c2c5088d 0x11f424d83030fbe 0x243c02180ff1812 0x105455a8ae2902b))) (q (q (w 0xbdc3ea82fa882b 0xbd42398b008fab 0x1f540ee886f0a22 0x20de6358878903f) (w 0x24023ccc799094d 0x2f7a42fc91718fa 0x37b44be48658bd2 0x6c638681b090cf)) (q (w 0x17a4386cc71168d 0x21be2cd897f10d3 0x222e4be86291305 0x188c2ccc5990a21) (w 0x229e3628b08913b 0x1a0445acc631741 0x2346445896f117b 0x25c4340884d1741))))) (q (q (q (q (w 0x213644588d10c52 0x245c04a8b8d1201 0x259a468c59b0c52 0x18a446888e78b8e) (w 0x317c20e48d18bde 0x1f240e0857291ef 0x15543ee87db150e 0x1b3c32e83a50746)) (q (w 0x25447f8c5f15ee 0x18bc08a85391732 0x21d446e88ad0426 0x1af4468897f12f2) (w 0x21344458d530c4e 0x166e2cd897e8ae7 0x148c1ad8ebb19b9 0x20c4587876490eb))) (q (q (w 0x21d447348d1962a 0x98448088d11256 0x18a448b895b0a72 0x23fa130c0490d7a) (w 0x26d404b8b9910ea 0x24544ac85390552 0x17bc024857304c2 0x174c35e888b109a)) (q (w 0x148c51c8cdc812f 0x39c420e426186b6 0x2cc22b9c04904c2 0x23f418a884d9712) (w 0x15ce1548573136a 0x255c43acc5f0629 0x39ca2b9c5390ae6 0x3a84220896b04c2)))) (q (q (q (w 0x12435e857312ea 0x1f8455f88f08ae7 0xc54488883304c2 0x243c29c85650056) (w 0x1af42b9891b1226 0x17b42e9802b8092 0x2bda2b9c0970bd2 0x2934497417f82fe)) (q (w 0xaa40bf88dd92ea 0x15945f7417f9a36 0x5fc4ab895f1246 0x239e29c895e82ff) (w 0x5fc473853911b9 0x5fc45a891a82ff 0x1af42b9817f9a36 0x25c2f485ed0ba6))) (q (q (w 0x256c73883148ae7 0x15cc4c18971122e 0x25c2f485ed0ba6 0x21be315886e8ae7) (w 0x1bdc0be88cd083d 0x22d61fb8a250dca 0x14e446ecc5f15ed 0x3b8c06e8a24921b)) (q (w 0x15543ee8a870a36 0x243432e8a7d0a72 0x22d2490c5e901fe 0x23da45ac3550df6) (w 0x14e445e88fd012a 0x17a435e8921125b 0x21be2b9886f012e 0x22d4490ca951281)))))) (q (q (q (q (q (w 0x1fac543854b125e 0x254482891b12ea 0x1d461728750916b 0x22dc43f8933990e) (w 0x254482891b11d2 0x251645a87dd1016 0x18b4317844112d6 0x25d4750891b1b22)) (q (w 0x17b42e9862710de 0x11062b980970bd2 0x29e34086bd014d 0x25c22b9c5390ecd) (w 0x11044c180a7814e 0x25c204bc0970bd2 0x381a220c96f0c52 0x2c3c598486f8b8e))) (q (q (w 0x247a4a4c7df128f 0x1baa4a6c8f3197a 0x32ea375c32d056e 0x245c49e832b056e) (w 0x18a44ac49539256 0x37842c9496992b6 0x24f22c9ca451412 0x29943e7498d94ca)) (q (w 0x18ac04b820f0d4a 0x1f3e36a84130dfe 0x260c10a89470f25 0x85631587cf122e) (w 0x8546238df91319 0x1b5404b84130dfe 0x11ac73242158c56 0x16041cc8c3d00fa)))) (q (q (q (w 0x17245d38c090cf6 0x189c42f849b08fa 0x8bc10a8c3b06aa 0x18ac04b8d530daa) (w 0x1f3e2f38c868f27 0x1e4c18187df186d 0x18ac4c185e70086 0x1e4e10786d5045e)) (q (w 0x245c2168b1d1279 0x11c42283550f26 0x85461d8d53012e 0x30dc31586d5045e) (w 0x260a10ac62b1306 0x1f6a117c62b186e 0x311c342822f03d6 0x18ac4c186bd042a))) (q (q (w 0x36240cc41eb8daa 0x13b431589830d7a 0x1a8c1b086fe842b 0x854732856b0a46) (w 0x7ae36a809703d6 0x1e5210ac39d0b11 0x49c059422f86aa 0x6a458a439d81ba)) (q (w 0x23da0d4c92b12b6 0x1af443e835b0ad6 0x2c52315c539012e 0x1af4315879398c6) (w 0x2b52315c9690a72 0xe5c09386c50802 0x1b3c297894b10fa 0x268c3e483c3139e))))) (q (q (q (q (w 0x2bac2ac893b0fb6 0x1af431588ff031a 0x25a40f5859b0a72 0xb1c67987648c57) (w 0x1af4367839716c6 0x1af44b489cf10fa 0x11043ef8b0f0a72 0x18a43ed89a3062a)) (q (w 0x454529887c8883 0x268c2208213045e 0x14e404b86270fb6 0x20ba220c1eb0b36) (w 0x21f449e8a53191e 0x84c11789f9022a 0x166c29c80970c4e 0x2afc4b4476583d6))) (q (q (w 0x240429c84410eca 0x110455f47658c52 0x166c10989690a72 0x21ba220c62703d6) (w 0x1104480835b0ad6 0x2342220c629012e 0x2404437856b06c6 0x25a4220887d0352)) (q (w 0x25c31386bd0426 0x18a40f5859b0a72 0xd8c1a78dcc8353 0x1d94437856b012a) (w 0x18a404b81eb0b36 0x318c35f41a98352 0x8bc3138213022a 0x166c29c80970c56)))) (q (q (q (w 0x6a644581a903d6 0x126c220c36f1545 0x256c55f89008b37 0x18bc31689448c53) (w 0x18ae31389831316 0x14e405385651329 0x6a40f586bd0c56 0x25d2053c1c90f4e)) (q (w 0x29c4b88d1b121a 0x8bc49340a785b2 0x346c29a462b92ee 0x27e408a8c15123e) (w 0x189c35e8213045e 0x15fc03e83988d7f 0x37621ccc67b0b02 0xad4162894316f6))) (q (q (w 0x1e8c3d0821d1352 0x172c23e81e70936 0xd544c583990b92 0x18ac35f89851262) (w 0x25c3138043014e 0x29e3d381a903d6 0x1a2448d869905ad 0x27e435f88af1216)) (q (w 0x24744898213045e 0x189c35e80a7122e 0x2412053c1eb012e 0x1af40538907125a) (w 0xd842b540a783d6 0x1f7c4058932843b 0x10c24d8303167e 0x2474317862d0bce)))))))) (q (q (q (q (q (q (w 0x22ec44188ed120e 0x11f40f58795130a 0x189c10e80a71812 0x126a2bfc0970352) (w 0x10c07381050f52 0x250c5bd8c470bce 0x2532315c907123a 0x1bdc1e38d4b053e)) (q (w 0x6f43b58d1909b6 0x268c4d48761044a 0x126c3d187a10f56 0x79c23e85e70086) (w 0xa7e31385750b96 0xa7c4858bb11211 0x15d42e581e708fa 0x454604821d0c4e))) (q (q (w 0x1bec3138213115e 0xa7e1aa8349064e 0x18b62d681ab1825 0x241434c868505ad) (w 0xa7c4a98c3911e6 0x84c457821d0d7a 0x1bec26d86f7078e 0x30241aa862d1a32)) (q (w 0x15d41a486270b96 0xc9c1a483550c56 0x172c23e81e70afe 0x189c05385751812) (w 0x25c0d4821d03d6 0xa7e0f58024814f 0x1c3416bc5751941 0x290414f893100fe)))) (q (q (q (w 0x6a40f58097014e 0x1bec7138794814f 0x3adc0cc898a853f 0x1af4053829f12da) (w 0x31a4053c1eb012e 0x2dec28b429f83d6 0x2a1c6048c7908fa 0x155425b87dd12ee)) (q (w 0x189c4b6829f1d6e 0xde214fc1eb0352 0x1edc33d831d04da 0xf4c26a81ff069a) (w 0xde666d894284db 0x11c483818d04da 0x6a404b86271a6a 0xa7c0f580a712c2))) (q (q (w 0x18b462d851687a7 0x15d46048a7f08fa 0x9846238a4d12ee 0x250c5bd8665120e) (w 0x26140d480970c4e 0x12414f80a712c2 0x7ac1e9891d0bce 0x18ae1a7856a8aff)) (q (w 0x166e23e81e70b35 0x25dc2ba8c0914fe 0x25c3138c47149a 0x24742f389850352) (w 0x1bfc6fc466583d6 0x241c021833b0cca 0xf4c48e857f0c56 0x7ac04b8961053e))))) (q (q (q (q (w 0x166c2e541eb814e 0x277a14fc5e70b92 0x42c6168abf016a 0x6343a480530fc2) (w 0x14e19d80430bce 0x19e402988111661 0x189c021833b053e 0x246a085c1a9012e)) (q (w 0x11f428b865d0e26 0x6c40bf429f8b92 0x19cc33c8575104a 0x1f6c54389a3053e) (w 0x42c48b855d0fba 0x11c13686bd031a 0x189c04b81a90c56 0x2054015817e8217))) (q (q (w 0x256c0d486270d7a 0x23e4053890f0bce 0x25240e1402b814e 0x9b4015810b11e2) (w 0x6a40f5862b008e 0xae0538627012e 0x244448d8c5f077d 0x260a085cec91d72)) (q (w 0x1af408589670332 0x4443f6410b9d92 0x7fc13685250cf6 0x257a088ccf909aa) (w 0xf4085895b11ba 0xac088810b9d92 0x189c04b81a9014e 0x44659d8b088057)))) (q (q (q (w 0x5fe41987e10385 0x2a1c28b8ecb1dc5 0xe4457b87dd0cba 0xac0bf85390386) (w 0x5fe31381a9014e 0x7ae48280cf19b5 0xac0bf829f9282 0x2c740e1417f814e)) (q (w 0xac0bf893511f2 0x30244ab417f814e 0x268c28b871508fa 0x1a643ee87db150e) (w 0x257c47389350aaa 0x31c059439192b6 0x6dc49386790cf6 0x173c60485c9174e))) (q (q (w 0x14bc06e847d024e 0x146c28b89cf062a 0x1f6c54389a30f92 0x1af429c85550fba) (w 0x1f6c32e8bda836f 0x5fc29c8555036e 0x29c01580970722 0x2c020dbc6270352)) (q (w 0x30245058e6108a2 0x42c25b89750aea 0x189c1ad856b12d6 0x246c69a8ec88217) (w 0x2c3c3ee8b310aaa 0x25aa1e9c7c7150e 0x25d46c984b71a6a 0x145a25bc9410d32)))))) (q (q (q (w 0x302423e857f87a6 0x250434c810b096e 0x5fc1c881b71306 0x25c0d4802b0d7a) (w 0x2322015c0a70c4e 0x1b1404380830aa2 0x26141df898a8217 0x6a6029881082ff)) (q (w 0x139c09b82031591 0xa3c74a41b78cf2 0x266a147c26d0f6e 0x3312070c0e501c2) (w 0x3960bf896d1a6a 0x25b429180e31989 0x118c498439182fe 0xe441b0835b12c2))) (q (w 0x262c072891d0bce 0x25da072c6bd0056 0x262c0728391862a 0xe461c8898a81cb) (w 0x262c49886851741 0x1bfc03f82d6877f 0x17bc1ac86a5198a 0x96f))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,153941828894725),(1,15089787958356128956422),(2,56221692196621356771491956),(3,14794586003383372529668),(4,136903023509662),(5,8707921675711229157559),(6,7121298996997744017558),(7,69827176546326),(8,9187546031027096690901),(9,17047535740),(10,89620802142363),(11,107212988186779),(13,13825851550),(14,1040437629345521833),(15,23220150301),(16,9187546031027096690869),(17,2048711556803578913924463196241926),(18,17046683701),(19,15906611389),(20,619041354937053067384743846050),(21,16712024175),(22,10403119255),(23,1657383493657174057),(28,9371810780640545595444),(29,873798943896707223),(30,1736821),(31,1044962122311295142),(34,186923755470933),(35,1245321),(36,1376393),(40,9187356851252155957400),(41,15828265797416508530713),(43,1126029113553281187),(44,14610163604140780027908),(45,11806479192865622122537),(46,8389558364),(47,6678523088336269287572),(48,25636626494),(49,1024085),(50,1153061708111863998),(54,13691617436),(58,2555776748051376639547262783062022),(59,1720444885033033783),(60,1121523316177100871),(61,1148520721666203814),(62,959373385405841557),(63,8744797139563191902377),(64,16846356585),(68,1144019870683201599),(69,819753550150434983),(73,188031924879512),(74,1148554808472903833),(75,136904903041135),(76,1712334),(77,13020446739),(80,15643064168782196015123),(81,534854480019694073211199348885),(82,106663500800149),(83,136904902713455),(84,116011497177237),(85,106663500800151),(86,1126024163871621271),(87,116011497177239),(88,954869236425367636),(89,63475763668198435427893396),(92,864791195288797241),(93,1544791851490902024),(94,114859316620719919984779289),(96,17047126142),(97,10182981046451145187346),(98,112712828297396),(99,873797844385079445),(100,959373384130699413),(101,2809981),(102,13020618931),(103,105563317829665),(107,126458065027156),(108,116558635663509),(109,1121523864859648153),(111,23690330160),(112,1582191371073917380032056185110532),(113,1121523316177961144),(114,14020669547229513719934),(117,1396151622304178207),(118,193134968324319696343904960528),(119,873787398823288983),(120,71032841393951917171163305),(121,9187518997331550052505),(122,64328813052007),(123,89620802109591),(124,210023768440956),(125,100066162573463),(126,100066498166935),(128,1040487),(130,93696104703966975753502742),(133,140203236221103),(134,574473397238305076012289163428),(135,468430992672342038),(136,619039842968031716973062062261),(137,108203214782563847118823462),(138,16711630906),(139,115758705980227952251953193),(141,193522435629081),(143,7084360455808667279412),(145,450664582160551690917338578994),(146,1058471820607897787),(152,3121364),(153,873801142919995547),(154,873801142920011931),(155,14295916706),(156,69520023853916902279889046),(157,3122244537090770395632755332429130779737522180),(160,878300893853974677),(161,11806208973589243666463),(162,131403519197352),(163,22951682079),(176,93696104703966975552135199),(177,1148555359906414767),(180,14094852773213834756127),(181,15495544262687186960406),(182,114855037250882571191926876),(184,1121526615115612389),(186,10470252695),(191,1711507512082022485),(199,1126029113553248419),(203,88521290514584),(204,68727664771157),(205,105563922088088),(206,105563922071704),(208,1117021365884862616),(212,13614656508571362336793),(215,1126024165750775971),(216,5071218964876360482788340613423272),(218,1724935836451282969),(219,1044962121438879927),(220,140203504623791),(221,1067482319739986044),(223,1126025815018397859),(224,188024407449625),(225,23623893144),(227,616563055272628431878146506900),(229,13134604254669602988077),(230,313097664459816564970450915824247752810549),(231,64328342888489),(233,1053948428227633333),(236,1067482319874220235),(239,810742502202335397),(240,1026915284316102818),(241,616563963442741677045356707976),(242,1067478468093345957),(244,83021651722350),(245,105563317829687),(246,210015244632126),(248,2089281327771555914135819929124868),(250,869299193969549462),(251,75564985015906321535680671),(253,1121499123834806441),(254,631424986570280011743347818668),(256,1148518522038804630),(259,819750800968704162),(260,1035923583082487970),(261,15436054620),(262,574473698252265855907775398024),(264,64079857656643871671869592),(265,1148554810150625467),(266,4686004455216343588889),(267,57181517684774),(268,28187295896),(269,202317521821733),(270,1121523864859844761),(271,93696437024585678647124006),(276,9408708772937415934118),(277,41542999817281231223749158733197099160),(278,1067478467288015010),(279,1148554809747972277),(280,71335183677961896317067420),(281,66497856770734982150938772),(282,576945347238037414245242708116),(283,927847638929727662),(284,23019913368),(286,4706091025261230374050379364352136),(291,856686849345624487141763497988),(292,8671001154970526761116),(293,180877582188566),(294,9224227823599924568218),(295,9224435015573008916643),(297,1148554808674230455),(298,1148554809949536449),(301,75566534713559592830648482),(304,9187437920993250844808),(306,1121500773102297254),(307,7600927854263769931926),(308,1053946229137195179),(310,616566079210716134616211988616),(312,616564265785084217325641867400),(313,6174466073),(319,14020088513050674896941),(320,57181517660198),(322,50477006652743982556323862),(323,1720444884832141359),(324,869297544702107805),(326,77378373745326615359168672),(327,616564265784917579741516865672),(329,591805464076872770557117251720),(330,1044962122311000235),(331,70126147164363777451032738),(332,76775423666717570975252678),(333,16644882537),(335,105565331325052),(337,25692182676220218966179848),(339,8670825501939333505178),(341,1148547113099509926),(342,89468997018539962955251748),(343,14966964375),(344,1031445275444158659),(345,105564995961004),(348,3947895998188773302313),(349,1121523315305283753),(350,71032952223058239023390876),(352,35738087776281),(357,1148547663124029642),(360,25636626542),(362,13020651699),(363,8707908164913420738729),(366,869297544769216676),(367,309521885453314471244692078628),(368,1585393522872991809),(370,2883613),(371,2892123),(385,3481929),(386,1121495824360300692),(388,8449626698791972552867),(389,37783433336941040001318980),(391,42207654295803906257949869929511927830),(392,7010605014608973611157),(393,767579045015889507946433273894),(394,25502392421),(395,6752323574330410852500),(396,1121522215592206489),(408,1040457420286271559),(415,14966939839),(418,9408897951063156179119),(421,12483256378),(430,68727664967754),(434,5030565002197725974164590453653668),(437,1153058409308528856),(438,229256563482677),(439,2695465),(440,1612349146718330978),(441,75564985024913520991813802),(444,1144014369366212633),(453,855787295844155546),(456,208924256796798),(460,69823878820476672145793192),(462,63475763668198435024232471),(463,16644374633),(464,37783433336941037786406953),(468,70126220964785442510938137),(470,1541621604640814286542195166150660),(472,75566497675943613354492063),(476,112163139592373),(477,1058449279075770522),(478,105565801365684),(479,208924256403582),(481,1711436584052072507),(485,819750801170038951),(486,9187437915495692828825),(488,115465034174906452214276214),(489,12655587957875829342273),(491,77380661420842974015078583),(492,75264081852675110420553876),(494,23623073809),(495,2535603285633552143932917880659988),(498,1582186424452580546205703156662278),(499,11437553315291949621273),(500,61662338072320388378099860),(508,1121522215525097635),(516,113262651236535),(517,77078245430942384246014138),(519,5152351067382543137367164389277866),(520,571989591960395801),(522,69825901404198),(523,75264118597542821405933727),(524,3547457),(526,208921437380730),(527,68915929883496310778380439),(528,37783433282878050377572372),(529,9408681751889541669027),(530,9408965506157010739355),(531,231462634422292),(534,5213153742139295070122232398553224),(538,37783433282878050847334441),(542,1720503715952058486),(544,99437985878835346062753800),(546,202317052256297),(547,1121499673590669460),(549,22012559367),(554,4058747622507420246057),(561,37783433363964284818071593),(563,1076486766054400162),(566,11953940565911115702338),(571,314473646274547786197221392422),(572,125358017388738),(573,1126026914664243363),(576,75263639117312591165358229),(577,9187523500381287293080),(579,2089263990565602016948735816286212),(580,188573224058888),(582,13826056386),(583,15436669122),(584,15436726471),(586,180326886924356),(596,589327771199949475862355165379),(601,1053969871657541835),(603,628948804223351858235755012222),(606,75566645434563580237725866),(617,1827025),(618,9187550532427431993513),(625,574474002144125908773735145641),(626,1712332),(628,314471831225602389870454898724),(629,8523702313),(631,14094177263506634489966),(633,50583239565337),(635,128456928663761963410858009),(659,66498779337643691785756834),(666,4501528025421935206425),(671,572025879937949751),(672,17046667367),(673,8412580091006807113828),(674,75566571647587285131018405),(675,9224444022774008684714),(676,229256563998805),(677,1603340297994412073),(679,2080991),(681,1126025815018348707),(685,4686022498755334078496),(691,13134604255219358916644),(693,1121523864859771033),(694,1044961019980849315),(695,126456722849856),(696,6912966688),(697,8523849844),(703,75264155355891640566333505),(708,1720444884563271739),(709,23622852633),(710,102266125508775),(712,7859159752747676745881),(713,69289741696796574334368746888361582660),(714,25703718944),(715,70428378623756191166537896),(716,70428378623773785366085780),(718,1031441426213814467),(723,1058471820607840437),(730,864791195288797308),(733,1126024165952209058),(735,75566460949101296263512231),(739,843861),(748,2535556246632068606639091914768390),(761,9150657044278133719206),(763,24764211310),(766,2891879),(767,572025879938293852),(769,3440732),(776,1071986469458493610),(777,69827377848424),(782,15906717924),(783,1148521271623344298),(785,1031449123533267093),(788,12987561775767646715996),(789,1121523864859762841),(790,70126147164355531113824423),(794,14462747309973788819462),(797,210015244607591),(800,1058470171340398773),(802,70126147105802139089674409),(805,131407344877727),(806,89464237186550213114118180),(807,139654017630367),(821,572017632795435049),(822,1062978718233223331),(824,12655015938598263078962),(833,9187505471689059532927),(835,574473397570414029930474307746),(837,819754098428944425),(838,14757953769649577033780),(853,1144028117692047542),(856,7969952822024561991833),(858,210022760964214),(859,12618644930687500304502),(861,17047175291),(862,1917051),(872,75566534655011149279830165),(873,195720251220053),(878,105014300442775),(879,1148531167496429742),(882,9187518980838741270680),(885,36876517584258142478704665),(886,5050909321196418182810300444950690),(896,125355802558629),(897,108205945224981113943679040),(898,1071983718196240547),(899,14499438098204019703812),(900,1541621601013594069809542570573828),(901,14647012050793696116740),(902,17047519358),(903,105565801291950),(904,22952271894),(905,208915598884980),(907,89464347867006408832786440),(908,23690281008),(909,1153058409375244457),(910,27716927510),(911,1026915284316119205),(912,14315015698961427202052),(913,9187518984687434784937),(914,10403111061),(915,1711436586065240109),(916,69219341984065531151794349),(917,1121522215793655977),(918,76775276074740130717171797),(919,14610172612439680614406),(920,13826089157),(921,15532708014096953131058),(922,15533194443543337681048),(923,828762948898160661),(924,28253872150),(925,7139717689070960115410335992692740),(926,3252501),(927,22952271951),(930,15532410729236439154696),(933,3547417),(935,3514715),(936,871533363407688825707742412804),(937,93701122785877303921459262),(938,1148524020402397338),(939,1153058409375244441),(940,9371756729744275439675),(941,3449129),(942,10330415394599735599124),(944,3547433),(945,1896123751997972505),(947,69827377922140),(948,93090424309049696622772249),(949,1044962122512498852),(950,3449141),(951,864791196094103604),(953,569483248557709473859642834972),(954,2393462999139871937875617673019400),(956,3449143),(957,1153061708313223358),(958,9408695264337355686042),(959,3547447),(960,8523333654),(961,3416379),(962,69786640224335381848774259066278035460),(963,9224444022773002051779),(964,1153058408301502617),(965,1040457420152053829),(966,75264155698213595792187544),(969,563017029805154357),(970,1148554809747972280),(971,3383643),(972,11990861072357764194370),(973,22952198211),(974,3285317),(975,531481935332540438),(978,3121495),(979,15302197353),(982,193137990638882247014594314246),(983,3219787),(984,4501537042519412146226),(986,13577668429445518442550),(988,3449173),(990,130870573657116822674391062),(991,4612235513111626817577),(992,27716411417),(994,70126220964840976305021097),(996,3416411),(998,15385134061507276718130),(999,24696430633),(1002,8449568153646822359188),(1003,14094366416893698367606),(1008,3514721),(1009,68727262265448),(1011,414377899324776473),(1012,60480321003605),(1013,3449189),(1016,60479314075689),(1017,876647),(1018,1121502422638174372),(1019,3481959),(1020,7382818914),(1022,8376907545459164319644072468856836),(1023,3416427),(1025,3481963),(1026,9408960999806121476265),(1027,7084234328626996518937),(1030,125356406562981),(1031,1711437685778292789),(1035,15436529783),(1036,619041959399944847107890184359),(1037,75566645434564681091686597),(1038,819750800968704165),(1039,69218973125759544478572692),(1040,614082642312588481869745782932),(1041,65289853518029062678151320),(1043,636371306339701190894801985672),(1045,1148547113099608242),(1046,1144040764491366424),(1051,619028055092636659757889028245),(1052,131405465313438),(1057,9261310487121687404713),(1058,1153058409375342773),(1059,98967523492005),(1060,9224367436838580076701),(1061,96722478149251443165265980),(1062,25569009705),(1063,1148531167630712956),(1064,75566645434563579096678556),(1065,9224444022773874507949),(1067,616565474637103347060052426914),(1068,1153058409308528793),(1069,4624914331826504083257258937614487),(1073,69822948237337),(1074,1121526065091354820),(1075,139653412782191),(1076,1144051210188021886),(1077,1076482920313839767),(1080,5071218964572726958226647071015062),(1081,130307900350620),(1082,8389435484),(1083,1121525515335098537),(1084,619028055092636659757889044629),(1088,302077016844076556262427672617),(1090,8154433775211216740500),(1091,180326685646918),(1092,562985691509088281),(1095,68915560935102388437794964),(1097,837769594772881471),(1099,69520319015335080343437364),(1101,9187311813598091051032),(1102,70428378623773785366085813),(1103,7010591510958326505635),(1105,75566645434564681091612874),(1107,1148542163887808693),(1109,463901001746030617),(1112,3137661),(1114,573077880088135337257616181754142829543531),(1116,11363640238757300838436),(1118,1024101),(1120,4686036008454704562231),(1122,69827176398910),(1126,107212988154007),(1130,68614510215940685220487349),(1132,13691871431),(1133,860289794953273506),(1135,1126029113687449763),(1137,2080891),(1139,12885663808),(1141,70126220951332925597876386),(1143,70126220825230486764150952),(1168,188028703178777),(1209,23624401022),(1223,8449581680390569484436),(1224,1040457421293019305),(1225,9224444023324234260675),(1227,14462598659850004201478),(1233,3416445),(1234,60480119300121),(1235,495453140528414790),(1239,14499483139698522718212),(1242,468424943143878681),(1243,76774611784754908965339189),(1244,1126029114962755762),(1245,1067454278904684692),(1246,995401083450245292),(1247,3481957),(1248,75566018042581648525205658),(1249,93092785762508758556491812),(1250,31133455732202860324511785),(1252,1126025815018365091),(1253,2941225),(1254,2231322579063310815410740550508580),(1256,995401083450245285),(1257,13355992209000575574090),(1258,9408879935012157595801),(1259,13355992209000575574058),(1260,1071985917487964323),(1261,112162871140533),(1262,8560320698774942400676),(1264,9224430507026854420650),(1265,13134604255219493412900),(1266,959366237036699797),(1267,6198678034646481461301),(1268,9371981916322646179892),(1269,8117540287063797440665),(1270,12629004730224578821920678820347691012),(1271,3383611),(1272,1153058409174016169),(1273,1062978718837366954),(1275,3407964),(1276,1148554809747972279),(1278,97020798308884142606401578),(1279,210015244697707),(1280,3383679),(1281,6863008542921312927809),(1282,1121523865061073065),(1283,9224218816401206755482),(1285,1040457421158785193),(1286,1067477920552427668),(1287,60480119693410),(1288,22952271942),(1289,75264192600692998406480008),(1290,1153058409308233897),(1291,3481897),(1293,1121500773102297238),(1294,202317522018345),(1295,767580859659285791367617773606),(1296,9445854489055468355777),(1297,869297544769233046),(1298,1148524020133961878),(1299,1540295948444819481),(1300,972894631594852509),(1304,72242025625634307268993187),(1305,1724948484660822076),(1307,572025879938318391),(1309,9372022455321329320094),(1310,17248551039),(1311,619040145863654989422258593979),(1312,1148554809680863401),(1313,13355688054),(1314,3416421),(1315,210023767572542),(1316,3416373),(1317,1153058408301600949),(1318,481940689828356137),(1319,1153058408301519029),(1324,1058470171340398775),(1326,1148548761762881719),(1327,9445881521098727342287),(1328,8744675526429528965284),(1329,210015244730430),(1330,69823350890521),(1331,1148521271623344282),(1332,1121499673590669476),(1333,8781695141208057634985),(1334,869295345343127705),(1335,69827176153120),(1336,108203214755541699464314918),(1338,886434589775233926849236893766),(1339,55529699614745),(1340,202317119365161),(1341,3383639),(1342,125356406186101),(1343,70126220964859117508559014),(1344,4686036005155767115874),(1345,8389451808),(1346,196271349350507),(1347,3449175),(1348,7121285486749557342374),(1349,9408879925118163730598),(1350,1121523865061089461),(1351,1657385142991724585),(1352,2892117),(1353,1121496924677128255),(1354,22951682073),(1355,25703661638),(1357,63475322562768668357368282440853799018),(1358,1153061708312854715),(1359,2170403532500891916573695763595268),(1361,89464347867014655371427848),(1362,7859263338287885222045),(1363,4501528025422673436727),(1365,869298094457921700),(1368,9445881521098727104687),(1369,3449191),(1373,108202919607636519910039593),(1374,8707894651363544965283),(1376,619042261631404247767808622746),(1377,1040435979809480854),(1378,69520319015335079537770549),(1379,208915598884924),(1381,13355969691002438377517),(1382,9187519006129589256344),(1383,1715941285204770926),(1384,38388006990271438771683388),(1385,65289853400927223680278664),(1387,33249297426094275942604841),(1389,25703596136),(1391,20771662180299868196784403212772540486),(1392,2892119),(1394,77380439803184168507408544),(1395,76775976857343657914859646),(1397,50581897404441),(1399,1878069772278267964),(1400,619045284056678809521241235619),(1401,8781708641010212880551),(1403,1711436585663029340),(1404,107599010113662765448470569),(1405,14228807843),(1406,4316853399310570020889),(1407,8523825231),(1408,13020602547),(1409,8523849831),(1410,9445881521099196866719),(1411,4353683833214512447513),(1412,1126024165750956213),(1413,180326887120964),(1414,28253675588),(1415,3481969),(1416,210015244214327),(1417,572017632997081191),(1418,14020088513049064382517),(1419,9187550532427633672358),(1420,68312168067070583887151299),(1421,1058471820607840434),(1423,9224435015574619766895),(1424,1616862093402620014),(1425,28522168424),(1426,210015244755054),(1427,3375196),(1428,25570558078),(1429,3022940),(1432,24696594473),(1433,9224435015574619504751),(1434,1126024165750923445),(1435,9224412494276874133685),(1437,8523418196279832281269),(1438,2535603293492750608089669339357206),(1439,3449161),(1441,76775977055519084754739326),(1444,188021186420761),(1446,8670992131822984339510),(1447,9150575969589102051476),(1448,127558852329635),(1450,972894631594918084),(1451,14351918195407746891782),(1453,1153058409308135593),(1455,93696104744501571624558630),(1456,93698835407627663031894119),(1458,9224444022774277382349),(1459,1062975419295498403),(1460,1711436586065240093),(1461,24696938599),(1462,9482495752530923241638),(1463,1076488965346123938),(1464,139653412798549),(1466,69827377873000),(1467,17047535735),(1469,17047142519),(1470,14832730285),(1472,107214598815895),(1473,3137883),(1474,1121523315305259177),(1478,6912548889),(1479,819738699427684393),(1480,24092983400),(1483,1058450378654703779),(1485,9408961000904961990831),(1488,25502392436),(1489,1071984270166999111),(1490,9224227824150619938979),(1491,1071984270166769859),(1492,1031425481885638804),(1493,4686036009554618966108),(1496,315282214042779673),(1497,1044962122310148135),(1499,1589839396126556220),(1500,1126029113754673330),(1503,97318457376933),(1505,1144019870952112191),(1508,5152351081587569096297995543396522),(1509,1657453321169076248),(1510,1040435979809628329),(1511,8338932739496235008195),(1512,71939757146614470708412578),(1513,1076489519061254295),(1514,7859182271295569412253),(1515,927847638929694901),(1516,12544812859015041876053),(1518,2883669),(1521,1541621599501957116888347532460036),(1523,9224241334949502181530),(1524,572020930927640626),(1526,1153058408100192409),(1528,1153058408100274329),(1529,1153058409375260825),(1530,139652204781652),(1531,572021481489104999),(1532,111229661771603285281407078),(1533,2809948),(1534,7919599686),(1535,579425458704573303732327759932),(1536,2883601),(1537,202316918038569),(1538,1144051210120593592),(1540,1121527164602982598),(1541,8117526774614708134039),(1542,9187325324955051434132),(1543,11806208975238712434729),(1544,60480321028199),(1550,959367338091905177),(1552,572024230805037148),(1553,136355146358895),(1554,2883661),(1555,10330469446041131466760),(1557,13134550210372348321833),(1558,1477237856945905689),(1559,1058471819668201636),(1562,7139635984424568453294281191522308),(1563,2883709),(1568,2883796),(1569,12101748727673526992937),(1570,14499595759925105573892),(1572,1035926878865449012),(1573,9371783759041976795260),(1574,2474746160557424380961121165000745),(1575,3514493),(1578,23623344205),(1580,13134617766018240913449),(1582,1153058409375260841),(1583,3121244),(1584,28253798470),(1586,8117526774614708166811),(1587,139650862604352),(1589,98966449619093),(1591,38388006990243397802205209),(1593,180326886924296),(1595,1657394488840413225),(1596,1071983720276615337),(1597,12101532525202183102489),(1600,1148547113099706558),(1602,140203773485214),(1603,202317119201321),(1604,22952198151),(1605,23958765672),(1609,1022418282630906004),(1611,103915728519336),(1613,7121289989799294681236),(1615,27717001295),(1617,792352354387397244354023620664),(1618,1585372632152244316),(1621,9224227823600260194458),(1622,9224214307853038772375),(1623,3837386691973973590038),(1624,7859159753297432559769),(1627,2801767),(1631,125359560949957),(1633,1121523314969731241),(1634,139653682086014),(1635,843868),(1636,13245334269154263154750),(1638,16040845470),(1639,121508921090199),(1640,65289078637662383513960584),(1641,1035953271506722880),(1642,302093037177419970027303878681),(1644,1153058408100077721),(1649,23622557721),(1650,15705358460),(1652,1126026914529951907),(1654,1333101226581327897),(1656,1153058409308528824),(1657,9187509976388265722025),(1658,7859182273494592667801),(1659,1148531167496462499),(1660,1121523315305275561),(1661,918840439138066596),(1663,108203214782565496453390374),(1664,1612417324895600692),(1665,128658296963124),(1666,76775276074725840690413686),(1668,69520097636390697002066044),(1669,77379480572492335946334367),(1670,563000535318700057),(1671,136351522463861),(1672,16644472949),(1673,139653413257335),(1677,15302295669),(1678,68915892985504563731906708),(1680,828762948898160788),(1681,139653412782199),(1682,1612417324895699008),(1683,7527140876319328600212),(1684,14228742341),(1685,8781650092016168157382),(1687,918837140468826260),(1688,16644866165),(1690,1121523315103834265),(1693,8486524692189158899862),(1694,9445881521098123108527),(1696,196828286730364),(1699,995395035397914781),(1702,8707921672961711890605),(1703,1126024165750956215),(1704,9187347846801680384148),(1706,810740300225749029),(1708,22953115772),(1709,1144019870683431036),(1710,1144040764491612214),(1713,9224435015574619766959),(1714,93698614028683279422447740),(1716,106663500767381),(1717,188031925125204),(1724,927842140230459543),(1726,579425458261576690648008687686),(1727,196819964190821),(1728,1148554808674230453),(1729,8523251547150365376687),(1731,531481937547132950),(1733,959372836052836505),(1734,1058450378587398298),(1735,8486367065098930667583),(1737,564555670680510410432195772523),(1738,8338770589565932830883),(1739,14094366441079263150198),(1740,9224421501476128989362),(1741,9224227823600461521044),(1742,1720501510016548926),(1744,616563055457095872614973587604),(1746,9150575969590041936053),(1755,1071985916682657955),(1757,9224218816401005469850),(1759,1144040764491858004),(1761,71032730672951778725888163),(1763,71335072983970160691232939),(1770,6288126402590722386705281780105275),(1772,93696104699460626541756441),(1773,37782990615078320954892329),(1774,5071218966085360156933259036893352),(1779,8449491592453157134484),(1780,130307430523052),(1781,1144039657127600228),(1784,495453140528185392),(1785,111229587984633591405330484),(1788,1153058409375260853),(1789,75264118804708954893263000),(1790,67103537305263849730162838),(1791,5213210693125566087811246516027574),(1793,14966907074),(1794,130307833176236),(1801,9187541524128665608361),(1802,115461086585174478713471094),(1803,631420149132809441467375648930),(1804,619040748813742612264443461786),(1805,8449527622899644932249),(1806,9187509997278986649769),(1808,108207494967656087592648759),(1810,15906717853),(1812,14094456511972164558948),(1813,633883637795502613714926026904),(1814,1067458677488124060),(1817,1153058409173934249),(1818,15436415081),(1821,75264118804708954893262984),(1825,15906668701),(1826,1144040764491595828),(1827,1153061707239137467),(1828,1121522215793533081),(1830,1044961022799544493),(1832,8486529178192841777176),(1833,38388006990271438771683390),(1836,1067478468093321378),(1837,75564874330933331311657111),(1838,1067481767433707700),(1840,70126147164347284642406553),(1844,1044962122311393487),(1849,864783497633431653),(1853,75264192600716638376313001),(1854,8560329705973794488478),(1855,188023401013273),(1856,569510453225987959791118975026),(1857,60480119693360),(1858,2809888),(1860,37783433332437440373948484),(1862,1657451117984661569),(1865,7010587004609114628248),(1866,574474000778877679640929181832),(1867,1126026914529992867),(1868,1126026914530025635),(1877,9445881521098123075767),(1880,14020363265617588887606),(1881,8449599696438547734707),(1882,68723839262745),(1883,139652204839005),(1884,6174548009),(1886,9187437921543006863517),(1888,909835989534924979),(1891,1153058409308160169),(1892,1736797),(1893,1121527164602982471),(1894,1031436477001932956),(1895,1031445824998514844),(1896,231454110310425),(1899,42208059943998700112592529993692856474),(1902,125352647761989),(1903,572025876515315737),(1904,17046683741),(1907,1540356427087642679),(1908,57126431012800783123857500),(1909,14832672924),(1911,1121522215793647785),(1913,616564265785084220624243851426),(1915,103669890568996971142897717)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1954235 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x75c70281370a4d 0x1dac4328e4d0b3a 0x12ce66285750966 0x25b425985e91989) (w 0x126c23e849d08c2 0xac328880b167e 0x12dc48e85e70086 0x3944838391077e)) (q (w 0x1caa072c17f12da 0x2ca4072417f86b2 0xffc1fe801a81cb 0x17dc32c4391871a) (w 0xff60628390877f 0x183c30a84d90961 0xb644f38d0887ff 0x96442883ba8967))) (q (q (w 0x5212dc2c704b6 0x1b9411544b782ee 0xff2115c343058a 0x4dc12c83ff13e6) (w 0x1b1c52c82cd1772 0x149e064850e87fb 0x4222cdc627162d 0x26d2084c18d0676)) (q (w 0x173e15485e71d6e 0x331a2fbc0d3103d 0x18ac434897f1dc2 0x19963168a7e8cb3) (w 0x262c75b88e30331 0x196632c819992da 0x30235fcb7112d9 0x30632c8199079a)))) (q (q (q (w 0x1c2a32cc4730249 0x11a402c82e3016e 0x1f3c05e866f0ad2 0x1dc42b3858f1856) (w 0xce43f788331022 0x316202cc1c90d12 0x25da05ec82f0fd6 0x2a0c4bf41c994ee)) (q (w 0x241c0e4891c88d3 0xaf20e4c9610182 0x3942e785679686 0x72423485750bd2) (w 0x24744b0818d1316 0x9449880c1120e 0x11a65c6897e8393 0x38c07285670a49))) (q (q (w 0x241c23485750bd2 0x3040e4870d06aa 0x3060128931123a 0x72636382d50cfd) (w 0xf44b38bf51755 0x159e066867e88d3 0x15a6681868519c9 0x173e00c858507fd)) (q (w 0xc7a344c0c90a21 0x19fa37bcd831af2 0x19e42cc47159602 0x1cae34a89588b33) (w 0x1d2623984fb0acd 0x2d22243c48714e1 0x25ca3b2c48514f6 0x241c4a187650fb2))))) (q (q (q (q (w 0x3a1465b476592fe 0x25840c6897f0ee3 0x1ea60cc8523120e 0x1c34322c5ef0c89) (w 0x3041af80251262 0x148c3b287a90332 0x138c38647658332 0x3942be80251262)) (q (w 0x3043b285ed0332 0x11c74a8378804b 0x944b0818d0bda 0x21dc0cc8523120e) (w 0x1d963b280c101ca 0x3043b2834d06f1 0x241c0128961031a 0x3baa012c1990a46))) (q (q (w 0x32c44f585110d62 0x1cb20ccc36301a6 0x2e14502817f0ba6 0x25b401280c11262) (w 0x3adc35f8cf9136e 0xaea1bcc0c1004a 0x3041bc8363004a 0x161c38643798d7e)) (q (w 0xc0c3ef89728d63 0x16a423085db1616 0x25dc2f780110aee 0x394060897f0d62) (w 0x2b9c15d40e586f2 0xde40728d3519f2 0x326a012c0c1004a 0x1a1c47740c1858a)))) (q (q (q (w 0xde63ed8c3681cb 0x1c6460045498a92 0x1f8a343c5e70122 0x2a32358c02b0bce) (w 0x8a235fc343021a 0xb345444229858a 0xfe33c803e8e1b 0x23943438a411185)) (q (w 0x1f841ee471991da 0x24431386571022 0x2bac13688ca8123 0x17b469a88bf008e) (w 0x234c47286871186 0x268c20e426d8e32 0x9b4047855f0fb6 0x23a429c86b30122))) (q (q (w 0x9b60478a6e8123 0x1ccc50885611745 0x156c3ee8627150e 0x17b4047853d17ba) (w 0x1abc34388c311ca 0x23a434280910d22 0x1f721eec8d7056e 0x3004073832d0e8a)) (q (w 0x23c1ee8d35117e 0x1a1c46188e5011a 0xdb439188ce811b 0x300413687db078e) (w 0x232c04888e90d5e 0x239434388c3011a 0x116c05482f4811b 0x190416383af1b6e)))))) (q (q (q (q (q (w 0xf6c2be88cf0b92 0x1b5c46588e10c4e 0xf1c5008bcd13fe 0x300437f826d0fb2) (w 0x23446383590e36 0x17b447486af0d22 0x1b5434388c311ca 0x17f4600408d8122)) (q (w 0x12c027808d0ee6 0x1bc038804d00e6 0x183c035858c8097 0x19fc5e881d911b2) (w 0x18f42e585c90d86 0x11f45fe404d8afa 0x23d434c8a42809f 0x15f426a85c9120a))) (q (q (w 0x3ad4037c5ed0c7a 0x1c4473827280e3 0x2e82038c06f1482 0x2a1c4d185170cba) (w 0x6342ac87dd0fb6 0x11f403889350a72 0x29042be84d50b92 0x1c603785ed0c7a)) (q (w 0x3b2408a81371611 0x2ec457582c1125e 0x1bc038895f1282 0x79c2e4847d0d86) (w 0x290426a85cb03f2 0x1be2f6857d0c7a 0x34d4764803d00b9 0x11444ee407180de)))) (q (q (q (w 0x1a642bf40738b5a 0x1c4046c95f1282 0x15f426a85c908fa 0x1bc2f6863d1482) (w 0x203472c860e80df 0x1de41b68d6480e3 0x45436b883d1076 0x2141c8840e811f)) (q (w 0x289c49c40918106 0x30dc45b426d91fa 0x1a542908a870fba 0x2a8a139c033006e) (w 0x188c28842c19396 0x22443c5849686db 0x22b401880370bce 0x14c3af43dd84e6))) (q (q (w 0x1794220849880a7 0x11ac01a8031006e 0x17b4241440f914a 0x2fc44a840f1122) (w 0xc4019846b0546 0x3fc4528273115a 0x6f43348768881f 0x292453d876b1912)) (q (w 0xa8c3a1874108c2 0xc401980bf020e 0x42220ec273115a 0x9c444884f70e8e) (w 0x22a42f4841d112a 0xc40198413081e 0x11c4528273115a 0x1e3444a440f81fe))))) (q (q (q (q (w 0x9cc45685e9083a 0x226220ec0ff114a 0x32245a486670b26 0x12643d187a114f6) (w 0x22541aa84418bc2 0x22a423582a3017e 0xdc20788a1083a 0x229401e80310066)) (q (w 0xc401b8440817f 0x11ac05f8327007a 0x7fc11e42a3914a 0x228444888990bda) (w 0x225419b8339065a 0x9cc45688a90546 0x2fc19380ff008e 0x3fc05f8327159a))) (q (q (w 0x188205fc273115a 0x26ec03986ff03fa 0xb1c08c8d29098e 0x282c16b81db0cee) (w 0x1d5c2ba8e6104e2 0x1ce1ad80e30bd2 0x1eac0de87610445 0x179c44c844b0d7e)) (q (w 0x1cc44882a9065e 0x17a401a80310826 0x9cc45680bf111a 0x22dc471854883fb) (w 0x22b42f488a50f2a 0xdbc225422384e6 0xaa4151c5e7044e 0x228403981fd1122)))) (q (q (q (w 0xd4018835b0446 0x9cc45680bf111a 0xaa419a82a283fb 0x2f72151c0350062) (w 0x2ff216bc3030fbe 0x275476488990d32 0x22b401b80bf111a 0xa8c44886ff04e6)) (q (w 0x104c42c81fd112a 0x9cc45680bf111a 0x22841b0822283fb 0x2fe05f888d03fa) (w 0x22a401b82d7110d 0x309a05fc8a5017e 0x225444688a1066e 0x22441ee83191482))) (q (q (w 0x112c2f085e71152 0x1f1c3e583030e96 0xc401980370a32 0xc605f8273115a) (w 0x22a444886b518f1 0x22b422585e10bce 0x20f43e3830304e6 0x1a44019851f150e)) (q (w 0x226401b80311176 0xd601b80351762 0x112c2f083dd1151 0x1f1c1818035112a) (w 0x1a4401980370a3e 0x112a01ac0311176 0x34d444885e70496 0xcc01b8035111a))))))) (q (q (q (q (q (q (w 0x1a4405f8273115a 0xc645980311176 0xa9a019c6c10695 0x135c25e4035875e) (w 0x5e466640378c2e 0xc8436e831c817f 0x19b425d85ce83fb 0xebc0fb42238d8e)) (q (w 0x39fc6bf88fc8497 0x9ce41e8ab3150e 0x20b2151ca6511e5 0x7c2153ccd314ca) (w 0x12c12341f18096 0x12c39042478062 0xcbe02589ae85af 0xe018804b0005))) (q (q (w 0xcde025803116ad 0xd2e018804b0e5d 0xdbe018804b132d 0x1e121eec0310e15) (w 0x1c1a207c04b0062 0xc4003441d8062 0x110601887ac800f 0x1cea225c0311889)) (q (w 0x1762235c0310096 0x8a241c0310096 0x1ff2011c0310096 0x1d224bc0310096) (w 0xeb203ac04b0062 0x12c38443ad8096 0x3b602580ec8a33 0x147e025803113d9)))) (q (q (q (w 0xf9209dc04b0275 0x2a7a1f2c0310096 0x162290c04b0062 0x18d202cc0310096) (w 0x1d4229ec0310096 0x3822a4c0310096 0x2f8a070c0310096 0x12c243455f8096)) (q (w 0x2c8453a40318062 0x238c4be8867090a 0x2acc24285bc8097 0x121e0f786d7107a) (w 0x3a089ccc90225 0x24522bfc8ff01ce 0x22ac48941018202 0x31322c9c2b719aa))) (q (q (w 0x23f447884850ac6 0x1ef22c9c2b70b26 0x2d2465787cb0cde 0x12140f780e70666) (w 0xb5e19b82d68b7b 0x23ec19bc5df0b79 0xf1c08945bd9222 0x113c003874c8227)) (q (w 0xb8c1d580c2800f 0x1cf41ee81a51172 0x180c180834b0eda 0x1a1415b8a63050e) (w 0x309461a40c381d2 0x268c3f08b6904fe 0x51c061883b1082 0x1ec43cd873f0a36))))) (q (q (q (q (w 0x2fec15b86850a72 0x13b429188550a72 0x9fe53289568187 0x44a0ccc1990799) (w 0x1a3c190831f03ce 0x26430e84ca8227 0xc060158c228133 0x224a1a5c4b508d9)) (q (w 0x18521d5c2c7058a 0x133c4d343dd8b0a 0x16ba227c66109a2 0x11b62bb86c30a8a) (w 0xf433c8abd026d 0x4dc0eb85ac8bb3 0x1b7a2efc03d0cf2 0x3b3467d4407880e))) (q (q (w 0x282c28487d48bcb 0x17f60ed8b8506b2 0x17f4301c5e71235 0x7e45a84635807a) (w 0x340f4898a83f3 0x1374149840913f2 0x13540ff89910c4e 0x11c2ba865f069a)) (q (w 0x166a149c03d0632 0x20f408286d703ce 0x4163e58a870efe 0x197432f898b152a) (w 0x1026073832d0aea 0x25042048a41053d 0xf418c89050526 0x180c149c987125e)))) (q (q (q (w 0x166e4c385d30c6a 0x166e2cd85e112e9 0x166e2cd85db12f9 0x242a301c5e71211) (w 0x179c48788f11d6a 0x2a341ad83550c6b 0x1aa42cd86850c06 0x299448546578ba6)) (q (w 0x37e42f3890f11e2 0x1a142e986030dfe 0x166c36a803d0a46 0x3ad449d46678cae) (w 0x1b8435b466f91fe 0x1b943ee85bb150e 0x18d40e18df9058a 0x180c2e9803d0cba))) (q (q (w 0x9471a85750d0a 0x195c291859b0cce 0x19dc30b4635807a 0x19040338bd50b1a) (w 0x189c01585cb057a 0xd542b681370aea 0x10a40604657807a 0x1674779807d03ea)) (q (w 0x145c28d847d01ba 0x1974592883d150e 0xd542b68845007a 0x30632b822f004a) (w 0x127c31a8e350c06 0x180e2cd86850ba6 0x27c42fe88271c75 0x7a231ac319008e)))))) (q (q (q (q (q (w 0x31e43e2800d0c4e 0x2014012865f03fe 0x32c54a400d86be 0x34343c91f0ccf) (w 0x18d447985db1252 0xf418c86850ba6 0x145c19889288d5f 0x247c3ee8a87196e)) (q (w 0x63432e8aeb0ab2 0xcc601e831911e6 0x1ad634289230a72 0x1abe301859b0d5e) (w 0x17f41ac86451bf5 0xf430183190d5e 0x1abe2428afc8c07 0x19fa14dc6030535))) (q (q (w 0x1ade6878b010aea 0x1ada36ec1f9026d 0x1b74301859b0102 0xf414d8a0b08e6) (w 0x166c3018d0f0ba6 0xa6e6a3854c8103 0x2063018081073d 0x34c1ab81db0fa9)) (q (w 0x146c1ce852e86af 0x1f743ed8a870f92 0xa3a1cec65d0cbe 0xd0c2ed896f085a) (w 0x174c31580471bf2 0x346c3d38681007a 0x2bac4ab428f9a62 0x23f2301c539073f)))) (q (q (q (w 0x1e9c1ac856b0cce 0x34c468d828f1272 0xf42cd86810102 0x37c2ae40818ba6) (w 0x6c69e86f481bf 0xa8c48f428f8aa2 0x1de441e80608547 0xe761ce855480c3)) (q (w 0x33d428984750771 0x144a2cdc03d01a6 0xee423a85ad05e2 0x197c46246b7807a) (w 0x11cc09b87148dbf 0xf42d585a903ae 0x75c23a8d268e0f 0x19fc09b85df0a06))) (q (q (w 0xe8c2af4709807a 0x1b3c2ac8c5502be 0x4744d187dd1702 0x65409e87c3150e) (w 0x14a42a6851701fe 0x207c28985330992 0x11f42d682e905da 0x253c2ce84730092)) (q (w 0x19f41638b01058a 0x197c20984e30e12 0x21ec24f803d0cba 0x34c42ba8707130e) (w 0x145c3d283c2827b 0x16b417685130a66 0x253c2ce847308fa 0x197433e82c71602))))) (q (q (q (q (w 0x25742ba849f007a 0x1de43c8805a89c7 0x24fc0f3891916be 0x6dc5a886dd129e) (w 0x15b423a8d2f064e 0x4dc2ef850303ae 0x4f44ae84e30cfe 0x19744c38d310aea)) (q (w 0x91c4eb413d807a 0x4f609e8d10848f 0x24e2151c2a31245 0x189c1df44e39dce) (w 0x23c40f382a90b96 0xc4e1f3831311f2 0x24d447a8a771215 0x11c0f143e79272))) (q (q (w 0x172e59586508abf 0x197432f86d70049 0x1c2e2ba8a7e8e13 0x1c2238cc20f1a36) (w 0xeb238dc6270c7a 0x128432982630662 0x23cc49586cf19c6 0xa4c342853910ba)) (q (w 0x202c3ee80810cbe 0x2c5c38d8627105e 0x346c18c883d0aea 0x4f41b4870b007a) (w 0x91428c42639a36 0x2b2c2fd8653074a 0x24ac1e186cf0942 0xa4c342853910ba)))) (q (q (q (w 0x200404086610cbe 0x1c6c313882f1016 0x20f468d8575162e 0x1a1448443a5822a) (w 0x98c1d283ad9236 0x23ca131c13d0e32 0xf418c86850d0e 0xe9668d81ff0526)) (q (w 0x163430b86270435 0x62429089830c36 0xa842d5875d030a 0x89c0de82db038a) (w 0x1eac3a58761044a 0x127c19c8043185a 0x21fc0f385750102 0x257c1e48c0e8313))) (q (q (w 0x2414315821d1282 0x202c01e892f0312 0x18b423083ad022a 0x4f41318791074a) (w 0x1f7461b8d1b0aea 0x189c4ec802a8313 0x18b451f81370ca2 0x346c01e85750102)) (q (w 0xa4a0e2c49f027a 0x6240e28d1b186e 0x6263ee880b04c6 0xcc448f800d1245) (w 0x1a1429c88f3152a 0xf468d83190526 0x360c48a87027a 0x20e04380831cf9)))))))) (q (q (q (q (q (q (q (w 0x287c4d1853902d9 0x9dc328838d1012 0xa6431086fb0dce 0x189c2ba865d0cbe) (w 0x24ba0b6cd1b1812 0xe343f0808f186e 0x874219842b1082 0x18f401286ff0dae)) (q (w 0x1a8c354832702da 0x6cc5188ce909f6 0x197432f8ef30116 0x189c041847503ce) (w 0x18b4239848d1812 0x5b668d803d0aea 0x71601e81b70acd 0x247a10dc63f0c2d))) (q (q (w 0x1bfc10f821d011e 0xf432e865f004a 0x541c98dff022a 0xac3108e2504ee) (w 0x1a8c35483270436 0x6cc0428e6909f6 0x81c0b68ce90b56 0x20c0e2808b103a)) (q (w 0x79c316847508e6 0x346c2ba8081007a 0x4f40c4800d0ef2 0x15d40068a7f093e) (w 0x37e46ad400d9a36 0xbac4c740838dfe 0x23e01e867f1602 0x11dc49a866b1215)))) (q (q (q (w 0x189c31e80251786 0xbe413b862115e6 0x79c23a85031a5e 0x4dc01f85df0356) (w 0xc9c1aa808f0cfa 0x198c32f86a9151a 0x15d43838081093e 0xf409e800d0bfa)) (q (w 0xf427d85de82db 0x195c54b87088313 0x127c32e86d50dfe 0x13414a8616838b) (w 0x38140e280250c7a 0xba41768cf10a26 0x11cc23e8e4d0b5a 0x154c59b8b0111d6))) (q (q (w 0x5b40c4867f1612 0xf42ba85fd0e0e 0x136006813d093e 0xa7c0b6c6810a85) (w 0x62601e8523045e 0x197428b80cb1895 0xb24475847d0312 0x6c41cc867f1612)) (q (w 0x3409e803d0a46 0x2c7c38441c5809a 0x145c543883d0fae 0x19fc5808ec108fa) (w 0x1f5a10fc0250cba 0x87c2be802b15b6 0x10b401280810cba 0x11c35286ff00fe))))) (q (q (q (q (w 0x127c00681c50a46 0x44203fc13d007a 0xf437f807f075e 0x1fe006813d0d4a) (w 0x14e447e839f1271 0x87e14f81118d02 0x3a52131c03d0a46 0x1fc11782631736)) (q (w 0x11c026800d038a 0x1fe01e813d0a46 0x7161a1835504c5 0x98c5cd8e950361) (w 0xf42918047045e 0x10b468e4295838a 0xebc60642999d2e 0x39c3c088930756))) (q (q (w 0x24e2164c9051282 0xb6e34088fd0cce 0xb241cc8b091895 0xa6416d8025007a) (w 0x1fc28482950dfe 0x1a9401e8523008e 0x4f4006804d038a 0x13f40d582f680ff)) (q (w 0x1fc33e8137007e 0x3409e803d038a 0x180c47e403f809a 0xd541ad821e80ff) (w 0x13401f86a9151a 0xa7a006c13d001a 0x4441aa834306b6 0xd0c1aa800d0bd2)))) (q (q (q (w 0x1b9409b403f86b6 0x104449c404d8362 0x312a088c8fd1226 0x9408a81110d02) (w 0x281c12589e48223 0xebc16e82f50e02 0x1346c08111058e 0xf4026821f007a)) (q (w 0x3ce07983cc827b 0x17a42f6803f027a 0x4da01fc00d007a 0x2cdc1a0813d9752) (w 0x4f42fb41ab81a6 0x13242ec413d81a6 0x6c601e84750a2a 0x1de418481e716bd))) (q (q (w 0x16c44087910482 0xe5c0d889db129e 0x19f409b81d706ca 0x24fc01e865d0cbe) (w 0x23c48c895d0552 0x6ac09e832706a6 0x15d44c3803d01a6 0xfc0068d310bd6)) (q (w 0x11cc2d28820811f 0x143c2888367098a 0x1d0214ac03d103e 0x2d414cc1070f82) (w 0x24fc19980e7052a 0x23c4818043166e 0x3469885eb1232 0x39c3ba4295807e)))))) (q (q (q (q (q (w 0xc240f385bf127e 0x2984036832704d6 0x15d401e86630cba 0x75c2f589190086) (w 0xccc073829884d7 0x189c23e85f28533 0x1ffc53d85fb0a3a 0x197c08387430e82)) (q (w 0x2622083c6610cba 0x97c4ae8a670cd6 0x18bc177833d096e 0x384190832504f6) (w 0x26040cf887b01ba 0xebc1f98268833f 0xcec179831d12ba 0x9040cf8107064e))) (q (q (w 0xa6449f85bf0612 0x1294251826b00d6 0x140c2ec88731302 0x15d404080b501aa) (w 0x342f589190086 0x34c409b81d70cfa 0x1c743a04107807a 0x257402181090cba)) (q (w 0xf1c4fe841a8213 0x90408480dd064a 0x253c15485bf0612 0xc9c4ae8367072e) (w 0xbdc69382f91a5e 0x4dc0eb81070362 0x23c48182950cfa 0x34c42ba85eb1232)))) (q (q (q (w 0x3401e86630cbe 0x3a4c533403f807e 0xf5436f408f8802 0x7c6438520820f) (w 0x2a1c3e48b0f028e 0x1f743ed87df0c5e 0x260429985550b96 0x168c2d285451b4a)) (q (w 0x253c5d487d5026e 0x20424f8d8b06a6 0x42643d803d01a6 0x229c20c805b129d) (w 0x41c2aa89890fca 0x261c01e853309f2 0x1c5202dcd310aea 0x16c069851308e6))) (q (q (w 0x24fc2ba810912ba 0x34c42f589190356 0xfc01e8523001a 0x15541cb8bb680b7) (w 0x4dc0eb853905f2 0x261c698805b0cfa 0xf432f852301a6 0x14a401f405b807e)) (q (w 0x134131410780b6 0x17a42f6805b007e 0x42601e8107001a 0x132c04c84d314bd) (w 0x18f4428409987ba 0x1c0408880990c3a 0xbd417b83b9075e 0x3af427d84f909fa))))) (q (q (q (q (w 0x1341cc867f0b76 0x342c37a4099807a 0xa3c23783fb0772 0x2c042e086471d82) (w 0x1bc42458550833f 0x22c0cf85d1160a 0x17b41cc869b1562 0x44458086a10bd2)) (q (w 0x1340848099058e 0x17a4350869b0bda 0xf401f805b020e 0x346a01fc00d093e) (w 0x3601f800d0bd2 0xf432e804f0b39 0xfc688404f893e 0x167c33f400d801a))) (q (q (w 0xf427f84731602 0x240c1ab8918807f 0x19841e486af138a 0xa6a02dc485007a) (w 0x11d42398b01007e 0x1ac5be403f807a 0x56c5528a288117 0xdb42d74099807a)) (q (w 0x2642a684c90bb2 0x24641ab81db0a52 0x344bd803d039e 0x2cd204cc93f007e) (w 0x41e01e81370c46 0x2cd42bc803b1a75 0x41c28885290682 0xf40ed81d7026e)))) (q (q (q (w 0x26401f8109801a 0x16c4294889c8223 0x153426485d90b5e 0xf460e82c51a8e) (w 0xfe01f80990222 0x118465b84850175 0x76c48c89030086 0x16440a9811c8133)) (q (w 0x124036803b0682 0x11d42398099020e 0x7740ed81d70212 0x344bd8081007a) (w 0x6342b84099858a 0x11d467d895d0177 0x240c4c3853912f6 0xf2083c03d183a))) (q (q (w 0xfc04c81071b4a 0x1fcc4c04109801a 0x176401e80d510e6 0x30740838109169e) (w 0x344bd803d0132 0x7bc48c4099807e 0x1454294828106ae 0x41e01e80810cc2)) (q (w 0x34c06a88730341 0x25ec01e85d9020e 0x3401e8da5127e 0x361a01fc099007e) (w 0x20432e890301ce 0x26449f800d12f6 0x253a083c03f08c2 0x34bc193895d00b6))))))) (q (q (q (q (q (q (w 0x41c06987d51a4e 0xfc23a84731602 0x24fc006897b007a 0x1984140403f8132) (w 0x344bd81ef0102 0x24fc01f81db1232 0x198456b403f8132 0x2663f0858a80b7)) (q (w 0x34c2083c1370a25 0x148201fcd11007e 0x193c20641098286 0x107402a84a68223) (w 0x4b4095836f0f5e 0x133c2268283034e 0x16e42db837506ee 0x20f441d8ab30f06))) (q (q (w 0x198c330865d0cbe 0x17c42b540558102 0x47601e8d1b06b6 0x26f40a1c1550469) (w 0xd6c2b5808b0a9a 0x131465f85bb058e 0x148c09b850f0a22 0xf4069811d060a)) (q (w 0x50c1f4419f9a36 0x1444262819f0772 0x47418281370a1e 0x346c1ad80d30ad6) (w 0x4f208ec03d0a46 0x3b3a09ec52306b6 0x148c1ec851102aa 0x15e442b4143807a)))) (q (q (q (w 0x2d9a0cfc13d0192 0x13240cf857b035e 0x564285854d00d6 0x16ba0a1c03d0286) (w 0x3f4264831d03be 0x5540c9842f0a9a 0x13fc04583d90242 0x19e433e81370a02)) (q (w 0x3924024813d0286 0x56601e85230d4e 0x3f4036889f04f1 0x4dc23a85a10b4a) (w 0x65421784390cfa 0x48428785150326 0x124353856b07b2 0x65601e85231c92))) (q (q (w 0xf42818c2f0ad1 0x24ac5898928833f 0x45412784b30056 0x14342b381bf0b42) (w 0x392432e81d5033e 0x254012813d0ad6 0x56415880c90af6 0x47401e8523093e)) (q (w 0x67e040800d007e 0xf743368d631b8d 0x1b423a856902e2 0x344064857b033e) (w 0x127c0ac82b1027a 0xfc08e803d0a46 0x10dc0ca419f801a 0x4740ac819f07b2))))) (q (q (q (q (w 0xfc29186a7001a 0xc6c1264159807a 0x54c1e280151b2a 0x33420a9c16f077a) (w 0x1ba4270419580ce 0x248a0cfc4070dce 0x68634285391bb6 0x25f424282a91be1)) (q (w 0x173c01581a112be 0x4540cf831d0b1a 0x52437f84e514ce 0x3f40a9819500da) (w 0x4dc23a85a10b4a 0x14540b7848f0cfa 0xf642cc81210a1e 0x12409e83ad093e))) (q (q (w 0x5642b586a71c92 0x47401e85230562 0x3f6040800d007e 0x6fc44b86851589) (w 0x34020a4c57b0ace 0x202c5598d410d0a 0x11b20a9c02b0ca2 0x140c0a981710cda)) (q (w 0x4f424f86ff0292 0x3240ac86a71c92 0x47429182b101fa 0xf4040800d007e) (w 0x526335892281fb 0x4820cacbf712f9 0x50c28083d9199e 0x3924024815901fa)))) (q (q (q (w 0xfc291800d023a 0x7bc14040fd807a 0x19844be89410243 0x24a4090889a8287) (w 0x3fc33081430d0a 0x474724813d075a 0xd3c2918081001a 0x3f601e803f01fa)) (q (w 0x16ea090c39b1101 0x4820a1c2c704b2 0x1dbc0a181150552 0xbf401e865f0d0a) (w 0xb020acc2410826 0x25f40f78abb0086 0x18543138159120a 0x19842bb81710c1a))) (q (q (w 0x2e3c0068081093e 0x56601f80fd05fa 0x220408a81c511a9 0x1f417c888f072e) (w 0x197c33d85830b0a 0x9041548d1b007a 0x280a0d3c20f0e02 0x69c0a181150242)) (q (w 0x3f401e865f0482 0x346c01f820f05fa 0x25f2090c1590552 0x1fa0d3c96f0d02) (w 0x6ae209807f8d02 0x8b417c80270a1d 0x19ec2c1858500fa 0x115431386170cf2)))))) (q (q (q (q (q (w 0x83c01e81ab12ea 0xbf420982631a36 0x13140de829a8357 0x189c2878511139a) (w 0x19e433d858300fa 0x6ac30a83dd0c22 0xaa409081a704c6 0xf433081591a36)) (q (w 0xfc0068081093e 0x48607e82fd0826 0x16a0acc68111f9 0x204090803f0056) (w 0x20443f0811a80b7 0x16c4be88ff151e 0x3404081210056 0x23fa02dc0fd007e))) (q (q (w 0x3f40068081134a 0x376208dc03f0056 0x1fec3bf86630cba 0x7bc33080811576) (w 0x3f40068bcb0056 0x46c55d8ab31016 0x1984040803f0056 0x1f5428485ae8237)) (q (w 0x5c430a81430a8a 0x21141aa85f10aee 0x198c33081231496 0x45c7144121807a) (w 0x45e34086611bd6 0x5c43068627090d 0x1bec01281170aee 0x127c32e865f0242)))) (q (q (q (w 0xbf401f800d0102 0x1a1408d80fd041e 0x45c33388fe822f 0x198474080fd001a) (w 0xbf407e800d0cc6 0x25f202dc05b041e 0x197402d8905066e 0x244a02dc0fd001a)) (q (w 0x47a08bc91b0d02 0x2dac710411b8d0a 0x1bec58787f70242 0x2c0c5a480250f8e) (w 0x23c417e8661090a 0x11c71d891b122a 0xbf407e800d093e 0x48601f82d900b6))) (q (q (w 0x197432f85391841 0x1214065826c8247 0x32e0d3865d0d02 0xf1c0c2812b02d5) (w 0x84c3798003022a 0x12d425386270f66 0x269c54381f30892 0x32bc3cf87f3089e)) (q (w 0x1bec24280e7152a 0xfc04086610cba 0x3f4482800d034e 0x4840d380cb0a82) (w 0xe17e80fd001a 0x1fc00180fd03d5 0x86203fc00301fa 0x38ec47889151da2))))) (q (q (q (q (w 0xbf407e800d008e 0x1fc01f800300b6 0x15dc0b88b1e8007 0x1fdc6a0805b86e2) (w 0x19842428b490f8e 0x346c01f8081093e 0x25f407e89050006 0x16c680407f801a)) (q (w 0x12145a487c70fee 0x1fc342892911e6 0x34040849f0cc2 0xc68d80fd007e) (w 0x25c5c88cfe8007 0x2cd4411405b92e2 0x1fe01e857908e6 0x4e444e80a30b31))) (q (q (w 0x1fc06685671b32 0x1fe01e81370d52 0x126463984490275 0x1f1c3e583030e96) (w 0x24bc021851d195e 0x21fc482897d090a 0x3404086610cba 0x1a1468140a381fa)) (q (w 0x28e00683ad0146 0x197432f8c210049 0xe541488e188197 0x1bec0cf89d1063a) (w 0x146c57787c28243 0x111c1cb865d0cbe 0x35a428985330146 0x15dc066813901ba)))) (q (q (q (w 0xf401f81370ace 0x484065897d001a 0x37e40ad806d0982 0x165c08684471bce) (w 0x127c28985330146 0x159c2bb848f00fe 0xb46b480dd026e 0x3401f80cd0272)) (q (w 0x28a03fc0fd007a 0x35a403f859f1a42 0x159c09c857701ba 0xf40068137019a) (w 0x13745e8856880ff 0x19fc6a78491010e 0x1fc2bc859d166a 0xf40068137093e))) (q (q (w 0x1984140897c80ff 0x5c43a485a8810f 0x3bbc32285690aee 0x3401f807f0bde) (w 0x1374248407f807a 0x5c42b3860d0b3a 0x25f2051c03d0aee 0x54a065c661141e)) (q (w 0x4dc03f83430146 0x34040849f007a 0xac065407f807e 0x24a42428d7c8147) (w 0x286a066c02b0d0a 0x1ec20081b31cb6 0xd0c16783c10dfe 0x9456d8d96821b))))))))) (q (q (q (q (q (q (q (q (w 0x1a9c394810d04a6 0xbcc06a84fd0a06 0x3341a181d71752 0x197432f80a30056) (w 0x15ec07e800d0102 0xfc03f89c9059e 0xd0c5d440a3807a 0x43616781fc819b)) (q (w 0x4460888643080d 0xc94016823301ed 0x4341a483bd0222 0x140c27f806d019a) (w 0x15140d985af08ea 0x93c3068d630c2a 0xb3c05181710cda 0xf403f857b1392))) (q (q (w 0x3f401f800d093e 0x24ec5c688f480ff 0x1a1448f8e3b1216 0x3f4023803f1282) (w 0xfe001807f001a 0x1fe49c86811281 0x331a051c1230049 0xfc00681a70a72)) (q (w 0x4362a081a6819b 0x79c54382290431 0x2040868087196e 0xc03f800d034e) (w 0x33407e803f1a36 0x3636381148007 0x1b8c13281e700b5 0x19740d380a30d86)))) (q (q (q (w 0x1a0468d80030102 0x260c342892a807f 0x241434288f280b7 0x1f7c61b80f8810f) (w 0x30b43d083031402 0x2aec1ed8cc88147 0x12cc48f8c491252 0x198432e865f022a)) (q (w 0x56448240cd875a 0x1fdc41f870881f3 0x20433086311576 0x6a45fc40fd8daa) (w 0xf447f891512b2 0x43600186750102 0x1c0c088c5390785 0x2acc4d18dd516c2))) (q (q (w 0x197440588090ef2 0x2504342891e8243 0x15a436380cc8247 0x15a2066c0030102) (w 0x1abc4be413b8d8e 0xf6c4f48685065a 0xc64043813b022a 0x1b54001803d019a)) (q (w 0x20f452340cd9a36 0x1974044830d0ef2 0x15ac19386d50cc6 0x392453f81e7043a) (w 0x17a400186730a46 0x22668d803d019a 0x1a1401c80610619 0x29fc19381e70112))))) (q (q (q (q (w 0x148c724821d0ad6 0x19cc01e86630cba 0x3342f486d50006 0x199c04340399a36) (w 0x102449740618072 0x346c06686d500c2 0x29a01cc039010e 0x365928b11001a)) (q (w 0x2a1c04985e90181 0x387424f800d107a 0xb6c00186730cee 0x20f454d400d8072) (w 0xc3c4878a8709d6 0x197c0738edf152a 0x1b5401e86630cba 0x1de4189811480c3))) (q (q (w 0x23fc41e86c70bd2 0x3f41ea80771202 0x18447888f909d6 0x20432e8e1d0172) (w 0x18600186770ce6 0x1a04030827f01f1 0xaa006c00d0072 0x2c4436b81150d8e)) (q (w 0x241454a8a87107a 0xc32e865f001a 0x3af46378934801b 0x17a436382bd022a) (w 0x2c0c275893b127a 0x3874485803d0cba 0x1fc09186730cee 0xc00688f51282)))) (q (q (q (w 0xe601c8122801b 0x148c33b86750331 0xc01e803900c3 0x2fdc494400d801a) (w 0x1de0ca80398d0a 0x1dc624868510cd 0xf43158d1b0bd2 0x1de00686d50102)) (q (w 0x3122044c6d510cd 0xe2044c0890d0a 0x2040ca80890102 0x6d438440398112) (w 0xeb404380810daa 0x19cc68d85e91cf6 0x22623080030cee 0x31ec3d08a7b1421))) (q (q (w 0x189c604847d0102 0x29fc31684610112 0xe42f48e7b075a 0x19dc33980871a36) (w 0xe603b800d0006 0x1de1a685ed1085 0x69c02586311501 0x12e36a86610cba)) (q (w 0x1b5400988b10e11 0x12d43cc834a8113 0x2c0c47f40c18892 0xf409e86d50146) (w 0x134401585f50182 0x387400981010112 0xf4276804b0b0e 0xc33b86730102)))))) (q (q (q (q (q (w 0x10ea025c6d50072 0x2f5c00d8bbf02de 0x144245820504ce 0x2aac284807d08be) (w 0x19cc24f803d1aa2 0x1dc1a186770cea 0x1222044c6e50006 0x45c23e851b0086)) (q (w 0x1f435b845f01f2 0xf432e85070a12 0x19d43398081093e 0x9c35b40a38006) (w 0x3740518da10462 0x2f540448429063e 0x2a346fc86e50dfe 0x19d4339803d0c56))) (q (q (w 0xe41a186d50cee 0xc006804b00ee 0x6f408182248147 0x1f7c67d851b0aba) (w 0xc0c37f8a7b0ec2 0x30b435387a10f56 0x117c230850908de 0x1f402881e70b8a)) (q (w 0x1b9407c888f0086 0x20424f803d0cba 0xd0c33b86750ce6 0x17a40018077022e) (w 0x98421b8ad280a3 0x1442918bed0b22 0x1b540018677007a 0x1dc02480390686)))) (q (q (q (w 0x12c0518003001a 0x117c3b1880a801b 0x80c2e28651083e 0x127c2f8811701f2) (w 0xc33a86730102 0x1984087810c8073 0x98401c85e90102 0x2a346c0803d0092)) (q (w 0x9940f386c30056 0x293c371831f01ba 0x19dc1a1800d004a 0xfc06540398006) (w 0xac01c84d50c8a 0xd0c5468a4f0dc2 0x1b0c3398081007a 0xe6001800d004a))) (q (q (w 0x2e1401587f9034d 0x19dc33986611c3a 0x12e0b685b4807f 0x194423e8c611015) (w 0x17a41b586e10b92 0xac33980810cba 0x3604361803f0096 0x1b1401e803900c2)) (q (w 0x146001800d004a 0xe6c0908b6b17fd 0x19840288e81021a 0xa7c01581150cc6) (w 0x18436286c3007e 0x360401e80030072 0x2eca01cc00d004a 0x1cd418685170bd2))))) (q (q (q (q (w 0x14e42078779150e 0x197444488551202 0x148c05c86730cc6 0x4541e4839b007a) (w 0x148c2da804b0d86 0x9400186c5007a 0xac2e5403f801a 0xc361808111ce)) (q (w 0x1ed2025c00d004a 0x15643ef8b0f0056 0xfc47a8539031a 0xe429185b50d86) (w 0x340128003007a 0x14e42e5403f8096 0x17a401580cb0097 0x8bc00186c30102))) (q (q (w 0x2692028c00d004a 0x20402880f90056 0xc00680250d86 0xfc01e80390a46) (w 0xac07a893a80a3 0x204028807f0bd2 0xfc11780030d86 0x12a01fc00d004a)) (q (w 0x9436180518056 0x1860408003001a 0x201c346879d0695 0x20401e84ed1ce6) (w 0xee458c841e8147 0x8a404485e90b8a 0x19cc24f822f144a 0x3401280030cea)))) (q (q (q (w 0x148c01f86e50686 0x1294051803d0072 0xb64030897d1306 0xe401e852301ea) (w 0x3401286c30056 0x246a01fc0810006 0x12c48240618096 0xac0408061007e)) (q (w 0x1b0c01c803d0a46 0xfe00680250006 0x1a0429c80bb12ad 0x1dc2f6818880c3) (w 0x3874015804b0196 0x19cc0408039007e 0x9436286c30cee 0x32a01cc003001a))) (q (q (w 0xfe68d80810526 0xfa03bc35f1009 0x17bc361802b0d6a 0x9401c8d1b00ee) (w 0x42201fc003001a 0x14ec3ff84191596 0x28743f888091026 0x24bc4af83350572)) (q (w 0x20401581a110fe 0x1b0c02d86c5022a 0x9401c803f075a 0x48a02dc003001a) (w 0x1c2c4fc81e7160e 0x197401580cb0bd2 0x346c36180810cc6 0x254043892f0672))))))) (q (q (q (q (q (q (w 0xfc1d6803d00b6 0xc00680250072 0x3401286c300a2 0x1482006c0030102) (w 0x4a409582450486 0x198c32f837706ea 0x262201cc00d10f6 0x344c3808116ea)) (q (w 0x253c24b8b26807f 0x198401f86c50a72 0x344c3800310f6 0x155457081c0807f) (w 0xb9c67140518a42 0x63403a405b803e 0x70454a80390ab2 0x20cc54389ef0fc2))) (q (q (w 0xe8c367882f1052 0x197432f805b00a2 0x14e431784d110f6 0x2624362894f130e) (w 0xc2fa803f0602 0x2c3c3e74039801a 0x197c1d186cf1062 0x1b144a789870a72)) (q (w 0x17d401f83011312 0x240c1ab89190006 0xf46988d110072 0x5942904051801a) (w 0x1e5c28d852f003e 0x21ec32e865f14f6 0x253c4c385390c5e 0xfc18089890d8a)))) (q (q (q (w 0x14400680030bea 0x25741cb8cf4803f 0x7c41483c30d9e 0xf432f80391206) (w 0x261c29c8d110cee 0xc044c486c5129e 0x3400185f5007e 0x20ec4d18110803f)) (q (w 0x26244c3865d0b12 0x260436186c7129e 0xe6001800d003e 0x14cc5d4804f0739) (w 0xe44ae859b06a6 0x34c406986770cea 0xc006803d1a22 0x18442e184668073))) (q (q (w 0xe5c02a403f8b1a 0x189c5e9828d12f6 0x1b6c0cb86110dfa 0xc841e383f511b6) (w 0x16bc0eb803f063a 0x1794035847501e2 0xcf45ea82bd10e6 0x127c01e865d0cbe)) (q (w 0x34c468886770ce6 0x262401c86c7129e 0xc00f89810d86 0x218c49f403f801a) (w 0x253c3618989007e 0x260401c89030d8e 0xe60068003003e 0x1e0c1bb852b0785))))) (q (q (q (q (w 0xe6c2c4883b1346 0x253c01c895d079e 0x1b0c36389871312 0xc006801f1302) (w 0xe331865d0cbe 0x3626b84db0815 0xb5200fc2c706e5 0x322c2a540399d82)) (q (w 0xcfc306403f8bce 0x492027c6c30de6 0x29a41064051815e 0x8fc14582710e1e) (w 0x76c2f783590476 0x11cc16a85ba80ab 0x442d585a903a2 0x16e2bb85ef00de))) (q (q (w 0x9dc23880210c41 0xbec5808e130b5a 0x464039805f1926 0x76c0bf8055008e) (w 0x1562f783f906b2 0x18f458b8e1b1031 0x8430d861903b2 0x861ad85770d86)) (q (w 0x6f409b805319d9 0x14e1a186bf0ada 0x157a02fc32f0a79 0xd3466188431d2e) (w 0x1dec015406b8bda 0x14cc3b340738c4e 0x2dd4313881b0a1a 0x5400b80c680eb)))) (q (q (q (w 0x281c04880d90296 0xb1c17a82f30e02 0x391c05f82128103 0x102a043c6fb0eaa) (w 0x342a8408989ae 0x21c2f8806507f6 0x95437d86c3045e 0x2463628eaa801b)) (q (w 0x286a02ac5fd00a9 0x4542008a670e4a 0x28e1cb839b088e 0x81a057c14d02e9) (w 0x185c57888db14ba 0x2d9446c860d10a6 0x32041a28c09162e 0x15dc36185e90c7a))) (q (q (w 0xa74509829e8173 0x36c02380cf01be 0x13c4249808c8177 0x1f7448287b913aa) (w 0x176c4be855509e6 0x25ac2f3891b00ee 0x1dc05d803d1d92 0x179c2ed891b12fa)) (q (w 0x2fe015892f0ba6 0x36c03b82391ab1 0xac05d40c18bde 0x1dc2f780c100de) (w 0x2c3c05f86508177 0x15401585550fbe 0x2ec764807700de 0x15605d8ec90416)))))) (q (q (q (q (q (w 0x1b0c701899310c9 0xac60480b90042 0xea448287f10c4e 0x257c02a891b1d92) (w 0x16d2010c5e9045e 0x8409e890500a6 0x15448d822f12be 0x309428f40218bd2)) (q (w 0x1f84074822105ca 0x204423f851b0eb6 0x196c04683d31016 0xc9c4a082a90d32) (w 0x2542b5862b12be 0x246c2f3892f10fe 0x1540108a7f03ce 0x257a029c5e90aea))) (q (q (w 0x2a54551894113f2 0x1e843d58a7b0ec2 0x24140218339185a 0x79c316846100a6) (w 0x24bc2f4857514fe 0x15448d85e70042 0x14e37d8a210043 0x14c03bcb8d12f9)) (q (w 0x14e48280551236 0x17a40108ec90751 0x2414029895f00ee 0x3ae2029c0551236) (w 0xac3f440779d92 0x15403789751306 0x1de4b580771236 0x14cc33489c30a29)))) (q (q (q (w 0x174423e85550a2e 0x2a1c3f0864d03ce 0x202c408875b0eda 0x29344c1857d066a) (w 0x18f4361881b14f2 0x346c52689830afa 0x1e9c130892f1aaa 0x148c48d804912ea)) (q (w 0x104c03b8d350042 0x29d40e5805e8043 0x25f443f8975023a 0x211c5998a1c8093) (w 0x1540dd85af1236 0x143449786790092 0x1184020853304c2 0x2c2c24d8555184a))) (q (q (w 0x2c3c18187f70fba 0x1f0c3e38a87148a 0x1dc465b818b030e 0x176c20984850d2a) (w 0x1b0c291802112fa 0x260c0158c108083 0x844be85db0082 0x1262e3896a8083)) (q (w 0x86010897d0082 0x844af80950091 0x84c044884e8083 0x95431e86c300ca) (w 0x1b4c443898308fa 0x2f643dd89bf0606 0x1044be8cf112ea 0xd8401e8ec912d6))))) (q (q (q (q (w 0x844af86fb012a 0x260c037891a8043 0x26fc18186d3185a 0x25ac5ec8edd0f76) (w 0x1784482803d1d92 0x106010805312ea 0x24bc6aa83390449 0x1c5c4af40499236)) (q (w 0xaac0f38049001a 0x285c181849b08fa 0x246c02189750bc2 0xf5c490404980de) (w 0x1f7c65286fb0426 0x18f436180490f8e 0x1560108053120a 0x17e37983f71241))) (q (q (w 0x22d408a8801048d 0x29044ba887f0426 0x325c21f406592fa 0x60c4a0834915ca) (w 0x19244278557152a 0x1bec52080650c8e 0x1f1c3e987df194a 0x104010890500a6)) (q (w 0x15401589830d7a 0x1540158b2312fa 0x8402989750bc2 0x1784591405592fa) (w 0x250439b80a080cb 0x14d412282c301c2 0x8c0438355022a 0x163c49781bd0346)))) (q (q (q (w 0x8e2b2887f0a96 0xfdc1a48e2b15c9 0x14840af81471282 0x195414e82a504fa) (w 0x14ac0118a451012 0x21fc00184a50946 0x14dc29d85e1120a 0x8e03287c70df6)) (q (w 0x1960af8c7305ad 0x195400d82a504fa 0x22d440486470c92 0x274c40087ff167e) (w 0x14ec2f0887f0046 0x290448d80430a6e 0x192011c975120a 0x195400d82a50542))) (q (q (w 0x22d440486470c92 0x275c40087ff167e 0x21fc2fa802b0046 0x14dc29d89750bc2) (w 0x2414520891b0086 0x1243e3805e8047 0x8c4c1863d0d86 0x39ca011c9050df6)) (q (w 0x84029897500de 0x264408404992fa 0x257c024802b0ca2 0x25d42f089050046) (w 0x25f4020802100a6 0x84c024402380aa 0x8c35e80330c7a 0x1cc507402392fa)))))))) (q (q (q (q (w 0xce01986fb07e2 0xcc020c0cf0ee1 0x25d401185630bc2 0x102019c02100a6) (w 0x7c2020c0230042 0xc298812b025a 0x25045858aa708ca 0xfdc3e48303022a)) (q (w 0x1cc3e187c70426 0x32dc10b86270c66 0x178443f8485141e 0x14c4ba80230ac6) (w 0x10437d80330042 0x8e2008db68043 0x4a019c2910795 0x260a020c0210bd2))) (q (q (w 0x111c332404989d6 0x14142838865004e 0x1992029c5750bd2 0x2194289887301aa) (w 0xf4202ac5750bd2 0x19dc3d08a0114f6 0x1542308749093a 0x10c02481b700a6)) (q (w 0x262c34889050a4a 0x17a435485750042 0x3b2024c91b0bce 0x146c0b48c77013a) (w 0x2a1c5878a0109ea 0x1f743ef87d90f72 0xf44b58ec91882 0x179c02480ff0a46)))) (q (q (w 0x2bfc17e86911236 0x238c2f486a91316 0x7a419140498042 0x1f1453581ff0c4e) (w 0x238c4c583490092 0x1262ba85e90042 0x2804508807905a1 0x14e3ee87d9150e)) (q (w 0x2a5419680e70209 0x87431a8905125e 0x262c34880531882 0x15d42f4802111c6) (w 0x2ac0491282 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,153941828894725),(1,958539),(2,56221692196621356771491956),(3,10441303043316683784196),(4,136903023509662),(5,8707921675711229157559),(6,77078208537452586955350184),(7,69827176546326),(8,9187546031027096690901),(9,17047535740),(10,89620802142363),(11,107212988186779),(13,13825851550),(14,1040437629345521833),(15,9224241336049013792938),(16,17114800252),(17,9408911463508352622755),(18,17047691390),(19,15906611389),(20,619041354937053067384743846050),(21,16712024175),(22,10403119255),(23,1657383493657174057),(24,487303957653347352143618498303222058467332),(25,100067035119783),(26,8670839013837727244442),(27,75566645434563581378576554),(28,909835989534859443),(29,873798943896707223),(30,1736821),(31,495454789661270057),(32,136904835899516),(34,186923755470933),(35,1245321),(36,9187519006128314179708),(37,8389509224),(38,5071218964876360482773497072124056),(39,77380661366800328511209695),(40,8671001145623335682199),(41,1589907573163466879),(42,9187519006128314065020),(43,1126029113553281187),(44,1059714456397526132509120864260),(45,631424987086806875050138362025),(46,8389558364),(48,8412580057467339989017),(49,1024085),(53,75264155693694052373700760),(54,13691617436),(55,1148554809949610153),(56,619041959399953867500881748130),(57,1153061709051052143),(58,340321417618263649187332523299516472787048),(61,1148520721666203814),(62,959373385405841557),(63,125356540338230),(64,42208060033136729949271345528082702504),(65,76775977069018338764718204),(69,1810605),(71,77075957818478072257888408),(72,1153061707239088311),(73,188031924879512),(74,1148554808472903833),(75,136904903041135),(77,13020446739),(81,77078208303239563244478525),(82,106663500800149),(83,136904902713455),(84,116011497177237),(85,106663500800151),(86,1126024163871621271),(87,12684845207),(88,954869236425367636),(89,63475763668198435427893396),(92,77078208537454238639046824),(94,14056954969703718494249),(97,338957297083108095583791311630231077822488),(98,112712828297396),(99,873797844385079445),(100,959373384130699413),(107,126458065027156),(108,116558635663509),(113,1121523316177961144),(114,38552297681425853346640671862313779362),(117,1396151622304178207),(119,873787398823288983),(121,9187518997331415728281),(123,89620802109591),(124,125354527072280),(125,100066162573463),(128,126455112523816),(131,990909029164531860),(133,140203236221103),(137,30575956024762526722328565548457975909),(138,16711630906),(141,7084360455808667787319),(143,7084360455808667279412),(145,100067638681654),(146,1058471820607897787),(152,3121364),(153,873801142919995547),(154,873801142920011931),(155,14295916706),(156,69520023853916902279889046),(158,1121522215592304793),(160,878300893853974677),(161,75566534713559593233326251),(162,131403519197352),(163,22951682079),(164,58035080741386368619806761),(176,93696104703966975552135199),(177,1148555359906414767),(184,1121526615115612389),(186,10470252695),(199,1126029113553248419),(205,105563922088088),(206,105563922071704),(211,126459138973798),(219,1044962121438879927),(220,140203504623791),(221,1067482319739986044),(225,23623893144),(227,616563055272628431878146506900),(228,1058470171340456123),(230,313097664459816564970450915824247752810549),(233,1053948428227633333),(240,1026915284316102818),(241,616563963442741677045356707976),(242,1067478468093345957),(244,83021651722350),(246,210015244632126),(250,869299193969549462),(251,75564985015906321535680671),(252,127558852354211),(253,1121499123834806441),(256,1148518522038804630),(260,1035923583082487970),(264,64079857656643871671869592),(265,1148554810150625467),(266,4686004455216343588889),(269,75566534736084739538108586),(270,1121523864859844761),(271,1026926280371798133),(273,8707921670211926048931),(277,41543425760267145554626439420866527384),(279,1148554809747972277),(283,927847638929727662),(286,4706091025261230374050379364352136),(292,8671001154970526761116),(293,75564985011399423373426847),(298,1148554809949536449),(301,5071191731404348237047982651048090),(306,1121500773102297254),(307,7600927854263769931926),(313,14131232864746823540791),(322,50477006652743982556323862),(323,1720444884832141359),(324,869297544702107805),(331,70126147164363777451032738),(337,7084369478402897338420),(339,76775276074729137345912887),(342,89468997018539962955251748),(343,14966964375),(345,105564995961004),(349,1121523315305283753),(357,1148547663124029642),(360,25636626542),(362,13020651699),(367,309521885453314471244692078628),(368,1585393522872991809),(370,2883613),(384,15704514671),(385,3481929),(386,1121495824360300692),(388,8449626698791972552867),(389,37783433336941040001318980),(392,7010605014608973611157),(394,25502392421),(395,6752323574330410852500),(430,68727664967754),(439,215509513912350),(444,3407997),(453,855787295844155546),(456,75565464631252238319632554),(464,37783433336941037786406953),(470,98967321747496),(472,75566497675943613354492063),(477,1058449279075770522),(479,69826371190832),(486,9187437915495692828825),(495,2535603285633552143932917880659988),(498,23576414949485369715179550),(499,8412580088806844334134),(510,584378731273489542819414991028),(511,75566571647587285265301674),(522,69825901404198),(523,75264118597542821405933727),(524,3547457),(528,37783433282878050377572372),(529,9408681751889541669027),(530,9408965506157010739355),(531,231462634422292),(534,5213153742139295070122232398553224),(538,37783433282878050847334441),(542,1720503715952058486),(544,23576414872910430543773720),(546,202317052256297),(549,1769970185537732612),(561,37783433363964284818071593),(564,76775423576588397044269140),(565,106390084163411857417379844),(572,125358017388738),(573,1126026914664243363),(576,75263639117312591165358229),(577,37782732347131797770248233),(582,13826056386),(583,15436669122),(584,15436726471),(586,180326886924356),(596,589327771199949475862355165379),(603,105014300475547),(606,75566645434563580237725866),(625,1540356429101334628),(628,314471831225602389870454898724),(631,14094177263506634489966),(635,128456928663761963410858009),(659,66498890031626629506416793),(671,572025879937949751),(672,17046667367),(675,9224444022774008684714),(676,12986859133954179670020),(679,2080991),(685,4686022498755334078496),(694,1044961019980849315),(695,126456722849856),(697,8523849844),(703,69518843010063815517454391),(713,4624805383429463426830767785173045),(714,25703718944),(718,1031441426213814467),(723,1058471820607840437),(733,1126024165952209058),(734,64079267230196134128025655),(735,75566460949101296263512231),(743,9224435015573143109795),(766,9187519006129656340649),(767,572025879938293852),(776,1071986469458493610),(777,69827377848424),(783,1148521271623344298),(788,12987561775767646715996),(789,1121523864859762841),(790,70126147164355531113824423),(797,210015244607591),(800,1058470171340398773),(805,131407344877727),(807,139654017630367),(812,8671001156070239936699),(822,1062978718233223331),(823,8486322012609848328257),(824,12655015938598263078962),(833,9187505471689059532927),(836,65289853518029062610895001),(837,819754098428944425),(853,1144028117692047542),(856,1121524958465261609),(861,17047175291),(862,1917051),(872,75566534655011149279830165),(878,1044962121438879913),(885,36876517584258142478704665),(886,5050909321196418182810300444950690),(891,69823066997088299727077529),(896,125355802558629),(898,1071983718196240547),(902,869297544769233062),(904,22952271894),(905,208915598884980),(911,1026915284316119205),(913,9187518984687434784937),(915,1711436586065240109),(917,126456723071040),(920,13826089157),(921,15532708014096953131058),(924,28253872150),(933,3547417),(935,3514715),(937,93701122785877303921459262),(940,9371756729744275439675),(941,3449129),(944,3547433),(951,864791196094103604),(956,3449143),(958,9408695264337355686042),(960,8523333654),(963,9224444022773002051779),(964,1153058408301502617),(969,563017029805154357),(971,3383643),(979,15302197353),(984,4501537042519412146226),(986,13577668429445518442550),(991,4612235513111626817577),(996,3416411),(998,15385134061507276718130),(999,24696430633),(1008,3514721),(1009,68727262265448),(1011,414377899324776473),(1013,3449189),(1018,1121502422638174372),(1019,3481959),(1023,3416427),(1025,3481963),(1030,125356406562981),(1031,1711437685778292789),(1035,15436529783),(1037,75566645434564681091686597),(1045,1148547113099608242),(1046,1144040764491366424),(1051,619028055092636659757889028245),(1052,131405465313438),(1060,9224367436838580076701),(1061,96722478149251443165265980),(1062,25569009705),(1064,75566645434563579096678556),(1067,616565474637103347060052426914),(1068,1153058409308528793),(1069,4624914331826504083257258937614487),(1075,139653412782191),(1077,1076482920313839767),(1080,5071218964572726958226647071015062),(1081,130307900350620),(1082,8389435484),(1084,619028055092636659757889044629),(1090,8154433775211216740500),(1095,68915560935102388437794964),(1097,837769594772881471),(1105,75566645434564681091612874),(1118,1024101),(1120,4686036008454704562231),(1126,107212988154007),(1132,13691871431),(1135,1126029113687449763),(1137,2080891),(1139,12885663808),(1141,70126220951332925597876386),(1223,8449581680390569484436),(1225,9224444023324234260675),(1233,3416445),(1244,1126029114962755762),(1248,75566018042581648525205658),(1259,13355992209000575574058),(1260,1071985917487964323),(1261,112162871140533),(1264,9224430507026854420650),(1265,13134604255219493412900),(1269,8117540287063797440665),(1273,1062978718837366954),(1275,3407964),(1280,3383679),(1283,9224218816401206755482),(1286,1067477920552427668),(1288,22952271942),(1290,1153058409308233897),(1293,1121500773102297238),(1297,869297544769233046),(1300,972894631594852509),(1305,1724948484660822076),(1307,572025879938318391),(1309,9372022455321329320094),(1310,17248551039),(1312,1148554809680863401),(1314,3416421),(1316,3416373),(1326,1148548761762881719),(1331,1148521271623344282),(1334,869295345343127705),(1342,125356406186101),(1343,70126220964859117508559014),(1346,196271349350507),(1347,3449175),(1349,9408879925118163730598),(1350,1121523865061089461),(1352,2892117),(1353,1121496924677128255),(1354,22951682073),(1358,1153061708312854715),(1369,3449191),(1376,619042261631404247767808622746),(1377,1040435979809480854),(1379,208915598884924),(1383,1715941285204770926),(1384,38388006990271438771683388),(1389,25703596136),(1391,20771662180299868196784403212772540486),(1397,50581897404441),(1403,1711436585663029340),(1404,107599010113662765448470569),(1405,14228807843),(1407,8523825231),(1409,8523849831),(1412,1126024165750956213),(1414,28253675588),(1415,3481969),(1418,14020088513049064382517),(1419,9187550532427633672358),(1421,1058471820607840434),(1432,24696594473),(1437,8523418196279832281269),(1438,2535603293492750608089669339357206),(1439,3449161),(1446,8670992131822984339510),(1450,972894631594918084),(1453,1153058409308135593),(1458,9224444022774277382349),(1462,9482495752530923241638),(1463,1076488965346123938),(1466,69827377873000),(1467,17047535735),(1469,17047142519),(1473,3137883),(1483,1058450378654703779),(1488,25502392436),(1490,9224227824150619938979),(1491,1071984270166769859),(1493,4686036009554618966108),(1500,1126029113754673330),(1508,5152351081587569096297995543396522),(1511,8338932739496235008195),(1513,1076489519061254295),(1523,9224241334949502181530),(1524,572020930927640626),(1526,1153058408100192409),(1528,1153058408100274329),(1529,1153058409375260825),(1530,139652204781652),(1533,2809948),(1537,202316918038569),(1538,1144051210120593592),(1540,1121527164602982598),(1541,8117526774614708134039),(1557,13134550210372348321833),(1568,2883796),(1569,12101748727673526992937),(1573,9371783759041976795260),(1575,3514493),(1582,1153058409375260841),(1583,3121244),(1586,8117526774614708166811),(1587,139650862604352),(1589,98966449619093),(1595,1657394488840413225),(1602,140203773485214),(1603,202317119201321),(1615,27717001295),(1617,792352354387397244354023620664),(1621,9224227823600260194458),(1622,9224214307853038772375),(1624,7859159753297432559769),(1631,125359560949957),(1638,16040845470),(1641,1035953271506722880),(1644,1153058408100077721),(1657,9187509976388265722025),(1659,1148531167496462499),(1666,76775276074725840690413686),(1670,563000535318700057),(1673,139653413257335),(1677,15302295669),(1678,68915892985504563731906708),(1681,139653412782199),(1682,1612417324895699008),(1685,8781650092016168157382),(1690,1121523315103834265),(1702,8707921672961711890605),(1704,9187347846801680384148),(1706,810740300225749029),(1708,22953115772),(1709,1144019870683431036),(1710,1144040764491612214),(1713,9224435015574619766959),(1716,106663500767381),(1717,188031925125204),(1734,1058450378587398298),(1735,8486367065098930667583),(1737,564555670680510410432195772523),(1741,9224227823600461521044),(1742,1720501510016548926),(1755,1071985916682657955),(1757,9224218816401005469850),(1759,1144040764491858004),(1761,71032730672951778725888163),(1774,5071218966085360156933259036893352),(1780,130307430523052),(1785,111229587984633591405330484),(1788,1153058409375260853),(1790,67103537305263849730162838),(1801,9187541524128665608361),(1802,115461086585174478713471094),(1803,631420149132809441467375648930),(1804,619040748813742612264443461786),(1814,1067458677488124060),(1817,1153058409173934249),(1818,15436415081),(1825,15906668701),(1826,1144040764491595828),(1832,8486529178192841777176),(1833,38388006990271438771683390),(1838,1067481767433707700),(1849,864783497633431653),(1853,75264192600716638376313001),(1854,8560329705973794488478),(1857,60480119693360),(1860,37783433332437440373948484),(1862,1657451117984661569),(1868,1126026914530025635),(1877,9445881521098123075767),(1880,14020363265617588887606),(1881,8449599696438547734707),(1888,909835989534924979),(1891,1153058409308160169),(1892,1736797),(1893,1121527164602982471),(1899,42208059943998700112592529993692856474),(1908,57126431012800783123857500),(1915,103669890568996971142897717)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1954235 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xc0c3138ecb1885 0x2a5407387c7001e 0x14c620821d120a 0x84471898b0bce) (w 0x246c02489410bd2 0x4e010801300aa 0x2162024c0210a81 0x84024897d0dfe)) (q (w 0x1bfc5f940558026 0x24bc76487e680bf 0x257c4b58525151a 0x1546ad89050082) (w 0xff2032c0210026 0x18ec4c185770376 0x25f46ac8a87107a 0x8544a880651ab6))) (q (q (w 0x257c02a8905125e 0x844c586910026 0x19402981c280cb 0x8400980551316) (w 0x4c02a80410106 0x8437f40138042 0x148c351821d0083 0x14442308c2a80ab)) (q (w 0x291452482e3016a 0x1962e9801312ea 0x257c03288091805 0x25d46aa8d1b0a46) (w 0x246c19580550026 0x25041e6892f056e 0x1104230849480ef 0x157429981610a1a)))) (q (q (q (w 0x262c34982e50aaa 0x1e8c3ed880918ee 0x174c29180ff0eee 0x24bc15b891b0656) (w 0x250403b80550826 0x1941e680211316 0x355468d80550a46 0x246c195801312ea)) (q (w 0x25041e6892f056e 0xb94220855c80cb 0x2c3c3f0814718ee 0x20f441f8841150e) (w 0x1d644a88aff1c2a 0x174c48d80ff0826 0x364c4c181371a36 0x262c4a0869311c6))) (q (q (w 0xf3400980650042 0x1aac25e405580aa 0x9641cb8bc9172e 0x257c154800509d2) (w 0x238c6c9898300aa 0x19d433e813709ce 0x346c6aa80650cf2 0x4c4ba83cd125e)) (q (w 0x262c4a086931236 0x79c20a40058042 0x25d4010898b0e1a 0x1564be834f0026) (w 0x223c5b683170225 0x341416280d31962 0x25f443380550d76 0x25d4010898b1a46))))) (q (q (q (q (w 0x174c5f6834f0026 0x3a02ac0050c56 0x16fc35686c7012e 0xb34511870d01ba) (w 0x262c02a80f30d06 0xd3c31580130042 0x1045f64055800a 0x25f2002c055000a)) (q (w 0x1469a80418092 0xa843f08548800b 0xefc57f8841054a 0x262c43f88e305a2) (w 0x178c00289050042 0x112a024c01312ea 0x35543e682e3016e 0x2c2415a892f1a36))) (q (q (w 0x36dc1b781370b76 0x1b1c1e383e31492 0x2a5462587810f86 0x21fc17e833301ce) (w 0x262c348801312ea 0x15f41078005120a 0x152202ac02111c6 0x2a1c58787dd190e)) (q (w 0x34aa032c5e30f8e 0x99c03e84af0952 0x288c09b86831a3a 0x146c23e80dd0e0a) (w 0x25041a480651422 0x25d443f854f00aa 0x1448286910026 0x18dc31c8627041e)))) (q (q (q (w 0x262c02483010afa 0x83c73980410042 0x126002801312ea 0x8437f8c5d1ab5) (w 0x10b40f14055800a 0x1e02032c35f0bda 0x1de010898b1126 0x190435e802b001d)) (q (w 0xa1203cc3af1676 0x24bc11e82b7065a 0x2504073807700f2 0x11c0fc86dd00ca) (w 0x17b402a8a1506be 0x241400980491236 0x262c3488041000a 0x2a4402240058042))) (q (q (w 0x1d62010cec91882 0x25aa020c11505b2 0x1400989750042 0x4e0a8819c800b) (w 0x1c3451184df10d5 0x84c37d83490122 0x20e477481f68043 0xb4c0d986270c7e)) (q (w 0x15f447585c90b9a 0x2b3c36440458d8e 0x4fc09740498056 0x13441f24055813e) (w 0xa1c296852f02ce 0x28043cb86db0dae 0x10fc137814480cb 0x1bbc0c983610886)))))) (q (q (q (q (q (w 0x5c42bb804f199a 0xe4a027c6fb04aa 0x1de5cb8259096e 0x173a03cc98f0249) (w 0x1b1c12c8b97018a 0x20e473856e80fb 0x13142a6814f1381 0x21e41b850f0a22)) (q (w 0x15dc0b88e131d19 0x198400185f88113 0x2244bc802b15ee 0x1ffc5878b151252) (w 0x1acc3ed87df1346 0x2264be818d0ab2 0x25f435985390f25 0x2364ac813d1252))) (q (q (w 0x23fc4be85390111 0x25f2044c959011a 0x226044896500c6 0x18c415485dd1d05) (w 0x24d4598890a811b 0x14e43668831161e 0x250435983a70246 0xd6c48f8361126a)) (q (w 0x14c2aa409786c6 0x24dc031894080a7 0x17a43df89388133 0x242c5f889350d46) (w 0x148c3c4891f19b2 0x1ed204ec6b30132 0x20c41e38b0f00e6 0x250c29c8b15086a)))) (q (q (q (w 0x2c0c359890b126a 0x33645f8809d1276 0x2642918789123e 0x25c354409d9282) (w 0xe8204bc0990a46 0x174c49c89410d66 0x1112050c90b012e 0x14e458a8831161e)) (q (w 0x24ec48589410d66 0x26429180a101c6 0x28604e80970d3a 0x17bc49c88bd1281) (w 0xc2a050c0970142 0x14cc23089410d66 0x4dc2b189eb0a22 0x148c15d83051276))) (q (q (w 0x27404b869d0ba6 0x26409e893901a6 0x24ea05bc099079a 0x2544a189411606) (w 0x2dc48f80a1126a 0x127c1ae40bb8132 0x1d4313813713b2 0x174c5a686c716ea)) (q (w 0x1acc04a89430246 0x148c4a080bb0bd2 0x28449a80970132 0xfa03ac0b7123e) (w 0x247c485893d0056 0x2ec2f48939016e 0x2f4758403f812e 0x24e401f80750082))))) (q (q (q (q (w 0x174c48580bb0bd2 0x25404b81231282 0x247c05089350132 0xaec6ae403f816e) (w 0x24d404a803f0bde 0x1a7405b891f0142 0x264291809d012e 0xfc5fd8092807f)) (q (w 0x10429c89408083 0x24d429c8d0c8083 0xfc47a80411482 0x250c29c805280eb) (w 0x17f448f807500a7 0x1d603189370082 0x24e204bc5731285 0x1d64a08075117a))) (q (q (w 0x242c27b87df0ab9 0xfc47a818d00ea 0xf9a04ec5e9126a 0x28604e8075007e) (w 0x1fc03a86b11215 0x2dc0068096816f 0x36050807500fe 0x202c14387cf08d5)) (q (w 0x2cfc5008c9f0fbe 0x11f424d87a10606 0x8bc475894316f6 0x342f485750ada) (w 0x179c02188610d66 0x23d41aa80751216 0x364a080a1007e 0x1c9c11382a108d5)))) (q (q (q (w 0x13344d187610fbe 0x39f43d187ab0606 0x18b42308473093a 0x10c4308a7f03ce) (w 0x242c345891f0bce 0x17a44a086b300ea 0x3401f88f50aea 0x218462780588087)) (q (w 0x10c49c85e711ea 0x1d4485803f123e 0x3604c800d1282 0x250c029807f0ae5) (w 0x12c4a040439282 0x1cc03a890b0bce 0x10c37d800d07f6 0x3404e83e6801b))) (q (q (w 0x360208075007e 0x183c32784d91071 0x1b6c3a9403f8c2a 0x20bc41487791402) (w 0x10e1698dc28083 0xa240e981750069 0x8da025c3eb03ea 0xb3437b405387da)) (q (w 0x2bc1ca4059868e 0x41a039c2cd0722 0x11d42d781d705e2 0x53400a407593b6) (w 0x1fe5cb8d8d02f2 0xbe417a835103c1 0x4e204bc3af058e 0x26616283210422))))))) (q (q (q (q (q (q (w 0x2fa204ec0251311 0xd343d340a1856e 0x27205bc5d30d4a 0xac56d802b05a2) (w 0x143424085128177 0x212c4eb8ca2817b 0xe9c6798924817f 0x38ca060c063072e)) (q (w 0x1403180b1147a 0x37434a851a8197 0x1004391831f0112 0x20bc54380cb013a) (w 0xb340608ec90d9a 0x2554359834d007a 0x22600280630162 0x3b24200872301ad))) (q (q (w 0x36fa04ec00500c6 0xd3404e86ff1d8e 0x1403180890162 0x27657d818e8113) (w 0x18c0128ec908d1 0x11ec70c40c1800a 0x14bc4b281270216 0x20a45878797005e)) (q (w 0x1acc01e87131062 0x255403186c512ce 0x30401084011d92 0x140318911059a) (w 0x28c49240c18112 0x1acc01e8b150d9a 0x844aa813100c6 0x28e0028ec900c6)))) (q (q (q (w 0x3b2403288290d99 0xda40168be7072e 0x94359803d05fa 0x30436380a317ea) (w 0x18c4aa83491446 0x153c27040cb800a 0x302430688a30986 0xfac051805917a6)) (q (w 0x19fc22d845d14da 0x32c01d82cd0b06 0x18c4aa83491446 0x304363809d000a) (w 0xa40b88dbe80b3 0x32c01d858300b2 0x25541a4870d1446 0x28c00280630112))) (q (q (w 0xa606086c7013a 0x2594012808d1221 0xa4044800500c6 0x17a414b40598146) (w 0x244449287bf12c6 0x2134365408d80c6 0x17c2f48081072e 0x1644dc857d011a)) (q (w 0x1acc01e82cd069e 0x27403180891222 0xa420980c10d8e 0x23202cc0a3000a) (w 0x301202fc5e90456 0x14359805f0826 0x17c1a1808c80bf 0x26e42be80050d66))))) (q (q (q (q (w 0x1b1c04e8089059a 0x16405180290182 0x2334028885a80bf 0xb341a184170132) (w 0x304363809d0112 0x2b42028c05f00b2 0x24941d38ec90c62 0xa402f896500a2)) (q (w 0x18c051802517ea 0x2be2014c03d000a 0x7940214051950a 0xb64028895b0016) (w 0x80c48785870052 0x2c3c4078df28087 0xb4441d883f1346 0x4dc716807680a3))) (q (q (w 0xc0400589b91c86 0x2e01482cd00a2 0x50c2dd803f0611 0xa416686c70022) (w 0x1ae4231814880a3 0x245c1d685fe80b3 0x248c3428baa80bf 0x17c02c895b18ce)) (q (w 0x2a02cc05f0bce 0x1ae4007400b8d8e 0xf1c56d81ec80bf 0xac02f80dd1436) (w 0x2dc5ad804d0d8e 0xa402586ff17da 0x10c491404d804a 0x15f400585bb12ae)))) (q (q (q (w 0xb3434880bb0d8e 0x2fb403580b7004a 0x2e014804d0dfe 0x10e16686c71371) (w 0x29c3d38a7d0fc5 0x1c3410181370086 0x134005801d0692 0x29c0f4400b8052)) (q (w 0x9435c83491446 0xa42f481b71636 0x14e402c401d859a 0x9437f802b1bf2) (w 0x13639c882e8087 0x39ec58d801d0085 0x2c2f48575036e 0x3492005c029059a))) (q (q (w 0x20fc5878101005e 0x1a3c21e883d1566 0x21043f08629004a 0x1bfc5f6868f087a) (w 0x25e200ec0250a72 0x38cc71a801d0c26 0x9400580290dfe 0x15dc02883fc803b)) (q (w 0x2c014801d0022 0xe001852c803b 0x268c3e485391742 0x3745498e44805f) (w 0x28043888b151b3a 0x1f6c3ec8a871346 0x39440c685590fba 0x334c37f853917da)))))) (q (q (q (q (q (w 0x9435c8029003a 0x2ac5f3401d8016 0x20a43668397172e 0x1243638bb900ca) (w 0xb3417e836916ee 0x104c01286b90052 0x14e41a48a2307d6 0x740258a7d0016)) (q (w 0x16ec12c803e8087 0xb3436380110aee 0x37402f40118052 0x1c34008802b004a) (w 0xd24021800b1446 0x148c293400b803a 0x2c0024011826e 0x1e3c40180be8017))) (q (q (w 0x29f4365802f1062 0x1a741cb8e5d0b56 0x2440478241035a 0xabc193834f00e6) (w 0x3a6403d82651516 0xb3456185810406 0x1435980210802 0x7600586c50056)) (q (w 0x6cc5d280af0ef9 0x5f452e402b8d8a 0x1ec1a780f70c96 0x2c20082cd0056) (w 0x5342128014807f 0xc941008ba510e2 0x1004166801d007e 0x333201fc00b0d8a)))) (q (q (q (w 0x115c75586f30762 0x20dc04385130d3e 0x8450d831f069e 0xb342dd81370802) (w 0x10e00586c50052 0x32ac70c8b6f02c5 0x302a024c6c50efa 0x124055802d08ae)) (q (w 0xfc2dd8043026e 0x1b142008029059a 0x314047402d8016 0x144c0dc8cbf0412) (w 0x20ac58d8ddd106e 0x8409b85bb0022 0xb340168bb90802 0xfe014800b0d8a))) (q (q (w 0x286c021ce2d00f9 0x964642814d195a 0xfc0118b971b1a 0x8436282cd005a) (w 0x2782011c00b0802 0xb65cb858504b2 0xb34132802b1435 0xf12015c00b0802)) (q (w 0x53c00a403f82b6 0xac01f8a67084a 0x84045802d003a 0x8c00586c50802) (w 0x8244dc825c803b 0x53c0ba83250522 0x1b14166861f14ce 0x26e470c402b8802))))) (q (q (q (q (w 0x5d43be82910412 0x56c01f82651436 0x1b14166808b0056 0x8c00584010042) (w 0x76014801d026e 0x146c395869505c1 0x20bc4198a870fc2 0x3e403081a68047)) (q (w 0x1acc01186cc8057 0x299c1cb802b0a72 0x2ee402d80ab0076 0x37401484230e46) (w 0xb3400e834d063e 0x2c36280210802 0x53470b4021800a 0x8470c817500ce))) (q (q (w 0xd340fd8423063e 0x2c3628401003a 0x12e4289400b859a 0x182c50389db0976) (w 0x321451d401d8d8e 0x184450689da8043 0x71a011c6c7140e 0x84011825106f6)) (q (w 0x1b44059817b003a 0x2c02b86410b4e 0x7636382c71772 0x268c00286b3158d) (w 0x2dec36c80239076 0x189c0108405004a 0xeec1cb83b704b6 0x2c00e8679026e)))) (q (q (q (w 0x1435986c7078e 0xeec05486d0803b 0x2ee400e83af1aa2 0x20b200ec6c7058e) (w 0x1453e8e450dd6 0xa647183c70192 0x3ec29188850021 0x11e45aa402d826e)) (q (w 0x2cc01680fb0a46 0x7242b0857d0052 0x4dc00e82d5024a 0x2c00683f107de) (w 0x5c453e8a368053 0x185c30a821b0c4e 0x2ee42c184af0706 0x74363800b001a))) (q (q (w 0xfc4012800500a6 0xfc76b40298052 0x44059808b02f6 0xb5409b800b0192) (w 0xa8c58a80828077 0x1ae468980410a72 0x1b1c002803b004a 0x7242be801d078e)) (q (w 0xee014800b026e 0x20a01fc4210105 0x3a244934049967a 0x1a2423080491252) (w 0x37440b80fb0a46 0x158409b800d0166 0x47a024c0050d66 0x12405a80c9007e)))))))) (q (q (q (q (q (q (q (w 0x14e400286b3001a 0x2c01d8405000a 0xb54014801d078e 0x4dc0e4857d024a) (w 0x101420180088077 0x46c0208ba08093 0x14359800d0a46 0x2d54020c00b16f6)) (q (w 0x12b422984af0092 0xa409b801d078e 0xc729404b8076 0x346c5d040038d66) (w 0x1f2400185331d66 0x10436b883b1346 0x84202802516f6 0x1acc02586170c4e))) (q (q (w 0x741e3800b000a 0x2ee41c185830052 0x88a001c6c70076 0x20ea014c259004e) (w 0x945bd8e15005e 0xee00286b30016 0x390c0b8805b0171 0x33dc32180370083)) (q (w 0x6400e8e2d0076 0xeec36382590b0a 0x189c51b40198006 0x944288d1b0077) (w 0x14c1f883b30492 0x2c00680050032 0x16143638057003a 0x6600183bb04b2)))) (q (q (q (w 0x173c4f980530189 0x15c12c83bb0032 0xe363801d0006 0x12f401b80410d55) (w 0xffc0bb800b0042 0x2ee42c284b700d2 0xc1c386c7070a 0x1f2441d8e148033)) (q (w 0x49c4ec849f0a62 0x2dec47180250006 0x76005801907e2 0x7431f81711c85) (w 0x1a41ff801900a6 0x2ee41c38585096e 0x663638003070a 0x9468d80a11c89))) (q (q (w 0x2c00683f11aa2 0x2c6c052837d078e 0x15f42b08bb9026e 0xc1c280190b76) (w 0x12ec289401d8d8e 0x391201bc4b10e62 0xbe4020cd1b039a 0x1844506806d04ea)) (q (w 0x1240128d13006e 0x15f458d837d001a 0x5dc01080050b76 0x6409b80a50266) (w 0xc1c383851772 0xde00e800b0d8e 0x1842025c5470a25 0xdc2a684ab141a))))) (q (q (q (q (w 0x74010804b0266 0x16ec58d800b02ee 0x4dc1c28bb9014a 0x1b1c00183870032) (w 0x15dc2a6804a8007 0xc3638db7026e 0x1e1c2a685128033 0x4dc36380190392)) (q (w 0x151a00cc0031b6e 0x4dc36385130cb2 0x6200ec0031b6e 0xc363801d1092) (w 0x132425d86108033 0x6600e80190043 0x1b1c42480210a99 0x31ac188401d8006))) (q (q (w 0x114c28685230282 0x19ec16382d50c2e 0xc6db81370d8e 0xe5200ec01d0032) (w 0x6400e8bb9014a 0x660018db70d8e 0x84c3b78ef70125 0x1acc00ec4e10a9e)) (q (w 0x1468d84bf091e 0x158400680110a26 0x95c09a801b0c16 0x205c58d8381038e) (w 0x64128813300da 0x2c09b8bb9014a 0xc6db85bb0afa 0x123c00e40218d8e)))) (q (q (q (w 0x346c28886b30a46 0x8426284c1000a 0x1b40e3801b102e 0x4cc0528381026a) (w 0x2ee412b8251001a 0x182c2b081371636 0xc6db85bb0afa 0x7600c800b0d8e)) (q (w 0x8609b802d0165 0x391441682b707bd 0x1b4406488790426 0x340428021016a) (w 0x4dc58d8bb90016 0x14cc1cb85bb0afa 0x741c7815b00da 0x94400286b30d8e))) (q (q (w 0x860018db70032 0xb621884370d4d 0xb401bc54f0301 0x35a428388790426) (w 0xe3c09b8bb90da2 0xc6db86c7003a 0x6412b80210012 0x391415b87b0805b)) (q (w 0x146a025cd1b0d66 0xd402540518ce2 0x2c40b8003001a 0x134366404b800a) (w 0x1be4012804b0056 0x2cc06e80ef055e 0x1acc0108009005a 0x6412b8533000a)))))) (q (q (q (q (q (w 0x158409b8b1b1772 0xe5c6db85bb0afa 0xc363801d071e 0x255c2eb80308043) (w 0x363c3fb874b0002 0xc1c17f83d507c2 0x1e043e387cb057e 0x205c006851b00a2)) (q (w 0x9400286b30016 0xb629c804a8003 0x5f40af86f90002 0x4dc58d80dd01f6) (w 0x4400e85610136 0x15f40058bb90042 0xc6db86c70b76 0xb40024001800a))) (q (q (w 0x39c06188f2805b 0x84c01640318d66 0x405986d110f2 0x742b081371636) (w 0x1b1c2dd857d1772 0xaa000c0031b6e 0x140008a7d006a 0x16ec2be81371636)) (q (w 0x2ee40108011003a 0x60018db70d8e 0x2d5426484bb0c19 0x863c3801d8a1a) (w 0x1b1c000878705a9 0x122c0b88de88057 0x1b40aa81810036 0x95c30284c90072)))) (q (q (q (w 0x2b4109854f0712 0x94416a80210a46 0x433d86c70032 0x4dc01585130016) (w 0x22016c0031b6e 0x12b4257806d1bfa 0xac289802d0c1a 0x84c2a7838904ae)) (q (w 0xb540108523015a 0x36dc09b801904a2 0x433d86c70006 0x5c4451402b8016) (w 0x12bc30680390916 0x1a40a881810036 0x2b401585090282 0x84c2a780210a46))) (q (q (w 0x95c09b86c70016 0xb1c33d80031b6e 0x64000838905aa 0x2dec0b880408043) (w 0xe437c848b004a 0x340028787179e 0x36dc09b86c70016 0xb54163867b0006)) (q (w 0x6430280210002 0x41638d1a8057 0x167440d8ec0805b 0x416a867b0d8e) (w 0x39201ac0190c0a 0x1bc6f480418d36 0x2b40c0854f153a 0x1b429181550922))))) (q (q (q (q (w 0x1b1c00584c9003a 0xc6db8251026e 0x241c482c70cf6 0x114400c82570056) (w 0x7600082d5006a 0x2a7403780410c49 0x4c0c080690a9e 0x148c24880ad0282)) (q (w 0x2c00e85130a1a 0x36dc12881370d8e 0xe24163867b0006 0x95c01580090042) (w 0xb5401a84510032 0x164c33740138002 0x1dbc40b801d8106 0x1a6c159823f174e))) (q (q (w 0x2c0068a9d0d3e 0xae00286b3008e 0x6040aa81510a25 0x148c056802b0a9e) (w 0xb403680091452 0x12b422c84af00e2 0x4c306899310ae 0x4dc363800b0042)) (q (w 0xc6db825704a2 0xe2416a82c70cf6 0x3532000c0190002 0x4e33d82d508a6) (w 0x1b1c16a8ac10391 0x346c02e80048033 0x143c03c85330043 0x400c8bb9058e)))) (q (q (q (w 0x22015c6c70006 0x55401c818109ba 0xc4007402d8a0a 0x148c313819b0826) (w 0x3e00280250d72 0x3c0c8859509dd 0xb40ae80050306 0x340128b7b0a9e)) (q (w 0xdfc6b182c70c4e 0x148c05686151772 0x642c186c70056 0x3e00580030002) (w 0x1a6c11f801d0edd 0x64437a82b30d3e 0x346c282815d02e6 0x1acc2ce8ec1101a))) (q (q (w 0x190c00288170922 0x11c00782cb190a 0x358c1bf802b0a46 0x160c005800d0c2a) (w 0x400c8bb9058e 0x3e03386c70006 0x114c30488490a25 0x400c86c7001e)) (q (w 0x18f401b400f8006 0xe426e84910036 0xc00080191772 0x9cc2bf401b8d8e) (w 0x604004863f0dae 0x340128b7b0a9e 0x2600286b30c4e 0x11cc00285390041))))))) (q (q (q (q (q (q (w 0x2b412b86090036 0x55c06881510716 0xb1c2c1800b001e 0xc00080191772) (w 0x114c286400f8d8e 0x1b1c1c5861513c2 0x2304002401b8b06 0x189c0128d1b001a)) (q (w 0x24a42ea8ade803b 0x18f404a803f124e 0x11f42998d1b003a 0x11bc01c850d10ae) (w 0x6c128860900da 0x148c00286b30d32 0x2c00680b50282 0x2ee416385830c4e))) (q (q (w 0xc0008019001e 0x156a00dc6c700ae 0x945bd80090306 0xe426e84910c7a) (w 0x22c42b84ad1ac6 0xc29985050a9a 0x2ee416380010c4e 0x2c2c186c7015a)) (q (w 0x1b2004c0050d66 0x22009c46f0026 0x4c28885130a46 0x2ee402b800f0036) (w 0x1b1c00180010032 0x14340ab84808013 0x11cc312400f8a26 0x9dc013800f08de)))) (q (q (q (w 0xb1c00486010716 0x400180191772 0x14e429740098d8e 0x2e84007c8290f2e) (w 0x49c68d80050d66 0x2ee423982c70012 0x52c24040138d8e 0x2400985130a1a)) (q (w 0x4e3638bb9058e 0x4c42484c90a99 0x243638bb90712 0x2e0c36b40138006) (w 0xb1c2a680bc8033 0x4c30a8453095a 0x1b1c5dc83890b06 0x2124632401b8012))) (q (q (w 0x4c30a84530036 0x1b1c5dc85830712 0x20f2009c0090006 0x3436b857f161a) (w 0x2c2be88170c4e 0x144c23080250d72 0x7240008135190a 0x4c0088009014a)) (q (w 0x1e22008c6c700ae 0x25c15386ff0a46 0x94005800d1b36 0x1468d8ad08037) (w 0x9400588170036 0xe340088533072e 0x4d42be8607190a 0xb5409281c9014a))))) (q (q (q (q (w 0x1b1c02b80090026 0x2600086270006 0x36345cb814d0085 0x34c18a84e28023) (w 0xa403a800b0a2a 0x5404287310cf2 0x1f445438b97029a 0x127c298874f1066)) (q (w 0x363409386b30cda 0x4e0018009026e 0xbdc38f85cd0125 0x1a7c34d848d060a) (w 0x2a1c009852309fa 0x1d424f85310fa2 0x19f433c800b0cda 0x214093802909ce))) (q (q (w 0x1acc6c6814d002a 0x4dc5cb83b5000a 0x212a009c0030012 0x1d6c20c82ad13c6) (w 0x6f441788350fd6 0xc1417b86cb0f4e 0x148c27e869f043e 0x1435981370cfa)) (q (w 0x87c00786ca802b 0x18f400a851501a6 0x4c43984c70dfe 0x5341cb80010016) (w 0x1acc6c681270052 0x964363801f000a 0x2409b8b9713b6 0x8c277400f8006)))) (q (q (q (w 0x3c37a802516f6 0x189c363800b003e 0xe5c03f82590002 0x240018137172e) (w 0x127c00c8530801f 0x4e01286b30c4e 0x21cc53e8a331c29 0x54009866c802b)) (q (w 0x4412a802516f6 0x2c00286b3001e 0x49c1cb807f0002 0x4dc6c68b97029a) (w 0x1722000c0030012 0x190c02440038dda 0x3429f80248013 0x44aa803d0016))) (q (q (w 0x2e82007c00500c6 0x460028001007a 0x36ec0048003084d 0x1e5c2978127071e) (w 0x116c008882f1052 0x2d406385830c82 0xb1c00786b305ea 0x23ec1ad86c711be)) (q (w 0x3b24005800d15d6 0x4002806312aa 0xe5c62f86cc8007 0x14359803d0006) (w 0x152001c0011d92 0x14bc296809f000e 0x1ccc3cb80eb034a 0x20bc41482df0ef2)))))) (q (q (q (q (w 0x2c541d383290842 0x1a640018925056e 0xf4005800d06d2 0x255443686b31d92) (w 0xe00280630002 0x52c00b84b7018d 0x281c1c6824b01b2 0xebc3fa8d510e02)) (q (w 0xc05886c7058e 0x1e00280630002 0x18c4b18ec910e9 0x84a004c001000a) (w 0x236430b400f8c7a 0x15f458b8b650066 0x17a4022803b0bd2 0x3c01286930012))) (q (q (w 0x1b1c005800d12ca 0xc0588ec9007a 0x2600280630002 0x20f454380631ad5) (w 0x1a5c2d986b30dae 0x40058009001a 0x13c2de400f800a 0x18c00080030162)) (q (w 0x2434b85b3000a 0x3a008c00b001a 0x2400880250c62 0x1c2418924801f) (w 0x2444004800f12c6 0x1403180030162 0x4005800d06d2 0x1401783788003)))) (q (w 0xba000c0010d7a 0x1f6c00081150d82 0x261c00285390aaa 0x27dc359802e8003) (w 0x10a72 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h36 h43 h45 h48 h54 h56 h60 h64 h100 h107 h112 h120 h122 h123 h126
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u44 := (R u48 (R u43 (R u36 Z2228 36) 43) 48)
  have u109 := (R u45 Z2276 45)
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u45 (R u43 Z2076 43) 45) 57)
  have good : Claims4 f s1954235 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3805,(R u1 Z5 1),(R u1 Z5 1)⟩,Z935,Z1573,Z2730⟩,⟨⟨(R u71 Z310 71),(R Z3936 u126 126),(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1120 7),(R u43 (R u36 Z1751 36) 43),(R u57 Z2951 57)⟩,⟨⟨Z528,Z4027,Z528,Z528⟩,Z1328,Z2150,(R (R (R Z3316 u112 112) u120 120) u126 126)⟩,⟨⟨Z735,(R Z4159 u60 60),Z735,Z735⟩,Z1462,(R u121 Z2529 121),Z3589⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3854,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z973,(R Z1612 u64 64),(R (R Z2803 u120 120) u126 126)⟩,⟨⟨(R Z391 u41 41),Z3953,(R Z391 u41 41),(R Z391 u41 41)⟩,(R u56 Z1170 56),(R u45 Z1860 45),Z3098⟩,⟨⟨Z577,Z4049,Z577,Z577⟩,(R Z1372 u123 123),(R (R u43 (R Z2196 u41 41) 43) u47 47),Z3372⟩,⟨(R u1 Z795 1),Z1488,Z2579,Z3652⟩⟩,⟨⟨⟨Z141,Z3885,Z141,Z141⟩,Z1004,Z1637,Z2845⟩,⟨⟨Z442,Z3980,Z442,Z442⟩,(R u57 Z1234 57),(R u70 Z1946 70),(R u57 (R u45 Z3124 45) 57)⟩,⟨⟨(R u6 Z644 6),(R Z4075 u126 126),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1404,(R u48 Z2341 48),Z3432⟩,⟨Z849,(R Z1531 u126 126),Z2626,Z3716⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3909,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1063 6),Z1693,(R u57 Z2916 57)⟩,⟨⟨(R u43 Z478 43),Z4005,(R u43 Z478 43),(R u43 Z478 43)⟩,Z1292,Z2005,Z3239⟩,⟨⟨(R u7 Z691 7),Z4101,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1420,Z2488,Z3515⟩,⟨Z894,Z1552,(R u56 (R u36 Z2659 36) 56),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,(R u65 Z21 65),(R u65 Z21 65)⟩,Z947,Z1579,Z2742⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3941,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1139 71),(R u43 Z1763 43),(R u57 Z2955 57)⟩,⟨⟨(R Z552 u44 44),Z4032,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1339,Z2158,Z3320⟩,⟨⟨(R u48 Z752 48),(R Z4166 u60 60),(R u48 Z752 48),(R u48 Z752 48)⟩,Z1471,Z2557,Z3610⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3873,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z977,Z1617,(R u56 Z2807 56)⟩,⟨⟨(R u65 Z403 65),Z3965,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u56 Z1181 56),Z1879,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u45 Z590 45),Z4057,(R u45 Z590 45),(R u45 Z590 45)⟩,Z1376,(R (R (R Z2274 u100 100) u107 107) u112 112),Z3378⟩,⟨(R u1 Z808 1),Z1499,(R Z2588 u122 122),Z3658⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3897,(R Z190 u100 100),(R Z190 u100 100)⟩,(R Z1025 u5 5),(R u1 Z1647 1),Z2850⟩,⟨⟨Z451,Z3984,Z451,Z451⟩,(R u121 Z1251 121),(R u70 Z1951 70),(R (R Z3179 u54 54) u64 64)⟩,⟨⟨(R u70 Z661 70),Z4083,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1408,(R (R (R Z2376 u109 109) u112 112) u126 126),Z3437⟩,⟨Z860,Z1535,(R Z2641 u123 123),Z3722⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3913,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1091 70),(R u36 Z1705 36),(R u57 Z2922 57)⟩,⟨⟨(R u43 Z490 43),(R Z4011 u126 126),(R u43 Z490 43),(R u43 Z490 43)⟩,Z1297,(R u121 Z2100 121),Z3247⟩,⟨⟨(R u7 Z703 7),(R Z4120 u60 60),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1428,(R u57 Z2497 57),Z3563⟩,⟨Z902,Z1559,Z2675,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3831,(R u65 Z26 65),(R u65 Z26 65)⟩,Z952,Z1586,Z2749⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3945,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1148 71),(R (R Z1797 u100 100) u107 107),(R u57 (R u43 Z3011 43) 57)⟩,⟨⟨Z562,Z4037,Z562,Z562⟩,Z1346,(R Z2167 u122 122),Z3328⟩,⟨Z768,Z1478,(R Z2564 u54 54),Z3616⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3877,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z989,Z1625,(R u56 Z2811 56)⟩,⟨⟨(R u65 Z412 65),Z3970,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1212 u120 120),(R (R Z1900 u69 69) u109 109),(R u57 Z3110 57)⟩,⟨⟨Z609,Z4062,Z609,Z609⟩,Z1381,(R (R u45 (R Z2302 u41 41) 45) u47 47),Z3386⟩,⟨(R u65 Z828 65),Z1509,(R Z2593 u122 122),Z3665⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3901,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1039,(R u65 Z1670 65),(R (R u56 (R (R Z2880 u40 40) u54 54) 56) u64 64)⟩,⟨⟨Z460,Z3988,Z460,Z460⟩,(R u121 Z1258 121),(R u7 Z1974 7),(R Z3183 u54 54)⟩,⟨⟨(R u70 Z670 70),(R Z4088 u126 126),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1412,(R (R (R Z2430 u107 107) u109 109) u112 112),Z3472⟩,⟨Z875,Z1539,(R Z2646 u123 123),Z3737⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3925,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1099 70),Z1725,(R u57 (R Z2929 u41 41) 57)⟩,⟨⟨Z503,Z4015,Z503,Z503⟩,Z1312,(R (R Z2138 u41 41) u44 44),(R Z3258 u123 123)⟩,⟨⟨(R u71 Z720 71),Z4148,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1445,(R u57 Z2505 57),Z3569⟩,⟨Z913,Z1564,(R (R Z2696 u100 100) u120 120),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3837,(R u65 Z33 65),(R u65 Z33 65)⟩,Z963,Z1608,Z2785⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3949,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1155 71),(R (R u36 Z1823 36) u44 44),(R u57 (R u43 Z3015 43) 57)⟩,⟨⟨Z568,(R Z4045 u60 60),Z568,Z568⟩,Z1362,(R (R (R u43 (R Z2192 u41 41) 43) u44 44) u47 47),Z3337⟩,⟨(R Z789 u112 112),Z1482,Z2570,Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3881,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1000,Z1633,(R u56 Z2815 56)⟩,⟨⟨Z425,(R Z3976 u126 126),Z425,Z425⟩,(R u57 Z1223 57),(R u70 Z1938 70),(R u57 (R u45 Z3117 45) 57)⟩,⟨⟨(R (R Z631 u69 69) u109 109),Z4070,(R (R Z631 u69 69) u109 109),(R (R Z631 u69 69) u109 109)⟩,Z1389,(R u48 (R u45 Z2332 45) 48),Z3412⟩,⟨(R u65 Z835 65),Z1518,Z2616,Z3710⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3905,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1048,(R u65 Z1679 65),(R (R u56 (R Z2884 u40 40) 56) u64 64)⟩,⟨⟨Z469,Z3994,Z469,Z469⟩,Z1269,(R u71 Z2000 71),(R Z3233 u64 64)⟩,⟨⟨(R u70 Z677 70),Z4096,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1416,(R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64),Z3509⟩,⟨Z882,Z1546,Z2651,Z3758⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3930,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1105,(R Z1742 u100 100),(R u121 Z2942 121)⟩,⟨⟨(R Z524 u107 107),Z4019,(R Z524 u107 107),(R Z524 u107 107)⟩,(R Z1320 u122 122),Z2144,(R Z3263 u123 123)⟩,⟨⟨(R u71 Z727 71),Z4153,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1455,(R u121 Z2522 121),Z3575⟩,⟨Z928,Z1569,(R Z2721 u54 54),Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3806,(R u1 Z6 1),(R u1 Z6 1)⟩,Z939,Z1575,Z2735⟩,⟨⟨(R u71 Z311 71),Z3937,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1122 7),(R u36 Z1752 36),(R u57 Z2952 57)⟩,⟨⟨Z533,(R Z4029 u60 60),Z533,Z533⟩,Z1330,Z2152,Z3317⟩,⟨⟨Z739,(R Z4160 u126 126),Z739,Z739⟩,Z1465,(R u121 Z2531 121),Z3591⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3861,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z974,(R Z1613 u64 64),(R Z2804 u126 126)⟩,⟨⟨(R u65 Z396 65),Z3954,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u56 Z1172 56),(R u45 Z1866 45),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z578,Z4050,Z578,Z578⟩,(R Z1373 u123 123),Z2265,Z3373⟩,⟨(R u1 Z798 1),Z1490,Z2580,Z3653⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3886,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1013,Z1638,Z2846⟩,⟨⟨Z443,Z3981,Z443,Z443⟩,(R u57 Z1235 57),(R u70 Z1947 70),(R u121 Z3142 121)⟩,⟨⟨(R u6 Z648 6),Z4076,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1405,(R u48 Z2342 48),Z3433⟩,⟨Z854,(R Z1532 u126 126),Z2627,Z3718⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3910,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1071 6),(R u36 Z1695 36),(R u57 Z2918 57)⟩,⟨⟨Z480,Z4006,Z480,Z480⟩,Z1293,(R (R (R Z2062 u100 100) u112 112) u120 120),Z3241⟩,⟨⟨(R u7 Z694 7),Z4116,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1421,(R u57 Z2490 57),Z3517⟩,⟨Z896,Z1553,(R u56 Z2660 56),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3828,(R u65 Z22 65),(R u65 Z22 65)⟩,Z949,Z1581,Z2745⟩,⟨⟨Z315,Z3942,Z315,Z315⟩,(R u71 Z1142 71),Z1784,(R u57 Z2956 57)⟩,⟨⟨(R Z553 u44 44),Z4033,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1343,Z2161,Z3321⟩,⟨⟨(R u48 Z755 48),(R Z4167 u126 126),(R u48 Z755 48),(R u48 Z755 48)⟩,Z1475,Z2561,Z3611⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3874,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z978,Z1620,(R u56 Z2808 56)⟩,⟨⟨(R u65 Z405 65),Z3966,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1184,Z1881,(R Z3104 u122 122)⟩,⟨⟨(R u45 Z596 45),Z4058,(R u45 Z596 45),(R u45 Z596 45)⟩,Z1377,(R u45 Z2285 45),Z3382⟩,⟨(R u65 Z821 65),Z1500,(R Z2589 u122 122),Z3660⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3898,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1027 u5 5),(R u1 Z1650 1),(R Z2855 u120 120)⟩,⟨⟨Z453,Z3985,Z453,Z453⟩,(R u121 Z1252 121),Z1952,(R (R Z3180 u54 54) u64 64)⟩,⟨⟨(R u70 Z664 70),Z4084,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1409,(R (R (R Z2378 u109 109) u112 112) u126 126),Z3439⟩,⟨Z863,Z1536,(R Z2642 u123 123),Z3724⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3914,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1093 70),(R u36 Z1707 36),(R u57 Z2923 57)⟩,⟨⟨(R u43 Z493 43),(R Z4012 u126 126),(R u43 Z493 43),(R u43 Z493 43)⟩,Z1298,(R (R Z2112 u107 107) u109 109),Z3251⟩,⟨⟨(R Z709 u47 47),(R Z4121 u126 126),(R Z709 u47 47),(R Z709 u47 47)⟩,Z1436,(R u57 Z2499 57),Z3564⟩,⟨Z903,Z1561,Z2677,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3832,(R u65 Z27 65),(R u65 Z27 65)⟩,Z953,Z1587,Z2750⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3946,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1150 71),(R u36 Z1802 36),(R u57 Z3012 57)⟩,⟨⟨Z563,Z4041,Z563,Z563⟩,Z1347,(R Z2168 u122 122),Z3331⟩,⟨Z771,Z1479,Z2565,Z3617⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3878,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z990,Z1626,(R u56 Z2812 56)⟩,⟨⟨Z417,(R Z3973 u60 60),Z417,Z417⟩,(R Z1213 u120 120),(R Z1901 u69 69),(R u57 (R u45 Z3111 45) 57)⟩,⟨⟨Z612,Z4063,Z612,Z612⟩,Z1383,Z2329,Z3388⟩,⟨(R u65 Z830 65),Z1510,Z2594,Z3670⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3902,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1041,(R u65 Z1673 65),(R (R u56 (R Z2881 u54 54) 56) u64 64)⟩,⟨⟨Z463,Z3989,Z463,Z463⟩,(R u121 Z1260 121),(R u71 Z1993 71),(R (R Z3184 u54 54) u64 64)⟩,⟨⟨(R u70 Z673 70),Z4089,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1413,(R (R (R Z2431 u107 107) u109 109) u112 112),Z3495⟩,⟨Z876,Z1540,Z2647,Z3738⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3926,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1100 70),Z1727,(R u121 Z2939 121)⟩,⟨⟨Z506,Z4016,Z506,Z506⟩,(R Z1317 u122 122),(R (R Z2139 u41 41) u44 44),(R Z3259 u123 123)⟩,⟨⟨(R u71 Z721 71),(R Z4150 u60 60),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1448,(R u57 Z2506 57),Z3570⟩,⟨Z916,Z1565,(R (R Z2699 u100 100) u120 120),Z3786⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3839,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z964,(R Z1609 u64 64),Z2786⟩,⟨⟨Z368,Z3950,Z368,Z368⟩,(R u71 Z1156 71),(R (R (R u36 Z1824 36) u40 40) u44 44),Z3095⟩,⟨⟨Z571,(R Z4046 u126 126),Z571,Z571⟩,Z1365,(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u47 47),Z3339⟩,⟨(R Z790 u112 112),Z1485,Z2571,Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3882,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1001,Z1634,Z2817⟩,⟨⟨Z431,Z3977,Z431,Z431⟩,(R u57 Z1226 57),(R u70 Z1940 70),(R u57 Z3118 57)⟩,⟨⟨(R (R Z632 u69 69) u109 109),Z4071,(R (R Z632 u69 69) u109 109),(R (R Z632 u69 69) u109 109)⟩,Z1392,(R u48 (R u45 Z2333 45) 48),Z3413⟩,⟨Z840,Z1519,Z2618,Z3712⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3906,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1051 u69 69),(R u65 Z1681 65),(R (R u56 (R (R Z2885 u40 40) u54 54) 56) u64 64)⟩,⟨⟨Z472,Z4002,Z472,Z472⟩,Z1289,(R u71 Z2002 71),(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u70 Z679 70),Z4097,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1417,(R (R u48 (R (R Z2459 u40 40) u47 47) 48) u64 64),Z3510⟩,⟨Z886,Z1547,(R u56 (R u36 Z2653 36) 56),Z3759⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z3933 u60 60),(R u71 Z303 71),(R u71 Z303 71)⟩,Z1110,(R Z1745 u100 100),(R u121 Z2943 121)⟩,⟨⟨(R Z525 u107 107),Z4021,(R Z525 u107 107),(R Z525 u107 107)⟩,(R Z1321 u122 122),Z2145,Z3297⟩,⟨⟨(R u71 Z729 71),(R Z4155 u60 60),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1456,(R u121 Z2523 121),Z3577⟩,⟨Z929,Z1570,(R Z2722 u54 54),Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3823,(R u1 Z16 1),(R u1 Z16 1)⟩,Z942,Z1576,Z2736⟩,⟨⟨(R u71 Z312 71),Z3938,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1127 7),(R u43 (R u36 Z1754 36) 43),(R u57 Z2953 57)⟩,⟨⟨(R Z550 u44 44),(R Z4030 u126 126),(R Z550 u44 44),(R Z550 u44 44)⟩,Z1332,Z2154,Z3318⟩,⟨⟨(R u48 Z746 48),Z4161,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1466,(R u121 Z2532 121),Z3593⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3866,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z975,Z1614,(R (R Z2805 u120 120) u126 126)⟩,⟨⟨(R u65 Z399 65),Z3957,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u56 Z1176 56),(R u45 Z1869 45),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z579,Z4052,Z579,Z579⟩,(R Z1374 u123 123),(R (R (R Z2271 u100 100) u107 107) u112 112),Z3375⟩,⟨(R u1 Z802 1),Z1491,Z2583,Z3654⟩⟩,⟨⟨⟨Z162,Z3895,Z162,Z162⟩,Z1019,Z1639,Z2847⟩,⟨⟨Z448,Z3982,Z448,Z448⟩,(R u121 Z1246 121),(R u70 Z1949 70),(R u121 Z3144 121)⟩,⟨⟨(R u6 Z650 6),Z4077,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1406,(R u48 Z2343 48),Z3434⟩,⟨Z856,(R Z1533 u126 126),Z2630,Z3719⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3911,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1074 6),(R u36 Z1696 36),(R u57 Z2919 57)⟩,⟨⟨(R u43 Z481 43),(R Z4009 u60 60),(R u43 Z481 43),(R u43 Z481 43)⟩,Z1294,(R (R (R Z2063 u100 100) u112 112) u120 120),Z3245⟩,⟨⟨(R u7 Z697 7),Z4117,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1423,(R u57 Z2493 57),Z3522⟩,⟨Z897,Z1555,(R u36 Z2663 36),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,(R u65 Z23 65),(R u65 Z23 65)⟩,Z950,Z1584,Z2747⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3943,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1144 71),(R (R Z1794 u100 100) u107 107),(R Z2972 u60 60)⟩,⟨⟨Z557,Z4034,Z557,Z557⟩,Z1344,(R Z2164 u122 122),Z3322⟩,⟨(R u48 Z758 48),Z1476,(R Z2562 u54 54),Z3614⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3875,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z981,Z1622,(R u56 Z2809 56)⟩,⟨⟨(R u65 Z408 65),Z3967,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1194,Z1884,Z3105⟩,⟨⟨(R u45 Z599 45),(R Z4060 u60 60),(R u45 Z599 45),(R u45 Z599 45)⟩,Z1378,(R (R u45 (R Z2297 u41 41) 45) u47 47),Z3384⟩,⟨(R u65 Z824 65),Z1502,(R Z2591 u122 122),Z3661⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3899,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1035,(R u1 Z1653 1),(R Z2856 u120 120)⟩,⟨⟨Z457,Z3986,Z457,Z457⟩,(R u121 Z1255 121),Z1958,(R Z3181 u64 64)⟩,⟨⟨(R u70 Z667 70),Z4085,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1410,(R (R (R Z2379 u109 109) u112 112) u126 126),Z3446⟩,⟨Z866,Z1537,(R Z2644 u123 123),Z3733⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3917,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1095 70),Z1718,(R u57 Z2925 57)⟩,⟨⟨Z495,Z4013,Z495,Z495⟩,Z1303,Z2117,Z3253⟩,⟨⟨(R u71 Z714 71),Z4122,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1440,(R u57 Z2502 57),Z3566⟩,⟨Z905,Z1562,Z2682,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3833,(R u65 Z31 65),(R u65 Z31 65)⟩,Z958,Z1595,Z2751⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3947,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1152 71),(R (R (R u36 Z1820 36) u40 40) u44 44),(R u57 (R u43 Z3013 43) 57)⟩,⟨⟨Z564,Z4042,Z564,Z564⟩,Z1348,(R Z2169 u122 122),Z3333⟩,⟨Z777,Z1480,(R Z2567 u54 54),Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3879,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z993,Z1628,(R u56 Z2813 56)⟩,⟨⟨Z421,(R Z3974 u60 60),Z421,Z421⟩,Z1216,(R u6 Z1912 6),(R u57 Z3112 57)⟩,⟨⟨Z618,Z4064,Z618,Z618⟩,Z1386,(R u48 (R u45 Z2330 45) 48),Z3390⟩,⟨(R u65 Z832 65),Z1512,Z2613,Z3707⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3903,(R u6 Z260 6),(R u6 Z260 6)⟩,Z1043,(R u65 Z1675 65),(R u56 (R (R Z2882 u40 40) u54 54) 56)⟩,⟨⟨Z466,Z3990,Z466,Z466⟩,(R u121 Z1261 121),(R u71 Z1997 71),Z3211⟩,⟨⟨(R u70 Z674 70),Z4091,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1414,(R (R u48 (R (R (R Z2456 u40 40) u44 44) u47 47) 48) u64 64),Z3501⟩,⟨Z878,Z1541,(R u56 Z2648 56),Z3739⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3927,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1102 70),Z1736,(R u121 Z2940 121)⟩,⟨⟨Z512,Z4017,Z512,Z512⟩,(R Z1318 u122 122),(R (R Z2140 u41 41) u44 44),(R Z3260 u123 123)⟩,⟨⟨(R u71 Z723 71),(R Z4151 u126 126),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1450,(R u121 Z2516 121),Z3572⟩,⟨Z919,Z1566,Z2700,Z3787⟩⟩⟩,⟨⟨⟨⟨Z35,Z3840,Z35,Z35⟩,Z965,(R Z1610 u64 64),(R (R Z2800 u120 120) u126 126)⟩,⟨⟨(R u1 Z370 1),Z3951,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1163,(R (R (R u36 Z1825 36) u40 40) u44 44),Z3096⟩,⟨⟨Z574,Z4047,Z574,Z574⟩,(R Z1370 u123 123),(R (R u43 (R Z2194 u41 41) 43) u44 44),Z3341⟩,⟨(R Z791 u112 112),Z1486,Z2573,Z3637⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3883,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1002,Z1635,Z2843⟩,⟨⟨Z433,Z3978,Z433,Z433⟩,(R u57 Z1229 57),(R u70 Z1941 70),(R u57 (R u45 Z3122 45) 57)⟩,⟨⟨Z633,Z4072,Z633,Z633⟩,Z1402,(R u45 Z2335 45),Z3415⟩,⟨Z845,(R Z1529 u126 126),Z2619,Z3713⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3907,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1053 u69 69),(R u65 Z1684 65),(R u57 Z2914 57)⟩,⟨⟨Z474,Z4003,Z474,Z474⟩,Z1290,(R u71 Z2003 71),(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z682,(R Z4099 u60 60),Z682,Z682⟩,Z1418,(R (R u48 (R (R (R Z2460 u40 40) u44 44) u47 47) 48) u64 64),Z3512⟩,⟨Z889,Z1549,(R u56 Z2654 56),Z3760⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z3934 u60 60),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1113 7),Z1746,(R u121 Z2944 121)⟩,⟨⟨(R Z526 u107 107),Z4025,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1322,Z2147,(R (R (R Z3311 u112 112) u120 120) u126 126)⟩,⟨⟨(R u71 Z730 71),(R Z4156 u126 126),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1457,(R u121 Z2525 121),Z3578⟩,⟨Z931,Z1571,Z2728,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3826,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z945,Z1578,Z2739⟩,⟨⟨(R u71 Z313 71),Z3940,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1130 7),(R u43 Z1760 43),(R u57 Z2954 57)⟩,⟨⟨(R Z551 u44 44),Z4031,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1333,Z2156,Z3319⟩,⟨⟨(R u48 Z749 48),(R (R Z4165 u60 60) u126 126),(R u48 Z749 48),(R u48 Z749 48)⟩,Z1468,Z2541,Z3602⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3868,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z976,Z1615,Z2806⟩,⟨⟨(R u65 Z402 65),Z3958,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u56 Z1178 56),(R Z1875 u5 5),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z580,Z4056,Z580,Z580⟩,Z1375,(R (R Z2272 u107 107) u112 112),Z3376⟩,⟨(R u1 Z804 1),Z1494,Z2586,Z3656⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3896,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1022,(R u1 Z1644 1),Z2849⟩,⟨⟨Z450,Z3983,Z450,Z450⟩,(R u121 Z1249 121),(R u70 Z1950 70),(R u121 Z3149 121)⟩,⟨⟨(R u6 Z653 6),Z4079,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1407,(R u48 Z2345 48),Z3436⟩,⟨Z858,Z1534,Z2639,Z3721⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3912,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1089 70),(R u36 Z1704 36),(R u57 Z2920 57)⟩,⟨⟨(R u43 Z484 43),(R Z4010 u60 60),(R u43 Z484 43),(R u43 Z484 43)⟩,Z1295,(R u121 Z2098 121),Z3246⟩,⟨⟨(R u7 Z700 7),Z4118,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1426,(R u57 Z2496 57),Z3546⟩,⟨Z898,Z1558,(R u56 (R u36 Z2666 36) 56),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,Z951,Z1585,Z2748⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3944,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1146 71),(R (R Z1796 u100 100) u107 107),(R u57 Z3010 57)⟩,⟨⟨Z560,Z4035,Z560,Z560⟩,Z1345,(R Z2166 u122 122),Z3323⟩,⟨Z760,Z1477,(R Z2563 u54 54),Z3615⟩⟩,⟨⟨⟨Z88,Z3876,Z88,Z88⟩,Z984,Z1623,(R u56 Z2810 56)⟩,⟨⟨(R u65 Z409 65),Z3968,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1200,Z1890,(R u57 Z3106 57)⟩,⟨⟨(R Z601 u5 5),(R Z4061 u126 126),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1380,(R (R u45 (R Z2299 u41 41) 45) u47 47),Z3385⟩,⟨(R u65 Z826 65),Z1508,(R Z2592 u122 122),Z3663⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3900,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1037,(R u1 Z1659 1),(R Z2857 u120 120)⟩,⟨⟨Z459,Z3987,Z459,Z459⟩,(R u121 Z1257 121),(R u7 Z1971 7),(R (R Z3182 u54 54) u64 64)⟩,⟨⟨(R u70 Z668 70),(R Z4087 u60 60),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1411,(R (R (R Z2429 u107 107) u109 109) u112 112),Z3463⟩,⟨Z873,Z1538,(R Z2645 u123 123),Z3735⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3918,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1097 70),Z1724,(R u57 Z2927 57)⟩,⟨⟨Z501,Z4014,Z501,Z501⟩,Z1307,Z2137,Z3257⟩,⟨⟨(R u71 Z717 71),Z4147,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1442,(R u57 Z2503 57),Z3568⟩,⟨Z907,Z1563,Z2688,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3835,(R u65 Z32 65),(R u65 Z32 65)⟩,Z962,Z1604,Z2752⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3948,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1153 71),(R (R (R u36 Z1821 36) u40 40) u44 44),(R u57 Z3014 57)⟩,⟨⟨Z566,Z4043,Z566,Z566⟩,Z1356,(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u47 47),Z3335⟩,⟨(R Z787 u112 112),Z1481,Z2568,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3880,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z998,Z1629,(R u56 Z2814 56)⟩,⟨⟨Z424,(R Z3975 u126 126),Z424,Z424⟩,(R u57 Z1220 57),(R u6 Z1923 6),(R u57 Z3116 57)⟩,⟨⟨(R (R Z628 u69 69) u109 109),Z4066,(R (R Z628 u69 69) u109 109),(R (R Z628 u69 69) u109 109)⟩,Z1387,(R u48 (R u45 Z2331 45) 48),Z3407⟩,⟨(R u65 Z834 65),Z1513,Z2615,Z3708⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3904,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1045,(R u65 Z1676 65),(R (R u56 (R (R Z2883 u40 40) u54 54) 56) u64 64)⟩,⟨⟨Z468,Z3993,Z468,Z468⟩,Z1263,(R u71 Z1999 71),(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u70 Z676 70),Z4095,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1415,(R u48 (R (R (R Z2457 u40 40) u44 44) u47 47) 48),Z3508⟩,⟨Z880,Z1545,(R u36 Z2650 36),Z3756⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3928,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1103 70),(R Z1741 u100 100),(R u121 Z2941 121)⟩,⟨⟨(R Z522 u107 107),Z4018,(R Z522 u107 107),(R Z522 u107 107)⟩,(R Z1319 u122 122),(R (R Z2141 u41 41) u44 44),(R Z3262 u123 123)⟩,⟨⟨(R u71 Z726 71),Z4152,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1451,(R u121 Z2519 121),Z3574⟩,⟨Z926,Z1567,Z2712,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3847,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z972,(R Z1611 u64 64),(R (R Z2801 u120 120) u126 126)⟩,⟨⟨(R u1 Z373 1),Z3952,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1168,Z1852,Z3097⟩,⟨⟨Z575,Z4048,Z575,Z575⟩,(R Z1371 u123 123),(R (R (R u43 Z2195 43) u44 44) u47 47),Z3351⟩,⟨Z792,Z1487,Z2577,Z3641⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3884,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1003,Z1636,Z2844⟩,⟨⟨Z437,Z3979,Z437,Z437⟩,(R u57 Z1231 57),(R u70 Z1944 70),(R u57 Z3123 57)⟩,⟨⟨(R u6 Z638 6),(R Z4074 u60 60),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1403,(R u48 Z2340 48),Z3427⟩,⟨Z847,(R Z1530 u126 126),Z2624,Z3715⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3908,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1054 u69 69),Z1687,(R u57 Z2915 57)⟩,⟨⟨Z477,Z4004,Z477,Z477⟩,Z1291,(R u71 Z2004 71),(R (R Z3236 u47 47) u64 64)⟩,⟨⟨Z686,(R Z4100 u126 126),Z686,Z686⟩,Z1419,(R (R u48 (R (R Z2461 u40 40) u44 44) 48) u64 64),Z3514⟩,⟨Z892,Z1550,(R u36 Z2657 36),Z3761⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z3935 u126 126),(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1116 7),(R u43 (R u36 Z1748 36) 43),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z527,Z4026,Z527,Z527⟩,Z1323,Z2148,(R (R (R Z3314 u112 112) u120 120) u126 126)⟩,⟨⟨(R u71 Z732 71),Z4157,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1459,(R u121 Z2528 121),Z3579⟩,⟨Z933,Z1572,Z2729,Z3803⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
