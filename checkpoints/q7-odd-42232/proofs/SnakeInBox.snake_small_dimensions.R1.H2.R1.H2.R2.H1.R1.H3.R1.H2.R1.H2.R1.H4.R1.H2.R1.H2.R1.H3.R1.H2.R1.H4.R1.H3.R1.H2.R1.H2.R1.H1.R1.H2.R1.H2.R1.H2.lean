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
private def s2176899 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391845) (lf 155653) (lf 155653)) (lf 88859811084653856798556166) (lf 9371810785588751548590) (lf 130307900334251)) (node (node (lf 1695903) (lf 15435874309) (lf 1695903) (lf 1695903)) (lf 15906218149) (lf 180326886850628) (lf 1859795)) (node (node (lf 819742003801809030) (lf 128653061865496) (lf 819742003801809030) (lf 819742003801809030)) (lf 101716973740197) (lf 990909030104334484) (lf 17249067201)) (node (lf 12819095707) (lf 94905178115550791936065562) (lf 130307766132963) (lf 3211569))) (node (node (node (lf 73733) (lf 3285391) (lf 73733) (lf 73733)) (lf 31339370061861) (lf 141300197695649) (lf 15906676941)) (node (node (lf 10403094675) (lf 12214255623) (lf 10403094675) (lf 10403094675)) (lf 11745452199) (lf 128656552321218) (lf 136904835801273)) (node (node (lf 119309428007061) (lf 116560312827956) (lf 119309428007061) (lf 119309428007061)) (lf 93696104703966975552176150) (lf 1558312547454107674) (lf 3547567)) (node (lf 1335331) (lf 33539064504365) (lf 61029808365607) (lf 3391803))) (node (node (node (lf 1630343) (lf 3219847) (lf 1630343) (lf 1630343)) (lf 8560118005452542083208) (lf 13624729795) (lf 140203773485287)) (node (node (lf 46732801187861) (lf 17046683655) (lf 46732801187861) (lf 46732801187861)) (lf 797232803100295312) (lf 1504262753983479878) (lf 17114816747)) (node (node (lf 102265185853586) (lf 125356808634426) (lf 102265185853586) (lf 102265185853586)) (lf 106115288719541) (lf 23623073824) (lf 3227925)) (node (lf 1351717) (lf 12953559213) (lf 1044962122311188646) (lf 3457353))) (node (node (node (lf 1679493) (lf 10200743941) (lf 1679493) (lf 1679493)) (lf 129205167022243) (lf 125907840311491) (lf 202317522337840)) (node (node (lf 1237015) (lf 15435874321) (lf 1237015) (lf 1237015)) (lf 12148170899) (lf 1531274456545656852) (lf 2089087)) (node (node (lf 12684861589) (lf 126459138850916) (lf 12684861589) (lf 12684861589)) (lf 106115288604825) (lf 15369789635) (lf 3244321)) (node (lf 125906229502117) (lf 106115691405487) (lf 136904835915945) (lf 3473751)))) (node (node (node (node (lf 9518817198302440767492) (lf 3539301) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005338443943) (lf 9371806279240076607646) (lf 129207851638955)) (node (node (lf 401425) (lf 2031621) (lf 401425) (lf 401425)) (lf 3288719403) (lf 180326886834184) (lf 7852564565)) (node (node (lf 18143619768329) (lf 100066832859176) (lf 18143619768329) (lf 18143619768329)) (lf 99517816152213) (lf 22951804950) (lf 3162371)) (node (lf 14966841503) (lf 103916399648939) (lf 130307497681061) (lf 3424565))) (node (node (node (lf 1122437) (lf 3457393) (lf 1122437) (lf 1122437)) (lf 89464347826477860678565896) (lf 9445602264933595480224) (lf 7449960551)) (node (node (lf 12013723795) (lf 1572871) (lf 12013723795) (lf 12013723795)) (lf 16040452263) (lf 13758980293) (lf 136904768684216)) (node (node (lf 7969822190145161576584) (lf 16644472884) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015642742935) (lf 761933) (lf 3244301)) (node (lf 6644097059) (lf 106115557187765) (lf 108203214755541699262988326) (lf 3195197))) (node (node (node (lf 237585) (lf 3408255) (lf 237585) (lf 237585)) (lf 32438747504683) (lf 15235375299) (lf 140203773485231)) (node (node (lf 99516339626131) (lf 11275477032) (lf 99516339626131) (lf 99516339626131)) (lf 3691421747) (lf 16040714443) (lf 17249034461)) (node (node (lf 2214830101) (lf 139650460008506) (lf 2214830101) (lf 2214830101)) (lf 106115288719529) (lf 1859683) (lf 3277079)) (node (lf 29140078370853) (lf 7084401006900703232156) (lf 7047274597) (lf 3244363))) (node (node (node (lf 918828892453732484) (lf 12080021509) (lf 918828892453732484) (lf 918828892453732484)) (lf 3288703019) (lf 1026932878448541828) (lf 958563)) (node (node (lf 30238650343447) (lf 2031633) (lf 30238650343447) (lf 30238650343447)) (lf 12550824099) (lf 119311307530437) (lf 1720444884832075838)) (node (node (lf 1302559) (lf 128658296356966) (lf 1302559) (lf 1302559)) (lf 7084382990303170461848) (lf 15504007331) (lf 3211559)) (node (lf 8412526040113556504708) (lf 106115691372703) (lf 136355080077480) (lf 3391835)))) (node (node (node (node (lf 1204359) (lf 3457383) (lf 1204359) (lf 1204359)) (lf 127005875364007) (lf 106115691389089) (lf 9224444023324234301610)) (node (node (lf 1712273) (lf 1105937) (lf 1712273) (lf 1712273)) (lf 4228243495) (lf 7181295691) (lf 1040503)) (node (node (lf 10330428900450345582600) (lf 125355600674856) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 846777897163571348) (lf 188024407769110) (lf 3227907)) (node (lf 2214830105) (lf 102816351084699) (lf 128108474179749) (lf 3359031))) (node (node (node (lf 1105927) (lf 3391859) (lf 1105927) (lf 1105927)) (lf 128104447402149) (lf 4765294659) (lf 8523735143)) (node (node (lf 7748434236364146507923) (lf 15301640199) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 26941189365801) (lf 14832738501) (lf 1040507)) (node (node (lf 3959676955) (lf 116560447045686) (lf 3959676955) (lf 3959676955)) (lf 855785096552431766) (lf 14832804045) (lf 3162383)) (node (lf 11476967587) (lf 103916399665325) (lf 128108608643239) (lf 3277119))) (node (node (node (lf 368645) (lf 57349) (lf 368645) (lf 368645)) (lf 10994520702001000833058) (lf 6778560579) (lf 1144045712696983726)) (node (node (lf 117108525703317) (lf 12482723857) (lf 117108525703317) (lf 117108525703317)) (lf 3959873587) (lf 8781650092566125297862) (lf 17248919741)) (node (node (lf 6241624093) (lf 15705047146) (lf 6241624093) (lf 6241624093)) (lf 136901614297257) (lf 6778806307) (lf 3490073)) (node (lf 99517145063587) (lf 69823216705591) (lf 7047274537) (lf 3391829))) (node (node (node (lf 9961593105864873607174) (lf 12482723845) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879686315) (lf 647239) (lf 974899)) (node (node (lf 3691175955) (lf 92369177608216) (lf 3691175955) (lf 3691175955)) (lf 33538930286629) (lf 117112149942421) (lf 141304358887615)) (node (node (lf 2080595991) (lf 139653681234026) (lf 2080595991) (lf 2080595991)) (lf 1531963) (lf 1876069) (lf 3424553)) (node (lf 30239321546787) (lf 105015911309487) (lf 13355992209000575549482) (lf 3318163)))) (node (node (node (node (lf 1597587) (lf 3391851) (lf 1597587) (lf 1597587)) (lf 1384489) (lf 141300197744801) (lf 130307900350669)) (node (node (lf 1812127763) (lf 11274616839) (lf 1812127763) (lf 1812127763)) (lf 11879702699) (lf 129206375243971) (lf 974903)) (node (node (lf 119307817394327) (lf 139649252048936) (lf 119307817394327) (lf 119307817394327)) (lf 1499191) (lf 16644776088) (lf 3416479)) (node (lf 106113677893785) (lf 9224227824150619963546) (lf 1044961022799544484) (lf 3506487))) (node (node (node (lf 581639) (lf 3539315) (lf 581639) (lf 581639)) (lf 128105521160357) (lf 13356277955) (lf 69826438324327)) (node (node (lf 46732801122323) (lf 15704342535) (lf 46732801122323) (lf 46732801122323)) (lf 11215841098488869093392) (lf 1695823) (lf 1007675)) (node (node (lf 102814874558611) (lf 16644489270) (lf 102814874558611) (lf 102814874558611)) (lf 31339772813337) (lf 14966964382) (lf 3326223)) (node (lf 12013854883) (lf 12685107357) (lf 131407143526567) (lf 3342661))) (node (node (node (lf 1417361) (lf 139269) (lf 1417361) (lf 1417361)) (lf 129204227498147) (lf 6778691653) (lf 24696963176)) (node (node (lf 7822122132367603810436) (lf 14227767313) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3959840787) (lf 14295916691) (lf 140754267504828)) (node (node (lf 14832345243) (lf 126458065109076) (lf 14832345243) (lf 14832345243)) (lf 136902151184565) (lf 7181459523) (lf 3440927)) (node (lf 125906229436579) (lf 69823216672799) (lf 7047258153) (lf 3539285))) (node (node (node (lf 1302663) (lf 14227767301) (lf 1302663) (lf 1302663)) (lf 11879686309) (lf 127007486173379) (lf 13651140118578578866226)) (node (node (lf 100615985504407) (lf 12886147096) (lf 100615985504407) (lf 100615985504407)) (lf 93091568007182266614972436) (lf 121510330671253) (lf 1153061709118423230)) (node (lf 10805829783) (lf 32439015923739) (lf 13134550210374361710628) (lf 3244331)) (node (lf 56628540153895) (lf 140200551866527) (lf 131407546245347) (lf 3473761))))) (node (node (node (node (node (lf 286725) (lf 3424613) (lf 286725) (lf 286725)) (lf 100616656707747) (lf 9371810785588751548574) (lf 130307900137643)) (node (node (lf 1695919) (lf 15436128358) (lf 1695919) (lf 1695919)) (lf 15906349229) (lf 180324605132808) (lf 1859763)) (node (node (lf 819742003734659206) (lf 16644243480) (lf 819742003734659206) (lf 819742003734659206)) (lf 101716973740181) (lf 990910679573102740) (lf 141304358969537)) (node (lf 14966579355) (lf 94905178124557991190806554) (lf 128108474425541) (lf 3244337))) (node (node (node (lf 172037) (lf 3375473) (lf 172037) (lf 172037)) (lf 31338833158153) (lf 7121298999747529801888) (lf 15906676909)) (node (node (lf 12013707411) (lf 12214919222) (lf 12013707411) (lf 12013707411)) (lf 12819226795) (lf 1679437) (lf 140754200363224)) (node (node (lf 6789122479188201341064) (lf 125356405981236) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 93696104730988573316399126) (lf 190223699492890) (lf 3383707)) (node (lf 2617548835) (lf 33539064504349) (lf 108203214782563847118798918) (lf 3440955))) (node (node (node (lf 2751668233) (lf 3416479) (lf 2751668233) (lf 2751668233)) (lf 8560118009301034123400) (lf 14161600707) (lf 131407411994831)) (node (node (lf 83418980732527781374738436) (lf 17046757502) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 864788446912544912) (lf 14027448519) (lf 17114816699)) (node (node (lf 1286173) (lf 126456320278586) (lf 1286173) (lf 1286173)) (lf 101717107974313) (lf 23623073824) (lf 3277077)) (node (lf 29139809902627) (lf 12953559197) (lf 1071984270166769830) (lf 3490121))) (node (node (node (lf 1417373) (lf 10201636888) (lf 1417373) (lf 1417373)) (lf 837765199746654370) (lf 125908377182403) (lf 24696913968)) (node (node (lf 17044108140563) (lf 15436226662) (lf 17044108140563) (lf 17044108140563)) (lf 12550856883) (lf 1531287651155091476) (lf 1720444884832141422)) (node (node (lf 14832345237) (lf 128658162139236) (lf 14832345237) (lf 14832345237)) (lf 136902151184553) (lf 15369789603) (lf 3277089)) (node (lf 6641602578041397330052) (lf 106115691405471) (lf 136904835899561) (lf 3490135)))) (node (node (node (node (lf 1204357) (lf 3359079) (lf 1204357) (lf 1204357)) (lf 127005875314855) (lf 106115691421881) (lf 9224444023324234498250)) (node (node (lf 1187977) (lf 2031749) (lf 1187977) (lf 1187977)) (lf 3288719399) (lf 1663051) (lf 7852564533)) (node (node (lf 31338296188951) (lf 102265856147496) (lf 31338296188951) (lf 31338296188951)) (lf 103916265447573) (lf 22952198166) (lf 3187075)) (node (lf 8191210140627843104918) (lf 105015911276715) (lf 125909316706469) (lf 3473717))) (node (node (node (lf 1220741) (lf 3482023) (lf 1220741) (lf 1220741)) (lf 97318121824421) (lf 9445602264933327044768) (lf 8523735147)) (node (node (lf 14161207443) (lf 1572999) (lf 14161207443) (lf 14161207443)) (lf 16040583343) (lf 14832738507) (lf 1153058409375531192)) (node (node (lf 7969822190145161560200) (lf 139650057355316) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 855785096552530086) (lf 761885) (lf 3260685)) (node (lf 6644129827) (lf 106115557187757) (lf 108203214782563847118569510) (lf 3277117))) (node (node (node (lf 368657) (lf 3441023) (lf 368657) (lf 368657)) (lf 58827831877675) (lf 8338874188302428700867) (lf 140203773452495)) (node (node (lf 117108525670547) (lf 12080021521) (lf 117108525670547) (lf 117108525670547)) (lf 3959857203) (lf 14966972615) (lf 17249034429)) (node (node (lf 6241394717) (lf 14228652116) (lf 6241394717) (lf 6241394717)) (lf 106115288719513) (lf 6913040483) (lf 3375385)) (node (lf 55528357437477) (lf 1564735) (lf 7047274597) (lf 3342667))) (node (node (node (lf 253969) (lf 12080685108) (lf 253969) (lf 253969)) (lf 3288703013) (lf 1026937276964839556) (lf 958515)) (node (node (lf 2080579607) (lf 2031761) (lf 2080579607) (lf 2080579607)) (lf 12550824083) (lf 119311307530389) (lf 1720444884563640382)) (node (node (lf 2214846491) (lf 16644882534) (lf 2214846491) (lf 2214846491)) (lf 9150449853405433594024) (lf 15772442819) (lf 3227943)) (node (lf 8412526040113757855876) (lf 140200686117047) (lf 1925227) (lf 3440987)))) (node (node (node (node (lf 1335431) (lf 3506535) (lf 1335431) (lf 1335431)) (lf 6715398561535624495238) (lf 141300197744825) (lf 9224435015574619766954)) (node (node (lf 1204243) (lf 1187975) (lf 1204243) (lf 1204243)) (lf 7449468967) (lf 7181262915) (lf 8523800631)) (node (node (lf 88520954929301) (lf 126455112319016) (lf 88520954929301) (lf 88520954929301)) (lf 828761849185206420) (lf 136903762026649) (lf 3252619)) (node (lf 10625473221738958618640) (lf 7010609527555859234970) (lf 130307497435301) (lf 3408183))) (node (node (node (lf 73735) (lf 3424627) (lf 73735) (lf 73735)) (lf 128104984289447) (lf 6644342851) (lf 7449927727)) (node (node (lf 1220629) (lf 15301927012) (lf 1220629) (lf 1220629)) (lf 3288719405) (lf 15906480325) (lf 8523833403)) (node (node (lf 3959644179) (lf 125356540198966) (lf 3959644179) (lf 3959644179)) (lf 855784546461073558) (lf 14832803997) (lf 3211535)) (node (lf 12013838499) (lf 103916399665309) (lf 131407277777095) (lf 3350935))) (node (node (node (lf 630829) (lf 1105925) (lf 630829) (lf 630829)) (lf 102816082665643) (lf 55531042021443) (lf 1076488969238724782)) (node (node (lf 117110136316053) (lf 12483436602) (lf 117110136316053) (lf 117110136316053)) (lf 3691405347) (lf 14027440272) (lf 17248788669)) (node (node (lf 10805813403) (lf 2031808) (lf 10805813403) (lf 10805813403)) (lf 136901614297241) (lf 7181492323) (lf 3522841)) (node (lf 125905424130211) (lf 69823216705583) (lf 7047274537) (lf 3424597))) (node (node (node (lf 1302673) (lf 12483338298) (lf 1302673) (lf 1302673)) (lf 11611234469) (lf 843847) (lf 1007715)) (node (node (lf 3691241495) (lf 98966247473176) (lf 3691241495) (lf 3691241495)) (lf 93089501971846011145191444) (lf 121510599237829) (lf 140203773386943)) (node (node (lf 4228112407) (lf 17047683198) (lf 4228112407) (lf 4228112407)) (lf 34638710399019) (lf 64328208785445) (lf 3457321)) (node (lf 56627600613411) (lf 105015911309471) (lf 13355938164155175485482) (lf 3375457)))) (node (node (node (node (lf 1597603) (lf 3441003) (lf 1597603) (lf 1597603)) (lf 26940786663461) (lf 141300197728441) (lf 130307900350637)) (node (node (lf 3422773267) (lf 11275395112) (lf 3422773267) (lf 3422773267)) (lf 11879702695) (lf 129206509461699) (lf 141303956185305)) (node (node (lf 119307280507017) (lf 100067638165556) (lf 119307280507017) (lf 119307280507017)) (lf 34638441930775) (lf 6241738779) (lf 3449251)) (node (lf 725166411895472272) (lf 9224218816401005428890) (lf 1062975421309026468) (lf 3522871))) (node (node (node (lf 1122439) (lf 3252619) (lf 1122439) (lf 1122439)) (lf 128104447385737) (lf 13624713411) (lf 69826438324271)) (node (node (lf 29139004497941) (lf 15704580202) (lf 29139004497941) (lf 29139004497941)) (lf 97318524526761) (lf 5302214727) (lf 2089211)) (node (node (lf 102815008776339) (lf 139650191573046) (lf 102815008776339) (lf 102815008776339)) (lf 31339772715033) (lf 17047478430) (lf 3424531)) (node (lf 15235080355) (lf 106115557138605) (lf 131407143297191) (lf 3375433))) (node (node (node (lf 1679505) (lf 1187845) (lf 1679505) (lf 1679505)) (lf 129205167038635) (lf 55531042086981) (lf 202317522337840)) (node (node (lf 7822230218758660702340) (lf 14228267092) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12282405043) (lf 116562394103954) (lf 140754267373756)) (node (node (lf 10805813397) (lf 128657088397396) (lf 10805813397) (lf 10805813397)) (lf 101716973658265) (lf 7181459491) (lf 3522847)) (node (lf 99517413531813) (lf 11732412989545260630046) (lf 860201) (lf 3359063))) (node (node (node (lf 1433735) (lf 14228168788) (lf 1433735) (lf 1433735)) (lf 12685025453) (lf 113263053914246) (lf 2056419)) (node (node (lf 100615985488019) (lf 116558433779736) (lf 100615985488019) (lf 100615985488019)) (lf 93091568025196665124454420) (lf 990910679573217476) (lf 1153061708313116862)) (node (lf 12819112095) (lf 67623924883483) (lf 107598678058756990325784612) (lf 3260715)) (node (lf 56628540137507) (lf 140200551833775) (lf 138004750246123) (lf 3490145))))) (node (node (node (node (node (lf 286739) (lf 3457381) (lf 286739) (lf 286739)) (lf 127004935774371) (lf 9371810785588751483038) (lf 131407411962027)) (node (node (lf 927837191354318982) (lf 15704342533) (lf 927837191354318982) (lf 927837191354318982)) (lf 8707709976289488486564) (lf 1477237857080344584) (lf 1728691)) (node (node (lf 1253401) (lf 139648178307096) (lf 1253401) (lf 1253401)) (lf 103915996995749) (lf 7986536471) (lf 17249018049)) (node (lf 12819095703) (lf 105016045559987) (lf 128108474425509) (lf 3375413))) (node (node (node (lf 303109) (lf 3408241) (lf 303109) (lf 303109)) (lf 89462576903014139050622984) (lf 9445602264933595545776) (lf 1067481769849749676)) (node (node (lf 14161191059) (lf 12482723847) (lf 14161191059) (lf 14161191059)) (lf 16040452267) (lf 5167996997) (lf 140754200363192)) (node (node (lf 7969714099905612644488) (lf 126455917625396) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107957927) (lf 1810525) (lf 3178765)) (node (lf 2886000675) (lf 1423171021246398492) (lf 108203214782563847118798886) (lf 3522875))) (node (node (node (lf 684626317392527492) (lf 3359103) (lf 684626317392527492) (lf 684626317392527492)) (lf 8560118009301034107016) (lf 15235342531) (lf 131407411994799)) (node (node (lf 99516071190675) (lf 10201735192) (lf 99516071190675) (lf 99516071190675)) (lf 864788446912512144) (lf 13893198023) (lf 16846250171)) (node (node (lf 2214830107) (lf 128655343566906) (lf 2214830107) (lf 2214830107)) (lf 101717107974297) (lf 2883616) (lf 3162391)) (node (lf 55528088969251) (lf 12685058221) (lf 1071983720075411622) (lf 3162443))) (node (node (node (lf 1679517) (lf 11274616837) (lf 1679517) (lf 1679517)) (lf 1053937981860438178) (lf 125908377247941) (lf 974965)) (node (node (lf 30238247673875) (lf 15704342545) (lf 30238247673875) (lf 30238247673875)) (lf 12282388643) (lf 1531287650685190164) (lf 14093884496544902529086)) (node (node (lf 14832607389) (lf 16644866148) (lf 14832607389) (lf 14832607389)) (lf 136902151184537) (lf 15772475619) (lf 3359011)) (node (lf 8412490009117514285188) (lf 140200686117051) (lf 128108541542568) (lf 3539287)))) (node (node (node (node (lf 1335429) (lf 3408231) (lf 1335429) (lf 1335429)) (lf 127005338427555) (lf 106115691421857) (lf 9224444023324234498218)) (node (node (lf 1319057) (lf 17046683653) (lf 1319057) (lf 1319057)) (lf 4228259887) (lf 5167996995) (lf 7852433461)) (node (node (lf 10330428896601853558792) (lf 12886278184) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 103915996881045) (lf 188024407769110) (lf 3195139)) (node (lf 1318945) (lf 105015911276699) (lf 130307766132933) (lf 3506485))) (node (node (node (lf 1351813) (lf 3506545) (lf 1351813) (lf 1351813)) (lf 101716168335525) (lf 9445602263833815416992) (lf 7449960527)) (node (node (lf 12013756563) (lf 14227767303) (lf 12013756563) (lf 12013756563)) (lf 8781505959783715651750) (lf 15906480331) (lf 2056315)) (node (node (lf 1269787) (lf 102266795671606) (lf 1269787) (lf 1269787)) (lf 855785096552530070) (lf 6241820749) (lf 3293453)) (node (lf 87650737709102135901454371) (lf 106115557187741) (lf 108203214782563297027211302) (lf 3309885))) (node (node (node (lf 630801) (lf 3473791) (lf 630801) (lf 630801)) (lf 58827831894059) (lf 1613893) (lf 140203773452463)) (node (node (lf 117110136283283) (lf 12080783412) (lf 117110136283283) (lf 117110136283283)) (lf 3557187619) (lf 16040714439) (lf 16846266589)) (node (node (lf 4093878293) (lf 15302393956) (lf 4093878293) (lf 4093878293)) (lf 136902151184567) (lf 7181475939) (lf 3408153)) (node (lf 55528894308389) (lf 34638576148527) (lf 57731273498665) (lf 3457359))) (node (node (node (lf 385041) (lf 12214255621) (lf 385041) (lf 385041)) (lf 4094042157) (lf 1630279) (lf 1007735)) (node (node (lf 3691192343) (lf 17046683665) (lf 3691192343) (lf 3691192343)) (lf 6863008549520194945170) (lf 121510330785989) (lf 14093884496544902529086)) (node (node (lf 2214846487) (lf 139653412798566) (lf 2214846487) (lf 2214846487)) (lf 9150449853405433495704) (lf 15772442787) (lf 3375401)) (node (lf 1368103) (lf 140200686117039) (lf 61030076801099) (lf 3490139)))) (node (node (node (node (lf 1597575) (lf 3539303) (lf 1597575) (lf 1597575)) (lf 8486285992611741450374) (lf 106115691323553) (lf 9224444022773874507946)) (node (node (lf 1543675923) (lf 10200743943) (lf 1543675923) (lf 1543675923)) (lf 7449600047) (lf 12175328513094859710530) (lf 974951)) (node (node (lf 84122774184073) (lf 128654135607336) (lf 84122774184073) (lf 84122774184073)) (lf 846776247694688404) (lf 16644776148) (lf 3260675)) (node (lf 106113677910173) (lf 9224227824150620029098) (lf 1062977070778040516) (lf 3424567))) (node (node (node (lf 188423) (lf 3473779) (lf 188423) (lf 188423)) (lf 97318121808009) (lf 5033746499) (lf 8523735119)) (node (node (lf 29138736029715) (lf 15435874311) (lf 29138736029715) (lf 29138736029715)) (lf 3288719401) (lf 15906611405) (lf 1007723)) (node (node (lf 10404224882845128286226) (lf 126456051843126) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1515577) (lf 121510263619740) (lf 3244303)) (node (lf 15235063971) (lf 12685107381) (lf 131407277777063) (lf 3547567))) (node (node (node (lf 9887797121271134814212) (lf 1089543) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 129204361732267) (lf 5704884293) (lf 1144045712696787118)) (node (node (lf 117110136348821) (lf 1572881) (lf 117110136348821) (lf 117110136348821)) (lf 3691405331) (lf 14027423888) (lf 15906611389)) (node (node (lf 10537361557) (lf 17047224446) (lf 10537361557) (lf 10537361557)) (lf 106115288703145) (lf 6913024067) (lf 3195163)) (node (lf 99517413499043) (lf 69823216705567) (lf 860261) (lf 3473749))) (node (node (node (lf 1433745) (lf 1572869) (lf 1433745) (lf 1433745)) (lf 12684992683) (lf 6912794691) (lf 1007667)) (node (node (lf 84022336846697872777953286) (lf 100065759117336) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 93091568025198314593337380) (lf 121510599237781) (lf 1153061709118554334)) (node (lf 10551816850933027127318) (lf 34638710399003) (lf 13134604255219359170628) (lf 3506473)) (node (lf 30239724216359) (lf 140200551866551) (lf 13355992209000575352874) (lf 3408225)))) (node (node (node (node (lf 873787397950718084) (lf 3457387) (lf 873787397950718084) (lf 873787397950718084)) (lf 26940786663433) (lf 141300197728433) (lf 15906726093)) (node (node (lf 10109040946669330530323) (lf 12080021511) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 12819243183) (lf 113263389532354) (lf 141303956185273)) (node (node (lf 88520954912905) (lf 102266661453876) (lf 88520954912905) (lf 88520954912905)) (lf 93696104730989123407855654) (lf 190223699640394) (lf 3482023)) (node (lf 864779649745649808) (lf 9224227823600260169882) (lf 1062977070777794724) (lf 3227961))) (node (node (node (lf 1237127) (lf 3449251) (lf 1237127) (lf 1237127)) (lf 6789194545579406164104) (lf 14161584323) (lf 69826438291535)) (node (node (lf 46731190542357) (lf 2031623) (lf 46731190542357) (lf 46731190542357)) (lf 106114751783081) (lf 7449731147) (lf 2056427)) (node (node (lf 86871888846994) (lf 12886425658) (lf 86871888846994) (lf 86871888846994)) (lf 31339638497305) (lf 2883676) (lf 3178773)) (node (lf 12013887651) (lf 106115557138589) (lf 1071984270166999238) (lf 3408201))) (node (node (node (lf 1286277) (lf 1089553) (lf 1286277) (lf 1286277)) (lf 129204361715875) (lf 97926681115943859833552900) (lf 202317522337840)) (node (node (lf 7822230220957683957892) (lf 15301640209) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12550840499) (lf 1744981) (lf 137454792966332)) (node (node (lf 12684894365) (lf 16644735060) (lf 12684894365) (lf 12684894365)) (lf 136901614280873) (lf 15504023779) (lf 3178785)) (node (lf 125905692598437) (lf 11732696719070832476190) (lf 136904835916005) (lf 3408215))) (node (node (node (lf 1695879) (lf 15301640197) (lf 1695879) (lf 1695879)) (lf 15906250925) (lf 126457193447558) (lf 2056403)) (node (node (lf 711652314142883974) (lf 125354526933016) (lf 711652314142883974) (lf 711652314142883974)) (lf 93091568025198314593222676) (lf 990910679573217428) (lf 1148555359906676926)) (node (lf 14966595743) (lf 94905178124558541550665770) (lf 13134604253569890156580) (lf 3457327)) (node (lf 56628540203047) (lf 140200551833759) (lf 131407546245323) (lf 3514795))))) (node (node (node (node (node (lf 548883) (lf 3506533) (lf 548883) (lf 548883)) (lf 100617059377319) (lf 9371810785588483047582) (lf 131407411765419)) (node (node (lf 270353) (lf 15704563818) (lf 270353) (lf 270353)) (lf 1433647) (lf 180326886850568) (lf 137454121795762)) (node (node (lf 18143619768341) (lf 98967321215016) (lf 18143619768341) (lf 18143619768341)) (lf 103915996995733) (lf 22952198214) (lf 141304291852480)) (node (lf 14966579351) (lf 105016045559979) (lf 130307497681093) (lf 3391797))) (node (node (node (lf 565253) (lf 3441009) (lf 565253) (lf 565253)) (lf 89464347826474012186542088) (lf 9445602264933595545760) (lf 1957999)) (node (node (lf 10403111059) (lf 12483354682) (lf 10403111059) (lf 10403111059)) (lf 12819226791) (lf 6241755211) (lf 140754200232120)) (node (node (lf 7969822186296669536392) (lf 128654940913716) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015777091751) (lf 761941) (lf 3195149)) (node (lf 3422871587) (lf 1423171020843745308) (lf 108202919607636519910162470) (lf 3178813))) (node (node (node (lf 756683911430455428) (lf 3383707) (lf 756683911430455428) (lf 756683911430455428)) (lf 1400875) (lf 14161633475) (lf 140203773485263)) (node (node (lf 117108257235091) (lf 11274616849) (lf 117108257235091) (lf 117108257235091)) (lf 1466419) (lf 14966972619) (lf 17249034477)) (node (node (lf 1946378261) (lf 16644522042) (lf 1946378261) (lf 1946378261)) (lf 136901614297269) (lf 23623073824) (lf 3211543)) (node (lf 55528894275619) (lf 12685058205) (lf 1908841) (lf 3195211))) (node (node (node (lf 1679533) (lf 11275378728) (lf 1679533) (lf 1679533)) (lf 1417261) (lf 954875284410613892) (lf 1007733)) (node (node (lf 1677910035) (lf 15704662122) (lf 1677910035) (lf 1677910035)) (lf 12282388627) (lf 121510599237843) (lf 1720444884832141374)) (node (node (lf 8117414157133615939732) (lf 139653278580836) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614182553) (lf 15504007363) (lf 3162407)) (node (lf 8412526037914533249156) (lf 106115691372719) (lf 136355080093864) (lf 3359067)))) (node (node (node (node (lf 1597573) (lf 3424615) (lf 1597573) (lf 1597573)) (lf 127005875298467) (lf 141300197744829) (lf 8781713157805590528170)) (node (node (lf 1450129) (lf 17046741118) (lf 1450129) (lf 1450129)) (lf 3154468903) (lf 7181279307) (lf 8523800679)) (node (node (lf 10330428900450345598984) (lf 116559507521576) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 846777897163571364) (lf 188024407769110) (lf 3219847)) (node (lf 2214846489) (lf 105015911211163) (lf 130307766132901) (lf 3522869))) (node (node (node (lf 1613957) (lf 3359091) (lf 1613957) (lf 1613957)) (lf 92919941079177) (lf 1597507) (lf 7449960495)) (node (node (lf 14161240211) (lf 14228185172) (lf 14161240211) (lf 14161240211)) (lf 1450033) (lf 14027432133) (lf 8523833451)) (node (node (lf 3959660571) (lf 12886392886) (lf 3959660571) (lf 3959660571)) (lf 828762948696850582) (lf 6241820701) (lf 3326221)) (node (lf 11208532131) (lf 12953559227) (lf 131407277777123) (lf 3244351))) (node (node (node (lf 237573) (lf 3506559) (lf 237573) (lf 237573)) (lf 58827831861283) (lf 5704818755) (lf 1144045712696983758)) (node (node (lf 99516339658901) (lf 12215001142) (lf 99516339658901) (lf 99516339658901)) (lf 3557187603) (lf 16040845519) (lf 17248919773)) (node (node (lf 6241361941) (lf 15436611686) (lf 6241361941) (lf 6241361941)) (lf 101717107875993) (lf 6778806339) (lf 3473689)) (node (lf 55528894341157) (lf 34638576148511) (lf 860263) (lf 3375445))) (node (node (node (lf 647185) (lf 12214902838) (lf 647185) (lf 647185)) (lf 4094009381) (lf 581699) (lf 974947)) (node (node (lf 2080563219) (lf 17046839422) (lf 2080563219) (lf 2080563219)) (lf 1482805) (lf 121510330785941) (lf 141304358887647)) (node (node (lf 4228128799) (lf 16644915306) (lf 4228128799) (lf 4228128799)) (lf 9150449853405299277976) (lf 8634112179769926238370) (lf 3408169)) (node (lf 25841275035683) (lf 140200686117023) (lf 13355992209000575549514) (lf 3539291)))) (node (node (node (node (lf 1335443) (lf 3359083) (lf 1335443) (lf 1335443)) (lf 8486322024707295297670) (lf 141300197744817) (lf 15906726117)) (node (node (lf 1812111379) (lf 10201653272) (lf 1812111379) (lf 1812111379)) (lf 91277957943850287122169894) (lf 129206509478091) (lf 7986798647)) (node (node (lf 119307280507029) (lf 16644374568) (lf 119307280507029) (lf 119307280507029)) (lf 846777897163456660) (lf 14564360344) (lf 3350935)) (node (lf 106113677910169) (lf 9224227824150620029082) (lf 1062977070778040484) (lf 3473719))) (node (node (node (lf 319495) (lf 3506547) (lf 319495) (lf 319495)) (lf 128104984289445) (lf 6644359235) (lf 8523735087)) (node (node (lf 46730922074131) (lf 15436144742) (lf 46730922074131) (lf 46730922074131)) (lf 3288703017) (lf 8707854109071898132676) (lf 8255266875)) (node (node (lf 102815008792731) (lf 128655075131446) (lf 102815008792731) (lf 102815008792731)) (lf 31339772813353) (lf 17047478478) (lf 3260687)) (node (lf 11476983971) (lf 12685107373) (lf 128108608413863) (lf 3195205))) (node (node (node (lf 1286289) (lf 1106053) (lf 1286289) (lf 1286289)) (lf 102815948431523) (lf 6778626117) (lf 1144045712428351662)) (node (node (lf 6641530511650192507012) (lf 1573009) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959840803) (lf 14295916739) (lf 140754267504860)) (node (node (lf 12684861595) (lf 125358553464916) (lf 12684861595) (lf 12684861595)) (lf 106115288703129) (lf 6913024035) (lf 3277083)) (node (lf 125905692565667) (lf 69823216672815) (lf 7047258153) (lf 3490133))) (node (node (node (lf 1695889) (lf 1572997) (lf 1695889) (lf 1695889)) (lf 15906218155) (lf 6912860231) (lf 811059)) (node (node (lf 100615582834835) (lf 102264782405656) (lf 100615582834835) (lf 100615582834835)) (lf 93091568025198314593337364) (lf 119311307415701) (lf 1153061709118554302)) (node (lf 10805829787) (lf 33539064422427) (lf 13134604255219359170596) (lf 3522857)) (node (lf 56628003282983) (lf 140200551866543) (lf 13355992207350703931434) (lf 3440993)))) (node (node (node (node (lf 1089541) (lf 3506539) (lf 1089541) (lf 1089541)) (lf 57727649128487) (lf 141300197728417) (lf 15906726061)) (node (node (lf 10134659219) (lf 12080701492) (lf 10134659219) (lf 10134659219)) (lf 16040468655) (lf 128656686547147) (lf 141303956054201)) (node (node (lf 119307817394325) (lf 12886376500) (lf 119307817394325) (lf 119307817394325)) (lf 93696104730989123407855638) (lf 190223699640346) (lf 3514795)) (node (lf 864779649745617040) (lf 1548349) (lf 1892455) (lf 3359035))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (lf 8560081976655523119240) (lf 15235326147) (lf 69826438291503)) (node (node (lf 46732801155093) (lf 2031751) (lf 46732801155093) (lf 46732801155093)) (lf 106114751766697) (lf 7449731143) (lf 2056379)) (node (node (lf 102265051635858) (lf 116560715481146) (lf 102265051635858) (lf 102265051635858)) (lf 1405154423445192728) (lf 23623073824) (lf 3195157)) (node (lf 8338730055520019054755) (lf 12953559221) (lf 1071984270166999206) (lf 3424585))) (node (node (node (lf 1417349) (lf 1187973) (lf 1417349) (lf 1417349)) (lf 129205167055019) (lf 117111747289283) (lf 24696963120)) (node (node (lf 7822230220957885309060) (lf 15302008932) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12148170915) (lf 1531287651155091524) (lf 140753327849660)) (node (node (lf 14832378013) (lf 139652204838996) (lf 14832378013) (lf 14832378013)) (lf 136901614280857) (lf 15772459235) (lf 3211553)) (node (lf 125906229469349) (lf 106115691405495) (lf 128108608659625) (lf 3424599))) (node (node (node (lf 1433759) (lf 15301910628) (lf 1433759) (lf 1433759)) (lf 12684992677) (lf 7047012421) (lf 2056371)) (node (node (lf 819738705199775878) (lf 126454038577176) (lf 819738705199775878) (lf 819738705199775878)) (lf 103916265447603) (lf 972894631594852500) (lf 17249067257)) (node (lf 10671579287) (lf 94905178124558541550665754) (lf 13134604255219358924836) (lf 3178801)) (node (lf 88858040197222780681601030) (lf 7084410014100092207262) (lf 131407546245291) (lf 3375461))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25d64b285c912d5 0xc4a4bbc1df0b31 0x118c27f497983a2 0x7641708309003a) (w 0x25f610585c092f7 0x25fe21f843b0c15 0x1cca4c0c73300e1 0x260e038870d1082)) (q (w 0x1b924c2c6950b45 0x2626349898787a2 0xe5a4c5c68312f9 0x1a24c6c2dd0752) (w 0x168a4c7c61f0c3a 0x211c3c849919016 0x1c2441f87249327 0x265e004899580aa))) (q (q (w 0x1692384c7090011 0x1c3c39349998c52 0x1ccc4cdc0550e4f 0xa0c2568068933b) (w 0x724cfc60d0c2a 0x263a4d0c2e905d6 0x73c4ca49a38772 0x178c0f149958012)) (q (w 0x1f3a4d2c59b0b2a 0x159434349a78e46 0x17fc37786d89353 0x269e4d387da9357) (w 0x137a4d6c1f90639 0x3b418f49af88b2 0x26ce38e88049363 0x7f44c1c9830011)))) (q (q (q (w 0x20ac40841fb83f6 0x16943cbc797136b 0x3c40fd49b7863a 0x158c34349b981e6) (w 0x26f625686d69377 0x205a4dfc2ab0109 0x15342f74817908e 0x8142f085c09383)) (q (w 0x27162a685f09387 0x26fa4e3c2610c29 0x12cc23349bf899a 0x9424e4c5990b2e) (w 0x12ac4de49cb8512 0x273635a8678937b 0x15ea4e7c54b0aed 0x1a24e8c68908b2))) (q (q (w 0x211c40549d38962 0x1d5c410877a93ab 0xc000813504a2 0x1b62028c051009e) (w 0x1d5e3808251877e 0x1dee16d8347065d 0xefc21649d79112 0x9c010848893b3)) (q (w 0x19e4345887c93b7 0x11b42e085490aba 0x1ef44ed49dd8a0e 0x21a417987870e32) (w 0x9401188890ef6 0x21a24edc86d03da 0x1e144ebc2f313ae 0x141a4efc0250046))))) (q (q (q (q (w 0x12124f0c69508ee 0x3b44ed49e388e6 0xde408580e1043e 0x5c4147805106ee) (w 0x1c643c389d6843f 0x8c01082290ede 0x20f442549d7804a 0x1c0c43a49db8fbe)) (q (w 0x279e1a6887493cb 0x1a4444689e50d4a 0x1c8c3ed882f13ba 0x1dec43482f30f0a) (w 0x21b44eb85c71112 0x94011888101da 0xde40f6810b01c2 0xa3c028837b06ee))) (q (q (w 0x22321bdc21f02e2 0x3844eb49dd87d6 0x1441bb83790216 0x7e42e8886d02e2) (w 0x7b4147821f06f6 0x185c35e86d880a3 0xdde38f87c2843f 0x1dd21bcc5dd0d45)) (q (w 0x1c14216437b86ee 0x6341cf8875069a 0x279c1984775855e 0xd3435349d78796) (w 0x279e38086d693cb 0x2124f4c341065d 0x216c42983f307e2 0xfa41f3808493d7)))) (q (q (q (w 0x216c429834d0662 0xb8c4f5833293db 0x12e44f6887493d7 0xdf4391879e93df) (w 0x4d4165877513be 0x1c4399870f0eaa 0x2164000885113de 0xa2c3bd8869009e)) (q (w 0x275e0f6886d13ae 0x1c3c3aa86b90269 0x275c4f780710e66 0x216400088510516) (w 0x275e43681ed009e 0x19fc36c86230581 0x1c141978083085a 0x21d443e834d13da))) (q (q (w 0xbcc17c839f0d16 0x216c01280230596 0xbf24efc77b10d2 0xbe2179c2f30cd6) (w 0x1a4437286670cea 0x1ccc44680710526 0x12e438783cb07ea 0xb8c4f587550666)) (q (w 0x1e1c4ef8871026a 0x1dbc3918719108a 0x21a44eb82290eda 0x3b443688890ef6) (w 0x8c010800110a2 0x3840278859004a 0x7b4085818d02e2 0x1a92000c0510432)))))) (q (q (q (q (q (w 0x146382804f869a 0x1a9209ac83b0ed5 0x14443a42938e0a 0x3b443682fd9112) (w 0x2112000c0010b8e 0x26cc3c5470f908e 0x1d561ae86a88e67 0x1f424ebc70f0f75)) (q (w 0x1ff43c649eb9086 0x20ac3ea49ed8fae 0x27c627289ef900a 0x1f5a4f9c7050d4d) (w 0xf0403449f58e3e 0x1e3e390878e93ef 0x1c4c39a89e100e1 0xdf414781ff0ed6))) (q (q (w 0x1e14391879f0fb6 0x8c001885105e6 0x145a001c859004a 0x12d415f80690a66) (w 0x1a9c36c86db085a 0x7c1cf88750e0a 0x11b424241ff90b6 0x9c01085e11316)) (q (w 0x220435c8002851f 0x1e1c38c87bd051e 0xf2c43881ff05e6 0x21a4163867f05c6) (w 0xd443bd832f0662 0x41401280231112 0x21b443281ed031a 0xc2e382fc8007)))) (q (q (q (w 0x38400080ed10da 0xcc2000c10b02e2 0xd04196400393ba 0x1c64406417185b6) (w 0xa3e40085a503ff 0xbf636183e51319 0x1392389c3590d49 0x1a923b5c0270046)) (q (w 0x21662f0885186c6 0x1dca4eec62300d1 0x1e2c11389e18e3a 0xb6c1a3832c93f3) (w 0x27f6232806893f7 0x2194239820b1101 0xb8c19649ff890a 0x280e1da83969403))) (q (q (w 0x109a112c22510c9 0x1b8a502c3bf0682 0x8cc1604a078c6a 0x10ac35283c10536) (w 0x282642d8705084e 0xcc2112c2330449 0x21b4444834d1412 0x9e41604a0990ea)) (q (w 0x1dec187842d0462 0x1a9442d83bf05b6 0x1b9a42dc34d0e0a 0x1e14505c723108a) (w 0x89c1bd8488941b 0x1a2c43e85e310ca 0x21a41658a0d05f2 0x1c1435285c710b6))))) (q (q (q (q (w 0x9c01280230042 0x2164440437b869a 0x219442dc48508e6 0x8435285c7044e) (w 0x2222506c027004a 0x2234438869106f6 0xf2c1f583e707be 0x21d4436818d1412)) (q (w 0xb8c1d7839686f7 0x282435c88709413 0x1acc4384a0f8d5a 0xfac1ef8a11911a) (w 0x21d41bd8a0f941e 0x42c00080ed10da 0xe5a000c12d01c2 0x1ff43a8410b8d86))) (q (q (w 0x1d464c9876c86f7 0x1ef4509c8431001 0x285e2e38488942b 0x1e1a50cc0270042) (w 0xd643534a1b9086 0x287e1a386a6943b 0x21238dc71b0fed 0x286c3a64a21854e)) (q (w 0x8c010811105e6 0x1c3c3f94a23804a 0x1bd2513c6e3144b 0x284c3b74a298c96) (w 0x28b634886e69457 0x28be51686ff1119 0x42e17183f50215 0x1a942e3822713fd)))) (q (q (q (w 0x843bd834703da 0x16fa4ffc027004a 0xf7c5004a318416 0x1c8c4228a2c9403) (w 0x8401181110e96 0x7b411286a49467 0xfac2128331055e 0x28cc4468875069a)) (q (w 0x27fc4348a23073e 0x21143b987c1145e 0x1d2c3a787230e3a 0x9401180210222) (w 0x1c8c3f98544844b 0x1dce34886e7108a 0x171c013802110b5 0x9c01089e290b7))) (q (q (w 0x15e4334857e93c7 0x22042ee887d0af3 0x9435285c713c6 0x15fe3ff87bb004e) (w 0x15fa4f1c85b0d49 0x152c2d449ff866a 0x178c440887d08e6 0x28be2e381ed0416)) (q (w 0x28ce318854b0b45 0x220443e8a3588e6 0x1a9442c85c70bc6 0x43b94a378d22) (w 0x28e623985068ee7 0x28be51786951101 0xcf435288650bc2 0xcc439188691016))))))) (q (q (q (q (q (q (w 0x21d41f589ff13f6 0xcd43b9888d0dfe 0x21b400080e1044a 0x202c517422581da) (w 0x27fc43287230416 0xdd43528a23067a 0x280419888710e0a 0x27ec4348875069a)) (q (w 0x21b407082250796 0x5c2000c00101da 0x4444422587d6 0x1dce4f889d08003) (w 0x21b40968a0f10e9 0x1ffa000c00101da 0x20f43b84a0f8e1e 0x1c8639087768ee3))) (q (q (w 0x1aa23bbc3bf0db5 0x176c1144a23868e 0x28663de8a18945f 0x9c011852709c1) (w 0x1c6e38d87be89c3 0x21d251dc6830c19 0x282c3b64a3d8e0a 0x285c352476d8d22)) (q (w 0x843a7871d0f82 0x1db4113474f804e 0x22344058a3710ca 0xf2c1f581ed0e46) (w 0x940b8877b0afe 0xd3435285c70042 0x21b40708a3d10ea 0x1dd41bf417181da)))) (q (q (q (w 0x219419882290796 0x1ef450689e303da 0x1c8c38c879f0ede 0x8417c87850f0e) (w 0x1a942e380250046 0xd3450088710596 0x16a40f689de8aff 0x1c8c38c880b0f0e)) (q (w 0x11cc24487bb0f7a 0x21f42f185dd1102 0x15fc33286690d16 0x280443880270042) (w 0xd3435285c7031a 0x1d3c088817110d2 0x451e8875069a 0x8c07080ed10da))) (q (q (w 0x211c3dd40018042 0x283c37141119016 0x1c643fa854482e3 0xf2c516457f8f0e) (w 0x21144fd83eb111a 0x28f443a89ff0e46 0x384076886d0002 0x1a2c400857a8e9f)) (q (w 0x220443e87190a96 0x21642e385e30f7a 0x9c01286a510b6 0xcf43bac8650edb) (w 0x28f443a874f10d2 0x2232000c001066a 0x28423a7c6ff0d62 0xd1c43a8a0107d6))))) (q (q (q (q (w 0x1acc001479f93f6 0x2804506887103da 0x1dbc3de8875069a 0x8c17c87870e32) (w 0x1d3c33a8667004a 0xe436879f10d2 0xcd419e877510e9 0x1d3c3cf88690006)) (q (w 0x384076886d0002 0x1c438b87388003 0xb741d4830e8007 0x1ce62af86868e2f) (w 0x1ea23a7c4730b45 0x7b42d547759082 0x1cdc41087b08f0f 0x22221edc07107b6))) (q (q (w 0xd7c35340018002 0x1ea63fa853c8f3f 0x216e3e887b18e32 0x21b63e887191431) (w 0x1a9c28988790ed6 0x211c3ed49df8d4a 0x27fe4d3850693c7 0x144c43c886d09c1)) (q (w 0x4430835f0d4a 0x138643a8a3d143a 0x141a436c83d0fbd 0x211c3ff4a0b93b6) (w 0x284651e8888941b 0x285e2ca86cf09f5 0x277c50cc36510e9 0x9c012857893bf)))) (q (q (q (w 0x44ef8860946f 0x450c886093bf 0x1a3443c85130d4e 0x13844348a1113be) (w 0x1386444800110c2 0x277e39187db0a0d 0x1a92508c5650b79 0x1c7c4034a1986be)) (q (w 0x15f627287d70afa 0x28b23ebc27f00d1 0x7b42e24a3d87a2 0x290641587c0947f) (w 0xc42521c2bf0489 0x1aec37c4a45877e 0x244a524c3eb148f 0x1b6a525c5cb0bb2))) (q (q (w 0x15742cc4a4d8786 0x1764441887f149f 0x171c016802f0ba6 0x176c2ea891094a3) (w 0x2956258846694a7 0x1bd437c83ef137d 0x29664de849c94af 0x90a4fbc3c313ed)) (q (w 0x20fc3e24a5b8416 0x73419e82f88f8b 0x29763388665017e 0x73452e87330aed) (w 0x265a52ec66f0cca 0x4bc0998493091e 0x92c127851f0a3a 0x1a1c2238a5894bf)))))) (q (q (q (q (q (w 0x27be4f784de94c3 0x1c2c3844a638aea 0x1c2e4f885748e13 0x138a532c4590ae9) (w 0x17545324a67817e 0x29ae1f2842894d3 0x234a392c72500a9 0x2ec17b4a6d8596)) (q (w 0x29c61ae824494df 0x208c42386951321 0x29ce23989918cb2 0x4442404a758b92) (w 0x29e629c86f494ef 0x239c2a6862914e9 0x29ee076832094eb 0x1c253ec0ed0a19))) (q (q (w 0x29fe316899d933a 0xe52386c8410e19 0x1a644e64a818d7e 0x233c466868b0592) (w 0x8fc122820b06ba 0x29d447188eb0bc2 0x239c2a6808f0116 0x235a53ac8310382)) (q (w 0x1bfc36b4a8386b2 0xefc20286bb150b 0x27ec03a8073076a 0xc3c27a80cd01fa) (w 0x224c1a382db0626 0x234a543c51300e6 0xb1c16e86790d6e 0x1adc16886789513)))) (q (q (q (w 0xc3c1da88d31517 0x233c34c8a891506 0x16c02c8625150e 0x704473854d0ae2) (w 0x15cc0e688cd1062 0x29d4464845911b6 0x2a2434c88ce8ae7 0x2cc1894a8785b6)) (q (w 0x15343448a8709ca 0x2a261df88d6950f 0x189436e4a8d862e 0x16c02c867f060e) (w 0x2a3c544830e951f 0x2a1c46d8a8d09ea 0x15cc541857111ce 0x233441887d10382))) (q (q (w 0x15ce53a88c9039a 0x1f4616f82e10039 0x121253ac44d0a01 0x23aa541c45108de) (w 0x18e42d245738ae6 0x10a41d788d2950f 0x912547c3cb07a2 0x2a46047808b06a2)) (q (w 0x2a4e1a382db061d 0x23bc1f587030855 0x23434c8691119e 0x233a54ac359011e) (w 0x1a3c34b88ef07d6 0x1a6c2f0842b11c6 0x7344648363048a 0x22c46b8a95119a))))) (q (q (q (q (w 0x23ac0e0808f011a 0x17844cc88e2952b 0x8f412281ed0b8e 0x196a54bc08f0116) (w 0x88432d4a998436 0x23ba110c2d1063a 0x88446783eb0dca 0x1222110c3cb1532)) (q (w 0x144c46d8a9988b2 0x88e111833b118a 0x198a54dc0ed1189 0xb44111831d0436) (w 0x18ac47783eb119e 0x1a6c21583cb0442 0x1ef43c9808f011a 0x234c35b8849104a))) (q (q (w 0x23240e688cd0e2e 0x20344758a95152e 0x7042a685730e32 0x18ac32c422191ce) (w 0x1a94381822391de 0x1c6447588250442 0x23242ec88e70ae6 0x704473854d152e)) (q (w 0x23ac2b98719101a 0x7344664221952a 0x8841b183591192 0x1b0c37b422191d6) (w 0x2a561da83148ae7 0x2332110c22111ad 0x2cc19a830b05e6 0x1c743c586a5073e)))) (q (q (q (w 0x15342ea8577100a 0x88a185c22111ce 0x13d431286d70d76 0x200438c88250a2e) (w 0x16418585c70aee 0x239c2a6857100b6 0x1c1446b42238442 0x88e08282230617)) (q (w 0x88c3458a891199 0x13d429a422391d6 0x235c38288ea8e33 0x189438c86de8e3b) (w 0x15c402d805900ae 0x1c62111c71d0446 0x171238cc05b00ae 0x63c2a2471d841e))) (q (q (w 0x2a261ae86a4900b 0x15f254bc51311d5 0x2a5c46d868908b2 0x15340598223118a) (w 0xcba111c22111ce 0xd34467457d86a2 0x2a7e5078576953b 0x153431581710aed)) (q (w 0x2a8631586e282e3 0x296a551c9e30f09 0x23c0458aa586a2 0x14943d88800954f) (w 0x15c402d86250dae 0x15dc35d869b00b2 0x1ec611088e70a9a 0x23bc357869102e1)))))))) (q (q (q (q (q (q (q (w 0x1ec611088e70f62 0x239c357822102e1 0xffa0b8c8ef0d22 0x1d403983b5143e) (w 0xbda400c6a70816 0x1f6c2854aa99546 0x1a6407687238e46 0x29406e47db8f9e)) (q (w 0x142a555c05710be 0x2bc09e4aad81da 0x2ac63468a66955f 0x2ab2559c34d11ad) (w 0x7341794aad8d32 0x27fe4ff84e2956b 0x116428389a709bd 0x232255bc69508e6))) (q (q (w 0x171c3d84ab983f2 0x1f7442188308f63 0x2af63fe87989577 0x6cc0f14abf8fc6) (w 0x20b2560c05910be 0x150238fc6630e3e 0x1cc29c41498292 0x15943054ac380ee)) (q (w 0x2b1e41e880e958b 0x20f43ca4ac99096 0xc74566c84b1597 0x16940ff8830959f) (w 0x16920ffc1f90cf2 0x2fc17c4ad183f2 0x2b56172826295a7 0x185434382e304c5)))) (q (q (q (w 0x1d402c801b0ad6 0x2a863578aa095af 0x1e4256cc6050739 0x7344e74791941a) (w 0x34c1b64a0d8d16 0x33418a436b86d6 0x1c7e38f87fa86db 0x168a56dc12d0a3d)) (q (w 0x234a56ec6290aa6 0x34c0954adf87be 0x2b8e16e839695c3 0x2114572c8471045) (w 0x1b8c574c65915cf 0x2bb64f187f295d7 0x2341f5834d0855 0xc7a577c703011e))) (q (q (w 0x1a6419a83651536 0xd7c2898ae09537 0x112a578c08d0116 0x1fea579c5950b66) (w 0x1c045244af58ffa 0x232442c88d69493 0x2bde2e785db11c6 0xb443f18abd1535)) (q (w 0xf9446788d3155a 0x2be61e588d715de 0x1a2c46683051519 0x189434387b10db2) (w 0x19042ee85af11be 0x1a9435d805900b6 0x178c46f43058dfe 0x168c021854b1192))))) (q (q (q (q (w 0x20ac3e08811090e 0x1a5423985070fc2 0x2be4352830511c6 0x1bd437c862715ee) (w 0x2b52182c6bb0dfe 0x2b5c34386151342 0x239c47186bd0aca 0x233c239848b0c4e)) (q (w 0x141c28e86e31542 0x1f7c3f4884f155a 0x1fec41e88430ffa 0x224c29e87f70fea) (w 0x1ac403a805910be 0xc142d7c8ef0d22 0x2b0c29288c511d6 0x14d438c8a9709ce))) (q (q (w 0x1c2182c05700b6 0x177c2ca44e78e6a 0x1cd62a685768e33 0x1ec600b801b09b5) (w 0x23c046835913b1 0x1fee55f831e8f83 0x11cc408ca0b0dc5 0x1662546c63113b3)) (q (w 0x2a5e2ae81df0bbe 0x6c0d8849d0c25 0x194a56ac07700b6 0x1d403b855f0aba) (w 0x185c1bc865295af 0x2bde03a80770d9e 0x195432986ff06f1 0x184a57cc07500ee)))) (q (q (q (w 0xf241c3838514c2 0x1a9c37c840b1002 0x15c03b86ff0db2 0x98a400c6bd00b2) (w 0x127434386131342 0x2b5429a846309da 0x195c2ee85950b2e 0x2bdc57c86bd1002)) (q (w 0x1dc02d8ad711d6 0x16402b885f1126 0x20061828ac300ea 0x98c4d282dd0d0d) (w 0x127400d843b088e 0x185c2af860d0c16 0x217c03b805b0d7a 0x12024d0c07500b2))) (q (q (w 0x2b562e78a6188e6 0x113456bc83d0f7e 0x2ae42d24af79096 0x231257cc5c70bc6) (w 0x13fc00e80c70b5e 0x165434085610ac6 0x1a8c37f885f1126 0x1a3c57b8aa08b5f)) (q (w 0x25ec0f14af791c6 0x165c343822d0372 0x13b457b855d0b7e 0x1b3c47785350b5e) (w 0x1aa435186ff0d92 0x217c449805b0a4a 0x239c182805900ae 0x20a22d7c8011342)))))) (q (q (q (q (q (w 0x2134330897b9056 0x2be455988ce95ef 0x1b8c425883d101e 0x2ace2ee88e311de) (w 0x2aca57cc6bb0de9 0x1a9c57c88ef0d1e 0x238c2a986290616 0x239c35a85af0bba)) (q (w 0x20041828ac31342 0x200623685068b5f 0x18ac4d0cae91541 0x16be2d788ea9567) (w 0x2bee2af86c50d0d 0x233257ec3cb0655 0x2b243714aff95e2 0x20ac41486589603))) (q (q (w 0x2c163f9853c9607 0x2a3a422c845108e 0x2a6a547c08f011a 0x1b9c425883d0f2a) (w 0x233c34982c9151e 0x1f0446686a7069a 0x10aa3cac6b111ae 0x2341e58a8f153a)) (q (w 0xc143ca4a8f811e 0x297c2f847958616 0x102e20588d69537 0x16c32086250db2) (w 0x235a54ec6bb00b2 0x1a8c35385e506c6 0x1aec37c86a7153a 0xc2c3ca88ef15f2)))) (q (q (q (w 0xc162d783051586 0x1f822d7c3b507fd 0xc144754795936a 0x2a7616d8686860b) (w 0x15944734b078aba 0x2c26318862b11c6 0x1e6a585c6af0dc9 0x20f43df479b8f6a)) (q (w 0x2c3638186a68f7f 0x200a3e1cabd0f85 0x190437a4803907a 0x1f4e41e87d2957b) (w 0x1f4642f88930fa1 0x26c2587c5c90ae9 0x1bfc57c4b118592 0x1c143e088cc9627))) (q (q (w 0x2c5e3ca8506962b 0x1d2258cc2cb05e9 0x1c407a87371042 0xac01785008e93) (w 0x19e455d85069637 0x2c7e39982f4963b 0x89a398c83f0e61 0x2aec5564a2b9456)) (q (w 0x25a2545c6991516 0x283255dc54b0a9a 0x20d2590c1cd163e 0x11644e685751366) (w 0x1a343458956939b 0xb2c164892c9647 0x2c9e4d7893e964b 0x2ca6015802f09fd))))) (q (q (q (q (w 0x19e2510c03f1441 0xefc2d748319062 0x2cae01785988b5f 0x3e419649c99392) (w 0x58406c4b2d87d2 0xf22597c313061e 0xcaa598c06500ce 0x1a2599c41b081e)) (q (w 0x2aba59ac5330a62 0x1a1c1ca839b07e6 0x2ba44c44aaf85c6 0x2ce61ec86e6966f) (w 0x1006201807f0801 0x1892201c5250a81 0xcca59dc06500c6 0x1a444b64b3d841e))) (q (q (w 0x2d0634c892c967f 0x2d0e34c86911275 0xdfa5a2c989125d 0x2a825a3c2d107a2) (w 0x82c1954a9f953e 0x1a3c31885a49693 0x185c3064b4b8a96 0xe540ab899e969b)) (q (w 0x2b94405499f873a 0x1f7c285480b8cb2 0x1a923efc84b107a 0x1c144ae4ae58bc6) (w 0x2d460c68544969f 0x5de0bb81530335 0x1b8a5a9c2610729 0x276c5564b558c72)))) (q (q (q (w 0x23ee07688fa96af 0x2d660dc81b70729 0x1b625adc1b103d1 0x21043db4b5d875e) (w 0x2d7e0cc84268f6f 0x2d86146828b0639 0x1e0251dca3b0729 0x1c9e15c80550e4e)) (q (w 0x255a386c70d0011 0x57c03447818a96 0x1094213827d096a 0x1afc1d786d90db6) (w 0x2d96520848696c7 0xce41908abf0a1d 0x2d9e164869901da 0x2d8a5b4c8230cb1))) (q (q (w 0x21ec46d83630e0a 0x2dae382885096c7 0x20a6414882b0ff1 0x1cb602a87f10e59) (w 0x11720a7c14f05ed 0x10c624384890862 0x182a22ec27704c9 0x1cc403847f1892e)) (q (w 0x2db612d83948e63 0xe5a5b1cb6312b9 0x5641cb4b6f8306 0x2dce0a9842696e3) (w 0x1e2240cc8431031 0x57c29a4789907a 0x2076415881c96eb 0x2dde1b1870515c9))))))) (q (q (q (q (q (q (w 0x2d725bcc8270cb1 0x203c51a4b7b8d7e 0x24c43498b79107a 0xf944af863107be) (w 0x2b944ab8b630b92 0x25644ae8b4f06c6 0x28d60cc842c901f 0x21625b1cae70dc9)) (q (w 0x203e4ae880f169e 0xb0a5a7c2e31691 0x178c3544b7984e2 0x5de046817696fb) (w 0x79a0f1c02d03c5 0xb40f241e7805a 0x7a601681e883cb 0x11a2235c02f08d5))) (q (q (w 0xfc10a4469805e 0x85e01f8216842b 0x7aa0cec08d0339 0x23c16141eb805a) (w 0x37e01580de8587 0x40a233c02f08cd 0xfc1094103807a 0x3fe01e80fe8427)) (q (w 0x3f2080c03d0201 0x1044df40fd807a 0x66e046819a937f 0x1124e5c2691395) (w 0x2340cf40458076 0xb1604782c4833f 0x372160c08f0581 0xac06c40dd8056)))) (q (q (q (w 0x36e01580da81b3 0x135206bc02b01ad 0xec02344d58122 0x11f6020847c808f) (w 0x134a23dc04108f5 0x178455340918122 0x29560178a5489a7 0x2de23e0c7050f81)) (q (w 0xd6438b4aa7811e 0x2de63828b7a8e2f 0x270a5adc27316b5 0xdc10049c38ad2) (w 0x3d601a80f48403 0x262215cc0890571 0x8c06149898d66 0x64e04381928187))) (q (q (w 0x2832504c6bf1411 0xb745014a0d8b9a 0x2cb61a58b2c9407 0x214259ec2e51679) (w 0x17245a54b7b8bc6 0x2dfe3598a3c9697 0x29f2519c68f1465 0x1a4c59c4b818d32)) (q (w 0x28ee3628a3a9673 0x2ada52bc04114ad 0xdc0fd4ab78d12 0x26ae35e89aa83f7) (w 0x2bca4dcc0351371 0x1a2c5904af38ace 0x267e362899e9643 0x27323b6c3630ed9))))) (q (q (q (q (w 0x1adc52f49cd8a9a 0x15b436289c694bf 0x1c463888008938f 0x152004c7150011) (w 0x1ca402a47158e56 0x15639780548e53 0x272038c73700e1 0x1d640ba409d8e76)) (q (w 0x5d63ad81748e57 0xa5a0d6c7650359 0x1f3426042978efa 0x1cbe41a86788983) (w 0x19e239bc82f0cf1 0x20dc33c473b9066 0x19e641c86788eb3 0x130214bc82b052d))) (q (q (w 0x1ff43f144c19056 0x1d963fe87ec8eb7 0x1e923a9c7b50ea5 0x1ed40ba477d8f6a) (w 0x1e9642387e682eb 0x1cda0d6c8470359 0x210c3d04737908e 0x1ed642187e88f43)) (q (w 0x2723e6c8431061 0x20f439d409d907a 0x1d1641f87448e77 0x1cfa3b3c83f0ecd) (w 0x21043e3473f9082 0x1d0641d87408f8f 0x1c423cec83b0f39 0x208400447119076)))) (q (q (q (w 0x1c5641087148013 0x152038c82100e1 0xf400e40558f66 0x1f603e801c807b) (w 0x723d9c8530039 0xec00e40318062 0xfe01f801c8077 0x72020c0410039)) (q (w 0x1ec00e407980f2 0x1f8e448801c80f7 0x723f3c8930039 0x226c00e47e9914e) (w 0x1ff6459801c8fdb 0x72410c8b70039 0x227c00e482b912e 0x20c645d801c905f))) (q (q (w 0x72419c8c30039 0x228c00e4835917e 0x20e6455801c906f 0x21200ec8af0039) (w 0x4c04240118022 0x5600a80848027 0x112042c8570109 0xa402340458052)) (q (w 0x20ee14c8aa6808f 0x1eca41ec02d16b5 0x2154018401f803e 0xee014803a8063) (w 0x1f9a3d9c85d0fc5 0x217c04247e390be 0x1f9e1ef8a08810b 0x1fa241fc6bf1405)))))) (q (q (q (q (q (w 0x219c3f647e990e6 0x1ff643f87fc8fdb 0x20aa410c8831041 0x21ac417482b90c6) (w 0x20c64438830905f 0x20d2419c88f1065 0x21bc41b48359116 0x20e643b8838906f)) (q (w 0x28ca00ec87b0039 0x173459048418b92 0x211e34489cc9087 0x78a429c1cb139d) (w 0x9dc30a485784e6 0x11a427d485f8c16 0xc4413f81e49123 0x225e06688938626))) (q (q (w 0x226e47983531235 0x171242bc1b110ad 0xc5a44fc041007e 0xcc2451c02d0056) (w 0x229e176803d007e 0x225e00b82e1112d 0xb0413e82710c19 0xb8426c868684e3)) (q (w 0x13fc0b184fa9157 0x22ce24e8614915f 0x22de005800d05d9 0x792023c08b008d) (w 0x22ee188831705be 0x40a45fc5670b79 0x2afc19048c3830e 0x280e0c380fc939b)))) (q (q (q (w 0x282626b856b0d0d 0x14de29d80810a6d 0x15b429dc2df0d0d 0xb401583129467) (w 0x2c860218486954f 0x237a595c02d1655 0x2a8449b4b5b8446 0x28f44974b83947a)) (q (w 0x2e1e1e8892e970b 0x2a1a5c2cb851279 0x24da543c5530d1e 0x4025c4c945147a) (w 0x131c2254101830e 0x217c1314b8b8996 0x20c2638b8d8c2a 0x2e46232859a971f))) (q (q (w 0xc425c9c17d0335 0x267a5cac0d5077a 0x175c486499f84c2 0x2e66168831c972f) (w 0x2e125cdc6b31709 0x1f1c24a4b9d8d62 0x14f25d0c981173f 0x12fc4c14ba38a4e)) (q (w 0x153c2a8851f012e 0x1cec3da84e30a0e 0x1fdc3fa87d310da 0x1b8c1ea83d31746) (w 0x1a4416585270dce 0x4c43ae8192974b 0x25c0a380bf0e12 0x153c2a8851f0a82))))) (q (q (q (q (w 0x51e1d08996812f 0x2fc17c89ed09c5 0x22f44448ba4974f 0x138a5d2c94711d2) (w 0x1cec3da8af5012e 0x212c424884f0fa6 0x149c34882cb174a 0x22f44b289471252)) (q (w 0x25cc358895d1112 0x2e9638887c8812f 0x137a04bca47012d 0x26ba5d4c52d08b6) (w 0x2eb62938bab93d6 0x2ebe0c987150ec5 0x149c5d6cbad0f51 0x12cc25886d69763))) (q (q (w 0x109a5d9c9bd0896 0x2ecc4fb86db16ea 0x19fc17282e7114e 0xd3419686830d0a) (w 0x2ed63e6884896eb 0xb9410a4bb7947a 0x2eee28b86a69773 0x1d225dec7f51745)) (q (w 0x1b9c51e874987a6 0x12ec29e87f30e1e 0x2e8a5dfc5070a16 0x4c45df89e30fe6) (w 0x147c28e80bf0172 0x2ef44f587b509c6 0x23744b38bbf8a4e 0x24c25e0cbb11162)))) (q (q (q (w 0x28f423680e116ea 0x1f7442485070a16 0x263a5bac87b11b6 0x1af436b86db0786) (w 0x176422b85789787 0x26025e2c4bb092a 0x1b9c37183d3097a 0x2f14283875b109e)) (q (w 0x4cc38687110f92 0x149428f851d0262 0x15442a6895b1786 0x284c3da87cd0a9e) (w 0x21e443d88db16ea 0x1a9a46cc8ad11b2 0x23644a54b7586ca 0x257c4ab890f039a))) (q (q (w 0x248246cc2cb1782 0x248c2938bab177a 0x236635c88d91242 0x259a5d5c3530d49) (w 0x1a444af4bc18d22 0x236646c8bc11762 0x2c9a5e0cbbd127d 0x25042938bc113d6)) (q (w 0x236646c8b27927e 0x2a6e3d288171535 0x25e04b8a4711b1 0x14f246cc7d3135d) (w 0x21143734a4795ea 0x2ec44b385271783 0x2f142834bc78d72 0x147409987110f92))))))))) (q (q (q (q (q (q (q (q (w 0x256c5e185250a3e 0x1ed42a785510a9a 0x252c401886d0e76 0x734165884b1092) (w 0x21e445689210dce 0x257c43d8957121e 0x21e635c8bc711b6 0x213c57a8ba312b9)) (q (w 0x21e643c8b26978f 0x2f263ac89f5135d 0x15344ac864112b5 0x149429e4bcb8a96) (w 0x2f3e1cf86db179b 0xfac49883371632 0x1cdc3f987851296 0xb2c35d8b131796))) (q (q (w 0x2ec44878921039a 0x189c23f86589797 0x137c5d187f912f6 0x278c582447f8a4e) (w 0x11fc5e9c50717a3 0x2c4c2938bbd13d6 0x257223fcbcb12ae 0x1ae423f89651762)) (q (w 0x190455b894288ff 0x21e423f8b26977b 0x1b6204bc0970796 0x14cc298898f13ee) (w 0x27da23fc6bd1786 0x2c6c36d889f1766 0xcb4342867f05ce 0x21e659e8a8f069a)))) (q (q (q (w 0x1c342a280e70325 0x235403889810ec6 0x5cc27080e110f2 0x2aec23f894e964f) (w 0x189c593888311c6 0x152c2a483d30dc6 0x2552593c5510a9e 0x223c47789711786)) (q (w 0x15342388b271797 0x11b401c88490fea 0x21c2a24b278a4a 0x21bc467847e97ab) (w 0xf445ce8b8917af 0x14ac5938bcb06e2 0x21242a686b90a4a 0x14f43ee850b0a0e))) (q (q (w 0x11fc55d4b278fea 0x152454788791106 0x26429148798a96 0x26043e5870d092a) (w 0x12fc43c88d50006 0x15342a8854f0c4e 0x1384070846d0072 0xaa42da8bb89713)) (q (w 0x21e43528331065a 0xadc4cb4879869a 0x2e5c17d865b012a 0x254435e86db073e) (w 0x25ec57a8bd510f2 0x2e24371884d109e 0x153c0e680e109c2 0x14ac292854d0aa2))))) (q (q (q (q (w 0x196e23680390a52 0x64c43cc33d1631 0x148c2a28b8986ea 0x1c43e58763092a) (w 0x1b8c5ea84bf0006 0x1d6c4f1884f0fe6 0xf4c1ea85290a56 0x2f5c49b47cb8072)) (q (w 0x2f5e1e88b871797 0xb2c3e5865b0a15 0xf4c1ea854f039a 0x240232dc54d17ae) (w 0x21e23e5c5c71642 0x11fc36d8863073e 0x1a9428987cb0d7a 0x2f5c547834d0d4e))) (q (q (w 0x1a9c28988f88f97 0xe7c58c8335067a 0x1f2c4a886bd0db6 0x196c28387e11482) (w 0x196e292854d039a 0x23bc4b8847f12a9 0x225438447cb911e 0x1a9c06185130e7a)) (q (w 0x2c640118335067a 0x4bc099837505f6 0x1ed43e5865b0a3e 0x137435c8b271436) (w 0x15442a781cd0596 0xcf406143758a9a 0xe8417d8b19012a 0xb2c29585290e4a)))) (q (q (q (w 0x15040978b888cb7 0x1d0c3b1865b0a3e 0x1b8c25f80710e62 0x5cc5ea803907a6) (w 0x1a942e3857682e7 0x1d0439444bf869a 0x2c6417c80c30742 0x24ec19b8aad01e2)) (q (w 0xb2c2958529097e 0x196e4aa84e1039a 0x142c27081730f52 0x1d6c3b2884917aa) (w 0x2c743ff87f30f0a 0xdd439b87590f9a 0x73416584dd0d72 0x15e406b8a7486eb))) (q (q (w 0x19fc17386db0786 0xcb428985c70d0a 0x1cf61a686a70d4a 0x2404462886308fd) (w 0x21e62898b748e83 0x21e43a08aad1795 0x3d239ec54d0e7a 0xcf4098870d0e8e)) (q (w 0x2c641bf8095066e 0x1af436d839f05f6 0x384270873d12a2 0x1e84283850b0072) (w 0x2124401878910da 0x7341658a2d1096 0x1f2c2a685510a9e 0x51c58c473d8a9a)))))) (q (q (q (q (q (w 0x1cf20a3c33d01ce 0x1b9c32d473d8a4a 0x1d6c4248bd50a16 0x1f343ff87f30f0a) (w 0x137439e87370eb2 0x2e945e2465b8596 0x147401c84e10266 0x1ed4283850b0a3e)) (q (w 0x212c424880310da 0x1cf62a685510a9e 0x1d1e28e848b0c25 0x153439e86e70f95) (w 0x1cdc5824a75839a 0xdd432d82cb14ea 0x11fc48643758d72 0x219c464854d122a))) (q (q (w 0x11fc55089148cb7 0x196c3e68849121a 0xdd448c88c910ce 0x265a1bac6b90596) (w 0x11fc48f4a758266 0x2334435854d124e 0xb1c070832c964f 0x212c436873b0a16)) (q (w 0xd3423f89271542 0x21ac1e8891b123e 0xd3448f4b75919a 0xb44070891b065a) (w 0x21b439d850b058e 0x2c9c5ba8a2d1096 0xdd635c83751256 0x1d062a688790e81)))) (q (q (q (w 0x2dd628983530d4d 0x51c3a0840111f2 0x142c5ea803909c2 0x2bd429585290a0e) (w 0x213c39e878910da 0xf2c1b88a2d1096 0x1f2c0e685510a9e 0x24ea0a3c65b0a9a)) (q (w 0x21e44828aad097e 0x1b9c48c8955039a 0x1f343ff875b1092 0xb2c0a387370eb2) (w 0x93414b41478796 0x139c39482b10c76 0x3ac23784710e22 0x249c19788f303da))) (q (q (w 0x21ac23f834d10f2 0x232c44e88cd10d2 0x14ac294891f01c2 0xb4416c891b0a7a) (w 0x141c28582c705ae 0x213c436873b15ea 0x28b4593884b109a 0xf2c0a3892b120e)) (q (w 0x142a0a3c6b906ea 0x11fc4b7417382e6 0x153414bc88b11d6 0x5cc58e42b192a6) (w 0x1d6c39b87850fe6 0x212437387590eca 0x73444482cb0f9a 0x5ce4b9891709ba))))) (q (q (q (q (w 0xdd61ea83d31339 0x24a435c82b102e5 0x14dc1b88097028e 0x11fc5508962828f) (w 0x5ce43f88df129a 0x18ac158c2b50cc1 0x1a942e3847109ce 0x39c075834d0e22)) (q (w 0x2ab4283850b1266 0x15642ad887911fa 0x21f446f847f12c6 0x253446e88b110fe) (w 0x2134436873b12f6 0xb2c4b281731096 0x51c488892312ce 0x14dc35c8371012e))) (q (q (w 0x254c5508296812f 0x5ce2ae8594828f 0x12fe26b84630895 0x18ee31585db0cb1) (w 0xa5c32dc84d12f6 0x25cc48b814712a6 0x15742ee85bc828f 0x253c23f89688e7b)) (q (w 0x2d923a0c88311c6 0x23e43f085db0086 0x11b41a683530a0e 0x1d042ee873d0d4a) (w 0x1b8c5eb86270c62 0xadc4ce4b278dce 0x1cf43138661056a 0x1d04295852902da)))) (q (q (q (w 0x11c4239853d0a8a 0xe423684e10bb6 0x2bd4283850b17aa 0x2134427886d12f6) (w 0x2a823a0cb271096 0x133423d4b278cb6 0x1d06593874096cb 0x1f345c4c8490dc5)) (q (w 0x28f25d2c5530c72 0xd34478890916ae 0x244c2ee86a510f2 0x232423f8915174a) (w 0xb2c3a0890d10ce 0x2f161e8831e8e83 0x13023a0c6b90e81 0x139c313846d0922))) (q (q (w 0x130638885bf0b82 0x29ca355c3650d55 0x24943158bcb8aa6 0x23ca5ebc5c70bba) (w 0x212c4368aad10f2 0x2f5c027891b147a 0x2334435847f124e 0x1774239892497af)) (q (w 0x2f5e5eb891e97b3 0x2f5a5edcacd1731 0x1b5a3a0c6b90e82 0x14f435e86170a4a) (w 0x278c2a987f312e2 0x25b42398507163a 0x7b42604bd78bba 0xc840c780b5079a))))))) (q (q (q (q (q (q (w 0x1e6c087810d063e 0x1f942ac855b0ea6 0x2ab454580ed0fc2 0x157443c89050086) (w 0xb2c47688c1111a 0x1306027893b066e 0x2a2c48285130d55 0x24ec260896d0aa6)) (q (w 0x2f5c4aa804f0f96 0x11cc58e44c18596 0x2464260892a8d57 0x2f6a260c6b90e82) (w 0x28f41e8833703f2 0x25c26081468e83 0x238445a8bbe828f 0x138a260c5dd12b2))) (q (q (w 0x2a3426047cb8a4e 0x2efe4ed86e28983 0x2f645edc52717a5 0x253a260c4c11242) (w 0x211451e8935009e 0x27225ecc9590a4e 0x84c5eec01b035e 0x1a94154851706a6)) (q (w 0x157439e85c10d46 0x2f66283846d17b2 0x145c1b283531739 0x1d6c42786a30d4a) (w 0x2f6635c837117b2 0x12c45efc1650a69 0x185c36b86d90b2a 0x2f625f0c55f0d7a)))) (q (q (q (w 0x1c925ecc6b9151a 0x13045ec4be38742 0x289c29e44c18d72 0xdf25f2c63117b3) (w 0x2f9e3d187eb14be 0x1a9428b836512a9 0x24ac1658bd70d46 0x2f7a260c6b90982)) (q (w 0x2f5e36b86d9137a 0x157c35e86170c16 0x2fae315896e97d3 0x2f1c371862717d2) (w 0x13044b986b90982 0xbe204bc097028e 0x29620a3c023004a 0x183430984630992))) (q (q (w 0x1b6413f82750b36 0x1306311855f0d7a 0x185c2608b350dad 0x14a421844c18d7a) (w 0xa040f14bc78a7a 0x14f25f4c5990b2a 0x22d44ce4bed8a52 0x14cc4c74bef91c2)) (q (w 0x254435e86d90db6 0x253a5f8c87711ae 0x293a5f9c94d0bba 0x64c2a14bf58bba) (w 0x1ed42f6851c97ef 0x18ac4c44bf98e76 0x2ff62ab898297f7 0x15e25ffc98f0db1))))) (q (q (q (q (w 0x10c2444c01839a 0x28fe51f82269807 0x301600a8011007d 0x23c2603c17d0851) (w 0x72458c4c0981da 0xd3447a4c0b8742 0x18ac4a84c0d86ca 0x30463158962981f)) (q (w 0x21fc30b862b110d 0x30563188bf29827 0x303a60bc631129d 0xdfa60cc877131e) (w 0x266c38683a10132 0x1ffc2bb40998596 0xf543a44c1b8e6e 0x30760db82628e93))) (q (q (w 0x2a6260fc55f0b2d 0x2a663c58a410086 0x30862a8854f0e19 0x308e292839f0db5) (w 0x2492612c62b124d 0x15344934c278c62 0x30ae4da872e9853 0x1512616c0b909c5)) (q (w 0xdec0864c2f8326 0x2542854c318f1a 0x30d600988349867 0x64a61bc55b0e11) (w 0x4c4174c3982da 0x30ee4668011002a 0x121a5e2c2d11789 0xf4c4c04c3d88e2)))) (q (q (q (w 0x18dc1584c3f87aa 0x310e10e85aa9883 0x29be16583a314dd 0xbe2622c6170b35) (w 0xe8c0a741c38386 0x311e30b86dc829f 0x147421984a50929 0x1f4c39d87b509be)) (q (w 0x1f1c5d187f70fea 0x10ce5508635187e 0x1b8c16588bd11d2 0x257429386b30dce) (w 0x53e165814e9893 0x312e01c8033090d 0x35a626c1550a01 0x1712627c1550142))) (q (q (w 0x1c43b14c518422 0x60c0584c538326 0x12942ed8c0298ab 0x1fd43df87b50a3a) (w 0x266c294853d0fee 0x1b8c31a8c3f1112 0x1acc37388bd11d2 0x6442bf8a6e894b)) (q (w 0x142c0848a2e98af 0x1e142bf89e113c6 0x72415b8c0b0f16 0x245c19e8c57094a) (w 0x142c09987488213 0x14a443687b50a3e 0x30bc4cd87f70fea 0x1c43b18c3f0d66)))))) (q (q (q (q (q (w 0xe02252c3d507a6 0x18343f782470efa 0xe8c097898f0a3e 0x1af416581430a56) (w 0x1f743da85228703 0x1c0998c33092a 0xe840e482fb0186 0xb2c252857f00a6)) (q (w 0x1f1c39f8aa1147a 0x1c43b18193187e 0xf541e986e30c6a 0x1e1c086b30dce) (w 0x25bc4b585650212 0x22f44748aa10c62 0x245c444888b11d6 0x137435986e30c4e))) (q (q (w 0x4bc28f40719892 0x7262b686868213 0x185c4b7438185ca 0x53c0a482f687ab) (w 0x212c3c482cb0746 0x15120a4c84f15ea 0x1c220a5c53d0296 0x151439281070386)) (q (w 0x212c3c4853d0a52 0x22f4444884f15ea 0x39c21b833d11d2 0xb2c28587cd0a0e) (w 0x302c537886d1092 0x1acc4258789067a 0x30e42a24107922e 0x14f4294899b0ebe)))) (q (q (q (w 0x2bd43c48c0b0292 0x212c436850b109e 0xf4c00280988293 0x1d7c3a2873101ea) (w 0x15140b681930eba 0xcdc5f6814b08e2 0x142c28384370292 0x2bd43d0884b10da)) (q (w 0x23a445e8889109e 0x1acc42482cb0f9a 0x25bc2a68964800b 0x3d629581088133) (w 0x1c40838005122d 0x1c642b8612800b 0x2bd45d141078b36 0x30542de4109909e))) (q (q (w 0x300c243845708da 0x266c5f687f70f7e 0x21d419e8a6f1816 0x18c44a7862711aa) (w 0x28fa0a4c5db0086 0x121c5e3846d039a 0x1e344f08a4115ea 0x10c2ed81490f16)) (q (w 0x30fc4a787b70aca 0x254431386350c62 0x23544548aa10dc6 0x1c1426e86b310ea) (w 0x1acc3734149867a 0x26720a4c149029f 0x70e2a28bed031e 0x22a446a86350c6e))))) (q (q (q (q (w 0x11c44c044a58e0a 0x19840c7899b056a 0x176c2a28bed090e 0x21344bd87bf0086) (w 0xb2c0a3884f15ea 0x212c3c48c0b14de 0x129445488d5067a 0x2bd40a38a6f1816)) (q (w 0x524425884f0f12 0x1438282cb067a 0x15940034149812e 0x189c3188951129e) (w 0x235445486e31542 0x1acc43a887711ae 0x14382814909ba 0x2d440954007812e))) (q (q (w 0xe7c5e686dc894b 0x2cc06882fb1832 0x73435e8047094a 0x235c3158c1512a2) (w 0x196428983530d52 0x1c141a986a90b8e 0x2542252c5130f12 0x189c31585bf0aca)) (q (w 0x150c29487148aff 0x494061818d0e86 0x2c6405980950746 0x30e07082cb05f2) (w 0x86c5f9857f0cc1 0x11c2ed80c3039a 0x1d0460581ed129e 0x24bc19b831f063a)))) (q (q (q (w 0x23e428984a5170e 0x1acc165887511aa 0x2bd4426897b1596 0x1c144258789109e) (w 0x25c0a4800709ba 0x1e943f94007800a 0x1b9c21986e28187 0x22a446a86b30596)) (q (w 0x252c29388450a4e 0x38428541498e0a 0x25c00381488747 0x1c144864149800a) (w 0x160a48097000a 0x49c094815b0339 0x10ce4f187ba8293 0x119c2cd44a58a1e))) (q (q (w 0x1d0635e8c468e7f 0x141a3a1c55d0bcd 0x1564388474588de 0x1d2600289728ab3) (w 0x11cc28384330901 0x1d2438289548ebf 0x11a23a4c005012e 0x16923bec43b0952)) (q (w 0x24a20f9c55703e6 0x1c1448f47b78e92 0x1d2404b87b70f8f 0x1fbe15b8662812f) (w 0x14324f0c5530f99 0x2ffa517c039006a 0x209432c4a3d8d7a 0xb4017859a947f)))))))) (q (q (q (q (q (q (q (w 0x2772537c55f0c2e 0x18dc37249dd8c42 0xf4e35983d316a3 0x1cba5e3c0890cc1) (w 0x21b45564bcd9366 0x27b64f684e497ff 0x11ea60ac1cd0e69 0x3052617c441098a)) (q (w 0x10e42344c398bae 0x312614183c8988f 0xb0262bc9f50eb1 0x30c44304c5984f6) (w 0x8c01084e1028e 0x18d423888108043 0x4c00a803c8047 0x19fc3418b8c90c3))) (q (q (w 0x26662a98998971b 0x13f427f816513f9 0xbd433b857693fb 0x2d416782f69863) (w 0x82c1a8824098b7 0xc7c148832098bb 0x159c2b488308523 0x31861a3832a98bf)) (q (w 0xcac19783fd01f9 0xff634a85a903da 0x15d24cac1c71329 0x1a2422c8c63979a) (w 0x2d7633f8b5c98cb 0x319e36183f50729 0x30c640187891861 0x1a2c2a68bcd1829)))) (q (q (q (w 0x31a65098824979b 0x1172635c1df0b2d 0x31b6571839b0546 0xa3e34b81f9051d) (w 0x31be1cb82750739 0x2cd403484b30dad 0x31ce3cd867898e3 0x31c61db83b918e1)) (q (w 0x1b5c2cb81650fad 0xf1c4e947d78db2 0x274e36c86d7078a 0x31d61e283c700d1) (w 0x31de23a84771305 0x10c2d48111090d 0x44634a84730ba6 0x1a5428687950b51))) (q (q (w 0x31ee069831098f3 0x18640344c7d86be 0x73c39a46198c36 0x1cd631489848c37) (w 0xc3a4c2c6951471 0x1b6c36f867f0502 0x5f40ce4a39878a 0x228c1df887698ff)) (q (w 0x2ab2641c8b71903 0x321e3cc8c858eb6 0x322634c80ed063e 0x2c1df83af05d9) (w 0xbfc6414c8b801a 0x322c43b42ff916e 0x323633f86ff0db6 0x48c15481970109))))) (q (q (q (q (w 0x323e01580290662 0x464042829f0855 0x133c28b8c8f01f2 0xd341f589e50dee) (w 0xb6c17183c91492 0x17437f86db191a 0x1a1458d867f00be 0x65c07c8122991b)) (q (w 0x21fa647c02b0052 0x147430b87eb11b2 0x3c030848b0942 0x32463218b8c91b3) (w 0x211c55b88311106 0xb1c007800d0016 0x2f2c4434c938106 0x304c2ee86171042))) (q (q (w 0x3c006800b10fe 0x19146284c138b8e 0x20c4441847b010a 0x304c4238ab71926) (w 0x1a0c647852711b2 0x20bc3468691058e 0x34005800f05b6 0x1acc3428b1b10f6)) (q (w 0x323444782e310e6 0x1b5c02785c7069a 0x279428b867f0e0a 0x23663428b1b0e0a) (w 0x21da58dc18d0a81 0x322c36d48d991b2 0x19fc46c88770e0a 0x2ab44d38a6691b3)))) (q (q (q (w 0x228e1ac88a2934f 0x21fc2ee89851041 0x1f4c43684df08b2 0x299e007800d0016) (w 0x228a628cb6710dd 0xf941f588b705fe 0x1bfc37c88a390ee 0x2f444c24c8d8cfe)) (q (w 0x14e2649c821191f 0x325e37b8c95899e 0x323437f867f1146 0x21fc2a589909933) (w 0x1a843f68b2b14a2 0x3c006800b06a2 0x1e1a528c4730d06 0x294435283310b8e))) (q (q (w 0x1f844da84730d2a 0x7e43f64787930a 0x3b419a835d0642 0x1e1c43788b71906) (w 0x20ac4c287e50f36 0x61c29a8b290a26 0x18441086951932 0x3234163868500ba)) (q (w 0x228c37b862711b2 0x3400786ff0cfe 0x2cac31247878016 0xbfc64186d90d42) (w 0x19fc341805f00c2 0x1a842e042ff8dfe 0xcc245bc683064a 0xbfc45b86a50b6a)))))) (q (q (q (q (q (w 0x61c29a8b2908f6 0x1e1c320864d010a 0x18445186f7099e 0x1bfc33f868500ba) (w 0xbfe46c800f191a 0x20c41e586410ae5 0x284c3cd8c15063e 0x3b455687dd0fca)) (q (w 0x3400585131056 0x1a2c34c86ff001e 0x1fdc58d4787866e 0x21ec28b8a670246) (w 0x21fc3f6868b0f0e 0xac01485dd0bc2 0xb744178525058e 0xbfc17188c310de))) (q (q (w 0x1a942e388d9191a 0x3400786ff0d4e 0x18429a47878016 0x189c4c848a380ba) (w 0xf2c43f86f70a96 0x1e6c433831f15ca 0x3b45b387e503f2 0x20ac23989850672)) (q (w 0x1e1c41088a30a26 0xb1c35286a70b8e 0xb7441786ff0cfe 0x2364005800d001e) (w 0xbfc171886f0d32 0x152c2e589908f0f 0x11ec2e0882108e6 0xf2c37b8627099e)))) (q (q (q (w 0x1e6c190831f03da 0x3b4556887f0fca 0x144c350882b1656 0xb1c34286831652) (w 0x3c64686ff0cfe 0x21bc34c800b001a 0x1e1c19a82ff05c6 0x236402e80610a6a)) (q (w 0x1e1e3448bac85ff 0x22da528c35910ed 0x141c41b888308da 0x340058aad130a) (w 0x29ec4374a67801e 0x1a0c2e088b703da 0x22de3508335058e 0x16fc0f6832518a1))) (q (q (w 0x22dc236847b0c86 0x152c2a688831062 0x1f743f287cd0f36 0x21fc417868b14ce) (w 0x20ac3588b2b14a2 0x228c59485130d42 0x236416386850d06 0x1a44005800d001e)) (q (w 0x1892192c2ff111e 0x1b6421685dd04e2 0x1c1442c8c8b0d4a 0x34030800b1072) (w 0x19fc341805f001e 0x21fc5e687ec84e3 0x2c2e385dd0bc2 0x1a451c00f001a))))) (q (q (q (q (w 0x317443f87ed0d16 0x2e3444388a31656 0xb6c171882f10e6 0x1314266819b04e2) (w 0x11ec23e80810106 0x1a0c02e8029005a 0x1ac41928691058e 0x3c00682ff111e)) (q (w 0x189c5ec40078016 0x1a4434185bd04e3 0x3ac14a8ba0916f 0x28b43718aa108ae) (w 0x300c541850b0a3a 0x1efc43687b50e1e 0x10c3fb87f50fe6 0x21fc3f6853d0046))) (q (q (w 0x22dc2e385dd0bc2 0x2154007800d0016 0x324c358869110ba 0x1494289882b000e) (w 0x2c006800f11b2 0x18429a82ff111e 0x672003c8d900ba 0xbfe095812702f2)) (q (w 0x1a9c42ac70510ed 0x26c2003c325000e 0x2aa455643258d32 0x1cd242ec68d017e) (w 0x1a9a45bc4730aa6 0x27b417c48d986ce 0xbe24f6c4590d1a 0x1c22528c1cd1532)))) (q (q (q (w 0x48a533c54f0aa2 0x60c1cc4a7b830a 0x6442a34a998312 0x151e12f860c8323) (w 0x2aa610383e70661 0x98a58dc7010db1 0x189c3754b298712 0x2e860e387109657)) (q (w 0x152c41886411105 0x3c006800b0a9a 0x5440a684e298a3 0x5465b08660829b) (w 0xb0252bc70114ad 0x154c0ff4c83853e 0x1c41a4c8b8c52 0x1e007800d0016))) (q (q (w 0x1fa443583a90729 0x3400582d10592 0x1972646c007001e 0x209c1b1823d055e) (w 0xb4645873b10ce 0x172434b85530052 0x1a2c128886a9927 0x21cc16886b71926)) (q (w 0x1c0c35d86f907ca 0x18443f86251116 0x133c313886f00be 0x85c007800b1042) (w 0x191c443800d0c96 0x1c0c41a4c93810a 0x3266007800d0016 0xb4464683e50fd1))))))) (q (q (q (q (q (w 0x3236007800d0016 0x21aa64dc3590625 0x1c19a8337154e 0x2a9e1df831490d7) (w 0x3276003802b005a 0x327e1f283af0729 0x1a5c0fc886b136d 0x219c5bd8834936f)) (q (w 0x3400583cb136e 0x154c37c8627001e 0x3c005800d1042 0x173c4438c99191a) (w 0x3c006800b1042 0x191c1328c930d76 0x3404284cf0c96 0x1fa2042c86f00be))) (q (q (w 0x3400586b7193e 0x1be24dbc007001e 0xfb435d8c990a72 0x326a042c0850106) (w 0x3236003802b005a 0xac01483650245 0x2f362eb8bcc9927 0x26dc4518a4f10fe)) (q (w 0x220c320888704ca 0x17c017802d03f2 0x3c646882f0592 0x1d3a441c00d0016) (w 0x208443f85c718a2 0x21645bd83630482 0xc840f6888310ce 0x323441782c90672)))) (q (q (q (w 0x3c006800b005a 0x1a6438186270052 0x1f944da879b01da 0x324c4158aad0fc2) (w 0x1c0c37c818702fa 0x1fc007800d0016 0x21435d883507de 0x21bc007800d0016)) (q (w 0x220e079850a810b 0x340058b131069 0x1b6a451c085001e 0x21e46498535081a) (w 0x1bdc1e58c8910c6 0x1c0435d805d00c2 0x3c64e882f0592 0x3441a800d0016))) (q (q (w 0x228c00588c3001e 0x8f2206c86f010a 0xb41f68217082a 0x219c42c83350052) (w 0x218c649870110d6 0x3c64e882f0672 0x21bc206888b001a 0x1bdc451800b1186)) (q (w 0x21604286bb0e02 0x40a206c1ed1399 0xd940958127032e 0x219e01580290016) (w 0x21cc1e882d11911 0x228e3c38c1290d7 0x1b6c36c85250d4a 0x26de2a58b1c9187))))) (q (q (q (q (w 0x1b5c43f867b0e7d 0x149c35288a30f0e 0x219c289887b0a6a 0x184016886306ca) (w 0x223c007870500ba 0xce44354061810a 0x21bc64e882f00c2 0x340078085111e)) (q (w 0x3400588350016 0x4b41cb4061801e 0x1b9c435c51f0796 0x3a418f48a38d62) (w 0x1712074c69307b2 0x7344f64c138426 0xc7c3da886a93db 0x142c3ee87e50f36))) (q (q (w 0x1c19c80ed0d62 0x21ae35f82c90d26 0xd9428988c310f5 0x1c5c417886b10c6) (w 0x34005800f005a 0x1afc38286db0a4a 0x1a345284863875e 0x21ac415487b817e)) (q (w 0x223c437886310ce 0xb438b882f010a 0x222c38286db0a4a 0x3400783af0d7e) (w 0x269a030c0610016 0x1afc36d40858d1a 0x218e2f086a88e2f 0x4ac433c1790205)))) (q (q (w 0x21be3158b0a90d7 0x141a461c6bf0db9 0x9941cd447188e2 0x29461558406934f) (w 0xe72628c2a10c19 0x144c41a4c8d84be 0x18603088769927 0x311264cc1350f05)) (q (w 0x46407e4c458abe 0x85403f829b0856 0x2b9435386a50bba 0xd34382832b065a) (w 0x222c003800d0016 0x11980c2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1677910021),(1,15089787958356128956422),(2,628927947817533868759673430069),(3,1466501),(4,14794586003383372529668),(8,927837191354343568),(9,927837191689978000),(10,927848737300267152),(14,954869784503271508),(15,106663500726277),(16,5608332646754361425925),(17,69827176611919),(24,106663500726279),(29,106663500726409),(30,873787398286360708),(31,873790147803627652),(32,896322989347455108),(34,10201727113),(35,1376393),(39,1153058409375342775),(40,136904768495799),(42,15089778950057228369924),(48,1491077),(56,619041354937035039792900145317),(60,873787398823231620),(61,873794545850138756),(62,932351786366419076),(66,414377898653687833),(72,1712334),(75,9371756729744275439675),(76,136355147186275),(78,15532383704339938705427),(97,2892123),(107,810733705035423890),(108,954848893111279762),(109,954862087250813074),(110,954862087519248530),(111,954862087519273109),(116,93696436745360302324047897),(122,190223699370013),(126,86871620378770),(127,100065759912082),(128,122607761555607),(129,100066162565266),(131,5071186779644301834546367811715240),(132,3137621),(133,1148521271623344282),(136,463924640440696857),(140,125907034947717),(154,3252519),(163,11363716797751741530117),(164,65289078637663483025604744),(165,2883613),(166,1531287650685132829),(167,1720444884563247163),(168,7464694292635542082515953948966959),(184,76775423599116290181890149),(185,1062977070912282820),(186,15975159608603635302422),(187,10805797016),(200,193520220741657),(201,1297054836638056472),(205,88521290514584),(206,105563922088092),(207,105563922088088),(214,124825206662251983023669283),(225,7139601313035786873713573201231876),(228,1126029113553207459),(241,810742502202319010),(242,1026915284316102818),(243,1026919682362613922),(244,1026919682631049378),(245,1026919682631073957),(249,108203214782563847118331939),(253,2089281327771555914135819929124868),(255,20273120547288536370527401496795299881),(256,10847144907794660253730),(265,819750800968704162),(266,1035923583082487970),(267,1035927981531652258),(271,140753260814524),(272,1053961619547922469),(273,1053961619816718437),(274,1148524020133961878),(296,1153058959399592117),(312,1076430138118160476),(327,107900688152732862616363049),(328,93696104703966975552249878),(329,136904768495800),(331,1153057858344460394),(344,1657385142991577129),(348,1369121227842879528),(352,97318457409704),(353,105564995961004),(354,105564995961000),(377,11363464596172608667668),(382,1148524020402397338),(383,65289078637662383513960584),(386,1810577),(389,17249018001),(402,11437260579666835947545),(437,74961259993875254596665493),(438,7859159751647963676819),(442,21103076649220553042591711637287256068),(443,3514697),(444,1153058409308528856),(445,3514649),(448,1126029113553248419),(465,22952468598),(489,1720444884563222575),(490,136355348521066),(493,193137688850243785514731831302),(510,487326722305566030802094494511378922750022),(512,1144019871287689398),(513,23624130592),(517,105016045543569),(518,103671550775930616767987734),(536,812186592599971418775889182724),(537,2810185),(558,1067481766225600674),(563,116561924366530),(564,125358017388738),(565,125358554316997),(568,22952198223),(573,13826056386),(574,15436669122),(575,9445791428762664042628),(594,180877582188566),(607,8449626716386306343107),(608,9445791437560099242116),(617,1121523313090568337),(618,1712332),(624,188421),(627,14610172612439680614406),(667,2080991),(669,1126024165750907043),(675,75566645439072129009541295),(684,119989835645858775448993796),(697,1153061708312854715),(700,1603338648727093284),(702,9187302805307043135638),(703,8560329687279411912815),(727,7047507516554327998622),(780,8744815162755311075460),(781,107598678072269438676541485),(797,202318663213097),(813,210565000421417),(828,15938536383718563266610),(853,4501537042519747739698),(900,14351864145614343290884),(901,35062686146509021792206868),(902,14499438098204019703812),(903,3383679),(904,14647012050793696116740),(905,1153058409375342773),(906,14794631044877875544068),(907,140752253845691),(908,8707903660214080536745),(909,2892105),(910,8781690634857772146851),(911,23690281008),(912,3547433),(913,27716927510),(914,14315015698961427202052),(915,188181697009966716149051817988),(916,14610163604140780027908),(917,15495544262687186960406),(918,14942204997467551956996),(919,15643388478539210440754),(920,14351918195407746891782),(921,2924853),(922,13208350699117685260358),(923,15237560108917600305202),(924,1126029114828538034),(925,15532708014096953131058),(926,1121527164602982598),(927,71335072983978957992378532),(928,129207985995964),(929,1117020816062308520),(930,22952198211),(931,856730073757130737513176973404),(932,76773431130065104401817653),(935,13208400242012188368994),(936,2548009),(937,3547417),(938,1121523865061073065),(939,1148555359772221621),(940,15790962431128886853682),(941,3514711),(943,64878166204484),(946,3514715),(947,3186983),(949,186924762046469),(950,9445854468160719593477),(952,3449129),(953,287233524912201906521758793748),(954,3219773),(955,1153058958325850293),(957,1121496924677259414),(958,15302484165),(960,1026937270186041428),(963,6778749013),(964,3449141),(967,3547445),(968,2924855),(970,2941271),(971,2941239),(973,3547447),(974,3252537),(975,1153058408301502617),(976,3416379),(978,3383643),(980,3407964),(984,14228807843),(985,106663500726289),(986,3416411),(987,76775939941329812354662459),(991,3449161),(992,136902151151761),(993,2695479),(994,3187019),(995,141303955750964),(997,186924762046484),(998,15385134061507276718130),(1000,106664776065169),(1001,3449173),(1003,5192915899889653996629841604116612),(1005,22884573209),(1007,25703661590),(1009,106663500726417),(1011,106115422937242),(1012,873800593164091450),(1014,873790697559441448),(1015,202317119201321),(1016,75566645439072129009705165),(1021,103669742742809814099181590),(1022,1026927378541199460),(1024,22952861814),(1025,3449189),(1026,23622574105),(1029,24092983400),(1031,954869236425367636),(1032,572024230805094470),(1035,3383659),(1036,3416427),(1038,3481963),(1040,1035934577795940454),(1044,3023201),(1045,873787398353469464),(1047,873797294629208116),(1048,1053948976305422442),(1049,1144020968852832382),(1050,136352462291090),(1051,873798394140835894),(1052,106665514123410),(1053,12886352043),(1054,125356406562981),(1055,104466155479194),(1056,1612358492500041798),(1057,31133566367626358103097385),(1058,3137628),(1059,4353913543736966160434),(1064,1153058409375342761),(1065,107598678058758090038550569),(1066,17249017989),(1067,98967523492005),(1068,1153058409308233897),(1069,2793564),(1070,25691887528331534368391193),(1071,9224444022773874507949),(1072,62266099888742817472839812),(1073,1121523315305283753),(1075,100066363891858),(1077,534845714274290528294783828104),(1078,3449175),(1079,1720444884563615806),(1084,1153058408100274329),(1085,257522056684503089815849607193),(1089,188024407646239),(1096,68916889258320926755881154),(1097,68915560935102388437794964),(1099,8412674665499403288723),(1101,9187311813598091051032),(1103,71939609680752668994322564),(1105,7748737198666924129055113772712028),(1107,3935257936545192331395960245731460),(1109,1126024165952233619),(1111,972894631594852509),(1113,619041959399944849308121579690),(1115,196819762872423),(1117,68915708522567426532245652),(1119,1071984270166769859),(1121,129757137567931),(1132,1153058408301404313),(1149,954846689523851287),(1210,136354878750825),(1211,8560320698773868552361),(1212,6789217068525546659988),(1213,3481969),(1214,8560329705973257527465),(1215,9224444023324234260675),(1216,14462598659850004201478),(1217,1582191371073917402547305542893572),(1218,2801767),(1219,115457101795695841518247991),(1220,1720444884026351671),(1221,8560329690579088072873),(1222,9224241336049013792922),(1223,1067482314773233796),(1224,495453140528414790),(1225,3383607),(1226,16783045073338545240328046391137976324),(1227,1541626551262151142884897198227460),(1228,13208400240362920927270),(1229,14499483139698522718212),(1230,1582216129875072045039775274549252),(1231,4827795385798881102874204188049540),(1232,572022031244943464),(1233,8744815140767158894724),(1234,5050904368227150619115949481279620),(1235,5071181813677716569863006922752154),(1236,1126029114962755762),(1237,9408915967110395953323),(1238,767558491468922935149192429609),(1239,1531287651759128661),(1240,93696104730989123407855641),(1241,3481957),(1242,3481959),(1243,36876591452321773685096498),(1244,255039224581488759049312927748),(1245,1126025815018324131),(1246,140754267250891),(1247,1076469725167599760),(1248,13355992209000575574090),(1249,1121523314097201315),(1250,13355992209000575574058),(1251,1071985917487964323),(1252,8560320698774942400676),(1253,1342104578082299938),(1254,103669742715787666243502102),(1255,13134604255219493412900),(1256,13134550210374361849892),(1257,77380476890330948059660420),(1258,3383655),(1259,3137865),(1260,572024230805094503),(1261,3137879),(1262,1067479016238350468),(1263,27716927558),(1264,126035018231867611479334962),(1265,3383639),(1266,1153058408301600951),(1267,1148555359772442817),(1268,7121267470701444776086),(1269,3416405),(1270,30528513143992636831768596),(1271,1607848844820389956),(1272,1607848844350488596),(1273,136903694753976),(1274,3514709),(1275,918840439540416644),(1276,93393356740221557004337160),(1277,1121500773102297238),(1278,4645206653716252189627536037249156),(1279,4353954069535468863508),(1280,869297544769233046),(1281,122605748281490),(1282,9445602264933259976864),(1283,1720444884832141391),(1284,1126029113754673330),(1285,25703661638),(1286,1603338098971156521),(1287,3137893),(1288,1071985919501590726),(1289,3416421),(1290,2924873),(1291,636371306339849827826594889924),(1292,1153058409375244441),(1293,3416373),(1294,1153058408301600949),(1295,1153058408301519029),(1296,927846537807249552),(1297,1121523865061089461),(1298,3137889),(1299,1589840495638397038),(1300,9445881521098727342287),(1301,107900466575597107100811272),(1302,210015244730430),(1303,22952198151),(1304,8781695141208057634985),(1305,1126029113553232035),(1306,77378373745326615895974041),(1307,195720049893381),(1308,1153042463235416237),(1309,71939794188723605458084010),(1310,9445791415016285667460),(1311,27918188648),(1312,3481929),(1313,70124818809618394554597512),(1314,869295895300423828),(1315,3514460),(1316,140202632290487),(1317,126455112343653),(1318,1153058958325850269),(1319,1044962122512498852),(1320,9372022455321329320094),(1321,15302197353),(1322,121510263562434),(1323,9408965499557860876432),(1324,1153058957386408130),(1325,70126220762173494508462216),(1326,35969380511212844699951129),(1327,856686849345624487141763497988),(1328,180326887120964),(1329,35062686146509022262108228),(1330,13134604255219359170645),(1331,14352021807335429160964),(1332,1603345245797105749),(1333,77380661164111953778835616),(1334,102264312602675),(1335,15772459141),(1336,75264192375509168277454984),(1337,60480119693410),(1338,12629004745080765877029493596563226628),(1339,197369317081156),(1340,9445881521099196973214),(1341,57732997009081030029770888),(1342,1540295948444819481),(1343,18445208847524088707027657206951624708),(1344,855787295844221098),(1345,1477237859160711176),(1346,1148555360644989148),(1347,13208440772759567261734),(1348,1153058409375244457),(1349,4280126564140774252569),(1350,69827176611943),(1351,9445854468159109587007),(1352,9187523484437563342993),(1353,1121499673590669476),(1354,842272648067317908),(1355,1040457421158785193),(1356,9224376442938323189919),(1357,68623870008747078466885314909317414916),(1358,1126024165750923445),(1359,314472437570291788827159445540),(1360,210015244697707),(1361,2810165),(1362,75264192600692998406480008),(1363,869294245831540884),(1364,7121271975400382472342),(1365,954879131560091793),(1366,22951682073),(1367,75566202501015186701631644),(1368,1531274456545533977),(1369,69826908086376),(1370,93091014622876103306715156),(1371,56631627579477),(1372,756684458903920679),(1373,128658296316003),(1374,9445881521098995851486),(1375,2810167),(1376,810746350493016209),(1377,1826961),(1378,9224444023324234539210),(1379,3449191),(1380,3137895),(1381,3449143),(1382,3137847),(1383,115759000938956105846243366),(1384,886400735498763035597200613417),(1385,762606126184761796834097397785),(1386,22012551236),(1387,28253675588),(1388,619042261631404247767808622746),(1389,190225914478684),(1390,13208400240362920927302),(1391,869299743725068346),(1392,65289853400927223680278664),(1393,9224227824150620053658),(1394,1153058409173942441),(1395,3137905),(1396,25703596136),(1397,572024230805094504),(1398,2892119),(1399,1148554807130644625),(1400,1121513417351569553),(1401,591806673925196236353848246467),(1402,3514721),(1403,210563859546160),(1404,140754603065566),(1405,1058471820607840434),(1406,828762948696850495),(1407,1121513415472455732),(1408,1616862093402620014),(1409,28522168424),(1410,3375196),(1411,9224412494276874133685),(1412,124804301578351),(1413,14093884494345342378046),(1414,1148554808674230456),(1415,13134604254669603356740),(1416,93696104730989123407880217),(1417,140204444598494),(1418,136902150856756),(1419,24093048902),(1420,93091568025199964062130212),(1421,1148555359772221628),(1422,4501537042519411966002),(1423,107900909315477521983488036),(1424,1477237857080123417),(1425,125358553604149),(1426,102266795630643),(1427,69826908086313),(1428,6973675499864565571746),(1429,1720506457818841150),(1430,869295345343127705),(1431,524942193923226595085950009476),(1432,923343489412317364),(1433,9482495752530923241638),(1434,995412627181142148),(1435,4686022494356884643895),(1436,1720444884831625247),(1437,130307833233565),(1438,1040435979809480854),(1439,139653412741222),(1440,102266796171322),(1441,17047142519),(1442,115459500142646350010236987),(1443,94905362862215256288452634),(1444,8523251547150365376681),(1445,1612358492500041766),(1446,9224444022774076031146),(1447,8523251548799699968169),(1448,14093884496544902135855),(1449,75566534551416262752616611),(1450,14093884496544902504551),(1451,25703145497),(1452,9224227824150619938979),(1453,1053967671694106769),(1454,1153051259932467379),(1455,77378373754336014710841497),(1456,93696104703966975552266287),(1457,13614269150628454187070),(1458,16040648898),(1459,315282214042779673),(1460,27649753192),(1461,136904768495785),(1462,75566534551416262752616621),(1463,75566091829558493723377823),(1464,75566018042582198885171357),(1465,77378373754336014710841499),(1466,1153058408100192409),(1467,136904567169193),(1468,136905036931259),(1469,1153058409174016169),(1470,1121522215793655977),(1471,210015244214327),(1472,188021186420761),(1473,115461049669148541612638267),(1474,14094177265709348806778),(1475,864791192536604731),(1476,1873567272162738286),(1477,8338932739496235008195),(1478,71939757146614470708412578),(1479,619041959399944858654171676834),(1480,8707894651364686012580),(1481,122606352302232),(1482,7859182271295569412253),(1483,105564391415909),(1484,93696104730990772742447142),(1485,14094177265709348806715),(1486,1720480623255535743),(1487,14499618266382263214146),(1488,982954919004746136508650536964),(1489,2883669),(1490,38387896309806996313137202),(1491,287229897544258083497785458713),(1492,1531287651759071309),(1493,1153058409375260825),(1494,63778453160021),(1495,188180185373013794954013704196),(1496,7785455701),(1497,77380476845302100222591171),(1498,14130755464495027208242),(1499,314473646569938908846464884786),(1500,8486326531056171548839),(1501,1153058408033091736),(1502,631421662024073353997434134586),(1503,1544804499364692078),(1504,572024230804947006),(1505,9445791432610954739844),(1506,93696437024585678647123990),(1507,202317522337809),(1508,302093037177410961181265010738),(1509,60480321028199),(1510,36876591411788274305744937),(1511,193531228405821),(1512,2809948),(1513,7919599686),(1514,2883601),(1515,1153058959399747787),(1516,572024230805094492),(1517,7919542342),(1518,8560320698774942179491),(1519,121510263619773),(1520,1153050712794243284),(1521,960664442326796289785557286916),(1522,572024230805037148),(1523,571694649324557965884052447931441430446084),(1524,70126147164355531113824418),(1525,136355146358895),(1526,2883661),(1527,4665206772184756009858194104090628),(1528,1153038615481647210),(1529,1121524413205626980),(1530,1121523316177797284),(1531,12987804915163755413528),(1532,8539926922006708707957230795456562),(1533,1720444883825025079),(1534,17115818597420148480787023611411087364),(1535,28253282329),(1536,13134550210372348321833),(1537,1477237856945905689),(1538,62266099929281262238433412),(1539,77379480572492335946268831),(1540,756688303973269527),(1541,93091568020694714965925929),(1542,1121502422502916120),(1543,128655746392175),(1544,1053967665653997668),(1545,589329282504743889796995547298),(1546,107598678072269438676541481),(1547,126456723136623),(1548,8744621467838354284655),(1549,302093037177424473629816930340),(1550,837765199746654375),(1551,1062978720246833316),(1552,14499595759925105573892),(1553,140754266333245),(1554,1053941277374930996),(1555,1035926878865449012),(1556,1053941275630002228),(1557,13245311748956968730674),(1558,12544308438262509641747),(1559,1663175),(1560,1042380575764436679594187595812),(1561,188024407367699),(1562,74961001748459372992938128),(1563,117571984006647109285625860),(1564,13134604256868626243625),(1565,927840490963058740),(1566,180326886924296),(1567,118479416146543790858043398),(1568,1657394488840413225),(1569,7261394825205866787596873859670025),(1570,129207985799332),(1571,125358017405125),(1572,8744621485983115149468),(1573,22012559367),(1574,8117526774614708166811),(1575,98966449619093),(1576,75566645439072129009442983),(1577,193132549993065123368197554182),(1578,67405362877754689415446675),(1579,12581228962303424872498),(1580,103915728519336),(1581,93091568025198314593132563),(1582,75264192600692997936677000),(1583,1053969321632612458),(1584,9187334333254019203238),(1585,302093037177424473629817077810),(1586,36876591398277478443819058),(1587,9408686257138436554922),(1588,3023205),(1589,8707908163813707784361),(1590,5071189255220636141737284585406618),(1591,9224227823600260194458),(1592,633900865837040903515031076996),(1593,11474424317880851775538),(1594,918838239980290180),(1595,2089263990565602016948735816286212),(1596,3837386691973973590038),(1597,7859159753297432559769),(1598,9187437918794227794073),(1599,122608432717980),(1600,12349513861),(1601,131403519197352),(1602,28790153241),(1603,20871307289),(1604,279253966913945625),(1605,2474746160557571981953450547494953),(1606,75566534551415712392798362),(1607,843868),(1608,581901641568073349944506171554),(1609,8006846301374076100754),(1610,16040845470),(1611,9445881521098190209182),(1612,2498855),(1615,9408965483614136844458)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2176899,get4 s2176899 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2176899 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bda63cc47318f1 0x46443b4c9b8d76 0xbc0168bf48233 0x2fd61538214805f) (w 0x1cd43cac7950a19 0x3842a9869508e6 0x20840308007065e 0x2c2e38a6f110e)) (q (w 0x4642f18bf5001e 0xbe006888b005e 0xbc08cc34d10ed 0x182017c88b00c2) (w 0x1a9208cc88b0232 0xbc08c885590aa 0xa74161402f9116 0x221e2f08c5c8233))) (q (q (w 0xb60308029005a 0x1a92537c6910a15 0x1c140ce4c5d8e06 0x144c095812702f2) (w 0x174015802916ea 0x1c144f2402980c2 0xff202ec0610057 0x18c43f0888f136a)) (q (w 0x1c23989910a0e 0x152c014800b00c2 0xbc43f85c90d2a 0x1b9a1fec02d1042) (w 0x149c3c34c9d8d62 0x215642a888a8f0f 0x7344f6867713a1 0x201c1bb8a608cef)))) (q (q (q (w 0x15d4017887f08b2 0x1a2c01688210a96 0x2c0078c81105e 0xbc43f8459001a) (w 0x11642e38c00805b 0x137a445c02f10fe 0x222c40389f50a4e 0x171c22c802d0fda)) (q (w 0x3c640882f0d16 0xbc43f800d0016 0x3400583fc805b 0xfa407e43fd801e) (w 0x2c195832f1117 0x10aa4f6c061000e 0xca403f81790582 0x18402f800b01fa))) (q (q (w 0x1d24348888e80bf 0x2804196887307d6 0x1a6c1fe89ed00be 0xb400e802900ba) (w 0x2c640882f0d16 0x184003800f001a 0x215443b802f10fe 0xa61548c50800f)) (q (w 0x3400580071069 0xa410a4007801e 0xb61a688348053 0x19da017c0e10665) (w 0x1a2c2ec845913e2 0x1c016883880bb 0x2c007800d00c2 0x2e0bf80fc800f))))) (q (q (q (q (w 0x151a006c6410ded 0x3e36285650c8a 0xcc2016c0bf00b9 0xb3417c405d8692) (w 0xf7c5a7405f838e 0x7144cb40618692 0x7120e5c1cb038b 0x26520e2c9cf10a6)) (q (w 0x20fa166c45b08a6 0xb7420443fd8826 0x57c0b184270622 0x1dec1ac87050db6) (w 0xfc01e807b106a 0x1c1e386bd00f2 0x1c3f1898f1072 0xc541ae81e48a8f))) (q (q (w 0x172463246778622 0x1ae441086970a96 0xb745c687e90c82 0x7452c8677058e) (w 0x1bfc36d853302c6 0x1f43bd88370a8e 0x1af401f803d00f6 0xf1c30b87fd0c3e)) (q (w 0x151e00387e3131e 0x189c318889f1041 0x20be2b285c48e93 0x20d2429c6410b89) (w 0x56409e45478a8e 0x21ce0af819a90ab 0x20d243bc6bf0811 0xefc212887f86b2)))) (q (q (q (w 0x265633f8310911f 0x10440af815b0db6 0x1aec43b4411877e 0x104443f842c90ef) (w 0x20d24f6c88f077e 0xc5c0cd811f143a 0x277425a86250502 0x1e403d88770db2)) (q (w 0x1f8c4f68a3d111e 0x1c1df887f085a 0x27b416d832e93db 0x1c01f803d10fe) (w 0x19fc4f4887693db 0x1ec44789ed0db6 0xefc03c803f007a 0x214441a4877800e))) (q (q (w 0x19fc160830f046e 0xefc03d86db1472 0x20d2428c00710ee 0x9e416082370d4a) (w 0x223e003807b061e 0x18940b181df062d 0x9f425a82c100d2 0x223c33f86d90a8e)) (q (w 0xefc03d87e310a2 0x214643f800710ee 0x98a3a4c0070e91 0x1c1441a487784e6) (w 0x189c2e2485190a2 0xebc453487f9042 0x1c1df840f0836 0x229e13d82c2911f)))))) (q (q (q (q (q (w 0x12724f4c2751651 0x223c41c49ed8952 0x223e33f86d70dba 0x171c4f8c6270cb1) (w 0x261441085c10b8a 0x1fdc3fc886d12f6 0x1a0c01f80410a7a 0x223e003888f0a4a)) (q (w 0x25ec4c2887f0cb1 0x14f43fb87f910da 0x1c341803f0082 0x188c3fe85250baa) (w 0x1c44787e3166a 0x28e635886e290ff 0x1a6c161824317d1 0x58436d87050d3e))) (q (q (w 0x19fc34184f701aa 0x11cc53b873494b3 0x170441085cf0aa6 0x140439ac44d0b1a) (w 0x10403d803b14b2 0x27743118683007e 0x223c30b88310fc6 0x1c43f8685106a)) (q (w 0x29863148bca94b3 0x1cd427d4a778b9e 0x10430b883114b2 0x223c3428683007e) (w 0x11a239ac00710fe 0x1a1427d8a598966 0x2ca639a887f111e 0x5841838c9301ad)))) (q (q (q (w 0x1cd452c85011652 0x1cd6342887f111e 0x1b6c41a87051071 0x1cd643f867f0e6a) (w 0xe62429c68310a5 0x268a43fc16502b2 0x1c4c7488f800e 0x1a60038068931f)) (q (w 0x27da4d1c0071349 0x1c59749a5800e 0x2ca60038b3493ef 0x10244fc007113d) (w 0x1c01f4041800e 0x1f6003807c807f 0x1e201ec0070079 0x1c03d4079800e))) (q (q (w 0x267e003899e80f7 0x2f0a260c0070981 0x1c6024b2f800e 0x27f600389fc966b) (w 0x11fa3ebc0070fad 0x1c51e447f800e 0x18660038618947b 0x21824eec00713b9)) (q (w 0x1c63a4861800e 0x30160038c709787 0x8f2003c00713a5 0x23c045823f0d42) (w 0x202c23985a693a7 0x136a2d3c54b0c4e 0x1a1c22380a509d6 0x116438544db8c2a))))) (q (q (q (q (w 0x33446d870b8d12 0x2cc26d856b0fc6 0x80c16d82630626 0x1cc02c83b50b5e) (w 0xf2226dc6bd00ea 0x16402b83eb07ea 0x15b40db88b298a3 0x136c62882170036)) (q (w 0x171c03a80770dee 0x1784471854b0d42 0x1af436d823111be 0x16402d85e30c4a) (w 0x171c2d383050d36 0x178c46f85e111c6 0x3b447f423183da 0x1a6418e831f03f2))) (q (q (w 0x169e314892689b7 0x22ce2e784731322 0x36a632c16101ad 0x14b429e40db814a) (w 0x1a6434589b68a5b 0x4441549b78592 0x20ae4628013002a 0x4f2501c0ab1405)) (q (w 0x20da638c0cd01aa 0x233c0098011002a 0x2a6e35a8a9a98eb 0x10c60a8a15090d) (w 0x216250ac68b0baa 0xfb437b4c818e06 0x324e38086bb0c9a 0xc52650c2090b7d)))) (q (q (q (w 0x19f433f85010b26 0x17ba651c6db0dbe 0x32963348667091e 0x1af44c783c70db5) (w 0x32a61db86d8994f 0x1a2655c2dd18f5 0x1952656c4b502ca 0x32be15584090102)) (q (w 0x246a658c765109d 0x30361ac8c0d1562 0x2d42659c5e10ea9 0xa0c034428d851a) (w 0x16640b084b3196b 0x158c189830f0b2e 0xecc0344cb785be 0xb7418783b38762))) (q (q (w 0xc3c0b08cb49973 0x9843094cb58626 0x6406c4cbb8d8a 0xcb265ec16314aa) (w 0x325fac32f17ea 0xb741ca400d8d82 0xf0c4c74cbf876a 0x330e1a083109983)) (q (w 0x40a662c0d309f9 0x331e0958129013e 0x1a1a664c9e308e1 0x84a665c0ab0152) (w 0x2b7c4674b5996b2 0x26c2666c2c90596 0x2962667c7cd0f26 0xcdc4214cd1887e))))))) (q (q (q (q (q (q (w 0x17e420586f699a7 0x16c35185810c4a 0x1b6c35386d700b2 0x1792205c3050cf6) (w 0x23453545f986ba 0x10fc2344a6b811e 0x335e56486e499ab 0x299632c8c6914c9)) (q (w 0x30ec34585c70a92 0x16c31285650bf2 0x102c4778b0900b2 0x1a9c182867b0dae) (w 0x1dc03a80730d46 0x224446d440b91be 0x1b5c312856b0816 0x1a0433d805900b6))) (q (q (w 0x160436b440b860a 0xc1433d86a30816 0x208c3878aa08817 0x102e185840a8bf3) (w 0x1594471868f1471 0x29a63448a6898d3 0x239c2e7862914e5 0x15242ae855f11c6)) (q (w 0x236c22c84e499b3 0x232266dc0b30d16 0x121c0f6804313a6 0x231434a84730b52) (w 0x238c0f48cdb0a26 0x1645ad85650ada 0xbbc2b8840b0a92 0xddc4fa87ff13aa)))) (q (q (q (w 0x335428049d5900e 0x189454249f58d02 0x11cc471856502e2 0x19ec02c84590902) (w 0x236c40383770d16 0x102c2b889d513ea 0x23ba4eac05b060a 0x8c41e5884d193a)) (q (w 0x2a441a8832d136a 0x7b410b809f0b52 0x232446d89d30a02 0x1d42ba8a0d08b2) (w 0xc1434186810a92 0x7a434a868b0816 0x1f8c02c82ef0ae2 0x238c239856d0ad6))) (q (q (w 0x21045648c6893eb 0x1b5c37f88ef1612 0x11cc4fa83050cf6 0x27542b8805b19aa) (w 0x8842bb49f591c6 0x8842b289f48443 0x102c2a4868b13aa 0x23343e088d68443)) (q (w 0x8862ea82210817 0x2f2a4d0c68f1341 0x29dc47349d58b9e 0x88466c88de93eb) (w 0x1a0c1a4832c8443 0x2a460f6823e950b 0x26c2110c22111d5 0x1c3c4c986e70cea))))) (q (q (q (q (w 0x2c2621e86869363 0x16524bec5df12f9 0xd245a44b5b889a 0x25c56f842a98d3) (w 0x23c04684d3069a 0x17743524adf8dc2 0x336e1f586f899b3 0x2ee61968bb90661)) (q (w 0x8f266ec2c905ed 0x7a266fc5e1042e 0x33861228243035e 0x1a243458aff11b5) (w 0x318616d8c6095ff 0x6fa671c6bf0d0d 0x152c2d24ce583d6 0x152c3448a6499cf))) (q (q (w 0x21ea674c5c90c62 0xd9446788c50592 0x25a43dc335069a 0x10b41d788d30d22) (w 0x23c04685d710f6 0x1f0461d86890dc2 0x232403b807500e6 0x238c46b870510b2)) (q (w 0x1a244d7487b99d2 0x33a656486ea935f 0x2242675c01901ad 0x35a448c01909b2) (w 0x10b2676c879143a 0xb441ac88d30752 0x1ac44db8b1d119a 0x23c04689e5119e)))) (q (q (q (w 0xc2c239854b0d1e 0x274c55c43a991ae 0x1d4467821716ce 0x1acc58e49b791c6) (w 0x280421588d3199a 0x6c0f489b7069a 0x30ec06b850108d2 0x1d402c805700b6)) (q (w 0x1dc182808f011a 0x238c3478473118a 0x26de289807301fa 0x189c3ac89c714d9) (w 0x1ac43f1849d0eb6 0x26dc26b85071322 0x1dc02d87c11876 0x1a3c239807500e6))) (q (q (w 0x1af434349b791c6 0x11a428080a314db 0x5c44db801909b2 0x152c2e5830b0752) (w 0x15c4110805b11c6 0x236c18288d70dc2 0x10cc53e417190f6 0x10c56f88cf090e)) (q (w 0x235c42c88c90bb2 0x1a4428988c502e2 0x235c382887b11b6 0xc843a882268753) (w 0x26c43c282f48867 0x10ac21683cb073e 0x10cc0f685c10d42 0x2b7c46780ed0592)))))) (q (q (q (q (q (w 0x7342ec833d0086 0x11b418588591192 0x1cc03b8c3b0752 0x884047808d00ea) (w 0x144c462817111ae 0x1f0443d88db0d22 0x135c234417191ae 0x33b2185c50309fa)) (q (w 0x5c4448830b0e0a 0x235c2b8805700b6 0x5c643d88db060a 0x235c0b8868b1629) (w 0xea60d981e882e3 0x23aa0b8c17111d5 0xcec46b88c91902 0x1c0435d86da8867))) (q (q (w 0x5c44778b19073e 0x2bbc46b4751839a 0x21ee0b888ef11d6 0x26c632c8bff104d) (w 0x21ee43d88cf0c4e 0x102e4738a150815 0x235c3818ac30de9 0x102c0b888ef0d82)) (q (w 0x11b42df85e11192 0x7b4110887b0b8a 0x15440d185768817 0x175420588ea90f7) (w 0x26de29388da8817 0x10c0e689f90ea1 0x320461d88c90d16 0x1d403980770f82)))) (q (q (q (w 0x10cc2ea840b060a 0x23bc4758aef119e 0x3204477475182e2 0x1d4446947c182e2) (w 0x1d460b888ef07ca 0x1a2c0e68a2b1829 0x10ac47383591876 0x1d40398077001a)) (q (w 0x23bc381808f011a 0x1d443e088c902e2 0x10cc3e088c90086 0x5c44778aef119e) (w 0x235c47585d50816 0x10ce3da851c8817 0x27da3a8c2c90641 0x1c043bb47c1835e))) (q (q (w 0xce461d49f98d76 0x1dc57783bf119e 0x285646b807500e6 0x8f23e0c0170f81) (w 0x22c35286a70462 0x3b463c4a2b811e 0x102c471854b03da 0x224406b4a7d919e)) (q (w 0x274c22c88db0616 0x22462b8805700b6 0x28ac448835114f9 0x273c2ba88c90382) (w 0x1dc61d868b141a 0x5c4477807500e6 0x102c471854b020a 0x274e4fc88d69123))))) (q (q (q (q (w 0x23ac37f86d71122 0x5c447783050d76 0x224620588e30b92 0x16a253ec5e50d49) (w 0x2ae62398695162e 0x23aa561c3e50ded 0x2b7e0b888ef0dfe 0x70446483631455)) (q (w 0x234c5928b191086 0xefc1d78aef1876 0x238c03a807300ee 0x2244404878f0816) (w 0x1b5c36d8a15073e 0x23bc56f86bb060a 0x102e47588d702e2 0x2334421c30513a5))) (q (q (w 0x5c4477840b0d16 0x231457f88ea8817 0x80c19548918816 0x274e130860c919b) (w 0x1b7250ac0b3062d 0x6c40f24aff876a 0xf2456f86da962b 0x15c57782db05c6)) (q (w 0xc140b888ef00b2 0x9121e4c67f11d6 0x22c03a836719be 0x23ac20588c5011e) (w 0x1cce3998b1895bf 0x2ffe19b81cd1802 0x2ffc46483a91455 0x1a9446985c708b2)))) (q (q (q (w 0x21e41b283af11b6 0x1b5c36d839f11ae 0x16403b8c3b0dfe 0x23142b8807500e6) (w 0x23ac18288910816 0x233c33f817111de 0x40c09143a98792 0x234045807311a7)) (q (w 0xea41af82e10792 0x28ae20588c511d6 0x214c5ffc4411719 0x15d42a588e30c82) (w 0x116427287d51366 0x5c447782230bb2 0x236c3e882dd1122 0x102c46288eb15e2))) (q (q (w 0x2b7c10988c90166 0x1d41e48a2b0612 0x1e7a111c3a905be 0x102c46282230dfe) (w 0xea40b888ef11d6 0x5c442188ee8447 0x40c628832a8753 0x1a9409182310156)) (q (w 0x22c03983670d4e 0x1b6c20588c5011a 0x1b5c11182210d0e 0x23bc35d88eb060a) (w 0x3144006423182e2 0x48c05585e50206 0x23404580730d4a 0x1a1c36d840b118a)))))))) (q (q (q (q (q (q (q (w 0x15c431282230442 0x23ac18286d700b6 0x1640b888ef0d76 0x235a118c3a90462) (w 0x102c462823106ca 0x21e446b423191d6 0x23141d482311556 0x88c11086870816)) (q (w 0x23ac0b888ef0d76 0x5c447788eb0dfe 0x88e381887882e3 0x84a118c5dd0d51) (w 0x1b0c34343a98372 0x144c1b386a88793 0x1d541b380d68817 0x237c2ef80570462))) (q (q (w 0x2a5c06b479f82e2 0x15c3cf851309ee 0x270a3cfc17111be 0x118c3f187d588f6) (w 0x1dc182879f0a02 0x29c23cfc17111be 0x11ec2e0484383be 0x34c1ad831290a7)) (q (w 0x23c04588429123 0x23e0b888df0bc6 0x1402205c5e30815 0xd9c469484388c6) (w 0x374046808b00e6 0x29aa02bc057011e 0x279a045c701075e 0x5c06b408d8d76)))) (q (q (q (w 0xb8c1fa832a811f 0x5c430b88de81af 0x18c44ef8b6881bb 0x1982469c4730d2a) (w 0x1b0430686271886 0x1a5411088b711ce 0x121c41188d311de 0x1a5458b84730f76)) (q (w 0x178c464858f10ae 0x177447184730b8e 0x1a544ef817111be 0x237c2ee88e308e6) (w 0x154c4c849c382e2 0x166c06e88e70c52 0x238c23982211386 0x171c0b888df0bba))) (q (q (w 0x2bc44db49c391d6 0x121c29e8043118a 0x1f844368a410fee 0x11cc4e1850708e6) (w 0x177446488e30d2a 0x237c2e388eb0bc6 0x3744fa49b782e2 0x5c446f82210b2a)) (q (w 0x6bc2e049c3936e 0x136426b847b0fc6 0x2aca4efc22100ee 0x27d647789e78d22) (w 0x1a1c051830918c9 0x277c27d85010a26 0xc1437f86db0b32 0x8840b888df0d76))))) (q (q (q (q (w 0x6c0d7885293bf 0x2b92429c22100ee 0x1cf411686550dfe 0x88403a80770b82) (w 0xbe2515c17111be 0x2fc19c8b811546 0x236c02b868d118a 0x11ec00c84430f3e)) (q (w 0x233c1648a2b08da 0x1dc61d8be909a6 0x3740e0807500e6 0x166447588530b2a) (w 0x238c110817111be 0x145a02bc9b71386 0x277c35180739432 0x23242ed89f50dfe))) (q (q (w 0x239c4758057152e 0x270c471859501ba 0x26dc0b888df0442 0x18a44d088ee80af) (w 0x1e7e55088e689a7 0x1a9427b85910625 0x237c1ac8a1d0fa2 0x2323e8c70302e2)) (q (w 0x237c18288db8b1a 0x1a1a4d0c05702e2 0x1a8c27489b78d76 0x23ac38182211342) (w 0x268602b805b08ce 0x238c0fc85530221 0x11ec06e85c111ce 0x237c11080770b2e)))) (q (q (q (w 0xea456088db02e2 0x88c46287d11342 0x15c03a805b08ce 0x232457788cf060a) (w 0x5c446f870316f6 0x22c176411191d6 0x26dc577830513f2 0x44400c801b087a)) (q (w 0x22e47580570442 0x1a3c3dd870f0f3d 0x238c56a808b11de 0x1d403b86550e7a) (w 0x15c21c808b089a 0x446475817111be 0x25fc30786c504c5 0x6c110807500b2))) (q (q (w 0x21640f1479f8876 0x1774352859706b2 0x1dc088879f0cae 0x15c110807500b2) (w 0x22c0b888df11d6 0x16647587050036 0x1cf447185cf09a5 0x37447386550223)) (q (w 0x5c446f807500ee 0x15c21c808b11d6 0x214c3f1405980b2 0x134e0b888df0bba) (w 0x119c26c822114d9 0x1e7e02b805b00b2 0x19fc3e8c7050dad 0x165c269879f060a)))))) (q (q (q (q (q (w 0x237c47582210bba 0x2762110c05902e2 0xc1634786310d62 0x22c11088ef11c6) (w 0x1ba44eb8c028443 0x21e446488c50bb6 0x18ac3828a8f16f6 0x237c11088e70d5e)) (q (w 0x23bc475844d02e2 0x16c02c84670116 0x11ec088405780ae 0x15c06e88e70caa) (w 0x1dc475808b00b2 0x15e0b888df00ea 0x1d7a02cc2e90d0d 0x15c46b405b8d1e))) (q (q (w 0x5c0ec89f680af 0x1de1e88b9880eb 0x1c5a045c6730dc5 0x1d4c3ec40dd875e) (w 0x5c60f1859a8223 0x2882110c0131669 0x82c4b544d380ae 0x4c44f4717922e)) (q (w 0x1d7e02b8011002a 0x20e2005c0a70015 0x15c0098011002a 0x4400a88208f3f) (w 0x317a3f1c0570026 0x6c443b48398aca 0x6f60de89e890a7 0x30722c3c58719a1)))) (q (q (q (w 0x158425f48778542 0x227e1718c66897f 0x20ba462c3491551 0x15b465d48c98c82) (w 0x235e35f8cbe919f 0x30b246dc6b3168d 0x1a2c02f48df8d1a 0x238e3488c9c80bf)) (q (w 0x29a2473c6c3193d 0x173c45b48eb8a9a 0x25fe2678b8e91df 0x186a07ac6b901e9) (w 0x1a44238461b8d16 0x268634c8b1088e3 0x2a824e1c68d15a5 0x1acc5a249d78d22))) (q (q (w 0x277e1b88b9a93b3 0x314a4f4c88117dd 0xce442e4087810e 0x27d63458c3090bb) (w 0x2e924fbc6b31705 0x1b840024a218d5e 0x28ae3468ba6800b 0xb32534c03918ed)) (q (w 0x940e542cd804a 0x72e34b8c8a804b 0x1942532c5d514c9 0x1a2327c64f0106) (w 0x30e2328c05702aa 0xce44d04a6b8d16 0x2176164885c9343 0x12510c68f1441))))) (q (q (q (q (w 0x17440e5400585de 0x29963448a648397 0xaa4110c0570441 0x29c60c289be94db) (w 0x1bda547c2ab0ca5 0x2aa61fd8aa38c92 0x2b72103c2070655 0x2492555c6b51856)) (q (w 0x152c58745a78b4e 0x15c00888609583 0x175422c848090c3 0x25040e6890a8903) (w 0x2474168891a95a7 0x2b7e1a6832a95ab 0x2bbe3e688490dd9 0x17c2578c2050481))) (q (q (w 0xb441914b0f848e 0x28945164b1187a2 0x1bf632686fc962f 0x11ec59ac01901f9) (w 0x9925a2c07f0106 0x12725a3c01b0936 0x31525b4c4c50882 0x2e0e3418681030e)) (q (w 0x11cc34a879511dd 0x7e42e985a8971f 0x2e963ad89849737 0x58c1884ba79026) (w 0x15c1da8a3d0db6 0x15c65386d697df 0x4400a87e89803 0x28ca60ac0570026)))) (q (q (q (w 0xefc49e4c1d8f62 0x1ae435686d9076a 0x182c1528262985b 0x14945de42638c26) (w 0x1ac44a486171282 0x30b44c78533127e 0x15c35c86ad1802 0x2e3433b8946977b)) (q (w 0x1bd40c48c15098e 0x187c36a8bbd0dee 0x1ac44a4861702c6 0x1ab46008c2d131e) (w 0x29e25dec0570d72 0x2ef4041807f0c92 0x1ae435686b11292 0x30b44c78533183a))) (q (q (w 0x29e602b86ad1802 0x19d449c83251205 0x259233ac7ff1326 0x19cc33386750aee) (w 0x19d42df89748ceb 0x8b411c83cb0c2e 0x79433b834306b6 0x18042ff82610382)) (q (w 0x2b8c1cd8315066a 0x58c53c82dd17de 0x1b544c7861f02b2 0x1ab46008c2d0c2e) (w 0x33a45a5422d80ae 0x84a11cc68f0c62 0x170445f86758552 0x6245b74a798d06))))))) (q (q (q (q (q (q (w 0x170453885be96df 0x1832538c057065e 0x22ea5dec057131e 0xc5a5f7c0cf06ae) (w 0xeca60ac2830502 0x12cc65a43b380ae 0x15c0ef8c6b0b32 0x1bdc5368332985b)) (q (w 0x15c00a8c349863 0x30e61408314986b 0x310e02b8bc30db2 0x20d62b085631069) (w 0x57c63d868509f9 0x4f2628c0d302ba 0xa942678b6f0022 0x2d741ca83970df2))) (q (q (w 0x1afc38083e50dee 0x60442a4b5d80ae 0x314e1cd839510ab 0x263a447c057111d) (w 0x15c034498f80ae 0x26fe02b89be80d3 0x2692022c0570089 0x15c59449a580ae)) (q (w 0x5602b80149653 0x4a008c0570021 0x15c4cf401380ae 0x130602b84c0933f) (w 0x3062597c057165d 0x15c4fe4c1980ae 0x1f5e02b87d693fb 0x28f223fc05708fd)))) (q (q (q (w 0x15c30c4a3d80ae 0x277602b89dc8c33 0x30125e1c0571785 0x15c0034c0580ae) (w 0x295e02b8a56800f 0x329a62ac057196d 0x15c65c4c5f80ae 0x319e02b8cac98cb)) (q (w 0xe5202bc0571981 0x1a40c083b704ae 0xdac18a4c77827a 0x27745c8436b861e) (w 0x26725c8c68100d2 0x1a045a64c79891e 0xee44ee4b4d8cfa 0x1a2645c6db0dae))) (q (q (w 0x327e1dc8c9d876e 0x166c23284ed0dba 0x1a2653c67d0d02 0xc521d6c3ad0756) (w 0x4f2656c68501aa 0x1b7265ac39b0302 0xc5465684ef13ba 0x2e4265bc6850cfa)) (q (w 0x2e4665b83c5078e 0x1a140ea83c50629 0x97612e801283ab 0x2d962df8b650b81) (w 0x11fa65bc1d1061d 0x2c045434cb98e0a 0x14c45e14a878c72 0x140a65dc6d90dae))))) (q (q (q (q (w 0x32fe4ee858d02c2 0x2db636283b716d9 0x1a2660c5e51431 0xcba1ddc3bd0776) (w 0x33c1884ccd8416 0x337e1f786f699a3 0x109c15f815f00d1 0xb02674c363084a)) (q (w 0x9f4034887f0532 0xe6214cc4b50d9a 0xd94034827702ee 0xa64214842502be) (w 0x5de25a86cd0e0a 0x4a214cca270a85 0x19344304543808e 0x76418946cd8c96))) (q (q (w 0x1bf433d85be944f 0xb02676c21107f6 0x9e41614cef84f2 0x362678c2430482) (w 0xd0c6664cf382c6 0xd0c5a44cf585b6 0x2c3c1ca4cf785b6 0x19143218860961f)) (q (w 0xf9c430832e99f3 0xfa426982db0682 0x4400a883299f7 0x33f61ef83969067) (w 0x25f267fc3491999 0x3e4198497d8aba 0x140408b84fa9a03 0x34161e189dc9a07)))) (q (q (q (w 0x34260468d078db6 0xe745b7827504c9 0x1cd25b7c18305c6 0x84a685c2e705ca) (w 0x4bc53a4d0d854e 0x15742ef85be825f 0x343e0ed831694eb 0x84a688c44d152d)) (q (w 0x15742de85c50bbe 0x2bc60e88af09a27 0x334603483bb19a1 0x20ca54ac2dd1529) (w 0xd5418b48338026 0xf3c4c04d1583be 0x2df40234d17879a 0x19ec3074d198256))) (q (q (w 0x1534631460f8c22 0x2c463498b108c23 0x346e0c2817f0739 0x20820fdc1fb0639) (w 0x1d24318862b1072 0x208634c89388e93 0x20e634c86951269 0xc3c18a835b01b1)) (q (w 0x1b5c1d787069a3b 0x283c2ba4d1f8dba 0x348e34a8b3e9a43 0x2aec4b1855312c1) (w 0x283e50789d69577 0x25b259fc68f167d 0x1a1a692c97114ee 0xd741874d278ad2)))))) (q (q (q (q (q (w 0x32de1ae8cb69a53 0x25aa695c35718f5 0xd041874d2d8d2a 0x2562698c3bb1a5f) (w 0x1a1a699c95b0aa6 0x34de2e28d358372 0x2e9c49288ef124d 0x1a4c49a4d39924a)) (q (w 0xa8c3064d3b8d1e 0xfe40094d3d8556 0x1a4c49c4d3f87ee 0x2e3e0768b8e9a83) (w 0x34ec49d869712d9 0x350e34889729a77 0x35164a486b712e1 0x351435986af1289))) (q (q (w 0x351e34489649a8b 0x26626a4c2db1489 0x1784609499983f2 0x352e1ad83109827) (w 0x24726a6c43908f5 0xb6c1894d4f95a6 0xffe04183fe9aa3 0x25b26a9c8ef129d)) (q (w 0xc52530c97114c2 0x18c44a14d558776 0x12a421d84669aaf 0x3096612892a9ab3) (w 0x1d7a3dbc7b7128d 0x1354268475f8caa 0x35066a089729ab7 0x2b721b6c2e106d9)))) (q (q (q (w 0xecc18a4add88e6 0x1a425486129abb 0x1d041db83b9070e 0x15242e28aba9abf) (w 0x358e04184089ac3 0x1e26b2c20b0b89 0xb440e540b18162 0x34c616d8d309acf)) (q (w 0x34526b4c2ab0de9 0x3b447b4d6b8776 0x35be1a18d509adb 0xc526b1c0811ac5) (w 0x21826b8c16302ca 0xb746ae4d73830a 0x1a0c2b680b09abb 0x35d612d86128163))) (q (q (w 0x269a6bbc2e30d0d 0xa124d3c3f105c6 0x25a26bcc2a3053a 0x49a6bdc6310c56) (w 0x219e095889710ce 0x24c26bec4750a0d 0x2c9456a4d7f87a2 0x15b412c861295ab)) (q (w 0x25943458928964b 0x360e0ed830e9b03 0x184a6c2c07f0cad 0xf26c3c60b054a) (w 0xb4449c4d89813e 0x36364c289589b17 0x21a25b9c15716e5 0x72c4784d8f828e))))) (q (q (q (q (w 0x364e55688fe9b23 0x365616d8343061d 0x20b26cbc0d109f9 0x29c01e437786ee) (w 0x251400289269b33 0x27dc5508944800b 0x254431c894e93ef 0x366e60b86e28c73)) (q (w 0x342c3434d9d8d66 0x367e07c88609a17 0x36861a58b9319b5 0x36258bcb170a79) (w 0x368e18a830f06be 0x23dc4968b8f1289 0x6d44494b8f9286 0xb6c1a38d510d0e))) (q (q (w 0x369e6c48bf49b4b 0x195a6d4c2110655 0x7042bc4dab9b0e 0xc54090830e9b5b) (w 0x36be130839c8243 0x1d7a2acc55909cd 0x1d7e03d807d00f2 0x17126d8c2c91799)) (q (w 0x2bda6d9c4cb099e 0x1b8a57bcaa10c56 0xba46d74db59af6 0x2d4e1748b529b5f) (w 0x36de49b885d1201 0x32726dccaa112a1 0x1b8a64ec6dd08be 0x348c6da46398c72)))) (q (q (q (w 0x354e6a989509b77 0x10a46decc830ded 0x351e6a3895c9b7f 0x2c8c49086891245) (w 0x370645989249647 0x24c26e1c54b0e9d 0x24e26e2c90f03f2 0x25526e3c96b0d2e)) (q (w 0x158c01e4dc9970e 0xa8c1324dcb8ac2 0x14626e6cae30736 0x373e27d850101a6) (w 0x334261ac0111869 0xfc40094cd186ae 0xb8c67e4dd187e6 0xeac13b839499fb))) (q (q (w 0x374e1d68cfc8757 0xc5a6eac5550b45 0x158c6d34dd7819e 0xb6c2cd83130ac2) (w 0x376607b803c9b4f 0xcb26edc81d1099 0x9cc58a4ddd99f6 0xe401b85a8962b)) (q (w 0x7dc31f8ce69bbf 0x378e5e186dc9bc3 0x11de31e84770b45 0x168e2b682e9133d) (w 0x233231ec1c11429 0x1a0c1cd48cd85ca 0x267e1db825b1aea 0x8f250ac6af16a9))))))))) (q (q (q (q (q (q (q (q (w 0xe520edc35503b6 0xb2c39b423d84a6 0x2d56151839684a7 0xe6a603c189180d) (w 0x5741884de585d2 0x9840df415d82b6 0x352c067898e9bcf 0xb342ba4d4b8dba)) (q (w 0xc5a166c54b139e 0x15d61ad81270476 0x1bda6f4c3610855 0x26144b04deb87f6) (w 0x94e35b82529bdb 0xc5a6f7c16d010d 0x4a26f8c35503a2 0x194a6f9c17b030a))) (q (q (w 0x1f26fac08100fe 0x37de26684c90896 0x1b721ffc08107fd 0x77c6b74df99676) (w 0x250c56e89449adf 0x37ee192890095bb 0x154c48a8253120d 0x166a6fec913122a)) (q (w 0x30d26ffc62303ae 0x208a700c3ed07de 0xcec1904823902e 0xcdc4944e0381da) (w 0x35fe6bf893e9c0b 0x1a1c5fa856b1b11 0xd1c51982db1b4a 0x2cc0e087729467)))) (q (q (q (w 0x1dce22c8311061e 0x1f3c4e8863d09c9 0x1dcc16387370ffe 0x1d6c3ac463d88b2) (w 0xd7c28988668ee7 0x2cc6a8486781a6 0x34f420249d18382 0x1d616f80749c0f)) (q (w 0x369a704ca7712b5 0x25c22c0c5850b02 0x2c322c2cd7b0c52 0x158c29d4da786b2) (w 0x36160408d848a77 0x1d3a705c63112cd 0xcf447a4c2b9856 0x28c06c4e0d866e))) (q (q (w 0x383e1408c15061e 0x29aa708cc5709bd 0x174c4884a0f941e 0x2f262a58bc89c27) (w 0x3856050815501b1 0x23e270bc27f00d1 0xcf40164e198672 0x386e1a386a4805b)) (q (w 0x184a70ec5610b29 0x356470fcd8710a6 0x388e0ec89c89c43 0x3152712cbab0a2d) (w 0x45c5fa4c5583b2 0x38a625686249c4f 0x185c2ca8e210b2d 0x185c60f4e218abe))))) (q (q (q (q (w 0x319e1418c66983f 0x2cfa4f6c43b13d9 0x13e465e4b3f8dc2 0x2bfe35f8afe997b) (w 0x289a5a3c083168d 0xd046a44a2785be 0x36be3628dae9a93 0x37fa5a9c6c516a5)) (q (w 0x1afc6024dff8ac6 0x295e35d8a56980b 0x2f12208c4190821 0x1af45de4bc58d26) (w 0x1c762b4871c977b 0x35d265bc2df196d 0x167c2c24d758d8a 0x76e15f81da8b0b))) (q (q (w 0x2f8250ac68f1429 0xebc5ae4be18982 0x29e600d8a7896bb 0x1d3a5cdc6971735) (w 0x1b5465f474f8d2a 0x2c634080b0997f 0x2ea24ccc6971331 0x17346f04ba98d12)) (q (w 0x2b4634b8ad09bc3 0x11da6e1c6951b85 0x1af44cf44778d22 0x31b616e8c6c933f) (w 0x2fba606c34d1819 0x19c6214bef80c6 0x5de36a81769887 0x2dba36ac68f150d)))) (q (q (q (w 0x15a469b4a8780fe 0x10862108da096df 0x327269bc2dd1b99 0x1af46a54c9d8d7e) (w 0x16062ae85809a97 0x8a59bc6b3166d 0x1afc68f40238d22 0x31de63b813e9a3f)) (q (w 0x36ea6afc6c51abd 0x1a445464da18dc2 0x2aae2a98aaa951b 0x30aa6ddcd230dcd) (w 0x1a2c1664c2b8d2a 0x2f9e35a8be6859b 0x7ea0e2c5cd0389 0x1a5418f80f301e2))) (q (q (w 0x173635e8c0083f7 0x33b2554c6c11551 0x15ac0584c018c9a 0x26662e889988163) (w 0x370a676c68f1bc1 0x187c4cf4dc38b96 0xef61de8bee933f 0x1b520bbc17716f1)) (q (w 0x62454346d58d5e 0x16062c18580950f 0x31da2c1c6911991 0x185c6af4bef802e) (w 0x33263708dba98ef 0x1a34060852f09c5 0xcfe19f82f68183 0xbb2297c4751639)))))) (q (q (q (q (q (w 0x256a176c0190036 0xd9c5724d5f8c52 0x217461180849b77 0x3736556893a9847) (w 0xfb45514de1920a 0x38ae2e7874e9547 0x38b64b3861712e1 0x38be16887731559)) (q (w 0x3f25adcb5b12cd 0x26644974e3185ce 0x21b45374e33921a 0x21b44c24e359096) (w 0xb1c56f8ad49c6f 0x90414d821695bf 0x85e0ef8c55048a 0x2ede35982d1176d))) (q (q (w 0x1b8c1e586270b45 0xd4410a4e398dce 0x15f271dc32d0666 0x11cc5904e3d85c6) (w 0x1a5423a8dd49643 0x38fe171832a9bab 0x1a2637cc6f04c9 0x319418881e1019e)) (q (w 0x30b21d9c2dd0766 0x2562720c5e306ba 0xb543884e099c12 0x34a60ef8d2885ab) (w 0x1a8c721c3650a2d 0x391e67481769c8b 0x1b9262bcc571561 0xfc1974acf959e)))) (q (q (q (w 0x12cc2354e49807a 0x393614f82429c97 0x165a727c27f03d5 0x7e436a4e5183ba) (w 0x253c50a89509ca7 0x395e532894c9cab 0x81e17183f1040d 0x2542587c6d1161d)) (q (w 0x2b9236ac94f0daa 0x176c4894e5986a2 0x8846784e5b8b9e 0x1dec26989fa9cbb) (w 0x178c1ae82169cbf 0x255c6e282389cc3 0xba40e44d7f9afe 0x2d565aa839a8393))) (q (q (w 0x37202cc56300b1 0x26720bbc70502ee 0x267643e88b111ba 0x16526e2c3e50df1) (w 0x184a731c5990502 0x39962af825b0c32 0x23e2733c01b17d1 0xa040f44e6981da)) (q (w 0x292c70989609cd7 0x384e55688f89497 0xb245da4e6d925e 0x39be2a985f0976b) (w 0x1702103c351040d 0x16f2738c5bf099a 0x16f2739c4c9098a 0x395a73ac5c114da))))) (q (q (q (q (w 0x395e4a689510a9a 0xd445a74e779296 0x39e6315895a969f 0x17042de82a90ca9) (w 0x248c16489329cf7 0x39fe38280dc9cfb 0x5dc740c70510b1 0xfc02085c09d07)) (q (w 0x17bc6ed8b0a9d0b 0xaac32a4b0b8d5e 0x134c4df85be9d0f 0x11e42254e899cea) (w 0x95e12b839a9d17 0x131626484c50e39 0x23f2608cc1112cd 0x3a3649189331342))) (q (q (w 0xa6e14f829b0b7d 0x259a637cc6f0739 0x133c2de4e8f8baa 0x12c42354e918996) (w 0x3a5642d84e29d27 0x1bf2721ce430d49 0x153453246fd87ee 0x3a5e0ae819c94cb)) (q (w 0x3a142e185650ca9 0xfe020803f00f6 0x3a6673984411ce9 0x2d2274dc5db1215) (w 0x3a76105835114e2 0x2fa40f1806708cd 0x11ec73a44679392 0x32863228ca09d3f)))) (q (q (q (w 0x2c82750c2e10d0d 0x284c51f4b218ba2 0x254453b894e9d47 0x236628988d89d4b) (w 0x3a9e3be85870c29 0x13fa3bec77d0c1e 0xaec1564ea9818e 0x29b4726425584aa)) (q (w 0x57c27e42bb9cba 0x265a726c19d02b6 0xb944dd49978342 0x3ab600583329d57) (w 0x349a757c20b19e1 0xba46934eb185ca 0x3ad62b3847a9d67 0x253475bc5d50cb1))) (q (q (w 0xec4139839a9d73 0x3a121d8c2dd1aba 0x118c02c868705d6 0x3ad42e14ebb8aba) (w 0x159c2b480789d6b 0x3afe2ea89649d7b 0x19622f9c6730be5 0x1b6a339c5ef1046)) (q (w 0x2cec6244c05980a 0x3b0606983169893 0x1a436e827f0b2d 0x75c2cb4ec393ba) (w 0x11c09141d78ac6 0x3b1e1a2832c9d8b 0x14ba764c70108fd 0x370c4a0452f8aaa))))))) (q (q (q (q (q (q (w 0x378c5e18c388aab 0x17ce2f985f49b87 0x8f21e4c55d0791 0x319c61c45f587ee) (w 0x22de45b89589873 0x312636d8c490dad 0x2a2a765c6991799 0x2e5c4a64a8b8a9a)) (q (w 0x15942f08ca0972f 0x150e34d85429d9b 0x39d62ee855d1ce9 0x1ade35b854d1639) (w 0x2532767c8eb1281 0x11644b24ed18902 0x15a41028e709da7 0x3b1e07c8ec69dab))) (q (q (w 0xac276bc20b14e9 0xb6c76342b18c5e 0x3b662b488929d8f 0x31ca76dc1b70425) (w 0x254434c83250a9a 0x368e6b88da298e7 0x37a276ec5e11511 0x193437a4de9832e)) (q (w 0x4400988308c9b 0xfd437c4831802a 0x3b862ef8c6a9dbf 0x10a2771c1e10b2d) (w 0x25ca772c27d0506 0x2a8254fc54d153e 0x2572690c54d1a42 0x11644b34ed39da6)))) (q (q (q (w 0x5b418f4ee792be 0x12ac034416d82de 0x166c0f081d904c6 0x1f8230cc55f0c32) (w 0x1a0c6b24ee99606 0x80464c82b89acb 0x68e0d1828b04d6 0x319406a828100d1)) (q (w 0x1b62135c2dd0622 0x20b2632c3bf0e0a 0x31440954a47948e 0x4ae06a835f0a26) (w 0x14f4628caed0a15 0x2d241058a709933 0x1bea5a4c67f0cf6 0x343c0344eeb8a72))) (q (q (w 0xaf41214eed8776 0xefc68e4eef8412 0x14d268ec1d105be 0x3144284ef1896a) (w 0x1c041f7842690a3 0x1a0c342844a9de7 0x1f2e3e5895c9deb 0x28c44be83e9137d)) (q (w 0xafc0f449bf8aba 0x25ba120c2430482 0x351c4b289470d6e 0x3be60c385389def) (w 0x18f24e8c9d109c9 0x46c678463d8d12 0x218c1058ccd0bc2 0x3bf62f08e9c9df7))))) (q (q (q (q (w 0x17843524eff8aca 0x3c0e6338cba9e03 0x2572782c52712ad 0x14ac0c84f078a4e) (w 0x165434d86de8323 0x3c2e0d78b649e13 0x1a2786c67b0036 0x278c4c24f0f83c2)) (q (w 0x13647544f118f76 0x1a2c17b4ea98a26 0x3c4e6c1806885ef 0x28e212bc2e904ad) (w 0x1a4c4974f1595d2 0xf4449e4db99b72 0x2b2c4978693063a 0x36e656a8db91096))) (q (q (w 0x3c5e1af8e971d89 0xe5478ccdc91279 0x6045284f1b8796 0x2f1278ec39b072a) (w 0x182a78fc84b1596 0x9341be4f2196d2 0x3c9655688fc9e47 0x2c82562c6c11589)) (q (w 0x18c451c4f119e22 0x24d449d8d3b1e4f 0x3712795c8451e53 0x319c2cd4dc58d86) (w 0x3cb626b84630a02 0x1a413a86bd0c25 0x15ac2cd84b10876 0x14d213acc6702ca)))) (q (q (q (w 0x12c418a8d7109f2 0x19d633a85c09e5f 0x3bc2798c55d0e7a 0x27e46328f339676) (w 0x19fc1c94f358d76 0x18cc5fe43938732 0x3c44dc85ab0b52 0x11cc5d388408733)) (q (w 0x18c12d8bbc8b53 0x18ce35a8bcc8b57 0xcc24dccabf0ea1 0x3cde1a68bfd87d6) (w 0x10473a87870ff9 0x3ce60098011002a 0x543fe85d515d1 0x1d2451c80130022))) (q (q (w 0x440208e750d22 0x1e7a3a4c013002a 0x1d244194f3b8446 0x3ce400e882b1e76) (w 0x7600980150022 0x2ab461d8225106d 0x2184401886d14d6 0x8960098011002a)) (q (w 0x1fbc158818f14fd 0x3d42a28bed0cb2 0x8943f587f7104e 0x1e7c3818dc50fd2) (w 0x1d2441988c91062 0x7c0188221003a 0x1ff42ea85390f66 0x4400a80411cea)))))) (q (q (q (q (q (w 0x2ab4415401d8026 0xd441b3886d18ea 0x320432c8e5d104e 0x178401f85c30c4e) (w 0x1ff42ea801d0fda 0x10401d82211cea 0x460098011002a 0x1f844bd89f11625)) (q (w 0x1f8c2e78539130a 0x234c41940138022 0x443f185cf0026 0x1a445df8a6e8023) (w 0x560088c348027 0xb0a00ec98f0db9 0x15742e0401f84fa 0x157c08340318bbe))) (q (q (w 0x1ad44f0403b8c2e 0x1061e286d8807f 0xb02083c6bd18c9 0xfb4439842d04fa) (w 0x57c5c9422187de 0x88611084270df2 0x8964ee858f1bad 0x31941ac86ff1982)) (q (w 0x27e411083bf0d76 0x1aec1ac8c65077e 0x110c2e042218dfe 0x76469b474996ca) (w 0x277431181591ae2 0x1afc36c86db043e 0x228a3cfc2dd076a 0x1e1c4a547b38d22)))) (q (q (q (w 0x1c3c3d947e3929a 0xb743fa87f30f6a 0x1bfc4aa87b38a7a 0x1fa635f83b50e0a) (w 0x1fc0c0826511ad 0x35430e8c6d027a 0x360c188826b019a 0xed435f835d196e)) (q (w 0x32d446b47ed85ba 0x225c58a80d50ffb 0xed435f830f0622 0x2d5c371482b85ba) (w 0x255434986b11832 0x38e2418c7050dfe 0x3546ae81e516ae 0x1a4c03280631676))) (q (q (w 0x20ac1a3892f1062 0x1fa42928aff0fda 0x255447c87e30d62 0x1eca3f4c7050dfe) (w 0xd7c655894b0a4e 0xed435f89550fd2 0x1ea23d9c6ff0e0a 0x1a4445187e98f6a)) (q (w 0xb741da86bf108a 0x20ce3488f149063 0x149c57f898f1cf2 0xc4406788310a4a) (w 0x175416e83b506be 0xd7c1da8cab1e0a 0xe8c5fa4831908a 0x11842ca85dd167e))))) (q (q (q (q (w 0x7644ee8e490ac2 0x21b441883b31a52 0xc4406280cf1096 0xd7c1da82dd061e) (w 0xf2c595860a9063 0x3e409e8ae3134e 0x16542ee8b3f17ea 0x2bfc2b084610956)) (q (w 0x7640f089dd1c92 0xc3c35f83b31a52 0xd7c18880c5019e 0x4f21d9c2dd076a) (w 0x1afc46b839b07e6 0x4f241bc2dd076a 0x1ba242ac8551d8e 0xf2c374c6eb0cda))) (q (q (w 0x182c313885515c6 0x15ac4c78d4b0932 0xecc58a820704ca 0x6c472486bf1062) (w 0x31441b827300d2 0xd7c18880cf061e 0x259a1d9c2dd076a 0xecc4aa46eb8f0e)) (q (w 0x25521d9c6ff0e0a 0x1ff2418c7050dfe 0x1ff616e83b50d7e 0x1f403d80790021) (w 0x2d542038ae2906f 0x211242ac2dd027a 0x9944c78aff0a4a 0x1bfc1d9885500fe)))) (q (q (q (w 0x6c413986bf0e0a 0x33c06287fd061e 0xb741da835f0622 0x15ac30586271472) (w 0x1fc132898f0932 0xecc4188b4310aa 0x1a435f87050dfe 0x1ff40d8883704e6)) (q (w 0xc44062830f019e 0xece16e83b506be 0xecc36c84b50db5 0x3143fe827300d2) (w 0xd7c1878311019e 0xece16e83b50d7e 0x368c0b181b10ced 0x314c13b8b2900d2))) (q (q (w 0x1b6c25a879f05ba 0x21561da86bf0db2 0x218603181630ced 0x1a463680a11885) (w 0xb7400b8861147a 0x1b6436d84b50f3e 0x215642a83b50d7e 0x19dc258869d1c39)) (q (w 0x20dc06c80690622 0x234e5848594912f 0x218418885610d3a 0x9cc41b889702c6) (w 0x1eca430cda30362 0xc3c797869d0b3a 0x314c4308b2904e6 0xb741da86bf0d9e)))))))) (q (q (q (q (q (q (q (w 0x1ff2430c8550766 0x218457f806304ee 0x13f42598650912f 0x296428149a789f6) (w 0x1a7c4d384d718e2 0x278616e839b0302 0x6044f08c710621 0xed435f88d70736)) (q (w 0x225c4308aff05ba 0xa8412149e190aa 0x6c458a861d04ca 0x1a6c187826b008a) (w 0xecc16e83b50d3e 0x90e42a87051076 0x19dc41dc0d5131d 0xed415081b708ba))) (q (q (w 0x354185445d85ba 0x29ca185c98f0c3a 0x349455d894f1af6 0x20ac34e8a5316ca) (w 0x13ec3f6868109ae 0x1c1418586250966 0x117442a8aff0dfe 0x218457f89e10486)) (q (w 0x164c2814243912e 0x3541358a950d3e 0xed412189dd0c42 0x90e4308aff10aa) (w 0x395422ece371095 0x110c798894f1a4a 0x7642c488370d0e 0xc4454a83470d3a)))) (q (q (q (w 0x215437f87050d7e 0x34a44308aff0c2e 0x27222c4c3b505ba 0x158c03a81d90d3a) (w 0x1afc70a8d370036 0xed412188550766 0x218457f86230c2e 0x18c400942438b12)) (q (w 0x90c3d945898d62 0x1ed428f424390aa 0x1ecc42a46779092 0x1a7c59484fc8f67) (w 0x3341b6831103c2 0x215416e83b509b2 0x276c736436d8486 0xf2c1a388e30fdb))) (q (q (w 0x2bc0528ae30622 0x25544a7855d1d42 0xb741da86bf0f66 0x1bfc12187050766) (w 0x14d457f43b390aa 0x34dc031806704ee 0xb741da86bf0736 0x25544228e549057)) (q (w 0x277457f852515f6 0x90c3828139015e 0x1bfc1d9859f05ba 0x29542ca43b390aa) (w 0x6405283110d3a 0x1d0430b855f0d0e 0x1afc1b683b31056 0x5c42a82dd076a))))) (q (q (q (q (w 0x101a052c7b30486 0xd644f942438106 0x2ca427781d486db 0x1bdc26786f883ab) (w 0x12c43eb43b387fe 0x24ec5a18a388f67 0x20de11087128faf 0x3caa42ac3e502ed)) (q (w 0x178c62e48618a4e 0xd5c1df8426912f 0x1b8c14a86e69393 0xdc3a888a0852b) (w 0x282c51c49db806a 0x3b5c23686270d22 0x21dc30a49e192fa 0x27c671a88e290ef))) (q (q (w 0x64c3ae8c370be1 0x150628e85410926 0xe0c2a0851b0be5 0xb441e880f301e2) (w 0x3d440c87a10c56 0x213c57a88490f6a 0x13a2a0c6911542 0x1a44283475d8e06)) (q (w 0x2c263448bc894ff 0x263a595c527156d 0x126c5c64bbf832a 0x37c457182e10e6a) (w 0x15c2088a4502a6 0x5432186bd131e 0x14020a9cbbf06aa 0x291434285c5188e)))) (q (q (q (w 0x30542b2861d1652 0x177c1aa86450412 0x108c0c084088413 0xc5c0b3826b046e) (w 0x15c30e8b291a92 0x8240a98ec9131e 0x108a0a9c355182a 0x29b40ca81670302)) (q (w 0x3a9c2e086430456 0x1cd442985010872 0x37c4135868505c2 0x18745948a45062e) (w 0x1af430b898f00ae 0x54c1aa8c150aca 0x15e2b281531942 0x1a40a9c0451485))) (q (q (w 0x20ec02b41958966 0x251c5ab8b7e80af 0x25cc48182099272 0x10263428dce84d7) (w 0x1c0424f8b8b15f1 0x108a41dc6850d06 0x127c0408d630336 0x16dc2da8ef51076)) (q (w 0xafc069804503b6 0x2cec31287351dda 0xb7c1aa83bb00ae 0x177c17082db05ba) (w 0x1f403d8014893f 0x1f625a840880f7 0x9aa204c5e1093e 0x34c65e849f93f2)))))) (q (q (q (q (q (w 0x12cc02b8b3b1dda 0xd542f085df0812 0x652204c2db05ba 0x1894776828101a6) (w 0xd5423184b31676 0x34c0a98624832b 0x1f43128eed0502 0xa4c0ca8a971676)) (q (w 0xb7c3418e8506aa 0x15e204805705c2 0xd545ca83bb1e25 0x1e603c807a80fb) (w 0x33da03dc5e10a31 0x1364280419599f6 0x31ec03d4409819a 0x1c4a03dc355077e))) (q (q (w 0x1ec6e787358e0a 0x74403c84d709f6 0x12d420483bf061e 0xd5402b807d0966) (w 0x1ee2f0873480af 0x3854204c39b04d5 0x9aa41dc3bf148a 0x99441d8a4385ba)) (q (w 0xd540228af11dde 0x1d7a54bc19500f6 0x1d7e34182df05c2 0x19c38086c7152d) (w 0x20ea54bc0570c3a 0x291406c809f19fe 0x1ec363870106aa 0x3b54132806500ae)))) (q (q (q (w 0x19c54b80830c3a 0x1a14745875e84cb 0x187454b82650d06 0x99638084b3095a) (w 0x1d7e59d8e0f0c49 0x20ee16e82db04d5 0x1d7c41d855d1859 0x1ec1df805706aa)) (q (w 0x1022132c2650e02 0x16f42e085ff0416 0x1a1c0e885470886 0x1b1c1df8355061e) (w 0x5542b2807b0e02 0x996132898f0192 0x159400a8e991921 0x1c0441d82648813))) (q (q (w 0x3524521426580f6 0xefc1aa82650622 0x1f2a132c70100f6 0x351c48189390fb6) (w 0x290c18845478166 0x177c1df83550a8e 0x1c0403d805704ca 0x352404f888a84cb)) (q (w 0x9961328cf519ee 0x25744a382d1108d 0x171c4b2893912de 0x151e03d8d4103be) (w 0x26546168b3b01b1 0x317c3bb867b0cfe 0x2cea3afc3bf06aa 0x33cc62f875f0bbe))))) (q (q (q (q (w 0x366132805701b2 0x8dc2048ef304d5 0x57c2168b3b057a 0x1ddc03c84b51dda) (w 0x26546f88d4905ba 0x36418b8d150622 0x1ec13283bf06aa 0x8ac65785be81b3)) (q (w 0x3a223afc42d084e 0x19523e5c17b1ac6 0x8ac32ac5bf1ce2 0x1d7c3e58425057a) (w 0x37433d85470457 0x33fc25a89f90eee 0x27c140898f00d2 0xb84522830f0192))) (q (q (w 0x15c1aa826501b2 0x12d406e40d9877e 0xa040ef822b0c4a 0x10b2115c3bf06aa) (w 0x1a415f8245023a 0x33c33f8777096a 0xefc1aa8317061e 0x8ac33d877684cb)) (q (w 0xa040ef8625096a 0x2912115c0d904ca 0x1a0c2b3856910a2 0x3c1c4ff895c84cb) (w 0x1ddc33e844b08da 0x189471484b3096a 0x31414081d100f2 0xefc522830f0166)))) (q (q (q (w 0x35041aa80d904ca 0x1ec11585df1a8e 0x134c0ed454780ae 0x109408e81971ac6) (w 0x3bb403482bf085a 0x19fc16e8777096a 0x8ac2ef8b3b0a8e 0x47606c83bf06aa)) (q (w 0x14d40b18d151675 0x76e1df89f9096a 0x29c4115c2370859 0x33dc6a48d950226) (w 0x47416d820b19ea 0x9941df805703b6 0x25ca089c35501b2 0x1714313811d8026))) (q (q (w 0x6540708d4508f2 0x6561058cf500c2 0x34820edc46d1ded 0x25bc4b989651da6) (w 0x1e40ca8d411a8e 0xd5413280c51a3a 0x33c4ee870100f6 0x36408980570b8e)) (q (w 0x16f46fb8e7a857f 0x1a1c16382dd03b6 0x277472581db9a82 0x25bc75f8a9e8a8f) (w 0x1a1418781c112ca 0x6546a082bf0a8e 0x277468e8d4700f2 0xefc02b80cf018a))))))) (q (q (q (q (q (q (w 0xd5406c826500f6 0x65608986c70e02 0x8ec28a886b0ae9 0x392c34282e103b6) (w 0x34541888df11a92 0x1c043638195062e 0x1ec1df80570226 0x44e1aa80d904ca)) (q (w 0x8dc11a8a7b0811 0x6562168427057a 0x8d4204817f0245 0x5020edc2bd046e) (w 0x59c0ed84230302 0xb8403c81950d9e 0x334418b8df105ba 0x263c30f8199019e))) (q (q (w 0xefc06c81130c3a 0xf8c00a40d986aa 0x190c32280148227 0x65651b887c8283) (w 0x159432088771191 0x8d614081e483b7 0x8ee00a82131b65 0x16540f0846500d1)) (q (w 0x191415642658b2e 0x97600a820d04ba 0xa06678807f0575 0xab61f783ed0029) (w 0xaf636282611bc9 0x31820aec15d0335 0x2fd403f8185042a 0x2a0215fc2db068e)))) (q (q (q (w 0x32c03c43e3875e 0xeac0ac80688197 0x1c1472343ed872e 0x1ac45e04515875a) (w 0x35ea2bac96d0a8f 0x1ac43768e0b043e 0x19144778e2c8c8b 0x26143f089b5156e)) (q (w 0x34ec2ba8e371096 0x33a41e583e507be 0x21645bc84b5075e 0x15d640785250e0a) (w 0x19162678df50a71 0x1d7e2928c8f12b1 0x3c0435183670a2d 0x1d7e3af87cb8bc2))) (q (q (w 0x1b623edcc23123d 0x1ec4693483b9676 0x23fa435c2e910a3 0x2a6243bc925010a) (w 0x35f40fd488b9356 0x21da4d5c7930fba 0x1d7c0528525191e 0x216c55848778f96)) (q (w 0x27fe647896090b7 0xd9c3468ae5175a 0x28dc6478924946f 0x29429287cb10ee) (w 0x149464748778ebe 0x2ec472c89fe946f 0x28dc49289350d1a 0x21dc3af80a50a4a))))) (q (q (q (q (w 0x21447c475f8f96 0x2532042c91f125e 0x35d415e89a308b2 0x14742a4812d0916) (w 0x254435887cd0a3e 0x29426f844d12aa 0x1a345a186d30d9e 0x14942ba875f0dfe)) (q (w 0x1ea43da89eb0592 0x12ac5b447a98a4a 0x1594313860b0b7a 0x211479487d70bc2) (w 0x1afc29287a9126e 0x252c3af86ff0d9e 0x1ed445147a98aea 0x25b429e88450fea))) (q (q (w 0x3bea3e5cc8f1a46 0x323c4a747d786ce 0x81c3eb87ca90ef 0x1afc29287a905c6) (w 0x1d7c37f86d30aea 0x14f45128aa08f53 0x348c647896d0f97 0x149417182070fae)) (q (w 0x1ea43af86ff0aea 0xe540c084068faf 0x149443b44078736 0x1f2c49d49a38aea) (w 0x2a845ad47cb9686 0x1f4c38788eb09be 0x14f43fb87f31006 0x228c77349ff8d1a)))) (q (q (q (w 0x1cec70887eb1096 0x1524341855d0d6a 0x1a343e582c913fe 0x1b4c36786bf0a4a) (w 0x17843af86ff1686 0x257c42289d68f97 0x1ea43eb89a30f96 0x247c3af86ff0a4a)) (q (w 0x305a3d4c575014a 0x2123e5c92f169e 0x238c1e587cb0632 0x252c08486911472) (w 0x29429287a912aa 0x15d63af86ff0aea 0x1e523afcbad12c1 0x24cc23988ef01da))) (q (q (w 0x20e44b088fd12c6 0x2584344875e8f2b 0x271452f89ca8ebf 0x1de43e4849515ee) (w 0x2f1c04d84bb0e22 0x20644bd851f0a3a 0x69c424884d0f6a 0x210439d8ddf0dc6)) (q (w 0x1ac43478b4b0c62 0x114c22d8027158e 0x262c66640278a96 0x69e2938c8e8137) (w 0x1de604080830809 0x144c1af80d3024d 0x1b141f88c8c8f53 0x1854256849c8f93)))))) (q (q (q (q (w 0x132430944ad8c1a 0x19f434087cb8c1a 0x28343c889ac8faf 0x90a3c8c3370592) (w 0x390c1bc42438102 0x174c53048418bba 0x2dec48c884112da 0x174e26e8705043e)) (q (w 0x113424586bd0075 0xfc26f851d12e2 0x26143ee89eb0f6a 0x2dec4208d2312da) (w 0x1ae429384dd0e0a 0xefc49582cb0d1a 0x174e2e983af1292 0x17045b28d4d1ccd))) (q (q (w 0x3aec5f4498b9ce2 0x27b4264860c9347 0x27fe29984fc9397 0x289600d856916c9) (w 0x5251bc34f1a01 0x1e2521c4cb030e 0x41c4a542eb85d6 0x2c8a538c61d020f)) (q (w 0x252a083c61d020e 0x17745f08a7b8e0a 0x19a45394107820e 0x1d3c5648a389503) (w 0x28e254bc6690cca 0x2e6a54cc51d1962 0x111c1314a9f974e 0x173c02d4ae38036)))) (q (q (q (w 0x2f8422686ff12be 0x157c30e85e30b2a 0x26f4258803a80b7 0x2bc635e861d0dae) (w 0x29c4591805b14f6 0x2a5a02dc10712b2 0x1cfa083c6310b9e 0x594034827f04ea)) (q (w 0x157c30b821f0dae 0xd644a542758d7a 0x2a2239fc163062e 0xd6445d842d046e) (w 0x1af436c861f1296 0x2f0c51e815f02c6 0x16c13a8b230b9a 0x173451e873f14f6))) (w 0x29ec13a8b231786 0xa74160405b80b6 0x29c6213873f885a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1677910021),(1,15089787958356128956422),(2,579412160077754590009158959210),(3,1153058959399624885),(4,14794586003383372529668),(5,10403119255),(6,1153061708111863998),(7,1062978720179380399),(8,136903023509662),(9,69827176546326),(10,13825851550),(14,1126029114224378012),(15,130305014243502),(16,5608332646754361425925),(17,8523825231),(18,2048711556803578913924463196241926),(19,8539208914970017890589487953256517),(20,619041354937053067384743846050),(21,136903694753975),(22,454910295165706265),(23,855784546461073431),(24,1040457421292904614),(29,75566534727064345405456552),(30,106663500767378),(31,15385116046008651669554),(32,1153058959399493805),(34,1245321),(35,1376393),(39,1153058409375342775),(40,136904768495799),(42,15089778950057228369924),(43,8744797139563191902377),(44,1126025815018397859),(45,1121525514059554900),(46,7121298996997744017558),(47,11363649243757330849812),(48,1040437629345521833),(52,13691617436),(56,619041354937035039792900145317),(57,9445854489604418863285),(58,8449563650047194980504),(59,93696437024585678647124006),(60,13020446866),(61,1121523313761755305),(62,7859231815839272812713),(66,7084369478402897051733),(67,23575750731575332442406918),(69,1720444884563640419),(70,140203572035777),(71,810737553594581141),(72,1712334),(75,9371756729744275439675),(76,136355147186275),(77,70126220825224439517225110),(78,15532383704339938705427),(82,16711639221),(88,8670992119180412764308),(96,186922681409565),(97,2892123),(101,959373384130732181),(107,1148520721666203814),(108,1067480118233309353),(109,954879131560116373),(110,140752253886651),(111,954862087519273109),(116,93696436745360302324047897),(122,23220150301),(126,86871620378770),(127,100065759912082),(128,122607761555607),(129,100066162565266),(131,8523784295),(132,3137621),(133,1148521271623344282),(136,2793753),(137,927847638929727662),(140,105565935509676),(142,1144050652982132758),(144,8006733704237640089753),(149,9187437914944326279304),(151,1541626555795991928347776360955908),(154,3252519),(160,131407411994782),(163,11363716797751741530117),(164,65289078637663483025604744),(165,2883613),(166,1531287650685132829),(167,1720444884563247163),(168,7464694292635542082515953948966959),(169,70124818809618394554597528),(174,6789217068525009748120),(182,93696104703966975552135199),(184,584376917884683553083911110818),(185,1062977070912282820),(186,15975159608603635302422),(187,1121502422839550120),(200,23622557721),(201,1297054836638056472),(202,195728371417093),(205,88521290514584),(206,105563922088092),(207,105563922088088),(209,459394102711345189),(211,843861),(214,124825206662251983023669283),(222,103915862737067),(225,7139601313035786873713573201231876),(226,3969690553472561391928000300859159158481534980),(228,1126029113553281187),(229,36876517624813079113383977),(234,995412629798690979),(235,1062977070777606307),(237,631424986570280011743347818668),(241,810742502202319010),(242,1026915284316102818),(243,1026919682362613922),(244,1026919682631049378),(245,1026919682631073957),(249,108203214782563847118331939),(253,51509674117993261889267651377434329092),(255,20273120547288536370527401496795299881),(256,10847144907794660253730),(259,1121499123834806441),(260,1116994974384119833),(265,819750800968704162),(266,1035923583082487970),(267,574473699912481836888856273032),(271,140753260814524),(272,77078208528446487212236968),(273,1148554808472903833),(274,71637452026332808362762393),(277,633895727164397243246023319712),(278,140753260421243),(280,1121523316177961144),(282,1067478467288015010),(284,572013784303386662),(285,571996610686721521227194974366),(286,75564874335441879278411949),(288,4706083587042561680726951894204552),(289,1144028117692047542),(296,1153058959399592117),(297,124825944829288244966809653),(298,71939757092565227463319718),(299,9224218816400669827226),(302,71032915225967506482290846),(305,619041354937035039793302831266),(306,71335183677961896317067420),(309,1144050657277690008),(312,1076430138118160476),(314,1153050712592777420),(320,591805464076872770557117251720),(326,14093884496544902029359),(327,107900688152732862616363049),(328,93696104703966975552249878),(329,136904768495800),(330,1720444884832141359),(331,1153057858344460394),(332,4686022498755334078496),(333,1044962122311016623),(342,140201558548671),(344,1657383493724135465),(348,1369121227842879528),(349,591805464076872770557117186184),(350,1058449279075770522),(351,75264118597542821405933727),(352,97318457409704),(353,105564995961004),(354,105564995961000),(358,59152755438073712723862309417735290886),(362,119988322814695694584037380),(373,106665178718370),(374,878304194133917875),(377,11363464596172608667668),(379,93091014622876103306788884),(382,1148524020402397338),(383,65289078637662383513960584),(386,1040487),(389,71637525808823097907388597),(402,11437260579666835947545),(415,51846139104989868751728572549904400404),(437,5030565002197725974164590453653668),(438,136903694753973),(442,21103076649220553042591711637287256068),(443,3023177),(444,1153058409308528856),(445,3514649),(448,1126029113553248419),(457,855787295844155546),(460,32702415020820246133330210971667938942142218551300),(465,22952468598),(468,819753550150434983),(469,75566608351904455984562349),(470,112163139592379),(472,75565390839769044647886996),(473,77380661420827578235044022),(477,112163139592373),(478,8412584591856715931801),(484,9408879935013969682610),(489,1720444884563222575),(490,136355348521066),(493,193137688850243785514731831302),(497,869299194237960362),(502,5071189251292217550826644711104690),(510,9482495751431545856154),(511,932350688801276086),(512,1144019871287689398),(513,23624130592),(515,5152351067382543137367164389277866),(516,4766940730859032116776687470133406),(517,1121522215592206489),(518,103671550775930616767987734),(520,869299743590981789),(528,77078245241765909853642908),(536,812186592599971418775889182724),(537,229256362426442),(558,3137639),(563,574473397570472576175874310306),(564,125358017388738),(565,125358554316997),(568,22952271951),(571,13208440771110232670287),(573,13826056386),(574,15436669122),(575,140753260683457),(576,180326685646918),(591,74961518252796435913679000),(594,180877582188566),(598,75566645434563580237725866),(607,1031441426213814467),(608,140753260814549),(610,1040445327000658083),(617,113262516822174),(618,1712332),(621,767592343199653063989620260905),(624,188421),(627,14610172612439680614406),(650,9187473956388145184955),(662,23623016525),(663,4501537042519747485746),(667,2080991),(669,1126025815018348707),(672,21103969151994187078381365743430189060),(673,636376444421967965014077939862),(675,69826907963454),(682,13208895679753043632186),(684,17780432595306561345418996226648489988),(697,1153061708312854715),(698,1121517817478733993),(700,1603338648727093284),(702,9187302805307043135638),(703,8560329687279411912815),(704,70428378623756191166537896),(705,27717001295),(706,139653681111143),(707,15906660549),(708,8523669526),(721,1071985916682657955),(723,1053968768722395188),(724,8523669605),(725,1071985919098577069),(727,7047507516554327998622),(742,140753260740789),(745,9372067511658701897813),(761,1630363545428901930),(762,77078245219249010892988589),(764,202868419117163),(775,1071986469458493610),(776,302093037177437986078167957554),(780,619041052484196685954822873244),(781,13134563722822712467501),(793,4353913542084477206569),(796,115461049885357058189901942),(797,202318663213097),(798,3813548622129365934241138818695253),(802,131407344877791),(806,9445881521098727342255),(807,139654017663206),(808,112161730027669),(810,76775423666717570974990502),(813,210565000421417),(825,4501501008774993559626),(826,591805464999363104327379255458),(827,210564664754202),(828,15938536383718563266610),(853,4501537042519747739698),(859,35667591805197351433756722),(870,1148549312122437783),(874,8634112159972005314598),(884,210015244632126),(885,139653278580821),(894,9408965504507206656175),(900,14351864145614343290884),(901,468429893161099284),(902,14499438098204019703812),(903,3383679),(904,14647012050793696116740),(905,1153058409375342773),(906,14794631044877875544068),(907,1116993324109840424),(908,8707903660214080536745),(909,2892105),(910,1071983718196240547),(911,23690281008),(912,3547433),(913,27716927510),(914,14315015698961427202052),(915,188181697009966716149051817988),(916,14610163604140780027908),(917,15495544262687186960406),(918,14942204997467551956996),(919,15643388478539210440754),(920,14351918195407746891782),(921,107900909315479171452280868),(922,136904768495797),(923,15237560108917600305202),(924,1126029114828538034),(925,15532708014096953131058),(926,1121527164602982598),(927,633883637832414120659639402656),(928,129207985995964),(929,1117020816062308520),(930,22952198211),(931,856730073757130737513176973404),(932,1044962122311295142),(935,1612349146718330978),(936,93696104703966975753502742),(937,3547417),(938,1121523865061073065),(939,1148555359772221621),(940,15790962431128886853682),(941,3514711),(942,1148554809747972279),(943,1035953265466638421),(946,3514715),(947,3186983),(949,186924762046469),(950,9445854468160719593477),(952,3449129),(953,12655015938598263078962),(954,3219773),(955,1153058958325850293),(956,1144028117692047546),(957,1121496924677259414),(958,9224444022774008684714),(960,1026937270186041428),(963,827477),(964,3449141),(967,3547445),(968,35667112162808395737767977),(970,8634112179766905995364),(971,2941239),(973,3547447),(974,3252537),(975,140752857817269),(976,3416379),(978,3383643),(980,9187437914944057819272),(984,14228807843),(985,633900866685748778885478850757),(986,3416411),(987,76775939968358010544111732),(991,3449161),(992,64079857656643871671869592),(993,2695479),(994,3187019),(995,141303955750964),(996,8670811988391068295322),(997,9224435015574619807914),(998,15385134061507276718130),(1000,1126036811879776449),(1001,3449173),(1002,9187518993483997454499),(1003,1062978718837366954),(1005,77380476692163212163342361),(1007,25703661590),(1009,15302557888),(1011,106115422937242),(1012,2842716),(1014,210569363112088),(1015,202317119201321),(1016,75566645439072129009705165),(1021,103669742742809814099181590),(1022,842272647530381458),(1024,22952861814),(1025,3449189),(1026,23622574105),(1029,24092983400),(1031,954869236425367636),(1032,572024230805094470),(1035,3383659),(1036,3416427),(1038,3481963),(1040,16644489335),(1041,3023211),(1044,3023201),(1045,8634031092433557930138),(1047,1071985919434211494),(1048,17249017982),(1049,8523726952),(1050,136354811633810),(1051,77380661416336623058460840),(1052,15436529783),(1053,9445858994304295862429),(1054,125356406562981),(1055,104466155479194),(1056,9445854489055468355777),(1057,8449599694789078966420),(1058,3137628),(1059,4353913543736966160434),(1064,1126026914664169635),(1065,102266259726501),(1066,1148554807130677416),(1067,98967523492005),(1068,1153058409308233897),(1069,50583239565337),(1070,382838957366747161),(1071,9224444022773874507949),(1072,1144040761403809846),(1073,1121523315305283753),(1075,616563056194970140812250390664),(1077,1126026914664243363),(1078,3449175),(1079,1720444884563615806),(1081,121506840690840),(1083,15436611676),(1084,1153058408100274329),(1085,13134604255219358687267),(1087,9224367436838580076701),(1089,188024407646239),(1091,9187518980837935972488),(1093,631424986717871990275734724767),(1095,130307900022971),(1096,7859128224800700661913),(1097,68915560935102388437794964),(1099,9408960999806121476265),(1101,9187311813598091051032),(1103,1148521271623344298),(1105,7748737198666924129055113772712028),(1107,105565801291950),(1109,1126024165952233619),(1111,972894631594852509),(1113,1053941275764211764),(1115,13208904701245748215892),(1117,68915708522567426532245652),(1119,1071984270166769859),(1121,129757137567931),(1122,869295345141883030),(1124,1148547113099509926),(1126,855785096552456355),(1127,1062978718233223331),(1129,75566571634078137127035058),(1131,104466155479210),(1132,1153058408100077721),(1133,11585127268431583174682),(1135,1531274456545533971),(1137,25636626494),(1139,1148524020402372778),(1141,195720251220053),(1143,24025849959),(1149,954846689523851287),(1210,136354878750825),(1211,8560320698773868552361),(1212,6789217068525546659988),(1213,3481969),(1214,1040457421293019305),(1215,75566534713565092133683362),(1216,14462598659850004201478),(1217,1582191371073917402547305542893572),(1218,2801767),(1219,115457101795695841518247991),(1220,1720444884026351671),(1221,70126220964859117508559014),(1222,9224241336049013792922),(1223,15906726044),(1224,495453140528414790),(1225,3383607),(1226,1130506872912519316),(1227,3306220952230093120135740694511620),(1228,1612347497383387177),(1229,14499483139698522718212),(1230,564530883937658145445458984988),(1231,1058456975657246874),(1232,1396149973036736537),(1233,340320919218619889317385456994921993273506),(1234,13691789501),(1235,71636972352453842398707867),(1236,1126029114962755762),(1237,69122249360188080722027311767398514692),(1238,767558491468922935149192429609),(1239,186923755470933),(1240,60480119300121),(1241,3481957),(1242,3481959),(1243,140202900865202),(1244,103669742715787666444828694),(1245,1126025815018324131),(1246,140754267250891),(1247,70126220964840976305021097),(1248,13355992209000575574090),(1249,93090424309049696622772249),(1250,13355992209000575574058),(1251,1071985917487964323),(1252,9445602264933125587097),(1253,75566571647587285198217386),(1254,103669742715787666243502102),(1255,13134604255219493412900),(1256,841854844054084406161070129189),(1257,75566645439072129009541283),(1258,7382851687),(1259,25636626539),(1260,14094177263506634424379),(1261,11437801045707048001543),(1262,15906676892),(1263,1720480622986649659),(1264,1040457420286271615),(1265,3383639),(1266,1153058408301600951),(1267,8523702376),(1268,569483248557709473859642834972),(1269,3416405),(1270,13826089157),(1271,1607848844820389956),(1272,8523333654),(1273,136903694753976),(1274,127243279892103603696345124),(1275,14094366416893698367606),(1276,140202498072757),(1277,1121500773102297238),(1278,69218973125759544814043284),(1279,972894631594533012),(1280,869297544769233046),(1281,122609707712663),(1282,9445602264933259976864),(1283,1720444884832141391),(1284,1126029113754673330),(1285,25703661638),(1286,1603338098971156521),(1287,572015983326568489),(1288,1071985919501590726),(1289,3416421),(1290,210015244607591),(1291,636371306339849827826594889924),(1292,1153058409375244441),(1293,3416373),(1294,1153058408301600949),(1295,1153058408301519029),(1296,572020931531956274),(1297,1121523865061089461),(1298,127558852329635),(1299,1031425481885638804),(1300,9445881521098727342287),(1301,27808430049859721188638745),(1302,210015244730430),(1303,22952198151),(1304,8781695141208057634985),(1305,5071218966085360156933259036893352),(1306,77378373745326615895974041),(1307,7010586999661312336025),(1308,210015244697710),(1309,71939794188723605458084010),(1310,140753260478620),(1311,27918188648),(1312,3481929),(1313,122608902586519),(1314,869295895300423828),(1315,3022940),(1316,140202632290487),(1317,126459139391593),(1318,1153058958325850269),(1319,1044962122512498852),(1320,9372022455321329320094),(1321,15302197353),(1322,121510263562434),(1323,140202632339649),(1324,130307430326466),(1325,70126220762173494508462216),(1326,35969380511212844699951129),(1327,856686849345624487141763497988),(1328,1144042963648626792),(1329,35062686146509022262108228),(1330,60480321003605),(1331,14352021807335429160964),(1332,255037108223340089959562477572),(1333,1603340297994412073),(1334,131405465313438),(1335,22952271894),(1336,77378373745326615627628704),(1337,60480119693410),(1338,1071983720276500646),(1339,876647),(1340,70126220825230486764150952),(1342,9445854488505645203624),(1343,22952271942),(1344,64328813052007),(1345,1477237859160711176),(1346,8375691108658105884822),(1347,75566497806546353012359327),(1348,1153058409375244457),(1349,4280126565790041694233),(1350,8523825255),(1351,1076488969238724799),(1352,8560081976655388672039),(1353,1121499673590669476),(1354,102816485245076),(1356,4686022498755334078538),(1357,8376907545459164319644072468856836),(1358,1126024165750923445),(1359,463924642386993193),(1360,210015244697707),(1361,9445881521098995540143),(1362,75264192600692998406480008),(1363,869294245831540884),(1364,1153061708111470767),(1365,35667591805199002915881010),(1366,22951682073),(1367,75566202501015186701631644),(1368,1531274456545533977),(1369,69826908086376),(1370,93091014622876103306715156),(1371,56631627579477),(1372,57181517660198),(1373,128658297356387),(1374,9445881521098995851486),(1375,2810167),(1376,1603345245931348036),(1377,9445881521099196866747),(1378,9408911464061330055370),(1379,3449191),(1380,3137895),(1381,3449143),(1382,3137847),(1383,2576168112700718018210119968768038),(1384,108202919607636519910039593),(1385,8412553059505115930661),(1386,102266796671027),(1387,28253675588),(1388,619042261631404247767808622746),(1389,190225914478684),(1390,108207494967665984002654266),(1391,75262753570009313875116083),(1392,65289853400927223680278664),(1393,619041354937035044741709250732),(1394,1153058409173942441),(1395,3137905),(1396,25703596136),(1397,572024230805094504),(1398,2892119),(1399,314473646569938915446151954482),(1400,9445791437559562666152),(1401,591806673925196236353848246467),(1402,3514721),(1403,572022031043592240),(1404,140754603065566),(1405,1058471820607840434),(1406,828762948696850495),(1407,129757137559733),(1408,1616862093402620014),(1409,28522168424),(1410,3375196),(1411,9224412494276874133685),(1412,36876591393773878413795378),(1413,38387748699820661211217982),(1414,1148554808674230456),(1415,492771573822072727439798658286391317586018),(1416,11437553315291882373142),(1417,140204444598494),(1418,125355802558629),(1419,69827176398910),(1420,93091568025199964062130212),(1421,1148555359772221628),(1422,4501537042519411966002),(1423,107900909315477521983488036),(1424,180326819504153),(1425,125358554120309),(1426,9224435015573008916643),(1427,69826908086313),(1428,14832804012),(1429,6913040469),(1430,869295345343127705),(1431,140753260740801),(1432,923343489412317364),(1433,9482495752530923241638),(1434,107212988154007),(1435,572017632795385911),(1436,1720444884831625247),(1437,130307833233565),(1438,1040435979809480854),(1439,15436079223),(1440,102266796171322),(1441,17047142519),(1442,109413152260247),(1443,932356736383549611),(1444,9261310487121687404713),(1445,1612358492500041766),(1446,1071985919300100266),(1447,9187518984687434784937),(1448,14093884496544902135855),(1449,1058450378654703779),(1450,9224218816401005469850),(1452,619027450555939877247706792103),(1454,1148547660305096860),(1455,77378373754336014710841497),(1456,93696104703966975552266287),(1457,13614269150628454187070),(1458,1044962122311155878),(1459,315282214042779673),(1461,136904768495785),(1462,1058450378587521197),(1463,9224444020573777477795),(1464,75566018042582198885171357),(1465,9445602264933326889115),(1466,1153058408100192409),(1467,136904567169193),(1468,136905036931259),(1469,1153058409174016169),(1470,1121522215793655977),(1471,210015244214327),(1472,188021186420761),(1473,1022439721631121555),(1474,14094177265709348806778),(1475,864791192536604731),(1476,1873567272162738286),(1477,8338932739496235008195),(1479,8634112156677161812026),(1480,1031441426817654948),(1481,122606352302232),(1482,7859182271295569412253),(1483,125357211844713),(1484,93696104730990772742447142),(1486,1720480623255535743),(1487,14499618266382263214146),(1488,982954919004746136508650536964),(1489,2883669),(1490,3514471),(1491,2941031),(1492,186923755413581),(1493,1153058409375260825),(1495,188180185373013794954013704196),(1497,77380476845302100222591171),(1498,115759148765143262889959477),(1499,4686004483256507392055),(1500,69520245219352135603650710),(1501,1153058408033091736),(1502,1071985919098437788),(1504,572024230804947006),(1505,13691756725),(1506,11437553315291949621270),(1509,60480321028199),(1510,36876591411788274305744937),(1511,193531228405821),(1512,2809948),(1513,7919599686),(1514,2883601),(1515,1153058959399747787),(1516,572024230805094492),(1517,7919542342),(1518,8560320698774942179491),(1519,121510263619773),(1520,140753260839141),(1521,960664442326796289785557286916),(1522,572024230805037148),(1523,69786640224335381848774259066278035460),(1524,70126147164355531113824418),(1525,136355146358895),(1526,2883661),(1527,9224290869046234284187),(1528,1153038615481647210),(1529,1121524413205626980),(1530,69520023853916902279889046),(1531,12987804915163755413528),(1532,8539926922006708707957230795456562),(1533,1720444883825025079),(1534,9408708773487305867414),(1535,589330490434425815846331203746),(1536,9408884439713913954479),(1537,1477237856945905689),(1538,9445858986606707908795),(1539,9445737374571684036767),(1540,756688303973269527),(1541,93091568020694714965925929),(1542,102767882015088626289516598),(1543,128655746392175),(1544,1144042963514286180),(1545,5050909321196418182810300444950690),(1546,1067454278904684692),(1547,126456723136623),(1549,302093037177424473629816930340),(1550,1126029113687449763),(1551,129208187396260),(1552,14499595759925105573892),(1553,9445858912379068653593),(1554,1144042960293060660),(1555,1035926878865449012),(1556,1053941275630002228),(1557,36876517638324430972928050),(1558,70126147164348934111248553),(1559,1663175),(1560,5192928283520327812727933097984150),(1561,188024407367699),(1564,8744752085973725454484),(1566,180326886924296),(1567,118479416146543790858043398),(1568,1657394488840413225),(1569,9445858965163882160276),(1570,129207985799332),(1572,633900866611943783242046849204),(1573,22012559367),(1574,8117526774614708166811),(1575,98966449619093),(1576,23690395670),(1578,1044961019980849315),(1579,2474746160557239886507032508252185),(1580,103915728519336),(1581,93091568025198314593132563),(1582,1148554809747972280),(1584,1121500773102297254),(1585,302093037177424473629817077810),(1586,1126036811879555253),(1587,15906611389),(1588,8523265061247782371497),(1589,8707908163813707784361),(1590,619041657131425310270664491162),(1591,619040748813742612264443461786),(1593,38883813401445122564080922563143155737),(1595,71032841529079698275426491),(1596,17780006657277244793562698656725909508),(1597,7859159753297432559769),(1598,9187437918794227794073),(1599,122608432717980),(1600,1148554809680863401),(1601,131403519197352),(1602,28790153241),(1603,20871307289),(1604,279253966913945625),(1605,1153058958930051259),(1607,843868),(1609,140203236270255),(1610,16040845470),(1611,9445881521098190209182),(1612,7919599638),(1613,140754603065534),(1614,71334740884030589123387548),(1615,13691756731),(1617,77379702055031054783651988),(1618,1630367393921196109),(1619,8707894644217726066852),(1620,1153058959399542957),(1622,7859263338287885222045),(1624,3137883),(1625,1121523315305259177),(1628,136904969986241),(1629,1153058959399755957),(1631,8744806155560083431613),(1633,7121289989799294681236),(1634,8117540287063797440665),(1635,65288783480752204265234568),(1636,1720501510016548926),(1637,137454121312403),(1638,8523224525002509721750),(1639,2474746160557239751383100902752281),(1641,31133566367625808347283497),(1642,125359560949957),(1643,13245334269154263154750),(1644,1153058409308528824),(1645,9445881521098123124919),(1646,93091568025198314727579668),(1647,9445881521099196866719),(1648,574473093789347045242760929416),(1649,124258908332210),(1650,4624948992938567546805386831249571),(1651,108203214782563847118823462),(1653,878300893853974677),(1654,13208440770560342220841),(1655,97318457376933),(1656,70124781916130796891324552),(1658,1040432131384615062),(1659,1040435979809628329),(1660,1076489519061254295),(1662,9224241334949502181530),(1663,8523265057399156056214),(1665,8117526774614708134039),(1666,130307497402557),(1667,9445858995953630675137),(1668,9445881521098593108161),(1669,9224389967482644349111),(1670,860287595661549730),(1671,6936804533563641110676),(1672,1040457420152053829),(1673,71939609694265668242096290),(1674,8449478083853298245780),(1675,118477608298068373619736582),(1676,75264081852675110420553876),(1677,9224214307853038772375),(1679,1144050660633444539),(1681,17047535735),(1682,139653682086014),(1685,7859182273494592667801),(1686,16644882551),(1687,7121289989799294681252),(1688,918840439138066596),(1689,1053968770869780564),(1690,1126024165750792355),(1691,619040748739955637618738479258),(1692,128658296963124),(1694,9224435015574619676847),(1695,1148531167496462499),(1697,17047683191),(1699,136354744402037),(1700,106115154485396),(1702,13826056389),(1703,8412553066109567713317),(1704,828762948898160788),(1705,196828286730432),(1706,7527140876319328600212),(1707,1035930177400332346),(1708,14228742341),(1709,8781650092016168157382),(1711,1053958868487168084),(1712,8781704146756165746787),(1714,8781690619463602692265),(1715,36876517624813079381860393),(1716,9445881521098123108527),(1717,8449527626197978390676),(1718,837753097467387927),(1719,1031424932129874068),(1720,995395035397914781),(1721,113262516879511),(1722,8707921672961711890605),(1723,1126024165750956215),(1724,8707723493685574607012),(1725,128658296529007),(1727,564564737845581523619895107668),(1728,136354744139893),(1729,6936804533563976687785),(1730,139654017630367),(1731,9224435015574619766959),(1732,106663500767381),(1733,136351656140851),(1734,188031925125204),(1735,11364005061113443401733),(1736,3407821184061941011639786663198744),(1737,1540357526599286839),(1738,846777347407683748),(1739,8117540287063797244057),(1740,106663500800151),(1741,14094348405790032740470),(1742,14094348405790032707643),(1743,927842140230459543),(1744,1720503715952058490),(1746,619045283687622302266452934804),(1747,1148554808674230453),(1748,8523251547150365376687),(1749,5152351081589192621469306923368650),(1750,1603372184033337412),(1751,1058450378587398298),(1752,36876591411788274439987241),(1753,1040455773703495846),(1754,14094366441079263150198),(1755,70728875746904060178432053),(1756,579413973687908020369880449062),(1757,1153058409173819545),(1758,77380661420818231379460264),(1759,5192928283519848197384765026140320),(1760,1053968768722288692),(1761,75565981212140597354537108),(1762,1153061707239137467),(1763,136354878374007),(1764,1144019870682701883),(1765,125909316329618),(1766,1540370722752282649),(1767,9150575969590041936053),(1768,927846539149631651),(1769,9224290877294182326426),(1770,1612349146718330947),(1771,6936804533563037032601),(1772,873798943896707223),(1773,3137899),(1774,62266800982128803282567318),(1776,1540370722752495742),(1777,1126029663980322997),(1779,71032730672951778725888163),(1780,77378373754329416634458265),(1781,9445881521099196784815),(1782,188031925256292),(1783,23575750731574232662335494),(1785,7969853728537095381128),(1786,131407344877727),(1787,72241656596165144261968018),(1788,9224426004526671560861),(1789,767593552125670840301001302066),(1790,8377214591766401655436196924842024),(1791,125907236135075),(1792,1148554258247327935),(1793,93696104699460626541756441),(1794,1116991667460038697),(1795,5152351080682461322716897906999454),(1796,128658297225300),(1798,819738698890780713),(1800,302093037177397447083378114610),(1801,188029374496823),(1802,116558635663509),(1803,112162870960284),(1804,864774695164502069),(1805,1153058409375260853),(1807,75566571647587285131018405),(1808,9224430510325926363322),(1809,70126147164364328146477219),(1810,9445854489604418863287),(1811,4665491530434274064884197269643413),(1812,1067481769849741484),(1813,196819964190818),(1815,36876591452319022087331865),(1816,824257148703932567),(1817,13208733547971327385703),(1818,25703735318),(1820,115461086585174478713471094),(1821,616563659809334222686961025174),(1822,9187320822454331687062),(1823,855786745887121574),(1824,9187509997278986649769),(1826,9445854489604083163321),(1829,130307430449349),(1830,7969952822024763351198),(1831,1026924630970269861),(1832,8707908163813707718825),(1833,4685954937063872061481),(1835,1053967670016065621),(1836,1153058409173934249),(1837,15436415081),(1839,9187406390848056967318),(1840,75264118804708954893262984),(1841,1044961022799544493),(1842,75566534727064344801419420),(1844,105563317264407),(1845,1067478468093321378),(1847,13355992209000575590442),(1848,1044962122311262374),(1849,1044962122311262411),(1851,1053967671358914670),(1852,1053958869560975444),(1853,76775423666717570975252678),(1854,1026920782679015475),(1855,136903963189435),(1856,136904701386921),(1857,1121523313761829051),(1859,1144045712696787135),(1860,8560329705973794463902),(1862,93700163555185471024562238),(1863,139653278580841),(1864,1044962122311393487),(1865,125359158362309),(1866,63777849122836),(1867,7084378486153653002398),(1869,102265856532538),(1870,75264192600716638376313001),(1871,8560329705973794488478),(1873,23958765672),(1874,15705358528),(1876,1121513418358202515),(1877,1126025815018365091),(1878,7010587004609114628248),(1879,574474000778877679640929181832),(1880,1126026914529992867),(1881,1126026914530025635),(1882,8781695141208124932262),(1883,24696963173),(1884,202325441904750),(1885,619040145863654989422258593979),(1886,127008828022930),(1887,16644866153),(1888,7859159753297432445081),(1889,75566424046613098898489500),(1890,6789158511833712345236),(1892,140203504869569),(1893,36876185556371766163947561),(1894,1121525515335098537),(1895,13135108703458003951674),(1896,1477306034988687430),(1897,136354744401989),(1899,1071983720276615337),(1900,571997215297214292179675316372),(1901,819750801170038951),(1902,1153058409308135593),(1903,9445881521098123075767),(1904,8707903660214080413865),(1905,8707908163813707784365),(1906,9445800424966601416864),(1907,1144039663905783877),(1908,23019241576),(1909,9445881514499979591838),(1910,61662338072320388378099860),(1911,70126220802706440843501704),(1912,130306960687260),(1914,909835989534924979),(1916,14966964375),(1918,9187519004478375608489),(1919,9187537021625664159913),(1920,1153058409308160169),(1921,9445858987156463657141),(1922,125358553464925),(1923,16644735069),(1924,616565474637103360256675184828),(1925,8560329705972988944547),(1926,1130531065322315939),(1927,1031436477001932956),(1928,6912548889),(1930,69826908110952),(1931,5050795414994812656732246675472532),(1932,1144019870952112191),(1933,628949104905095595074092613695),(1934,5152351081587569096297995543396522),(1935,14130777950053544157206),(1936,75566645439072129009680583),(1937,777463220856599546766528233519),(1938,1540356427087642679),(1939,210015244697703),(1942,69219342060632772667801748),(1943,8154348193072454975652),(1944,616564265785084220624243851426),(1945,1067481769849888980),(1946,77078208532948988603146421),(1947,9408960980014240940182)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2176899 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb84131843b00f1 0x8c253dc67f05ba 0x3c3c18742318a2e 0x2d5e02d8e08952f) (w 0x2d6e37c86450ded 0x25725b4c6bb0dfe 0x1c0c4204b5796ae 0x2e3679a8b229083)) (q (w 0x2e345ab884112b9 0x275a420c95d00b6 0x1ec4878b9b8cb6 0x21044af8b571646) (w 0x2eb64ae805b12b6 0x29ba5d8c3590461 0x1c14027893111f6 0x2eb42ee884112be))) (q (q (w 0x212c436895d16ae 0x2efe1b2829291f7 0x2d5c5d685dd11f6 0x21044af89d712ba) (w 0x252c4ae805b12b6 0x21060f6898a80b7 0x353202cc7b100b1 0x2fa4798846708f2)) (q (w 0x188c77144678aba 0x2d5e064807891f7 0x87c00381650c31 0x1e7c35e86170b9a) (w 0xb840648314800f 0x59679786dc8193 0x31430cc3450621 0x18660678618975b)))) (q (q (q (w 0x1b6c4ee858f1ae1 0xe9c1be458f8db2 0xdd439887ad049a 0x19ac33387250e5a) (w 0x199c12585f0978f 0x4c45e34bc98cd2 0x19ac33383a706fe 0x266c61f872d0f5a)) (q (w 0xb7c1708078874f 0x1b5c5ef86d8978f 0x27364e68aac97bf 0x1af47104c1981da) (w 0x30de2f18a88986b 0x38436b85251931 0x1ec41e38bf513ba 0x298435d8a9d0b1e))) (q (q (w 0x1c70d85c70b02 0x298616d83470cca 0x30ee37f81a712d9 0x3492530c05b14c2) (w 0x77c72c8c1f0dfe 0x2552530ca610bc6 0x62429c4c3f8ba6 0xecc5478b13188f)) (q (w 0x1aec5b48c37106e 0x298461d8007187e 0x14ea41bc0a500b6 0x1cc1bc453b8f62) (w 0x375a039c8370bba 0x77c77089dd0da2 0x20c403948378aba 0x298673989ec80e7))))) (q (q (q (q (w 0x12441d34c3b9c3e 0x3d428e8bc9194a 0x21243d087b51032 0x199408489f6874f) (w 0x294382800700b6 0x189c39e4c5380e6 0x3c643f68a2c98bf 0x1b84052866718a6)) (q (w 0x282c5c247ed80e6 0x3cc423686650cce 0x177450c8c55106e 0x1fb41af8073014a) (w 0x20dc0848cc8906f 0x29478c805b0cce 0x272241bc0730dc2 0x48408f81e10e7e))) (q (q (w 0x89436c867f132a 0x1c1439a85e313e6 0xd7c41b8121877e 0x389c28b473f8fda) (w 0x2dec18785dd03b2 0x1c140278d4913ca 0x1fb616d8347077e 0x1af43efc7df0c71)) (q (w 0x1f7a41bc6650cce 0x38441b868715c6 0x7840ec807917ea 0x199c1878bad044a) (w 0x8962c082db0cca 0x7b42d2c5a5129d 0x212c08b8ac70ef6 0x1b2c31c8d7b143e)))) (q (q (q (w 0x118403c853b0d7a 0x199c18680c50b36 0x16042e386690cca 0x8941e389dd1786) (w 0xd1c3f685dd0bc6 0x45e05280730e7e 0x346434d80070fbd 0x2fd415f80e11d2e)) (q (w 0x17742f18117144e 0xb6c1a386650cce 0x1ce39f80730fda 0x3dc6e588d300f1) (w 0x48c0bd8f1681ef 0x1b4436580f713f6 0xb6c6b78311008e 0x45e1a38c551c36))) (q (q (w 0x23ec2ca846100d1 0x3144ee80790ac2 0x1cc62a8117019e 0x1ce39f87ed068e) (w 0x1cfc03985171445 0x1a1c3658310822f 0x3f450f80ab013e 0x160415f8bf50a2e)) (q (w 0x1d408b85dd0bc6 0x1cfc1a382db00e6 0x27e42289f680e7 0x45e00d85631c45) (w 0x37ba112c6bd0e71 0x142c15885450296 0x213c436897b15ea 0x176c4eb884b109a)))))) (q (q (q (q (q (w 0x14ee2368c5e8563 0x1cc2ee8bbf123d 0x29ca2c0c05b0d1a 0x19a42c08925184e) (w 0x1cc02d868d0bb6 0x19a42398a9e8b03 0x1ce60dc88508c73 0x15742ee898b08ce)) (q (w 0x24ac35d8639124a 0x1a3403983190b02 0x9d22c0c21900b6 0x2494459827595e2) (w 0x19a437f8bab0bba 0x1cc2c0891b0432 0x247a31cc05b0d1a 0x24942ee873f8526))) (q (q (w 0x226c31c892b151a 0x1a3403986670b02 0x1cfa2c0c10500b6 0x160448383670bc6) (w 0x160602d868d00e6 0x16c34680730f8d 0x1cfe71a89d68c73 0x24ac35d8b7b0fb5)) (q (w 0x178c5f089270e7e 0x18e472c891b01da 0x1a34039858111e6 0x2afc5e2463980b6) (w 0x1f6e076833b155a 0x1cc33485dd1b81 0x275a3efc05b0d1a 0x249c49587ed8212)))) (q (q (q (w 0x20de02d868d00e6 0x2ab448d875d123d 0x20dc3ef858111e6 0x226e02d868d00e6) (w 0x345c09981f10e19 0x247407683250642 0x124448f8855181a 0x1ed428e851f0926)) (q (w 0x199c44d87dd13d6 0x232c44e866b0cca 0x241c2c088f310d2 0xcd429389270c72) (w 0x1cc3ef86ff0d4a 0x1e6c41b805b0d1a 0x2ab4606891e90ab 0x149c42a87d90fca))) (q (q (w 0x1f7c41b86ff0d4a 0x1a34039858111e6 0x1f1c13a458180b6 0x16c34686390b02) (w 0x28f44b1407380e6 0x145c08283bd0562 0x199c01188b10cca 0x1a244888b23077e)) (q (w 0x258403d8a1d00b6 0x1a245918705060a 0x1cc4a6805b00e6 0x76a03dc05b0d12) (w 0x2945c68c650c3e 0x253403986bb1646 0x141c28e846d0916 0x1fdc3fa886d0f6a))))) (q (q (q (q (w 0x3c14647853d0ebe 0x1994333807b12ce 0x1ce02d80730d12 0x1b6203dc3c71075) (w 0x245a158c6db1de2 0x171c2e8859d03be 0x25cc7298938877b 0x2844a987011a92)) (q (w 0x25ac4b78d37077a 0x15742af88350b16 0x1afc0ef891703b2 0x25ba1dec1e1076a) (w 0x1b8c55086270c16 0x1a43da84ab1092 0x199c09681590a3e 0x2bfc29286bf0cca))) (q (q (w 0x1cc02d868d1252 0x162e1e58bc08b03 0x1c044b98581107e 0x2bfc29286650cce) (w 0x24a43cf83bd03c2 0x16c0398d470d1a 0x254a1dec07312a6 0x24a43cf85818e02)) (q (w 0x1cc02d8d470d1a 0x147c3b2881e8c73 0x25cc209862b161e 0x3c1c18886390e0e) (w 0x31b44b78651025a 0xb741de86170c42 0x199c3cf86bf076a 0x24a40ec81e10cd2)))) (q (q (q (w 0x1cc6a3805b0d1a 0x149c1d38a38877b 0x23a434686650cce 0x16c4a388bd1112) (w 0x18e61de83a780e6 0x25ca3e3c07312a5 0x2a6231cc0730c72 0x157c70f8f070916)) (q (w 0x18e44b786bd0c2e 0xef46a386650cce 0x147231cc07312e6 0x3c1c24587df8fd2) (w 0x157435e86171c3e 0x18c4315896b12de 0x351c33389730c72 0x1a31cc3bd00e6))) (q (q (w 0x1a344948d470b02 0x1fa6039863900b6 0x25ac31c8c930f8d 0x1cc3f4896f0c52) (w 0x189c2c086f6903f 0x20de03986390d76 0x1cc41b83eb12a5 0x19945e948378c72)) (q (w 0x764689846d1e0e 0x207c3468929106e 0x1fa44b7862912d6 0x16c03986271a8e) (w 0x25bc54d8b048fd3 0x23a46a386690c2e 0xef44a388bd1112 0xef603987e91e0e))))))) (q (q (q (q (q (q (w 0x24a41de87570f8d 0x18e435d805b0d1a 0xd6c6eb43bd80e6 0x35c416f8a7a8c73) (w 0x18c30b8741188a 0x27c4b94757878e 0x166c3a1859c813f 0x1a0c06c85968e87)) (q (w 0xd546ca830f042e 0x295436e4217877e 0x165c2ce867b0ac2 0x19d633a85bc8b3b) (w 0x25ac314880b1331 0x24e410c85db0cea 0x18e402282168fd3 0x18ac59b4217877e))) (q (q (w 0x85c3f489169017 0x1e42cc84391a62 0x18844ee80c9106a 0x25bc1df81170b3a) (w 0x18ac1d340c9983e 0x27e410bc973022f 0x25bc34689290f8e 0x1e7a2cec07300b6)) (q (w 0x3246a343fd87fa 0x1a3449487c7077a 0x85a064c07300b6 0x1aec58d421780e6) (w 0x24a43e383bf042e 0x85e039805b0d1a 0x85c4ee8d710b39 0x24a41de8d4712de)))) (q (q (q (w 0x1e7e02d868d00e6 0x1af430b81651889 0x5941fe879e82cb 0x355418783571c2a) (w 0x1f1c1df83bd1a8e 0x1cc02d868d1252 0x2e2c6fb8af882cb 0x38046df43fd80f2)) (q (w 0x35ac08b897307fa 0xefc367815f02c6 0x16c34689290f8e 0x85c2c6862313ba) (w 0x167406480731a8e 0x19fc342868312de 0x59416e82e105be 0x16c039868d1252))) (q (q (w 0x1d043ab8534822f 0x351c0b28683022e 0x24a43e383bf077a 0x45e039805b0d1a) (w 0x2343a08aff013d 0x19942308a551e0e 0x1a3449487c7077e 0x351c08b862100b6)) (q (w 0xe9c4b9409f80e6 0x28438086291056 0x20d42c7831512d6 0x19ec341855d0ac6) (w 0x27c622859b12de 0xef46a381170c42 0x1a3449487c7077e 0x27e064807300b6))))) (q (q (q (q (w 0xefc04f82db1a5d 0x1cc49483bd0f8e 0x7202dc05b0d1a 0x13bc36e401d8d7a) (w 0x325a039c05b0cfa 0x1c0435d8a49165a 0x12d463383ec813f 0x28140bc815c8193)) (q (w 0x5208bc2db065a 0x24820b2c6f907de 0x5543fe421791d6 0x1afc54a839b0142) (w 0x2b0a1d3c2dd076a 0x1b5a1dec6c30e06 0x3b1428b43ed8f66 0x1ad435c894487fb))) (q (q (w 0xf607d803c88c3 0x3ee37b818915f1 0x3af22c7cc291245 0x1764485459d9706) (w 0x1a2c0e68b1913ea 0xb44a547578f12 0x2402016c8f9123e 0x24dc4a289150fb6)) (q (w 0x1ece1e883248f3f 0x1f1e36c8b3117bd 0x5407c83e91771 0x1a2c16587588fd3) (w 0x25fc265871c903f 0x2af40c485390766 0x20ae2b2800d0c82 0x31e241ac69112a9)))) (q (q (q (w 0x1afc64548378922 0x20fe70c891e9077 0x38846ac80a500e1 0x185c2ca8c1f0d7a) (w 0x364447f40718abe 0x85c49148559202 0x312479987c6842f 0x191c32480148f8f)) (q (w 0x247c19e890c8c93 0x3bf2465c8f91137 0x249a469c6850d02 0x25c2475c9070396) (w 0x4f24e4c6b10d6a 0x227c1ce83b9014e 0x37d43298c31054a 0xfd476f86f7099e))) (q (q (w 0x188c65440a785c6 0x1452329c83b1652 0x3745bc83e5096a 0x11844a885158dfe) (w 0x5244fc6b51392 0x1be4514864d07f2 0x24046438dfa8c9b 0x27d61b38f009393)) (q (w 0x24624bcc35d12f1 0x25c44958967179a 0x259c7738610940b 0x24ec168805b1d1e) (w 0x18465a189711292 0x10b4212817b10e5 0x28761a8886290e7 0x221c52d827903d1)))))) (q (q (q (q (q (w 0x144c1b3886283d3 0x20fe41f892e90c7 0x7a62f0835103d1 0x20c14f8eb50535) (w 0x2894120429f8586 0x296c20b8cf694ab 0xbfe06982fe882f 0x149c22c85d914c5)) (q (w 0x298e0c48e888bb3 0x262a53dc5130d4d 0x2864233c46717ba 0x36ec2ee855d0a26) (w 0x2a7e2ee8bab06f2 0x8ec29c84c7138d 0x2af441580fb07ee 0x1aec2b28641001a))) (q (q (w 0xb240e68c1a938f 0x2b0e1e388ba957f 0x2bc636d85331479 0xedc4478b290dad) (w 0x35da57cc6bf15e2 0x3aa40814b058d8a 0xd7c2898ae102f2 0x385c1894b0f8f52)) (q (w 0x219c170846518f6 0x1ea40bc8b0f0206 0x144c023812b15c2 0x1272081c0d306be) (w 0x187c59282590fae 0x135c33e85311652 0x1ea634587cc85c3 0x15742ef80d918d5)))) (q (q (q (w 0x2c3e29989dc90cf 0xd5c65d8c151651 0x2c6e35d80d313f2 0x1b6214ec29d19dd) (w 0x76a591c3bf01b2 0x1a20edc56510be 0x109c212815f04fa 0x9cc3fe4b25896a)) (q (w 0x1ff60b18b29019a 0xc42175c2e905d5 0x38aa596cc5516ae 0x58c0914b31974e) (w 0x10b414e842696af 0x2e0e3188ad0853b 0x22ae4558a0900f1 0x23e4486833b125d))) (q (q (w 0xd643818a709717 0x3fe66580fe971b 0x355a4f2c70313c9 0x2bea5d3c6e31b3a) (w 0x185c3eb4bad85d6 0x3f600b80fc9773 0x4fa5e0c0170279 0x6409e4017802e)) (q (w 0x6600c813e827b 0x1e2049c09300f1 0xb9c03c40ab8156 0x2860508078827f) (w 0x1e2173c4d900f1 0x2bc03c40a98152 0x28e0518078815f 0x1e2056c0ad00f1))))) (q (q (q (q (w 0x31c03c40c5818a 0x4ee09d8078818f 0x1e209cc13900f1 0xb9409f4079819a) (w 0x4fe26b82e6819b 0x1f22173c6411589 0x1a4451c44d985c6 0x186616d86188f93)) (q (w 0x220a4bcc2df12f1 0x1a5c4d648838d32 0x1e4634b8790935b 0x76a3d9c2d10f65) (w 0x1a3c79341db8c82 0x2ede3498bb6958b 0x1762297c6950a5d 0x1a4c56745d98d12))) (q (q (w 0x1d5e10c87568d13 0x37f2204c01b0811 0x1a647174acf80b6 0x2f763468c5697a7) (w 0x36e255fc68b157d 0x1a5c4d54bdf907e 0xe6607983989357 0x83c606c13f0d0d)) (q (w 0x1bfc64d45b18b62 0x306e35f8946982b 0x171c2ed87170b81 0x2d22613c96b0cf6) (w 0x9340434c298692 0x12e40a585410a8a 0x3cc35e896f1cf6 0x2bd44948b111342)))) (q (q (q (w 0x212c4278c2d1596 0x189c3448989066a 0x1ab42e085bd03da 0x222445e867f0cf6) (w 0x306c1e882d10dc2 0x350c50588e28a83 0xf442a0846d0dc2 0xcca2a0cc1b1272)) (q (w 0x17ec32a8e87168a 0xd3c6a6844115e6 0x309c5a484cd16ca 0x245c2a08a310e2e) (w 0x3afc2e785db12d6 0x171c33f867d0cf6 0x21b453f45418dc2 0x25aa4c4c84b0bf7))) (q (q (w 0x176c48b4a0b8b9e 0x139c68b8f2295e7 0x2c4616887110e1a 0x15062a086bb12e5) (w 0x17dc317862d0ab1 0x3544ff45598be6 0x17ce33e867b04ca 0xb3e16780b905f1)) (q (w 0x17de5c881d9027d 0xc525a2c49904c5 0x11644f74b91978e 0x2e9a4f7c5711d9e) (w 0x250c22e86b10d1e 0x1e1c4a04c1b9292 0x1bfc53d8ae5127e 0x1aa21b3c3671836)))))))) (q (q (q (q (q (q (q (w 0xc144a44a7b8a26 0x309e4a182231837 0x250c61381a7127d 0x25045958942984f) (w 0x9c26f4c2d927e 0x1724562884b0fa6 0x2b1c2aa40278a4e 0x1a3c31886e31096)) (q (w 0x30c64a486b11286 0x1732629cf1111ed 0x314a62acaf11e06 0x179437f86a30a26) (w 0x242c6188c2d1286 0x88c7648b8e98af 0x311a5c7cc31185a 0x1b0437a86f70766))) (q (q (w 0x26d42aa8add0c4e 0x35b4239850d0fc2 0x250c4a085c90d2e 0x315c5c7892d06ce) (w 0xd9e61886ff1862 0x1b0437b83eb1279 0x29cc53b8627128a 0xd9c37f85cb0a96)) (q (w 0xd9e4a189411862 0x1e2286caed1309 0x2b941b345558ac2 0x1bfc60d894286cf) (w 0xd8c49e436786ce 0x309c629436786ce 0x250c1b3890b127a 0x1394088810c86cf)))) (q (q (q (w 0x30d2088c4dd00b6 0x6bc0f145cb8bba 0x250e3138a388deb 0x29ce49e8e8106cd) (w 0x25145398b9b1215 0x24f43828525165e 0x11845e6894494e7 0x3b2448e8ad51682)) (q (w 0xde44a08da713ca 0x1bfc35185e11216 0x149c49f893d06ce 0x7b41f58ade93cb) (w 0x2ab411382f5125a 0x20244f187210f1e 0x2504535868b0ffe 0x277419e8ad30086))) (q (q (w 0x24744858e9b128a 0x27e46408ec90786 0x279428988f7127a 0x1bfc36b86db073e) (w 0x24fc29283670d76 0x29cc4a449e58a4e 0x144c67549e593ca 0x2b4e0c280fc94e7)) (q (w 0x16c456ec32b0ef6 0xb6c27d867d027e 0xc42511ca23068e 0x2b7e16d84ef0da6) (w 0x2b96343856700f1 0x2cd2576c2db1d62 0xb6c195877b030a 0x1b245764b8f868e))))) (q (q (q (q (w 0x287c5118adf09fe 0x2b72364c367068e 0x9fc5944a23841e 0xb6c27a83111aa2) (w 0xb6c51144f5868e 0xfac4a44a23868e 0x126c4a2893d1736 0xd9c72f84790896)) (q (w 0x2b741f4893c95bb 0xd9c105890b0652 0x28b414a83da95bb 0x14f43f9870f0b06) (w 0x26dc4a442958d22 0x27ec59a8169052a 0x1ab433d8b8f15ba 0x4fc2808aed00f2))) (q (q (w 0x229436484f51446 0xb6c18c89e511a2 0x2b7c27f429586ce 0x144c5ba80d30a06) (w 0x67214ac347052a 0x4ac57080f9083e 0x34c63e8047024e 0xb6c431851316ea)) (q (w 0xeec49e43db868e 0xeee13f81e508ca 0x33dc52d84170231 0x288c1dd85e11dba) (w 0xb6c1888d5104fe 0xd1c1ed8045052a 0x1c6c29e43bb86ce 0x11344f288f71806)))) (q (q (q (w 0x32cc74d890b07b6 0xd9c14a83bb09ee 0xeee382893c852b 0x2cc1df829d062d) (w 0x1d4c087810d031a 0x24b419d8aad0fca 0x3c044858043052a 0xeec6b6893d06ce)) (q (w 0x105e47b8295125a 0x105e20b83591279 0x105c27ac8630205 0x2bc214ac367052a) (w 0x21e220bc39f0d7a 0x1ab649e85838e0a 0x35b4206c40d1559 0x24b456a8b411316))) (q (q (w 0xcf42ee855d009e 0xd9c38288591216 0x1ab447b8295123a 0x1cb4246851c8d93) (w 0xe943d387ad0e12 0xbd417c80bb016a 0x22944968ad503e2 0x247419e887111a2)) (q (w 0x3be42678c14891b 0x252452483eb1e6e 0x7b415b848d0c76 0x1e3c41282270452) (w 0x202450987a50e42 0x353c3458a6b0ffe 0x10c19e86c91282 0x11844a28e9b1216)))))) (q (q (q (q (q (w 0xd9c382847f10b2 0x23dc14a891d13ca 0x24f214ac93d0d5a 0x1c8c3e7448d977e) (w 0x2d044f2891d1562 0x123447b8d6d0632 0x1c4a246c295127e 0xeee49e848d0776)) (q (w 0x27ac3fa89e50a79 0x116402d89e509be 0xd9c1dd85dd1282 0x20aa1ddc295127e) (w 0xde2246c00d07d6 0x27bc4a085dd1c4a 0x1bfc35d848d128a 0x24fc02d89e506ce))) (q (q (w 0xeee1dd892d052a 0x11644a285cb1281 0x1f4c38784df13ae 0xd9c29e87f70fe6) (w 0xa5449f805b13ca 0x15e214ac3bb1292 0x4f21b3c725039e 0x2f0209ecd9902fe)) (q (w 0x1f3209ec13d02fe 0x37720bfc51d0bda 0xfa400a43bb85b6 0x1d6c6f6457987ce) (w 0x172e708875908b2 0x2cf22f6cae70f91 0x13146e880151a36 0x3c09f88cf04c2)))) (q (q (q (w 0x15941718b050d8a 0x1b262f08a308d5b 0x1c6e49385531165 0x246a391c5531855) (w 0x1cb670688f30676 0x333a003c00704e9 0xb7c42842758d32 0x1e9e1558d728ea7)) (q (w 0x26b23d6c1610725 0x18840b847978f2e 0x37fc2aa417180ce 0x14cc4ee84f90b36) (w 0x166a428cb2903c2 0x1a0c5e3887188c6 0x27740f08851062a 0x254a428c5331652))) (q (q (w 0x2f0c4ca86df0d3e 0x13f428084651bc6 0x1a744a948a58bee 0x1b7c0f088fb061e) (w 0x2f0c0348bc70cf6 0x35423284631bc6 0x158c2aa48b3914a 0xc3478489528aab)) (q (w 0x22cc27d85550b36 0x2e42186c5f7114a 0xf1c280859308c6 0x17dc18689dd01aa) (w 0x2ca41e28850861b 0x2f1a186c30d10a3 0x1a22452c6831e5a 0xf22459c2d103f2))))) (q (q (q (q (w 0x1bfc41a43c985d6 0x1414086483592a6 0x1e34520837b090e 0x19c433282f90f16) (w 0x29ac24a851c8a0b 0x1e2c3c289b30f4a 0x4c439844958cda 0x6b43d281ef0a3e)) (q (w 0x2fc4535824f0ffe 0x125417a839f074a 0x1c543e287090f56 0x149459482670e4a) (w 0x30f422684570a02 0x21d446a8c031506 0x19bc332866d1152 0x2ec05a80b30ce2))) (q (q (w 0x15c45cb80430a0a 0x247c10c889b039a 0xbd420b8950835b 0x19945098a1b14d6) (w 0x4fa0f7c1cd0ce2 0x6b415b8457132e 0x1ef41148c031506 0x2d405d81ef0ede)) (q (w 0xb402188350a0a 0x226c454887511aa 0x2e5c48f81cd11f2 0x20da016c5710432) (w 0x43408780bb031e 0x2b145648b4a8177 0xc4c4528316821f 0xc442318bc6835b)))) (q (q (q (w 0x6b40f089fd09fe 0xefc14e830e83df 0x1abc31589c0882f 0x5ce2ee8172892b) (w 0x3692282c4c70c29 0x3c44480466d95da 0x16162c2896c8e2b 0xd7c289812b05fd)) (q (w 0xbfe55f892a8257 0x1fbc0e1c14b0385 0x21b44bd87f70edf 0x40c4828de10fc2) (w 0x257c5a18abf184a 0x23042e3889f0bb2 0x18bc31688ed111a 0x30442a685e11232))) (q (q (w 0x24ec4b885850bba 0x2d0c05282fe8f17 0x25c42a6889f0c22 0xfa40ae42ff9276) (w 0x45e16d8117082e 0x1c8411482b70385 0xcf4403880915ea 0x45c4958a6b039a)) (q (w 0x10c4aa8705069a 0x23b444688c1020a 0x184648c862f0c5a 0x1e36289802b12a9) (w 0x257c3c686111209 0x178448c85c70bb2 0x16142ee8c110a9a 0x1f1a308c78b12e2))))))) (q (q (q (q (q (q (w 0x1bfc35d8517143e 0xb41658bcc8f17 0x19b44a8890d123e 0x179438e878b027e) (w 0xfd414a83eb113e 0x37ac00a84cb182a 0x2c4c37f86bb01f6 0x258a016c6270ae2)) (q (w 0x2fca38ec9610c52 0x1c5448a478b8b3e 0xb43c5894f0c52 0xb63138c1507d6) (w 0x253c38ac62912a1 0x189c60a83eb0f17 0x357a016c02d0bc2 0x1eae4a7878d834e))) (q (q (w 0x2dd43d585dd0fc5 0x1bfc60a83eb005a 0x21ca016c6270c22 0x2e341ac87c584fa) (w 0xecc5c986db0db2 0x1aec052807b0b5e 0x1f122d7c0830dfe 0x246a3e2cb2918ce)) (q (w 0xbd23e3c8f31912 0x20243c78af5179e 0x1a2c0e68a6b100e 0x1bfc35d8ad50f8e) (w 0x1cb43138c150796 0x24bc1648c7285eb 0xef448f868b11f2 0xf2c44f872d05ea)))) (q (q (q (w 0x9d217ac627182a 0x242434583390592 0x153417a890711e2 0x189c60a83cb113e) (w 0xcdc16489c884eb 0xbd64938915126e 0x23f44998c871d19 0x30541e582f504ea)) (q (w 0x14e42d782758c4e 0x2c4c01685e10bba 0x305437f86bb01f6 0x247a2d7c6110c4e) (w 0x176455f89210446 0x2e823e3c54d0d32 0x142c2bb84e701e2 0x1d6c3ff84511106))) (q (q (w 0xb243ac873718c6 0x231c44c89070d16 0x18bc2a687c710ca 0x227c55f47c78d32) (w 0x254241ac6990b8e 0x304c5b787b10446 0x245449388350a92 0x227c2d784cb0f8e)) (q (w 0x178429c80830972 0x1aec07d8b13005a 0x171c30886270dfe 0x1ec4111894c8f8f) (w 0x189c2a48c1316de 0x31c09248358bba 0x267244dc5131c9a 0x5341d084551106))))) (q (q (q (q (w 0x2f9c70887cf0eb6 0x255c12987590e76 0x21e414a805b1e0a 0x18bc41a894d0a2a) (w 0x22c443e8e7d1246 0x1a643e3896311ba 0x227c2d784cb0796 0x177429c80830972)) (q (w 0x1aec07d8b13005a 0x18443138c150dfe 0x24c4111892e829b 0x2424499854d0bb2) (w 0x17742d7814d126e 0x536308802d0bc2 0x2940818f350765 0x178401685af029a))) (q (q (w 0x3ec58985390bba 0x184431386ff0d76 0x16be6af8958829b 0xc8a2eccba50f31) (w 0x1f842d089b50732 0x11cc4c28b1d0a5e 0x2684480887900b6 0x30541e585c7113e)) (q (w 0x2c4c29c84b91072 0x189c37f86bb01f6 0xb4447288851172 0xa540168629126e) (w 0x18440a6878b0a2a 0x319446c87c48733 0xd7461b8f3513f2 0x88637f86bb0442)))) (q (q (q (w 0x8842d385d90731 0xe660a686110f16 0x2f9c22a80c117c5 0x94c39d8e110f9e) (w 0x1cc44c0870d0ab6 0x220c3a2852701e2 0x21e402d85af0a16 0x220444f8aad11fe)) (q (w 0x25a431788b511c2 0x16c293817e8b43 0x268447f8879116e 0x1f943da89b50f36) (w 0x2b542d087dd0fc2 0x145411082950b4e 0x30541e585c7113e 0x2c4c29c84b91072))) (q (q (w 0x189c37f86bb01f6 0xb449a861112d2 0x1eac0bfc14d0732 0x1ea438e45a1829a) (w 0x227c2d086531576 0x2942d382c91072 0x2c4c29c817f07fe 0x305437f86bb01f6)) (q (w 0xe6449a86270c22 0x244a2d0c14d005a 0x194c46c871d179a 0x2942d38969113e) (w 0x1e4c4d088ff0f56 0x2942d382c90b42 0xe6449a817f07fe 0xb40a685391072)))))) (q (q (q (q (q (w 0x2c4c60a80fb0796 0x189c30886bb0dfe 0x53659d82b0805b 0x1b842ee87871821) (w 0xb473c802d1af6 0x27ac4e8857a82ff 0xf7c74143999426 0x3a0c1e582f487ff)) (q (w 0x1c1443c879f014a 0x309434580048af7 0x15ec1a683ff022e 0x30442f0862b0d22) (w 0x1c1443c86e10bba 0xb46bd817f181e 0xf2c0bb879e800b 0xd9419a88591392))) (q (q (w 0x1cd461282c90526 0x13c49b86e11af6 0xb631580050e0a 0x303a0bfc46d14fd) (w 0x15a403c402d805a 0xd6462e43ff8ace 0x244c64384da8af7 0x1441b1893515aa)) (q (w 0x30541e58735077a 0x1a943c588ff066a 0x161431380050dfe 0x2fe43fa45a1805a) (w 0xb24293853d0fee 0x24d441c805b0b5e 0x28645d585130b4e 0x1a8c44f89690b42)))) (q (q (q (w 0xb42c280050dfe 0x1a8c289878c8b43 0xb42c280050dfe 0x1c542d045a78b42) (w 0x1441b182f48b5f 0x1bfc35285af0e6a 0x189c60a83cb000a 0x1684314802d0b0a)) (q (w 0x1bfc35145858b4e 0x2d0c1648a048b43 0xb444f82751276 0x169e002805105de) (w 0x9d62bd875d04e9 0x15a42b380791db1 0x2d0c70145af8d06 0x1cd449545d99276))) (q (q (w 0xb400285a704ea 0x169e1b28a7a84eb 0x1dba308c0790621 0x29043df87f9104e) (w 0x18b42ed8043090e 0x23b448289190c5e 0x31744b888c1111a 0x9d439e846d005a)) (q (w 0x142c286270b4e 0x1d443e184868c57 0x30942ed804301da 0x241448c893b1686) (w 0x18b62658b12890f 0x1c362cc81af17d1 0x1c346a684cb14ad 0x189c2df873d06b2))))) (q (q (q (q (w 0xd341ac84870aba 0x11b40f6862b066a 0x9d42ae873d0b7e 0x16142d3802d0c4e) (w 0x9d60028b6b000a 0x3172243c00516d5 0x1c56381862b9c8a 0x294c608805105fd)) (q (w 0x1413a87151232 0x257c2e98487005a 0xb400282750e2a 0xcac13c811884eb) (w 0x82c1a88a5b0d06 0x29ea08cc8870d92 0xb44aa427986a6 0x132c2e142ff84ea))) (q (q (w 0x6243528015064e 0x2c4c60a86ff07f6 0x1a0c08d857c87f7 0x1b2410581190a2e) (w 0x189c1fd4487943a 0xfee17f8585000a 0x1b263cd89a1125d 0x1b243f28aad125d)) (q (w 0x84c4fa88f9123e 0xecc2e18569014a 0x14e404184cb1d22 0x305437f83cb0312) (w 0xbfc1fd8b130d76 0x9d431380050b0a 0x2c4c5318c14800b 0x1fc29c86fc85ff)))) (q (q (q (w 0x259a1fdc6c30106 0x25c40028a65187e 0x262c0f685d88b0b 0x28143f2855d0f36) (w 0x24ac5a182c91bc2 0x1c4c49d89051232 0x1c1402785a710b2 0x83c5b245d9913e)) (q (w 0x1b2634084d7027e 0x37322ecc5d912a9 0x29ac4958359022e 0x241448c880310da) (w 0x1bf64af870510f2 0x10b40bd84110335 0x1c141ac83bf084a 0x3ac07389828823))) (q (q (w 0x2ec11381a5084b 0x201c404837b0e42 0x24ac19e8a6b039a 0xabc15a82b70822) (w 0x270432e84930922 0x1bf440d8827138a 0x1c1443c89050086 0x177448c896712aa)) (q (w 0x227c2ec85c70bc2 0x22344608971000a 0x25b205dc95f11da 0x25c400280bb13aa) (w 0xfc400a40bb8b0a 0x16fa0d2c39507e6 0xe5478e8407054e 0xa9e2f68660844f))))))))) (q (q (q (q (q (q (q (q (w 0x189c0168f210b79 0x184c264849c805b 0x6045e0437b8c1a 0x31e06384fc880f) (w 0x1c20f7c0d303dd 0x174c37540718bba 0x263c64e458592be 0x135c27e84fb01a2)) (q (w 0x174e2318bac8b7f 0x2ea2ecc55d1081 0x2ee4aa85851972 0x161636282eb0d0d) (w 0x1f5c2b680a109fd 0x28240d28aaf0736 0x2ca41db82e304b6 0x184a2f6c6bd0a66))) (q (q (w 0x185c42b85951396 0x182a330c55f183e 0x305c45946eb9b56 0x1bf6486892f129e) (w 0xc3c0ae807f19dd 0xac2389c3bf082e 0x334343407b80f6 0x9fc0b080688e2b)) (q (w 0x6c2b6837a8e3b 0x36a46cf832c8e43 0x1b5c44786da8e7b 0x1af462a47598d8a) (w 0x1dbe06a89dc8ebb 0x14023c5c6df1946 0x1e362fb885101a6 0xce43cccf1f16fd)))) (q (q (q (w 0x242419c88f08f3f 0x3baa177c2ef0e5a 0xb04641808300fe 0x2bf41be47a98852) (w 0x253a3d5c247036e 0x13a438a47c38d2a 0x3a4453147c788c6 0x20260658500900f)) (q (w 0x206e45e88891305 0xae241ac2db1985 0x33e4197428d851a 0x30ea420c5650b8a) (w 0x165460f86bd014a 0x1af433085650c2e 0x22065b9813c90b3 0x176c044871f17a9))) (q (q (w 0x1c7e231878c8113 0x287a442c6ff07d9 0x144c09581030e0a 0xefc6974103808e) (w 0x74409f488785b6 0x2ffc06641d19122 0x1bdc6f48c94911b 0x22461f586bb1492)) (q (w 0x1b62452c13900d1 0x2f0c5c848b38192 0x2144280846508c6 0x1d263408748916f) (w 0x231c474836311a9 0xa4c46a48d18112 0x231c47485e111a2 0x14345ea40898112))))) (q (q (q (q (w 0x124026808913d2 0x1ac036804b00de 0x12e1718efe8093 0x1362de862d05fd) (w 0x1832035c5650c82 0x1a2036c83d1cd6 0x96c09d81370932 0x359c4a3406f84c2)) (q (w 0x11844b5891712de 0xbfe47589248113 0x28ba169c2d305a9 0x1a5462587bb13c6) (w 0x16b2230c5c705ab 0xdc01c86310116 0x1f844da886d1096 0xe434a80350a22))) (q (q (w 0x2a244ed889c8117 0x143635283351cb2 0x118428685d11131 0x14443f2879b05aa) (w 0x1a5401a8039117a 0x11842e488b088c3 0x230445e86ff05aa 0x3444241408b8116)) (q (w 0xcc01c85db1132 0x270a16ac08b116a 0x293c51781c10ce2 0x1d2c2268a1b13c6) (w 0x2fc08681110e9a 0x22c45a8033006a 0x4345d8889c821b 0x22b404588b50bba)))) (q (q (q (w 0xe64450410d820a 0x278c5178b810cde 0x175424287bd0f76 0x2fc44e83590733) (w 0x43445884590222 0xcc01a80391152 0xe6205fc8ad00b6 0xcd402d80330072)) (q (w 0x4364568459017e 0x22842f0820b14a9 0xcf419c88a91132 0x22d4458810d113a) (w 0xcd408280450116 0x2fc19a8231017e 0x2fe04588b5020a 0x43652087f91745))) (q (q (w 0x2fc44a86ff153d 0x22e205fc08b116a 0x2fc460873f0c2e 0x434241844d02e6) (w 0x22b401980350072 0x1202019c08b116a 0xcc4588039021a 0x32044544033915a)) (q (w 0x290462585db1132 0xd401c85090fc2 0x3b5a05fc08b116a 0x176c45888991286) (w 0x22c45a8c4b0baa 0x21b442587e11482 0x230434880350a1e 0x2d9c4508039017e)))))) (q (q (q (q (q (w 0x22c201bc039006e 0x227462585d505aa 0x143c3f08a41006e 0x230434880350072) (w 0x12946254037817e 0x225443188990bb6 0x22d401a8039006e 0x230434880330116)) (q (w 0x1aec5914033817e 0xcc45e40358e02 0x29bc18d88e28067 0x10b413e8a70806f) (w 0xe433f80408073 0x1061df841714e2 0xefc35d870100f5 0x22e6c5894680f7))) (q (q (w 0xcaa05fc1831929 0x1c82086c32f15a6 0x44636288cf0956 0x8c632c85cf12d1) (w 0xb56019804914bd 0x266a1ccc0490e49 0x12439444178092 0x1560248054885b)) (q (w 0xe01980490005 0x118602480330e61 0x1206019804909cd 0x120e01980491301) (w 0x1c42242c0330e11 0xcc5f344a58066 0xcc00444e78092 0x21e01980868013)))) (q (q (q (w 0xdd6024803306e9 0x29a2284c0331841 0xcc0e2450d8092 0x12401241c58092) (w 0x12454d40258066 0xcc533450f8066 0xcc024812e8a23 0x12401982cc825f)) (q (w 0x16b60248726859b 0x26aa0fdc04903f5 0xcc41b462d8092 0xcc2ac466f8092) (w 0x12458845598092 0x1240e147098066 0x1241b341c38066 0xcc024842486cf))) (q (q (w 0x1c460248bae884b 0xb4a024c0491035 0x335c67340338066 0x23fc076801285a7) (w 0x1c9e24283988e4b 0x1b62394c3cb05a5 0x14c459489a50c46 0x1cfe3c089588e63)) (q (w 0x1d2e5f085e3000d 0x213c57a8ba31b19 0x366c3a6c84b10da 0x129424047818176) (w 0x245c70289388f7b 0x240c212811c8ff3 0x371c39b481b9112 0x7b439448378116))))) (q (q (q (q (w 0x1ca6347832f065a 0xb8c00a83f318dd 0x32b406a88b6907b 0x22660028bea912b) (w 0x225644a85930a01 0x12dc25f84c30121 0x7840ec806900f2 0x140406a85550b36)) (q (w 0x24602d85f710a2 0x12de02d8de308ca 0x93c23080ef0909 0xe641ba8383049a) (w 0x59a077c66b0cce 0x35444a437581a2 0xe0e4ee805b0bee 0x2f2416a851b01dd))) (q (q (w 0x14c44d240ef891e 0x23604686d9090b 0x130e35d805b0e02 0x27da28dc3830dbd) (w 0x214428d45558cca 0x3bc2f8451b80b6 0x1b7e3d087b51032 0x21444ee83c70705)) (q (w 0x246048838380b6 0x157c3608e1f0b35 0x24c0a18726912b 0x24e232846300d2) (w 0x4fc44ec2051449 0x3c407980489143 0xd6c0ef81ac9153 0x1cd44a641ad81a6)))) (q (q (q (w 0x22b675f85d50b8e 0x173c4b08e811299 0x22b46c08a530baa 0x22c62ed890c915b) (w 0x2b2c03b85db1211 0x1aec05d86e31096 0x269441d86db052a 0x7b4386846509e6)) (q (w 0xcd472d855d1316 0x32e414986a3000a 0x199c45880510e0a 0x16c2e388ad0cca) (w 0x1b8c0f6857e916b 0x21b43cd884b0ea2 0x24bc0768aad0fca 0x199433389e1107e))) (q (q (w 0x247c02d840b11f2 0x2d94076840c8aff 0x194c1768335125e 0x1bfc4db86a51cb2) (w 0x22842bf80bb0d76 0x23e42e7894f0aba 0x102c2e3866b0cca 0x1be2206cb7700b6)) (q (w 0x15fe29c80151ad2 0x22d6456840d1169 0x233c231813f0b09 0x16c2af86170b2a) (w 0x8f66bc823c9173 0x1574552829b1d5d 0x146c34f8b2c8537 0x19fc5e182650be6))))))) (q (q (q (q (q (q (w 0x12dc23284630cf6 0x22d442883830122 0x22b42e3848b00b6 0xe0c2a084b68123) (w 0x22b4245805b10a2 0x2442a042658122 0x92c12780928a37 0x269404889528127)) (q (w 0x22b42e3859508ca 0x146e02d851b0dba 0x146c2f9c55d1415 0x254a28dc091115a) (w 0x77457948b5875e 0x2ca404885f30b2e 0x16c2e388ad0a36 0x17ce2a086da8a37))) (q (q (w 0x17ca45ec9a512a5 0x2443108953134a 0x146c4ee805b0a66 0x38c48145f3915a) (w 0x344337812f013a 0x24c25285010166 0x4fc29986230cd6 0x25bc127824d00b6)) (q (w 0x244444842d0c2e 0x22b428d89dd0286 0x276249896e8127 0x2745e4848f0125) (w 0x25bc33386690be2 0x244456851b0c2e 0x55442181388127 0x240a04ec05b027e)))) (q (q (q (w 0xf2c20c83751342 0x27467e83931272 0x17c41238093128e 0x212c4248acb1032) (w 0x19a433286671542 0x277429982651252 0x1b1c368809112de 0x185c44c805b0be6)) (q (w 0x17ca049c8ad0a36 0x25cc04980910e0e 0x2442f985810122 0x27606885188127) (w 0x173c4b585c71139 0x2442ed89170126 0x21441c184b68123 0x30e4594409380b6))) (q (q (w 0x2db444c40e380b6 0x9ac4f8811d0796 0x199c695890301da 0x99649c897300b6) (w 0x212c68f89d707a9 0x2ab43cf886d128e 0xe0e4b9890301da 0x13c41eacaa712a5)) (q (w 0x135c09f8f0b00b6 0x4fa20cc05b0d0e 0x1a1c25bc4d71e16 0x135c5b2451b80b6) (w 0xf522c0c05b0d0e 0x27321eac05b09d6 0x34c48180ed0676 0x245c49c83d50a06))))) (q (q (q (q (w 0x16040f68205041e 0x4fc33586650a62 0x146c20c805b0d0e 0xdac4fc826487ab) (w 0x9dc0df8205041e 0x32b4277807300d2 0x146c1ea8bc3062a 0x1ce02d8687027e)) (q (w 0xea464987db12e5 0x24e416e8947122e 0x54c0dfc90305b6 0x1a4039830301a6) (w 0x54e4a9805b01aa 0x254c1ab8355037d 0x2f0c0a9831700e6 0x141c2928bd082a7))) (q (q (w 0x1a1402d86651b9e 0x17040dfc46d0872 0x54e0398bc702a6 0x16c298845f1b9d) (w 0x29e2132cbc70d0a 0x2f1c2998eed037e 0x9940a983090602 0x16c4a9807305b6)) (q (w 0x378c06c8234837f 0x122c0498953037e 0x1cc132815305be 0x206416a89c480e7) (w 0x22644a388490f6a 0x104c4b988d70aaa 0x370c62184c30a4a 0x79458a823500ce)))) (q (q (q (w 0x2a9c6a48a4506aa 0x24c4b288890cce 0x1e44a9896f0916 0x1a0c2b485670aca) (w 0x2d92039c05b00e6 0x1f943cd875103da 0x240c19c80ed155a 0x2c5a0a9c55d0cca)) (q (w 0x130c4b981bf87a2 0x199c292853313ba 0x6640b341e580b6 0x7940a986dd13ba) (w 0x7942808465134a 0x16c17580ad128e 0x194a056c55d0d0e 0xbb42ca85010d9e))) (q (q (w 0x2d920a9c05b08c6 0x1a1c0a980ad0372 0x24e46c0855d1252 0x2e6c3808972815b) (w 0x1d0448b86db12de 0x119427688a1134a 0x1c041c1415380b6 0x74c0d7898a83cb)) (q (w 0x2b409f81530b32 0x2b66c0805b0aba 0x3441e181e50db5 0x165473189dd1652) (w 0x34d406540d180b6 0x13c427c8b651d86 0x2b4068846508c6 0x1574494805b1272)))))) (q (q (q (q (q (w 0x13c468540ad9b02 0x2122068c55d08c6 0x22644eb811d0dbe 0x1c044b984930922) (w 0x25bc6e986db128e 0x2ca432881430786 0x398c4ee86210c2e 0x19a433380d10b2a)) (q (w 0x360402d855d1112 0x1402068c073015a 0x15747318b290d92 0x1cc0568d8100b6) (w 0x54c68540d181a2 0x16c05680d108c6 0x1ce0398d810aba 0x277459481b31011))) (q (q (w 0x16c2ca8e630b32 0x1c044058972815b 0x2443a086db12de 0x54e3648d0a81a3) (w 0x22ba039c07312a5 0x12da04ec501013a 0x204405d41d38aba 0x12fc36d846d0dfe)) (q (w 0x1a1c28080ad0e3a 0x185c594800503a6 0x165473185990c42 0x157402d86650cce) (w 0x2ea056c48b00e6 0x24c131888517be 0x16c2328ec300c6 0x23e44d8892e83a7)))) (q (q (q (w 0x99600281e58122 0x7b40dc81d30c2e 0x1cc75d868716ca 0x1574056846302a6) (w 0x29320dcc48b00b6 0x1cc76181b90e0a 0x16c05684650aba 0x1c140ee83688373)) (q (w 0x277435186a90b2e 0x6e42998b2909e6 0x54c245809300e6 0x16c2ae80ad08c6) (w 0x226c0408d4c8373 0x1b3c0eb80a90cea 0x169c231855d1652 0x102c02385130d46))) (q (q (w 0x365c76140a980b6 0x1a1c0dc85130152 0x118c0a9846500e6 0x2a602d855d015a) (w 0x1b4478d8689125d 0x1c1419a8597000a 0x7b40d786610176 0x6dc2d086a30d52)) (q (w 0x4fc27487491142 0x118c0a980a90d0a 0x199c2ae8093015a 0x1cc245805b0cd6) (w 0x247c345894c8153 0x6e6345891e815b 0x1a8c0e9c7050159 0x776792893283af))))) (q (q (q (q (w 0x2b2c49787b311f1 0xd7c14a8b9d1096 0x1c1419a81d7014a 0x168435186a90176) (w 0x7920ebc0a900e6 0x1d74002805b0a26 0x13ac34283130d3e 0x75c09f8749035e)) (q (w 0x2a4056805b00e6 0x77407689b883cb 0x23ca180c92311fa 0x1994180868b1832) (w 0x1a2c48d43018cd6 0xcd418083099266 0x7b40f282930e6a 0x1cc0eb85130e92))) (q (q (w 0x16c364805b0152 0x1a2c028894c83af 0xc4e02281e883cb 0x2a402881e5123d) (w 0x1e9c08c41e580e6 0x33d402286ff0ef2 0x2943368a8919ee 0x16c13c805103ca)) (q (w 0x7960eb80a900e6 0x144a880ef1389 0x12ec21a85bd0aca 0x27c428384e108da) (w 0x1e843da881901ea 0x2534425884910da 0xa543328667173a 0xc5a18acf190176)))) (q (q (q (w 0x117c27b8bc31b5a 0x1a1c5e38ef5089a 0x212c2dc85bb1006 0xc545ce894d0502) (w 0x75c05480910916 0xd7439a80a503ca 0x2ec02d80450eaa 0xdae0398a890dfe)) (q (w 0x27144f8819501dd 0x2f1c4a8842f01ea 0x200c3d087b51032 0x16e442588490d0e) (w 0x2e744a686270c86 0x2a40488667062a 0x3c6405d829503ae 0x2940f28a890dfe))) (q (q (w 0xdac0418cf10972 0x1cc1ae80450e6a 0x1a7c52c86d681df 0xc5602d84fd0a02) (w 0x11a4621869f09fd 0x1e418a85311652 0x1a0c2b485670b5e 0x291c32c431580b6)) (q (w 0x14292809106bb 0xd721b5c05b0eba 0x1bfc36780bb005a 0x3bc18a809106d6) (w 0x149403981d70152 0x2762016c05b0a62 0x1bfc00280bb15d2 0xc0c18386a5003a)))))))) (q (q (q (q (q (q (w 0x244016850101aa 0x29414a873500b6 0x79416f86750872 0x3bc18a8687178e) (w 0xb60eb80730152 0x16c016835f14f5 0x169c056402d80e6 0x1cc054802d00b6)) (q (w 0x9ec548836881df 0x2ca44d2830104fe 0x16c36b86d90a62 0x2a420ebc3350612) (w 0x16c594830104fa 0xa7c11f427b8612 0x8fc0f68300847f 0x39ac13d86db0506))) (q (q (w 0xcd41848369113a 0x74c352804503ae 0x2444345890683af 0x21f43378962847f) (w 0x21a4337892684f7 0xa2c15b827b0d16 0x1fac41380f50cba 0x1a2c479427b8122)) (q (w 0xa0e18481dd155a 0x75c65c82751dd2 0x2a40f2802d01de 0xb6039809100b6) (w 0x1ce041807f1d3d 0x992054c6430c29 0xd1c1af80ef8eba 0xb402d869d06b2)))) (q (q (q (w 0x9d6048865883cb 0x217c3058b290615 0x21344bd82750c4e 0x122c3338265170a) (w 0x16c1b6812b014a 0x288c09f4265808e 0x99405d429f8cda 0xdb437f812b053e)) (q (w 0x16c2ee85af008e 0x794353802d0bc2 0x7bc513813e8257 0x24c2f441e581a6) (w 0x4ac245802d03df 0x2a62b280a884cb 0x3b449c8cf503dd 0x240c245802d01c2))) (q (q (w 0x1e427e41ef8256 0x16c07e8b35027e 0x99467b8cf5030a 0xb6c1a18d8280f3) (w 0x14c45948bc304ca 0x25ba03cc05b00f2 0xa444b9866f1d92 0x19ac332833b0fb6)) (q (w 0x254c59482671112 0x4c407a87e50f36 0x2ab43ee87b50a3e 0x3f6292805b0cce) (w 0x3f448b803504d5 0x24e44a3890312a6 0x3f424f895281fb 0x1e60f7812b00f2))))) (q (q (q (q (w 0x187458a86511aa9 0x25bc46b898d0756 0x212c19289d70796 0xcec3f2886d0f36) (w 0x3644b98917155a 0x19ac57f895313f2 0xb74481848b0126 0x3f6095893900f2)) (q (w 0x95c1d8813f15c9 0x1f743da851f025a 0x14942988b29155a 0x16c333893901fa) (w 0xed416e812b1206 0x3ab408540fd80f2 0x2d4c455410b87ea 0x27c444c83cb0aca))) (q (q (w 0x16c40858973023a 0x1e416e83b501fa 0x4ac016805b0cce 0x7442f4407983de) (w 0x24c03c805b0d0a 0x3f6016812b0916 0x17a4085c35b1a1d 0x7462988b291786)) (q (w 0x1e406980fd198a 0x122c02d812b0126 0x34c0e84079805a 0x3f6245809300b6) (w 0x16c03c851312a5 0xefc06c86dc8257 0x3f42f4812b01b3 0x144c016848b0126)))) (q (q (q (w 0x1e207ec07900b6 0x16a095c0fd0a32 0x1e414f869b01de 0xb42ee85e101fa) (w 0x2ca2077c05b0256 0x746208877704fa 0x4ac34d80ef1976 0xb402d807901fa)) (q (w 0xf3c0b6872a80f3 0xa5413d813101e6 0xc0465c866b0cca 0x1f943cd872d0612) (w 0x1c1443c828310da 0x105443940ef80b6 0xebc06e81770072 0x8fc35080ef16f2))) (q (q (w 0x32e4002870510f2 0x2e6c17a403980b6 0x5dc28a83cb0176 0x1c1443c8cb9047e) (w 0x3bc11f40fd80b6 0x3be02d8cb9000a 0x2cec27f808f0145 0x23e342805b14b2)) (q (w 0x16c36c84850dad 0x3f4176808e8147 0x1c1443c8cb90056 0x117c4d2408f80b6) (w 0x33ac3e285010db6 0x23c35080391a16 0x21e42f086830d0a 0x32e438280a31676)))))) (q (q (q (q (w 0xb42ee807900b6 0x3844f880ba811f 0xcbc1e583eb01fb 0x1a8401c85b10656) (w 0x177403c805b0bc2 0x37ea01cc08f005a 0x1e6c1e580bb0c76 0x374064851512f6)) (q (w 0xa0c07787e10fca 0x21e465c823f0cd6 0xc2438280a300b6 0xe44f9802b066a) (w 0xb42ee85e1011e 0x1a2c4b1403980f2 0x6e45f9408f924e 0x1e4016859f0072))) (q (q (w 0x251c0df89388073 0x2ca42768e651a16 0x22f43a085250a66 0xb9c232846312e6) (w 0x16c33386170076 0x36042ef855d0916 0x32601c802d00f2 0x31040b581450cdd)) (q (w 0x21343da897b0a3e 0x226414c86e31092 0x222404886650cce 0x130c4a940dd92de) (w 0x245c06e897301df 0x99c29989dd0192 0x149402d85df1652 0xe403c8d81005a)))) (w 0x1bb 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1677910021),(1,224855362748446),(2,16712024175),(3,1153050712592777384),(4,1805979736741134340),(5,10403119255),(6,1153061708111863998),(7,1062978720179380399),(8,136903023509662),(9,69827176546326),(10,13825851550),(11,102265521406107),(12,107214867234971),(14,129207381754012),(15,130305014243502),(16,5608332646754361425925),(17,8523825231),(18,30528181147628708391256082),(19,572020931263504469),(20,619041354937053067384743846050),(21,136903694753975),(22,1126027465694552139),(23,855784546461073431),(24,1040457421292904614),(25,1787965339641208836),(26,1148544911525978281),(27,1720563082667171895),(28,1126036811543388235),(29,75566534727064345405456552),(30,873798943896756375),(31,15385116046008651669554),(32,9445602261634590769312),(34,1245321),(35,1376393),(36,74956278805445373977673746),(37,9187537021625932636329),(38,9408961004756541432034),(39,1153058409375342775),(40,136904768495799),(42,1842014031989407748),(43,8744797139563191902377),(44,1126025815152615587),(45,1736821),(46,7121298996997744017558),(47,11363649243757330849812),(48,1040437629345521833),(52,13691617436),(53,1148554809949618407),(54,619041959399953867500881748130),(55,8670884048183659585691),(56,9187537021628751446184),(57,1044962122311155887),(58,8449563650047194980504),(59,93696437024585678647124006),(60,1126026912583295051),(61,9408893445263230247093),(62,7859231815839272812713),(66,7084369478402897051733),(67,2877899259225504448536),(68,74962034928263685053775927),(69,136351925583923),(70,9445881521099062812865),(71,1053967669210816618),(72,7852597323),(73,1126025814481477749),(75,9371756729744275439675),(76,136355147186275),(77,70126220825224439517225110),(78,9150575969590041936029),(79,9408708776785840849049),(80,106663500800149),(81,1153058959399592053),(82,16711639221),(83,77380661420842424192164023),(84,9224430509774694072490),(85,116011497177239),(86,125357211943029),(87,116011497177243),(88,8670992119180412764308),(93,17047691390),(95,16040845467),(96,186922681409565),(97,2892123),(98,873797844385079445),(99,66498890031626629506416793),(100,1126029114961993803),(101,959373384130732181),(102,13020618931),(104,41543405472903362676582033568783884343),(107,1148520721666203814),(108,9224412489327930941609),(109,954879131560116373),(110,1126026915267649611),(111,954862087519273109),(113,8744752085973725249653),(116,93696436745360302324047897),(119,140204377473141),(122,23220150301),(123,5071186778737607276167415532298391),(125,1153061709118554271),(126,139654688071742),(127,1126024163871621271),(128,122607761555607),(129,1121513417351692441),(131,8523784295),(132,3137621),(133,6936791018366443921556),(134,6789226075724600074392),(135,69825901404198),(136,8707921670211926048931),(137,927847638929727662),(139,77378373727311667966312600),(140,616566079210716134616211988616),(142,1144050652982132758),(144,9187509979137246142617),(151,22972025808632253532823556),(154,3252519),(156,873801142919995547),(157,873801142920011931),(158,10470252695),(159,14295916706),(160,131407411994782),(163,11363716797751741530117),(164,65289078637663483025604744),(165,2883613),(166,77380476894854891806818492),(167,1720444884563247163),(168,7464694292635542082515953948966959),(169,75566424055620297683386551),(174,6789217068525009748120),(178,77380661420835825511833774),(184,69219342024604524800704674),(185,1121526065091354820),(186,15975159608603635302422),(187,1121502422839550120),(191,22952861823),(200,23622557721),(201,1297054836638056472),(202,195728371417093),(205,88521290514584),(206,105563922088092),(207,105563922088088),(209,459394102711345189),(210,75565464631252238319632554),(211,843861),(214,1031441424804290713),(222,103915862737067),(225,12986859133954179670020),(226,59152998826988956211924557400631296004),(228,1126029113553281187),(229,36876517624813079113383977),(232,633900867165386634001756102808),(233,1157562008734171253),(234,995412629798690979),(235,41543425762743932401258814695013548149),(237,77078245430942384246014138),(238,1540356429101334628),(241,810742502202319010),(242,8449581680388824539289),(243,1026919682362613922),(244,616563963442741677045356707976),(245,1026919682631073957),(249,108203214782563847118331939),(253,6287802016356599351717242599784452),(255,20273120547288536370527401496795299881),(256,10847144907794660253730),(259,1121499123834806441),(260,1116994974384119833),(265,819750800968704162),(266,1035923583082487970),(267,13135108717756554240052),(271,140753260814524),(272,77078208532951738590175413),(273,1148554808472903833),(274,129207985914034),(275,345768427872632782156547433894475294195882),(277,633895727164397243246023319712),(278,140753260421243),(280,1657453321168732266),(282,1067478467288015010),(284,572013784303386662),(285,571996610686721521227194974366),(286,619041353202865443284259807396),(287,1026919682362220584),(288,4706083587042561680726951894204552),(289,1144028117692047542),(296,1153058959399592117),(297,124825944829288244966809653),(298,71939757092565227463319718),(299,9224218816400669827226),(302,71032915225967506482290846),(305,619041354937035039793302831266),(309,1144050657277690008),(312,1076430138118160476),(314,202317992149067),(316,1121523864859762841),(320,591805464076872770557117251720),(321,12618599867200012746869),(326,945878073062343740591448621096),(327,107900688152732862616363049),(328,93696104703966975552249878),(329,136904768495800),(330,16711630906),(331,1153057858344460394),(333,5050894465311409908333308384977032),(334,77378373745326615359168672),(335,5071218964876360482773497072124056),(339,69826371190832),(342,140201558548671),(344,1153058957788938396),(348,1369121227842879528),(349,591805464076872770557117186184),(350,1058449279075770522),(351,75264118597542821405933727),(352,97318457409704),(353,105564995961004),(354,105564995961000),(358,881444743842984925566052040722),(359,93091568137788305277485075),(361,2576168112700718207387145928687654),(362,12765628834748633014276),(368,1058467422762852515),(371,1148547663124029642),(373,13020651699),(375,819747501359177781),(377,11363464596172608667668),(379,93091014622876103306788884),(382,1148524020402397338),(383,4746653354080422692300119574216754),(386,1040487),(388,1026920782679154742),(390,125908377141429),(393,616563963442741677045356707992),(402,11437260579666835947545),(415,51846139104989868751728572549904400404),(430,7382827100),(435,7870456370960617209841468179709956),(438,136903694753973),(442,66498779238544706291056793),(443,3023177),(444,1153058409308528856),(445,75566571647587285265301674),(448,1126029113553248419),(457,855787295844155546),(460,1747438439814627332),(465,22952468598),(467,102816485294244),(470,112163139592379),(473,77380661420827578235044022),(477,7600927854263769931926),(478,1148554810150625467),(484,9408879935013969739963),(489,1720444884563222575),(493,9187518997331550052505),(497,869299194237960362),(502,77380476890350192735043781),(509,140203236221103),(510,65592047962335586729246868),(511,1040456322788008085),(512,1144019871287689398),(513,23624130592),(515,105014300475547),(516,581901944684940443942466732190),(517,1121522215592206489),(518,9187509971989413404777),(520,1121502422235480216),(523,1769956437951479812),(528,77078245241765909853642908),(530,23576488659887274802208772),(534,1783467236833591300),(536,812186592599971418775889182724),(537,229256362426442),(558,3137639),(560,213860246470686),(563,5050894465311410061471088811344040),(565,125358554316997),(568,22952271951),(571,13208440771110232670287),(573,13826056386),(574,15436669122),(575,140753260683457),(576,217708537167902),(577,215509513912350),(579,616566079210716145611932360873),(582,77380661420842974015078583),(586,1630372891277959242),(594,1787965338231652356),(598,75566645434563580237725866),(607,1031441426213814467),(608,140753260814549),(609,140203571814517),(610,1040445327000658083),(617,113262516822174),(618,1712332),(620,1058448729051619482),(621,767592343199653063989620260905),(624,188421),(627,1039901975159874287974450872324),(634,9187518997331482943641),(642,75566645434563581378683050),(644,1769970185537732612),(646,31132459499919444575141892),(647,124825649640845720762671108),(648,1751955787028250628),(650,140204444229819),(662,23623016525),(663,549502933126373426),(667,2080991),(669,1121523316177100871),(672,16846356585),(673,636376444421967965014077939862),(675,69826907963454),(684,7342534366232986308240097849524228),(697,1153061708312854715),(698,1121517817478733993),(700,113262651236535),(701,1148554809747972277),(702,9187302805307043135638),(703,1153061709118292126),(705,136903493427353),(706,1058470171340456123),(707,15906660549),(708,8523669526),(709,860257356004376668),(711,1053967669210669108),(718,1040456323458916500),(720,140204444549336),(721,1071985916682657955),(722,886434588447041327545935740966),(724,8523669605),(725,1071985919098577069),(726,22971398560786952654913540),(728,75566460949101296263512231),(735,71032509442646526804844697),(741,4665518746374389783232246098599986),(742,140753260740789),(745,8671001156070239936699),(748,8560329707621316886567),(758,584378731089035624426677690551),(762,77078245219249010892988589),(763,125908377297077),(764,202868419117163),(765,28253872198),(775,1071986469458493610),(776,64382458077957500022702242),(780,846777347407585433),(781,13134563722822712467501),(789,9445881520549038555329),(790,1029997245403262794882924036100),(793,4353913542084477206569),(796,6936791016167085154457),(798,3813548622129365934241138818695253),(802,131407344877791),(804,140203773485214),(806,9445881521098727342267),(807,139654017663206),(809,1153058958929993915),(810,76775423666717570974990502),(813,210565000421417),(816,9224430510325926101160),(822,5071218964876360482788340613423272),(823,32341532893492160984481796),(825,4501501008774993559626),(826,70126220951332925597876386),(827,210564664754202),(828,15938536383718563266610),(836,314473646274547786197221392422),(853,4501537042519747739698),(854,8707921675711229157559),(859,35667591805197351433756722),(868,1044962121438879927),(870,1148549312122437783),(874,8634112159972005314598),(884,210015244632126),(885,628949106528620769134520156362),(890,810742502202335397),(894,4665429632827293254032049964539960),(900,3501383071744371886189833775923639871424577540),(901,468429893161099284),(902,70126147164355531113824423),(903,3383679),(904,22971214034791723016847364),(905,633883637574128175132114747544),(906,1126024165751013559),(907,1116993324109840424),(908,8707903660214080536745),(909,128654940889140),(911,1031441425743913113),(912,9224435015573143109795),(913,36876517638326080307519538),(914,69518843010063815517454391),(915,22972025741072761161400324),(916,30575956024762526722328565548457975909),(918,819754098428944425),(919,15643388478539210440754),(920,9445858991555047235777),(921,107900909315479171452280868),(922,136904768495797),(923,15237560108917600305202),(924,1126026914664079523),(925,15532708014096953131058),(926,69823066997088299727077529),(927,1035953272848670804),(928,129207985995964),(929,9150648035979233132708),(930,22952198211),(931,856730073757130737513176973404),(932,127558852698278),(933,1153058409576964308),(934,25704579284),(935,1612349146718330978),(936,93696104703966975753502742),(937,1126026914664194211),(939,127246305158131692062810153),(940,140753260740795),(941,3514711),(942,140753260683445),(943,1035953265466638421),(946,3514715),(947,3186983),(949,186924762046469),(950,9445854468160719593477),(951,1067479020063858837),(952,3449129),(953,12655015938598263078962),(954,3219773),(956,1144028117692047546),(957,1121496924677259414),(958,9224444022774008684714),(960,76775977060022135364206710),(963,827477),(964,3449141),(965,9445764411014533054645),(966,1031441425811021977),(967,3547445),(968,3800484176835083935785),(970,8634112179766905995364),(971,108504892618946119511457833),(972,571989592027619350),(973,3547447),(974,3252537),(975,4685738737340367708182),(976,3416379),(978,3383643),(980,633902376256414133104963551392),(981,52175931251064877805775092043758395442),(982,7010605014608973611157),(984,14228807843),(986,3416411),(987,76775939968358010544111732),(990,23576488659887275137712132),(991,3449161),(992,64079857656643871671869592),(993,15436611703),(994,77379997207439834099417240),(995,75566313352632909486923959),(996,25636626542),(997,9224435015574619807914),(998,15385134061507276718130),(1000,1126036811879776449),(1001,3449173),(1002,9187518993483997454499),(1003,1062978718837366954),(1007,8188035146),(1009,15302557888),(1011,106115422937242),(1012,569514684872257055256409866393),(1014,8523702357),(1015,202317119201321),(1016,75566645439072129009705165),(1020,1116992775226982457),(1021,103669742742809814099181590),(1022,8154420250116736983189),(1024,22952861814),(1025,3449189),(1026,23622574105),(1027,1044962122311393471),(1029,572015983527944247),(1031,954869236425367636),(1032,572024230805094470),(1035,3383659),(1036,3416427),(1037,5152346103530692482647689955491874),(1038,3481963),(1039,129359564235799594768228405),(1040,16644489335),(1041,3023211),(1044,3023201),(1045,77380661420842974015127738),(1047,1071985919434211494),(1048,17249017982),(1049,8523726952),(1050,869298094457921684),(1051,1022613434336880257576339406946),(1052,15436529783),(1053,140752858087611),(1054,619040749404038425371928182938),(1055,864791196094103609),(1056,581901641235950890175106957470),(1058,3137628),(1059,4353913543736966160434),(1064,125908914184373),(1065,102266259726501),(1066,4746653350453054937645873344430104),(1067,98967523492005),(1068,9187537022178641617064),(1069,50583239565337),(1070,382838957366747161),(1072,1144040761403809846),(1073,1121523315103834265),(1075,1040457420957458601),(1077,1126026914664243363),(1078,3449175),(1079,1720444884563615806),(1080,8707894651364685930660),(1083,15436611676),(1084,1153058408100274329),(1085,13134604255219358687267),(1087,9224367436838580076701),(1088,9445602264933326872727),(1089,22951682079),(1091,106115154485412),(1093,631424986717871990275734724767),(1094,589330490434385281800417427618),(1095,130307900022971),(1096,77380661164109204261511321),(1097,68915560935102388437794964),(1098,77077728922107220866924730),(1099,9408960999806121476265),(1100,15704514671),(1103,16712024187),(1104,1044962121438879913),(1105,7748737198666924129055113772712028),(1106,7527145383217088184475),(1107,105565801291950),(1108,74956278805450322585337879),(1109,75566534713559592830648482),(1112,12886278249),(1113,633900866132170794845697695922),(1114,16644546747),(1115,8449568167940473520276),(1116,8671014675664678117493),(1117,68915708522567426532245652),(1119,1071984270166769859),(1121,129757137567931),(1122,869295345141883030),(1124,1148547113099509926),(1125,864790095777169465),(1126,855785096552456355),(1127,1062978718233223331),(1129,1121523314969731241),(1131,104466155479210),(1132,1153058408100077721),(1133,11585127268431583174682),(1135,1531274456545533971),(1137,25636626494),(1139,1148524020402372778),(1143,24025849959),(1210,136354878750825),(1211,8560320698773868552361),(1212,1121495824360300692),(1213,3481969),(1214,1040457421293019305),(1215,75566534713565092133683362),(1218,2801767),(1219,115457101795695841518247991),(1220,25703735366),(1221,70126220964859117508559014),(1223,15906726044),(1224,495453140528414790),(1225,3383607),(1226,1130506872912519316),(1228,1612347497383387177),(1231,1058456975657246874),(1232,1396149973036736537),(1233,340320919218619889317385456994921993273506),(1234,13691789501),(1235,71636972352453842398707867),(1236,1126029114962755762),(1238,93695551328666912121307177),(1239,186923755470933),(1241,3481957),(1242,3481959),(1243,140202900865202),(1245,1126025815018324131),(1246,140754267250891),(1247,70126220964840976305021097),(1248,13355992209000575574090),(1250,13355992209000575574058),(1251,77380661353286777963987112),(1252,70727768735069863544283186),(1255,13134604255219493412900),(1257,75566645439072129009541283),(1259,25636626539),(1262,15906676892),(1263,1720480622986649659),(1265,3383639),(1267,8523702376),(1269,3416405),(1270,13826089157),(1272,8523333654),(1273,136903694753976),(1274,1153058409308037273),(1276,140202498072757),(1277,1121500773102297238),(1279,972894631594533012),(1280,869297544769233046),(1281,122609707712663),(1283,1720444884832141391),(1284,1126029113754673330),(1286,1603338098971156521),(1287,572015983326568489),(1288,1071985919501590726),(1289,3416421),(1290,210015244607591),(1291,636371306339849827826594889924),(1293,3416373),(1294,1121523315305275561),(1296,572020931531956274),(1297,9187518980838741270680),(1300,9445881521098727342287),(1301,27808430049859721188638745),(1304,8781695141208057634985),(1305,5071218966085360156933259036893352),(1306,77378373745326615895974041),(1307,7010586999661312336025),(1308,210015244697710),(1309,71939794188723605458084010),(1310,140753260478620),(1311,27918188648),(1312,3481929),(1313,122608902586519),(1314,869295895300423828),(1316,140202632290487),(1317,126459139391593),(1318,1153058958325850269),(1320,9372022455321329320094),(1321,15302197353),(1326,35969380511212844699951129),(1328,1044962122311229637),(1333,1603340297994412073),(1334,131405465313438),(1335,22952271894),(1337,75263639117312591165358229),(1338,1071983720276500646),(1339,876647),(1340,70126220825230486764150952),(1342,9445854488505645203624),(1343,22952271942),(1344,64328813052007),(1346,8375691108658105884822),(1347,75566497806546353012359327),(1349,4280126565790041694233),(1350,8523825255),(1351,1076488969238724799),(1353,1121499673590669476),(1354,102816485245076),(1355,69218530291297490912559260),(1356,4686022498755334078538),(1358,1126024165750923445),(1359,1153058409308528793),(1360,210015244697707),(1361,9445881521098995540143),(1364,1153061708111470767),(1365,35667591805199002915881010),(1366,22951682073),(1369,69826908086376),(1370,93091014622876103306715156),(1371,56631627579477),(1372,57181517660198),(1373,128658297356387),(1374,9445881521098995851486),(1375,302093036734689103409752481833),(1376,1603345245931348036),(1377,68915560935099089902870676),(1378,25636626535),(1379,3449191),(1381,3449143),(1382,3137847),(1383,8377214591767582301127597789503528),(1384,108202919607636519910039593),(1386,102266796671027),(1387,28253675588),(1388,619042261631404247767808622746),(1389,190225914478684),(1393,619041354937035044741709250732),(1395,3137905),(1396,25703596136),(1397,572024230805094504),(1399,314473646569938915446151954482),(1402,3514721),(1403,572022031043592240),(1404,140753260683451),(1405,1058471820607840434),(1407,129757137559733),(1408,1616862093402620014),(1409,28522168424),(1411,9224412494276874133685),(1412,36876591393773878413795378),(1413,38387748699820661211217982),(1414,1148554808674230456),(1415,130307497631957),(1417,140204444598494),(1418,125355802558629),(1420,93091568025199964062130212),(1421,9445881500755211755673),(1422,4501537042519411966002),(1423,107900909315477521983488036),(1424,180326819504153),(1425,9445858992652679553193),(1426,77379997207428838781845688),(1427,69826908086313),(1428,14832804012),(1429,6913040469),(1431,140753260740801),(1432,7382818914),(1433,9482495752530923241638),(1434,107212988154007),(1435,572017632795385911),(1436,1720444884831625247),(1437,130307833233565),(1438,1040435979809480854),(1439,15436079223),(1441,17047142519),(1442,5071186779644191059502484417773730),(1443,932356736383549611),(1444,9261310487121687404713),(1445,1612358492500041766),(1446,1071985919300100266),(1447,9187518984687434784937),(1448,14093884496544902135855),(1449,1058450378654703779),(1450,9224218816401005469850),(1451,66799940656189649328455816),(1452,619027450555939877247706792103),(1453,9445881521098928734398),(1454,1148547660305096860),(1455,77378373754336014710841497),(1456,93696104703966975552266287),(1457,13614269150628454187070),(1458,1044962122311155878),(1460,1148554809882493118),(1462,1058450378587521197),(1463,9224444020573777477795),(1464,75566018042582198885171357),(1466,1153058408100192409),(1468,136905036931259),(1469,1153058409174016169),(1470,1121522215793655977),(1471,210015244214327),(1473,108203546796935026034794537),(1474,14094177265709348806778),(1475,864791192536604731),(1476,1873567272162738286),(1477,864791195288797241),(1482,7859182271295569412253),(1484,93696104730990772742447142),(1485,8523702313),(1487,14499618266382263214146),(1489,2883669),(1491,115460902140264384138526838),(1492,186923755413581),(1494,1058471820607897787),(1497,77380476845302100222591171),(1498,115759148765143262889959477),(1499,572020930927616055),(1500,1058471820675113130),(1501,1153058408033091736),(1502,1071985919098437788),(1505,13691756725),(1506,11437553315291949621270),(1507,13020602547),(1508,13355969691002438377517),(1509,60480321028199),(1510,36876591411788274305744937),(1513,4501528025421935206425),(1515,1153058959399747787),(1516,572024230805094492),(1517,7919542342),(1518,302093036513287634981631705113),(1520,140753260839141),(1522,572024230805037148),(1524,70126147164355531113824418),(1526,2883661),(1527,9224290869046234284187),(1530,69520023853916902279889046),(1531,12987804915163755413528),(1533,1720444883825025079),(1534,9408708773487305867414),(1536,9408884439713913954479),(1537,1477237856945905689),(1538,9445858986606707908795),(1539,9445737374571684036767),(1540,756688303973269527),(1541,93091568020694714965925929),(1542,1126024165952209058),(1545,5050909321196418182810300444950690),(1546,140204444598462),(1547,126456723136623),(1550,1126029113687449763),(1551,129208187396260),(1553,9445858912379068653593),(1556,9261310487122291384489),(1557,36876517638324430972928050),(1559,1663175),(1561,188024407367699),(1562,1058473471150555322),(1566,180326886924296),(1568,1657394488840413225),(1570,129207985799332),(1572,633900866611943783242046849204),(1574,8117526774614708166811),(1575,98966449619093),(1576,23690395670),(1580,103915728519336),(1581,93091568025198314593132563),(1584,1121500773102297254),(1585,302093037177424473629817077810),(1586,1126036811879555253),(1587,15906611389),(1588,8523265061247782371497),(1589,8707908163813707784361),(1591,619040748813742612264443461786),(1595,71032841529079698275426491),(1599,122608432717980),(1600,1148554809680863401),(1602,28790153241),(1609,140203236270255),(1610,16040845470),(1611,9445881521098190209182),(1615,13691756731),(1619,8707894644217726066852),(1624,3137883),(1625,1121523315305259177),(1628,136904969986241),(1631,8744806155560083431613),(1634,8117540287063797440665),(1635,65288783480752204265234568),(1636,1720501510016548926),(1638,8523224525002509721750),(1641,31133566367625808347283497),(1642,125359560949957),(1644,1153058409308528824),(1645,9445881521098123124919),(1646,93091568025198314727579668),(1647,9445881521099196866719),(1648,574473093789347045242760929416),(1649,124258908332210),(1650,4624948992938567546805386831249571),(1653,878300893853974677),(1654,13208440770560342220841),(1655,97318457376933),(1656,70124781916130796891324552),(1658,1040432131384615062),(1660,1076489519061254295),(1662,9224241334949502181530),(1663,8523265057399156056214),(1665,8117526774614708134039),(1666,130307497402557),(1667,9445858995953630675137),(1668,9445881521098593108161),(1669,9224389967482644349111),(1670,860287595661549730),(1673,71939609694265668242096290),(1674,8449478083853298245780),(1679,1144050660633444539),(1681,17047535735),(1685,7859182273494592667801),(1686,16644882551),(1689,1053968770869780564),(1692,128658296963124),(1694,9224435015574619676847),(1695,1148531167496462499),(1697,17047683191),(1700,106115154485396),(1702,13826056389),(1705,196828286730432),(1709,8781650092016168157382),(1712,8781704146756165746787),(1714,8781690619463602692265),(1722,8707921672961711890605),(1725,128658296529007),(1727,564564737845581523619895107668),(1728,136354744139893),(1730,139654017630367),(1731,9224435015574619766959),(1732,106663500767381),(1734,188031925125204),(1735,11364005061113443401733),(1737,1540357526599286839),(1741,14094348405790032740470),(1744,1720503715952058490),(1748,8523251547150365376687),(1751,1058450378587398298),(1752,36876591411788274439987241),(1753,1040455773703495846),(1754,14094366441079263150198),(1755,70728875746904060178432053),(1757,1153058409173819545),(1758,77380661420818231379460264),(1762,1153061707239137467),(1763,136354878374007),(1764,1144019870682701883),(1768,927846539149631651),(1770,1612349146718330947),(1772,873798943896707223),(1773,3137899),(1777,1126029663980322997),(1779,71032730672951778725888163),(1780,77378373754329416634458265),(1782,188031925256292),(1785,7969853728537095381128),(1786,131407344877727),(1788,9224426004526671560861),(1792,1148554258247327935),(1795,5152351080682461322716897906999454),(1796,128658297225300),(1800,302093037177397447083378114610),(1801,188029374496823),(1807,75566571647587285131018405),(1812,1067481769849741484),(1816,824257148703932567),(1817,13208733547971327385703),(1820,115461086585174478713471094),(1821,616563659809334222686961025174),(1822,9187320822454331687062),(1823,855786745887121574),(1824,9187509997278986649769),(1829,130307430449349),(1830,7969952822024763351198),(1831,1026924630970269861),(1832,8707908163813707718825),(1835,1053967670016065621),(1836,1153058409173934249),(1837,15436415081),(1840,75264118804708954893262984),(1844,105563317264407),(1847,13355992209000575590442),(1848,1044962122311262374),(1849,1044962122311262411),(1851,1053967671358914670),(1853,76775423666717570975252678),(1855,136903963189435),(1856,136904701386921),(1857,1121523313761829051),(1859,1144045712696787135),(1862,93700163555185471024562238),(1865,125359158362309),(1866,63777849122836),(1870,75264192600716638376313001),(1873,23958765672),(1874,15705358528),(1877,1126025815018365091),(1879,574474000778877679640929181832),(1880,1126026914529992867),(1881,1126026914530025635),(1883,24696963173),(1884,202325441904750),(1887,16644866153),(1888,7859159753297432445081),(1892,140203504869569),(1893,36876185556371766163947561),(1894,1121525515335098537),(1896,1477306034988687430),(1897,136354744401989),(1899,1071983720276615337),(1901,819750801170038951),(1902,1153058409308135593),(1903,9445881521098123075767),(1906,9445800424966601416864),(1908,23019241576),(1911,70126220802706440843501704),(1914,909835989534924979),(1916,14966964375),(1920,1153058409308160169),(1922,125358553464925),(1926,1130531065322315939),(1928,6912548889),(1930,69826908110952),(1932,1144019870952112191),(1934,5152351081587569096297995543396522)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2176899 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cf2095c03912a5 0xfac66d809f1406 0xcba0a2c6850e02 0xad4070881b0696) (w 0x25cc44c82a70026 0x24433385b1028a 0x124424985df122e 0x1a140d080c912de)) (q (w 0x1e46c0812b00b6 0x22a20a2c039005a 0x22641538013056a 0x130c3808d0682d7) (w 0x51449c816b12e6 0x245c04886670256 0xb403c8d810bbe 0x3244b784910926))) (q (q (w 0x51601c81a101ba 0x36040688d050985 0xf244a380790072 0x157402d8d0b1272) (w 0x34601c80791b02 0x4ac068816b12e5 0x6840a28d0b1272 0x24402d86670036)) (q (w 0x36042ef89170aba 0x1244249802d00f2 0x37401c80c912de 0x245c3328b2681a3) (w 0x3244b9896f0bbe 0xb403c80391b02 0x27742c6809c8193 0x324077805b027e)))) (q (q (q (w 0x1e46c080dd01a2 0x24a016c039005a 0x19a455c40398916 0x204a03cc1f90122) (w 0x199c371409d990a 0x2d2c4da884d0cca 0x7e401c89650c62 0x24e2064c02d12d6)) (q (w 0xb44b5891700f2 0x6d411a4079953a 0x25cc0648939110e 0x1e448b89f90dba) (w 0x32601c8953077e 0x1994333863115d5 0xb44b580d18122 0xdcc072870881bb))) (q (q (w 0x26b4190824f079e 0x1e8440c879b138a 0x7e44cc880d102a 0xd044738939128e) (w 0x124c2488629066a 0x130c14b87c504ee 0x2ca406e89730e02 0xefc69589030192)) (q (w 0x199c03c868312a6 0x222402d866b0cca 0xe44b2802d12d6 0x75409f4079922e) (w 0x3ac073850c8193 0x43c009899103ee 0x240c4fc89730c62 0x19a433383bf1a56))))) (q (q (q (q (w 0xb44b588890122 0x684342891712ca 0xe403c80c9027e 0x1f1201cc95300b6) (w 0x25ec13a40799636 0x3444b940dd909a 0x1e2068c02d12d6 0x254c1aa89f90e02)) (q (w 0xe6068803900b6 0x34c59486d30215 0x34401c80ee80f3 0x27742998a4c8073) (w 0x1b6a068c05b0986 0x39e02d86d9161e 0x157c30586270e9d 0x25ac048848b0cd2))) (q (q (w 0x185c01c8d81005a 0x25ba01cc0391b02 0xb44b5803911de 0xb44c2896a8073) (w 0xe601c88130eb6 0x2cc2075c70101a1 0x2a3c07d40ef8cd2 0x42e5b486ff0afe)) (q (w 0x1401680ef129d 0x130407580ef8072 0x4ae01c86ff00b6 0x16c65f86d10d45) (w 0x307c45c8852828b 0x5ae2af8d870c26 0x5b64258ac71aa5 0x1c140b581b59b42)))) (q (q (q (w 0x2ec01686670d46 0xe40a2812b0916 0x199c3e881b48373 0x2e9a0dfc1450176) (w 0x269464f816d82da 0x199433381bf0a62 0x4ac02d80bb005a 0x3c641be41bf8072)) (q (w 0x212414a87a10f56 0x6f43718c9f181a 0x1a742328627048e 0x361c01d860b0c26) (w 0x6fc2af84c11972 0x199c0a281b90bc6 0x2ec049866b0cca 0x4ac245803900b6))) (q (q (w 0x199c0b64145873e 0x3414051416d8cca 0x194c260816d0147 0x5b602d80bb0d36) (w 0x6d2051c7050145 0xe405d802d0cce 0x6e430b816a8373 0xb40a2816d0146)) (q (w 0x28e095848b0072 0x247c66382ef0df9 0xa540238715170e 0x1a740ce84bf027e) (w 0x96412d85e30d36 0x14cc5948081099a 0x1bac305861302d6 0x199c2af86170e82)))))) (q (q (q (q (q (w 0x1c1402d80bb0126 0x2ba46d0408181ce 0x28c04080050127 0x122c333812b0176) (w 0x20601c802d0122 0xb404886670125 0x24e01c80bb000a 0x28e382887903a1)) (q (w 0x5d2073c2d51cdd 0x4bc47980f3031e 0x934127868b08c2 0x2f242f88e8d0732) (w 0x20643cd819501ea 0x1f743f28a130f6a 0xc24249848f0506 0x28c1f58295011e))) (q (q (w 0x199c26182230a2a 0x14048805b0cd2 0x12e40408b690796 0xb401c80930216) (w 0x4ae41486588127 0x2662049c09301dd 0x32e405640ef8f2e 0x20402d80390126)) (q (w 0x18c406e86e4828b 0x32e44a786650cce 0x1d7437f802d0176 0x16c01c8093028a) (w 0x7b45808b4a81bb 0x253c4a6863118c2 0xa5437f80bb1b92 0x199433380a50eba)))) (q (q (q (w 0x5141e5805b1972 0xe4040809301ba 0x4fc662402d805a 0x79201cc97900f2) (w 0x432040c51306be 0x3c4447a409385ca 0x15602a87b881bb 0x4360f881f50f79)) (q (w 0xb435e800504e9 0x14371884d12f6 0xb433286670d7a 0xd442f08b48828b) (w 0x104411b811682db 0x45e1a388870e0a 0x2ea0bac363112d 0x51601681450d76))) (q (q (w 0x63e126824b0cdd 0x24435d89e712e5 0x642048c145005a 0x25ba061c0f50186) (w 0xb40a280910d7a 0x2bfc583826a805b 0x185c02d85f710a2 0x189c2928a988123)) (q (w 0x18c13f860d003a 0x166c2ef81e310ae 0x3aac68584630b2a 0xb402d86650cce) (w 0x8240a2c6170aba 0x1af437081050122 0x67630b8d1e8323 0x6440ce85250fbd))))) (q (q (q (q (w 0x646370802d0cce 0x4fc17088b50e81 0x177c1b741b980b6 0x83c36480931666) (w 0xb843a081b904d6 0x2440c88685027e 0x1b8402d81050982 0x38408e40918d7a)) (q (w 0x2d3412e86270316 0x166c01d81b1092e 0x107429b801708ca 0xf0c4d2841f081e) (w 0x157433385df12a6 0x17dc30b86e10982 0x16c09f82e10e82 0x5c4508660802f))) (q (q (w 0x67200bc05b0bee 0x16c09f801705c2 0x2e2200bc6bd0dc2 0x14742d587b50c4e) (w 0x199c0ce85251652 0x1b84016805b0cca 0x2c1c0a2411d8aba 0x2cc3fc82f2828b)) (q (w 0x140449485df0382 0x27b43c685950b36 0x91c30686130992 0x14943a0839f06fa) (w 0x1e243d087b50a3a 0xf445bf884b1092 0x251c30b81451272 0x2444818017023a)))) (q (q (q (w 0x16c33586670d7a 0x3aa00bc55d005a 0x1c1c26040918d76 0x5cc530816a81d7) (w 0x1af42ae80eb0bba 0x5c4b940eb8c2e 0x5e26080eb0e0a 0x3ae0b183c70621)) (q (w 0x245c27180b70049 0xc5c1ab83551206 0x114c22d89cf0382 0x20dc63187ff0f9e) (w 0x167c2a585c90d2e 0x22c49c895d00b6 0x337c60e823a804b 0x15945918641157a))) (q (q (w 0xbf4551802512d6 0x2594292822d106a 0x5640b18143043e 0x11fc35d86db147a) (w 0x132c0ed40258e02 0x341f28e01098e 0x1c0405bc6bb157a 0x1f3c46f82cc823b)) (q (w 0x5161f588370ffe 0x2f7448b83611205 0x24e46e38abf02d7 0xb020c8c96b0a96) (w 0x10a40c88aa90692 0x51416586b9084e 0x257402d89470d72 0x15ca0a2c96b0a96))))))) (q (q (q (q (q (q (w 0x5141f2887f0bfe 0x94494811d12ea 0x187c4b2814302be 0x1b6423f821f147a) (w 0x1c0435d86db0a4a 0x37d460386fa804b 0x245c1478a0c823b 0x24e408e819b06c2)) (q (w 0x189413e8ee50842 0x154c2b885c91676 0x4764b7896b0c52 0x371c16481cb02d5) (w 0x5164b585531272 0x10a40a283491b79 0x188c299815f12ba 0x4744b280d113ba))) (q (q (w 0x1ad429284b50d76 0x4763808b2512de 0x245c2e8809d15a1 0xd041aa89031272) (w 0x154c08e892906ae 0x2c944b7896b0c52 0x3454494409d8e02 0x58c4ae8bdd0112)) (q (w 0x1aec06889dd0a66 0x154c35a85250e02 0x371c49c896f12d6 0x2741f283eb0116) (w 0xd546c08bd28113 0x1f1419a80ef122e 0x240c0448b3b0562 0x25bc4b585530d6a)))) (q (q (q (w 0x22c49c89470796 0x9404e83e507d6 0x1c0435d86db0db2 0x139c17881fa8113) (w 0x1cec4e784750f26 0x24a46c08aab007e 0x2cec4ba82b11636 0x24e41e586b512ca)) (q (w 0x12e41f5808b1b8e 0x143c3ff8089055a 0x14941f289470c52 0x2744b7896b0aa6) (w 0x1aec36d86d9004a 0x39a044c8890e02 0x1cbc39d881d0fd6 0x1494444808901a2))) (q (q (w 0x25ac31485530d6a 0x22c6e3894712de 0x9404e83e507d6 0x1c0435d86db0db2) (w 0x28a470086f88113 0x4c4317866e813b 0x3d416a851f0be2 0x1cbc3b2881d0a3a)) (q (w 0x22244948d81103e 0x38a068c9650d6a 0x8ec5e9868307fe 0x2c6c5b789031272) (w 0x149406880570192 0x208429c84cb0d6a 0x27464a86f707d6 0x22c35d87011926))))) (q (q (q (q (w 0x1bdc1f583e5128e 0x99c13e8c07192a 0x2cec04c86250562 0x25bc36d86d9096a) (w 0x1c04044809d004a 0xd243d440258d76 0x2dba02bc3eb164a 0x14e42658d130f62)) (q (w 0x308c48140c999be 0x1ea459183611252 0x24e406486f3164a 0x14cc0af895d00ae) (w 0x27401289dd0c46 0x1b6436d80891926 0xbaa012c6bb0e02 0x13043a540579dea))) (q (q (w 0x176c7518a6a8113 0x1aec1f58b5a813b 0x2af4403800c8193 0xcc461a8e8681a3) (w 0x25f410582e3099a 0x17742ae8e9d1462 0x310457383d281c7 0x4761eb8b5081cf)) (q (w 0x234c5a48eb10625 0x7a20a2c5e106a2 0x57c158416b9d62 0xd641df80410b9a) (w 0x33920c8c6bd0e0a 0x303430f820f04c2 0x29435f85650d5a 0x18d4241419b85c6)))) (q (q (q (w 0xf7c4408cfc833b 0xef20d8c34d1402 0x1c0c17e8dc5017e 0x28c0c8807a817f) (w 0x1b6203dc6bb18ca 0x3764197414d829a 0x2fbc12b41b9869e 0x14c459486bf193e)) (q (w 0x1d041398b28837f 0x119423189a506f6 0x157c30b8c1f0b2a 0x32e44b541d18d7a) (w 0x3b2465c8973060a 0x2a5458a88d683ab 0x2e5406a807d0826 0x11fc30b898f0c3a))) (q (q (w 0x1ff4522407d85ba 0x96c5b683a70826 0xb7403e8d1f1652 0x1f6764847f1972) (w 0x122206ac3571d81 0x37a20edc65906ee 0x1b0c32641e587de 0x7be3618ede83d3)) (q (w 0x46c24386f10661 0x287475780450a26 0x17841a88c010416 0x7de0ab813c83e3) (w 0x3acc2ae85dd1345 0x1fc1fc8c6e83f3 0x145e541fb8d86 0x87e62c84268413)))))) (q (q (q (q (q (w 0x183a116c2a11db5 0x14ec3e44237893a 0x1fcc436870f14fe 0x21c2a2423b8fee) (w 0x1fdc3f781c2849b 0x175c3f0886d12f6 0x18dc0fa8688849f 0x189c508800483eb)) (q (w 0x7fe2a581fe84af 0x124c247824b0e4d 0x1cdc2f785f105ae 0x1ffc16c80bd102e) (w 0x163c10b88470e16 0x16c2b88869124e 0x24dc53b8934817b 0x1afc1d781b0842f))) (q (q (w 0x17942468c488363 0x234c0b6816a8497 0x96634b8b0882d7 0x97638787a51145) (w 0x9964b0868f17c9 0xa5404b86910175 0x9ae002865884cf 0xd72139c7391a19)) (q (w 0x3040e2427594a6 0x1e3c3e7845b059e 0x19e439b8e111366 0x14bc2a581cd0e5e) (w 0x24320e2c3370592 0x101c1cd4277866e 0x182c00f824484f7 0x1774233401f80da)))) (q (q (q (w 0xd8451a406d8aba 0x9f61648290848b 0x18e213fc5270ebd 0x12cc0ef89dd1786) (w 0xfa0efcc6b12ee 0x325c66d428380b6 0xa46232878c851f 0x24ba14cc2db1351)) (q (w 0x1e1c49842a186ca 0x24d41048936855b 0x33646dd80070b8e 0x24c2104c2a10d4a) (w 0x8ec29e42b790c2 0x1bfc49d82b70a4e 0x24ca104c9310412 0x24ba104c209055a))) (q (q (w 0x1aa211dc20910f2 0xa8610485130542 0x24ba01cc5130071 0x8ec150869d13e6) (w 0x27ca104c2090a26 0x24bc10483630a2e 0x1c1423f82168477 0x24ba10bc92f0476)) (q (w 0x24ea10bc2171d02 0x177449b807b1736 0x242439a870508fe 0x76a11dc92f042e) (w 0x15744c5870d089a 0x1404e89330bba 0x10c382847f126e 0x24242ed820911ea))))) (q (q (q (q (w 0x24bc11d891b042e 0x23d4293885a83b7 0x8ee0ed89310412 0x246c150c51706d9) (w 0x76c49782090476 0x85c06e890883b7 0x3760ed89350412 0x3420edc3b30215)) (q (w 0x29b2068c5650d82 0x184c3068d850992 0x85e1748de68413 0xcca11dc0090ec5) (w 0xaa426c839503ee 0x4f20fbc2e3054a 0x1afc1ca839d0772 0x5740bc83ba827b))) (q (q (w 0xd0416d85790846 0x44e1f0811282bb 0x5424b8b471149 0x1be12f825b00de) (w 0x133c15581890029 0x2ff40c3828e82f3 0x62635d83eb0e02 0x6fa0fdc18303f5)) (q (w 0x1c0468441bf8a66 0x1c0439882a58d76 0x222c64a42a98d76 0x1c041f28dc50dee) (w 0x592155c3af0d7e 0x1aec3808c931452 0x28ec12d8b2882cb 0xab215bc6dd055b)))) (q (q (q (w 0x21c2156caf90d9e 0x186454b42c18ac2 0xb361a282db1786 0x378a167c56d13a5) (w 0x140445b84650b26 0xcbc3e08bf485ab 0x2ec4b942d785b6 0xb7e14a894685b3)) (q (w 0x1682172c5271c11 0x29f2174c5130bca 0xba637f82e906d2 0x1a2c3e680210c59) (w 0x1e5444f871b0592 0xba446c883f129e 0xf2c25c82e51072 0x1be454780dd1576))) (q (q (w 0x20ec3ac8edf03d2 0x29435f86ff1626 0x3ae2172c5251cfe 0x1a4c371884d12f6) (w 0xba600282d90d62 0x171c352835114a5 0x21344bd826a85db 0x1416c86e905df)) (q (w 0x374176883285e3 0x39fc3ac800505d2 0xb62174c2d90a4a 0x1457480050f92) (w 0x12e025819a85e7 0x3c520cdcc171021 0xbcc0258d23182e 0xb9416c85251cfe)))))))) (q (q (q (q (q (q (q (w 0x1afc37f80a685cb 0x36d417682ee814f 0x29c691889f05b2 0x2d546ad883c85db) (w 0x15bc222844915b6 0x1b4c29881bf181a 0x193c17186bf0a4a 0x36d442487b50a6e)) (q (w 0x348c44f82d905da 0x29cc28042ed814e 0x303421f82ef89f6 0xe5217ac01b09ae) (w 0x17c4118427b84f6 0xb8c35f827b048e 0x6c2118c005113e 0x2cfc5ec41b18e0a))) (q (q (w 0x91e00286b10a4e 0x2ec00281090f91 0x1ac43a68da084f7 0xf2c07e42fd8176) (w 0x82c5a78ccd01ae 0x363206bc35105c6 0x1a3c371884b10da 0x2ec4ac86310d62)) (q (w 0x1d6405340fd81ae 0x8e43af43018dfe 0x212c4368ded0a4e 0xcb40f683cb1992) (w 0x8e635883510afa 0x38429385890ebd 0xd441718b7d0472 0x35c18080fd0176)))) (q (q (q (w 0x185c07b43038aea 0xca45b682c319c2 0xb8c08d8cf10406 0x31dc2ca40f78d7e) (w 0xcb411c86170abe 0xd44171851701ee 0x2ec0d880a5040e 0x1d64181869b01fa)) (q (w 0x15d406b830105fa 0xedc4538ce081af 0x180409c839a81ef 0x10f401d40fd8ad6) (w 0xa419780ab088e 0x157c30b869d0bba 0x1640448661044a 0x1afc05280d705c6))) (q (q (w 0x1f5c447839a8077 0x35c2f240598d7e 0x223c30542398076 0x4c0c28627072e) (w 0x1ac435f800b166a 0x18746ad42c381c2 0x33e4194860b0e7a 0x111c16180f91082)) (q (w 0x1afc17180ab0886 0x14940b342c38aca 0x122c223851d015e 0x1941dc84d509a2) (w 0x263c3f88068815f 0x238c42487b5015e 0x16ac0a480db033e 0x16dc1e583f309a6))))) (q (q (q (q (w 0xb0c197832d0b6a 0x1a6c05d85370d62 0x29417186ff0d3a 0x1ec42b281b10d7e) (w 0x17ea057c0d7008e 0x238c417884b08da 0xc9c00a80bb0c86 0xf2c1f983f107ea)) (q (w 0x223c4de860a81b7 0xac20a4c6bf193e 0x4a17ec6bf16e2 0x52431385b5005e) (w 0x3405d86b105fa 0x159428b86a701b6 0x1afc4d480af0eb2 0x522017c23905c6))) (q (q (w 0xb8c19582fd0b6a 0x2d5a06dc7590aca 0xb0c0a482b102be 0x5405d85370c86) (w 0x36c1f983f107ea 0x2bc3ac802f06a6 0x26a42b287b1008e 0x1afc06b82e30472)) (q (w 0x2be4c488e2805f 0x11b412b40db88da 0x21b43878a7f0dc6 0x1a4435887f70fe6) (w 0x8e6293894a8293 0x2ec0d881490a7a 0xe02035c02f00d6 0xfc40fb41498f62)))) (q (q (q (w 0x3634013894e83ef 0x1ba4425886d1bda 0x16c1e583f50176 0x361459a42c38362) (w 0x145c34385a10156 0x38fc09e83530c0a 0x7dc10a82c30666 0xec06b82e30c4e)) (q (w 0x1afc0a4806b005e 0x37b4087894e805f 0x212c199886d03da 0x1ac400986e301c2) (w 0x305405d8d23182e 0x2ea06bc1b105c6 0x35c1fa82c3182e 0xec035802f0362))) (q (q (w 0xee37f81ee805f 0x15cc01d81fb1929 0x21ac13d86ff07ea 0x1ae01786bf05c6) (w 0x1ac05382470175 0xbe0d8894b005e 0x4a035c1f70cad 0x98410440a78d62)) (q (w 0x1b1430b855f181a 0x134206bc02f05c6 0x18840d284d50942 0x329c327847d0da2) (w 0x6c35f883b01ae 0x6dc0d7820f037e 0xb8c0dd8ce30a6e 0x1b5405d40d7805e)))))) (q (q (q (q (q (w 0x1ca44a6410f9496 0x122c30a8627129e 0xca4193812d0a46 0x223c3da8b53057a) (w 0x43c71c82091092 0x80c69180d71496 0x7b410781bb036e 0x1afc05d86b105c6)) (q (w 0x2cec11840d78362 0xb8c0df86bf0dba 0x36d2087cabb005e 0x7ac10b413d9c72) (w 0x1b74087861f0ada 0xb8c0df86bf014a 0x25ec4248819005e 0x15b410b410f909a))) (q (q (w 0x247c53589508293 0x393c0a4894d121a 0x4f4424810f1426 0x29405d86b10d1e) (w 0x72087c0d70362 0x52472781eb00c6 0x6c4087894e8293 0xb9456d8058821f)) (q (w 0x1ed4179838104c2 0x374413c88490b8e 0x14dc1958093027a 0x1ac408783511a46) (w 0xbc17186bf0176 0x294c179405981ae 0x12c75988d3021f 0x16601786bf00b2)))) (q (q (q (w 0x196209ec5dd02a5 0x3684426897b1cb6 0x102c04941a58176 0x140d241af86a2) (w 0x2ee40358b4c834b 0x4f40d781a504c2 0x35c02c85631376 0x1ac401782e30036)) (q (w 0x6d202cc6bf0176 0x15740d880bb0d62 0x4fc57d86bf181a 0x1ae171802f00b2) (w 0x96c142823d0589 0x35e1db86bf0c3e 0x15bc21f82ed09f5 0xb8c606813f027b))) (q (q (w 0x24320d2c6bf005e 0x1e2448f894d156a 0xe7c1e58cc91096 0x362426c801d1c76) (w 0x13f40598c4f0196 0x69450480d71652 0x79c2f282791196 0x29405d86b105c6)) (q (w 0xbc09f81b10d7e 0x169206bc05900d6 0x1df44258627158e 0xf2c1c381ed1992) (w 0x362400e8e3b1c7a 0x6c427e84fb0196 0x81c6068549027e 0x28241a886a90b8e))))) (q (q (q (q (w 0x69601786bf05c6 0x14c43678cd50bd9 0x303405d86b1034a 0x16403586bf05c6) (w 0x35c1a886a71a46 0x303409f813d005e 0x1afc01782e300b2 0xee46fc40d780d6)) (q (w 0x2942b782ed05ea 0x1afc01782e3181a 0x29410380f6827b 0x12bc26840f78362) (w 0x542808627092e 0xf46c480a709b2 0x3dc5fa80e10016 0x14dc09f80bb193e))) (q (q (w 0x1a6c34f8513008a 0x4f4504847d15f2 0x16403586bf05c6 0x1402005c02f01ae) (w 0x7436e80cb0b0e 0x2824606813f0016 0xb8c02c806b027a 0x3322005c02f0d7e)) (q (w 0xe6c1e5812d0cee 0x1b4c594825b16da 0x4f457c800b0a4a 0x2ec358802f05c6) (w 0x2e03580590d7e 0x31a01ec8630289 0x43a02cc13f0a26 0x1ac052803d0096)))) (q (q (q (w 0x2a1a005c02f0016 0x192c64a8ef9167a 0x305401d830115f2 0xfd4361802f0dfe) (w 0xb8c0df404b8016 0x42035c04b005e 0x133c0fd83b70bea 0x305401d8b2915f2)) (q (w 0xb8c025806b0dfe 0x2c1fa86c3005e 0xbe3248a508017 0x2c01783f91b09) (w 0x4fc2c285651972 0x2d54447860e8077 0x183a025c6c50546 0x32c4c7801d070e))) (q (q (w 0x12c00a81850162 0x2c121899f1652 0x4fc2c282eb1972 0x1bfc57c403b8076) (w 0x337201dc03b0097 0x212c059891f0f12 0x3324280883f03a6 0x2ec25480590d62)) (q (w 0x2be40258c9f0da6 0x15945d6800b01ba 0xe6c1cf813f0b0a 0xbac2c2803b0c12) (w 0x4fc05283cb0d8a 0xfdc008403b9972 0x3c4252406b87f2 0x17c17c826f085a))))))) (q (q (q (q (q (q (w 0xc7c48f852905ee 0x2cc41f8e8d1b1e 0x17e0a1816706ea 0x5ec7268513033d) (w 0x31e245851c8163 0x31c30a86271d6d 0xdd40e98e8d00be 0x10bc06e801d0e82)) (q (w 0x1b1450482c70ad6 0x212c565878915f2 0x21344bd88490f6a 0x2c5a186b10dce) (w 0x1d1a02fc04b0176 0x2c402f85250d9e 0x1ac437388490f6a 0x2be402580bb1686))) (q (q (w 0x4fc05283cb0016 0xe2c1c2856b1972 0xee362803b1412 0x17e1308c670221) (w 0x2c601d888f0579 0xc72063c01b0fa9 0x7b448f82c904ee 0x212c56580c70292)) (q (w 0x1ac432b86ed02e6 0x44c69f80bb1686 0x34f43eb84a90c4e 0x2c439088cf059e) (w 0x15b413082bd00be 0x374052803b0392 0xee1e586c50016 0xbc256804b0485)))) (q (q (q (w 0x28242b681810016 0xec1c786c5071a 0x1df4280405f9972 0x14c412182368163) (w 0xbc058804b131e 0x28409c8afb1972 0x604504805f027e 0x2c01d838d071e)) (q (w 0x1a0c5b6402f8d8a 0xee5de802f00d2 0x1b1428085d30ef9 0x17e01785a3027e) (w 0x1b1402f887f0075 0x12ac307403b805e 0x17c01d80b1896a 0x263c64f8a3a8077))) (q (q (w 0xbc362887f0162 0x33ac62787ac80bf 0x185421d84fb0a26 0x1b1434182dd05d6) (w 0xec01785a3027e 0x2841ce405f80be 0x1b1401d805f1412 0x142a01dc02f0b46)) (q (w 0x2ed448f405f8ee6 0x74c05d86b11b36 0x29460a8af91972 0x4fc57d80dd1072) (w 0x2c60685650a92 0x2c601785a30d8a 0x1ac423684790335 0x14dc05d8b431ab6))))) (q (q (q (q (w 0xbc0058c150c3a 0x180c65c80b105d6 0x144c2df40c78076 0xb740e98af88197) (w 0x2b046c940d78162 0x366c425880310da 0x1a6c00f8a79129a 0x62c0ad84fd0d3e)) (q (w 0x1ac406580ff008a 0xab405d8b430a6e 0x2c06e8c1515f2 0xbc2d1813f0d8a) (w 0xe441c482dd0d06 0x97c06380111972 0x3bd422f8069089a 0x180c25f80d704b6))) (q (q (w 0x7e05882eb0076 0x32c0ad80ff0315 0xab44c785370a02 0x4400f8439182a) (w 0x4fc362800b018e 0x1a0c01785a304be 0x2c41c8838905d6 0x1b1415b401f8076)) (q (w 0xe24017801f018f 0x269a00fc03b0162 0x35d201dc06310fe 0x2c634182eb0876) (w 0x1b141758ad90b09 0x62c26680108197 0x1b74279815f00ae 0x28241c48d870a6e)))) (q (q (q (w 0x27fc28980ff0c26 0x7c065856b0d8a 0x46025800b005e 0x10ec303887f0a01) (w 0x7c06586c50022 0x39a41904011805e 0x5840b186dc81af 0xe4a008c6c50022)) (q (w 0x3de3698b2904b6 0x33ac2898af90b7e 0x32c0088a0905ba 0x3fe362802f003e) (w 0x1a622f80b100d1 0x1a428080f715f1 0x32c504801101fe 0x46362802f003e))) (q (q (w 0x442ff888f0725 0x772008c01f005e 0x2134436897b1d6e 0x2d0c35886e31096) (w 0x4dc28986490176 0xbc362800b0076 0x7c00883910c4e 0x1b145048463131e)) (q (w 0x13ec0aa8a728077 0xb74008803b0a02 0x263a01dc6c51412 0x28241c8803b10fe) (w 0xee01780110d8a 0x1484034ccb10dc5 0x12c05d8b430d62 0x7c313800b0a4a)))))) (q (q (q (q (q (w 0x122c16e812d05de 0x15ac01d86130876 0x443628a090722 0x2c443f8c4c8163) (w 0xe4401d86130876 0xbc3628a090ad6 0x2b5c425403b8022 0x189c06e86e30e4a)) (q (w 0x1ac400585651072 0x1924280844d0176 0x2842c2801f0276 0x72401d80590022) (w 0x14c464f40118d8a 0x161430283950022 0xbc362803b05d6 0x1a42914011803e))) (q (q (w 0x2d0c46786b10916 0x4b4025898f0176 0x4fc5a98daf02ae 0xbc00f86270022) (w 0x1ec40e440118016 0x1e0200fc0110d8a 0x37434984d30b8a 0x16f2017c0bb0d62)) (q (w 0x1fc3c0803b9826 0x2c06e8693005e 0x1422017c0bb0d62 0x21d42418a6f01e2) (w 0x1b9c4a6863507b2 0x21b439d88490dc6 0xa1c29187eb0f6a 0xe4c0968137002a)))) (q (q (q (w 0x110467182c7005e 0x12b430a848b088e 0x223c00f805b0d8a 0x1a4c3828617131e) (w 0x2ec358800b01ba 0x1e02017c0110dfe 0x2ec35880dd0d26 0x252c5208ed08097)) (q (w 0xec2368a7f0fc2 0x2c034c0bb0096 0xbc12f87050dfe 0xbe30b801f0022) (w 0x286362868301f9 0xbe017808300d1 0x1bfc30b80110016 0x223c4c780a10e0a))) (q (q (w 0x17fc78e4083803e 0x223c362800b0106 0x3bd2041c7050dfe 0x21b40bf80b19c96) (w 0x1a4c30b86e31096 0x189c05d86b101ba 0x1bfc04182eb0bfa 0x1c14017800b0022)) (q (w 0x185c008800b0dfe 0x7c447898f0142 0x8b46868392805f 0x3a0c60a80688107) (w 0x110430a825f0716 0x28430b86c50b8a 0x15d44c781590106 0x223c008802f0eb2))))) (q (q (q (q (w 0x1a6175800b003e 0xe2c089849b0c29 0x20e17586c502ee 0x2c4c1c5850500d5) (w 0x1a4041804b0ae6 0x223c05086c50016 0x1d640088575003e 0x1aa034c98f005e)) (q (w 0x36c058406b8c8e 0xf2c2fe82eb0c2e 0x17fc1c9806b0176 0xbc3ac8159111e) (w 0x1a60088069131e 0x2ec3588b430b15 0xb2448f406b8016 0x247c3c8890c8107))) (q (q (w 0x2840d389568143 0xef44e3894f0796 0xbf41cd85ff00d6 0x1a430b857502b2) (w 0x1494447898f0d8a 0x44052802f0eb2 0x2432017c00b01ba 0x253406e82c919a6)) (q (w 0x167c02540698112 0x12c37f80688097 0x12c37f86d9073e 0x12c0d389208097) (w 0x2de405286c50016 0x2532025c011005e 0x137c2268173135e 0x189c01d406993d6)))) (q (q (q (w 0x212453f86e308da 0x159400780690fba 0x7c02d894b129e 0x2d0c025802f16f2) (w 0x4405d86b10016 0x253c5eb82e6801f 0x1b14025800f0dfe 0x3e0178b790022)) (q (w 0x2124371847b04ad 0x126424b851d0f6a 0x182c2f086b10916 0x1b8c6cd86270aca) (w 0x2ec5a186b1108a 0x1b743ac8c9f0dfe 0x1b14005800f0aea 0x8e4008802f16f2))) (q (q (w 0x3e0178b790022 0x24840368db112ad 0x243c007895b113e 0x2c06e8699101e) (w 0x2fc5cd80ba8023 0x243c007895b0022 0xda466c4011901e 0x444a5401f953e)) (q (w 0x227c08486e28023 0x1a4c0078011000a 0xbe00580dd0176 0x40406f83fd0d4d) (w 0x3a5201dcc7f06d2 0x20c02f404b8a4e 0x61c3668d610d32 0x3252034c0e11486))))))))) (q (q (q (q (q (q (q (q (w 0x11b433a85c30b3a 0x48c350869917b6 0x12c0598069024a 0xee463f803b008e) (w 0x374109801f029a 0x29402d889f0016 0x21ac1fd8515001e 0x4437f81e90d7e)) (q (w 0x149c042403b805e 0xec4fa80a50016 0x4401785150dfe 0x2d0c1748bd88023) (w 0x1444f800b0176 0xbe35f8653001e 0x15342ea8b030e5d 0x1444f88fd1202))) (q (q (w 0x4d43d783dc8077 0x32540d481690402 0x13418f827d0ea2 0x17c3f285490f36) (w 0x1a6401d80ed155a 0x8642cf889f06e2 0xb2437085e1001e 0x44431800b01ba)) (q (w 0x75c01781e9123e 0x2c41f85e10ca6 0xbe00886bf10c6 0x2ab439d854d1201) (w 0xb2443681d303ba 0x227c371884b123e 0x2ec00780051686 0xee00580dd0dfe)))) (q (q (q (w 0x3534140869f142d 0xc473880451142 0x7b401d855d14ea 0x2b2c48f82c901ae) (w 0x2ec5a186e31096 0x374002802f0dfe 0x20fc2f0800f113e 0x3a0400888630016)) (q (w 0x294c32c402f814a 0x1b8c426897b0063 0x227c00580bb1686 0xee0078005005e) (w 0x68425287610325 0x15c17a88f900b2 0x11b41dc83b71c52 0x1b6c36b8c0501e2))) (q (q (w 0x142c28388830a8a 0x14ac0ca8aad0e8a 0x200c4368af50a4a 0x1a64413882d06ba) (w 0x1bfc28a8a530062 0x37400286bf0076 0xbc008800f0016 0x327c113403b814a)) (q (w 0x2c11686850dfe 0x1c3427486a308ca 0xbc0fc855d0e92 0xec2ee8011014a) (w 0xeb42098b588097 0x13a435186a90096 0x1d24106870d08ca 0xbc00581f9027e))))) (q (q (q (q (w 0x1774008855d014a 0x84a008c6bf0076 0x4469c402f80e6 0xa7201dc0a5001e) (w 0xd8c4f9404b8456 0x440078ea5009b 0x39fc3e28b7880af 0x3c75283630e0a)) (q (w 0x15e02b85130022 0x16602b85751cfd 0x253c01f880d1aa5 0x15c02d805912a2) (w 0xb240088839001e 0xfe00580dd0076 0x21345b489d70175 0x38cc07789b50796))) (q (q (w 0x25444a7890d066e 0xec1648011001e 0x15e01f800b01ba 0x2bbc43c8ba31a65) (w 0x268428e802d10aa 0x213c56587b515ea 0xf2c376884b1092 0x5dc00285250176)) (q (w 0x227c73f87050a2a 0xb240088839001e 0xfc00580dd0076 0x1bfc0ed400b80ae) (w 0x2f12007c00b0d76 0x37416884db1812 0x23e2008c00b052a 0x1bfc5208b751642)))) (q (q (q (w 0x24344a789850fc2 0xfe37f80888077 0x1140f886ef0231 0x15e2f083511e02) (w 0x15344e0802d17a5 0xc344a640598d72 0x254447c800500b2 0x2064005829501ba)) (q (w 0x3032034c50b0fba 0xb6c14f8a230aba 0x1f24418406980d2 0x212c0348edd000a) (w 0x372034c50b10da 0xa7a035c0691cd2 0x288c67a813f160e 0x1a603480e100d6))) (q (q (w 0x212c51c86bb05b1 0x26dc16c406b90da 0x140358e1280e7 0x1ca035c06901ba) (w 0x5b448689511736 0x19ec33e867f00d6 0xf6c27a406980d2 0x15c35d866c80d7)) (q (w 0x15e0358a23027e 0x4fc02b86bb160d 0x1a6416c80dd1446 0x15e03580690d22) (w 0xb6c51186bd1155 0x1a602b856500d6 0x2dfc425886d1c25 0xa543ae86ff0176)))))) (q (q (q (q (q (w 0x37402b800b00d6 0x39a43cc405780d2 0xcd41af834701ba 0x1a605d800b052a) (w 0x2b8c70f83c51525 0x33c062898f088e 0xd7c00580711126 0x234c33e868105b6)) (q (w 0x37cc34d8e7a80e3 0x8443bc840508da 0x21b43bd89fb14fe 0x1f24009884b01c2) (w 0x234c0238071000a 0xa5435c86810f62 0x2ec02b835f0016 0x22fc06240718dfe))) (q (q (w 0x37cc0bd869b0246 0x1014023846d1d0e 0x29fc10782110ef2 0x21b43bd89fb19ea) (w 0x1f24009884b01c2 0x2c14a86b9000a 0x26a2009c0bb06be 0x1c400980738d7a)) (q (w 0x72009c6ff05b6 0x33c183818d0806 0x19d434d81270252 0x62a038c35f008e) (w 0x20e067811f0032 0x8bc00c83c7062d 0x102404181230316 0x32cc2f08ecd0b82)))) (q (q (q (w 0xd7c0058bc700e2 0x4b411c851e8033 0x16f43218a6d0316 0x2c14a86b90e92) (w 0x17842a14071831a 0x1d4c00c86868107 0x100429b86bd00e2 0x16c06e8bb70a92)) (q (w 0x21243da80af08da 0x2bd42a2818d0106 0x38414a89df109e 0x2c0098f1913e2) (w 0xd7c37f80bb00ae 0x4bc12484808033 0x236c1be81ab094a 0x392c25186dd073e))) (q (q (w 0x112c0ef846b1d26 0x15c33f8bc714f2 0xa5406e82d10d72 0x252a038c5490016) (w 0x314225844d09ca 0xc3c1888f0d0166 0xd7c03886870d96 0x3cc07884e1086e)) (q (w 0x3745db854913e2 0x2bc236829500b6 0x2ec00580131e32 0x39da038c0570dfe) (w 0x1c43d8867503be 0x6473d84b91ce6 0x15140c6808304ae 0x3843e987a115ea))))) (q (q (q (q (w 0x2124427854908da 0x2edc05789f11096 0x4c06e8f1913be 0x2c14a86ff0176) (w 0x4e02b835f00b6 0x2a7c00cc0570fc5 0x168403440138026 0x642ee85170d52)) (q (w 0x17ba009c0570026 0x2b0a00cc5f1031e 0x256202bc063019e 0x213c57a8ba31afe) (w 0x2ec35981031992 0x2c78c8013052a 0xafc7038c6080c7 0x30744c786810052))) (q (q (w 0x1af408180571466 0xd7c009800b00c6 0x149c013875e8053 0x212c4368d8d1bda) (w 0x2c14a86b3174e 0x9e02d8d230176 0x9c069803911b1 0x2e9a014c0130052)) (q (w 0x2ec3598b3f0212 0x252c00582950026 0x21da014c0290102 0x1bfc2e685250026) (w 0x2b345c240298052 0x2c78c8b8b0022 0x11745d340118176 0xa5405d86b31a46)))) (q (q (q (w 0x1d7437f80398016 0x15e009894f0026 0xafc1128b350155 0x157c03a8e4105ae) (w 0xd1c00980570052 0x1bfc5dd406385b6 0x15c0148063004e 0x252a013c3470026)) (q (w 0x9644a6406380ae 0x37416886b9129e 0x149c013800b052a 0x42031c01300c6) (w 0x1ae473080070dfe 0x4c013800b052a 0x18c014804500ae 0x440098ea48023))) (q (q (w 0x4e59b80dc8023 0x9e2ae87c717d1 0x9d2014c00504e9 0x3ac40138c490a4a) (w 0x34435180050d76 0x1bfc00886c90016 0x92c2928028804f 0x4400586ff0d76)) (q (w 0x1b0437f848c8053 0x9c2ee800b0052 0x1a440568096804f 0x2c14a80bb0022) (w 0x275c4a84029804e 0x300c3dd88590e1e 0x2ec47c890d1162 0x262c386844d0bba))))))) (q (q (q (q (q (q (w 0xa42ee855d04f2 0x25a013c011004e 0x2c14a80bb020e 0xec3e1894f0022) (w 0x218c4a74027804e 0x178414d803c8053 0x253c01dc3510022 0xf60138029008a)) (q (w 0xe443180450075 0x207a01cc03d004e 0x26143ad894d0a96 0x1bfc72c86950d72) (w 0xa5401e80270072 0x9e008891f0016 0xe61a885e10135 0x99a01dc011123d))) (q (q (w 0x15e008803d8016 0x1472b406380b6 0x1aec415837900d3 0x145c00580630dfe) (w 0x18e0138517143a 0x1aec4158a9f00d1 0xaea034c00b0dfe 0x38c738811b01f2)) (q (w 0x82c2f083530aba 0xf2c0574071943a 0x46c01c833108da 0x2874243807102d6) (w 0x2ec02b85e10416 0x44031835300d2 0x9c4a5802700b6 0xe40d3894e8073)))) (q (q (q (w 0x1cfc01f82d880c7 0x2aac58e8a8d12b6 0x1ae402d84730b9e 0x256434a800b052a) (w 0xb2c01c806300d3 0x2c14a80270076 0x9c01f800e804f 0x253405681fe801f)) (q (w 0x3ec3138697121a 0x3c1d98a4b0afe 0x4456a86ff0d76 0x167c00582950d72) (w 0x3e4a7802701ba 0x2f344a886ff138d 0x247c486894d0d32 0x440138ad501ba))) (q (q (w 0x3c00582950d72 0xe437f801e8073 0x3e0138011001e 0x2b2c2ee85d900ed) (w 0x2dfc19b884b0dfa 0x374008891f121a 0x1acc0138b431e32 0x2c14a800f0176)) (q (w 0x440078057015a 0x2c35c8294801f 0x8e455b894c803f 0x23646dd894f1296) (w 0xe600786ff13ea 0x21c1d0824906f9 0x14b444180230e22 0x41443a8ad5003e))))) (q (q (q (q (w 0x1e84425886d1e32 0x247c42485450296 0x2dfc4278af50022 0x2c14a80390176) (w 0xa201dc02701ba 0x2ec01d894b060a 0x2c62014c00f0072 0x173c4a681a3081a)) (q (w 0xe7c32c865f0baa 0x3ec29286270db6 0x1fdc2bf87510a7a 0xecc50d897b0f36) (w 0x1f743f087e510da 0xb6437f850b0d76 0x86400582950f3e 0x20fc34c891f001e))) (q (q (w 0x9c06e80ed0022 0x882007c02911f2 0x2f3447840119972 0x36dc34c885d11fa) (w 0x26540a640278632 0x7c1324029823e 0x2dec59f80968073 0xa5405d87870072)) (q (w 0x1c1426e805b0016 0x20e201dc527001e 0x5d438280070192 0xfe26e800f0076) (w 0x16c00f8c2310a9 0x374007870509ba 0x51c078810c80af 0xc7c5cc87451106)))) (q (q (q (w 0x264c4f18acf0f1e 0x2c14a87cf0fb2 0x220c086406380b6 0x264c4f18acf1732) (w 0x3843fd850a80e3 0x1fcc29f818d0246 0x237c059844f00e2 0x18c3b584e309be)) (q (w 0xbfc0238527052a 0x2c56a801f01ba 0x3c1b284dd00b6 0x244c3918914808f) (w 0xf2c02b8047066e 0xfc0858b690972 0x32406e8ad505fe 0x5d40038e5b000a))) (q (q (w 0x137402d801f0016 0xec35d800f0e0a 0x13742f2862a800f 0x1c01d800f0e0a) (w 0x16c00f85ca807f 0x2fda023c52709ba 0x1e943fa876301ea 0x3c43e789eb0012)) (q (w 0x142c44189af0aa2 0x2c14a8ded0e8a 0x155c11d40098a4e 0x113c4b081310326) (w 0x237c060851f0a7e 0x1ed43fb84df135e 0xa543ee886d13d6 0x137402d801f0016)))))) (q (q (q (q (q (w 0x8cc44840578a4e 0x2407080dd17fa 0x11c3b680570a16 0x1c1400582950596) (w 0x145c08283630526 0x2626e800f009a 0x244918ab71249 0x1c01d8527007e)) (q (w 0x179411981e48013 0x29245dd8189051e 0x20e41a683eb00a2 0x1aec007870509ba) (w 0x1e01d80070012 0x25ec02885c704d5 0x7c59f8db5109a 0x2cda004c00f1972))) (q (q (w 0x160c00287250b9e 0x374007801f1972 0x2600582950012 0x23fc4b0868b17a5) (w 0x7c0058295124a 0x3741548abb0446 0x3c3818cb90192 0x30aa01dc00905b2)) (q (w 0x2b5401d85cf1502 0xaa406480051576 0x2416c87031972 0x26007801f0016) (w 0x2c14a82cb00d1 0x1e00380091242 0xaa400289870175 0xa54565884b1972)))) (q (q (q (w 0x26007801f0016 0xa5403b82a905b1 0x2dec2ae898b03da 0xcd402780dd0016) (w 0x1c00785dd19b2 0x177402780dd0012 0x37434c8007001e 0x3c00385dd009e)) (q (w 0x772004c00f0e0a 0x3c2c1802b1dd2 0x294c2f580050012 0x32e44b1403b8012) (w 0xee004800f0076 0x23cc018882300b1 0x140058295124e 0x30f2018c0dd0012))) (q (q (w 0x10c3f0824f1482 0x272448083cd155a 0xc404e868b0042 0xac00280dd15aa) (w 0xa5401d8cb90b06 0x24529800f0016 0x23c454580dc8077 0x32e42c1802b122a)) (q (w 0x2444007800b052a 0xae01d8009047e 0x206457a88050031 0x30c32c8825105a) (w 0x32e400289150a9a 0xa54432891111e2 0x294c007801f0016 0x70a00cc5130012))))) (q (q (q (q (w 0x2bd41148c3d056a 0x209c41687710f7e 0x1aec046403b8086 0xec1d08756807f) (w 0x2744808659104e 0x32e40058295039a 0x154218403b801e 0xa54061835d0a52)) (q (w 0x196441387bf0016 0x196441387891816 0x137401d88fd0086 0xa5416580210012) (w 0x16d40c440218016 0x1441f58165182a 0xf4021c34d0077 0x1c01089230062))) (q (q (w 0x64289800914a6 0x3c65c80050056 0x23c00f86728043 0x140108669005a) (w 0x24529800f1972 0xae01d800e8043 0x10aa018c0050255 0x32e4178403b843e)) (q (w 0x38c41984047801e 0xec03f82111b52 0x15140c680470796 0x64396802b0062) (w 0x32e4382858313e6 0x245298007001e 0x3c7408021066a 0x86c0d14009800e)))) (q (q (q (w 0x3c02180068033 0xec0cb8c948043 0xae0078703182a 0x255c4878ecb12b5) (w 0x11644b140319242 0x1cec70884e109ce 0xc4293869900be 0xa540a6839f1ac2)) (q (w 0x2b5406e805b003e 0x9cc1e5806d0016 0x15fc26581790042 0x2c3428b802b07de) (w 0x1c0c6408c930012 0x3c00381650d76 0x9cc2bf84cb1192 0x2c3428b802b07de))) (q (q (w 0x8464087030012 0x3c00381651926 0x36cc2bf402b8d76 0x190400680fb04e6) (w 0x320438180090aca 0x3c00381650042 0x2f447940438d76 0xc41cf80271246)) (q (w 0x1a640218005029a 0x1b4529802b06ca 0x2400f82950d76 0x1c0078c810e06) (w 0x2c0108ad501ba 0x3a0402d803c8043 0x3c00380090042 0x2600782a1000f)))))))) (q (q (q (q (w 0x3c00383590241 0x12c31c40218012 0x1aec03d82b10332 0x1c14010800906b2) (w 0x3c00383bf0e6a 0x243c5cd895a804f 0x16a44ac8e810322 0x3c003802112ae)) (q (w 0x102015c0270176 0x241ac81910052 0xefc1b687050042 0xe2004c00f000e) (w 0x9c05d80211e0a 0x1c39a80090bc2 0x152c13f4029801e 0x178469180290c7a))) (q (q (w 0x171c013802b0012 0x7c0108735077e 0x26007800706b2 0x1c007857b0022) (w 0x1cd2010c59f0023 0x9e0078007022e 0x8405d801f1519 0xefc428878a803f)) (q (w 0x24003800f0e0a 0x1400980ba8043 0x32e42c18011004e 0xa5401089610baa) (w 0x3c004801f0016 0x2e382800e800b 0x1c4c33f80a304a1 0x1ac00783590822)))) (w 0x2c0038009000a 0x14003800b1dba 0x1e3588522800b 0x26306806f0c15))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1677910021),(1,224855362748446),(2,249),(3,190224035037210),(4,619041959436878880846162182299),(6,1153061708111863998),(10,13825851550),(11,9372004462365846970485),(12,56078381670437),(14,129207381754012),(17,8523825231),(18,140204377120956),(22,958539),(23,574474002033301312099293913250),(25,1787965339641208836),(26,1148544911525978281),(27,1720563082667171895),(29,77378373754333815016587424),(31,1153061708178825409),(34,1245321),(36,74956278805445373977673746),(45,1736821),(46,7121298996997744017558),(47,4501537042519411802134),(48,1040437629345521833),(57,129208120131762),(60,9482621866514494857369),(62,1058463023373967541),(67,2877899259225504448536),(69,136351925583923),(72,140203102052469),(73,828762947891519640),(76,136355147186275),(79,9408708776785840849049),(83,8523726870),(84,9224430509774694072490),(91,9445881519999484223681),(96,186922681409565),(99,71939794188736249976029371),(102,13020618931),(106,7859182273494592553113),(108,9224412489327930941609),(115,4686004476656820281385),(116,93696436745360302324047897),(117,995396684866797725),(122,23220150301),(125,1153061709118554271),(142,14093884496544902078511),(151,22972025808632253532823556),(159,14295916706),(160,131407411994782),(165,2883613),(167,1720444884563247163),(168,7464694292635542082515953948966959),(169,75566424055620297683386551),(174,62266801000143201792032920),(178,140203236507841),(184,69219342024604524800704674),(196,9408843886423996555430),(206,1765480880367058974),(214,1031441424804290713),(220,58639654561374146215035033),(222,103915862737067),(226,166077403523370357879710226110510063230980),(229,36876517624813079113383977),(232,1058473471150563521),(234,129208053047489),(241,810742502202319010),(249,108203214782563847118331939),(250,314473644503633332973248831529),(256,10847144907794660253730),(265,819750800968704162),(278,100067035119783),(282,1067478467288015010),(288,4706083587042561680726951894204552),(290,77378373745322217379700889),(294,12986859133953240170520),(295,103669115625563403514486788),(297,124825944829288244966809653),(298,71939757092565227463319718),(300,36876037982439519600173106),(302,1022614037250268064100264099932),(305,619041354937035039793302831266),(312,1076430138118160476),(321,15385539385473136123954),(326,945878073062343740591448621096),(327,77380661420819881519407262),(328,1031441426415001753),(331,1153057858344460394),(332,9224430509774895243445),(338,140203102273729),(339,69826371190832),(340,140203102216385),(341,140203504705723),(342,71939757232197707773739195),(348,1369121227842879528),(352,1062975420436603044),(358,1031436477136281753),(359,9224444023324234178723),(361,2576168112700718207387145928687654),(362,75566313325609112497987732),(364,2080894),(367,1523770),(368,1058467422762852515),(386,1040487),(402,11437260579666835947545),(415,51846139104989868751728572549904400404),(430,7382827100),(435,7870456370960617209841468179709956),(442,66498779238544706291056793),(448,1126029113553248419),(465,22952468598),(470,112163139592379),(497,869299194237960362),(502,77380476890350192735043781),(523,1769956437951479812),(530,23576488659887274802208772),(534,1783467236833591300),(536,812186592599971418775889182724),(537,229256362426442),(560,213860246470686),(568,22952271951),(571,13208440771110232670287),(575,140753260683457),(577,215509513912350),(586,1630372891277959242),(594,1787965338231652356),(610,1040445327000658083),(617,113262516822174),(644,1769970185537732612),(648,1751955787028250628),(672,16846356585),(675,69826907963454),(684,7342534366232986308240097849524228),(700,113262651236535),(724,8523669605),(726,22971398560786952654913540),(763,125908377297077),(764,202868419117163),(776,64382458077957500022702242),(781,13134563722822712467501),(793,4353913542084477206569),(802,131407344877791),(804,140203773485214),(810,76775423666717570974990502),(813,210565000421417),(836,314473646274547786197221392422),(853,4501537042519747739698),(859,35667591805197351433756722),(890,810742502202335397),(903,3383679),(904,22971214034791723016847364),(907,1116993324109840424),(908,8707903660214080536745),(911,1031441425743913113),(919,15643388478539210440754),(921,107900909315479171452280868),(923,15237560108917600305202),(925,15532708014096953131058),(926,69823066997088299727077529),(928,129207985995964),(929,9150648035979233132708),(932,127558852698278),(946,3514715),(947,3186983),(951,1067479020063858837),(954,3219773),(963,827477),(964,3449141),(966,1031441425811021977),(972,571989592027619350),(974,3252537),(975,4685738737340367708182),(976,3416379),(984,14228807843),(986,3416411),(987,76775939968358010544111732),(991,3449161),(997,9224435015574619807914),(998,15385134061507276718130),(1001,3449173),(1011,106115422937242),(1012,569514684872257055256409866393),(1014,8523702357),(1020,1116992775226982457),(1024,22952861814),(1025,3449189),(1029,572015983527944247),(1036,3416427),(1038,3481963),(1039,129359564235799594768228405),(1040,16644489335),(1059,4353913543736966160434),(1064,125908914184373),(1067,98967523492005),(1075,1040457420957458601),(1078,3449175),(1079,1720444884563615806),(1085,13134604255219358687267),(1089,22951682079),(1091,106115154485412),(1094,589330490434385281800417427618),(1098,77077728922107220866924730),(1100,15704514671),(1113,633900866132170794845697695922),(1115,8449568167940473520276),(1117,68915708522567426532245652),(1121,129757137567931),(1122,869295345141883030),(1124,1148547113099509926),(1126,855785096552456355),(1210,136354878750825),(1213,3481969),(1214,1040457421293019305),(1215,75566534713565092133683362),(1223,15906726044),(1226,1130506872912519316),(1234,13691789501),(1241,3481957),(1245,1126025815018324131),(1246,140754267250891),(1247,70126220964840976305021097),(1250,13355992209000575574058),(1255,13134604255219493412900),(1259,25636626539),(1262,15906676892),(1269,3416405),(1272,8523333654),(1283,1720444884832141391),(1284,1126029113754673330),(1287,572015983326568489),(1289,3416421),(1290,210015244607591),(1293,3416373),(1296,572020931531956274),(1301,27808430049859721188638745),(1307,7010586999661312336025),(1311,27918188648),(1316,140202632290487),(1321,15302197353),(1326,35969380511212844699951129),(1333,1603340297994412073),(1335,22952271894),(1339,876647),(1340,70126220825230486764150952),(1346,8375691108658105884822),(1360,210015244697707),(1364,1153061708111470767),(1369,69826908086376),(1371,56631627579477),(1375,302093036734689103409752481833),(1378,25636626535),(1379,3449191),(1381,3449143),(1386,102266796671027),(1396,25703596136),(1402,3514721),(1403,572022031043592240),(1413,38387748699820661211217982),(1418,125355802558629),(1423,107900909315477521983488036),(1426,77379997207428838781845688),(1427,69826908086313),(1428,14832804012),(1429,6913040469),(1431,140753260740801),(1433,9482495752530923241638),(1434,107212988154007),(1435,572017632795385911),(1436,1720444884831625247),(1438,1040435979809480854),(1441,17047142519),(1442,5071186779644191059502484417773730),(1454,1148547660305096860),(1455,77378373754336014710841497),(1456,93696104703966975552266287),(1457,13614269150628454187070),(1458,1044962122311155878),(1471,210015244214327),(1473,108203546796935026034794537),(1485,8523702313),(1487,14499618266382263214146),(1489,2883669),(1492,186923755413581),(1497,77380476845302100222591171),(1507,13020602547),(1510,36876591411788274305744937),(1520,140753260839141),(1526,2883661),(1533,1720444883825025079),(1556,9261310487122291384489),(1557,36876517638324430972928050),(1559,1663175),(1561,188024407367699),(1570,129207985799332),(1576,23690395670),(1581,93091568025198314593132563),(1585,302093037177424473629817077810),(1587,15906611389),(1588,8523265061247782371497),(1609,140203236270255),(1654,13208440770560342220841),(1655,97318457376933),(1660,1076489519061254295),(1663,8523265057399156056214),(1665,8117526774614708134039),(1669,9224389967482644349111),(1679,1144050660633444539),(1685,7859182273494592667801),(1686,16644882551),(1697,17047683191),(1700,106115154485396),(1702,13826056389),(1714,8781690619463602692265),(1722,8707921672961711890605),(1725,128658296529007),(1728,136354744139893),(1748,8523251547150365376687),(1753,1040455773703495846),(1770,1612349146718330947),(1773,3137899),(1786,131407344877727),(1832,8707908163813707718825),(1859,1144045712696787135),(1887,16644866153),(1892,140203504869569),(1897,136354744401989),(1899,1071983720276615337),(1911,70126220802706440843501704),(1916,14966964375)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2176899 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x144ae8ab712c9 0x3e00289528017 0x17a2008c00512e9 0x144b24013800a) (w 0x86002896a803f 0x240a013c0050bcd 0x144944029800a 0xc6002895c8057)) (q (w 0x25ba01cc0051271 0x14444403d800a 0x10e00289168083 0x1c5a023c005052d) (w 0x1468f404b800a 0x13e0028d2c809b 0x1eda028c0051041 0x146a14055800a))) (q (q (w 0x1660028ebe80af 0x1502031c0051da5 0x1404c4069800a 0x126002804880d7) (w 0x2da036c0050115 0x143a1406f800a 0x96002802480e3 0x1fe203ac0051b01)) (q (w 0x376c4e24005800a 0xf400f8a150d5e 0x4fa03bcd7b0042 0x1b14167407b85c2) (w 0x20e2ef89be8103 0x2c92042c6bb01f5 0x5c02d408998ce 0x60008424802f)))) (q (q (q (w 0x281a045c0cd0371 0x214416a408d8d22 0x263628008811f 0x1fa204bc3eb013d) (w 0xfac14740998696 0x27602886e28137 0xfa04fc3d703e9 0x17dc45b403f8e02)) (q (w 0x23e2fb808e8143 0x272004c0810011 0x24403a40818d66 0x2b541d788b2813b) (w 0x131c24e40a3858e 0x183430a801b0c3a 0x2d9200dc22d0426 0xb340ec8591005e))) (q (q (w 0xa4438f878d0142 0xbe2ae81ad01a6 0x2862ae85df1ca1 0x8743df87b90861) (w 0x212c1e886890006 0x8c15380f301ce 0x20401c8005014e 0x1bd40d98b3300ae)) (q (w 0x171c2ef804303c6 0x269423285950b36 0x1b7436b83bf0782 0x1b842ae84dd0082) (w 0xf4416f4003803e 0x29610586548103 0x5c40d987b11375 0x8402786aa8157))))) (q (q (q (q (w 0xce401440ad80b6 0x176105805c815f 0x25f42ef8d4d0b29 0xeb416f40b18aba) (w 0x2de1e583d10846 0x206415788250cbd 0x1abc58585ef016e 0x197c15780b68177)) (q (w 0x2064426882510de 0x17e432f40bd903a 0x2de31080b7055e 0x9a4144848f0b59) (w 0x1abc02080bb0be2 0x93205dc0bd0286 0x129c2ac40bf9106 0xacc388828901e2))) (q (q (w 0x14f444185450a16 0x197c05d855b017e 0x213c436897b15ea 0x2dc372884b109a) (w 0x18840a18199017a 0x2d0c25c821913ba 0x226435780290082 0x140078335007a)) (q (w 0xe4015833905b2 0xf0c01240bb8c2e 0x3c05d80bd93ba 0x30e05e800e8177) (w 0x1abc32f80b716c5 0x2d0c19a8423055e 0x27740cc88990786 0xe401583390052)))) (q (q (q (w 0xb6430b803d001e 0x2e8c01840b78186 0x3c0cc818106ea 0x134c40085c2818b) (w 0xac19c8029018a 0x8412286cf0072 0x197c2e385cf055e 0x21b44bd8af50cb2)) (q (w 0x1b94425884d109e 0x22641e18b43000a 0xac19c802913ba 0xf4357800f0072) (w 0x2dc74383cb05b2 0x2de30b80c30176 0x1bc01085270015 0x7c0188847007a))) (q (q (w 0x16401c802b0592 0x3c3808051016e 0xdfc18d850a8017 0x186c2bb81c7025e) (w 0x115c22887dd05be 0xe7c1d787a30ffe 0x1cec39b8c630f9a 0x11c03586b5004a)) (q (w 0x3c380800b1d92 0xb24020801f00ea 0x2dc02c80390056 0x31442a2400b80a2) (w 0x3c40a180870177 0x1040358509131e 0xa32061c1050906 0x212c2bb8663039e)))))) (q (q (q (q (q (w 0x1cbc39d89b312f6 0xb24230877f0186 0xac5a186b100b2 0xe405b8075003e) (w 0x2c16c80050432 0x18dc574811c818b 0x2ba404640c98d62 0x16432c408d8c6a)) (q (w 0x30cc28440cb816e 0x64136857705f6 0x1d9c3bf86630572 0x32c31882010ed2) (w 0x21b44bd832310f6 0x213440187891596 0xf6459c80f31096 0x104064808d018a))) (q (q (w 0x2d0c35880590592 0x2dc03a801f0056 0xb6400282190072 0x3c4024400b8016) (w 0x2bc015401981e6 0x2e005808d8072 0x47459c819d0dc5 0x2de31b819c815f)) (q (w 0xf41418629147d 0x26944de84b1112a 0x96400f82a5004a 0xac16486970b9e) (w 0x149c38086bb0072 0x2c007803f0062 0x1c62062c2df0d72 0x16442340c98aba)))) (q (q (q (w 0xe401582c9003e 0x177c1f680c88197 0x14401e80cb0aba 0x1c0435d800500de) (w 0x2c007803f0062 0x2d741d78b5e800b 0x1401080c507ca 0x23400783350e02)) (q (w 0x2cdc01c40058016 0xfe01086310b9e 0x149431885cf06b9 0x8401f82df009a) (w 0xfe00282d90016 0x115422784bd173d 0x147455086e3015e 0x1f4c3da870f09be))) (q (q (w 0x14f43fb87f50fe6 0x1a34037c6b10a4e 0xb645a1802b0072 0x1c3c01b40c5800a) (w 0x14f43fb87f310da 0x1416c80390a4a 0x2fc1248710806f 0x11c42a28bed06fa)) (q (w 0x1b741cf814b1106 0xb2402081050d7a 0x21b435983d10056 0x2bd442487a11096) (w 0xa065cb7f109e 0x202c03485d517da 0x2bd4065803d1132 0x2340078b7f109e))))) (q (q (q (q (w 0xfc01c802b0592 0xdc02682df0d66 0xb6400580c50062 0x7f41694003800a) (w 0x1842002c3d70c7e 0x2e341856d0ad6 0xcfa01bc5250a8d 0x1e74252809501e2)) (q (w 0x15dc07a842d038e 0x1e143b2846f0c36 0x1adc5e6805f0ffe 0xb7c1658253103e) (w 0xb64012839f075e 0xfe35a80411566 0x33437b85bb1765 0x1c0435d86830d0a))) (q (q (w 0x25c1f58a490312 0x1a602880570696 0x15201fc5d5007d 0x188423280c9009a) (w 0xfa026c5310552 0x128c026801f00d6 0x10a046c02b0bd6 0x32416c80959736)) (q (w 0x1d4048862108ca 0x1a60828069011a 0x34c45d899501b1 0x19c01783bf06ae) (w 0x2d14045402f8a62 0x167c033804b119a 0xe2033c2190aca 0x15416f80670196)))) (q (q (q (w 0x106c1d782d900ae 0x744c78ec9081e 0x1a401e80470d7a 0x1d4017853100ca) (w 0x1a401e4065805e 0xaa402b804d002e 0x1b72017c02f00ca 0x2842328b29134a)) (q (w 0x80c049404d8192 0xb6402b8ab280cb 0x1a63b7808e80cf 0xf2045c4c50151) (w 0x1a1a046c0591566 0x31a047c381111a 0x1b9c37183cb0c4e 0x81400985bc8123))) (q (q (w 0x3592049c8c90c82 0x122c219408f811e 0xd9c05c8510812f 0x219c00740a189ca) (w 0x2e6293825c8153 0x11fc0ea807901b1 0x184a03cc6bd001e 0x4c53c861f185e)) (q (w 0x1e45e388bb162a 0x34c06a800b03aa 0x3c1ab83bf1a56 0x1594047400b8d7a) (w 0x2ca4681408f8d0a 0x23c6b282550872 0x1a140668a3719f2 0x3c634820b00ba))))))) (q (q (q (q (q (q (w 0xe8c02e40c58d7a 0xf8a065c14f0796 0x8d2067c00f07be 0x159458a87cb0116) (w 0x5746d48cee8117 0xd0416d808b0af2 0x22c2bc873c81a3 0x3c02681d48117)) (q (w 0x1b72026c6170d7a 0x214400783bf00d2 0x1cc03d874080d3 0x119406689a503aa) (w 0x185c0078c450582 0x177c77780a480f7 0x2c2052c3490aba 0x14d2058ced70c86))) (q (q (w 0x1d0413180eb0956 0xefc35e86170abe 0xfa40a040cd801e 0x17667f8d6500ba) (w 0xfa41f38141011d 0x1af400780c500e6 0xb6c04580d081a7 0x24c4bf408b8682)) (q (w 0xaac04280150996 0x1c0435d86410aca 0x24e00781651926 0xd24524820b0311) (w 0x12ac4d240d1801e 0x2a1421381bd0c26 0x3be40be8089065a 0x133c5548649165e)))) (q (q (q (w 0xfac52486bb0dee 0x191400787010692 0x1c041f586f701a2 0x2260078a490d76) (w 0x21400d8db30029 0x1c0435d86410aca 0x5600781651926 0x1aec56a83e50145)) (q (w 0x2f8200dc00f0e02 0x1bdc6fa8027804e 0x1c0435d83eb0136 0x73c17c4085801e) (w 0x28e2848417016a 0x25ec07480b70cb1 0x2bc425884d1596 0x316c02983a4815f))) (q (q (w 0x2bc3ba85090146 0xdc41d7801d0286 0xb2416c8041001e 0x39428480ae803b) (w 0x1f3400e82df0f3e 0x1ac416480411436 0x304050401d85b2 0x284c4f587cd1752)) (q (w 0x28602c8ab280a7 0x28e02d806f0061 0xf2c1d782ad0039 0x27c416f87dd0c4e) (w 0xc3cf850b014e 0x28c02c801f0056 0xe416c802901da 0x20401b401d801e))))) (q (q (q (q (w 0x1af400780d900fa 0xdc03a801c806f 0x24c16c80390146 0x25ec31b8150803b) (w 0x212c42680191596 0x1a2201bcb7f0f32 0xf5c31b82a70516 0x30c06340818d62)) (q (w 0x2ec31383cb02de 0xb7c00c80a713e2 0x7c2a8854f006e 0xb2404086b10046) (w 0x16405180790056 0x1fd40a580be806f 0x20401b87cd0fba 0x1d402c86b10046))) (q (q (w 0x28c03c802b0592 0x1e44d28003020a 0xb6400e80a3005e 0x7601c800f0126) (w 0x17c22b80ed007d 0x1ad403a82c918c6 0x1ac03380350056 0x3c02c801d007a)) (q (w 0x32a00ec039003e 0x14a017c7dd1092 0x2cc6a4802b0596 0x18c01789eb09ca) (w 0x7c020805b0062 0xb6403082df0d66 0x7400780590112 0x1742d9808e805f)))) (q (q (q (w 0x23a01ac061118a 0x2cd4053807f0c4e 0xa64120803501c2 0x19409f8d0b00e6) (w 0x1af4030820b008a 0xd600783490aca 0xf2c67f80e113e1 0xd406980c50d0a)) (q (w 0xb640078061005e 0xb64046801d0112 0xc200ec01d0112 0x8400781d51656) (w 0xd600f801d005f 0x1e0c01680331441 0x206415c8dd5092a 0x212c4248269158e))) (q (q (w 0x275c0028af700ee 0x7c02082190d5e 0xf431480390022 0x1600e8021006a) (w 0xce00783bf0049 0xac16480751855 0x1416c86b50066 0xe401a803d0c52)) (q (w 0x74010854b0022 0x16a400f4005803e 0xb62008c01d0042 0x1600280110112) (w 0x46c21c811509fd 0x30a43a48153008a 0x294041897d0662 0x86400783490096)))))) (q (q (q (q (q (w 0x842ae85df009a 0x52c5b080be8023 0x21b44bd8af50cbe 0x213442780ed1596) (w 0x275c05380231096 0xac00182c90d5e 0x8400880a90072 0x13401e889914ee)) (q (w 0xe2008c6e1000a 0xc1401080b100de 0xc402d80050c2e 0x1fb4018401d8022) (w 0x46008801d007a 0x8401e85530159 0xb7c06488950d72 0x26941d784ab0962))) (q (q (w 0xcc01280890036 0xb6415482a5017a 0x1600780050022 0x14402b80d1009d) (w 0x28240a94005800a 0xbc2b287870062 0xb8c35f801f0026 0x4603a800500aa)) (q (w 0x10c0088a0f0079 0xac16c801f000a 0x4e02d89ce8023 0x34ac014800114dd) (w 0x7cc6ea84770026 0x200c4368ac719da 0x1402186e31096 0x18c42a5800f077e)))) (q (q (q (w 0x294c35e808b0042 0x1acc0e083bf003e 0x221c58a80cf05be 0x4416d8005001e) (w 0xb424a400185b2 0x212440188190aee 0xf403589d71096 0x4444381c10002)) (q (w 0x14529800f05b2 0xb2c5154001803e 0xa429382df067a 0x3404c80310556) (w 0x140218aa91d92 0x1c041f586f7099e 0x360078a490d76 0x94c0c187e705bd))) (q (q (w 0x1ac2bb87ff0136 0xac0e6800d007a 0x1c04524803300ea 0x294c00f80010d76) (w 0x60028043001e 0x230c004852504e1 0x185c00783af0fce 0xb6435880010abe)) (q (w 0x4cc09880488013 0x7cc6ea8477000e 0x195c56387b5050e 0x18343e5884b1092) (w 0x171c42b8631158a 0x5c0e8807b0042 0xb7c334805b005a 0x185c2af800900aa))))) (q (q (q (q (w 0x14021800f0d7a 0x252003c2d90002 0xb64003803d000a 0x157459e8170800f) (w 0x133c00280851df2 0x1aec38083eb0dee 0x944d284b11492 0x1c004c00f054a)) (q (w 0x1f3c27140078002 0x16c01880cd0172 0x1af43a080690a4a 0x2cc1a082db077e) (w 0x221c0f081d91a92 0xcc16c8001001e 0x2c9c01e4001800e 0xcc16c8001001b))) (q (q (w 0x60028043000e 0x401c806f05b1 0xf2003c03100b6 0xb2400280430c66) (w 0x7c01580010072 0xb7c35c81c48023 0x4400a82ab0042 0x3c00f80070a4e)) (q (w 0x10c00080390082 0xc402d802b000a 0x3c1d780248023 0x157405580708027) (w 0x72c4d280210962 0x10c35a8025017a 0x401c82c9000a 0xa9435d805b0056)))) (q (q (q (w 0x6e0038011001e 0x6c01e8015004d 0x3c00880070e02 0x2afa008c001000a) (w 0x1fdc0a540158d62 0x21b412783d9010e 0x6453789f10176 0x6635880410046)) (q (w 0x2ca442480971ae9 0x1af436e80910a4a 0x6e358800f075e 0x542a785510031) (w 0x7c52986b1013e 0xb2400280430006 0xb6401580010072 0x140068042802b))) (q (q (w 0x2b1c5c1400d85b2 0x19a400b884b0042 0x6c16f805516fe 0x185c2af81d10b8e) (w 0x3c16c8015001a 0x1402180010072 0xe7c399400d8022 0x9416f81cd14d6)) (q (w 0x2740098047003e 0x4400687010552 0x3c00180430056 0x1a001c001000a) (w 0xb62003c0030066 0xc019803d0142 0xb6432d8bfa801b 0xb7c01c8043007a)))))))) (q (q (q (w 0x1400680690d7e 0xc00380330002 0x1b419d8324801b 0x2b2c00283d10086) (w 0x401c8b7f1096 0x3416c807d05be 0xc0038033001e 0x1af4034800a8023)) (q (w 0x2c00880288017 0x40018007001a 0x7c5298a5c8003 0x401580050086) (w 0xe7c58f8a6a8007 0x3c3808025008e 0x10c0e686710cca 0xcf402b80050002))) (q (q (w 0xac00f80050086 0xe00080030062 0xea003c0570001 0xd2c1f5809b032e) (w 0x1aec3808c9300a2 0xa4002800f000e 0x2001c0010006 0x142001c003009e)) (w 0x15c00180010012 0xcc02b40038002 0x10006 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h36 h43 h45 h48 h54 h56 h60 h64 h100 h107 h112 h120 h122 h123 h126
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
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
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u45 (R u43 Z2076 43) 45) 57)
  have good : Claims4 f s2176899 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3776,(R u1 Z5 1),(R u1 Z5 1)⟩,Z921,Z1582,Z2733⟩,⟨⟨(R u71 Z312 71),Z3927,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1102 70),(R (R (R u36 Z1820 36) u40 40) u44 44),(R u121 Z2942 121)⟩,⟨⟨(R Z525 u107 107),Z4027,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1297,(R Z2168 u122 122),(R u126 Z3294 126)⟩,⟨(R u71 Z726 71),Z1453,Z2568,Z3546⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3823,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z962,Z1632,(R u126 Z2796 126)⟩,⟨⟨(R u65 Z399 65),Z3949,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1148 71),(R (R Z1903 u69 69) u109 109),Z3098⟩,⟨⟨Z569,Z4052,Z569,Z569⟩,Z1346,(R (R u45 Z2300 45) u47 47),Z3339⟩,⟨Z792,Z1486,Z2607,Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3868,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1001,(R u65 Z1679 65),Z2843⟩,⟨⟨Z440,Z3977,Z440,Z440⟩,(R Z1212 u120 120),(R (R Z1979 u40 40) u47 47),(R u121 Z3142 121)⟩,⟨⟨(R (R Z632 u69 69) u109 109),Z4083,(R (R Z632 u69 69) u109 109),(R (R Z632 u69 69) u109 109)⟩,Z1402,(R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64),Z3415⟩,⟨Z845,(R u126 Z1522 126),(R Z2644 u123 123),Z3656⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3903,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1048,Z1725,(R (R u56 (R Z2884 u40 40) 56) u64 64)⟩,⟨⟨Z474,Z4003,Z474,Z474⟩,(R u121 Z1252 121),(R (R Z2139 u41 41) u44 44),Z3211⟩,⟨⟨(R u70 Z676 70),Z4147,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1418,(R u121 Z2522 121),Z3471⟩,⟨Z889,Z1562,Z2682,Z3721⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3783,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z931,Z1586,Z2745⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3933 u60 60),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1113 7),(R (R (R u36 Z1825 36) u40 40) u44 44),(R u57 Z2954 57)⟩,⟨⟨Z532,Z4033,Z532,Z532⟩,Z1303,(R (R (R u43 (R Z2192 u41 41) 43) u44 44) u47 47),Z3317⟩,⟨(R u71 Z732 71),Z1459,Z2574,Z3566⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3829,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z977,Z1637,(R u56 Z2807 56)⟩,⟨⟨(R u65 Z408 65),(R Z3953 u32 32),(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1155 71),(R u70 Z1938 70),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z578,(R Z4060 u60 60),Z578,Z578⟩,Z1365,(R u48 (R u45 Z2331 45) 48),Z3375⟩,⟨(R u1 Z808 1),Z1508,Z2618,Z3599⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3882,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1006,(R u65 Z1685 65),Z2847⟩,⟨⟨Z453,Z3982,Z453,Z453⟩,(R u57 Z1220 57),(R u71 Z2000 71),(R u126 Z3187 126)⟩,⟨⟨(R u6 Z644 6),Z4089,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1406,Z2488,Z3427⟩,⟨Z856,Z1528,(R u56 Z2648 56),Z3665⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3907,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1060 6),(R Z1742 u100 100),(R u57 Z2916 57)⟩,⟨⟨Z480,(R Z4009 u60 60),Z480,Z480⟩,(R u121 Z1260 121),Z2145,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z686,Z4153,Z686,Z686⟩,Z1422,(R u121 Z2529 121),Z3500⟩,⟨Z896,Z1566,(R (R Z2699 u100 100) u120 120),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3789,(R u65 Z25 65),(R u65 Z25 65)⟩,Z942,Z1619,Z2750⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3941,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1127 7),(R u45 Z1866 45),(R u57 (R u43 Z3011 43) 57)⟩,⟨⟨(R Z553 u44 44),Z4041,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1318 u122 122),(R (R u43 (R Z2196 u41 41) 43) u47 47),Z3321⟩,⟨(R u48 Z752 48),Z1471,Z2583,Z3572⟩⟩,⟨⟨⟨Z88,Z3835,Z88,Z88⟩,Z981,(R u1 Z1644 1),(R u56 Z2811 56)⟩,⟨⟨Z417,Z3965,Z417,Z417⟩,Z1164,(R u70 Z1949 70),(R u57 (R u45 Z3117 45) 57)⟩,⟨⟨(R u45 Z596 45),Z4066,(R u45 Z596 45),(R u45 Z596 45)⟩,(R Z1373 u123 123),(R u126 Z2372 126),Z3382⟩,⟨(R u65 Z824 65),Z1512,Z2624,Z3610⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3895,(R u6 Z259 6),(R u6 Z259 6)⟩,(R Z1025 u5 5),(R u36 Z1696 36),(R Z2854 u120 120)⟩,⟨⟨Z460,Z3987,Z460,Z460⟩,(R u57 Z1229 57),Z2005,(R u126 Z3199 126)⟩,⟨⟨(R u6 Z653 6),(R Z4097 u32 32),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1410,(R u57 Z2497 57),Z3437⟩,⟨Z873,Z1547,(R u56 Z2654 56),Z3708⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3911,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1086 70),(R u43 (R u36 Z1751 36) 43),(R u57 Z2922 57)⟩,⟨⟨(R u43 Z490 43),Z4015,(R u43 Z490 43),(R u43 Z490 43)⟩,Z1280,Z2152,Z3246⟩,⟨⟨(R u7 Z697 7),Z4161,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1428,Z2541,Z3510⟩,⟨Z900,Z1571,(R Z2722 u54 54),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3803,(R u65 Z32 65),(R u65 Z32 65)⟩,Z951,Z1623,Z2785⟩,⟨⟨(R u1 Z379 1),Z3945,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1139 71),Z1884,(R u57 (R u43 Z3015 43) 57)⟩,⟨⟨Z560,Z4047,Z560,Z560⟩,Z1322,(R (R (R Z2274 u100 100) u107 107) u112 112),Z3331⟩,⟨Z777,Z1478,(R Z2591 u122 122),Z3578⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3841,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z992,(R u65 Z1670 65),Z2817⟩,⟨⟨Z431,Z3969,Z431,Z431⟩,(R Z1184 u32 32),Z1958,(R u57 (R u45 Z3124 45) 57)⟩,⟨⟨Z612,(R Z4074 u60 60),Z612,Z612⟩,Z1378,(R (R (R Z2430 u107 107) u109 109) u112 112),Z3390⟩,⟨(R u65 Z832 65),(R u126 Z1517 126),Z2633,Z3641⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3899,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1037,(R u36 Z1707 36),(R (R u56 (R (R Z2880 u40 40) u54 54) 56) u64 64)⟩,⟨⟨Z469,Z3993,Z469,Z469⟩,(R u57 Z1235 57),(R u121 Z2100 121),(R u126 (R Z3206 u122 122) 126)⟩,⟨⟨(R u70 Z668 70),Z4117,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1414,(R u57 Z2505 57),Z3463⟩,⟨Z880,Z1553,(R u36 Z2663 36),Z3715⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3917,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1095 70),Z1784,(R u57 (R Z2929 u41 41) 57)⟩,⟨⟨Z506,(R Z4019 u32 32),Z506,Z506⟩,Z1293,Z2161,(R Z3260 u123 123)⟩,⟨(R u71 Z717 71),Z1445,(R Z2564 u54 54),Z3521⟩,⟨Z907,Z1576,Z2727,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3778,(R u1 Z6 1),(R u1 Z6 1)⟩,Z926,Z1583,Z2736⟩,⟨⟨(R u71 Z313 71),Z3928,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1103 70),(R (R (R u36 Z1821 36) u40 40) u44 44),(R u121 Z2943 121)⟩,⟨⟨(R Z526 u107 107),(R Z4029 u60 60),(R Z526 u107 107),(R Z526 u107 107)⟩,Z1298,(R Z2169 u122 122),Z3297⟩,⟨(R u71 Z727 71),Z1454,Z2570,Z3547⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3826,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z965,Z1634,(R u126 Z2797 126)⟩,⟨⟨(R u65 Z402 65),Z3950,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1150 71),Z1905,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z574,Z4056,Z574,Z574⟩,Z1348,(R (R u45 (R Z2302 u41 41) 45) u47 47),Z3341⟩,⟨(R u1 Z795 1),Z1487,Z2615,Z3593⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3875,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1002,(R u65 Z1681 65),Z2844⟩,⟨⟨Z443,Z3978,Z443,Z443⟩,(R Z1213 u120 120),(R u71 Z1991 71),(R u121 Z3144 121)⟩,⟨⟨Z633,Z4084,Z633,Z633⟩,Z1403,(R (R u48 (R (R Z2459 u40 40) u47 47) 48) u64 64),Z3417⟩,⟨Z847,(R u126 Z1523 126),(R Z2645 u123 123),Z3658⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3904,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1051 u69 69),Z1727,(R (R u56 (R (R Z2885 u40 40) u54 54) 56) u64 64)⟩,⟨⟨Z475,Z4004,Z475,Z475⟩,(R u121 Z1255 121),(R (R Z2140 u41 41) u44 44),(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u70 Z677 70),Z4148,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1419,(R u121 Z2523 121),Z3472⟩,⟨Z892,Z1563,Z2688,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3784,(R u65 Z21 65),(R u65 Z21 65)⟩,Z933,Z1614,Z2747⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3934 u60 60),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1116 7),Z1852,(R u57 Z2955 57)⟩,⟨⟨Z533,Z4034,Z533,Z533⟩,Z1307,(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u47 47),Z3318⟩,⟨Z735,Z1465,Z2577,Z3568⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3830,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z978,Z1638,(R u56 Z2808 56)⟩,⟨⟨(R u65 Z409 65),(R Z3954 u32 32),(R u65 Z409 65),(R u65 Z409 65)⟩,(R u71 Z1156 71),(R u70 Z1940 70),(R Z3104 u122 122)⟩,⟨⟨Z579,Z4062,Z579,Z579⟩,(R Z1370 u123 123),(R u48 (R u45 Z2333 45) 48),Z3376⟩,⟨(R u1 Z811 1),Z1509,Z2619,Z3602⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3883,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1013,Z1687,Z2849⟩,⟨⟨Z454,Z3983,Z454,Z454⟩,(R u57 Z1223 57),(R u71 Z2002 71),(R u126 Z3188 126)⟩,⟨⟨(R u6 Z648 6),(R Z4091 u32 32),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1407,(R u57 Z2490 57),Z3432⟩,⟨Z858,Z1534,(R u36 Z2650 36),Z3670⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3908,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1069 6),(R Z1745 u100 100),(R u57 Z2918 57)⟩,⟨⟨(R u43 Z481 43),(R Z4010 u60 60),(R u43 Z481 43),(R u43 Z481 43)⟩,(R u121 Z1261 121),Z2147,(R (R Z3236 u47 47) u64 64)⟩,⟨⟨(R u7 Z688 7),(R Z4155 u60 60),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1423,(R u121 Z2531 121),Z3501⟩,⟨Z897,Z1567,Z2700,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3791,(R u65 Z26 65),(R u65 Z26 65)⟩,Z945,Z1620,Z2751⟩,⟨⟨Z368,Z3942,Z368,Z368⟩,(R u7 Z1129 7),(R u45 Z1869 45),(R u57 Z3012 57)⟩,⟨⟨Z554,Z4042,Z554,Z554⟩,(R Z1319 u122 122),Z2265,Z3322⟩,⟨(R Z760 u32 32),Z1475,Z2586,Z3574⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3837,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z984,(R u1 Z1650 1),(R u56 Z2813 56)⟩,⟨⟨Z421,Z3966,Z421,Z421⟩,(R u56 Z1167 56),(R u70 Z1950 70),(R u57 Z3118 57)⟩,⟨⟨(R u45 Z599 45),Z4070,(R u45 Z599 45),(R u45 Z599 45)⟩,(R Z1374 u123 123),(R u126 Z2374 126),Z3384⟩,⟨(R u65 Z826 65),Z1513,Z2626,Z3613⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3896,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1032,Z1701,(R Z2855 u120 120)⟩,⟨⟨Z463,Z3988,Z463,Z463⟩,(R u57 Z1231 57),(R (R (R Z2062 u100 100) u112 112) u120 120),(R u126 Z3200 126)⟩,⟨⟨(R u70 Z661 70),(R (R Z4099 u32 32) u60 60),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1411,(R u57 Z2499 57),Z3439⟩,⟨Z875,Z1549,(R u36 Z2657 36),Z3710⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3912,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1089 70),(R u43 (R u36 Z1754 36) 43),(R u57 Z2923 57)⟩,⟨⟨(R u43 Z493 43),Z4016,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1290,Z2154,Z3257⟩,⟨⟨(R u7 Z703 7),(R Z4166 u60 60),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1430,Z2561,Z3512⟩,⟨Z902,Z1572,(R Z2723 u54 54),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3805,(R u65 Z33 65),(R u65 Z33 65)⟩,Z952,Z1626,Z2786⟩,⟨⟨(R u1 Z385 1),Z3946,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1142 71),Z1890,Z3095⟩,⟨⟨Z562,Z4048,Z562,Z562⟩,Z1328,(R u45 Z2285 45),Z3333⟩,⟨(R Z787 u112 112),Z1479,(R Z2592 u122 122),Z3579⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3854,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z993,(R u65 Z1673 65),Z2821⟩,⟨⟨Z433,Z3970,Z433,Z433⟩,Z1190,(R u7 Z1971 7),(R u126 (R u121 Z3132 121) 126)⟩,⟨⟨Z618,Z4076,Z618,Z618⟩,Z1383,(R (R (R Z2431 u107 107) u109 109) u112 112),Z3405⟩,⟨(R u65 Z834 65),Z1518,Z2639,Z3652⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3900,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1039,Z1710,(R (R u56 (R Z2881 u54 54) 56) u64 64)⟩,⟨⟨Z471,Z3994,Z471,Z471⟩,(R u121 Z1246 121),(R (R Z2112 u107 107) u109 109),(R u126 (R Z3207 u122 122) 126)⟩,⟨⟨(R u70 Z670 70),Z4118,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1415,(R u57 Z2506 57),Z3467⟩,⟨Z882,(R Z1555 u32 32),(R u56 (R u36 Z2666 36) 56),Z3716⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3918,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1097 70),(R (R Z1794 u100 100) u107 107),(R u121 Z2939 121)⟩,⟨⟨Z512,Z4021,Z512,Z512⟩,Z1294,(R Z2164 u122 122),(R Z3262 u123 123)⟩,⟨(R u71 Z720 71),Z1448,Z2565,Z3522⟩,⟨Z913,Z1578,Z2728,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3780,(R u1 Z15 1),(R u1 Z15 1)⟩,Z928,Z1584,Z2739⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3929,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1105,(R (R u36 Z1823 36) u44 44),(R u121 Z2944 121)⟩,⟨⟨Z527,Z4031,Z527,Z527⟩,Z1300,(R u43 Z2190 43),(R u126 Z3303 126)⟩,⟨(R u71 Z729 71),Z1455,Z2571,Z3563⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3827,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z972,Z1635,(R Z2802 u120 120)⟩,⟨⟨(R u65 Z403 65),Z3951,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u71 Z1152 71),(R u6 Z1912 6),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z575,Z4057,Z575,Z575⟩,Z1350,Z2329,Z3372⟩,⟨(R u1 Z804 1),(R (R Z1505 u32 32) u62 62),Z2616,Z3596⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3880,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1003,(R u65 Z1682 65),Z2845⟩,⟨⟨Z450,Z3980,Z450,Z450⟩,(R Z1214 u120 120),(R u71 Z1997 71),(R u121 Z3149 121)⟩,⟨⟨(R u6 Z635 6),Z4085,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1404,(R (R u48 (R (R (R Z2460 u40 40) u44 44) u47 47) 48) u64 64),Z3422⟩,⟨Z849,(R u126 Z1525 126),(R Z2646 u123 123),Z3661⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3905,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1053 u69 69),Z1736,(R u57 Z2914 57)⟩,⟨⟨Z477,Z4005,Z477,Z477⟩,(R u121 Z1257 121),(R (R Z2141 u41 41) u44 44),(R Z3233 u64 64)⟩,⟨⟨(R u70 Z679 70),(R Z4150 u60 60),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1420,(R u121 Z2525 121),Z3477⟩,⟨Z894,Z1564,(R (R Z2696 u100 100) u120 120),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3786,(R u65 Z22 65),(R u65 Z22 65)⟩,Z937,Z1616,Z2748⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3937,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1118 7),(R u45 Z1857 45),(R u57 Z2956 57)⟩,⟨⟨(R Z551 u44 44),(R Z4035 u32 32),(R Z551 u44 44),(R Z551 u44 44)⟩,Z1312,(R (R u43 (R Z2194 u41 41) 43) u44 44),Z3319⟩,⟨Z739,Z1466,Z2579,Z3569⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3831,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z979,Z1639,(R u56 Z2809 56)⟩,⟨⟨(R u65 Z411 65),Z3957,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1158,(R u70 Z1941 70),Z3105⟩,⟨⟨Z580,Z4063,Z580,Z580⟩,(R Z1371 u123 123),(R u48 Z2340 48),Z3378⟩,⟨Z814,Z1510,Z2620,Z3603⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3884,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1019,Z1693,Z2850⟩,⟨⟨Z457,Z3984,Z457,Z457⟩,(R u57 Z1225 57),(R u71 Z2003 71),(R u126 Z3192 126)⟩,⟨⟨(R u6 Z650 6),(R Z4095 u32 32),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1408,(R u57 Z2493 57),Z3433⟩,⟨Z860,Z1545,Z2651,Z3684⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3909,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1071 6),Z1746,(R u57 Z2919 57)⟩,⟨⟨(R u43 Z484 43),Z4013,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1263,Z2148,(R Z3237 u47 47)⟩,⟨⟨(R u7 Z691 7),Z4157,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1426,(R u121 Z2532 121),Z3508⟩,⟨Z898,Z1569,Z2712,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3792,(R u65 Z27 65),(R u65 Z27 65)⟩,Z947,Z1621,Z2752⟩,⟨⟨(R u1 Z370 1),Z3943,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1130 7),(R Z1875 u5 5),(R u57 (R u43 Z3013 43) 57)⟩,⟨⟨Z555,Z4043,Z555,Z555⟩,(R Z1320 u122 122),(R (R (R Z2270 u100 100) u107 107) u112 112),Z3323⟩,⟨Z768,Z1476,(R Z2588 u122 122),Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3839,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z989,(R u1 Z1653 1),(R u56 Z2814 56)⟩,⟨⟨Z424,Z3967,Z424,Z424⟩,(R u56 Z1170 56),(R u70 Z1951 70),(R u57 (R u45 Z3122 45) 57)⟩,⟨⟨(R Z601 u5 5),Z4071,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1375,(R (R Z2377 u109 109) u112 112),Z3385⟩,⟨(R u65 Z828 65),(R u126 Z1514 126),Z2627,Z3620⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3897,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1034,(R u36 Z1704 36),(R Z2856 u120 120)⟩,⟨⟨Z466,(R Z3989 u32 32),Z466,Z466⟩,(R u57 Z1232 57),(R (R (R Z2063 u100 100) u112 112) u120 120),(R u126 Z3204 126)⟩,⟨⟨(R u70 Z664 70),(R Z4101 u32 32),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1412,(R u57 Z2502 57),Z3443⟩,⟨Z876,Z1550,(R u56 (R u36 Z2659 36) 56),Z3712⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3913 u32 32),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1091 70),(R u43 Z1760 43),(R u57 Z2925 57)⟩,⟨⟨Z495,Z4017,Z495,Z495⟩,Z1291,Z2156,(R Z3258 u123 123)⟩,⟨(R Z709 u47 47),Z1431,(R Z2562 u54 54),Z3514⟩,⟨Z903,Z1573,(R Z2724 u54 54),Z3759⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3806,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z957,Z1628,(R u126 Z2787 126)⟩,⟨⟨(R Z391 u41 41),Z3947,(R Z391 u41 41),(R Z391 u41 41)⟩,(R u71 Z1144 71),(R (R Z1900 u69 69) u109 109),Z3096⟩,⟨⟨Z564,Z4049,Z564,Z564⟩,Z1344,(R (R u45 (R Z2297 u41 41) 45) u47 47),Z3335⟩,⟨(R Z789 u112 112),Z1480,(R Z2593 u122 122),Z3583⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3861,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z998,(R u65 Z1675 65),Z2823⟩,⟨⟨Z434,(R Z3973 u60 60),Z434,Z434⟩,Z1194,(R u7 Z1974 7),(R u126 (R u121 Z3136 121) 126)⟩,⟨⟨(R (R Z628 u69 69) u109 109),(R Z4077 u32 32),(R (R Z628 u69 69) u109 109),(R (R Z628 u69 69) u109 109)⟩,Z1389,(R (R u48 (R (R (R Z2456 u40 40) u44 44) u47 47) 48) u64 64),Z3412⟩,⟨(R u65 Z835 65),Z1519,(R Z2641 u123 123),Z3653⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3901,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1043,Z1718,(R u56 (R (R Z2882 u40 40) u54 54) 56)⟩,⟨⟨Z472,Z4001,Z472,Z472⟩,(R u121 Z1249 121),Z2117,(R u126 (R Z3209 u122 122) 126)⟩,⟨⟨(R u70 Z673 70),(R Z4120 u60 60),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1416,(R u121 Z2516 121),Z3469⟩,⟨Z884,(R Z1558 u32 32),Z2675,Z3718⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3925,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1099 70),(R (R Z1796 u100 100) u107 107),(R u121 Z2940 121)⟩,⟨⟨(R Z522 u107 107),Z4025,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1295,(R Z2166 u122 122),(R Z3263 u123 123)⟩,⟨(R u71 Z721 71),Z1450,(R Z2566 u54 54),Z3540⟩,⟨Z916,Z1579,Z2729,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3782,(R u1 Z16 1),(R u1 Z16 1)⟩,Z929,Z1585,Z2742⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3930,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1110,(R (R (R u36 Z1824 36) u40 40) u44 44),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z528,Z4032,Z528,Z528⟩,Z1301,(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u47 47),(R (R Z3315 u112 112) u120 120)⟩,⟨(R u71 Z730 71),Z1456,Z2573,Z3564⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3828,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z975,Z1636,Z2806⟩,⟨⟨(R u65 Z405 65),Z3952,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1153 71),(R u6 Z1914 6),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z577,Z4058,Z577,Z577⟩,Z1353,(R u48 (R u45 Z2330 45) 48),Z3373⟩,⟨(R u1 Z806 1),(R (R Z1507 u32 32) u62 62),Z2617,Z3598⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3881,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1004,(R u65 Z1684 65),Z2846⟩,⟨⟨Z451,Z3981,Z451,Z451⟩,Z1216,(R u71 Z1999 71),(R u126 Z3186 126)⟩,⟨⟨(R u6 Z638 6),(R Z4087 u60 60),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1405,(R (R u48 (R (R Z2461 u40 40) u44 44) 48) u64 64),Z3424⟩,⟨Z854,(R u126 Z1526 126),Z2647,Z3663⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3906,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1057,(R Z1741 u100 100),(R u57 Z2915 57)⟩,⟨⟨(R u43 Z478 43),Z4006,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u121 Z1258 121),Z2144,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z682,Z4152,Z682,Z682⟩,Z1421,(R u121 Z2528 121),Z3498⟩,⟨Z895,Z1565,(R (R Z2698 u100 100) u120 120),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3787,(R u65 Z23 65),(R u65 Z23 65)⟩,Z939,Z1617,Z2749⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3938,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1122 7),(R u45 Z1860 45),(R u57 Z3010 57)⟩,⟨⟨(R Z552 u44 44),Z4037,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1317 u122 122),(R (R (R u43 Z2195 43) u44 44) u47 47),Z3320⟩,⟨(R u48 Z746 48),Z1468,Z2580,Z3570⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3833,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z980,Z1640,(R u56 Z2810 56)⟩,⟨⟨(R u65 Z412 65),Z3958,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1163,(R u70 Z1944 70),(R u57 Z3116 57)⟩,⟨⟨(R u45 Z590 45),(R Z4064 u32 32),(R u45 Z590 45),(R u45 Z590 45)⟩,(R Z1372 u123 123),(R u48 Z2342 48),Z3380⟩,⟨(R u65 Z821 65),(R u126 Z1511 126),Z2621,Z3609⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3885,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1022,(R u36 Z1695 36),(R Z2853 u120 120)⟩,⟨⟨Z459,Z3986,Z459,Z459⟩,(R u57 Z1226 57),(R u71 Z2004 71),(R u126 Z3198 126)⟩,⟨⟨(R u6 Z651 6),(R Z4096 u32 32),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1409,(R u57 Z2496 57),Z3436⟩,⟨Z863,Z1546,(R u56 (R u36 Z2653 36) 56),Z3707⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3910,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u6 Z1074 6),(R u43 (R u36 Z1748 36) 43),(R u57 Z2920 57)⟩,⟨⟨(R u43 Z487 43),Z4014,(R u43 Z487 43),(R u43 Z487 43)⟩,Z1269,Z2150,Z3245⟩,⟨⟨(R u7 Z694 7),(R Z4159 u60 60),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1427,Z2537,Z3509⟩,⟨Z899,Z1570,(R Z2721 u54 54),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3801,(R u65 Z31 65),(R u65 Z31 65)⟩,Z950,Z1622,(R u126 Z2784 126)⟩,⟨⟨(R u1 Z373 1),Z3944,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1132,Z1881,(R u57 Z3014 57)⟩,⟨⟨Z557,(R Z4045 u60 60),Z557,Z557⟩,(R Z1321 u122 122),(R (R (R Z2271 u100 100) u107 107) u112 112),Z3328⟩,⟨Z771,Z1477,(R Z2589 u122 122),Z3577⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3840,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z990,(R u1 Z1656 1),(R u56 Z2815 56)⟩,⟨⟨Z425,Z3968,Z425,Z425⟩,(R u56 Z1176 56),Z1952,(R u57 Z3123 57)⟩,⟨⟨Z609,Z4072,Z609,Z609⟩,Z1377,(R (R (R Z2429 u107 107) u109 109) u112 112),Z3386⟩,⟨(R u65 Z830 65),(R u126 Z1516 126),Z2630,Z3633⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3898,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1035,(R u36 Z1705 36),(R Z2857 u120 120)⟩,⟨⟨Z468,(R Z3990 u32 32),Z468,Z468⟩,(R u57 Z1234 57),(R u121 Z2098 121),(R u126 (R Z3205 u122 122) 126)⟩,⟨⟨(R u70 Z667 70),Z4116,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1413,(R u57 Z2503 57),Z3446⟩,⟨Z878,Z1552,(R u56 Z2660 56),Z3713⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z3914 u32 32),(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1093 70),(R u43 Z1763 43),(R u57 Z2927 57)⟩,⟨⟨Z503,Z4018,Z503,Z503⟩,Z1292,Z2158,(R Z3259 u123 123)⟩,⟨(R u71 Z714 71),Z1436,(R Z2563 u54 54),Z3515⟩,⟨Z905,Z1575,(R Z2725 u54 54),Z3760⟩⟩⟩,⟨⟨⟨⟨Z35,Z3808,Z35,Z35⟩,Z958,Z1629,(R u126 Z2788 126)⟩,⟨⟨(R u65 Z396 65),Z3948,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1146 71),(R (R Z1902 u69 69) u109 109),Z3097⟩,⟨⟨Z566,(R Z4050 u32 32),Z566,Z566⟩,Z1345,(R (R u45 (R Z2299 u41 41) 45) u47 47),Z3337⟩,⟨(R Z790 u112 112),Z1481,Z2594,Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3866,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1000,(R u65 Z1676 65),Z2824⟩,⟨⟨Z437,(R Z3974 u60 60),Z437,Z437⟩,Z1200,(R u7 Z1977 7),(R u126 (R u121 Z3138 121) 126)⟩,⟨⟨(R (R Z631 u69 69) u109 109),Z4079,(R (R Z631 u69 69) u109 109),(R (R Z631 u69 69) u109 109)⟩,(R (R Z1400 u32 32) u60 60),(R u48 (R (R (R Z2457 u40 40) u44 44) u47 47) 48),Z3413⟩,⟨Z840,(R u126 Z1520 126),(R Z2642 u123 123),Z3654⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3902,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1045,Z1724,(R (R u56 (R (R Z2883 u40 40) u54 54) 56) u64 64)⟩,⟨⟨Z473,Z4002,Z473,Z473⟩,(R u121 Z1251 121),(R (R Z2138 u41 41) u44 44),(R u126 (R Z3210 u122 122) 126)⟩,⟨⟨(R u70 Z674 70),Z4122,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1417,(R u121 Z2519 121),Z3470⟩,⟨Z886,Z1561,Z2677,Z3719⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3926,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1100 70),(R u36 Z1802 36),(R u121 Z2941 121)⟩,⟨⟨(R Z524 u107 107),Z4026,(R Z524 u107 107),(R Z524 u107 107)⟩,Z1296,(R Z2167 u122 122),(R u126 Z3291 126)⟩,⟨(R u71 Z723 71),Z1451,(R Z2567 u54 54),Z3545⟩,⟨Z919,Z1581,Z2730,Z3775⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
