import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 116561118134336) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 104465886920854) (lf 136903762043093) (lf 141303956250817)) (node (lf 47830433718291) (lf 106115557187757) (lf 69825364451415) (lf 3277119)) (node (lf 35736342732825) (lf 918844288368394372) (lf 130857723322538) (lf 3416479)) (node (lf 8560118009301034107016) (lf 53331750395977) (lf 1745077) (lf 98966247473176))) (node (node (node (lf 1613957) (lf 139651399532616) (lf 1613957) (lf 1613957)) (lf 66524279119897) (lf 136903761928345) (lf 3514795)) (node (lf 84628054252200188107210760) (lf 9298010295745849426076) (lf 12986944727638820388896) (lf 3457353)) (node (lf 11476983971) (lf 126457260597442) (lf 1135039063399416012) (lf 12885991488)) (node (lf 11879686315) (lf 1531274456747122708) (lf 136904835801273) (lf 102265856147496))) (node (node (node (lf 1417349) (lf 139652339056726) (lf 1417349) (lf 1417349)) (lf 101716973658265) (lf 68725987057755) (lf 3522835)) (node (lf 120409073885339) (lf 140200551866551) (lf 1892455) (lf 3539287)) (node (lf 56627600613411) (lf 128106595131529) (lf 140203773485287) (lf 10200743943)) (node (lf 1450033) (lf 1540279456911376406) (lf 17249050861) (lf 119858847760436))) (node (node (node (lf 84672462880915) (lf 136355146301546) (lf 84672462880915) (lf 84672462880915)) (lf 104466222637210) (lf 139103053766813) (lf 3162411)) (node (lf 12684861589) (lf 9445602264933595545776) (lf 136904835915945) (lf 3457383)) (node (lf 10920724719606218145828) (lf 7315628109) (lf 132507057856721) (lf 10200743953)) (node (lf 1387139475112755220) (lf 53332287348761) (lf 140203706269886) (lf 136351656640566)))) (node (node (node (node (lf 1335443) (lf 128655746220096) (lf 1335443) (lf 1335443)) (lf 31339772813337) (lf 123709622509721) (lf 9482770506747171569856)) (node (lf 10268893331) (lf 103916399665309) (lf 15101321435) (lf 3440961)) (node (lf 12953329817) (lf 1630279) (lf 7584194667) (lf 3441023)) (node (lf 102815948431523) (lf 123709085556937) (lf 991288) (lf 109961363914776))) (node (node (node (lf 581639) (lf 126458065109076) (lf 581639) (lf 581639)) (lf 66524279021593) (lf 6376104027) (lf 3211529)) (node (lf 101715631349897) (lf 35738356244527) (lf 123709622460577) (lf 3342673)) (node (lf 29140078370853) (lf 12101460473106039095364) (lf 1135039063399170220) (lf 14362386518)) (node (lf 11879686309) (lf 14832836821) (lf 1024091) (lf 119858042454056))) (node (node (node (lf 1679533) (lf 131956025983066) (lf 1679533) (lf 1679533)) (lf 136902151184553) (lf 53332555767885) (lf 3408153)) (node (lf 120409073868947) (lf 35738356260913) (lf 196819494158374) (lf 3440993)) (node (lf 56628540137507) (lf 8560226109437932765320) (lf 1974385) (lf 12482723847)) (node (lf 62126769446953) (lf 122060287959238) (lf 16980353213) (lf 131953475846196))) (node (node (node (lf 46732801155093) (lf 138554572243056) (lf 46732801155093) (lf 46732801155093)) (lf 1548349) (lf 139103322218701) (lf 3473717)) (node (lf 1319067) (lf 9445602263833815416992) (lf 132506789159081) (lf 3285391)) (node (lf 101716168335525) (lf 15906480331) (lf 141303419117745) (lf 12482723857)) (node (lf 846777897163456660) (lf 53332287332425) (lf 141304359002305) (lf 109963645616186)))) (node (node (node (node (lf 1089541) (lf 139650862661696) (lf 1089541) (lf 1089541)) (lf 66524816023607) (lf 123709622493385) (lf 3187075)) (node (lf 14429659287) (lf 106115557138605) (lf 140202699612375) (lf 3359043)) (node (lf 123708011454621) (lf 56630687883331) (lf 7584194605) (lf 1089543)) (node (lf 102266125508770) (lf 123159329734856) (lf 8120893496) (lf 123155503644696))) (node (node (node (lf 79791760533807327459983364) (lf 138552693194836) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 106115288719529) (lf 122610245001371) (lf 3244301)) (node (lf 7969822186296669536392) (lf 11732696719620923932718) (lf 9445746397716005126304) (lf 3473749)) (node (lf 99517145063587) (lf 119311039013063) (lf 62129856897103) (lf 15704563818)) (node (lf 15906218149) (lf 14832803989) (lf 1040443) (lf 138549740404776))) (node (node (node (lf 270353) (lf 126458870415456) (lf 270353) (lf 270353)) (lf 9150449853405299277976) (lf 123709890978005) (lf 3277083)) (node (lf 4093878293) (lf 11806208975238511067168) (lf 130857454854310) (lf 3391845)) (node (lf 127005875314855) (lf 1663051) (lf 1657386792662171696) (lf 14362001415)) (node (lf 132504104607913) (lf 122060220711062) (lf 141304358887647) (lf 102266795671606))) (node (node (node (lf 117108257235091) (lf 139654889193596) (lf 117108257235091) (lf 117108257235091)) (lf 68723570860085) (lf 9298167940976811344028) (lf 3408183)) (node (lf 1269911) (lf 13624713411) (lf 1117020816129196200) (lf 3441009)) (node (lf 101716168335497) (lf 14832738501) (lf 9445818464107209818288) (lf 14362001425)) (node (lf 1396149973103861782) (lf 48933972287513) (lf 141304358904033) (lf 123157785346106)))) (node (node (node (node (lf 565253) (lf 123158724870216) (lf 565253) (lf 565253)) (lf 35737953542169) (lf 136903762026649) (lf 3350935)) (node (lf 14429905047) (lf 139101174472861) (lf 1843297) (lf 3211591)) (node (lf 2885984291) (lf 127007083520195) (lf 139104127639757) (lf 12080021509)) (node (lf 3288703013) (lf 1744981) (lf 16712016057) (lf 138548666662936))) (node (node (node (lf 109961364447364) (lf 128657222615126) (lf 109961364447364) (lf 109961364447364)) (lf 136901614297257) (lf 120960977551514) (lf 3211535)) (node (lf 1270064574820999186) (lf 12953575607) (lf 23891640388) (lf 3408215)) (node (lf 810742502000967812) (lf 128106595147913) (lf 110621361574202983892762670) (lf 16912449541)) (node (lf 7449485359) (lf 52232641372183) (lf 2072701) (lf 105565196386356))) (node (node (node (lf 1234000593027235859) (lf 139653010145376) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 105016045559963) (lf 121510733455565) (lf 3424553)) (node (lf 10537361557) (lf 141300197728441) (lf 136905372803303) (lf 3539301)) (node (lf 1035927981128999074) (lf 129207314768067) (lf 132507192074449) (lf 16107044871)) (node (lf 1482805) (lf 66526426882133) (lf 140754603065566) (lf 117659958689846))) (node (node (lf 6641530511650192507012) (lf 68723570810925) (lf 53332690034767) (lf 3522871)) (node (lf 1826967) (lf 5704818755) (lf 131407546245291) (lf 3449251)) (node (lf 6789194545579406164104) (lf 7449731143) (lf 2040021) (lf 16643981329)) (node (lf 105015642742935) (lf 66526963769369) (lf 141304224686305) (lf 136351925076026))))) (node (node (node (node (node (lf 1204357) (lf 117660629778496) (lf 1204357) (lf 1204357)) (lf 1515577) (lf 119311441764505) (lf 141303956119745)) (node (lf 47832447000599) (lf 106115557187741) (lf 69825364418639) (lf 3350935)) (node (lf 53330676293661) (lf 954873085387358340) (lf 129758144315562) (lf 3441021)) (node (lf 1400875) (lf 62128917192781) (lf 138555109834932) (lf 100065759117336))) (node (node (node (lf 73735) (lf 117661971955796) (lf 73735) (lf 73735)) (lf 35737953443865) (lf 9150562459341049888920) (lf 3547567)) (node (lf 84628054252200188107194376) (lf 9298023808193998979228) (lf 141302345490641) (lf 3490121)) (node (lf 93469629776035) (lf 126458200121538) (lf 1135039063399415980) (lf 13422862408)) (node (lf 11611234469) (lf 1531272257522401300) (lf 1153058409375531192) (lf 105564391079976))) (node (node (node (lf 1679493) (lf 123159932829786) (lf 1679493) (lf 1679493)) (lf 136901614280873) (lf 51133398294605) (lf 3162391)) (node (lf 12550627475) (lf 17114325179) (lf 196819964190790) (lf 3342685)) (node (lf 30239724216359) (lf 128107668971721) (lf 131957436268774) (lf 11274616839)) (node (lf 62126769446959) (lf 12617996333166656798742) (lf 17249050845) (lf 123157382692916))) (node (node (node (lf 1220629) (lf 138554169589866) (lf 1220629) (lf 1220629)) (lf 855787295844155546) (lf 123709890928845) (lf 3375413)) (node (lf 14832345237) (lf 9445602264933595545760) (lf 128108608430249) (lf 3506535)) (node (lf 10920724715757726105608) (lf 14027432139) (lf 141303419347121) (lf 11274616849)) (node (lf 1387141674136010772) (lf 66526426882121) (lf 141304359002361) (lf 138550679928886)))) (node (node (node (node (lf 1597587) (lf 131954281152576) (lf 1597587) (lf 1597587)) (lf 66524279136309) (lf 136903762043081) (lf 9482770504547611443392)) (node (lf 100615582834835) (lf 139100906021045) (lf 140202833862871) (lf 3506497)) (node (lf 15100813465) (lf 47833655337027) (lf 8389501035) (lf 3473791)) (node (lf 129204227498147) (lf 132505178579145) (lf 8120893496) (lf 116558433779736))) (node (node (node (lf 1122313) (lf 128657088397396) (lf 1122313) (lf 1122313)) (lf 101717107974313) (lf 122610379350219) (lf 3227913)) (node (lf 6789122479188201341064) (lf 35738356211759) (lf 9445746397716005191888) (lf 3375445)) (node (lf 3557105701) (lf 12101460469257547055112) (lf 1957999) (lf 14630821978)) (node (lf 12685025453) (lf 14564368581) (lf 1024059) (lf 123156577386536))) (node (node (node (lf 112161730035844) (lf 136354072559706) (lf 112161730035844) (lf 112161730035844)) (lf 136902151184537) (lf 68725987057749) (lf 3490073)) (node (lf 1286173) (lf 35738356162593) (lf 1612349146650951718) (lf 3490145)) (node (lf 56628540203047) (lf 8560262138234951729288) (lf 62129856946257) (lf 12885426183)) (node (lf 106114751766697) (lf 122060287959190) (lf 1153060608667254972) (lf 136351522422836))) (node (node (node (lf 46732801187861) (lf 139654083887216) (lf 46732801187861) (lf 46732801187861)) (lf 35738222026805) (lf 139103322218653) (lf 3506485)) (node (lf 1319063) (lf 1597507) (lf 136904835670185) (lf 3342703)) (node (lf 101716705222823) (lf 14027432133) (lf 9445818464107210014928) (lf 12885426193)) (node (lf 1499191) (lf 66526963769429) (lf 141304358969585) (lf 116560715481146)))) (node (node (node (node (lf 73733) (lf 116561655005256) (lf 73733) (lf 73733)) (lf 66524279136297) (lf 136904298930389) (lf 3195139)) (node (lf 118209782161559) (lf 106115557138589) (lf 14967070935) (lf 3391811)) (node (lf 123708011454617) (lf 56630687948871) (lf 139104396091627) (lf 1089553)) (node (lf 128654404575394) (lf 131955422757064) (lf 17249018089) (lf 126454038577176))) (node (node (node (lf 79791760605864921497911300) (lf 139652204838996) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 106115288719513) (lf 122060556427466) (lf 3260685)) (node (lf 7969822190145161576584) (lf 106115691405495) (lf 9445746397715736690848) (lf 3490133)) (node (lf 99517413531813) (lf 128107132035271) (lf 62129856897071) (lf 16107217008)) (node (lf 15906349229) (lf 14295802005) (lf 876635) (lf 139649252048936))) (node (node (node (lf 401425) (lf 128657893703776) (lf 401425) (lf 401425)) (lf 1531963) (lf 123709890977997) (lf 3391779)) (node (lf 6241361941) (lf 11806208974138999439392) (lf 127558852591782) (lf 3424613)) (node (lf 127005875298467) (lf 12175328519692063703115) (lf 1657386792661942320) (lf 14630469639)) (node (lf 105564995944616) (lf 1777753) (lf 141304358887615) (lf 105565330604086))) (node (node (lf 99516339658901) (lf 35738221977645) (lf 9298167940976408625308) (lf 3424567)) (node (lf 1564827) (lf 13624729795) (lf 1925227) (lf 3457393)) (node (lf 128105521160359) (lf 15906611405) (lf 9445818464106941382832) (lf 14630469649)) (node (lf 1396146674501730326) (lf 66526426865689) (lf 141304358904001) (lf 126456320278586)))) (node (node (node (node (lf 1122437) (lf 128656283091016) (lf 1122437) (lf 1122437)) (lf 66524816023605) (lf 136904298930377) (lf 3416479)) (node (lf 1253401) (lf 9298023808194401697964) (lf 12986944728738600517712) (lf 3375433)) (node (lf 1306066984232058915) (lf 127008023060679) (lf 139104127639725) (lf 12080685108)) (node (lf 4094042157) (lf 48933972254741) (lf 16711884985) (lf 139648178307096))) (node (node (node (lf 109962438189188) (lf 131955757547606) (lf 109962438189188) (lf 109962438189188)) (lf 136901614297241) (lf 122060489179290) (lf 3260687)) (node (lf 1270064576834273307) (lf 140200686117047) (lf 23891640356) (lf 3424599)) (node (lf 810742502202318980) (lf 128107132035269) (lf 132507192090855) (lf 16912523388)) (node (lf 4228243495) (lf 1540282755513507910) (lf 8389501021) (lf 109963242962996))) (node (node (node (lf 10134659219) (lf 136354877866086) (lf 10134659219) (lf 10134659219)) (lf 103916399583387) (lf 139103053766869) (lf 3457321)) (node (lf 12684861595) (lf 106115557105825) (lf 132506789404873) (lf 3359079)) (node (lf 126456052383911) (lf 119860459299010) (lf 132507192074417) (lf 16643981319)) (node (lf 31339638464533) (lf 48934106603545) (lf 140754603065534) (lf 119858981978166))) (node (node (lf 7822230220957683957892) (lf 68723570810909) (lf 69825498701915) (lf 3359035)) (node (lf 1827007) (lf 5704851525) (lf 130307900137643) (lf 3187075)) (node (lf 8560118009301034123428) (lf 7449862223) (lf 2039989) (lf 16912449553)) (node (lf 104465954168998) (lf 66526426767385) (lf 141304224686273) (lf 138550948364346))))) (node (node (node (node (node (lf 1335429) (lf 119859653066816) (lf 1335429) (lf 1335429)) (lf 35737953558581) (lf 123709622509769) (lf 141303419248833)) (node (lf 47832446984211) (lf 139101174472891) (lf 123710025195735) (lf 3375425)) (node (lf 53330676293657) (lf 954875284410613892) (lf 130857655943338) (lf 3359103)) (node (lf 10994736874783114616866) (lf 62128917192777) (lf 2039929) (lf 102264782405656))) (node (node (node (lf 188423) (lf 119860995244116) (lf 188423) (lf 188423)) (lf 66524816023593) (lf 9150593986187708924056) (lf 3383707)) (node (lf 119307817394327) (lf 1564735) (lf 141302345474265) (lf 3539273)) (node (lf 1351717) (lf 1646665) (lf 1080994218401956012) (lf 14227767301)) (node (lf 12684992683) (lf 1531274456545656852) (lf 1040509) (lf 116559507521576))) (node (node (node (lf 1417373) (lf 126458467762266) (lf 1417373) (lf 1417373)) (lf 136901614280857) (lf 68725718605909) (lf 3211543)) (node (lf 14698111123) (lf 17114325175) (lf 196819964190758) (lf 3375457)) (node (lf 56628003282983) (lf 8560262142083443769540) (lf 139654084813030) (lf 12080021511)) (node (lf 62125695672361) (lf 1540282755446259734) (lf 141304224522429) (lf 126455917625396))) (node (node (node (lf 46732801122323) (lf 139653681234026) (lf 46732801122323) (lf 46732801122323)) (lf 103366643761306) (lf 139103322218709) (lf 3391797)) (node (lf 14832607389) (lf 9445602264933595480224) (lf 136905372803273) (lf 3539303)) (node (lf 10920724719606218145800) (lf 13758980293) (lf 132507057660081) (lf 12080021521)) (node (lf 11363464596172608667668) (lf 48934106505241) (lf 141304359002353) (lf 139650191573046)))) (node (node (node (node (lf 1597603) (lf 136352327729216) (lf 1597603) (lf 1597603)) (lf 35737953558569) (lf 119311441666201) (lf 9482761497348356702400)) (node (lf 118207768879251) (lf 139100906021037) (lf 15101321431) (lf 3522881)) (node (lf 15101075617) (lf 47834058006599) (lf 8389533805) (lf 3506559)) (node (lf 129205167038635) (lf 132506252353741) (lf 8120893496) (lf 117657945423896))) (node (node (node (lf 40134926082057) (lf 131955623329876) (lf 40134926082057) (lf 40134926082057)) (lf 101717107974297) (lf 122610379350171) (lf 3178765)) (node (lf 7969714099905612644488) (lf 69823350956087) (lf 8302034753247350751392) (lf 3391829)) (node (lf 3557138469) (lf 12101460473106039078920) (lf 62129856929895) (lf 15033475168)) (node (lf 15906250925) (lf 14832804037) (lf 1040491) (lf 128654135607336))) (node (node (node (lf 1216014783430656006) (lf 138553095848026) (lf 1216014783430656006) (lf 1216014783430656006)) (lf 136901614182553) (lf 53332555767837) (lf 3522841)) (node (lf 2214830101) (lf 11806208975238779568176) (lf 131407143297191) (lf 3514795)) (node (lf 100616656707747) (lf 8560262142083443769480) (lf 62129856946225) (lf 13422362631)) (node (lf 132503030833321) (lf 118761685827734) (lf 2089087) (lf 138550545711156))) (node (node (node (lf 86321931657363) (lf 138555109113976) (lf 86321931657363) (lf 86321931657363)) (lf 68723839311931) (lf 9298167940976811344076) (lf 3522869)) (node (lf 1564833) (lf 1450199766641705027) (lf 1117024664621465800) (lf 3375473)) (node (lf 97318121824393) (lf 14832771277) (lf 9445818464107210014896) (lf 13422362641)) (node (lf 34638441930775) (lf 53332287332377) (lf 141304358969569) (lf 117660227125306)))) (node (node (node (node (lf 172037) (lf 117661166649416) (lf 172037) (lf 172037)) (lf 66524279136281) (lf 123709622493337) (lf 3219847)) (node (lf 14429642899) (lf 139101174472885) (lf 17114587355) (lf 3424579)) (node (lf 1335331) (lf 98531217785703672605851654) (lf 132507057873101) (lf 10201636888)) (node (lf 1417261) (lf 131956429430988) (lf 17249018073) (lf 128653061865496))) (node (node (node (lf 110512261243017) (lf 119861129461846) (lf 110512261243017) (lf 110512261243017)) (lf 136902151184567) (lf 122060556427418) (lf 3326221)) (node (lf 7969822190145161560200) (lf 12953575611) (lf 9445746396616225063072) (lf 3539285)) (node (lf 774711505958748292) (lf 114912455614601) (lf 69826572574767) (lf 16643981317)) (node (lf 8707709976289488486564) (lf 990910679573102740) (lf 876603) (lf 100067638165556))) (node (node (node (lf 663569) (lf 136354475212896) (lf 663569) (lf 663569)) (lf 11584834534455803985946) (lf 139103322218715) (lf 3375401)) (node (lf 6241624093) (lf 106115691421857) (lf 1071984270166769830) (lf 3457381)) (node (lf 100066833784994) (lf 129206375243971) (lf 1657386792527724592) (lf 15033171975)) (node (lf 131953275011240) (lf 53332287348821) (lf 141304358756543) (lf 109963377180726))) (node (node (lf 117108525703317) (lf 35738221977629) (lf 1826911) (lf 3473719)) (node (lf 1826971) (lf 111063963566275) (lf 13355938164705535279146) (lf 3482023)) (node (lf 128104447402121) (lf 8707854109071898132676) (lf 9445818463007429755056) (lf 15033171985)) (node (lf 11437260579666835849238) (lf 66526963769417) (lf 141304358772929) (lf 128655343566906)))) (node (node (node (node (lf 1220741) (lf 136352864600136) (lf 1220741) (lf 1220741)) (lf 31339638497305) (lf 123709622395033) (lf 3449251)) (node (lf 84628054252200188107210772) (lf 9298023808194401697948) (lf 12986944728738600517664) (lf 3408201)) (node (lf 11208532131) (lf 127008023044291) (lf 139104396091597) (lf 12214902838)) (node (lf 4094009381) (lf 51132995510293) (lf 141303956185305) (lf 98967321215016))) (node (node (node (lf 9887797121271134814212) (lf 136353804124246) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 106115288703145) (lf 1810525) (lf 3326223)) (node (lf 12550643867) (lf 17114341567) (lf 23891312676) (lf 3473751)) (node (lf 1368103) (lf 114912455598217) (lf 140203907735787) (lf 17046683653)) (node (lf 7449468967) (lf 12617996333166656798742) (lf 8389369917) (lf 116560312827956))) (node (node (node (lf 10403094675) (lf 138553901154406) (lf 10403094675) (lf 10403094675)) (lf 105015911211163) (lf 121510733455517) (lf 3506473)) (node (lf 14832345243) (lf 141300197728433) (lf 132506789404841) (lf 3408231)) (node (lf 126456052375714) (lf 128656552321218) (lf 141303419363537) (lf 16912449543)) (node (lf 1387141674337476644) (lf 53332287348809) (lf 140754602934462) (lf 123157516910646))) (node (node (lf 7822230220957885309060) (lf 95509714830349899919622172) (lf 53332690001999) (lf 3178813)) (node (lf 999903581619568790) (lf 5704884293) (lf 131407411765419) (lf 3219847)) (node (lf 8560118005452542083208) (lf 1712209) (lf 2072789) (lf 17046683665)) (node (lf 104465954168982) (lf 123709622509781) (lf 141304224555201) (lf 139650460008506))))) (node (node (node (node (node (lf 1597573) (lf 123158187999296) (lf 1597573) (lf 1597573)) (lf 31339772813353) (lf 136904298930391) (lf 9482770506747171700928)) (node (lf 10256632912558071889926) (lf 103916399665325) (lf 140202833862875) (lf 3408193)) (node (lf 15100813469) (lf 954875284611965060) (lf 1941613) (lf 3383707)) (node (lf 10994736881380318609451) (lf 101553901283135817486237712) (lf 991320) (lf 105563317338136))) (node (node (node (lf 319495) (lf 123159530176596) (lf 319495) (lf 319495)) (lf 66524816023577) (lf 1794139) (lf 3178761)) (node (lf 101715094446217) (lf 35738356244535) (lf 141302345474257) (lf 3162443)) (node (lf 3557072931) (lf 48933703852101) (lf 1135037413930401964) (lf 14228168788)) (node (lf 15906218155) (lf 12544200349672429617172) (lf 1024107) (lf 117659019165736))) (node (node (node (lf 1679517) (lf 128657491050586) (lf 1679517) (lf 1679517)) (lf 106115288604825) (lf 51133398294557) (lf 3375385)) (node (lf 14698373275) (lf 1581121) (lf 1612349146650951718) (lf 3408225)) (node (lf 56628540153895) (lf 7969930299079227113608) (lf 139654017663206) (lf 12214255623)) (node (lf 62126769446957) (lf 122609976533143) (lf 16980484285) (lf 128654940913716))) (node (node (node (lf 29139004497941) (lf 136355548954736) (lf 29139004497941) (lf 29139004497941)) (lf 104466155389082) (lf 123709890928797) (lf 3424565)) (node (lf 8117414157133615939732) (lf 9445602264933327044768) (lf 136905372803241) (lf 3391851)) (node (lf 10920724719606218129416) (lf 14832738507) (lf 141303419314385) (lf 12214255633)) (node (lf 12148056213) (lf 66526426882073) (lf 141304359002337) (lf 105565599039546)))) (node (node (node (node (lf 106663500726404) (lf 138551351017536) (lf 106663500726404) (lf 106663500726404)) (lf 35737953558553) (lf 136903762043033) (lf 3162371)) (node (lf 12282175639) (lf 139100906021021) (lf 17114603743) (lf 3547567)) (node (lf 106113677893785) (lf 56630687899719) (lf 7584194637) (lf 3539327)) (node (lf 129205167022243) (lf 132506252353737) (lf 8120893496) (lf 119856968712216))) (node (node (node (lf 79790579942186610048679940) (lf 136353669906516) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 136901614297269) (lf 121510733373595) (lf 3195149)) (node (lf 7969822190145161576596) (lf 69823216672815) (lf 9445746397716005191840) (lf 3424597)) (node (lf 95119098552483) (lf 128106595147973) (lf 69826572574823) (lf 15436128358)) (node (lf 12684992677) (lf 121510330671253) (lf 1040475) (lf 136350717116456))) (node (node (node (lf 139273) (lf 139652607492186) (lf 139273) (lf 139273)) (lf 9150449853405433594024) (lf 105181121531399715726917660) (lf 3162395)) (node (lf 6241394717) (lf 11806208975238779568160) (lf 130857454854342) (lf 3375461)) (node (lf 127004935774371) (lf 8560262142083443753096) (lf 1657386792662171728) (lf 14227767303)) (node (lf 132504104607917) (lf 999917878962077846) (lf 1720444884026638398) (lf 139650057355316))) (node (node (node (lf 99516071190675) (lf 139654620758136) (lf 99516071190675) (lf 99516071190675)) (lf 33539064504349) (lf 8265136760400524181660) (lf 3359031)) (node (lf 1826977) (lf 13356277955) (lf 1117024664621465768) (lf 3408241)) (node (lf 128104984289447) (lf 15906513101) (lf 8892402629997261095088) (lf 14227767313)) (node (lf 1396149973103861798) (lf 66526426865737) (lf 141304358969537) (lf 119859250413626)))) (node (node (node (node (lf 303109) (lf 119860189937736) (lf 303109) (lf 303109)) (lf 35737953542185) (lf 119311307448473) (lf 3227907)) (node (lf 118209782145171) (lf 139101174472877) (lf 17114587351) (lf 3490115)) (node (lf 2617548835) (lf 118210990497987) (lf 132507057873069) (lf 11275378728)) (node (lf 3020251173) (lf 131956429430984) (lf 17249018041) (lf 136349643374616))) (node (node (node (lf 92369178402948) (lf 123159664394326) (lf 92369178402948) (lf 92369178402948)) (lf 101717107875993) (lf 999920078253801626) (lf 3162383)) (node (lf 1269787) (lf 140200686117051) (lf 7315431461) (lf 3359063)) (node (lf 810740302977712260) (lf 128107668906183) (lf 69826438291535) (lf 16644087928)) (node (lf 3288719399) (lf 1761367) (lf 745531) (lf 102266661453876))) (node (node (node (lf 1812127763) (lf 138553498501216) (lf 1812127763) (lf 1812127763)) (lf 105016045559979) (lf 123709890977949) (lf 3408169)) (node (lf 10805813403) (lf 106115557171377) (lf 130857387475110) (lf 3506533)) (node (lf 126455112851618) (lf 129207314784459) (lf 141303419363561) (lf 15435874311)) (node (lf 131954281685164) (lf 48934106603593) (lf 140203773386943) (lf 116560447045686))) (node (node (lf 117110136316053) (lf 68723839311925) (lf 53332690034775) (lf 3506487)) (node (lf 1564823) (lf 1613893) (lf 131407546245323) (lf 3252619)) (node (lf 101716705222793) (lf 5436465223) (lf 2072825) (lf 16107044881)) (node (lf 105015777091735) (lf 53332287234073) (lf 141304224751809) (lf 131953878499386)))) (node (node (node (node (lf 1351813) (lf 138551887888456) (lf 1351813) (lf 1351813)) (lf 66524279119913) (lf 136904298930329) (lf 3482023)) (node (lf 84628054252196339615170568) (lf 9298023808194401632412) (lf 12986944728738332016672) (lf 3424585)) (node (lf 11476967587) (lf 117661167575234) (lf 139104396091565) (lf 12483338298)) (node (lf 7315234853) (lf 1531274456747122756) (lf 141303956054201) (lf 100066832859176))) (node (node (node (lf 1286277) (lf 138552827412566) (lf 1286277) (lf 1286277)) (lf 136902151184565) (lf 53332555817045) (lf 3391763)) (node (lf 14698127515) (lf 12819325111) (lf 195720318058532) (lf 3490135)) (node (lf 30239321546787) (lf 128107668906181) (lf 140203907735783) (lf 17046741118)) (node (lf 7449600047) (lf 1540282755513507862) (lf 1711436585126035516) (lf 117659824472116))) (node (node (node (lf 10403111059) (lf 139653412798566) (lf 10403111059) (lf 10403111059)) (lf 104466222637226) (lf 139103053766861) (lf 3522857)) (node (lf 14832378013) (lf 7121298999747529801888) (lf 136904835915977) (lf 3424615)) (node (lf 1384489) (lf 6241755205) (lf 141303419347177) (lf 17046683655)) (node (lf 1387141674337476628) (lf 66526963769431) (lf 1153061708313116862) (lf 128655075131446))) (node (node (lf 1237015) (lf 106115557187765) (lf 69825498701911) (lf 3277117)) (node (lf 1318945) (lf 112713432342723) (lf 130857723322570) (lf 3391869)) (node (lf 8560118009301034123400) (lf 62128917192783) (lf 2072757) (lf 92369177608216)) (node (lf 101167352037526) (lf 119311441764553) (lf 141303956250849) (lf 109964048269376))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20bc41e83d510a9 0xfac1ec883690e7 0x208c1ef882690eb 0x1ee2439c87310ea) (w 0x1ed243ac20b0422 0x21de43a87d30436 0x21e63ea83e30fb1 0x21ee1ef83e31031)) (q (w 0x21ec41b83f51029 0x21f610d87d290f7 0x1f0a2c7c2110b1d 0x21fe2c4821b0afe) (w 0x13fa440c0930799 0x1874381488385e2 0x221e31c804c910b 0x13430986fd0c71))) (q (q (w 0x5240a586138002 0x22262e185dc8dfb 0x17a42c4821b100d 0x15fc3e1857710aa) (w 0x223613f82609117 0x223e28d85190095 0x176a448c6db0985 0x8442c448938bc6)) (q (w 0x225e2f185d8912b 0x18b244cc7070cdd 0x226e01e860f0df6 0xd64281489d8002) (w 0x183e3078000913f 0x1f0c450c21b0b11 0xf430a862e9147 0x12a317c6390c2b)))) (q (q (q (w 0x215c421828d06ae 0x18e639685a50b5e 0x228442a85e30bb9 0xa2c40387c301ea) (w 0x16bc42c8259050a 0x229642185a910ae 0x2294453c0f304bd 0x6cc1b4804a914b)) (q (w 0x2292454c5010a0a 0xa3c13248a5818e 0x18e2455c503111e 0x18e62d28857051e) (w 0x169442b88ab04ca 0x223a455c8a50e5a 0xb0c13348ad851e 0x22964558859114a))) (q (q (w 0x10e2455c45f0095 0xa3c02588af88be 0x16942d788571086 0x229412d818d0e5a) (w 0x4096889a9163 0x22ce31286aa9137 0xbec1eb8891073e 0x19940ef4891861e)) (q (w 0x228442a461b8c36 0xa2c40387c30aee 0x125421d48b5850a 0x22d442b85a91086) (w 0x229412d88b110b2 0x22bc230804a9163 0x125442c85a510ae 0x982457c72d0872))))) (q (q (q (q (w 0x22c413048b58bae 0x21541028588916f 0x201c2bf85770f86 0x22dc16082b70fba) (w 0x16bc2d4885910ae 0x22940c688af1086 0x17062e084fe915f 0x21ca45bc2c304c1)) (q (w 0x216245cc3d30792 0x10ec42185af116e 0x1762457c8b1115e 0x3d444448b78b86) (w 0x22ee45288af04ba 0x13e4445c88b0b95 0x13e645d88a51162 0x97427c85c10bb5))) (q (q (w 0x13fa12ec8a5115e 0x31c42144f986e6 0x97442b85a90b83 0x16bc2e0425d915e) (w 0x976457825d10b2 0x7c22e0c8b30d6d 0x187c36a48af8106 0x210c24a85d89163)) (q (w 0x22ce2d285a910b2 0x95c31c85db10b1 0x13ec45988570b96 0x95e452825d09fa) (w 0x10d2459c2b504c1 0x125400788bb8192 0x16a442c884306b2 0x22940c7872d0b4a)))) (q (q (q (w 0x3ec21a48bd84ba 0x39413048bf84c2 0x12c45e80c90586 0x210c1ac8357001e) (w 0x1cb42d285a910b2 0x974452818f031a 0x12c06e8260917b 0x9740c6872d06ce)) (q (w 0x21fc42a48c1914a 0xb0c460487f8bc6 0x229412e84fb1116 0x95a445c8bd10ae) (w 0xd9c142880710fe 0x215c445828f0096 0x9740c6872d117a 0x118445f4257914a))) (q (q (w 0xd5c007804b0192 0x16bc31c884306b2 0x22940c7818d0e5a 0x97645e885704ba) (w 0x18e616184970bc1 0x95e12e825710b1 0x19d412ec6f50dc1 0x222e04286fc90ff)) (q (w 0x982452c5e50bb1 0x214c2d98843018e 0xa2c45148bd84ae 0x95c42985a710ae) (w 0x201c2f18855117a 0x169c42b85dd0bd2 0x95c42985ad10b2 0x214c2d688590586)))))) (q (q (q (q (q (w 0x125442148a384ae 0x16b442c88a30b66 0x195212bc25710a6 0x13140b086db0e0e) (w 0x8140e481470256 0x22f62f585d89147 0xf2a460c18f0a09 0xbec25e48c38802)) (q (w 0x231e38386da918b 0xdec26148c98cc6 0x1a8a1bdc3130776 0x189433d48cb8c42) (w 0x233624883d08cf7 0x12f4467c8b10cd1 0x234e38086ac91a3 0x1b3433548d58d3a))) (q (q (w 0x23660f086b311af 0x236e36a86f50d61 0x188435948dd8746 0x1c0433281e091bf) (w 0x238e14b804a91c3 0x10d2336c6230cd9 0xd6421d48e588a2 0x23a624983d091cf)) (q (w 0x23ae1fe848b0795 0x198a476c2b71119 0x19540b148ef9132 0x1bfa478c66f0c4a) (w 0x187c32d46ff8e02 0xa2e14582608cb7 0x12ea479c1d105cd 0xa1413048f58a1a)))) (q (q (q (w 0x193e37d864e91ef 0x23e633787070d09 0x12a47dc6cd0c95 0x1c0436848fd8a3e) (w 0x23fe24283ca8da3 0x9f2332c7010cc9 0x1994343467d8cfa 0x240e18484c29203)) (q (w 0x133a482c61d0d91 0xb0413049078636 0x242e0a884d09213 0x1312486c2b303f9) (w 0x14bc261490f8a5e 0x244e44286ae9223 0x23f2442c8850ccd 0x14742ba48fd8a3a))) (q (q (w 0x6400b84bc8a3b 0x189436784bc922b 0x19640b346258e0a 0x188c32f46598c3a) (w 0x1c1606482668cbf 0x1b1a34fc9050d3d 0x18f2356c6ad0e02 0x130a30cc04d0c32)) (q (w 0x1ba4340463d861e 0x231c367463b8c76 0x1ade38386b68d03 0x1aea482c5c10775) (w 0x14f445e49178df2 0x12fc2dd83a49233 0x15e42bb87250e72 0x1b5400c8017002a))))) (q (q (q (q (w 0x188435986690c3e 0x1b5425e44bf8cd6 0xe922ddc6b10c3e 0x78c2de861f0d62) (w 0x12fc39287390daa 0x1c642bc8577122a 0x6400b80150af6 0x4f426840158e6a)) (q (w 0xb460dc82d083c7 0x135a1d2c13d03dd 0x1bd435044bf8612 0x18860a681fe8b7b) (w 0x161a350c3eb0b0d 0xf4c2c346d587b2 0x1c9610185888e33 0x161a48ac20b0b19))) (q (q (w 0x86c2c5491b87be 0x247e1f18586923b 0x2ca490c41d0965 0x1772491c2470226) (w 0x118445549258576 0x3ac07b82e49157 0xf2c19883d0924f 0x87401680a29253)) (q (w 0x24b61b883049257 0xdcc025846b0a4d 0x24be15e85dc8a4f 0x24c6088846b095d) (w 0x5fa471c29911c5 0x11414d493382a2 0xd94182429b853a 0x1bec353429d85e2)))) (q (q (q (w 0x24d646784ba8d4f 0x24de25c88db073d 0x1a40ef493985f6 0x24f618783ba9277) (w 0x12e2307c6110c1d 0xbec25c461191ba 0x250603483a0927f 0x23124a1c2210b15)) (q (w 0x18b401e49458256 0x251e284893e8c5b 0xe8a4a4c26b059d 0x664169494b80d2) (w 0x18bc026419d833a 0x404033809c8c5f 0x40628484b880cf 0x19be33787070c8d))) (q (q (w 0x13224a6c2fd0971 0x80c2c8494f828e 0x254e15381f092a3 0x12ea4aac3850aa9) (w 0x1a3230ec61d0da6 0x89c2c646238c46 0x255e1ae843a8d1b 0x198a4acc52b0bb1)) (q (w 0x11dc24d495b8d6e 0x257e17d839e92bb 0x1a41df895b03bd 0xf642c5495b8106) (w 0x258e04183be92c3 0x259617b812b0979 0xe7a482c9050741 0xbec4b3c3bb0b82))))))) (q (q (q (q (q (q (w 0x1b3433b4969861e 0xfcc346496b8d7e 0x25b604980b28d1b 0x2ca4b7c3f30b15) (w 0x23124b8c0930466 0x25ce09581dd119e 0x19ca36fc6f90dbd 0xe1424d46738df2)) (q (w 0x25de03481e092eb 0x1b8430f867503dd 0x25e609584ba8c3f 0x161a4bdc52b0bb5) (w 0x14b4261497d87ea 0x25fe09581dc8a5b 0x1b124c0c54509fd 0x14342df46c58d6e))) (q (q (w 0x2c06489569307 0x1b2e36686ca92af 0x130a4c2c5e91249 0xeec35e86f50dc2) (w 0x7ba4c3c30f0dc3 0x7c24c4c1f11116 0x83c4b182ad12d6 0x235c0ef498b8106)) (q (w 0xfbc2c346b38d66 0x26361c2832891af 0x1bd4379498f861e 0x1bd629584fe8de7) (w 0x1af24bac3dd12e9 0x14fc2ec499184ba 0x17c13049938bca 0x265617d83a680bf)))) (q (q (q (w 0x24fa4cbc3f30b0d 0x15042ec493f8a1a 0x19e634786789333 0x12e2369c6f90da5) (w 0x1be4357499b91b6 0x26760e485548d5f 0xca44cfc8d5073d 0xe1418789a185f6)) (q (w 0x16ee2dd839e9347 0x7724d2c8730b0d 0x1b824d3c12904e6 0x1a0425c49a988ee) (w 0xbc41ae46818986 0x26b618786809357 0x18da4d7c8cf03b9 0x26bc4bc46378df6))) (q (q (w 0x125c2ee49b18256 0x26d616285dc9367 0x26de09582fb0b75 0x130a4afc3e912bd) (w 0x1b8c261461f8c3e 0x211a351c6a30d9a 0xfa449b49b98b6e 0xa9c0f7493785f6)) (q (w 0x26f604781fc9377 0xf541cf49bf8572 0x127c1bb83ba9383 0x11ac025437788fa) (w 0xf941e049c388d2 0x54c10049c58106 0x271e0a881fa82a7 0x20c44e4c5a51065))))) (q (q (q (q (w 0x17de2fb85ef1397 0x16944e6c5771061 0x12429149cf9066 0x36c45445218a42) (w 0x20c2291c26704be 0x11fc1df49d18b4a 0x275623a83be93a7 0x1ea4ebc0f90bb9)) (q (w 0x1e2a4ecc27f0506 0x26441183e7137e 0x276e118890d0b0e 0x168a4eec5ef13ad) (w 0x278630189df89d6 0xf841f288271026 0x17dc2d149e387a6 0x1be435d83be93cb))) (q (q (w 0x20bc4ee89ce8d77 0x273e118890d13b6 0x248a4edc5a71055 0x21cc1f3878b006a) (w 0x2776417882307a6 0x208c275840b13c9 0x279e2d4882493cb 0x16224f4c4910bc1)) (q (w 0x27b63c589eb842a 0x279441788230122 0x16224f2c9cf0fae 0x27c63de89ef8416) (w 0x2ca4f9c8310afe 0x103401a89f58212 0x97a4f2c9e51046 0x27b43eb49f7831e)))) (q (q (q (w 0x17dc4f6c82f139e 0x102c2d149f993ca 0x27e44f689fb89d6 0xac24f2c82313ca) (w 0x14c4299804d0c76 0x103404883cc8563 0x4f40f9463b8636 0x27e6078826093db)) (q (w 0x3bc17342dd85ba 0x27fe2fa89a493fb 0x280641783b71349 0x20ba501c52b0bc1) (w 0x27941db85ef13fe 0x6bc0d1825e93ff 0x6040bf811d0272 0x278c2bd878b006a))) (q (q (w 0x3ac16f4a058e4e 0x16c4ec4a07850a 0x20cc50389d093b3 0x161a16ec2dd13fe) (w 0x17dc41789dd93ba 0xb7616e89e5076e 0x4f40ee88ef03e5 0x27fe0c0817f024a)) (q (w 0x281e01a84210165 0x2aa504c12104bd 0x47c09c4a0b806a 0x13ac21085a2941b) (w 0x2d44ec82e2941f 0x1c9c500841d0226 0xb74507803513ca 0xedc507882f13ba)))))) (q (q (q (q (q (w 0x27b24ecc2dd13ca 0x2834366817b0cee 0x3a405082670c96 0x13ac50289ff0056) (w 0xa0413480830e4e 0x1ef410482e701fe 0x1f5c3c582e104fe 0xf9c2c6417b939e)) (q (w 0x1ef4104817b105e 0x1e2c16e82e104fe 0x273c3eb89e513b2 0x154435d86f082f7) (w 0x176c2ee852b08ea 0x20c428685a51066 0x20c16e89e30aee 0x7044e787d713ca))) (q (q (w 0x16320e0c1d1105a 0x70441783e7042a 0x27944ec878b02f6 0x20ba0bdc9cf0fae) (w 0x5ec10182490b12 0x70624283c882f7 0x20c44e485f71365 0xc9c37042dd8aee)) (q (w 0x1bb42a78475061e 0x1a0426186db0e0e 0x14342ed85dd0a56 0xc9e18785771062) (w 0xc9c414854113b5 0xc9e2ed85771062 0xc9c41681d113f9 0x9240bd88130bba)))) (q (q (q (w 0x27242fb82dd1046 0x15ca16ec5771062 0x15d2193c56d06de 0x1104412436f8952) (w 0x17de4be88268953 0x20bc0bd88130bea 0x17da325c9c905ba 0x204c32588310bfa)) (q (w 0x17de16e882f02f6 0xfec11e89430f79 0x250a11ec2470f16 0x6f40f743fb87f6) (w 0x3a417141bf837e 0x17de2fb827f111a 0x192e23a837d093d 0x27c235dc48b0bb9))) (q (q (w 0x1f5c16e882f0bee 0x11d42ee45f7939e 0x204c11e85f68db7 0x5ee16e882f02f6) (w 0x97a026c6370099 0x145c025423d831a 0xe3425842dd8a2a 0x18de2d6882a8bef)) (q (w 0x1b9a376c0f504c1 0x1be433346e78e02 0x13ee27d84388ccf 0x22ba378c0350169) (w 0xadc4e448298412 0x27364e689c982f6 0xacc3eb89c913e5 0x5ee4e6882f02f6))))) (q (q (q (q (w 0x2ca4e4c10f05d1 0x12415149cd806a 0xb3a4e7c0e508e6 0x75a4ecc1050432) (w 0x8414e49db8342 0x26ae1b289aa853b 0x4d209bc01f026d 0x7c09c4135803e)) (q (w 0xc1e01083068273 0xc12180c0210601 0x7c09d43058042 0x1f600e807c8277) (w 0x1e203dc01d00f5 0x841814079803a 0x24b6010892c8607 0xca4eec1a31419))) (q (q (w 0x1541c340338026 0xbe009802e870f 0xc52018c0130061 0x9404343158052) (w 0x278e1ef891c810f 0x26fa498c5fd1261 0x93450349bf8466 0x27b61268a0e93cb)) (q (w 0x25ba033c21900cd 0x9c37e49f18442 0x222e012888a8dfb 0x2158c52f0561) (w 0x18cc01e40018c2e 0x18c6318803c8c2f 0x16201ec6350079 0x18fc02c46338c82)))) (q (q (q (w 0x46e329811a80b3 0xbb231ac69105d9 0x1a54176463f8d2e 0xbb634982ec8c83) (w 0x18fa329c6cd0d7d 0x1a3c326463f8d9a 0x18ce34786328c9b 0x16231ac7070c69)) (q (w 0x1c0408d40598e02 0xbb638082ec8237 0x190a320c6f90c81 0x1bec33046438df6) (w 0x18ae37b862a8cc3 0x185a000c6f70001 0x1a0c01e46178dd2 0xce0118032807b))) (q (q (w 0xc2017c023005d 0x13c01940318046 0xbe027802e8067 0xe2018c04f0061) (w 0x6c01b40398036 0xee00d803a806f 0x23da027c01f13b9 0x1cac00746838566)) (q (w 0x1a4638f800e8d1f 0x3a349c717001d 0x1c5400746958e5e 0x1afe38d800e8d2f) (w 0x3a366c723001d 0x1cdc00746e98e7e 0x1be6396800e8def 0x3a37dc73b001d)))))))) (q (q (q (q (q (q (q (w 0x1c9c00747018e42 0x1cae394800e8e0f 0x25a239dc733001d 0x23e4166496987ae) (w 0xa9c106814703de 0x41411182d291f3 0x13fc0d385048447 0x25fe10b897e834f)) (q (w 0x1f0c3df83df0f95 0x20f41f0879693bb 0x110437c49f390aa 0xf7c39544418d1e) (w 0xfe43c649ff8df2 0x6842804a0187be 0x16a42d587ee940b 0x283604b81fc940f))) (q (q (w 0x280441b83e70f21 0x1e3c04187da9403 0x27ce50089f2941f 0xefc4b5c96b03e5) (w 0x284e2d287fc9423 0x157c27f4a158b56 0x169c4234a178aae 0x169c3fa4a198b52)) (q (w 0xb7427f4a1b8b56 0x287e2d38838943b 0x1fba510c18f0a45 0x25fa511c5b10b5e) (w 0x82c3cf497f84d6 0x87c3da479f8f3a 0x16243cfc79f0426 0x1e8c10f87b8944b)))) (q (q (q (w 0x89410d879c944f 0xbf41cf4a27944e 0x16dc4274a298892 0x23e60e488f89457) (w 0xb32516c21f0b11 0x204a517c1c9042e 0x2062518c3d507ba 0x28c6518882707ae)) (q (w 0x28ce1dd86c512e9 0x7f251ac6ad073d 0x7241664a378126 0x28ee10f858a9473) (w 0x184a1c0c3810935 0xf2a0a0c1450282 0x28fe2018a3d8126 0x230a520ca270b11))) (q (q (w 0xfb44a048c380fe 0xe141fb849a9487 0xe062248380948b 0x291e03488d91485) (w 0x1852477c8ef12fd 0x133a524c44d0892 0xe0c2a74a4b8a76 0xb4196454f8a1e)) (q (w 0x293e07782e4949b 0x21c4528c57d1065 0x1ac0ef4a538b62 0x1402137c26f14ab) (w 0x24040ef4a578316 0xe824ecc06913b2 0xfac2c54a5987aa 0x292417e83a694b7))))) (q (q (q (q (w 0xe9e02688870c5a 0x6e60dc81bd02c1 0x27620dec6b30741 0x87c52d4a5d84d6) (w 0x21ba52fc5b10f66 0x294c2d88a5f0aee 0x297e090819094a7 0x294c530c5b110e1)) (q (w 0x298e2d8885894a7 0xc6c26b4a5394a6 0x241e26d890694cb 0x294c533c5b10f9d) (w 0x29a603283a094a7 0x294e52982531429 0x1d3a535c0930161 0x73c2ba4a6d8af2))) (q (q (w 0x29c61fc894294df 0x12a202bc0570171 0xf7c42040b98896 0x29ce1b183908953) (w 0xfac4398a3d0f2d 0x29244434a7587a6 0x36402e807894ef 0x9c095816280bb)) (q (w 0x3d421c40798046 0x29ee016832a94f3 0x113453ec06b0741 0x29e653c843294ff) (w 0x2a06177832f0601 0x2972517c26b145d 0x1adc34d4a5d8432 0x221644281de9507)))) (q (q (q (w 0x1272542c6ff0ce1 0xca2543c10301a6 0x18ac3184a839506 0x2a2e18783289513) (w 0x2a3617883650601 0xeea547c40d1479 0x9ac51c4a9187aa 0x87c10b880c9473)) (q (w 0x110e221839e9527 0xc2354c03d0d51 0x25c254ac04d0c4e 0x58254bc1130812) (w 0x86449d4a998a9a 0x2a6e08984ae9277 0x61202bc64f00ad 0x15c208cc119032e))) (q (q (w 0xe3425a4185839e 0x193e29d84d0832f 0x21b254ec1130169 0x8e40be4a9f8b12) (w 0x49c44d4aa182a2 0x3941b3804a9137 0x1fc2551c4350876 0x2a9e2d58aa584ae)) (q (w 0x12b2554c12b0c39 0xac40f74aab81d2 0x9dc4638899098a 0x25e44d881470d9e) (w 0x9840d282668563 0x186e30d8670955b 0xf6c4a04aaf83e2 0x2ace17783229563)))))) (q (q (q (q (q (w 0xf6c03486b30745 0x2ade21f8a42956b 0x184a55cc5b310c9 0xd3a55dc3110626) (w 0xb2c0fa4abd89ca 0x193433c81650142 0x271435e86c10cb6 0x51c041830f005a)) (q (w 0x5964c884c88143 0x4b425d41f58782 0x264607685dc8597 0x1c7a55fc08f0155) (w 0x17045214ac18b62 0x1c7a561c3d512c6 0x169439f4ac58b56 0xbf417c889c958f))) (q (q (w 0x2b2e2d8873e9593 0x1772398c5a70e61 0x176a566c2b70bde 0x1ab424e4acf8a82) (w 0x2b461ea81051282 0x2b4e05a80eb0161 0x1cfa56ac5b70e3d 0x1a241664ad78b5e)) (q (w 0x187609581c90c3a 0x256a56cc3db1315 0xbec55a495b87b6 0x2b6e2d586fa956b) (w 0x25ca56ec5ed158d 0x3c447f4adf84ee 0x29aa570c485086a 0x602571c01d0036)))) (q (q (q (w 0x10400d801f03ae 0x2b9e2d286fa95cb 0x1caa574c1d10301 0x3bc4c84aeb95c6) (w 0x3ec07a82629323 0x2bbe1c7834e95db 0x2ba600d801f15d1 0x1bda578c11305cd)) (q (w 0xab40f74af38b12 0x2bde2d4868e95eb 0xc00280070df6 0x2bee2d486fa95f3) (w 0x177257ec47712e9 0x10341e54aff890e 0x35406883a09603 0x33c06683a081ab))) (q (q (w 0x1762066c0d5059e 0x17a449740cf8bce 0x2c0e142825e81ab 0x7400d824b0155) (w 0x1c9c2208ac2960b 0x15ec2bc86fb0d7e 0x1ca458286970aee 0x125c07c80ef0e5a)) (q (w 0x177423a848f092a 0x1c00280030bde 0x27fc2c54441857a 0x1400185f5160b) (w 0x2c1e1db820b000e 0x2c1c2ee848f1609 0x110437b820b057a 0xedc00380050006))))) (q (q (q (q (w 0x2c1e24785dc960b 0x2c2e15e8b098bea 0x10d2586c4fd04cd 0x12542194b0f818e) (w 0x2c4e24a85dc9623 0x10ea582cb050e39 0x1a44586c0c7161a 0x1c00280030b56)) (q (w 0x17a437d873115ee 0x2c1439584970bba 0x1c0028003057a 0x160435087268e63) (w 0x110437b872d0e36 0x2c2400380050006 0x110638e82bd0e62 0xadc2f48adb0e3d))) (q (q (w 0xc00385e10bb2 0x176a398c441000a 0x11042f48b05857a 0x1cc424a8af88883) (w 0x6c54e44418882 0x1a45574731803a 0x2ad43914a9d8106 0x107c20d87290d2e)) (q (w 0x1c0028003080e 0x2be61258730956b 0x1c002857d0e0d 0xc2c3094b098006) (w 0x184e4f7871c8617 0x9f613e86170cfd 0x6c1c78405069d 0x91c398467f8042)))) (q (q (q (w 0x2c5e0aa84d0962b 0x1c6c58cc57f15cd 0x1c00280030c26 0x2ba258dc4410e7e) (w 0x13942d14ae989ce 0x107c57c4b1d8c02 0x11062208ac695f3 0x110458fc5770df5)) (q (w 0x140018b1b0e6e 0xfc44ca4441800e 0x19fe272867e932b 0x265436689830e66) (w 0x1c0c00380050006 0x77c335866711be 0x9dc38e820500d2 0x1400385770df6))) (q (q (w 0x265622087210006 0x1bec2228ae10d1d 0x1c9c4ca843d0aee 0x1400184070af2) (w 0x17b42574995800e 0xab421e80ff0e7e 0x23ec0f88941013a 0x198c335889911be)) (q (w 0x2ad44ad81df08ea 0x1c9c13b806907b6 0xc2bb85790df6 0x1c841028007000a) (w 0x265439480830882 0x1acc4a049958e3a 0x1c1a359c06907b6 0xfb40de49418af2))))))) (q (q (q (q (q (q (w 0x2ad613b80690896 0x1cb42bb86fb1282 0x1c0028003132a 0x1c742208721040a) (w 0x265453886f6932b 0x2b8600380050006 0x14001857d15f5 0xf4c4a14b1b800e)) (q (w 0x2c6c3478451076a 0x265437b8021003a 0x1cb400380050006 0x25bc3934ae195c2) (w 0x8144ca86f715c2 0x1c22087210e3a 0xed24b7c003000a 0x2b4a4cac021003a))) (q (q (w 0x2bda569c01d0036 0x1bec4ca8ae188a2 0xc1cc84151612 0x25bc38a8007000a) (w 0x6c2748aee95ef 0x8142c54aef8042 0x1c7458dc4410e42 0x1bdc57b872707b2)) (q (w 0x2bde00380050006 0x2522590c2610d21 0xeea4a4c205054e 0x1762186c483061a) (w 0x9d452a44838be2 0x2b9c2bb8af694ab 0x2c8e00380050006 0x121c592c2c30bb9)))) (q (q (q (w 0x16ac2d486910d1e 0x1c00280030df6 0x2bdc591873f0bda 0x1bda57bcaf70aee) (w 0x1c00285770c26 0xfbc2c546138006 0x1a3c04888fe9647 0x25bc38a84090b52)) (q (w 0x2bdc39586130df6 0x184e0018007000a 0x103c57bc58b0ded 0x2a240174b2787a6) (w 0x2ca61e38346805f 0x2cae13085e30545 0x2b9a596c4dd09a1 0x1c00280030aee))) (q (q (w 0x2b407783ca95cf 0x7400d8403165f 0x6c00e8b2e9663 0x2cbe4b787150122) (w 0xb3c4a482691641 0x81400380050006 0xb3e22087210e3a 0x98415185e315e5)) (q (w 0xfc00380050006 0x14f430649498082 0xc5938b2e9643 0x1c741028007000a) (w 0x25bc38a84410e42 0xc2bb8ada964f 0x278c39b8007000a 0x110439086130e5a))))) (q (q (q (q (w 0x1bea56dcb270e52 0x3a41674b2f8afa 0x2cd607f80ed1667 0xc37b83df1635) (w 0x184c3968007000a 0x2c6e38e8b270e52 0xb32319c0650c65 0x66613981dd0332)) (q (w 0x7c403f8b350159 0x1c84102801d0036 0x1c744b787150882 0x3a45958990966b) (w 0x2646020803f01da 0x2cae056859b0155 0x3e407889490bb9 0x1c8438e820503b2))) (q (q (w 0x1456d86910882 0x6c5958003000e 0x26444b78715003a 0x1456d86911636) (w 0x11040ec8003000e 0x26461c285529293 0xb0c4a44b2b8392 0x140018adb0d22)) (q (w 0x14bc30f4949800e 0x1a5439d830f028e 0x93c2d084d50ae6 0x1c002800302be) (w 0x2c9c394820503b2 0x1c744a4873f055a 0x2c6a30fc4410e42 0xe4430f8717049a)))) (q (q (q (w 0x1c0218325063e 0x2c9c309896f0e2a 0xc2108af68087 0x1c541028007000a) (w 0x1104390871d12de 0x10c391461f87a6 0x50c31740438c3e 0x29540f7830d0702)) (q (w 0x19cc48b86cb134e 0x173c384870d0cce 0x1c9c34980430a56 0x2c6c20c824d0b3e) (w 0x44001861f0e46 0x1c4c3888007000a 0xab4396847f040a 0x1ca438e89490e7e))) (q (q (w 0x11043908613164e 0x3dc05683d30156 0x25bc38a801b003a 0x93457b404381da) (w 0xc02181d30287 0x8140208007000a 0x2ac22087210e3a 0x7407b80ad07a6)) (q (w 0x3b44b787150036 0x10c0a181548087 0x3b405680ab07a6 0x1c002800301ee) (w 0x1c54102801d0036 0x1104390871d12de 0xc2426781588087 0x1cdc1dd824d0b42)))))) (q (q (q (q (q (w 0x1c242e789e30a56 0x7bc33b86730ca6 0x1c541028005027a 0x1c8438e82ad12de) (w 0x252439f847f0882 0x2c9c39486130e5a 0x14ac26a414387a6 0xeec2e7872f0612)) (q (w 0x19cc3298709127a 0x18942e741598cee 0xbec09584d10a56 0x5640f781470e5e) (w 0x168439387230d26 0xc20c8421049a 0x1c541028007000a 0x1c8438e82ad12de))) (q (q (w 0x252439f847f0882 0x2c9c39486130e5a 0xc57b814307a6 0x1c741028007000a) (w 0x50e1e984410e42 0xc2a0acc0ff1665 0x77418683bb022e 0x9a43448667122e)) (q (w 0x1a440df8261059e 0x4400185b10b9e 0x1c4c3888007000a 0x1c8c1e9804308fe) (w 0x1cb44f187370842 0x3a407f808503de 0xab40f8807f0156 0x1c8410289490e7e)))) (q (q (q (w 0x6c38e8b270e52 0x50c00e896f0e2a 0xb3a08bc4410c26 0x3a408b870f0c46) (w 0x7c403f80ab01fe 0xab4102801d0036 0x50c4a4873f0086 0x25bc38a84410e42)) (q (w 0x3fc16841178e3a 0x1fc30a80ab110e 0xc341c081990b9e 0x1a2438480cd077e) (w 0x234c33286530d96 0x45c33886770ce6 0x106421087270e46 0xf4c0a189e30e6e))) (q (q (w 0x1c4400e801b0022 0x25bc38a82050e26 0x1104390871d055a 0x1cb44a4873f08fe) (w 0x33659387290c26 0xefc03f81590159 0x1bec2be872707aa 0x19cc2d286530d12)) (q (w 0x1c00280030cee 0x25bc38a801d0036 0x1104390871d055a 0x1cb44a4873f08fe) (w 0x10c59387290c26 0x269c5244043819a 0x127412688870d26 0x278c1ea873706ee))))) (q (q (q (q (w 0x199c48b86cb0e4e 0x1bec344868b0afa 0x173c2d281bf166a 0x1c00280110006) (w 0x1cb423f87130e22 0x2b407f8ad30c26 0xab402181f100fe 0x1c8410289490e7e)) (q (w 0x1c7459387290882 0x25bc38a801b003a 0x188c59a4117819a 0x33402181170e1e) (w 0x1c744a4873f055a 0x1cda021c4410e42 0x1c6c2c480cd8af6 0x84406641178086))) (q (q (w 0x1c6c22087210e3a 0xf6c4b140438086 0x10e0218116819b 0x1bea08bc5810e0d) (w 0x6dc16641438afe 0x2c5438a41598376 0xc39489ff07ce 0x6661e98007000a)) (q (w 0x8020ddc1570401 0x17bc57242cf827a 0x414034809c85a3 0xb3431186b48617) (w 0xe0616085e0861b 0x1066049840911fd 0x8cc220c0931219 0x17842ab85dc89ab)))) (q (q (q (w 0x7c2708aa08b3f 0x2c7a309c0430036 0x13ac39d8723127e 0xc00286d109ce) (w 0x1b6c1df461f800e 0x199e04c81fc8c4b 0xb42345c0430406 0x1ca431282d18bd6)) (q (w 0x10c0fe807f0d16 0x106c1a5468b8406 0x1cb4184830f0d9a 0x1400189d30782) (w 0x1c26010801b000e 0x1c362c38ae70e6d 0x7e60fc80ed0155 0xbec387c44b073d))) (q (q (w 0x107c39186fb0e5a 0xb442d189ed0aee 0x86438b87150c3e 0x80c2bd86bf042e) (w 0x234c0028003000e 0x187e4eb81fc85a3 0xb4438082bb0bde 0x1cdc021870d0e7e)) (q (w 0xc00382030b0e 0x3ac17342d1800a 0x87438b868b02de 0x1c2bd86bf0d2e) (w 0x7f42f780050006 0x10c10182bb03f6 0x24c31287288e3b 0x17bc0fe807f0e3a))))))))) (q (q (q (q (q (q (q (q (w 0x161c39b80430576 0x189616886b90406 0x4f4394830f03e9 0x7f40fd807f0126) (w 0x139c0eb471d8086 0x6c00f817902fa 0xb14021401f8082 0x1c7427586cc9293)) (q (w 0x184c34a89490d16 0x85c10c87170e2a 0x15ec35f86250e42 0x1c10185870e6e) (w 0xb4435c80050006 0x243c27387328c4b 0x1c5c30986950e12 0x1cb457c8721042e))) (q (q (w 0x24c09e872913a6 0x10c0fe81fb00fe 0x1c101857b0d7e 0x7a345c0050006) (w 0x1c8410b871703f2 0x1afc021801d0036 0xc00382030af6 0xacc560401f800a)) (q (w 0x1c262078ae283f3 0x10c34581f9003d 0x1b7435c85870e6e 0x7e312873f05a2) (w 0x7ec2d882b30d21 0x1a5439d890f027a 0x1c5c380861315d2 0x7c34b821d0432)))) (q (q (q (w 0xb4436e86250e7e 0x161c39b857b0d7e 0x10c00380050006 0x1c24021401f8406) (w 0xb462c386f683f3 0xc00f87070af2 0x7f200fc007000a 0x184e02180a501da)) (q (w 0x1632312c477077d 0x17942ee468b803e 0x1a2e34586f68d2b 0x15e40038003000a) (w 0xb0452e871e8e13 0x2c7a38ec043054a 0x1c8400f8949956a 0x15ec35f87090e4e))) (q (q (w 0x25be0028003000e 0x1c545698613157d 0x10c00e801b12de 0x10c1608b068c27) (w 0x2b1c2f68ac512df 0xc58f86130e5a 0x7c57b8007000a 0x184e00380050006)) (q (w 0x1a5a4ebc1050139 0xc03f80930616 0xc2e0218007000a 0xe3c39182fb1515) (w 0xafc021472386fa 0x2a2e15d861e94ab 0x1cfc34585ef0086 0x1c00280030e1a))))) (q (q (q (q (w 0x26410046138c26 0x1404c81ba8e1b 0x8d416841bb8086 0x10c00380050006) (w 0x13040dd4aa18c26 0x2afc1608ad6957f 0x1c002868f0086 0x9b40a14abf8006)) (q (w 0x50e00380050006 0xc3478abf15a9 0x1c6a55fc007000a 0x130a0a1c26b0286) (w 0xf2c18481f71406 0x2b2c02184910792 0x102c309866904ba 0x15e439389730d9a))) (q (q (w 0x1c00180050286 0x1c844bf85910e6e 0x50e38f801f1542 0x1c6c0fbc22f05a1) (w 0x10c3498abf0286 0x1c00280030c26 0x130416081ba8287 0x23820ddc1430086)) (q (w 0xb3c262471f8256 0x1c7c32486dd0616 0x9442bc872700d2 0x10c34987210d2e) (w 0x1400180070d7e 0x2b0611d82d0859f 0x184c00f8043059e 0x2a8400380050006)))) (q (q (q (w 0xc58c814314aa 0x6ec39f8007000a 0x140018b188287 0x192c55e42cf800e) (w 0x24ac366840b0796 0x1c7c32486c70616 0x1a5c393810500d2 0x161c39b823b0af2)) (q (w 0x14bc39982cf0d7e 0x7c010801b0286 0x1a4c55087210c26 0x10c00380050006) (w 0x1b320a1c1bb0e7e 0x244401687330cfe 0x1c7c32486dd013e 0xf24034807f0612))) (q (q (w 0x15e420387270796 0x1a5c34986bf04a2 0x2c640038003000a 0x50c39684850832) (w 0x2a8455f81bb0e7e 0xc3098043003e 0x942016c007000a 0x265420984150b02)) (q (w 0xe3c55e414388a2 0x231428686cd0e66 0x79433488b112f2 0x15dc2cd86fb04ee) (w 0x6c00380050006 0x2af20ddc12b0042 0x796010801b0e46 0x6c0038323068d)))))) (q (q (q (q (q (w 0x121c44b42cf8042 0x14bc286873f0df6 0xdf42a985550a56 0x79439d81c9059e) (w 0x94401687290982 0x1c7c377869d0c26 0x1a4c35f869700d2 0x1c8400380050006)) (q (w 0x29ea0f2c01f1542 0x792167c30f05f6 0x1a7416786cd0836 0x1afc12880690e3e) (w 0x1a4c5508613003e 0x1434b802d0e52 0x120a0f2c0070006 0x7dc0f242cf890e))) (q (q (w 0x1400186130086 0x50c3938ac1000e 0xc55086130086 0x6ea0a1c007000a) (w 0x8ec35f869700d2 0x10c2c88737045e 0x2a843908613003e 0x1c00280030d26)) (q (w 0x6ec5848afa8377 0x1400181430d1e 0x1c243834143800e 0x6ee00380050006) (w 0xee417c81410991 0x1c440088ad10b76 0x1ae41bd812b0e26 0x192404e80810dba)))) (q (q (q (w 0x1c8408286930e3e 0x7c0a1872d1542 0x6ec11786bf00d2 0x10c309823b0d2e) (w 0x1ca40038003000a 0x16841a44011805a 0x127c184837d068e 0x184c010801b0776)) (q (w 0x1c742f186da83cb 0x112c23f86fb0e7e 0x24ac366801103ca 0x1c7c32486b90d8e) (w 0x1afc34b8069020a 0x7c021822f0476 0x1a4c55087210c26 0x1cb400380050006))) (q (q (w 0xb439481bb0286 0x1c002800305a2 0x4411c82d08023 0x1400180430c26) (w 0x8e43454011800e 0x1400180430c26 0x78a016c717000e 0x7242a981610a56)) (q (w 0x4ac008872f003e 0xe3c4a4872c8287 0xd3c1be81430e66 0x1bbc32b80210036) (w 0xbec36684df11c2 0x9440038003000a 0x184c0ec809b02be 0x4ac008872f058e))))) (q (q (q (q (w 0x166c034801f005a 0x76404d815f04a2 0x4601682c70c26 0x8617d88dd1289) (w 0x236403480110745 0x1a400f802d0256 0x1c0411a8af68023 0x140018011005b)) (q (w 0x184c00f8043000e 0x184c00f802c8023 0xc00380050086 0x1a440638908805b) (w 0x16a42d5873f0d1e 0x1c00280030b4a 0xb1c2dc82a30086 0x2cbc020803f03b2))) (q (q (w 0x140088707005a 0x2bda008c003000e 0x10c008871b045e 0x1c00280030c26) (w 0x8ec3454011803e 0x10c30980110e2a 0x460018007000a 0xfe438a80931661)) (q (w 0x1cb42bc86f713fe 0x10c00380050006 0x26542be86fb15c2 0x1c00280030e0e) (w 0x1c5200fc01107a6 0xc1f883d715d6 0xf4c0218007000a 0x16ac4b78690805b)))) (q (q (q (w 0x1bec56e85a50e7e 0x1c00280030aee 0x1cac11d81f8807f 0xc1f683d50e2a) (w 0x1060218007000a 0x44020803f0e59 0x140018af3003e 0x29ac0cc401f800e)) (q (w 0x88438087170e2a 0x14001821b043e 0x10c00e801b000e 0x1c0201fc20307a6) (w 0x1b34396871713c2 0xb4020821d0432 0x15e40fc87270d2e 0xf4c00380050006))) (q (q (w 0x50e01f87370406 0x1400183db1281 0x1ca401f8737000e 0x13ac57241438286) (w 0x1c8410b871715de 0x104366872d0e62 0x1c542bc8727005a 0x80c01f87370286)) (q (w 0x1c0028003003e 0x1caa00fc01107a6 0xfcc1ec871514d6 0x15ec2c086f70e4e) (w 0x6c00380050006 0x441e98043003a 0x45a00dc01f0e36 0x8b437b869707e6))))))) (q (q (q (q (q (q (w 0x7c38d801b045e 0x1c00280030022 0x1a401040038086 0x5140dc84c4800b) (w 0xbf417c889a800f 0x6e13b85be8023 0x135a00ec47f0935 0x105c056401f8a82)) (q (w 0xb610382b08043 0xfe07280dd04c5 0x223a020c0031159 0xc45440438006) (w 0x12e001804a822f 0x238a0a1c0031155 0xc47e41458006 0x6e600185268333))) (q (q (w 0x148a0ddc00305b9 0xc4e141e38006 0x3e001800e83cb 0x28820fbc0031439) (w 0xc55141f98006 0x9460e3862e8007 0x1f243dc88f90f6d 0xac63ce87c50f6a)) (q (w 0xb1e081844d0939 0x761c184490039 0xe82168c20503dd 0xf5403582c70d5a) (w 0x1fec4dd87e2858f 0x7442ba42dd901e 0x125c497430b8bf6 0xe3c20884aa8773)))) (q (q (q (w 0xdcc072804a8827 0x149e2d287e48a47 0x39a2cdc3e5130d 0x1baa2d0c2830182) (w 0xa2402546138c32 0x63c2814619850e 0x4ac49a897e8c97 0x1a2e14c80428cff)) (q (w 0x173a347c1d10ad9 0x24da157c2af0a6a 0x32421c45358896 0xe1e35483868b9f) (w 0x7f234bc0c904c9 0x10ca0b9c20102e6 0x1c6425646a986b2 0x1b3655487028d7f))) (q (q (w 0x94236dc0630155 0xbcc19042518386 0x1b9433c8af48dd7 0x1c1e1068147098a) (w 0x1622384c5110c59 0xf544e94711844a 0x1c5610c8ab48e27 0x1c5e55e8ab30699)) (q (w 0x7fa38dc8f103e5 0x184c29c471d82a2 0x184e1fc85868a73 0xb238fc2b70bb5) (w 0x1dc378402d8a1a 0x1ea03bc241082e 0x5340fd40098012 0x1c86469839e8483))))) (q (q (q (q (w 0x6a08fc11f0269 0x14cc53b41358d9a 0x1c8e16081fa8d9b 0x772351c6a30651) (w 0x19940ee4727840a 0x1ad632686b48e53 0x20c44388713107d 0x1e2c2be87988e27)) (q (w 0x1ebc0a8885a8e57 0x1f8c2bb87e08e5b 0x1cc62d587ea8e5f 0x256a399c217134d) (w 0x9c0a047378412 0x1cee1f68a748283 0x28239fc0291575 0x5c00840a1841a))) (q (q (w 0x187610b861c8023 0x11b6236804708e1 0x282238c3990e75 0x2641e540a187ca) (w 0x1cee01a818087cb 0xf2a3e2c5ed0bb1 0x1aec203848b01ee 0xdac182448b8bda)) (q (w 0x1f26191834b069a 0x42447c0f90401 0x2dc1d189770c66 0x1b0413088d30cca) (w 0x9a413a87fb0d72 0xf6c39b85b712c6 0x1dec3ae808300d2 0x17b458340b7840a)))) (q (q (q (w 0x226e2db87fa8c67 0x279443488a30f61 0x224440f48a9871e 0x12bc259843d1152) (w 0x186c4574891883e 0x224454e87988c37 0x1cbc3fd820504d6 0x3dc07682c3101e)) (q (w 0x20c42c282bd058a 0x20fc2bd87cd0af2 0x14ac15285770916 0x122e2f680fb0bb2) (w 0x18ca448c5b50ff5 0x122e2bb885d0916 0x272454c9ed0f31 0x1a408288af0cde))) (q (q (w 0x27610283d50106 0x24f2337c5b31099 0xc3c17d83851506 0x22a43d848ab87aa) (w 0xa944a788291153 0x1b042ed825d0cf2 0x1b841dd852b0d7a 0x20a410388a8915b)) (q (w 0x1dec3ae87391312 0x213421f8a689153 0x14ac26284950dfa 0x19e445482a50bb6) (w 0x1ce435c86c111a6 0x25e237ec3d50ef6 0x1ec4103812b1532 0x1e6444589ed098a)))))) (q (q (q (q (q (w 0x97437e8963077e 0x1dec39c88b10cb6 0x11d4455881f07aa 0x9a412582e28dfb) (w 0x228c07781dd101e 0x27b429587b10256 0xa940f687990bb6 0x1af44548963077e)) (q (w 0xc4437e86690cea 0x22ac40f88ad0626 0x1a8a0f6c3d508ea 0x207c18782fb070a) (w 0x1e6447c87b113da 0x203c3fd809d04d6 0xa9429582bd0586 0xf540f685dd0bb2))) (q (q (w 0x130c2a682cc813b 0x1b4446386230972 0xca434e869b0d4a 0x188e2db884c83db) (w 0x7b418483c90922 0x207c1f482fb070a 0x29743cc840f13da 0x203c3fd8205054e)) (q (w 0x20c44d982bd0586 0x15ec2bb87cd0af2 0x15ec3e6809d107e 0x7b62bb85791062) (w 0x1fea33ac26b101d 0xb0c351c80f04d6 0x15dc3e689b3057a 0x153426246a58af6)))) (q (q (q (w 0x19a432d825d02c2 0x81c09589b103ba 0x1a940f687b1028e 0x15e4418809d107e) (w 0x2762bb857b0f9a 0x7f436e82030e51 0x223c09e80f9098a 0x1f8c2ed85dd0a56)) (q (w 0x122c42b8869013a 0x1f343d8812b10ba 0x28e20f6c5770af6 0x1fec10b897f1202) (w 0xa9415d82c1101e 0x15ec3e687b103da 0x215c434809d0fc6 0x7b62bb885d0916))) (q (q (w 0x153611c82c50c3d 0x7f43fd82350ce9 0x223c0ab80f91412 0x9a42bd87cd0bba) (w 0x2743f1854d03da 0x2174245885710d2 0xb04351461f8aee 0x15340f6861f0576)) (q (w 0x2174434809d0fc6 0x122c42b857b0f9a 0x3ec48c409d8aee 0x218c161889083db) (w 0x55a0f6c57703da 0x1254337454d8242 0x177429e861f90c6 0x15dc04e81ed0bb6))))) (q (q (q (q (w 0x7b607082a2813b 0x2bc0f18261031a 0x2dc2db87990ff6 0x3bc24a80f5109a) (w 0x1cbc23a880f0f9a 0x20c42bd858503fa 0x15dc30f85770af2 0x1a410c89d6816f)) (q (w 0x20fc07c80b68c3f 0x17542e884970aee 0x2de2f785950b2e 0x1fc04883c5107d) (w 0xf2c548883e8ba3 0x2441e545d18ba2 0x174423b883f0ceb 0x234c3298a430f32))) (q (q (w 0x14ac26186dd0dc6 0x226a2e8c309087e 0x17462e885e10586 0x72410b86590d91) (w 0xd41be87b10936 0x441a583450056 0x1d744e08a6905ee 0x1e6416383d50ef6)) (q (w 0x25943d8465995a2 0x3fc1be89e5068a 0x189424e849b00fe 0x234c35b88b10d8e) (w 0x1e6432c86ab0d62 0x11dc4b48ad1103e 0x17441e4883f07aa 0x1f342bc8831087e)))) (q (q (q (w 0x11ca07fc5770af6 0x10ec21980dd06e2 0x18d444e45d1853a 0xd44093812d00ca) (w 0x234c21984bd0746 0x10f422684490da2 0xca44d0869d0d36 0xf5418782fb070a)) (q (w 0x19661b183948c6b 0x10cc06e836d08e5 0x502351c6590876 0x231c35b84c906f6) (w 0x72410b81670caa 0x1ac00880350f62 0xe844e08a690f32 0x1dec3ae87391486))) (q (q (w 0x218a015c3d50056 0x231c29684c30dea 0xc8c175802b0d56 0xae184885d107e) (w 0xdcc01580f10795 0x10cc21e80dd08e6 0x215c3e688310876 0x3dc2f0402b901e)) (q (w 0x81415389d88283 0x244135872f0f32 0x13f401f87fb0132 0x11cc1ae81410ba6) (w 0x15e4418858506ce 0x203c42b857b0f9a 0x16541e585770bde 0xfc0788434807f)))))))) (q (q (q (q (q (q (q (w 0xac17983230796 0x17442bd8345069e 0x21a407f884d0d46 0x164c2ca85ef101e) (w 0x17ac42e80b710ae 0x15dc2bc848b013a 0x1a7421e87208057 0xc2437583290866)) (q (w 0xe1431a883f0792 0xac40f83e905f6 0x21a405b80ff109a 0x17ac2c98595101e) (w 0x122c42b809d0bde 0x1f3439c875d0ef6 0x15dc2bd885d1062 0x3c421d402b8af2))) (q (q (w 0x209c2228842807f 0xfa44c6409d8172 0x16a442440b785f6 0x3fe07b85dc8173) (w 0x1fda175c5ab0fcd 0x122e2d584458a1a 0xac2296c04508e5 0x9b63dc87b704da)) (q (w 0xb2158c12b0f41 0x1fcc3b487d10e92 0x254a31ac7f70f42 0xf544ae46a5840a) (w 0x1bf62d487c08deb 0xd12394c36706b9 0x26b23a4c4e50836 0xbbc496488f85f6)))) (q (q (q (w 0x92401b8abd069a 0x106c58e84ab0496 0x1f3a448c4e5071e 0x169c3e6489b8b4a) (w 0x18244ec57b0aee 0x5f2451c095018a 0x125437e48a9829e 0x22b607d85da8dfb)) (q (w 0x22be07c80fb03f9 0x1f342d286fd0f9d 0x178237ec57b0aee 0x22743e388d9961a) (w 0x1f3c2d587b70dfa 0x1f342d487c10b4a 0x1f3c161857b0aee 0x1f342d585a50f6e))) (q (q (w 0xda37ec57b0aee 0x1820bbc71702ee 0x16b43e3471781ee 0x23760e782e8913b) (w 0x12ca470c4e90ae9 0x21d42c448e38226 0x23f62d587cc91e3 0x2622484c5b50f8d)) (q (w 0x8543da491186f6 0x1ee415c87b49257 0x24d63c08227042a 0x24de37e85870f95) (w 0xd451389bf0f3d 0x2cc3df83e30f76 0x3ec07b80ed0796 0x80c1e986fd0f96))))) (q (q (q (q (w 0x162437e87cb126a 0x24d637e87cb126e 0x10d24a0c0c104c9 0x16bc3e7494581e6) (w 0x253e07d89449293 0xe4a4a9c5ad0f9d 0x256e25784b1080a 0x10d24aec0970401)) (q (w 0xd5c0258457017e 0x25be179835a92cb 0x140a4c4c53d03ed 0x16bc437498d8322) (w 0x169443549959096 0x16942d7884c934f 0x26ce2d4884e9363 0x262a4d8c9b110e2))) (q (q (w 0x1694374498b88fe 0x116421c49c18df6 0x274e1ee893c9387 0x118e23184670095) (w 0xb24068804d0cf9 0x7740f083790336 0x13240f7800702c2 0x226432f866d098a)) (q (w 0x12f436786d9118e 0x1e10381470256 0x7fa068c0fb0dd9 0x10c280419b81ee) (w 0xd14210803683ff 0xe1a01bc4df0692 0x1852164c49b150e 0x8dc51b43798e66)))) (q (q (q (w 0x119e0d78138870f 0x12f622e84590095 0x1772336c23712d9 0x19f62f482b701a2) (w 0x9840c680c10095 0x109c50346d984be 0x254e4a987c68ddb 0x12a4b6c5a91069)) (q (w 0x12a4ebc28f051a 0x12ba141c2830502 0x138c18f49d98ace 0xb542eb84b093c3) (w 0xb1404780fc85ab 0x28d437a40fd8216 0x1fba2ebc43f05f6 0x1f4a4ffc5b50b66))) (q (q (w 0x1e0a504c227042a 0x282650487870422 0x8f250ec5e70d75 0x10041e4423d851a) (w 0xb3448081dc8803 0x3041ab804a9203 0x12a510c4350866 0xc2a148c2930522)) (q (w 0x4b413e429389ba 0x112c22684490c3e 0x2b0c04189770e6e 0x1cde244896484fb) (w 0x75a4b2c49707a1 0x5fc0d4c17d0352 0x28d61ac898c92ef 0x125c04c84cd07a1)))))) (q (q (q (q (q (w 0x290e0a285ca9473 0x1c3252ac2b304c1 0xc74007470d858a 0x29d61ac84fe94d7) (w 0xd2253bc53f1659 0x4140174349853a 0x15042f0402f8206 0x24861c7892094f7)) (q (w 0x1a0a098c1311151 0x13740bf48a9818e 0x18140cb4a8383a2 0x4ac10b8162832f) (w 0x3dc078826682c7 0x12c1ab81f6950f 0x1a462d586909523 0x21b2147c28f0095))) (q (q (w 0x2a764308a998b4e 0x23c63e588f10f69 0x20ee41d81011071 0x2a8643885ad10c5) (w 0x21ba551c58710d9 0x21ba559c8610b5a 0x2152254c8590952 0x219255ac83d08fe)) (q (w 0x210255dc5a50b4e 0x2afe42c883307aa 0x217c3e7802d0fc9 0x2b063be875f0f66) (w 0x21c441f847f10ad 0x1f8c00387cc958b 0x1d743bd885d0f62 0x1ecc51687ce958f)))) (q (q (q (w 0x161c4374acb90de 0x2b562d6886095a7 0x1ec256bc5f10955 0xcbc1e44adb8b4a) (w 0xf7442a4add867e 0x21ee43d881d107a 0x286c3fd85b510c5 0x28542d887fa95c3)) (q (w 0x1ecc388881095c7 0x1e9c388880295cb 0x2a8655d8aa08f4f 0x96421c4ae78afe) (w 0x2ba6504858884b3 0x1f9256ccad90f2d 0x247c41f49ef93de 0x15f45504aeb903e))) (q (q (w 0xcbc177830295df 0x2bd636a882a95e7 0x2bde19d836b060d 0x2be641886d5107d) (w 0x2bee41886a110ad 0x27be43789ef0f9d 0x2c263fe85b510c9 0x2c562d885ad0fe9)) (q (w 0xfbc40a4b099612 0x1a844374b198daa 0x21f258dc83310b2 0x814406487d90ea) (w 0x20da43ec87d0fc2 0x9642e5483787d2 0x2c7e13b861c84b3 0x1f3a593c5ab0fed))))) (q (q (q (q (w 0x21b2596c7e50416 0x2cc63fc8b2f8b56 0x2b82158c2b10f6d 0x29843fd4b338afa) (w 0x204c1f18822966b 0x2ce62d8886e966f 0x3c41e84b3b8ff2 0x21942d38870967b)) (q (w 0x2d062d58870967f 0x2d165718b438ffa 0x21bc5a3c5a510d9 0x2b06560886a9693) (w 0x20c441f86d510d9 0x161c1cf882e9697 0x10ea36bc6d711be 0xf7c41f4b4d81e6))) (q (q (w 0x23e43d84b4f90ae 0x1f8c407885d10d2 0xfc1e748f98ff6 0x2d4e2d587f896a3) (w 0x18d25aac29d1699 0x23e2136c26d0b56 0x1fec40787cd04d6 0xeb45aa426d84da)) (q (w 0x284c3fd48f9929e 0x23e607d88f896ab 0x1e32471c5f511c5 0x2cea3c6c3f307b2) (w 0x20ca5abc8730b0e 0x115c0254b598b62 0x2d361ac8b4c96b7 0x14025aec42b1301)))) (q (q (q (w 0x2d860c68b5f8a8a 0x20ca5b1c4910791 0x2d9e42c8b658d42 0x219a5b4c18d0a05) (w 0x20ec36a88610202 0x404415483b8dae 0x40636b883b105a 0x15dc550482b90e6)) (q (w 0x2dae2f28ae09077 0x24b25b6c4511259 0x12542cf4b6f88b6 0x4ac3e64b7191f2) (w 0xc041b8843296e7 0xff447f4b75951a 0x21d443e87b496ef 0x1e5c1f6882e8f6b))) (q (q (w 0x16c43fc487590aa 0x217449e881e96f3 0x21ec2c34b7b907e 0x12c52b800e96fb) (w 0x140a5bfc0bf018a 0x2dc45a24b818316 0x2e0e14e8a7896e3 0x2dc45b7cb6f0afa)) (q (w 0x21cc2c38a9c96e3 0x23c643e88f0970b 0x1eda5c1c92d1705 0x294c59d87a1145a) (w 0x125453d4b878b02 0x23e42778b83170e 0x270a5c3cae116e2 0x2a341808b7501ea))))))) (q (q (q (q (q (q (w 0x1fca180c4e31706 0x161c59849c38b56 0x3c401089f31707 0xd0421a83b301d2) (w 0xcfc1978b630ba2 0x2e1c1808b7109da 0x2dc6062800e8603 0xc02245c48b0b7d)) (q (w 0x2dfa180c5d1075a 0x4bc0914b878a8a 0xc061808b449713 0x20c43e6894b0f31) (w 0x2d1424a83009717 0x82c11087828603 0x16c42d287fa971b 0x2e463928178971f))) (q (q (w 0x10d419f833b1555 0xc045b6848916ea 0xcee2da88608603 0x203202dc05b001d) (w 0x20f441787e115b2 0xc02555cae910de 0xcec3fc430196de 0x2dbe29e85de95b3)) (q (w 0xc3c38788d50651 0xf9c3c5470f870a 0x1e5a3c6c78d1046 0x1e3441e882f07b6) (w 0x12245c3843491ab 0x2e1c249843496eb 0x1f3c10d8810970f 0x10de07884369727)))) (q (q (q (w 0x10da5cacab510dd 0x112c3f5443781f2 0x10ca5cbc7fb0fe2 0x263c40f4b99890a) (w 0x217441f886910ae 0x1fac36a87ec931f 0x2bfe2f68afe9737 0x28c440a88371045)) (q (w 0x1fdc38787ec902b 0x1fec3f887f30fd6 0x215a387c8150fd2 0x23444bf47f78b56) (w 0x1ec440787cd0256 0x19fa411c7f70896 0x20043de867f8a1a 0x208c418882d0f4a))) (q (q (w 0x208e57f8b970af6 0x4ac2ddc3d50b75 0x16ac3d8883f0f9a 0x16ac41847f78fee) (w 0x16ec3f647f78fee 0x1fdc15887f10fd6 0xac657f88230af6 0x2d8c15885ef1625)) (q (w 0x2bcc19f84e509d6 0x23e418082f70606 0xc0e31a87b68563 0x15e415846358b56) (w 0x15dc18042b18602 0x2042158cb450562 0x21ac3d987cf0cfe 0x19fe57187fd10e2))))) (q (q (q (q (w 0xac618085770561 0x2b5a180c53d1521 0x121c55047f7890e 0x20de2488aa09047) (w 0x1f32468c18f04cd 0x2dcc3d84a31945a 0x2bce2e7800e95af 0xac25b9c9ab14f1)) (q (w 0x3e40304b9d961e 0x10e412d8502973f 0x2e86218826084b7 0x12c0708b9f1381) (w 0x10c44688267031a 0x10c44684b9f84b6 0x2e845ce44318c96 0x10c457988f90562))) (q (q (w 0x23e41588b73173a 0x275c24a8b9e8863 0x2e74218825b06ca 0x96e5b982b111f2) (w 0x10c610882130f45 0x161c35083ef1031 0x206658c85868f47 0x2c663f082ad1019)) (q (w 0x96e12d82f114f1 0x209a5b9c7b50b11 0x2e763d1881307ea 0x27642564b9f8b0e) (w 0xf5c1ed878893b3 0x6241334789800a 0x10b455684bc8313 0xac41b883051743)))) (q (q (q (w 0x2d125d1c25b11f2 0x116c44f84bd031a 0x2e965d1825b092a 0x50c56985a51695) (w 0x2e9e4398495031a 0x2b40ab82011555 0x1ec19f834109d2 0x14ec2bf82e5060e)) (q (w 0xd064c68045142e 0x12545d28ba716ad 0x96c44f84890926 0x2e8412d4aab9746) (w 0x96c22d8ae111f2 0x2aac4114ba39556 0x208c41b8b849047 0x1f82411cba31556))) (q (q (w 0x2ab45844007800e 0x50c555842d11f2 0x10b624a825b1046 0xdc42728579060d) (w 0x10b2411c25b085a 0x2d7455048378af2 0xdc441b830709be 0x15dc411842d04b6)) (q (w 0x98a216c495085a 0xdc418348238506 0x2aae2728306906f 0x6d25c2c4df060d) (w 0x27dc09b81cf0506 0x2a8209bc283031a 0xeb412d4ba396d2 0x1aec2528b62974b)))))) (q (q (q (q (w 0x209c1c28812974f 0x2ea62d58b9a9027 0xa745d14bab9696 0x10b42e884570096) (w 0x2e8e12d8371174a 0x2602559cbab1565 0x3a42598ab3142e 0x2bdc5408ba316a2)) (q (w 0xa7421d8307067e 0xdc45d2842d0ba2 0x31c21d4a1784b6 0x2e94216829d1567) (w 0x2d2c5d48b3095ef 0x174450b8ba715ee 0xdc4540842d11f2 0x2c2250bcba504b6))) (q (q (w 0x285c555829d1302 0x2e8c5d2825b06e2 0x2aac57f85d09557 0x2e9421688f9142e) (w 0x216c00387ae942f 0x2e52003c75b0ef2 0x156c0d283410b0e 0x23e45848883113e)) (q (w 0x21cc0788143001a 0x2a04183833f16a2 0x2c57b80e908aa 0xc142168a170876) (w 0x2e9414e825b06e2 0xc144c08100860b 0x10f417b8b5110e6 0x1154183833f1502)))) (q (q (q (w 0x96c1b8842d142e 0x23e44448ba5053a 0x40612d842d142e 0x4060808577142d) (w 0x12c5b485a5167d 0xf242e88b4b08ae 0x10b414e8307067e 0x2e9412d83711502)) (q (w 0xf244154305968a 0xc1c5b4833f09b6 0x10f417b8a81053a 0x50c080842d06e2) (w 0x96c182845b08aa 0x3c44748b56867f 0xbbc21682f10876 0x116c22a833f0562))) (q (q (w 0x2b82158c25b060a 0xac453d89ab1566 0xbc647c8101085a 0x116c1838add1055) (w 0x29ec2cf82f108aa 0x10f447c82f70562 0x404216825b06e2 0xdc41d68b848563)) (q (w 0x40608082b104b6 0xf4212dc0490a59 0x114c5ad42b18dd6 0x12c41a184ae85e3) (w 0x2ab4001826085ef 0x3941b384728007 0x98421d84bd05e2 0xc1606488bb155a)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696116740),(1,999919526551707802),(2,3247009803076939096089),(3,5030607089136008997052094830034997),(4,954862087989067925),(7,13020446866),(8,210470662604424519479910858758),(10,983045),(13,14020088505352482988085),(14,871548175221081536211844767821),(15,1148547113099509926),(16,64382716206256697879199880),(21,140204444532860),(22,2535581006037317224051904484605958),(23,1967581918086851471303006681636868),(24,145140366901257),(25,145140367032329),(27,75264155603631956639121576),(28,13423018121),(29,13423149193),(30,15089778950057228369924),(31,122060489179287),(32,1139541013624758459),(33,139104127639708),(37,13691617436),(38,1751943139087745030),(39,12080996517),(43,1751949734949642263),(44,1878015339741216787),(45,106663500767381),(46,98966449619093),(47,855787295843999891),(51,84628054292744129894096918),(59,7859218298442515480729),(60,1333096279584350215),(61,954862087519248530),(62,954862087519273109),(67,1252030384833749010),(78,1008926177526521949),(80,31133049917344037327937561),(91,12101573072443377524806),(92,131956026089584),(102,12617996332616766644249),(103,1148557009174143198),(104,14966816955),(106,140204712902849),(126,9408852909566102552729),(127,140754602934423),(128,129758010237125),(139,1071985916615409820),(140,1342130966160039973),(141,1878024136908111907),(143,94569476980901),(152,70126220762172394527023240),(154,4612172457769041305641),(155,40047780603580533267675313730252808360),(156,98967590576290),(157,98967590600869),(160,140203706269847),(161,139103053766828),(162,139101912703165),(169,1040435979809480854),(172,11806208974138999431207),(177,10920765254751643549704),(178,188573156950054),(185,1049443179064270998),(187,338961285152716275955341551984706929959064),(189,954869236425367636),(194,77380144857966262831554733),(196,855786745148760218),(203,72846082657525256110481568),(204,139104396091548),(205,105015709982886),(206,11806208971939237896224),(211,130857655943341),(212,594281343638898664397738393736),(220,1067481769648562348),(221,132507057873052),(222,27808540860932401333182484),(223,1396176911138742319),(224,1013430327178879174),(241,1071985916682657962),(242,139103322218668),(246,9298023808193998979221),(250,3800425643784829976598),(251,1085498367852232860),(252,1071985916682657955),(255,1139541563380416668),(273,96717644530287597978984473),(286,1139539911093215405),(288,855785096552456355),(296,2292105426830756147328236197560324),(299,15033917536),(300,633901773380059441162662437051),(301,1135030266232471725),(302,3481959),(310,623994323835375603601286529192),(311,11363577187812761837597),(318,230498539560901460312087076828274533547229098545381380),(321,112163139592379),(325,1139515171880214682),(327,1139522868595876012),(328,112163139592373),(329,76473450484245342916714665),(333,1135012671898730676),(334,14228742341),(343,14093884491595489140783),(344,8486502191234794717334),(355,240188780772717486579781115933),(356,263407902679500067437372813025305231098442426580336644),(357,195720317935661),(359,1148550412104376539),(360,11437274093764252966950),(362,5192928280196482920184237553868989),(366,767598993767958985974502326310),(373,105565599539264),(374,1878041731241902147),(376,123709890977964),(379,77379849651506592546889888),(384,9408924974309382127772),(385,594280738954618922648581677114),(386,9298158932676165722259),(389,76473450484245892672528553),(390,12580972226334580736048),(394,12027736546106405347394),(403,9445818464106941358256),(413,136355146301499),(420,70125519893996081396629640),(439,633898146602654643770208157857),(443,106398090135931332913127456),(444,7971749568271295158981466295238660),(445,13209409044479354789967),(448,1148548761762881719),(451,968378385771602073),(466,1396207697866981431),(467,3791258727931803409767831288510299553495302148),(476,140754602877121),(498,122060287959223),(509,66525352861721),(512,1121518367436087494),(521,77380144799411771899814089),(524,1013430327111508121),(536,864783495552507959),(539,120960977551511),(544,7932969249239876427929),(545,12544195846072802320452),(546,1080966173539803194),(561,123709890928812),(563,103915929772194),(566,1135030266232520916),(568,74961665957351759811387477),(577,1148550412104376542),(581,14020606462192798892092),(596,9372063005311704744025),(606,121510733455532),(607,130857387212871),(618,968380035307593881),(636,1071985918763180234),(637,8744815157811736830106),(654,77380587593332631719747760),(656,138554573168874),(657,130306960498860),(659,139650191564854),(666,563009333559468105),(668,311994441502579288906634756102),(678,126455314186407),(679,1657386792662081613),(711,66526359593015),(717,4058747618660606091289),(719,1148550411768807614),(720,66499000622006432550854804),(733,3579082729299831717924),(734,3481929),(736,2810197),(743,990912328102273171),(744,9298167941526634266821),(747,29319808829440774294339657),(763,77380144799411771899748512),(775,14351864145614343290884),(776,486437143972446228),(777,8120967193),(778,14499483139698522718212),(779,14794631044877875544068),(780,112162871140533),(781,215420307399721715249061240852),(782,34156139193601260115107881),(783,693275741697948407379888644118),(784,828762948092846230),(785,138553095847995),(786,12618009845614873600022),(789,3252489),(790,14315015698961427202052),(791,193141617416390629397702426628),(792,14610163604140780027908),(793,140204444491966),(794,72544035516921255206125693),(795,128657088569428),(796,140203706212539),(797,127008023060633),(798,1612349146651091017),(799,1932084926770348099),(800,1896056129751384131),(801,3186967),(805,1062978718233223331),(806,3547417),(807,1085496718383702182),(809,3514711),(812,131956429430987),(813,3481897),(815,3547433),(816,3186987),(818,3416373),(819,118210252177591),(822,65289927183393321821347976),(823,138553095848043),(825,3449143),(826,122060287959193),(828,3547447),(829,3383611),(830,1148557006153941179),(831,76776087785511578376765608),(832,495455339551440964),(833,1139516821147672730),(837,1139541013624791229),(838,66526158266393),(839,77380144857966264442167465),(840,873800593164091517),(841,873790697559441448),(842,1148557009375445182),(843,986391685037899923),(847,2892105),(848,8120967253),(849,76171182081805395611517137),(850,11437274092114985525270),(851,3187019),(852,1058467972988494019),(854,2892117),(855,3449173),(857,27808503967444253914079257),(858,2793753),(859,3383639),(861,1153061707440644286),(863,8302034753246813487225),(866,2892119),(869,3514721),(870,153826074976034078847586884159638134112260),(872,3416421),(873,3449189),(874,8120885333),(875,13172092277890615017540),(876,8670956115124821655739),(877,6789122479188201242645),(879,3449191),(880,4058747618660673314886),(883,3416427),(884,1144020968852832382),(885,126457461932231),(886,12483272795),(888,65289410679062857581273236),(889,3481969),(890,106389051208818866363474000),(891,1116999371088609400),(892,1008912980031717472),(893,1135013769598091388),(894,2039860),(895,3416445),(896,873803891698974784),(898,986392784549527699),(899,4685968447310448222249),(900,117269973957713831009583108),(902,140202162446502),(903,41875550215049852210706352058856407098),(904,8120705065),(905,846827762958868537010020950038),(906,4612122914324849532953),(907,105013696430227),(908,1777785),(909,16926990801121394355781640),(910,1040432681274646678),(911,1153061708312879291),(912,1878051628054650948),(913,1148520721666203814),(914,1515641),(915,11363487116369903132708),(916,128657693171906),(917,83571205898264),(918,9150409311109021220904),(919,100063880609846),(920,116560715817044),(921,1387144422915153961),(923,1058469622188695724),(925,70125113957525223174865049),(927,255041944849009797556290584580),(932,75264524615078472987492548),(964,495221958105413780797808517145),(966,963886878691369049),(975,819754099503210553),(977,123158725075029),(979,963875884648833110),(986,9150449851756031451193),(994,1148554810150887646),(996,574473699433001615455245844616),(1019,77077913344507015027425488),(1033,8265096218101628436561),(1034,1008923978503880793),(1036,117661166936149),(1041,7527140881267734954138),(1044,11437373172956055117849),(1051,121510263587013),(1053,17047691498),(1081,1117015867253227609),(1082,9150593983434902667353),(1083,864791196093849657),(1084,7896107283536841220150),(1085,1117015867253129305),(1086,9150449851756030926901),(1087,2941239),(1088,972895730301067417),(1090,1715904447135522836),(1091,1765453937969856518),(1092,1148557008100368574),(1093,2089303614319446410256819423412228),(1094,869299194237984922),(1095,4058770141606545367113),(1096,633900564638729786918658711745),(1097,1148557009912447166),(1098,8120705079),(1099,1148557009912447198),(1100,3383607),(1101,139650057347124),(1102,128654941085748),(1103,1062978719374139562),(1104,8120705077),(1105,120410952859795),(1106,1148557009375576286),(1107,103366643761307),(1108,1139531115201519799),(1109,34155954870293305093693513),(1110,140754603065567),(1111,14966784183),(1112,3481957),(1113,106115490078874),(1114,9408915960510977368218),(1115,1148557009174118621),(1116,9150593988936487977049),(1117,999920078253678739),(1118,1148554810352320734),(1119,990912327162749082),(1120,1071985917487964323),(1121,1121518367436087319),(1122,195718774595620),(1123,3383655),(1124,2941237),(1125,3514697),(1126,1148538315932745878),(1127,2924853),(1128,1058450378587398298),(1129,3416405),(1130,1117010369560379481),(1131,8120868937),(1132,9408897945564792471739),(1133,2924885),(1134,77380144655277889710039200),(1135,3514709),(1136,77380144848943669944123561),(1137,77077323035183657678020761),(1138,1013431976647631002),(1139,1058467972921188506),(1141,1148541614467752086),(1142,1148524020402397338),(1143,1400655222199984169),(1144,1116998272919437369),(1145,77380144655278989221634208),(1146,195721459277860),(1147,1139516821349032090),(1149,3514649),(1150,138550545178676),(1151,1013430327178879126),(1152,19647332235249631598346276),(1153,196825936937063),(1154,28413151358217949832331284),(1155,1085498367583903945),(1156,128654940528692),(1157,1071984270166646953),(1158,869297544769233046),(1159,1612358493171146790),(1160,32704912984675152108841542864045930779441409081348),(1161,3121493),(1162,66526359511093),(1163,3449175),(1164,1148554810352296158),(1165,8120967255),(1166,66526359593013),(1167,8120885321),(1168,77380144799411770624311449),(1169,68010047216050380687458440),(1170,1153061707239137463),(1171,1153027620096835735),(1172,999917328803635350),(1173,6715425557287482589209),(1174,121510263562434),(1175,140754602934465),(1176,9335065933273479258269),(1177,70126220762173494508462216),(1178,12819267636),(1179,12080316468),(1180,486439343197167689),(1181,11363577191111565156377),(1182,12618036868861905264713),(1183,1603350194404630601),(1184,986391685037899933),(1185,66526359494681),(1186,122060556427455),(1187,1603343596932210761),(1188,139650057068596),(1189,12544182333623511719961),(1190,195720318197837),(1191,14765744319),(1192,12416131160),(1193,139653681676340),(1194,13577312604388260913200),(1195,8634076146023561388179),(1196,140754602934383),(1197,633897843965326331746117583008),(1198,968378385771577491),(1199,1531277205794627657),(1200,66526292647992),(1201,12617996333166656675865),(1202,140202162569366),(1203,28413151358217949832331332),(1204,3800452668132514504777),(1205,1544765462204956694),(1206,119861129748566),(1207,119860459299015),(1208,65289927228437014676447368),(1209,3136275288292529184809),(1210,106389641527148872808980553),(1211,72544109330920246581969032),(1212,195720317935657),(1213,140754602672239),(1214,8120967241),(1215,1387144423317872681),(1216,9372026983113165684938),(1217,1711436585461579836),(1218,1148557008100139191),(1219,4058747618660673314889),(1220,1148550411902861468),(1221,38386973837479376276873241),(1222,8707921659766498492578),(1223,54503459588682411366718522609564844100),(1224,13577312605487772540976),(1225,1148557009375518942),(1226,139654621511800),(1227,8120868889),(1228,1153061708111864030),(1229,22885007428),(1230,13577312604387119996969),(1231,1481734860846047300),(1232,3394597273064379588678),(1233,279805582297433748678172647497),(1234,1117015867253227641),(1235,139654083879024),(1236,33249260505580684012347462),(1237,15705137349),(1238,4058770141606545268804),(1239,1607818056078630948),(1240,17047716058),(1241,139652607492221),(1242,140754602934455),(1243,3394597273063909662761),(1244,128657491050555),(1245,11437274092115052650534),(1246,104465954168985),(1247,12953510041),(1248,1144052856837652626),(1249,126456320467046),(1250,12617964799721787023385),(1251,1040435979876753577),(1252,77378373745326615895974041),(1253,139654889898068),(1254,65289410679062857581273238),(1255,76170591772478738653487284),(1256,138552693219412),(1257,12618036870511575359561),(1258,1540353674013499414),(1259,139101912670395),(1260,72846377827951733141864608),(1261,131954281685163),(1262,9150593984536293089332),(1263,9445854480807251869865),(1264,8597223187523674063017),(1265,544988887064780853),(1266,9187383865151929393302),(1267,119860995530836),(1268,1148548761561784510),(1269,8120623129),(1270,1153058407294771353),(1271,1144050657009238142),(1272,66526158168089),(1273,1117015867252736089),(1274,7969862735735947444360),(1275,1058450378654703779),(1276,104466222637207),(1277,9445854480257496055977),(1278,9445737374571818320048),(1279,14631256171),(1280,1008923974476701785),(1281,140202632265839),(1282,1071986469458288813),(1283,14631256189),(1284,864791194214801465),(1285,60755311598650549368701076),(1286,968378385838825619),(1287,8043600154838470156311),(1288,28413003779744716084789270),(1289,139650460000314),(1290,17047175293),(1292,15705260157),(1293,15704998013),(1294,1148557008301646014),(1295,128657222770774),(1296,8670969634721742938284),(1297,14631256191),(1298,100067639099513),(1299,864790095776915513),(1300,1531277205526192205),(1301,139652607492155),(1302,8120606761),(1303,96718234826099056934559785),(1304,1135006070466355241),(1305,279803768798023862292153180230),(1306,71335294313373298058428578),(1307,968378385838825625),(1308,9408915964910835785895),(1309,66526359494697),(1310,999917878961954969),(1311,999917329071923353),(1312,105565197238393),(1313,9445872506202152861889),(1314,106389641527148872808865817),(1315,29319845709401078253256729),(1316,118780540864369113610452996),(1317,1085496718383702214),(1318,99135164195684672134783001),(1319,9445737374571818352816),(1320,139654956302420),(1321,1144037462735388731),(1322,869298094726373530),(1323,1071986469458256035),(1324,12544222869869724082196),(1325,66526963736632),(1326,29319587364915352709799961),(1327,102266125508775),(1328,139654889177147),(1329,139653009899579),(1330,1071983719337238694),(1331,139650056806452),(1332,12544200349672429494291),(1333,1040449724778561682),(1334,16710795271),(1335,77380144848956864553558189),(1336,66526963474457),(1337,123159329726664),(1338,1071986469458632899),(1339,1148550411634155686),(1340,14765744330),(1341,1148547113099706558),(1342,12544200349672429494301),(1343,12544222867670566346781),(1345,72846303896839356083912840),(1346,3121463),(1347,12550750359),(1348,9777116656828877504516),(1349,1153061705292906679),(1350,13624737989),(1351,999917328266616985),(1352,8892402629446632571036),(1353,1116998264529788969),(1354,23576710020810661154594822),(1355,8302003213204337139848),(1356,138555109081195),(1357,77379554490089514531823769),(1358,138555110015096),(1359,138555109113912),(1360,17047716074),(1361,138555109113944),(1362,15033172026),(1363,15033409632),(1364,231454445838377),(1366,104466155413658),(1367,18740564065547416613601300),(1368,12544200349122673680409),(1369,122060489179323),(1370,9150593984532736573535),(1371,12544222869319833788441),(1372,139653681234011),(1373,17047568509),(1374,75264524574546076341141640),(1375,9371954913422955495513),(1376,5152326320066331323638861588832314),(1377,240188780772717486579110027289),(1378,9372081019710214209631),(1379,623991299749885082857206480954),(1380,1724175665335251888982071854546948),(1381,1144050656874922110),(1382,1148554809076883643),(1383,1153061708111863998),(1384,240188780772717486579781115929),(1385,139654620758104),(1386,136355146358904),(1387,1135006073419169829),(1388,136355146842232),(1389,138549740429352),(1390,1049460773398061253),(1391,37782068138248203017822249),(1392,16913350842),(1393,139654889685119),(1394,1144019869743693945),(1395,17047568565),(1396,105565331325049),(1397,1135024767264325753),(1398,122608164495530),(1399,17047568597),(1400,77379554359468630516039833),(1401,8117553791814291906722),(1402,1053958869158281303),(1404,1135024768069632121),(1405,1135030265627771001),(1406,106389641527147773230243913),(1407,1148554809278423230),(1408,999917328266371222),(1409,1139516821349032106),(1410,140754603065537),(1411,140754602959038),(1412,17047568570),(1413,17114603713),(1414,8818602135206086820027),(1415,122060556427451),(1416,140202498285770),(1417,140754602909886),(1418,15704998015),(1419,8781695141205104722082),(1420,9150449851752474673215),(1421,1144050659828072574),(1422,9187564034978299257016),(1423,37783101313542318113333289),(1424,636378258511961931172651204800),(1425,66526158331960),(1426,140754602934459),(1427,131953878605936),(1428,552186547448575603512116961416),(1429,111225344864155832655814697),(1430,9371765743541136859193),(1431,138555109081147),(1432,138555109621880),(1433,15705219258),(1434,139654889685116),(1435,7896161336627974316116),(1436,139654620708923),(1437,139654621249656),(1438,122060220711067),(1440,139654889193531),(1441,139654889685118),(1442,17047716026),(1443,138555109138552),(1444,139654890193016),(1445,1135043459902242940),(1446,1058467972921188543),(1447,9298167937122211668057),(1449,136351925117048),(1450,139654889685050),(1452,139652204494907),(1454,628946084214071732561382187227),(1455,9372026983113165684906),(1456,76775645045663053290889389),(1457,1148538315999994054),(1458,1144030862041358433),(1459,1144037464882528377),(1460,1062978718233223341),(1461,1157565308141912250),(1462,1013431426891686082),(1463,9445881516151193452734),(1464,120409543688347),(1465,1116998272919437433),(1466,42207857228854686786715175504139878594),(1467,1013430327111753878),(1468,136351925133432),(1469,846827157684301983855143534680),(1470,1117015867253129337),(1471,71939794188739549450485915),(1472,1062978718233108643),(1473,138555109621848),(1475,42207857228854686786692656955978776770),(1476,779216205366214819),(1477,841875396862924527326393466948),(1478,819738703185780789),(1479,16912957567),(1480,6494015113553259855993),(1481,9371810779537410564153),(1482,9372063005311704694879),(1483,9298167936026860560442),(1484,1013430877136019658),(1485,963886880973070394),(1486,1008922878186299481),(1487,123159531028601),(1488,8228243272802927886523)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2176902 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbd2183c4190f0d 0x63c5af433f862e 0x10b61ac89808683 0x21ba22bc4bd0869) (w 0xa0c52a452d9632 0x20ae46481de8ab7 0x220e3de820b0fad 0x1f563dd820b0fa9)) (q (w 0xf2c464c6eb007d 0x23e61e988e98792 0xcde1e883370795 0x15345af4a178132) (w 0x295657a88388a9b 0x1cfa540c08b001d 0x122421a40818102 0x23e647c887a9557))) (q (q (w 0x2bd640086d51005 0x2bde3f483ef0fd5 0x12aa209c4510825 0x172a58cc38f080a) (w 0x28b43d64b3f850a 0x12823d6c5ad0f8e 0x2b9c3d64b518206 0x2b9e1ab83748f5b)) (q (w 0x2d5e17b80e90869 0x28825adc4550bf2 0x9c2644b5f8286 0x114c1ba4b858052) (w 0x1f4a5d1c51506ae 0xd8425c4307860e 0x1f4e30c86d886c3 0xe3c302810d0965)))) (q (q (q (w 0xc1c36a87a6821b 0x2a3c3c843079002 0x4045d147a78fba 0x16c45524a8f8a2a) (w 0x2e8e2d2877a954b 0x161c18383d30219 0x89410982290912 0x2bea086c4f10b12)) (q (w 0x2b6c08683078b4a 0x2a3c0a28a40821b 0x17e41c7857f0b96 0xa3a56dc51308aa) (w 0xdd2147c6d9047a 0xdd25d2c3570716 0x144c1ab838b08be 0x2ea63508aa4974f))) (q (q (w 0x2ea42bf8a2d0f79 0x1a843d54ba995b6 0x43456d8ba90f4a 0x2902086c7ad09e2) (w 0x160451847a58b02 0x15f408685a50f62 0xd6419f410d821a 0x1eae25e8a20867f)) (q (w 0xc1209bc2b5026d 0x29d437b47ad8926 0x2ab422b41f983f2 0x4345a34a31818e) (w 0x634063826494eb 0x2de45af828d15b7 0x4dc3fc4ba988ea 0xe741cd82c8826f))))) (q (q (q (q (w 0x199436581e10e66 0xbf429b86710cee 0x1c0a3870705a2 0x1de439a87e10a5a) (w 0x4ac406882f10b6 0xa3a003c7af1526 0x2d6c42a8007057e 0x2ea42dc83250a92)) (q (w 0x2e9c2bf87cb04a6 0x43453a84f10202 0x78607d828e800f 0x29d40808ba7000e) (w 0x1e0868b7909e2 0x172c0a185b1026d 0x1c2fd81450afe 0x29d40808ba7021a))) (q (q (w 0x2b5453a857d09e2 0x144c56a4007821a 0x1e086800714ea 0x4360c681330369) (w 0x432099c2f11441 0x20c2086c287039a 0x13a42d2881f11ae 0xd645594137800e)) (q (w 0xb2638b8304851f 0xe6e1ab80e30095 0x69a1cec3570c95 0x44c17441a786b2) (w 0x62c0da452d848e 0x23e42c34537825e 0x1c5e0068a348e0f 0x35e25880d70869)))) (q (q (q (w 0x10d44ec810b00b9 0x16041e983b50e0e 0x14dc37b47338b0e 0x43247cc18d0d2e) (w 0xe34547410d8a2e 0x4de09b8b4693b3 0x207a51ac2830db1 0x29d600384e90b4a)) (q (w 0x20fc5cc86eb0381 0x161c22883d307c6 0x4dc00384e90b4a 0x25f442b413794ea) (w 0x2d1c09b8a750b4a 0xa3c14688f8826f 0x2e7a146c1cd0a26 0x172a53ac45508b6))) (q (q (w 0x144c2fc89d913ae 0x161a547ca75173e 0x13a454785b115ee 0x10ac5b44a8f8afa) (w 0x2a3c0034af78286 0xa345af4a8f826e 0x1c547813716f2 0x156412c81f8851b)) (q (w 0xd5c57385cf0ace 0x144c0808af703c2 0x4dc547828d16f2 0x13a453a8b0e83c3) (w 0x7845848137000e 0x96640c8b3683f3 0x15f42c38b9d090a 0x4dc00381f909d2)))))) (q (q (q (q (q (w 0x108a003c1e115aa 0xf4425884ab0216 0x2d6c28083210ab2 0x10d407881a50d52) (w 0x10d209bc51f0b96 0x144c02585cb01b6 0xd5c52140db93b2 0x35a0f0ca790a26)) (q (w 0x172c2b0819908aa 0x3ec52740d788aa 0x36e09b80da83f3 0x99209bcadb05e1) (w 0xfbc419428d831a 0x13a45c988210b02 0x21bc57285870b12 0x3cc1324423800e))) (q (q (w 0x1aa4374818f13ee 0x2e4c2c445619176 0x3245c086e88acf 0x1a8442c442f885e) (w 0x27662fc80d69033 0x2aea521c57f0acd 0x21bc40c8871026e 0x10be2178264826f)) (q (w 0x206209bc007026d 0x21bc09b828105e2 0x10ba09bc0070846 0xa0428b818d051e) (w 0x4dc41984bd1576 0x4de00388710846 0x1ba4217c5150739 0x22ec2b086a90506)))) (q (q (q (w 0x21c421181371576 0x1c4388a15000e 0x36c1428b08826f 0x15f42fd845501ae) (w 0x1eca06bc1370846 0xfac2bf87cf1476 0x15f441980d710b2 0x36e003886f026e)) (q (w 0x1f3c45489150fc9 0x42417445618afe 0x250c3cd82470dd3 0x21641f585fb0b92) (w 0x1f3c0e8857d1066 0x78458445c98afe 0xfac06d85610b92 0x17ec41980d710b2))) (q (q (w 0x21bc21181370afa 0x21ba06bc489000e 0x2b2a06dc00716ca 0x35c42c80db0b02) (w 0x25f442c40db800e 0x36c274882101ae 0x20fa003c00710de 0x3ac25940d78b4a)) (q (w 0xf2419b833301b7 0x27441e983d901ae 0x181c5a484ed0b0e 0x10141e44137800e) (w 0x35a211c4ab0666 0x4dc24289d10daa 0x22843e641379692 0x15862c085a5101e))))) (q (q (q (q (w 0x2d241838b49026e 0x113a09bcb490ac2 0x2ca01ec03d0d86 0x1e6408980350122) (w 0x2be41e983f30406 0x13bc4e885870b12 0x169409b8b4909da 0x23c059444f800e)) (q (w 0x172608980350ac3 0x88410587990fc6 0x162410185810f9a 0x13b4277844f0822) (w 0x1c2d281371692 0xc1e2c08306826f 0x169442b86130f31 0x181e2498a3c889f))) (q (q (w 0x1f342c4820b0fc6 0x4dc183840d0b4a 0xc1e00384ed1692 0x184e42883f90f25) (w 0x4dc5a48307089d 0x35c1ef8856860f 0x2d2418385870b4a 0xf644204137826e)) (q (w 0x1f943cd88330832 0x2e4c44a82270b02 0x2102183c5891022 0x20cc05983d90122) (w 0x13bc2c08113006a 0xc1c2c4820307a6 0x13b45a481370b0e 0x1604419444f800e)))) (q (q (q (w 0x113c3cd83f30d87 0x113e5a481370b0e 0x27bc11085c90f35 0x80c183844f0f9e) (w 0x13b42c3858907a6 0x4dc0038b4909de 0x2d2435086c2860f 0x181c254444f90b2)) (q (w 0x20cc20b858713de 0x2164276844f0d42 0x4dc0038b49060e 0x1724538879a8b93) (w 0xc1c42c844f0f9e 0xd1a09bcb49026e 0xe245734307872a 0x17262bf8136889f))) (q (q (w 0x13c0ffc54503fd 0x1c09b84610b92 0x50c28d8b608a8b 0x7fe4ed81fe8c0f) (w 0x5745ae8a171349 0x146c22a845b09da 0x2e4400381370286 0x13bc01a81ff0a6e)) (q (w 0x50c28d846109da 0x7fe2a28007026e 0x22c05980ed1419 0x161c00783d310e6) (w 0xd42c487b5029a 0x227c392803502f2 0x15140ff81a50356 0x116c0a184550a36))))))) (q (q (q (q (q (q (w 0x4dc00384ed09de 0x1b543df41ff8b92 0x228457a45458f7a 0x10643da45458a8a) (w 0x15f42e485890a8a 0x13ec4a046c3826e 0x253c51b44fb8182 0x16242a282030f6a)) (q (w 0x4dc2a2c57d0b92 0x6ac0bc41ff83fe 0x10b45ba4179835e 0x1c2768101089e) (w 0x2882227c13708aa 0x113c28d8b790912 0x2de2227c13708aa 0x4dc2e586078c0e))) (q (q (w 0x13ec5bc4793800e 0x182c3c9804308c2 0x1c0ff8137089e 0xccc17a86f69033) (w 0xd5c1ce8ae70b9e 0x214608089d708be 0x7fc40c8b790082 0x7fe09b800709da)) (q (w 0x202440cc8a10f8d 0x200435088069153 0x151422d889d1142 0x17240ff81370d86) (w 0xbda0ffc1ff15aa 0x11542fe81130912 0x1b0e1ab89808a8b 0x27d24a0c1450d16)))) (q (q (q (w 0xd41f586f9011a 0x4244b846f9848e 0x161c2c486f91106 0x151401a85c9067e) (w 0x13bc276813703fe 0x14dc08089a5000e 0x116c0a1851b0396 0x13b409b81ff0a8a)) (q (w 0xc8a37cc00709de 0x19641ab8347170e 0xd4080842d1302 0x13b409b81ff0a8a) (w 0x25c637c800709de 0x10e421a829d1651 0x36443989d1872a 0x161c05a80b300ea))) (q (q (w 0x25c428c8043021e 0x151412380350df2 0x13bc276813703fe 0x4dc0ff8941000e) (w 0x214a37cc719000e 0x1a8431b49418b5a 0x1be42a289410afa 0x1c276813703fe)) (q (w 0x25062be88728df3 0x2cc03a80d913a1 0x10c230810f016a 0x23e45bc40758a32) (w 0x117c0a181450396 0xd5c5c340d9867e 0x40406c833f1302 0x13b409b81ff0df2))))) (q (q (q (q (w 0x103403a800709de 0x7fc2a28247006a 0x1c27784ed026e 0x1b84184830680eb) (w 0x14bc22d845f10e6 0x36641e8ab510ce 0x173c325842d0ded 0xd1c32c8b79060f)) (q (w 0x15f443986e10612 0x216c433852f01b2 0x23e206cc83d156a 0xa140a181cb085a) (w 0x192e15a86d88b9f 0x1fe414285cf15ce 0x40406c83430b62 0x13b409b8545006a))) (q (q (w 0x288206cc00709de 0x2cc2d887f901f2 0x13bc2768247006a 0x43c230851b000e) (w 0x1be403a80d90086 0x2ea1a1c1ff026e 0x185c04280590ca2 0x1b4425d812d0022)) (q (w 0x243a02cc2fd0b62 0x1ae436e83bf1116 0x18c3f0861100b2 0x1fe406085a10ab6) (w 0x1b842d883110626 0xd0c1e98417105e 0x10c0658461021e 0x20f406c85070a32)))) (q (q (q (w 0x15142138075156a 0x1cd4276813703fe 0x17243e587790eb6 0x216c00388670a5e) (w 0x16637c8ad50df2 0x1e0203ac18d0d2d 0x1e4205dc7c307f2 0x8845c6878b08e2)) (q (w 0x17242c385890176 0x4dc22a845b00b2 0x2e1a065c00716ba 0x13b43618101067e) (w 0x161a065c0cb000e 0x192a06cc57d11aa 0x32c06c41ff828a 0x1e52065c13700b2))) (q (q (w 0xfcc41340d98b5a 0x27c431b434387f2 0x1a843c840d981b2 0x36606c889c877f) (w 0xefc3c5455b8afa 0x16862c383bf8686 0x172409b80cb0ab5 0x146c06c40cb80b2)) (q (w 0x1ef206cc45b0286 0x156e3c089970afa 0x23522e7c2210b11 0x24c424286178afa) (w 0x22841e982210f0e 0x10c2ad85870b12 0x4dc2e480590196 0x10602084fa8ab7)))))) (q (q (q (q (q (w 0x13ee2c3857d077d 0x156e09b80590ab6 0x17f430b84850845 0x22841e982210f0e) (w 0x156c44e85870b12 0x172402c80cb01b2 0x13ec00384ed026e 0x113c02cc13700b2)) (q (w 0x16430381368197 0x21445bc40d9800e 0x4dc276860b0f26 0x32e065800700b2) (w 0x7fe183835703fd 0xc1e25d80110971 0x32c06c81ff16f1 0x32e02c8007026e))) (q (q (w 0x2de402184610081 0x2b5402c81370196 0x290c09b404180b2 0x1f3a02cc04110de) (w 0x15142bf879b0b9e 0x21bc09b84ed00b2 0x42003c041000e 0x14cc443405980ca)) (q (w 0x1040038b1a8197 0x1542003c1370afa 0x1bcc29984c5036e 0x1a84528404184ba) (w 0x4de398883081b3 0x6de003853d059d 0x21cc21884910f4d 0x7fe2c385890d42)))) (q (q (q (w 0x38c072872503d1 0x14f42808301023e 0x13a40db825b000e 0x11cc1ab8988823f) (w 0x236046800e83d3 0x47e0db811f0f45 0x11c07282c30db1 0x1c2d587eb03d2)) (q (w 0x15fc08f8831036e 0x1c043888692823f 0x6341438075113e 0x12c003853d14ae) (w 0x47c08084f1174a 0x12c1ab84fe83d3 0x4340f442cf8a7a 0x2442086c007059e))) (q (q (w 0x97444c86b705f2 0x11c16187d283d3 0x1bea086c007021a 0x125421a42cf8d22) (w 0x13fc1ac82cf018a 0xc042bf853d14ae 0xb3e086811f000e 0x47c24a8b7f0869)) (q (w 0x14f40868717008e 0x4361678045000e 0x47e15e84950bbd 0x14f408682cf8be6) (w 0x12442ec410d800e 0x6dc086855f134a 0x4362c080070a7a 0x1f8c0dbc5ab0fa1))))) (q (q (q (q (w 0x108e29e85d88603 0x434227c4e91481 0x1c2f88706821b 0x108c0038495021a) (w 0xb3c0038495000e 0x12c2086c0070a7a 0xcdc15842cf8222 0x28f421887d68563)) (q (w 0xd0c43984e903fe 0x16242d083d3173a 0x1e920ffc5f10b0e 0xd0e2c3887b09d2) (w 0x10c60868b6b000d 0x3dc07982b10875 0x12442cf82b18922 0x124407f83ca8963))) (q (q (w 0x2b82278c3d310e6 0x253c2cf44fb821a 0x13c627885868a8b 0x10c427d855b8afa) (w 0x11542a24431800e 0x1c27d8431090e 0x13ee2c08b728863 0x155c21880070702)) (q (w 0x155e2d38b4a8a8b 0x7fe003854503fd 0x7fc24885f10685 0x12442f889a5000e) (w 0x2df20ffc00703fe 0xe021a1c0070962 0xf4c3da87f70ab2 0x114424385870b12)))) (q (q (q (w 0x113c00384310686 0x1c161859e8687 0x121c27844318862 0x1c0ff83430862) (w 0x29521a1c58103ff 0x1c1a184b1021a 0xd0c25885568863 0x10c400381ff0afe)) (q (w 0x20e448d885283ff 0xd0e003810d0962 0x121c209891f1035 0x12c408688390686) (w 0xd0e00381ff0be6 0x169c42b891b107d 0x1c1a1857d0962 0x10cc54687328687))) (q (q (w 0xd0c24384510826 0xd0e00381ff0be6 0x1c0ff85f309e1 0xe3416a44318686) (w 0x11540a280cf0b3e 0xb5624385f313b2 0x10c416a855714a9 0x1c0ff84b1021a)) (q (w 0x7fe598810d8686 0x2b6416ac5e50845 0x1c0ff8495000e 0x167c00382c3021a) (w 0x4360038495000e 0x7fe24a85e51649 0x3a1a1c3670875 0x1f32211c2c3060a)))))))) (q (q (q (q (q (q (q (w 0x10c6418883f1562 0x161a227c9c310b9 0x12c636f84cb0c26 0x122c39589eb0fc5) (w 0x5e409e84b10e06 0x72c0da826905b2 0x62c097843d09ee 0x3c21a843b08ae)) (q (w 0x24404a809901e2 0xce415889e90a56 0x2b745b1833f0612 0x5e61cc83ff066e) (w 0x7f216cc2bd0c19 0x227c191433981d6 0xebc0d981a5068e 0xd408480b505be))) (q (q (w 0x161c1e98a01048e 0x12f422c81cb072a 0x5d438c8346867f 0x3c02581011712) (w 0x19641ab84f709fa 0x2c4419180c5017e 0x178419f86a9086a 0x72c16f410182f2)) (q (w 0x183416c810082eb 0x1c08684ef09da 0x239407985e08203 0x48c0b7853682f3) (w 0x1604007829b025e 0x13dc27e8737018a 0x114421986a911ca 0x1c08085f502f2)))) (q (q (q (w 0x406570810d09de 0xcda097c35709f1 0x161c2d088730122 0x10d4078833682df) (w 0x4040b784ec82f3 0xac4003416f821a 0x3b407b80b28537 0x23541018035067f)) (q (w 0xa6c2c3858907a6 0x43427784ed0bc2 0xa7a14dc0070202 0x2ba214fc117034a) (w 0xebe1e580990122 0x1f62245c08f02e5 0x2bd444a87d70daa 0xf4c1d788d50916))) (q (q (w 0x13bc14d85d30b0e 0x5bc2fa8101021a 0xb1427d4101800e 0x1c08085dd057a) (w 0x5be080800709e2 0xbda14dc2b10bb9 0xbde22888e501d2 0x80c01a833f0bb9)) (q (w 0x161c2c483d311aa 0x5bc17b84ef0536 0x1c08684ed0202 0xbc439b84328203) (w 0xbde2fa892e82df 0x253a1b0c35f06c1 0x170c27843af8b86 0x122e080857d000e))))) (q (q (q (q (w 0x2dcc4a780f102e5 0x4042bf848b086a 0x122c2f4855a8917 0x2d5a245c101000e) (w 0x13b424585e708aa 0x13bc080810d000e 0x122e5988101821a 0x16ec33481e90cc5)) (q (w 0x1b5c00881e98e4e 0x12c60de806b060e 0x18b4352805704a9 0x1aac28788990cf6) (w 0xa9c36b839f0972 0x22dc003405784d6 0x198408c42558916 0x1ac008862d00ae))) (q (q (w 0x15e15381bd03d2 0x12c208cc6d7060d 0x10a258c1bd00ca 0x9542458435017e) (w 0x10d4219835716fe 0x2aba12ac2550d52 0x162265c08500ca 0x16d43fc44f180d6)) (q (w 0x1fe412a833a89ef 0xa9c52e42558202 0x215441787e109f3 0x287422d80990f2e) (w 0xac40bc83370122 0x13b408087f9000e 0xb144444179821a 0x70c186839e8563)))) (q (q (q (w 0x132c0f48057096e 0xac43f0887d054e 0x1154417887310aa 0x1cd4213843d08b6) (w 0x144427987790eb6 0x20343e5826b0a1e 0x1a1202bc83d0ff2 0x52c16684c5118e)) (q (w 0xbb400041c38386 0x1c9c13784b70c62 0x1cfc26186dd0cca 0x15f441784cb0386) (w 0x5cc3f0887d054e 0x3c41a886f7022a 0x10d4219894f018a 0x1d6c39a80570d52))) (q (q (w 0x143c288852b0ef2 0x1fe440687cb04d6 0x219c3e58179107a 0x203442d810d09de) (w 0x122c0808255000e 0x1aa45b8843480af 0x122c2bf805683d3 0x21f415384b080af)) (q (w 0x21cc42a82b10fc2 0x10f422d8455105e 0x9ac3bc875b0e6a 0x20f43fc880d0f96) (w 0x199413786308563 0xbe417e86dd0002 0x132c39f86810986 0x15f415381c3105e)))))) (q (q (q (q (q (w 0x12c3f0887d032a 0x3c41ab811502e6 0x10cc4a781e9017e 0x1de43ad8735086a) (w 0x20343e5826b0a56 0x1f2c0bc883d0562 0x43427787f910ce 0x954003880d10b6)) (q (w 0x15fc02b848b0202 0x60808ad90916 0x122c02bc5e90bb9 0x60008007057a) (w 0x47a080c2070f95 0x34c01e411f8a86 0x23fc46483c882e7 0x5cc1d14179880e))) (q (q (w 0x2b8a0b9c8d3073e 0x2d0c0008ae11232 0x6560008ae11232 0x24920e1c5a510bd) (w 0x17bc49742558bde 0xac62bd800084df 0x12e431e819f0d99 0x1a6c36888c7118a)) (q (w 0x263c4d0847d0d3a 0xbec18783851156 0x1dec3ae8739103e 0x215c41f83d510d2) (w 0x14442878172833f 0xf5c31e89ad0dba 0x167414d417385f6 0x754173429b91d2)))) (q (q (q (w 0xc362d587fc859b 0x14a2245c19f1061 0x10c43cc44b186e6 0x21a429788708863) (w 0x13be3758b3c89db 0x1fa227dc4350866 0x14342d587f10a6a 0x122e2458731164e)) (q (w 0x1e843f381350f6d 0x2c9c28685ab172e 0x88c54a413589d6 0x1a1c154816706f6) (w 0x240432d825d0d6e 0x9ac33486630cca 0xf544bf82170392 0x20fc3e68ad7101e))) (q (q (w 0x21a441887b110ae 0x4d43fd875d0ef6 0x4d6245832509d6 0x4474859d1369) (w 0x2c7c3db4223942e 0x14342d587a10fce 0x17b44da4325964e 0x65412a8223026a)) (q (w 0x4d65a280010562 0x1c3c4d6852b0f89 0x1fb43f587e905f6 0x654593850d0b56) (w 0x5ca111cb450002 0x67c24c85ed12b2 0x21a4418881f107e 0x109c11187390ef6))))) (q (q (q (q (w 0x67e5a28001032a 0x88e00084eb0c69 0x9bc40788ef05b9 0x1f8c3e68207028e) (w 0x13ac11187fb0f62 0x2d140ca8001033e 0x20cfc2b1026a 0x17bc13642238536)) (q (w 0x88c275833701fe 0x45a28135033e 0x42bc82b1032a 0x81c10e8782826b) (w 0x4d609a844e832b 0x1eca0cfc1c91201 0x88e3e78821136e 0x600085770269))) (q (q (w 0x215a09acac516f5 0x70c42e4255954e 0x9b61b685748387 0x37e07280df05d1) (w 0x11ca136c37304d9 0x216206fc26d01be 0xd3a136c8570b4a 0x108401a85d10d46)) (q (w 0x2d1448c8ae08537 0x2aa414d87a08563 0x1c5438187e90f0a 0x1f9c3db801b0a6a) (w 0x16ac3f58445172e 0x15ec55382b10002 0x49609288c48563 0x9bc158802b1689)))) (q (q (q (w 0xb1457f42b1968a 0xba40d8836e85bb 0x60408e84670272 0x5f219bc1d102fe) (w 0x1e8409e86d1024a 0x271405081f50d72 0x2852092c30f0106 0xf4c09287d105ba)) (q (w 0x1fb420f87850072 0x168c20d87e9080e 0x143d041258bfe 0x1f9c2bd86fd066e) (w 0x1fac3c287e9024a 0x107c01c85ab0fe6 0x42d183d30836 0x151a092c2b10bfe))) (q (q (w 0x5dc2ba85730a2e 0x17fc1c784ab05e2 0xd341778b6c82ef 0x248425580a9157a) (w 0x1eda054c5ff071e 0x1ae412188d31296 0xc3c05089c50f42 0x2bfa050c3db05f6)) (q (w 0xe3c0bb84b301da 0x1e1405087e90836 0x1fb43f985ff0002 0x2b7c3f440a18fce) (w 0x93405487b70f42 0x1f44050841f048a 0x80c00085ab0fce 0x28615881250e62))))))) (q (q (q (q (q (q (w 0x1fa420d82dd02ed 0x1e843c283db000a 0x8ec2d587ed0f6e 0x4050822f0472) (w 0x28615881250e62 0xf2c0bc838f01b5 0xac42ff80a1080e 0x1e143c487e88143)) (q (w 0x16ac3f687b70f42 0x8fc124824b02f2 0x49439880a11122 0xc92050c2b10bfe) (w 0x8e433f8aff054a 0xac400085a30af6 0x9343c240a98142 0x10f418182770d66))) (q (q (w 0x12bc101857b0dfa 0x3b450985ed0b46 0x223c3f4841b0152 0x2bfc2f685d90a56) (w 0x111450987ed0fce 0xac400085ab0fe6 0x168a050c7310142 0x2a6301841f0496)) (q (w 0x2842d582f71425 0x17b407f40a18562 0x101c1e585ab1426 0xac050c2b10142) (w 0x2922050c0a1166a 0xddc1698887038e 0x199435b86cb0d0e 0x6f415486630cd6)))) (q (q (q (w 0x1a410c8a5d1276 0x36e13583d5020a 0x107c07fc24d0b45 0x1a4104861a824b) (w 0x5e61af803c82ef 0x15d20fac5b51011 0x268c410422f8722 0x21ac420885f10b2)) (q (w 0x15dc05042439066 0x23f448e8b2e8143 0xaa62d5880e848b 0x9160508873048a) (w 0x1fe43f3891d0f6d 0x916050824510e6 0x2472158c0a10675 0x242415880a110e6))) (q (q (w 0x52c26241f583ea 0x1f9c4f187b685a7 0xb763fc87f10fda 0x296a0fac0a103ea) (w 0x2042181ca670436 0xc0c53143258b62 0xb5459c8b59064a 0xb74050824503ea)) (q (w 0xdec1a941f58142 0xc4448b86df0c82 0xeec23e835285bb 0x221a181c6530c7e) (w 0x130c0ac83258a62 0x1a2418186e30992 0x1a9c307831105ba 0xb76135862d0c2a))))) (q (q (q (q (w 0xb7428784490231 0x774096812700b2 0x131202cc26b03be 0x13408cc53302b2) (w 0xdec51485110c5a 0x1adc46f8687060e 0x19ac33288b104ba 0x9ac02c86690cc6)) (q (w 0x12dc02083a680b3 0x4641d342dd825a 0xe8c16e84bb0a22 0x1adc46f868706f6) (w 0x19ac33288b104ba 0x1940ef86690cc6 0x1de43ad873500b2 0x9ac417883d10b6))) (q (q (w 0xb76279842710ce 0x282a181c14d12ed 0x10ec01f807b01d2 0x1bdc354835908c2) (w 0x22c16281fc8623 0x1ebc01a83030622 0x1f2c1018a9310fa 0x1ac22681bc8607)) (q (w 0xac418182dd0623 0x219c13580db0f2e 0x20f43e5880d1672 0x1d6c3bc882f10aa) (w 0x28443980010e6a 0x1cea06dc1f5048a 0xb5443741f5848e 0x9162da85b110c2)))) (q (q (q (w 0xb762d880d510dd 0x21f2181c1b30a45 0x121c067433783b2 0xcee1c78748819f) (w 0x70207ec48f01f9 0x17ec0f041c187fa 0xd4e24c847083c3 0x19f21afc3e11315)) (q (w 0x10fc37a436f850a 0xdee1f6861e86ef 0x72002c3f10009 0x1134163401d87aa) (w 0xbe009802e858f 0x268a188c3d50621 0x32416443a787d2 0xf761ee8a328593))) (q (q (w 0x176213ec20904f9 0x15042f683f1915a 0x150424b85d887fb 0xbe028802e888b) (w 0x9f2028c3d50bad 0xb54158427d87aa 0x112605087f91672 0x19406981db00b1)) (q (w 0x1b4446988c50746 0xbec05b83a70d3a 0x112443382b109e6 0x1d6c3bc873510da) (w 0x20344398855105e 0x36c40e830f084e 0x216c41e87f903b2 0x2843fc85ab0142)))))) (q (q (q (q (q (w 0x19628882ca80b3 0x34e2d582dd10d9 0x16206dc38b0a39 0x16605087f901a6) (w 0x12ba0edc0a11661 0x19a158c41d0216 0x130c08c803d0102 0x23ec343836100ca)) (q (w 0x19940de88b104ba 0x24ec10c86690cd6 0xac43cb88d500d2 0x5cc40e81e9022a) (w 0x21bc06785e70a56 0x219c27b886116f2 0x1de439a8427048a 0x126441e882f10b6))) (q (q (w 0x2843fc880d04d6 0x1640ed84550b72 0x28406987f8807b 0x12545aa403d807a) (w 0xc1a02cc5b90b56 0x164015406794d2 0x15dc5304081807a 0x20601e80590102)) (q (w 0x16404085770ff5 0x3bc4f24059807a 0x258c3f2408181f2 0x16ac53040cf8f36) (w 0x456558879a81a7 0x46612584211639 0x34a0b9c57715c1 0x15dc5c741db8aee)))) (q (q (q (w 0x3ec4fe42458ffa 0xac6300824903a2 0x277a165c4e701fd 0x125459c42dd8492) (w 0xf602c87f9007a 0x243a183c5070ad9 0x1bf2187c6bd04ba 0x35c4204361807a)) (q (w 0x1f2c2bf8b2e8717 0xd861b0803d0ff2 0x1f8a0bec15d02f9 0x17ac59243a38b4a) (w 0x63c00743a7892a 0x340c9444986b2 0xb24224c44906ba 0x96c239826501c6))) (q (q (w 0x10d421d8367139e 0x16141b0844d818e 0x184224444f8aee 0x10e4151804701c2) (w 0x3ec4e78267155a 0x113c06880f501f2 0x11262bb858506c2 0x182227c4f103b9)) (q (w 0x7b60688aad03da 0x108a233c25b0961 0x31c4688495051e 0x1852238c2c30847) (w 0xb0c589448b96a2 0xc40948166896f 0x154a094c6270c5a 0x64a264c38504a2))))) (q (q (q (q (w 0x12c453c451d955a 0x1862291c359085a 0x63c0638265085e 0x11262bd8448885f) (w 0x13409481c50c59 0x1c2c53f801d055e 0xc4c46986cb0cbe 0x1b7437186e504ba)) (q (w 0x13144c386e10106 0xf5410381471422 0x4f41878712803b 0x8d448681fb00fe) (w 0x9f20a3c8710566 0x1ae436086650c9a 0x20414d41c5819a 0x743d8825d89d6))) (q (q (w 0x51c1d181c50f32 0x21a427688ab103e 0x21c4562877b0eba 0x94c42e87cd0e72) (w 0x9b4224858506c2 0x244c2df401d9396 0x17c3cd82691562 0xacc120800f0116)) (q (w 0x104317405f921a 0x1ac417e827b04f2 0x2ac430881bd08fa 0x1e6c03482091586) (w 0x10cc35b89d48083 0x15344bc84b10d9e 0xd5c291805f0f66 0x7ec51a807f0092)))) (q (q (q (w 0xd841598235121a 0x272c22583d50b0a 0x1434224857704da 0x974020405f90d6) (w 0x143402f8ac10fca 0x1d7c3be886b0486 0x1bf42d2885f0e7a 0x272c1ea801d0896)) (q (w 0x16141b0825304da 0xd842bb84710aee 0x10641d801d8b0a 0x1dec3f181c50f31) (w 0x1042f7811e80bf 0x762bd8449003a 0x2a440ab82b11619 0x11c0248515073a))) (q (q (w 0xacc11a81fb146a 0x106224858506c2 0x139c29583070971 0x2b1c4c386d103a2) (w 0x207c09a82fb0d72 0x1ce4562805f0232 0x17e1ea86010f9a 0x88c52381190f35)) (q (w 0x1ecc3f2812b040e 0xac406f8b0e8117 0x18040e884e70492 0x169404541198aee) (w 0x94c1ea805f0896 0x1040e181190dfa 0xd84224801d0aee 0x16141b082570b0a))))))))) (q (q (q (q (q (q (q (q (w 0x15dc55085771396 0x742c28361074e 0x15dc06b401d8af6 0x287a020c01d1082) (w 0xadc2bb883f0846 0xd84224801d0082 0x24c310401d8b0a 0x17e2338b0e8083)) (q (w 0xf241e582f3007d 0x814106879c8117 0x10ec39484348233 0x22c09ac0f1023f) (w 0x124c226408b8796 0x51e00e85770af6 0x70e2bb857b0899 0x20c440f82fb158d))) (q (q (w 0x7ee2bb8b44838b 0x2644864147828e 0x8360a3801d046a 0x2704111c2b50f59) (w 0x51c27d8467085a 0x139c06f4241803a 0xd0206fc60103a2 0x37c02fc24100be)) (q (w 0x51c2bb824909f6 0xad400140df803a 0x51c20583cb01e2 0x37c5504241803a) (w 0x7424985770482 0x124c2bb805e81bf 0xa3c007405f803a 0x4ec0ad81228483)))) (q (q (q (w 0x88c120818f085e 0x124c00e84fb04b6 0x8340a3801d00be 0xb2202fc57701be) (w 0x2a1a06fc00f00b6 0xf2c18b80df031e 0x15dc249840b0792 0x15dc550801d00be)) (q (w 0xadc2ee405f83f6 0x28456681c281bf 0x7600e805f0922 0xafc55682f11555) (w 0x2344007405f818e 0x4ee14780c7060a 0x9920a3c3a30fc9 0x56e5b0818d0606))) (q (q (w 0x1e62106c50d1271 0x20fc41887cd02ee 0x9060d881388447 0x1f343d880050f31) (w 0x25ca121c831103e 0x1f3c3d982770232 0x20cc41088110fca 0x4ea08cc1c50b4a)) (q (w 0xab411141c58912 0x5e45c54223901e 0x9cc33888d30862 0x88c41483db04ea) (w 0x203c3f187cd0f32 0x20c439c88710ef6 0x9dc0bb4179907e 0x20443f287cf0f36))))) (q (q (q (q (w 0x5e42d288331082 0x2c3c0ad816e82ef 0x720adc489018e 0x56c00e405f80be) (w 0x28820adc5771542 0x5da0bcc04908a6 0x1264213813b054a 0x17fc273812482ef)) (q (w 0xc8c19d81770232 0x145c5b4889f053a 0x7402f8133031a 0x56c129857b0aee) (w 0x7424485771542 0xad40bc8a3480bf 0x17c2bb801d1542 0x466063800280bf))) (q (q (w 0x17e00e848900bd 0x49606380f70005 0x17c24284070796 0x1214050405f803a) (w 0x161437e805f00b2 0xb0c0504059803a 0x7402c848715fe 0x1664cf80b6803b)) (q (w 0x15dc55085770275 0x17c15a81c280bf 0x2861a1895680bf 0x20c442b83d5107d) (w 0x32405088ba82b7 0x32615f81c48143 0x207c10283d70379 0x20fc418872f101e)))) (q (q (q (w 0xb44542801a82ef 0x21ac40887e50a1a 0x5544f281770b4a 0x5de37e8585027a) (w 0x203c56b8205033d 0x67e434872f0f62 0x20443d9850d0c39 0x67e0cf85a510d6)) (q (w 0x5dc269831f13ca 0x18c03e82690dfa 0x3dc0768075087a 0x3c4a782c9054a) (w 0x3242c2828f038a 0x15dc2bd8133008a 0x23fa03ac01d00be 0xad403e8075081e))) (q (q (w 0x71400782c901ee 0x4cc2bd8045051e 0x12ca03ac05f0aee 0x3b403e8593083e) (w 0xa3c0e2800f0592 0x4cc022857b0aee 0x137c02f81790726 0x67a022c01d00ea)) (q (w 0x9a40d78123029e 0xafc15a80c704ca 0x15ec37e813b054a 0x15dc00e85850266) (w 0x20ec022818f00be 0x63428b8500808b 0x20ec29d813300eb 0x11600e804500be)))))) (q (q (q (q (q (w 0x17e41981151081 0x99a064c4890089 0x3ec0f641158a3a 0x273c130413381f2) (w 0x4cc007835914f2 0x15ec02280c701f6 0x2a82064caa10192 0x32406380fb11a2)) (q (w 0x28d2064c577008a 0x29e418c82f506e2 0x11400e80c901f6 0x2082099c83b06b2) (w 0x210442c886b07ba 0x2dc34f897482ef 0x21a441f881f10ae 0x5e60bd81770b4a))) (q (q (w 0x90c482824b0db5 0x5dc2d28831107e 0x22ba0bbc03b102a 0x56c482419f846a) (w 0x24120adc831107e 0x16944198841157e 0xdb401b830902b6 0x29e4040843d125a)) (q (w 0x18c070835700fa 0x3c03080d1146a 0x122407c84750266 0x234400e8577111a) (w 0x32407d80c71076 0x29e201bc0450926 0x1f61ac82f5106e 0x2061d086ad12e9)))) (q (q (q (w 0x21a441f881f10ae 0x21ac04088208267 0x4cc2d2884110b2 0x13f40318a79087a) (w 0x1f4007870500c2 0x133c269815502f6 0x742bb80f908ea 0x3ec063883b11a2)) (q (w 0xdc40a80c9033e 0x1f602284890926 0x29e421e817902ed 0x1f4184831f05e6) (w 0x3e42448475006e 0x15dc063888d01de 0x11424980c901f6 0x164c2cc82cc806f))) (q (q (w 0x3bc01b84e1155a 0x3ec063801d0192 0x234458b4037808a 0x31c0cf883b0a76) (w 0x136406482b101f6 0xde022801d006e 0x11606382c30229 0x1f624a82c30231)) (q (w 0x66c4e34037806e 0x7f2040c1510472 0x127a064c2bb046a 0xaa43f341338d8a) (w 0x6c102888482b7 0x3c4100417784ee 0x66e29f88bc82f3 0x67e2bc860d096d))))) (q (q (q (q (w 0x67c15b84950231 0x31c47241198afa 0x70e1608a30833f 0x46624a819f0231) (w 0x24d419b858b1539 0x17c42f9887b0b02 0x14fc4c985d90bc2 0x15e424a81c30232)) (q (w 0x67e063811e8233 0x12540e1c2c314f5 0x6d208ccb330232 0x5a60e582df02d2) (w 0x29ea0daca090b15 0x116c16c41c5928a 0x15042ec8a7b0af2 0x5520e2c1c503db))) (q (q (w 0xb1428084570316 0x133c26e855f01e6 0x2d340e2831f003e 0x150424a8a7b0bb2) (w 0x3cc53d42238232 0x464111848711ca 0x2ddc07888e48233 0x254416f42238922)) (q (w 0xf441e480eb07a6 0xa0c4118a6b0342 0xb0c063860d0312 0x116422d8a9d096e) (w 0x15e40508b0f097a 0x2ccc08c82230922 0x46429f86388143 0x2862be8ae10142)))) (q (q (q (w 0x2dda075c5410c71 0x124453d81c501ee 0x2e0a0c4c0a10232 0x3dc0d0c3cb07a6) (w 0xb5453d80eb0af2 0x46405081890922 0x6040d8856e8143 0x21dc2c540eb839a)) (q (w 0x12442438b7c8233 0x15f42bc8a9d0af2 0x88e2bc8b7c8313 0x90e5998189161d) (w 0x2ab212bc5f30bb9 0xadc12b425d818e 0x99e160825c84af 0xf4c1e486eb1565))) (q (q (w 0x88c0c480a10b0e 0x1f341fd879884db 0x23a42018a1b103e 0x116c0c480a104da) (w 0x90e2c082230486 0x90c2bc857d1539 0x169c2be8aea8487 0x15e454e85811152)) (q (w 0x17d406f426d8afa 0x9e450d8aea84f3 0x90c0c4826d0afa 0x9e620a8a9a84db) (w 0x15f42bc826d1539 0x114421986eb0382 0x6260c480a10486 0x7060c4857d08e1))))))) (q (q (q (q (q (q (w 0x28424a871911d1 0x3c446640a18446 0x88e35484350642 0x90e4f482d90bb1) (w 0x2dfa136c2c30bc1 0x10d41ab80bf0376 0x1afa13dc6a90866 0xd5c1c988e501d2)) (q (w 0x2840c484510866 0x1d43d5427d892a 0x9f429e848280eb 0x28624a81890142) (w 0x15f443681c116a5 0x161a050c5790142 0x130c42e418993e6 0x9f624a8b0e8383))) (q (q (w 0x9f425e82c304b9 0xa3e12389cc84bb 0x47a12ec25d1665 0x21dc2c4429b85e6) (w 0x2e3449587808553 0x41918344855b 0x11c407881c50796 0x196412e86a9082e)) (q (w 0x28421a857d0866 0x15f413e8b82838b 0x1741da83d30af2 0x160424a8435038a) (w 0xabe238825c838b 0xd44df8a251661 0x17743068b8313e6 0xd3c2bc8323169a)))) (q (q (q (w 0x40508395068a 0x7b422c845b055e 0x7141d4825d092a 0x16245c680ba83db) (w 0x2640488b831662 0x116c15781ed0796 0x15e424a81c50752 0xa3c51240bb8b02)) (q (w 0xf2c3068189137e 0x3a40788b310bba 0xeac21a8471129e 0x15e424a857d075a) (w 0x160405080bb04ba 0x7f41548b308177 0x4191834b014e 0x3cc0788a7b11d6))) (q (q (w 0xed402e84711616 0x114435485790822 0x121c47280a10afa 0x2ba202ec25d0176) (w 0x845208b89029a 0x2cc419e85f50766 0x3c40c584ad095e 0x11c40b7800f01d2)) (q (w 0x1aa42bc841100ba 0x2394050857d08a2 0x160412e80bb090e 0x2ec24388e5018a) (w 0x8401a824e80bb 0x136c0864021815e 0x2841ff808a814f 0xa6c2ae83448117))))) (q (q (q (q (w 0xb0c136843b0bba 0x1740538417018e 0x2ee24a85790142 0x15f44f981b51539) (w 0x12f413380bb0116 0x95c2bc849504fa 0x22e599849500ba 0x2aca05dc29b0875)) (q (w 0x2ccc04584951356 0x3160e7856c8117 0x125402e853d04f5 0x14f403a410d8116) (w 0x1c4010407580ba 0x27cc0da4021882e 0x3b416280f70042 0x2541e540218bc2))) (q (q (w 0x3c598802107fe 0x15e4050857d00ea 0x6ec52b81a7092a 0x174045853d08ba) (w 0x862c0810d097a 0x6ec01085f30189 0x29c086845d097a 0x22c29e80a10af2)) (q (w 0x17c4209402180ba 0x28402e8021090e 0x176409882c8043 0x1f2a03ac0211349) (w 0x19641a4408b8afe 0x28638c83ca812b 0x2d8c1e583170269 0x29e01083d3173a)))) (q (q (q (w 0x1f5a062c0b70ffd 0x22a086c801112a 0x2072045c79714ba 0x1b543a8413585f6) (w 0x941e08750829b 0x1d456c416f8052 0xaac0f7407d80fa 0x150c136414b8296)) (q (w 0x62e2f480de8313 0x1efa0d3c21112c1 0x5720e2c7d90416 0x4ea08ec1f5023a) (w 0xb0c46c415d8582 0x7be03e849503db 0x29ea12bc3af0bb1 0x4840aa425d858a))) (q (q (w 0x9b62f98b6e84cf 0x177213ec53305a5 0x29ea14dc5e11642 0x113c1cf42a9857a) (w 0x135a157c8d30cca 0x4f43d784d113c2 0x19c434389bb145e 0x53c25f82ec8563)) (q (w 0x10f431681e90c1e 0xabc096812709e2 0x1cd4514897f0f5e 0x77c46987790eb6) (w 0x132c135866503ba 0xcdc13583110562 0x1f2c3f0880d107a 0x10ec43383510afe)))))) (q (q (q (q (q (w 0x1fe4010882f05aa 0x3cc5a682a50a82 0x2cbc154825d14f6 0xd843fc885510e6) (w 0x7bc24a802100ea 0x3408f407580fa 0x11624a80c7008a 0x17a4053857f0231)) (q (w 0x1f603a84950bba 0x23340a9895d14d5 0x150c03e80991472 0x125403a89e90d2a) (w 0x3cc05d88cc80fb 0x1f457040a781ee 0x11424a8075014e 0x201c062880a808b))) (q (q (w 0x29ec1d7844480fb 0x31624a8075008a 0x12542ee85c30445 0x466062804500ea) (w 0x2ba408fc0911601 0x125403a80570232 0x46404c80a08233 0x6d2050c075092a)) (q (w 0xf2c1e982c5057a 0x3dc4668321023e 0x1140508b4d018a 0x29da050c49500ea) (w 0x254405540c5829e 0x29ac0628b9d0076 0xd5c23980e31146 0xf2c21d8435084a)))) (q (q (q (w 0x3cc1218907119a 0x29ec2a080f701da 0x125403a80a10042 0x47c0da40c5808a) (w 0x23341e5832107a6 0x28414d8b4d01ee 0x314022849500ea 0x96c25887168233)) (q (w 0x47c46682230642 0x168423880210122 0x8408c82bd04da 0x284022849500ea) (w 0x2640d040c5818a 0x1140508471018a 0x67a022c075092a 0x2860f68189063a))) (q (q (w 0x60c32486e709e9 0x17143e5826306f6 0x10d4145879706a2 0x12dc048852b0876) (w 0x20bc1618639018e 0x1fc0c5880d0042 0x219c28480a1119a 0x12540ff81ed10c2)) (q (w 0x286022885500ea 0x11443080451532 0x1c32050c0a108e2 0x28427b40c59472) (w 0x207208cc04510c2 0xc6c1e9813500b2 0x23341e5843d0612 0x20bc53d80f7129e))))) (q (q (q (q (w 0x16616a88670042 0x22a093c25713d1 0x232c05b881d023e 0x49c29584c30dc6) (w 0xb544338021105e 0xa9c184805910b6 0x1f843fc80d5101a 0x203427c87ca80b3)) (q (w 0x3dc3cb80570afe 0x1f8402c88cd0122 0x15e3fc8021105e 0x88c1c2843d1341) (w 0xd4c16a8867103a 0xc2442a8021105e 0x131a02cc099119a 0x80c13580691056))) (q (q (w 0x1c340fe87cb027a 0x16408f87970afe 0x20343fc8021105e 0x2334184885b130a) (w 0xb144f4852b0132 0x1d424a805704ba 0x464050804510aa 0x21b40508b5280af)) (q (w 0x15dc022c04500ae 0x8401b8ae080af 0x133a02cc057008a 0x29ec5a6831f0b26) (w 0x7402c85410bb2 0x1d60108045092a 0x96c2338a5f0a01 0x137c26884350117)))) (q (q (q (w 0x15c0cd80f300ea 0x7402c8a7b0a82 0x840228037092a 0x22c2ce84d080eb) (w 0x3dc03a84350796 0x66c02b803701e6 0x1642a085d914f6 0x11424a8021003a)) (q (w 0x15e24a89b4808b 0x10d405d84a50791 0x1f8a02cc045090e 0x20fc2fa880f034e) (w 0x8402285e71062 0x3f4346879880eb 0x20c42fa880f018e 0x22e02285e70042))) (q (q (w 0x1d402cc0c700b1 0x179c57040758116 0x2be203ac075008a 0x11544a7408b8042) (w 0x11424385dd0143 0x22e03a808b016f 0x1d404580a70d75 0x169c03ac045090e)) (q (w 0x2b82045c02114aa 0x1d42dc808b00b2 0x1d42dc8ae1096e 0x1142f38a9880b3) (w 0x2b8202cc05910c2 0x16602c84b7016e 0xbaa03ac6ef0aa9 0x22e57c81b7112a)))))))) (q (q (q (q (q (q (w 0x101425286a90641 0x11424388ff119a 0x11c444a815a814f 0xc0402285f50bce) (w 0x16402285e708e2 0x114243815c8177 0x1142f38af881ab 0x845cd85ab0042)) (q (w 0x16405d85e701aa 0x26405340d5808a 0x354022848704ba 0x112053c0590176) (w 0x2dc23840a18142 0x10ec20286ea8177 0x3dc07988ff119a 0x35602284870d76))) (q (q (w 0x35402b8b0b0115 0x121c4cc80bb016e 0x1640538021008a 0x6b40d982e480af) (w 0x145c502856c8117 0x2d4c2388058814f 0x15c02285e710da 0xb0c0508b3080b3)) (q (w 0x16402284870bba 0xff40b9405780ae 0x15c010801d006e 0x2254408401d808a) (w 0x285400e87ee8043 0x15dc4d840458dda 0xcb401784a080af 0x1ac446985bd0d8e)))) (q (q (q (w 0x27421f884c805f 0x272c36a8b4880b3 0x10842bf80a18716 0x21b205bc40d082e) (w 0x2ee2c3884b0b52 0x7421083d3052a 0x281c55140d5816e 0xb8c15b857f01e7)) (q (w 0x7407940fd803a 0x29406a80fd0bd2 0x2dc12383d30842 0x29415b89f8814b) (w 0x12a052c0b701aa 0xdac05bc29102ea 0xc64039834d0696 0x3dc084800f0de2))) (q (q (w 0xd409880a50112 0x5f2044c4e3048e 0x224047803503ce 0x29412381090de2) (w 0x35400687c881ab 0xd4048810900ee 0x12b203bc089014a 0x3561c48347125a)) (q (w 0x10dc2bf88730175 0x2ee006829d125a 0x20f431286c506ed 0xe82079c82f1096) (w 0x161c079405980b2 0xdb421b80f384aa 0x2ec1a3837d0cb2 0x342bf80d510e6))))) (q (q (q (q (w 0x3e427584e900fe 0x3ca05dc0f7016e 0xd8c21b857f10e6 0xd1c1be838906da) (w 0x1fc05d805b05fe 0x16e07b80b709d6 0x1aac4638a070381 0x2ec02c81368177)) (q (w 0x22340c885050a56 0x21cc2bf82550a42 0x3c4256843706ea 0x3dc05b804901f2) (w 0x263458a8ad280b3 0x11b414a82e30bd2 0x11b2000c8730002 0x340008ab30516))) (q (q (w 0x79447180a08003 0x3402c83730002 0xcbc199832305e6 0x2dc024805b0612) (w 0x3e4378806300e6 0x91c01a80f70212 0x3c42748089014a 0x1a000c07709d6)) (q (w 0x161c5a44007803a 0x62c0800080b3 0x202dc9e71061 0x42414740018122) (w 0x4740bf40018002 0x212a031c247006a 0x745a585870b52 0x103420b842107a6)))) (q (q (q (w 0x10841e980590002 0x4e2000c57f0002 0x91c54181f5029e 0x16601a800103a2) (w 0x3aa039ca4b1541 0x17ec03984cd0662 0x5a4174833f057a 0x1640d881a3035e)) (q (w 0x74454181f50212 0x20c202cc035048e 0x2744268857087e 0x1de287870880e7) (w 0x2265118a2b0ff9 0x207a04ec6b50145 0x283c41a40a185f6 0x213428588468147))) (q (q (w 0x1f8c1af8870814b 0x26c205bc799101e 0x2ee2d2830d006e 0x3563f2801d0fb5) (w 0x3ae3b9801d0ef9 0x3ce301841b05b9 0x3f61e480f90799 0xe7a08cc40b0636)) (q (w 0x2dc41f411d8142 0x49e0958160816f 0x75a098c43f148d 0xfdc2504135835a) (w 0x17bc1dc4137820a 0x2914356895e8273 0x296441a415b887e 0xe14028415d904a)))))) (q (q (q (q (q (w 0x5ce30185a282d3 0x91c4794175847e 0x9c0f9874682fb 0x3bc336417f804a) (w 0x62601a8a3d01df 0xb8a0c5c22d146d 0x33a0cdc5fd028a 0x17e420805f0b82)) (q (w 0x33e125840f0b45 0x67e0a884dd0c9d 0x686089841d051d 0xb920d1c73712dd) (w 0x840c88283056a 0x1f942688107029e 0x6ec28b8327033e 0x8626e853b0ada))) (q (q (w 0x14140d3c1a31495 0xc9c01085170a76 0x137429d886f0ada 0x38c055878c8043) (w 0x12d424680f908c6 0x6ec2b281070966 0xd8c0d341ad87a6 0x14ec0d684ff0ad6)) (q (w 0x21bc3f288110b1e 0x73426e816b02da 0x860cf802103a2 0x13420b5c2f11361) (w 0x8629d84dd0042 0x14ec02381a709fd 0xc7a0d3c1cd09ba 0xf4c256834f091a)))) (q (q (q (w 0xd941aa84cf0b16 0x13740b684ff06ce 0x67c3f288110422 0x73429d81a70096) (w 0x5b629d84dd09a2 0x14ec0238a911365 0x41c02541a7839a 0x158c0e6816d034e)) (q (w 0x18142fc88710ad2 0x128c13d89b0820f 0x17e429d856f094e 0x69e05f843882db) (w 0x14ec26781a31362 0x41c0b685170376 0x20820d1c5f909ba 0x5ac0d141ad920e))) (q (q (w 0x41c26e816d0a2e 0x5ae43780210bf2 0x5ac28a838d0add 0x14ec4378021020e) (w 0x43cd402189ba 0x12a2083c215165a 0x21bc2c5897d035a 0x2044108816b90b2)) (q (w 0x67c3f2853b10de 0x41c410416d8042 0x21bc0b6897d02d6 0x21640cf87e50a76) (w 0xc6c21240218042 0x14b2083c3d10796 0x5ae025846f0396 0x126a0b6c6af0239))))) (q (q (q (w 0xefc43a405d80ba 0x68e30282ce833f 0x4da0d6c18f04c9 0x234c0334137870a) (w 0x229c13240678da2 0x17602e88268363 0xeec1e08477141d 0x14141b4835a836b)) (q (w 0x1cdc53c41b78a02 0x7062fe85ca8377 0x736089841d0969 0x1eca0efc29711b9) (w 0x16a43d441e78b4a 0x77e0ef81e483d3 0x7520f3c01d03cd 0x1dfa0d5c2e30356))) (w 0x289c3ce8221137e 0x1d58f3e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,905329640121639065),(1,999919526551707802),(2,382846104058011673),(3,136355080093915),(4,954862087989067925),(7,13020446866),(8,210470662604424519479910858758),(10,983045),(13,14020088505352482988085),(14,2089179),(15,1148547113099509926),(16,76775940216086230847529086),(21,140204444532860),(22,2535581006037317224051904484605958),(23,464161267235808541433190455321015005577256),(24,145140366901257),(25,145140367032329),(27,136903896236219),(28,13423018121),(29,13423149193),(30,69521315265632343302275125),(31,122060489179287),(32,7932928714643200041113),(33,139104127639708),(34,12483272762),(37,13691617436),(38,1751943139087745030),(39,12080996517),(40,3579078225700204445769),(43,17047691482),(44,72846340961473636802568345),(45,138553096568916),(46,7140002459411913190439479361077332),(47,42207329826767848812338004704327565365),(49,574473698879504701157432172697),(50,195720653479981),(51,8458032227579773069853933160235014),(57,1135030266031145053),(58,1873559574641508400),(59,14315182367881767813124),(60,1333096279584350215),(61,954862087519248530),(62,812161209585428508590482178112),(64,136904701305001),(67,1252030384833749010),(68,17047437498),(69,9445800424966601416864),(70,968380583385440407),(74,594281344819616400200514977928),(78,103064173001323283021463560),(80,1135017065582338117),(81,8043744286523381202967),(82,1135035763588440154),(83,9445818464107142906029),(84,1121523865665151129),(91,628949710179680156028664512609),(92,131956026089584),(93,1144052860529049725),(98,1148549312122904759),(100,1148554807130644630),(101,118478899786350506201448454),(102,12617996332616766644249),(103,9445854489604284489881),(104,14966816955),(105,17047715899),(106,100064014581814),(107,138552827437142),(108,1144053402029727841),(109,77380587593332631518388400),(111,1153061707239137467),(117,8456454161),(119,67405584405329955557417096),(121,1121520015763841193),(126,14497276102),(127,9445854489604351402137),(128,9150395774467387613225),(131,614088083216772623535688581270),(134,954868686333616212),(138,1053946778960019610),(139,1071985916615409820),(140,136904701567177),(141,1878024136908111907),(142,102767992727044730833797205),(143,122060220735641),(146,122060489056407),(147,10920724722355467001894),(148,4326747475466501712712138131430251301357879300),(151,1071985918763294925),(152,29319808815912930834153497),(153,12654903335411560087584),(154,131957301706929),(155,106389641527147772022104089),(156,140204444410049),(157,9298217481122535162043),(160,140203706269847),(161,139103053766828),(162,139101912703165),(163,139654889652278),(165,11437445232199427612719),(166,117655865040903),(169,1040435979809480854),(172,11806208974138999431207),(173,34155733495851972295204889),(174,841865121067388864222605295636),(177,10920765254751643549704),(178,188573156950054),(180,4169401059855831834697),(181,42539778817445652676091773640798077081),(182,127248740574240971621597269),(183,188030850367495),(185,9187523507530461880504),(186,9187523507530461880501),(187,37782916774043986510127124),(188,104465886920859),(189,954869236425367636),(190,77380144655278988214927513),(191,170436516577287),(194,77380144857966262831554733),(196,7969961824275611852953),(197,968378385771700377),(202,819738698890780713),(203,72846082657525256110481568),(204,139104396091548),(205,76472860044298904206246048),(206,11806208971939237896224),(207,1117015867118518361),(208,8301940162808614428822),(209,72846082666534654589804701),(211,120960977551517),(212,594281343638898664397738393736),(213,633897842784590576046870692000),(214,1058449279075770522),(216,12617998506),(218,846816880043668548626879799366),(219,1071985918561763498),(220,1067481769648562348),(221,1058469622255935660),(222,27808540860932401333182484),(223,1396176911138742319),(224,9335115474518916210876),(225,1148547113099706555),(226,7896026217644036898873),(230,77379554481075717200683161),(234,810740300024061992),(237,17047691323),(239,633901773564549400996802396320),(240,9335137998014611415233),(241,1071985916682657962),(242,139103322218668),(243,120407798554664),(244,119858042740776),(251,1085498367852232860),(252,1153044113106895024),(253,17047691450),(262,4612194975768721924169),(279,633898146602654643219580125360),(286,1139539911093215405),(288,130304208838818),(290,139654688358458),(296,2292105426830756147328236197560324),(300,963886881912594521),(307,100067035119783),(311,140204444467393),(316,77379554490089514330497177),(318,1612350795918270511),(321,112163139592379),(326,1058449279075852442),(327,65289410719595254227607702),(329,76473450484245342916714665),(335,76171108344352201986490524),(342,819754098429468729),(343,69287875479875414630545204979186139142),(355,29319919505400516070252573),(357,9445854494552153727129),(360,11437274093764252966950),(376,123709890977964),(379,140202833854657),(389,76473450484245892672528553),(394,12027736546106405347394),(402,118478899786350504053964806),(412,104465954168993),(415,972882535221764232),(439,140204712665275),(443,12986944727088997507152),(444,7971749568271295158981466295238660),(448,1148548761762881719),(451,968378385771602073),(461,8670965130571285889173),(465,138550679953462),(466,1396207697866981431),(476,140754602877121),(498,122060287959223),(504,17181958382),(509,66525352861721),(510,1148554809949610209),(512,1121518367436087494),(524,1013430327111508121),(544,7932969249239876427929),(545,12544195846072802320452),(546,1153061708111864023),(555,999919528095088794),(581,534982368799151339983593044369800909946884),(596,9372063005311704744025),(606,121510733455532),(612,4103490942438335451143823484557712608754450436),(618,968380035307593881),(631,8486502191234794717339),(632,25692219556204164505796614),(659,139650191564854),(662,77379554359467530467483801),(666,563009333559468105),(668,311994441502579288906634756102),(679,1657386792662081613),(688,7969822202790015082632),(691,1144019870549000313),(717,4058747618660606091289),(734,3481929),(743,8120606745),(763,77380144799411771899748512),(778,14499483139698522718212),(780,112162871140533),(785,138553095847995),(786,12618009845614873600022),(789,3252489),(790,14315015698961427202052),(792,14610163604140780027908),(793,140204444491966),(797,127008023060633),(801,3186967),(807,1085496718383702182),(809,3514711),(815,3547433),(816,3186987),(818,3416373),(819,118210252177591),(823,138553095848043),(825,3449143),(826,122060287959193),(828,3547447),(833,1139516821147672730),(837,1139541013624791229),(839,77380144857966264442167465),(842,1148557009375445182),(848,8120967253),(854,2892117),(855,3449173),(859,3383639),(869,3514721),(872,3416421),(873,3449189),(874,8120885333),(879,3449191),(884,9445602263833815416985),(885,126457461932231),(888,65289410679062857581273236),(889,3481969),(894,2039860),(895,3416445),(904,8120705065),(906,4612122914324849532953),(909,16926990801121394355781640),(910,1040432681274646678),(911,1153061708312879291),(912,1878051628054650948),(913,1148520721666203814),(914,1515641),(915,11363487116369903132708),(916,128657693171906),(918,9150409311109021220904),(975,819754099503210553),(1002,7379517383580169338937),(1034,1008923978503880793),(1036,1053941276972236865),(1053,17047691498),(1081,1117015867253227609),(1084,7896107283536841220150),(1087,2941239),(1088,972895730301067417),(1089,7822239241349198676025),(1091,1765453937969856518),(1097,1148557009912447166),(1098,8120705079),(1099,1148557009912447198),(1101,139650057347124),(1104,8120705077),(1106,1148557009375576286),(1110,140754603065567),(1111,14966784183),(1112,3481957),(1113,106115490078874),(1114,9408915960510977368218),(1116,9150593988936487977049),(1119,990912327162749082),(1120,1071985917487964323),(1121,1121518367436087319),(1122,195718774595620),(1125,3514697),(1127,2924853),(1128,1058450378587398298),(1129,3416405),(1130,1117010369560379481),(1131,8120868937),(1133,2924885),(1136,77380144848943669944123561),(1137,77077323035183657678020761),(1139,1058467972921188506),(1142,1148524020402397338),(1144,1116998272919437369),(1146,195721459277860),(1147,1139516821349032090),(1153,196825936937063),(1157,1071984270166646953),(1162,66526359511093),(1163,3449175),(1167,8120885321),(1169,68010047216050380687458440),(1170,1153061707239137463),(1171,1153027620096835735),(1172,999917328803635350),(1175,140754602934465),(1177,70126220762173494508462216),(1179,12080316468),(1180,486439343197167689),(1182,12618036868861905264713),(1183,1603350194404630601),(1184,1139547060200718425),(1185,66526359494681),(1187,1603343596932210761),(1188,139650057068596),(1190,195720318197837),(1193,139653681676340),(1194,13577312604388260913200),(1197,633897843965326331746117583008),(1199,1531277205794627657),(1200,66526292647992),(1202,140202162569366),(1203,28413151358217949832331332),(1204,3800452668132514504777),(1205,1544765462204956694),(1206,119861129748566),(1207,119860459299015),(1212,195720317935657),(1213,140754602672239),(1214,8120967241),(1217,1711436585461579836),(1224,13577312605487772540976),(1226,139654621511800),(1227,8120868889),(1229,22885007428),(1230,13577312604387119996969),(1234,1117015867253227641),(1235,139654083879024),(1236,33249260505580684012347462),(1239,1607818056078630948),(1240,17047716058),(1244,128657491050555),(1246,104465954168985),(1247,12953510041),(1252,77378373745326615895974041),(1255,76170591772478738653487284),(1257,12618036870511575359561),(1259,139101912670395),(1261,131954281685163),(1262,9150593984536293089332),(1270,1153058407294771353),(1271,1144050657009238142),(1272,66526158168089),(1275,1058450378654703779),(1277,9445854480257496055977),(1279,14631256171),(1281,140202632265839),(1283,14631256189),(1286,968378385838825619),(1288,28413003779744716084789270),(1290,17047175293),(1292,15705260157),(1297,14631256191),(1299,864790095776915513),(1302,8120606761),(1307,968378385838825625),(1310,999917878961954969),(1311,999917329071923353),(1315,29319845709401078253256729),(1318,99135164195684672134783001),(1321,1144037462735388731),(1327,102266125508775),(1330,1071983719337238694),(1331,139650056806452),(1332,12544200349672429494291),(1333,1040449724778561682),(1334,16710795271),(1335,77380144848956864553558189),(1337,123159329726664),(1340,14765744330),(1341,1148547113099706558),(1342,12544200349672429494301),(1344,873798943896707223),(1348,9777116656828877504516),(1349,1153061705292906679),(1355,8302003213204337139848),(1359,138555109113912),(1360,17047716074),(1361,138555109113944),(1362,15033426016),(1363,15033409632),(1364,231454445838377),(1365,123709823869082),(1366,104466155413658),(1371,12544222869319833788441),(1372,139653681234011),(1373,17047568509),(1380,1724175665335251888982071854546948),(1382,1148554809076883643),(1383,1153061708111863998),(1384,240188780772717486579781115929),(1385,139654620758104),(1398,122608164495530),(1399,17047568597),(1400,77379554359468630516039833),(1401,8117553791814291906722),(1405,1135030265627771001),(1406,106389641527147773230243913),(1409,1139516821349032106),(1410,140754603065537),(1411,140754602959038),(1412,17047568570),(1413,17114603713),(1418,15704998015),(1420,77380144799411771899830473),(1425,66526158331960),(1426,140754602934459),(1429,111225344864155832655814697),(1430,9371765743541136859193),(1437,139654621249656),(1439,9445872506202152771771),(1440,139654889193531),(1442,17047716026),(1444,139654890193016),(1445,1135043459902242940),(1447,9298167937122211668057),(1459,1144037464882528377),(1460,1062978718233223341),(1474,24025817095),(1479,16912957567),(1481,9371810779537410564153),(1482,9372063005311704694879),(1486,1008922878186299481),(1488,8228243272802927886523),(1489,16912474129)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2176902 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fd20f6c5ef0e3d 0x7be00e89ff1372 0x2c22030c061001d 0x73c11741ef83de) (w 0x7fe234814483eb 0x4da111c43f12bd 0x4dc40f422d8d5a 0x21a4407879910ae)) (q (w 0x73c0d281f8826f 0x28643378862834b 0x20ea11fc577045f 0x215a11fc23f003a) (w 0x25bc04a40b7816e 0x75c09a80490a06 0x54a024c18113b6 0x28f204aca6b078e))) (q (q (w 0x25209ac40f01f6 0x28f44408135141a 0x21a204ac23b081e 0x7405c41358aee) (w 0x108426f85a28173 0x269c05c813482a7 0x3ec46840b9826a 0x60617881ba826b)) (q (w 0x1e620ddc2c30c65 0x75e42b880f020a 0x8ee40287150f1d 0x213442b8477107d) (w 0x2e005807a8487 0x3a037c06f001d 0x1b4007407180e2 0x1ee04b800e80db)))) (q (q (q (w 0x492007c0c3001d 0x14ec0fb409781f2 0x4961ec89148187 0x7de42b838510d1) (w 0x28f204ec09d0741 0xb1458342558812 0x1a843fc42578bce 0x1fec2be87eb0aee)) (q (w 0x97635087ea84b7 0x62212dc25b0fe1 0x4842804189881a 0x116022825a84c7) (w 0x91412dc01d140d 0x68a122c5770ff6 0x147c0cc81b903f2 0xe3c27485750a26))) (q (q (w 0x281c3fd41a383a2 0x95624682548373 0x2552136c5770ff1 0x14440e387210dde) (w 0x1eda0e3c3e905f6 0xa2e105827b8afe 0xfc2148c57d171d 0xa2c2c442958a7a)) (q (w 0xa2e3e885770ff2 0x27c43f684190f09 0x1fac13d821b12c2 0x95c3fe8a230522) (w 0x9b613687e70516 0x95c3fe81811445 0x12144ad427b8a36 0xa2e51189610fda))))) (q (q (q (q (w 0x82c1458b0b0ff9 0x1fac3fc827b0fa2 0x15fc2be85770f6e 0x79413685fd0222) (w 0x144c28d80430a32 0x172c14b818084db 0x2c2c3fe8a2308aa 0x1eda0c0c26d0bfa)) (q (w 0x6043f3857f1142 0x2d120c0c5770ff2 0x7ba12dc7fb04b6 0xb9a0c0c25b0302) (w 0x5ca12dc1130466 0x6040224173846a 0x44c302817c808b 0x68e2e381a282fb))) (q (q (w 0x1a3c2b7860514e5 0x297a11ac4dd03a2 0x9b629d864f014e 0x9ee2f9853d1609) (w 0x14c42a5848b0195 0x2a8400e822e8197 0xa2e049871c845f 0xa2a14dc36d0721)) (q (w 0x151c2b6428b846e 0x7441c788e0853b 0x1c405842a78c0a 0x2c6095871a80e3) (w 0x242a154c48d07c9 0xff411f42b189c2 0xb24503802a8593 0xc920ddc1bb003a)))) (q (q (q (w 0x123c59242c98a66 0x1f0400e889a859b 0x15e401b42cf8b52 0x44c0d5825a85a7) (w 0x24ca0d5c2bb0466 0x31c45f423389c6 0x5060a083ca84b7 0x224a15dc06f00c1)) (q (w 0x178216ac89701f6 0xfc42cb82c5115e 0xb762f783f085b3 0x7ec169c2d31361) (w 0x91216fc57703f7 0xb4e2bb8b4105a6 0x21320bac41b02e9 0x31c55542e98b4a))) (q (q (w 0xd6403042eb88a2 0x39607280e1034e 0xfac41985810acd 0x69e569886f10b2) (w 0x28fc3d9803501dd 0x16043e789ef043e 0x12a441088330f36 0x25f435083d307f2)) (q (w 0x21bc42c85870b12 0xdfc23c849a81df 0xc0606388b285db 0x1d4a181c6d51065) (w 0x13743474305803a 0x32607c80c8860f 0x3ba186c1cb0095 0xad409d430f85a6)))))) (q (q (q (q (q (w 0x2aec18789b10912 0x20ca09dc5b9142a 0x3aa187c85907d6 0x1d92188c5a90b4a) (w 0x9b2189c57f145a 0x12c2e580dd1166 0x29c1b181d3028a 0x140427f856d0ad6)) (q (w 0x1de2053c53b0a26 0x9b618981d38aee 0x1dba075c5a901d5 0xc6e1f583138b02) (w 0x1de2190c7750b0e 0x1b4403a43238b0e 0x154095850d11ea 0x15dc3bd405380a6))) (q (q (w 0x1de203ac31100ab 0x1de2188c0750e22 0x1d82192c0750b12 0x84c11487670356) (w 0x1de40af85f5064a 0x1dac190854900ea 0x1d43bc877d0622 0x6ac02987648357)) (q (w 0x1dd2029c26d0ef6 0x17cc18d8925091e 0x8943b287670ed6 0x16242c3821f0426) (w 0x1de402987770efa 0x15fc069405380ea 0x14c2e684410ed2 0x1d9c10f87650406)))) (q (q (q (w 0x1d84112876b0426 0x1d43bc83250452 0x34e03a832280a7 0x34c0d5c3d90625) (w 0x87c3b280530ee2 0x14e03a8779064a 0x1d94105808f0ecd 0x1d843b680010342)) (q (w 0x14c3b183e707c6 0xfcc189876480eb 0xd454b40d38442 0x14c3b180d30ec2) (w 0x1d82069c0750ee2 0x82c10a87650002 0x14c3b180d30ece 0x82c2c0876481a7))) (q (q (w 0xfbc3b782a90ece 0x1d43b880d30eda 0x6ac3b8407587a6 0x1d843b3876504aa) (w 0x1dac11382110436 0xc8403ac58700ea 0xd418b807081a7 0x1dbc04980411102)) (q (w 0xfd41f587710eda 0x1d9c2c383d307be 0x1d94110820b0ec2 0x80c029876301a6) (w 0xe1a020c0750eea 0x68c15340538572 0x106020858880e3 0x1043bc80eb00a9))))) (q (q (q (q (w 0x2e8c02081d280ab 0x2a24019404180aa 0x122019c0410026 0x16540a04049806a) (w 0x1562a08497088a 0x1e3c1f0896b0369 0x2a9c41a80a30fb6 0x83c50840758b52)) (q (w 0x90c3f1808307c2 0x20e41f8857101e 0x1d4402820f0fb5 0x1e6203ac0830b52) (w 0x7403a878f0b52 0x134409e805505aa 0xb7415884cf0612 0x1d60dd84e10a82))) (q (q (w 0x78a041c5eb07e1 0xd4024833f009e 0x1f413b89828147 0x1bfc2de86c900ba) (w 0xeec35c86bd122e 0x17423a81c280bb 0x1cc2a084cf0612 0x205400e896d003a)) (q (w 0x20c40fb805080bb 0x207c41f8857109a 0xfc42ca80a300ba 0x6ec00e86fd0af6) (w 0x15e416a82dd00aa 0x150412680830172 0x259a028c07509c2 0x20fc12188310142)))) (q (q (q (w 0x6ec503881500e6 0x904280405d803a 0x15ec02e8049009e 0x15e4126808300a2) (w 0x53c02a82d500ea 0xb7426784d10612 0x138400e81bb0a82 0x212a027c2df0093)) (q (w 0x1a3c05340518aee 0x1562fd84db0a26 0x14202ec45f03c1 0xa143fc805d0b6e) (w 0x15202ec577028a 0x29bc0a140558a76 0x1d62fd8577000e 0x1f62bb827b1329))) (q (q (w 0x117c0a1845503e9 0x1742e5807d000e 0x1e2bb85fb0a26 0x1e5c00480910155) (w 0xb6c002831f0322 0xd8c2b884d705ae 0xa5c14c8a5f06aa 0x15f44178285028a)) (q (w 0x20742fd857f0f96 0xec2bb87af0a02 0x14ec28984ff046a 0x26fc0aa403b80aa) (w 0x135c00281210f2e 0x1f2c2be882f12de 0x1ebc280881d0afe 0xd9c2bb8055046a))))))) (q (q (q (q (q (q (w 0x13fc2fd803b0b96 0x612002c5130a76 0x140a184550722 0x13fc01d85cb06ce) (w 0x17ec28980550a76 0xc04494803c800b 0x1d421581cf124e 0x1742e5857d0286)) (q (w 0x15fc3e58005000e 0x26542fd85130aee 0x24a201dc57704f6 0xc040d2803d007e) (w 0x140c03e814300ea 0x1742e5857d0076 0x15fc3e58005000e 0x162fd85130aee))) (q (q (w 0x3c05e83550095 0x26a2003c18f031a 0x24a4184883d10e6 0x21541ba82f5072e) (w 0x20740b4883c8077 0xec17782ff12ca 0x21542e1857d105e 0x74433884b10b6)) (q (w 0x63402580f114f6 0x179c2f1853d0a56 0x10c27f80d10bba 0x1c4fb800f017a) (w 0xee161826104be 0xf617788b90b0d 0xdd41cb89291349 0x14f4078857d007a)))) (q (q (q (w 0x13fc2ee85e70bc6 0x27dc00780bd0086 0x177401d85c30586 0x2f4025800701a2) (w 0xb0c12f818d04c2 0xee5038622801f 0x29b201ec5810e9d 0x1d0c01fc12b118a)) (q (w 0x15627284e70e9a 0x25e428685770eb9 0x15602a87590e86 0x1761db83d702dd) (w 0x15dc03ac5a50eb9 0x74051c75f00fb 0x2ae2d2875e814f 0x15fc3a240b9803a))) (q (q (w 0x5342be874e81a7 0x1d6c05c875d076e 0x16a43ae40a7814e 0x5343a7857d0173) (w 0x3ae0538753076e 0x11dc16981bb0ea9 0x5941e241418902 0xa4075875b0282)) (q (w 0x29c3a98027004a 0x45c0c7829e814f 0x178c05c875281d7 0x1d6a05cc0a3003a) (w 0x1d6a08bc0b91142 0x1d420a1c0b90b12 0x1d1c3a180a700a6 0x884105821f0e82))))) (q (q (q (q (w 0x1d6c08b874b0286 0x175430440538172 0x1d1c12a818b147e 0x1d6c11382110e82) (w 0x29c3a885890e96 0x1d6c2dc80530e8a 0x1a843aa41178172 0x8443a0874704aa)) (q (w 0x45c3a78589044e 0x2e43ad80a70ea2 0x14c06941178e96 0x1d72069c1170eba) (w 0x34c2fe85f50156 0x1d54350803c8157 0x1d1405c875b0156 0x199c3a8403d80a6))) (q (q (w 0x1d2a029c22b014e 0x14c15c8589044e 0x14c2e7874480a7 0x8a42c440538e82) (w 0x14e3a080530e86 0x2cc2598335079d 0x24c01e810b091a 0x24e10180a70ea2)) (q (w 0x1d3c51f80fb146d 0x80c04987550d42 0x14c05387510b12 0xaa43aa405387a6) (w 0x1d44029874d07ea 0x14e2c383d3014e 0x1d342c088d70e9d 0x1d2c3a187410002)))) (q (q (q (w 0x84410982150e8a 0x14c3a385890416 0x24e37e80538eb6 0x2ae101823902fd) (w 0x168c49f84e70eb1 0xcac2bb83d30eba 0x27ec3a7874d05f6 0x8c01480ab0af2)) (q (w 0x14c01e80a70ea2 0x1b8c46586dd0da2 0x2ae5c286e50cf2 0x8743a580cf0e81) (w 0x1d0c02a807902c6 0x1b4432f80930156 0x8c5c286dd0dca 0xf40538751004e))) (q (q (w 0x16a43a9403d80a6 0x58c3a14053803a 0x138407f40558102 0x1d0c10380b08103) (w 0x15ec3a387450102 0x8c0128095081e 0xf43ab80b9004e 0x195c368803e8103)) (q (w 0x15ec3a2821d00f2 0x4643a680810e82 0xfe3a1803d0eae 0x1d5c01f804f047d) (w 0x1adc02e403f807a 0xa417d832b0d36 0x1d443a783d70046 0xc143af404f807e)))))) (q (q (q (q (q (w 0x13e2bc804e80bb 0x1d5c013802300a9 0x15637e8655007a 0x17203cc1bb0145) (w 0xa41e1862508fe 0xf54536405d804a 0x7cc33b865300ba 0x1d542bd8745040a)) (q (w 0x9402a874700f2 0x9e01f8751004e 0x2adc3a0824b02a5 0x1d4c3a285790e9e) (w 0xb7c00e857b0bde 0x1d5c027874d0eaa 0x9c3a586ab007a 0x1a41ed809e80ab))) (q (q (w 0x5cc3a78741032a 0x15e405487430e8a 0x15407981750836 0x9432380270e96) (w 0x137c01f87510046 0xf43ab804f0e9a 0x1d4c0a083c48047 0xa403e875f003a)) (q (w 0x1adc01f8751004a 0x18ec0a640238046 0xf43ab88d70e9a 0x963a780230eb6) (w 0x1d6c01289970e81 0x1d2011c74f0046 0x8a012c0230afa 0x14c3af40238afa)))) (q (q (q (w 0x8e011875d004a 0x1ec40f3800103d1 0x1f6a000c0010afe 0x15fc3f1801d0b52) (w 0x1f8c29380010426 0x600082130afe 0x6e2012c5b70ff9 0x16c402240278076)) (q (w 0x600085888053 0x185201dc0410c59 0x104318403d8082 0x104011804c807f) (w 0x8c0208886809b 0x8c020802c809f 0x8c0208010805b 0x14e02083788023))) (q (q (w 0x156020802309e1 0x176011804104a1 0x132203ac0410251 0xaba03cc0230082) (w 0x2b2203ec0410046 0x14e2040c0230082 0x19a049c0410046 0x1da033c0230082)) (q (w 0x10416440778082 0x8c065409f8046 0x24f440b40238082 0x4043f04041908a) (w 0x212a051c79f0f5e 0x20f45ca8477003a 0x39402540a790aa 0x984556835711a2))))) (q (q (q (q (w 0x7457740a9818e 0x2e840548a788157 0x2ac07d80f90153 0x2b40b8824e8163) (w 0x16940d340ad815e 0xf2c09180ad016e 0x15e41d883a900c2 0xad40d88287035e)) (q (w 0x63407680f7057e 0x10d422b845b155a 0x31c00e80ab0162 0x39415140ab85d6) (w 0x31c5568261022a 0x3ec4738aa0815b 0x2ac00680c7015a 0x742be80970b02))) (q (q (w 0xc0548114815b 0x31c04b80ad056a 0x1f7a001c0ab001a 0x3643087c70416) (w 0x274a04bc1450381 0x2c9412240a98266 0x6ec11d88428157 0x26e04d85a505a6)) (q (w 0x2b32056c0690379 0x15dc4d88027115e 0x92405682090fb6 0x2b62bb884d0136) (w 0x2be42683990175 0xadc17180e904c1 0x91412480af0bde 0x26c056826904e2)))) (q (q (q (w 0xb4a04dc577109a 0x6ec056c57705d2 0x26c1f68843015f 0x2c610688488137) (w 0x1bf2059c049047d 0x1614028409b8136 0x5740c487da80a3 0x23d425c805502ee)) (q (w 0x6c38186d30d5e 0x205c2f788050dfa 0x14342d2853505a6 0x210c04d878f0732) (w 0x156028884d015e 0x15442485eb0159 0x2b602882e880ab 0x10602484750081))) (q (q (w 0x6c2d580a50156 0x1aac35786b70e06 0xbec1f48835073e 0x1e3c02a89ed102e) (w 0x210c05682d30136 0x296028884d015e 0x29420782cb0161 0x205c1f48051109a)) (q (w 0x26c3c7805513da 0xb4a052c0af1086 0x29440280ad0272 0x211c02080de8157) (w 0x1adc2d585a7048a 0x2ac41a839f0d56 0x210c1f48051109a 0x27b440b82fb015e)))))))) (q (q (q (q (q (q (q (w 0xb4c04d878f00aa 0x1060528805015a 0x106020857b0f81 0x2092028c5771099) (w 0x2132020c0410af2 0x10403981bb0176 0xa52020c5770af2 0x15611f80570bd6)) (q (w 0x17bc47680f501bd 0x1ea455486fc8137 0x154424850d0082 0x1c0c00d86fc814b) (w 0x201402a88490a1a 0x6ec2dc8073014a 0x1f6a00dc57900ae 0x150442280c9005a))) (q (q (w 0x1043d4825303da 0x6c13780551092 0x16e4013823f00ae 0x1f0404d8026805b) (w 0x15c2dc801b005a 0x15f406b401b80a2 0x161400e884110e6 0x15f42d4883e805b)) (q (w 0xb441a858510e6 0x1065538b4e805b 0xf7c02085851281 0x5b4364402d805a) (w 0x7c13181548083 0x218c283852b0612 0x251c4ce8b2b0652 0x1ac445886f30b7a)))) (q (q (q (w 0x20fc04a811d0142 0x6c0af804115fa 0x74039886903ee 0x6ec42b883107d2) (w 0x2cc3d84041903e 0xba020c5790082 0x1ac428786f31656 0x4740508939038e)) (q (w 0x7dc017c81f07d2 0x742bc883100e6 0x207c0dd885710d2 0x143c363802280a3) (w 0x47449c81c711a6 0x1cc41883e900a2 0x1ce4020885d0af2 0x207c0dd8857003a))) (q (q (w 0x1304015402390d2 0x218c15e8ace8083 0x47435888b1128e 0x20c41f4804110ba) (w 0x203c2f7857900e6 0x6ec42b801d0046 0x1ec2011c869103e 0x251c52688630092)) (q (w 0x28435888b10b7a 0x740398831023a 0x215c3cc83f703ee 0x21a440f80230376) (w 0x166a020c85d0af2 0xadc121883f12f6 0x9c0dd85ef0272 0x2a441f4049803a))))) (q (q (q (q (w 0x1002028c8570486 0x1b7c2618309092e 0x56c24f805b0d92 0x15600e83f70036) (w 0x16c36f89030801 0x10a409b802f0d92 0x203c00d805508ea 0x21a402481d700a2)) (q (w 0x8c3cc83f70082 0x6ec40f81f710ae 0x230c02d402f803a 0x1abc339811d03e2) (w 0xa943f186c9041e 0x10a45018381026e 0x203c013801b08ea 0x10402481d700a2))) (q (q (w 0x215c011879907ee 0x740dd881f03ee 0x16a017c02f0a56 0x6c017815b0af2) (w 0x6ec42b8799003a 0x8e0118869103e 0x8c015853f0105 0x8c26f802a8047)) (q (w 0xc6413381b6805f 0x742a084d1099e 0xbc11f854105b2 0x7ec01580b30046) (w 0xae17e84428047 0xbe21f822d12bd 0x1582005c00b0119 0x74429640418216)))) (q (q (q (w 0x14612389c88093 0x4e009801702cd 0x95441283d91069 0x1f6c3e0878f0b02) (w 0x162444a821b044e 0x5e00d884b0b0e 0x1e3a02ac6d51069 0xfbc1f988170002)) (q (w 0x26c2000c01b1096 0x209202bc5b91616 0x15c402405b8b02 0x1f6c4df878e80e7) (w 0x86c1058221100a 0x20e00d884b0f82 0x1a84412408d8b02 0x212c421808d012b))) (q (q (w 0x95402a408d8036 0x15600d884b011a 0x84440280010b0d 0x6c42580550fb6) (w 0x89c03940018106 0x6c42580010f1e 0xe240e64001811a 0x20c000805a80ab)) (q (w 0x6c2c4884a8003 0x15c2bf884c80b7 0x11a414b816a80af 0x17f4232846b03ca) (w 0xb84088830c80e7 0x20e2fe81450336 0x25a000c00100b5 0x205a046c6050bee)))))) (q (q (q (q (q (w 0x12bc412841d11ae 0x1e3c089807304f2 0x16c10f82210f52 0x1f042d2884d0bfa) (w 0x15e00d884b00ae 0x15e02b82f7109d 0x23dc4d8405b891e 0x16c02b80f50112)) (q (w 0x201202bc05701f6 0x213200bc057002e 0xb42c340578afa 0x125c2f9892e80b7) (w 0x6000805680e7 0x25202bc5e90771 0x212c00b88430002 0x3d445a40018036))) (q (q (w 0xa1415b86950bb6 0xb42c540178bf6 0x226169886e8037 0x8a04ac2450ff1) (w 0x8e00085770b52 0x8a01bc579006e 0xdc12281db003a 0xde081805c8047)) (q (w 0x2d2a04dc01d0001 0x8c55140a18046 0x2da40d98aec814b 0xfac41840a9831a) (w 0x21b417884bd10ae 0x29405480ab8046 0x2d141ac88e70872 0x6cc28140a9803a)))) (q (q (q (w 0x1e6a056c18d04ca 0x20442c5806f044e 0x2842d2813b139e 0x2d2401680f900c2) (w 0x12f407d82610926 0x2b409a8af305e2 0x10ec011801d168a 0x286011858280df)) (q (w 0x2b600e85890111 0x99430c80030141 0x2d14037835709fa 0x8c54f4003803a) (w 0x28615f88d080df 0x1e6441f83e70149 0x21b4540807b015f 0x8c00e8b450142))) (q (q (w 0x2bcc05580a480f7 0xa0414183571182 0x296001801d168a 0x1f8c050807b0575) (w 0x86c10887990f9a 0x294407806f044e 0x8c00e8b4510da 0x3ac0978af280df)) (q (w 0x9fc30c828906ae 0xe00e8003168a 0x224001813b1725 0x2b400e806f0b4a) (w 0x182001c06f0b4a 0x3ec07b843b0736 0x9940d6818d04b6 0x745a2800304c2))))) (q (q (q (q (w 0xc07d88e68007 0x2ab417880ee80c3 0x16941ac8439168a 0x18400e80030152) (w 0x8c5a440038046 0x2d14063800280c3 0x16a454f4003803a 0x1be01180030002)) (q (w 0x82c40788ed0f99 0x1c940fe407b8422 0x21b2050c02310da 0x2ba03dc02300f6) (w 0x1f8c0fe808f0132 0x9c161820300f6 0x42d489b110da 0x1f3203dc0230006))) (q (q (w 0x844105880f04fe 0x2bea047c0a10fc6 0x1f3417185f50b02 0x80c108820b101e) (w 0x1f8c037802310da 0x98407880e90142 0x9c16180010b52 0x23a04cc0031362)) (q (w 0x264037807b01e2 0x26c443680270586 0x8c00180010b52 0x22b44524003845e) (w 0x9e00185e50a7a 0x1e5a037c02310b5 0x8c3e5407b8046 0x266011882e811f)))) (q (q (q (w 0x21ca050c0230849 0x8c41e40a58046 0x2ae011881c8153 0x1f82056c02310cd) (w 0x8c43040af8046 0x2ce011880c8163 0x1eba05bc02310a9 0x8c4ee40b98046)) (q (w 0x326011872c8177 0x2352065c0231675 0x8c0cf40cf8046 0x86011802081a7) (w 0x29a06bc023020d 0x8c05140a78046 0x37e01188f08147 0x252006c0230019))) (q (q (w 0x264405540238b62 0x2c2072c0ad016e 0x6a411940eb8b5a 0x62402d40ed82a2) (w 0x3ce21d800081df 0x37c0c4897d0f75 0x89c3c087c3144e 0x289a02dc05b0f72)) (q (w 0x8843c380df01de 0x2077c05b0436 0x25f43ff40f58866 0x16c10d880701de) (w 0xd427180ec81df 0xd420e804081db 0x742d980008083 0x3e60ea80b8803b))))))) (q (q (q (q (q (q (w 0x22207fc879015d 0x220c04c4101965a 0x41e3ea80aa8207 0x82085c1c50151) (w 0x17f40384021804e 0x6600c808080e3 0x77a02cc4e300b1 0x43404c40818bfa)) (q (w 0x17e067805e821b 0x1d203ec07d0379 0xd5c00040138026 0x4461ac800080eb) (w 0x208ac4550001 0x12240004117890a 0x47624980008233 0x2091c45f0001))) (q (q (w 0x30400040c7818e 0x2fe05f80008183 0x2094c4610001 0x10e4000412f886a) (w 0x4ce2be80028003 0x10209ac2551005 0x289c06f80ef0406 0x1063dc82210f0e)) (q (w 0x4d4020891f0ffd 0x8843c380df01de 0x2bc415640418f72 0x15c00141358406) (w 0x2ee58589370176 0x23c06f825700b5 0x23c2c480030176 0x2ee077859080b7)))) (q (q (q (w 0x31624b80c50bc1 0x22209bc01d0161 0x3ac04441398b5a 0xa4c14d85ca8277) (w 0x2cfa0a0c5fb050a 0x31c13041438bf6 0x53e091804a829b 0x4de05881370271)) (q (w 0x4ba0a7c129029d 0x1ca40974151823a 0xb14062415381e6 0x556179835c818b) (w 0x2c20adc20900f5 0x45407a415d8b66 0x58e4eb826082bf 0x3e60ec821f01f1))) (q (q (w 0xd406f80f71245 0xe8a07bc41d0146 0x12d20b2c2e70bfa 0x72c1d185fd03ca) (w 0x59620e811302ca 0xab406f848f11c5 0x5a40b2810082d3 0x28c06f841d0406)) (q (w 0x51a0b2c2ad01ee 0x80c07b83890106 0x28c06f80af02ca 0xa0c15041478b9a) (w 0x4d417181cb01c2 0x20c0a387e50bea 0x59405a80f70712 0x37c1018113083a))))) (q (q (q (q (w 0xd60518035015e 0x40a006c5b30019 0xd43ee81330d42 0xd605782ad015e) (w 0x13a40e8805900c5 0x1034048828e80b3 0x26004800a80c7 0xf4c07f848d095d)) (q (w 0x16dc2d880d48017 0xc06f82850fa2 0x7fc07d808c8107 0x3d2046c2990332) (w 0x25f4057409180ea 0x2d601a81070fba 0x72c0f2800b0b0d 0x28c00185fd0a5a))) (q (q (w 0x2d40898083006a 0x2e05782ad01be 0x201ac29900a1 0x6b4073806d0222) (w 0x16c4a440518182 0x20e02d8a6680db 0x20c09480510f6d 0x10c345810f00da)) (q (w 0x254c005820b01be 0xc005820b00b6 0x43c094805080db 0x2c404a80430d16) (w 0x1842d685b10b5e 0x146080806d01be 0xadc030c5b70129 0x10c345810f05c6)))) (q (q (q (w 0x14404d80030bd2 0x34036820301be 0x23a006c0510136 0x14600582ad02b6) (w 0x7440cc85fb0069 0x360068050806b 0x1b6005820b059d 0x20e2fe81150b95)) (q (w 0x240718047012d 0x42c08981a10de2 0x161c36a87c307a6 0x1f3446b81070d42) (w 0x37c101810300da 0x2c105800d00a2 0x15f43e640098146 0x24005820b00da))) (q (q (w 0x2e24686748013 0xdbc04d800900c1 0x532006c00301be 0x8c023c285056a) (w 0x40400180df00a3 0x4042d78009001a 0x16bc028400d801a 0x18e084806280a3)) (q (w 0x222036c08d02f9 0x11ec420408d8b5e 0x16bc55c40a388ee 0x3562d78024816b) (w 0x3b206fc5b70301 0x31c00040e1846e 0x324391400180ea 0x16c101800d042e)))))) (q (q (q (q (q (w 0x9f443f814a80eb 0x15fc2d685668193 0x20242bf881881c7 0x57a071c13b01c6) (w 0x16c40c040e7822e 0x3d6063812e81db 0x1dc2a840f7822a 0x46407b40ff80ba)) (q (w 0x24e0df809281ef 0x190c02682ab010d 0x3b42d780f68203 0x3d2083c0890207) (w 0x2532084c115022e 0x13c026803d00ee 0x15f41818840809f 0x422085c1030112))) (q (q (w 0x45c1e441098b5e 0x42608480ec821f 0x262c4857f0011 0x2408482550f35) (w 0x42e2c4810b044e 0x1624085857f0081 0x342c44041820e 0x4bc58c84ee820f)) (q (w 0x17e408a811701ce 0xfec3cd410b8b5e 0x3de07b81ee8223 0x6c2099c44714f9) (w 0x3bc2c44135831a 0x4ee02080ef8afe 0x12a060c0c102a1 0x4a409189d7026a)))) (q (q (q (w 0x2460918090826b 0x2ee020857f0175 0x2a92086c57d0219 0x2ec187810d07d6) (w 0x12a05dc0410afa 0x12e048812f0252 0x4364eb82bf04c1 0x434000c1230001)) (q (w 0x2ec014810d818e 0x1042be8b6701c6 0x275c146804a8083 0x3ec0b1404b818e) (w 0x407180c70096 0x104044802301c6 0x409d808c8003 0x37c2f382cc8003))) (q (q (w 0x10600080238136 0x12e09682730e4d 0x2e2046c04101dd 0x4f409f84d109c6) (w 0x150428081830236 0x6425d8507026e 0x199436880af0096 0xc541de40bb8022)) (q (w 0x1adc36582ed010e 0x29c0b386550cba 0x1a6406280310152 0x72402986290c8a) (w 0x2ec0f580e10172 0x1ec055801105f2 0x2adc1118a69073e 0x234c33281330056))))) (q (q (q (q (w 0x2dc21f80b3002a 0x14e05684c10136 0x4f407f810105a1 0x4dc279801f0126) (w 0xeec1c180850612 0x29c06683770c4a 0x130400a85cd0152 0x26c04c843f05da)) (q (w 0x7e05780b7015a 0x13453282ab0749 0x153c03c80ff0156 0x57427985410126) (w 0x130400a809b0b9a 0x26421f82ed003e 0x2bc05b80ad0136 0x1ac13a81bc803f))) (q (q (w 0x10fc059801f00d7 0x7e04d80b70132 0x56431482730079 0x4c0b08031009a) (w 0x38405c812b02ce 0x2ac03d8383006e 0x2bf45688377093a 0x2cc00a80a9014e)) (q (w 0x2dc056843f05da 0x31405480a7058e 0x1ae436386ef003e 0x14c32b86710d0e) (w 0x26c05b80990166 0x7e013815c8027 0x23400f40378136 0x16c00980010136)))) (q (q (q (w 0x104046857d0afe 0x1d403040138002 0x2cc2bf84c10026 0x4e000809b011a) (w 0x19840a481870235 0x9ac03b80190022 0x19c0328a69073e 0x1b4446985b300fa)) (q (w 0x26403580c9002a 0x194467804a8033 0x13c46d802a803f 0xbb4026801f0076) (w 0x32403580190d8e 0x10fc00a80af001a 0x25200cc06f0132 0x774134826b001e))) (q (q (w 0x29a41cf8011026e 0x10fc46986650266 0x2cc02080b70132 0x26c2bf805b011a) (w 0x2e2007c0010afa 0x17411b813d024e 0xe0c16081fd0402 0xddc04a807b00fe)) (q (w 0x16dc56882c70c4a 0xbb400a80a9014e 0x4605b809b087e 0x2740ce812b0065) (w 0x4140348131005e 0x9cc4d7401f887e 0xaa017c065025a 0xae28782fd1336))))))))) (q (q (q (q (q (q (w 0x62405c812b02cd 0x27c03c80e50062 0xfc01e807b0c56 0x5402e802f003e) (w 0xbb4059806f0056 0x2dc056809b087e 0x1b1c377801100d6 0x3c32b86870d72)) (q (w 0x2b400c8099087e 0x2cc02080b70026 0x26c2bf805b011a 0x26f2007c57d0002) (w 0x642db80950582 0x10405b8013015a 0x1ec101857d0136 0x16c059800f0432))) (q (q (w 0xdc04680010afe 0x47a007c08d0002 0x2641f480ab092e 0x3c05b80a501a6) (w 0x42be8041011a 0x3e006858c8003 0x2fc02140118afe 0x464048812f012e)) (q (w 0x98405e80428027 0x414282b50b96 0x4e0098000802b 0x43c255836302a9) (w 0x17f408a80e7022e 0x79400a40198002 0x42fe82b5047a 0x149415a808a802b)))) (q (q (q (w 0x17f408a808300aa 0x2c5400082850226 0x15f412c80cf0b5e 0x16bc00c401f8b0e) (w 0x662c3801f07a6 0x6600c80150051 0xfcc3cd83d30015 0x15f441983d91082)) (q (w 0x2005c0190b0e 0x3c40794019808e 0x7e1e483cb0dd6 0xa1409a80d101e9) (w 0x2c55240298002 0x406386828057 0x24148802f8b5e 0xac017825c8063))) (q (q (w 0x262d880310012 0xae00082b31605 0x2400580d910b1 0x17a41188a8a8013) (w 0x2e00481070002 0x458580570035 0x2402d800b01f2 0x16bc00c40098afe)) (q (w 0x24005c0890196 0x22401780ca8033 0x15c00c401b8012 0xa406540198002) (w 0x144c18340298b5e 0xbe00085fb0a76 0x15c044801901d6 0xe449940318002))))) (q (q (q (q (w 0x2082019c2310516 0x3402b81091646 0xc40e884dd0066 0xc600c800100e2) (w 0xc4419817b01d9 0xc62be800100ae 0xc7406b80f102a5 0x2d401780fd023a)) (q (w 0x401780570142 0xd40a081ee8067 0x400c802f0066 0x7e406b402f8062) (w 0x18ec06d8145124e 0x40e885fb005e 0x15f4018801909ba 0x1f3c0888820805f))) (q (q (w 0xbc08580188063 0x8e01180888067 0x8a01bc0730001 0x1c401b80330062) (w 0x25a011c0190002 0x91c2048081032e 0x8c0008113006a 0x47400f40238032)) (q (w 0x8c050802f0b5e 0x7c0188088803f 0x24a200fc019006e 0x144c185892703f2) (w 0x13a42fd80db028a 0xa72019c00103a2 0x40e884e90bf6 0x53c06081ee806b)))) (q (q (q (w 0xd40cc851f0b5e 0xdc017801f0066 0x250c3cd401f8032 0x34c00f80890f9e) (w 0x7e0118019006e 0x47404881450dd1 0x412381d10bf6 0x6400f85af005f)) (q (w 0x3426a8024806b 0x2e7401780350b1a 0xdc00080050066 0x3600f80230032) (w 0x2e74007402581d6 0xce26a81ee805f 0x18c012800d005e 0x960118001003e))) (q (q (w 0x2e74019800f0111 0x3403180250112 0x6401b8001003e 0x362bf857d0046) (w 0x2c4004801d0271 0x17340048028801f 0x26c1b780608033 0x400c8089003b)) (q (w 0x66004800f0012 0x7e089806d0091 0xb9a011c0510001 0x7442fd82b90672) (w 0x9600c80010462 0x42009c1150025 0x8c006802d004a 0x42fd801e8023)))))) (q (q (q (q (w 0x460818010803f 0x15f43e781251065 0x26c2bf80890fca 0x2082011c0250022) (w 0x28c02f896900b2 0x1f3c42c885f087e 0x15fc01380211066 0x86000800d0afa)) (q (w 0x6400880231572 0x5c0f74029804a 0x840008029005b 0x6400880250046) (w 0x5c01381ee8043 0x6400680211082 0x3da006c0110002 0xc2010c00d0026))) (q (q (w 0x1c40028b0b003e 0xb455c40058002 0x340088021000a 0x162bf80190002) (w 0x1ec21f821d148d 0x2e42be89bf0132 0x404d80b7000a 0x6c2bf808f0256)) (q (w 0x3600480050172 0x140868a530089 0x5e2008c00d004e 0x1c06e80c302ae) (w 0x1a0c015814313ee 0x4406a82850566 0x3400280270a26 0x1e0f780058002)))) (q (q (w 0xb9409081cf0325 0xac07880e90402 0x1c14282b30d06 0x400685fb000a) (w 0x2c002c1070afe 0x15fc0028001003a 0x219400b80de800b 0x16bc00280010b66)) (q (w 0x37a000c00501ee 0x160028013002a 0x2400740018002 0x180050002) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h50 h52 h58 h59 h61 h64 h79 h114 h122 h123 h188
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u72 := (R u79 (R u71 Z301 71) 79)
  have u67 := (R u79 (R u71 Z308 71) 79)
  have u87 := (R u79 (R u71 Z311 71) 79)
  have u103 := (R u79 (R u71 Z312 71) 79)
  have u15 := (R u79 Z686 79)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4091,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1374 u89 89) u123 123),Z2252,Z3308⟩,⟨Z478,Z1509,Z2394,Z3610⟩,⟨Z751,(R Z1742 u114 114),(R (R Z2748 u113 113) u125 125),Z3875⟩,⟨Z1003,Z2022,(R u122 (R u121 Z2982 121) 122),Z4016⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4112,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1391,Z2269,Z3337⟩,⟨Z552,Z1532,(R Z2461 u64 64),Z3656⟩,⟨(R u65 Z830 65),(R (R Z1795 u67 67) u103 103),(R Z2800 u114 114),Z3914⟩,⟨(R u70 Z1086 70),(R (R Z2140 u41 41) u58 58),Z3098,Z4034⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4131,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1415,Z2332,Z3410⟩,⟨Z616,Z1573,Z2594,Z3724⟩,⟨Z902,Z1841,Z2843,Z3943⟩,⟨Z1163,(R (R Z2194 u41 41) u59 59),(R u122 Z3195 122),Z4054⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4159,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R Z1477 u89 89) u125 125),Z2365,Z3517⟩,⟨(R u70 Z676 70),Z1635,Z2682,Z3789⟩,⟨(R Z973 u52 52),(R u6 Z1925 6),Z2897,Z3979⟩,⟨(R (R Z1293 u25 25) u58 58),Z2230,(R (R Z3263 u123 123) u125 125),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4097,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1378,Z2256,Z3313⟩,⟨(R u79 Z501 79),Z1513,(R u79 Z2412 79),Z3616⟩,⟨(R u79 Z771 79),Z1746,(R u50 Z2754 50),Z3883⟩,⟨Z1035,Z2048,(R (R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64) u188 188),Z4020⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4117,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1395,(R u61 Z2279 61),Z3352⟩,⟨Z570,Z1536,Z2479,Z3696⟩,⟨Z856,(R Z1820 u52 52),(R Z2805 u114 114),Z3920⟩,⟨(R u70 Z1095 70),(R u122 Z2155 122),(R u61 (R u57 Z3111 57) 61),Z4039⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4136,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1419,Z2340,Z3433⟩,⟨Z625,Z1589,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3760⟩,⟨Z913,Z1848,Z2859,Z3951⟩,⟨Z1181,(R (R Z2217 u105 105) u123 123),(R u122 Z3203 122),Z4059⟩⟩,⟨⟨⟨Z437,Z4163,Z437,Z437⟩,Z1481,Z2369,Z3568⟩,⟨(R u79 (R u71 Z714 71) 79),Z1639,Z2692,Z3823⟩,⟨Z979,(R u70 Z1941 70),Z2905,Z3987⟩,⟨(R Z1316 u89 89),Z2234,Z3294,Z4078⟩⟩⟩,⟨⟨⟨⟨Z35,Z4101,Z35,Z35⟩,Z1382,Z2260,Z3318⟩,⟨(R u79 Z507 79),Z1518,Z2420,Z3621⟩,⟨Z781,Z1760,(R u50 Z2766 50),Z3897⟩,⟨(R (R Z1051 u69 69) u87 87),(R (R Z2059 u72 72) u103 103),(R (R (R (R Z3078 u52 52) u58 58) u64 64) u188 188),Z4024⟩⟩,⟨⟨⟨Z163,Z4121,Z163,Z163⟩,Z1406,Z2317,Z3375⟩,⟨Z577,(R Z1558 u15 15),Z2485,Z3712⟩,⟨Z873,Z1830,Z2812,Z3930⟩,⟨(R u70 Z1102 70),(R u122 Z2162 122),(R u61 (R u57 Z3118 57) 61),Z4046⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4141,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1427,Z2356,Z3446⟩,⟨(R u6 Z650 6),(R Z1612 u64 64),(R (R Z2642 u113 113) u123 123),Z3776⟩,⟨Z933,Z1852,(R (R Z2881 u52 52) u64 64),Z3959⟩,⟨Z1207,(R (R Z2222 u105 105) u123 123),Z3245,Z4063⟩⟩,⟨⟨⟨Z451,Z4167,Z451,Z451⟩,Z1488,Z2378,Z3574⟩,⟨(R u79 (R u71 Z723 71) 79),(R u65 Z1673 65),(R Z2697 u114 114),Z3828⟩,⟨Z985,(R u70 Z1949 70),Z2909,Z3995⟩,⟨(R (R Z1345 u25 25) u59 59),Z2238,Z3298,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4105,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1387,Z2265,Z3328⟩,⟨(R u79 Z519 79),Z1523,Z2435,Z3644⟩,⟨(R u1 Z798 1),Z1775,Z2787,Z3907⟩,⟨(R u6 Z1069 6),Z2117,(R u122 Z3093 122),Z4030⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z4127,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,Z1410,(R (R Z2327 u105 105) u125 125),Z3384⟩,⟨(R (R Z602 u5 5) u15 15),(R u79 Z1566 79),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3718⟩,⟨(R Z896 u114 114),Z1835,Z2832,Z3935⟩,⟨(R u7 Z1120 7),Z2188,Z3158,Z4050⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),Z4146,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1457,Z2360,Z3510⟩,⟨(R u70 Z664 70),Z1626,Z2678,Z3783⟩,⟨(R Z948 u67 67),Z1895,Z2891,Z3971⟩,⟨Z1269,Z2226,(R (R Z3258 u123 123) u125 125),Z4067⟩⟩,⟨⟨Z468,Z1499,Z2384,Z3579⟩,⟨(R u79 (R u71 Z730 71) 79),(R u50 Z1701 50),Z2730,Z3861⟩,⟨Z998,(R u7 Z1977 7),(R u122 (R u121 Z2975 121) 122),Z4009⟩,⟨Z1365,Z2242,Z3304,Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4092,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1375,Z2253,Z3309⟩,⟨Z484,Z1510,Z2399,Z3613⟩,⟨Z755,(R Z1743 u114 114),(R (R Z2751 u113 113) u125 125),Z3876⟩,⟨Z1004,Z2025,(R u122 (R Z2998 u114 114) 122),Z4017⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4113,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1392,Z2273,Z3339⟩,⟨Z553,Z1533,Z2469,Z3658⟩,⟨(R (R Z840 u89 89) u113 113),(R (R Z1798 u67 67) u103 103),(R Z2801 u114 114),Z3916⟩,⟨(R u70 Z1089 70),(R (R Z2141 u41 41) u58 58),(R Z3103 u123 123),Z4035⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4132,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1416,Z2334,Z3422⟩,⟨(R u79 Z618 79),(R u79 Z1576 79),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3749⟩,⟨Z903,Z1842,(R (R Z2855 u87 87) u103 103),Z3945⟩,⟨Z1172,(R Z2195 u59 59),(R u122 Z3196 122),Z4055⟩⟩,⟨⟨⟨Z421,Z4160,Z421,Z421⟩,(R Z1478 u125 125),Z2366,Z3563⟩,⟨(R u70 Z677 70),Z1636,Z2683,Z3791⟩,⟨(R Z975 u52 52),(R u70 Z1935 70),Z2900,Z3981⟩,⟨(R (R Z1294 u25 25) u58 58),Z2231,Z3291,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4098,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1379,Z2257,Z3315⟩,⟨Z503,Z1514,Z2414,Z3618⟩,⟨(R u79 Z772 79),Z1748,(R u50 Z2758 50),Z3884⟩,⟨Z1037,Z2049,(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188),Z4021⟩⟩,⟨⟨⟨Z141,Z4118,Z141,Z141⟩,Z1403,Z2304,Z3353⟩,⟨Z574,Z1539,Z2482,Z3707⟩,⟨(R u50 Z860 50),(R Z1823 u52 52),Z2806,Z3922⟩,⟨(R u70 Z1097 70),(R u122 Z2157 122),(R u61 (R u57 Z3112 57) 61),Z4040⟩⟩,⟨⟨⟨(R (R u70 (R Z280 u69 69) 70) u72 72),Z4137,(R (R u70 (R Z280 u69 69) 70) u72 72),(R (R u70 (R Z280 u69 69) 70) u72 72)⟩,Z1420,Z2341,Z3437⟩,⟨Z633,Z1595,(R (R Z2619 u52 52) u59 59),Z3762⟩,⟨Z916,Z1849,Z2862,Z3953⟩,⟨Z1200,(R (R Z2219 u105 105) u123 123),(R Z3208 u125 125),Z4060⟩⟩,⟨⟨⟨Z440,Z4164,Z440,Z440⟩,Z1482,Z2371,Z3569⟩,⟨(R u79 (R u71 Z717 71) 79),Z1640,Z2693,Z3825⟩,⟨Z982,(R u70 Z1944 70),Z2906,Z3989⟩,⟨Z1322,Z2235,Z3295,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4102,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1384,Z2261,Z3319⟩,⟨Z510,Z1519,(R u79 Z2421 79),Z3623⟩,⟨Z784,Z1763,Z2781,Z3901⟩,⟨(R (R Z1053 u69 69) u87 87),(R (R Z2060 u72 72) u103 103),(R u122 Z3089 122),Z4026⟩⟩,⟨⟨⟨Z164,Z4122,Z164,Z164⟩,Z1407,(R (R Z2323 u105 105) u125 125),Z3376⟩,⟨Z578,Z1561,Z2486,Z3713⟩,⟨Z882,Z1831,Z2813,Z3932⟩,⟨(R u70 Z1103 70),(R u122 Z2163 122),(R u61 (R u57 Z3122 57) 61),Z4047⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4142,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1428,Z2357,Z3479⟩,⟨(R u6 Z651 6),(R Z1613 u64 64),(R (R Z2644 u113 113) u123 123),Z3778⟩,⟨Z939,(R Z1876 u5 5),(R (R Z2884 u52 52) u64 64),Z3961⟩,⟨(R (R Z1210 u72 72) u87 87),Z2223,Z3246,Z4064⟩⟩,⟨⟨Z459,Z1492,Z2381,Z3575⟩,⟨(R u79 (R u71 Z726 71) 79),(R u65 Z1679 65),Z2700,Z3829⟩,⟨Z986,(R u70 Z1951 70),Z2910,Z3997⟩,⟨(R (R Z1346 u25 25) u59 59),Z2239,Z3299,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4108,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1388,Z2266,Z3331⟩,⟨Z527,Z1529,(R Z2456 u64 64),Z3652⟩,⟨(R (R Z814 u25 25) u49 49),Z1780,Z2788,Z3908⟩,⟨(R u6 Z1071 6),Z2132,(R u122 Z3094 122),Z4031⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u72 72),Z4128,(R (R Z190 u67 67) u72 72),(R (R Z190 u67 67) u72 72)⟩,Z1411,(R (R Z2328 u105 105) u125 125),Z3386⟩,⟨(R (R Z604 u5 5) u15 15),Z1567,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3719⟩,⟨(R Z897 u114 114),Z1837,Z2833,Z3936⟩,⟨(R u7 Z1127 7),(R (R Z2191 u41 41) u59 59),(R u61 Z3166 61),Z4051⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4155,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1462,Z2361,Z3512⟩,⟨(R u70 Z667 70),Z1627,Z2679,Z3784⟩,⟨(R (R Z949 u67 67) u87 87),(R (R Z1900 u69 69) u103 103),Z2892,Z3973⟩,⟨Z1283,Z2227,(R (R Z3259 u123 123) u125 125),Z4068⟩⟩,⟨⟨Z472,Z1500,Z2385,Z3589⟩,⟨(R u79 (R u71 Z732 71) 79),(R u50 Z1707 50),Z2736,Z3866⟩,⟨Z999,(R u7 Z1978 7),(R u122 (R u121 Z2976 121) 122),Z4011⟩,⟨(R (R Z1370 u89 89) u123 123),Z2243,Z3305,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4093,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1376,Z2254,Z3310⟩,⟨Z490,Z1511,Z2409,Z3614⟩,⟨Z758,(R Z1744 u114 114),(R (R Z2752 u113 113) u125 125),Z3880⟩,⟨(R Z1027 u5 5),Z2028,Z3052,Z4018⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4114,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1393,Z2275,Z3341⟩,⟨Z560,Z1534,Z2473,Z3660⟩,⟨Z845,Z1799,(R Z2802 u114 114),Z3917⟩,⟨(R u70 Z1091 70),(R (R Z2142 u41 41) u58 58),(R u61 (R u57 Z3106 57) 61),Z4037⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4134,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1417,Z2335,Z3424⟩,⟨(R u79 Z619 79),(R u79 Z1579 79),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3758⟩,⟨Z905,Z1846,(R (R Z2857 u87 87) u103 103),Z3947⟩,⟨Z1176,(R (R Z2196 u41 41) u59 59),Z3200,Z4057⟩⟩,⟨⟨⟨Z431,Z4161,Z431,Z431⟩,(R (R Z1479 u89 89) u125 125),Z2367,Z3564⟩,⟨(R u70 Z679 70),Z1637,Z2690,Z3792⟩,⟨(R Z976 u52 52),(R u70 Z1938 70),Z2901,Z3983⟩,⟨(R Z1295 u58 58),Z2232,Z3292,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4099,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1380,Z2258,Z3316⟩,⟨Z504,Z1516,(R u79 Z2415 79),Z3619⟩,⟨(R u79 Z775 79),Z1751,(R u50 Z2764 50),Z3885⟩,⟨Z1039,Z2051,(R (R (R (R Z3076 u52 52) u58 58) u59 59) u188 188),Z4022⟩⟩,⟨⟨⟨Z161,Z4119,Z161,Z161⟩,Z1404,Z2306,Z3372⟩,⟨Z575,Z1541,Z2483,Z3708⟩,⟨(R u50 Z863 50),(R Z1825 u52 52),Z2807,Z3924⟩,⟨(R u70 Z1099 70),(R u122 Z2160 122),(R u61 (R u57 Z3116 57) 61),Z4043⟩⟩,⟨⟨⟨(R (R u7 (R Z298 u5 5) 7) u15 15),Z4138,(R (R u7 (R Z298 u5 5) 7) u15 15),(R (R u7 (R Z298 u5 5) 7) u15 15)⟩,Z1421,Z2342,Z3439⟩,⟨(R u6 Z644 6),(R Z1609 u64 64),Z2639,Z3763⟩,⟨Z926,Z1850,Z2863,Z3955⟩,⟨Z1202,(R (R Z2220 u105 105) u123 123),Z3211,Z4061⟩⟩,⟨⟨⟨Z448,Z4165,Z448,Z448⟩,Z1485,Z2376,Z3570⟩,⟨(R u79 (R u71 Z720 71) 79),(R (R Z1661 u41 41) u49 49),(R Z2694 u114 114),Z3826⟩,⟨Z983,(R u70 Z1946 70),Z2907,Z3991⟩,⟨Z1328,Z2236,Z3296,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4103,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1385,Z2262,Z3320⟩,⟨(R u79 Z513 79),Z1520,(R u79 Z2424 79),Z3625⟩,⟨Z792,Z1769,Z2782,Z3904⟩,⟨Z1057,(R (R Z2061 u72 72) u103 103),(R u122 Z3090 122),Z4027⟩⟩,⟨⟨⟨Z187,Z4123,Z187,Z187⟩,Z1408,(R (R Z2325 u105 105) u125 125),Z3380⟩,⟨Z579,(R u79 Z1563 79),Z2487,Z3715⟩,⟨(R Z894 u114 114),Z1832,Z2815,Z3933⟩,⟨Z1105,(R Z2165 u105 105),(R u61 (R u57 Z3123 57) 61),Z4048⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4144,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1449 u25 25),Z2358,Z3508⟩,⟨(R u6 Z653 6),Z1616,(R Z2645 u123 123),Z3780⟩,⟨(R (R Z945 u67 67) u87 87),Z1884,(R (R Z2885 u52 52) u64 64),Z3963⟩,⟨(R (R Z1212 u72 72) u87 87),Z2224,Z3247,Z4065⟩⟩,⟨⟨Z460,Z1493,Z2382,Z3577⟩,⟨(R u79 (R u71 Z727 71) 79),(R (R Z1687 u105 105) u113 113),(R Z2723 u49 49),Z3830⟩,⟨Z987,Z1952,Z2911,Z3999⟩,⟨(R Z1347 u59 59),Z2240,Z3300,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4110,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1389,Z2267,Z3333⟩,⟨Z550,Z1530,(R Z2458 u64 64),Z3653⟩,⟨(R u65 Z821 65),Z1786,Z2793,Z3910⟩,⟨(R u6 Z1074 6),Z2135,Z3095,Z4032⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4129,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1412,Z2329,Z3390⟩,⟨(R u79 Z609 79),(R u79 Z1570 79),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3721⟩,⟨Z898,Z1838,Z2834,Z3937⟩,⟨(R u7 Z1129 7),(R Z2192 u41 41),(R u61 Z3168 61),Z4052⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4156,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1468,Z2362,Z3514⟩,⟨(R u70 Z668 70),Z1628,Z2680,Z3786⟩,⟨(R (R Z950 u67 67) u87 87),(R (R Z1901 u69 69) u103 103),Z2893,Z3975⟩,⟨(R (R Z1291 u25 25) u58 58),Z2228,(R (R Z3260 u123 123) u125 125),Z4069⟩⟩,⟨⟨Z473,Z1505,Z2387,Z3598⟩,⟨(R u79 Z735 79),(R u50 Z1710 50),Z2742,Z3868⟩,⟨Z1001,Z2011,(R u122 (R u121 Z2978 121) 122),Z4013⟩,⟨(R (R Z1371 u89 89) u123 123),Z2250,Z3306,Z4089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4094,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1377,Z2255,Z3312⟩,⟨(R Z495 u15 15),Z1512,Z2411,Z3615⟩,⟨(R u79 Z769 79),(R Z1745 u114 114),Z2753,Z3881⟩,⟨(R Z1028 u5 5),Z2034,(R (R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64) u188 188),Z4019⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4115,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1394,Z2276,Z3351⟩,⟨Z567,Z1535,Z2475,Z3661⟩,⟨(R u50 Z854 50),Z1810,(R Z2804 u114 114),Z3918⟩,⟨(R u70 Z1093 70),(R Z2143 u58 58),(R u61 (R u57 Z3110 57) 61),Z4038⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4135,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1418,Z2336,Z3432⟩,⟨(R u79 Z622 79),Z1587,(R (R Z2617 u49 49) u52 52),Z3759⟩,⟨Z907,Z1847,(R (R Z2858 u87 87) u103 103),Z3949⟩,⟨Z1178,Z2214,(R u122 Z3202 122),Z4058⟩⟩,⟨⟨⟨Z433,Z4162,Z433,Z433⟩,(R (R Z1480 u89 89) u125 125),Z2368,Z3566⟩,⟨Z682,Z1638,Z2691,Z3803⟩,⟨(R Z977 u52 52),(R u70 Z1940 70),Z2902,Z3985⟩,⟨(R u122 Z1315 122),Z2233,Z3293,Z4077⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4100,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,Z1381,Z2259,Z3317⟩,⟨(R u79 Z506 79),Z1517,(R u79 Z2418 79),Z3620⟩,⟨Z777,Z1754,(R u50 Z2765 50),Z3886⟩,⟨Z1048,Z2054,(R (R (R (R Z3077 u52 52) u59 59) u64 64) u188 188),Z4023⟩⟩,⟨⟨⟨Z162,Z4120,Z162,Z162⟩,Z1405,Z2311,Z3373⟩,⟨Z576,Z1552,Z2484,Z3710⟩,⟨Z872,Z1828,Z2811,Z3928⟩,⟨(R u70 Z1100 70),Z2161,(R u61 (R u57 Z3117 57) 61),Z4045⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4139,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1423,Z2353,Z3441⟩,⟨(R u6 Z648 6),(R Z1610 u64 64),(R (R Z2641 u113 113) u123 123),Z3775⟩,⟨Z928,Z1851,(R (R Z2880 u52 52) u64 64),Z3957⟩,⟨Z1204,(R Z2221 u123 123),(R (R Z3236 u59 59) u64 64),Z4062⟩⟩,⟨⟨⟨Z450,Z4166,Z450,Z450⟩,Z1487,Z2377,Z3572⟩,⟨(R u79 (R u71 Z721 71) 79),(R u65 Z1670 65),(R Z2695 u114 114),Z3827⟩,⟨Z984,(R u70 Z1947 70),Z2908,Z3993⟩,⟨(R (R Z1344 u25 25) u59 59),Z2237,Z3297,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4104,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1386,Z2264,Z3321⟩,⟨Z516,Z1522,(R u79 Z2427 79),Z3629⟩,⟨(R u1 Z795 1),Z1774,Z2783,Z3906⟩,⟨(R u6 Z1063 6),(R (R Z2062 u72 72) u103 103),(R u122 Z3091 122),Z4029⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u72 72),Z4124,(R (R Z188 u67 67) u72 72),(R (R Z188 u67 67) u72 72)⟩,Z1409,(R Z2326 u125 125),Z3382⟩,⟨Z580,Z1564,(R u50 Z2560 50),Z3716⟩,⟨(R Z895 u114 114),Z1833,Z2823,Z3934⟩,⟨(R u7 Z1116 7),Z2170,(R u61 (R u57 Z3124 57) 61),Z4049⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4145,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1456,Z2359,Z3509⟩,⟨(R u70 Z661 70),Z1624,(R (R Z2646 u113 113) u123 123),Z3782⟩,⟨(R (R Z947 u67 67) u87 87),Z1886,Z2890,Z3967⟩,⟨(R (R Z1213 u72 72) u87 87),Z2225,Z3257,Z4066⟩⟩,⟨⟨Z463,Z1494,Z2383,Z3578⟩,⟨(R u79 (R u71 Z729 71) 79),Z1693,Z2729,Z3854⟩,⟨Z994,(R u7 Z1965 7),(R u122 (R u121 Z2973 121) 122),Z4007⟩,⟨Z1354,Z2241,Z3303,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4111,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1390,Z2268,Z3335⟩,⟨Z551,Z1531,(R Z2460 u64 64),Z3654⟩,⟨(R u65 Z824 65),(R (R Z1794 u67 67) u103 103),Z2794,Z3912⟩,⟨(R u6 Z1076 6),(R (R Z2138 u41 41) u58 58),Z3097,Z4033⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4130,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1414,Z2330,Z3403⟩,⟨(R u79 Z610 79),(R u79 Z1572 79),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3722⟩,⟨Z900,Z1839,Z2837,Z3938⟩,⟨(R u7 Z1130 7),(R (R Z2193 u41 41) u59 59),(R (R Z3184 u58 58) u64 64),Z4053⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4157,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1476 u89 89) u125 125),Z2363,Z3515⟩,⟨(R u70 Z674 70),Z1634,Z2681,Z3787⟩,⟨Z951,(R u6 Z1923 6),Z2896,Z3977⟩,⟨(R (R Z1292 u25 25) u58 58),Z2229,(R Z3261 u125 125),Z4072⟩⟩,⟨⟨Z474,Z1508,Z2388,Z3602⟩,⟨Z739,Z1720,(R (R Z2747 u113 113) u125 125),Z3874⟩,⟨Z1002,Z2019,(R u122 (R u121 Z2979 121) 122),Z4015⟩,⟨(R (R Z1372 u89 89) u123 123),Z2251,Z3307,Z4090⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
