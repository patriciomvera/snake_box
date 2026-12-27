import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2223197 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3449251) (lf 548869) (lf 548869)) (lf 8560118005452542083208) (lf 14564335815) (lf 132507057873069)) (node (node (lf 401425) (lf 12483354682) (lf 401425) (lf 401425)) (lf 62125695672361) (lf 16040714439) (lf 9445818464107210014896)) (node (node (lf 119307817394325) (lf 136349643374616) (lf 119307817394325) (lf 119307817394325)) (lf 136901614182553) (lf 122610245001371) (lf 3195139)) (node (node (lf 106113677910169) (lf 138552827412566) (lf 106113677910169) (lf 106113677910169)) (lf 105015911309487) (lf 13134568226422339960868) (lf 3375425))) (node (node (node (lf 303109) (lf 3473791) (lf 303109) (lf 303109)) (lf 129205167022243) (lf 58829979607107) (lf 69826572574823)) (node (node (lf 10182981046451145187332) (lf 16107233392) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 12617973908) (lf 121510330671253) (lf 136904835801273)) (node (node (lf 120409073885339) (lf 102266795671606) (lf 120409073885339) (lf 120409073885339)) (lf 104466155389082) (lf 121510733455517) (lf 3293453)) (node (node (lf 55528357437477) (lf 131956831289446) (lf 55528357437477) (lf 55528357437477)) (lf 11806208975238779568160) (lf 66527500755045) (lf 3211601))) (node (node (node (lf 9740061023700435124228) (lf 12483338298) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11879686309) (lf 5436448843) (lf 140203907735727)) (node (node (lf 47832446984211) (lf 12886089792) (lf 47832446984211) (lf 47832446984211)) (lf 104465954168982) (lf 122060287959190) (lf 140754468700348)) (node (node (lf 10805813403) (lf 12483067962) (lf 10805813403) (lf 10805813403)) (lf 12953559213) (lf 6376054815) (lf 3277083)) (node (lf 56628540203047) (lf 5033746499) (lf 136905372803241) (lf 3440993))) (node (node (node (lf 253969) (lf 16107217008) (lf 253969) (lf 253969)) (lf 11879702699) (lf 1695823) (lf 62129454063665)) (node (node (lf 1253401) (lf 16644186232) (lf 1253401) (lf 1253401)) (lf 12416639145) (lf 16711885015) (lf 140754602934462)) (node (node (lf 10805829787) (lf 139650862661696) (lf 10805829787) (lf 10805829787)) (lf 69823350956079) (lf 1144036915530023070) (lf 3244337)) (node (lf 1384489) (lf 56630687948871) (lf 15772246187) (lf 3441003)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (lf 32438613270563) (lf 15638077637) (lf 139104396091565)) (node (node (lf 1450129) (lf 14228185172) (lf 1450129) (lf 1450129)) (lf 97318524526761) (lf 7583965263) (lf 1024121)) (node (node (lf 7969822190145161560200) (lf 102265856147496) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34638710399003) (lf 120960977551514) (lf 3350935)) (node (node (lf 864779649745617040) (lf 128657491050586) (lf 864779649745617040) (lf 864779649745617040)) (lf 140200551866527) (lf 1612349146718330918) (lf 3506497))) (node (node (node (lf 1351813) (lf 1105925) (lf 1351813) (lf 1351813)) (lf 1417261) (lf 120410416455883) (lf 61030076833839)) (node (node (lf 14295408787) (lf 16912539772) (lf 14295408787) (lf 14295408787)) (lf 1499191) (lf 120960574849172) (lf 136904768684216)) (node (node (lf 120409073868947) (lf 119858981978166) (lf 120409073868947) (lf 120409073868947)) (lf 68723839311931) (lf 139103053717661) (lf 3244303)) (node (node (lf 11611185315) (lf 131957099724906) (lf 11611185315) (lf 11611185315)) (lf 106115691421881) (lf 66527500754985) (lf 3408215))) (node (node (node (lf 368657) (lf 14228168788) (lf 368657) (lf 368657)) (lf 15906218149) (lf 6241787981) (lf 140203773452495)) (node (node (lf 100615582834835) (lf 14362484822) (lf 100615582834835) (lf 100615582834835)) (lf 1515577) (lf 1777753) (lf 210015244632158)) (node (node (lf 10805813397) (lf 136351925076026) (lf 10805813397) (lf 10805813397)) (lf 139101174472861) (lf 69825364418639) (lf 3457315)) (node (lf 127004935774371) (lf 13624729795) (lf 1925227) (lf 3539297))) (node (node (node (lf 1302673) (lf 16912523388) (lf 1302673) (lf 1302673)) (lf 11745452199) (lf 7449747535) (lf 13577312605488510795824)) (node (node (lf 84626873552489231146975240) (lf 17046839422) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 136902151184567) (lf 14564368537) (lf 141304359002305)) (node (node (lf 10671579287) (lf 126458065109076) (lf 10671579287) (lf 10671579287)) (lf 69823216705591) (lf 1585318752055656480) (lf 3424567)) (node (lf 57727112241161) (lf 14430036163) (lf 68727060930667) (lf 3285391)))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (lf 10994520702001000833058) (lf 972891882010476680) (lf 9298240007368015970476)) (node (node (lf 1812127763) (lf 14630838362) (lf 1812127763) (lf 1812127763)) (lf 7084346957107568115856) (lf 16174948559) (lf 1024085)) (node (node (lf 50031738740763) (lf 119858042454056) (lf 50031738740763) (lf 50031738740763)) (lf 105016045559979) (lf 6241869901) (lf 3547567)) (node (node (lf 11208532131) (lf 139652607492186) (lf 11208532131) (lf 11208532131)) (lf 9371810785588751548590) (lf 15638257863) (lf 3342661))) (node (node (node (lf 319495) (lf 1187973) (lf 319495) (lf 319495)) (lf 7315267629) (lf 120410416439491) (lf 69826438291503)) (node (node (lf 7822122132367603810436) (lf 10201735192) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1396146674501730326) (lf 1540282755513507862) (lf 8389501021)) (node (node (lf 981886983818403986) (lf 131953610063926) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115557187757) (lf 1135028616763637916) (lf 3162391)) (node (node (lf 30239321546787) (lf 136355548954736) (lf 30239321546787) (lf 30239321546787)) (lf 141300197728441) (lf 66528037642281) (lf 3539287))) (node (node (node (lf 9887797121271134814212) (lf 14630821978) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3288719403) (lf 15906480331) (lf 8855513644349823500462)) (node (node (lf 100615985488019) (lf 1187940) (lf 100615985488019) (lf 100615985488019)) (lf 31339772715033) (lf 5973401625) (lf 1720444884026638398)) (node (node (lf 14832345237) (lf 117660629778496) (lf 14832345237) (lf 14832345237)) (lf 1564735) (lf 122610245099679) (lf 3375401)) (node (lf 100617059360931) (lf 11953868503918561476612) (lf 1630363545496281130) (lf 3359079))) (node (node (node (lf 1433735) (lf 1187975) (lf 1433735) (lf 1433735)) (lf 16040452263) (lf 14027448523) (lf 141303419363565)) (node (node (lf 84628054252200188107210760) (lf 105563317338136) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12953526425) (lf 51133398212635) (lf 141304224751809)) (node (node (lf 14966579351) (lf 138552693194836) (lf 14966579351) (lf 14966579351)) (lf 106115691405487) (lf 1925351) (lf 3359035)) (node (lf 89464347826477860678565896) (lf 15503909063) (lf 59930565189709) (lf 3457393)))) (node (node (node (node (lf 873787397950718084) (lf 3359103) (lf 873787397950718084) (lf 873787397950718084)) (lf 102815948431523) (lf 1044953874766004360) (lf 62129856929895)) (node (node (lf 10403111059) (lf 15436144742) (lf 10403111059) (lf 10403111059)) (lf 8855301943827363070096) (lf 12544200349672429617172) (lf 1693419987324829752)) (node (node (lf 102815008792731) (lf 131952670539816) (lf 102815008792731) (lf 102815008792731)) (lf 104466222637226) (lf 6241820701) (lf 3178765)) (node (node (lf 1368227) (lf 16643981412) (lf 1368227) (lf 1368227)) (lf 9371806279240076607646) (lf 131407143297191) (lf 3195211))) (node (node (node (lf 1368199) (lf 11275378728) (lf 1368199) (lf 1368199)) (lf 11879686315) (lf 1053955576194228418) (lf 140203907735783)) (node (node (lf 30238650343447) (lf 12215001142) (lf 30238650343447) (lf 30238650343447)) (lf 105015777091735) (lf 122610110881991) (lf 141304224653501)) (node (node (lf 6241361947) (lf 105565599039546) (lf 6241361947) (lf 6241361947)) (lf 12685107357) (lf 8523604059) (lf 3473689)) (node (node (lf 56628540153895) (lf 139654620758136) (lf 56628540153895) (lf 56628540153895)) (lf 9445602264933595480224) (lf 16712016103) (lf 3490139))) (node (node (node (lf 1417373) (lf 15436128358) (lf 1417373) (lf 1417373)) (lf 4228243495) (lf 14832738501) (lf 1974385)) (node (node (lf 6715326495144419672198) (lf 15704662122) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 66524816023593) (lf 8120901657) (lf 141304358756543)) (node (node (lf 4228112411) (lf 128655746220096) (lf 4228112411) (lf 4228112411)) (lf 69823350956091) (lf 140202699579551) (lf 3522857)) (node (lf 6715398561535624495238) (lf 14295867589) (lf 15906726059) (lf 3506535))) (node (node (node (lf 1695919) (lf 11275395112) (lf 1695919) (lf 1695919)) (lf 35737416622121) (lf 13893198023) (lf 141303419347153)) (node (node (lf 119307280507029) (lf 10201366552) (lf 119307280507029) (lf 119307280507029)) (lf 16711622809) (lf 1558297154224209946) (lf 1157564758855909568)) (node (node (lf 4362346527) (lf 126458199326806) (lf 4362346527) (lf 4362346527)) (lf 106115691372703) (lf 1925283) (lf 3522875)) (node (lf 101716705222793) (lf 14027382981) (lf 62129722662957) (lf 3252619))))) (node (node (node (node (node (lf 286739) (lf 3473785) (lf 286739) (lf 286739)) (lf 8560118009301034123400) (lf 15638143175) (lf 139104127639757)) (node (node (lf 663569) (lf 12885426183) (lf 663569) (lf 663569)) (lf 62126769446957) (lf 16040845519) (lf 8892402629997261095088)) (node (node (lf 7969714099905612644488) (lf 138548666662936) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 9150449853405433495704) (lf 122060556427466) (lf 3219847)) (node (node (lf 106113677893785) (lf 139652339056726) (lf 106113677893785) (lf 106113677893785)) (lf 105015911309471) (lf 1892455) (lf 3408193))) (node (node (node (lf 565253) (lf 3506559) (lf 565253) (lf 565253)) (lf 837765199746654370) (lf 12175256455500821782594) (lf 62129856897103)) (node (node (lf 10268876947) (lf 16643981319) (lf 10268876947) (lf 10268876947)) (lf 12349374612) (lf 120960776315076) (lf 140754200363224)) (node (node (lf 102815008776339) (lf 105565330604086) (lf 102815008776339) (lf 102815008776339)) (lf 1548349) (lf 139103053766861) (lf 3326221)) (node (node (lf 10773096719422698307588) (lf 136354877866086) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 11806208975238779502624) (lf 57731273498665) (lf 3342673))) (node (node (node (lf 11342651529) (lf 12885426181) (lf 11342651529) (lf 11342651529)) (lf 12685025453) (lf 5167996997) (lf 140203773485287)) (node (node (lf 47832447049751) (lf 14227767313) (lf 47832447049751) (lf 47832447049751)) (lf 101167352037526) (lf 118761685827734) (lf 139104060407996)) (node (node (lf 10537361557) (lf 126456320278586) (lf 10537361557) (lf 10537361557)) (lf 12953559197) (lf 69825364451415) (lf 3490077)) (node (lf 88858040197222780681601030) (lf 13356277955) (lf 16175145129) (lf 3473761))) (node (node (node (lf 385041) (lf 16643981317) (lf 385041) (lf 385041)) (lf 11879702695) (lf 5436465227) (lf 13577312605488510992464)) (node (node (lf 31338296188951) (lf 16912449553) (lf 31338296188951) (lf 31338296188951)) (lf 12416639129) (lf 14564384921) (lf 140203706269886)) (node (node (lf 10805829783) (lf 117661971955796) (lf 10805829783) (lf 10805829783)) (lf 69823350956063) (lf 1144036915261587614) (lf 3309873)) (node (lf 26940786663461) (lf 12027664488512300269574) (lf 1071986469458493610) (lf 3457387)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (lf 58827831877675) (lf 15638143173) (lf 1135039063399416012)) (node (node (lf 1712273) (lf 14362001415) (lf 1712273) (lf 1712273)) (lf 106114751783081) (lf 7583965261) (lf 991333)) (node (node (lf 1269787) (lf 105564391079976) (lf 1269787) (lf 1269787)) (lf 1414164371881812010) (lf 122060489179290) (lf 3416479)) (node (node (lf 1335331) (lf 131956025983066) (lf 1335331) (lf 1335331)) (lf 140200551833775) (lf 1612345848116068390) (lf 3522881))) (node (node (node (lf 1613957) (lf 139269) (lf 1613957) (lf 1613957)) (lf 3288703019) (lf 129206509478091) (lf 69826438324303)) (node (node (lf 10537345173) (lf 17046683655) (lf 10537345173) (lf 10537345173)) (lf 34638307581975) (lf 990910679573102740) (lf 1153058409375531192)) (node (node (lf 837756402579759250) (lf 12214632502) (lf 837756402579759250) (lf 837756402579759250)) (lf 11658900734477227884572) (lf 1135028616763703500) (lf 3326223)) (node (node (lf 11611218085) (lf 136355146301546) (lf 11611218085) (lf 11611218085)) (lf 141300197744829) (lf 66528037642341) (lf 3424599))) (node (node (node (lf 630801) (lf 14362001413) (lf 630801) (lf 630801)) (lf 15906349229) (lf 14027432139) (lf 140203773452463)) (node (node (lf 118207768879251) (lf 14630469649) (lf 118207768879251) (lf 118207768879251)) (lf 35737953558569) (lf 5973401685) (lf 210015244632126)) (node (node (lf 12684894365) (lf 138550948364346) (lf 12684894365) (lf 12684894365)) (lf 16980091053) (lf 69825364418591) (lf 3227941)) (node (lf 100617059377319) (lf 1630403) (lf 61030211084363) (lf 3391845))) (node (node (node (lf 1433745) (lf 17046683653) (lf 1433745) (lf 1433745)) (lf 12819226795) (lf 5302214727) (lf 13577312605488242360368)) (node (node (lf 84628054144109948558278664) (lf 92369177608216) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 136901614297257) (lf 136903762026649) (lf 141304358969585)) (node (node (lf 12819095707) (lf 128657088397396) (lf 12819095707) (lf 12819095707)) (lf 69823216705583) (lf 1585318752055590944) (lf 3473719)) (node (lf 89464347826477860678582308) (lf 15503777987) (lf 62129722712141) (lf 3375473)))) (node (node (node (node (lf 1335443) (lf 3441021) (lf 1335443) (lf 1335443)) (lf 96218878664867) (lf 1044949476048404616) (lf 1135037413930401964)) (node (node (lf 1234000593027235859) (lf 819207) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 8855234388183685070992) (lf 16174948557) (lf 827477)) (node (node (lf 50031738707987) (lf 11275108392) (lf 50031738707987) (lf 50031738707987)) (lf 105016045559963) (lf 8389369947) (lf 3383707)) (node (node (lf 11476967587) (lf 15435874404) (lf 11476967587) (lf 11476967587)) (lf 9371810785588751548574) (lf 15638257831) (lf 3211591))) (node (node (node (lf 581639) (lf 10200743941) (lf 581639) (lf 581639)) (lf 4094009381) (lf 129207314800843) (lf 140203907735787)) (node (node (lf 1237015) (lf 11274616849) (lf 1237015) (lf 1237015)) (lf 11437260579666835849238) (lf 1540279456911376406) (lf 8389500989)) (node (node (lf 981886983952621714) (lf 136351656640566) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115557187741) (lf 1135028616360984732) (lf 3375385)) (node (node (lf 56627600613411) (lf 138554572243056) (lf 56627600613411) (lf 56627600613411)) (lf 7121298999747529801888) (lf 136905372803303) (lf 3359067))) (node (node (node (lf 1286289) (lf 819205) (lf 1286289) (lf 1286289)) (lf 3288719399) (lf 14027432133) (lf 9372026984762365821102)) (node (node (lf 118208171532435) (lf 15435874321) (lf 118208171532435) (lf 118208171532435)) (lf 66524279136297) (lf 66526426882073) (lf 1720444884026638398)) (node (node (lf 14832607389) (lf 119859653066816) (lf 14832607389) (lf 14832607389)) (lf 35738356244535) (lf 140202699612367) (lf 3424553)) (node (lf 127005338427555) (lf 13758931139) (lf 1630363545428901930) (lf 3408231))) (node (node (node (lf 1695879) (lf 10200743943) (lf 1695879) (lf 1695879)) (lf 16040583343) (lf 14027448519) (lf 141303419363561)) (node (node (lf 84628054252200188107194376) (lf 116558433779736) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 16711688377) (lf 1558297154291458122) (lf 141304224686273)) (node (node (lf 14966841503) (lf 139652204838996) (lf 14966841503) (lf 14966841503)) (lf 106115691405471) (lf 1892547) (lf 3391803)) (node (lf 101716168335525) (lf 127008023044291) (lf 59930565189677) (lf 3482023)))) (node (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (lf 129205167038635) (lf 1663051) (lf 69826572574827)) (node (node (lf 84672462880915) (lf 15704342535) (lf 84672462880915) (lf 84672462880915)) (lf 12685090965) (lf 121510599237829) (lf 141303956185305)) (node (node (lf 120407194837147) (lf 136350717116456) (lf 120407194837147) (lf 120407194837147)) (lf 104466222637210) (lf 8389369885) (lf 3195149)) (node (node (lf 1400995) (lf 16912449636) (lf 1400995) (lf 1400995)) (lf 1581121) (lf 1071984270166769830) (lf 3293515))) (node (node (node (lf 1630343) (lf 12214255621) (lf 1630343) (lf 1630343)) (lf 11611234469) (lf 1053962173263995074) (lf 132507192058063)) (node (node (lf 47830836387863) (lf 12482723857) (lf 47830836387863) (lf 47830836387863)) (lf 101717107859607) (lf 122610110881943) (lf 141304224522429)) (node (node (lf 4093911069) (lf 116560715481146) (lf 4093911069) (lf 4093911069)) (lf 16980091067) (lf 6376087583) (lf 3490073)) (node (node (lf 30239724199971) (lf 139654889193596) (lf 30239724199971) (lf 30239724199971)) (lf 9445602263833815416992) (lf 136904835915945) (lf 3318163))) (node (node (node (lf 1679517) (lf 15704342533) (lf 1679517) (lf 1679517)) (lf 7449468967) (lf 15906480325) (lf 62129856913489)) (node (node (lf 7895918115861830975622) (lf 16107044881) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 66524816023577) (lf 14564384981) (lf 140203773386943)) (node (node (lf 4228112407) (lf 131954281152576) (lf 4228112407) (lf 4228112407)) (lf 35738356211759) (lf 1144036915530088654) (lf 3162411)) (node (lf 8486285992611741450374) (lf 954875284410613892) (lf 130307900137643) (lf 3539303))) (node (node (node (lf 927837191354318982) (lf 12214255623) (lf 927837191354318982) (lf 927837191354318982)) (lf 62125695688745) (lf 14966972619) (lf 141303419347121)) (node (node (lf 101715094462601) (lf 126454038577176) (lf 101715094462601) (lf 101715094462601)) (lf 106115288604825) (lf 122610379350219) (lf 1157563659344281792)) (node (node (lf 2214830105) (lf 128657222615126) (lf 2214830105) (lf 2214830105)) (lf 140200686117047) (lf 128658297077922) (lf 3277117)) (node (lf 128105521225897) (lf 14564253893) (lf 110016824881924623227781164) (lf 3375481))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3506553) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118009301034107016) (lf 14564253833) (lf 139104127639725)) (node (node (lf 1187977) (lf 12886007872) (lf 1187977) (lf 1187977)) (lf 62126769446953) (lf 8781650092566125297862) (lf 9445818464107209818288)) (node (node (lf 7969822186296669536392) (lf 139648178307096) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1531963) (lf 122060556427418) (lf 3227907)) (node (node (lf 725166411895472272) (lf 14630551642) (lf 725166411895472272) (lf 725166411895472272)) (lf 140200551866551) (lf 61029808136231) (lf 3440961))) (node (node (node (lf 1122437) (lf 3539327) (lf 1122437) (lf 1122437)) (lf 1053937981860438178) (lf 12175328513094859710530) (lf 62129856897071)) (node (node (lf 117108257235091) (lf 16644104312) (lf 117108257235091) (lf 117108257235091)) (lf 12617810068) (lf 120960776315028) (lf 140754200363192)) (node (node (lf 120407194820755) (lf 116560447045686) (lf 120407194820755) (lf 120407194820755)) (lf 35738222026797) (lf 139103053766813) (lf 3162383)) (node (node (lf 95119098552483) (lf 138553901154406) (lf 95119098552483) (lf 95119098552483)) (lf 11806208975238511067168) (lf 66528037642343) (lf 3391829))) (node (node (node (lf 6198790635083801870468) (lf 12885991488) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15906250925) (lf 6241755211) (lf 140203773485263)) (node (node (lf 84022336846697872777953286) (lf 14228267092) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 855785096552431766) (lf 999917878962077846) (lf 1153060608667254972)) (node (node (lf 12684861595) (lf 128655343566906) (lf 12684861595) (lf 12684861595)) (lf 16980123837) (lf 52232909938719) (lf 3359007)) (node (lf 96218610196643) (lf 13624713411) (lf 16712016041) (lf 3490145))) (node (node (node (lf 647185) (lf 16644087928) (lf 647185) (lf 647185)) (lf 12819243183) (lf 5436465223) (lf 13577312605488510992432)) (node (node (lf 48930482233367) (lf 16912621692) (lf 48930482233367) (lf 48930482233367)) (lf 16711622839) (lf 136903762043033) (lf 141304359002361)) (node (node (lf 12819112095) (lf 119860995244116) (lf 12819112095) (lf 12819112095)) (lf 34638576148527) (lf 6241853521) (lf 3359031)) (node (lf 22542605918217) (lf 12027736546106338197510) (lf 1941613) (lf 3539307)))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (lf 58827831894059) (lf 15637979273) (lf 1135039063399415980)) (node (node (lf 1204243) (lf 14362402902) (lf 1204243) (lf 1204243)) (lf 106114751766697) (lf 12396716465226540220432) (lf 991317)) (node (node (lf 50029859676187) (lf 116559507521576) (lf 50029859676187) (lf 50029859676187)) (lf 1414164371881811994) (lf 1810525) (lf 3449251)) (node (node (lf 2886000675) (lf 136354072559706) (lf 2886000675) (lf 2886000675)) (lf 140200551833759) (lf 13208364209916567142438) (lf 3547567))) (node (node (node (lf 73735) (lf 1187845) (lf 73735) (lf 73735)) (lf 4094009387) (lf 120410282221763) (lf 69826438324271)) (node (node (lf 14295441557) (lf 17046757502) (lf 14295441557) (lf 14295441557)) (lf 1396149973103861798) (lf 1761367) (lf 1153058409375531192)) (node (node (lf 981871590655615122) (lf 126456051843126) (lf 981871590655615122) (lf 981871590655615122)) (lf 11658900736126696652828) (lf 995415378645057692) (lf 3424531)) (node (node (lf 774711505958748292) (lf 138554169589866) (lf 774711505958748292) (lf 774711505958748292)) (lf 141300197744825) (lf 62129454227497) (lf 3473751))) (node (node (node (lf 630789) (lf 14362386518) (lf 630789) (lf 630789)) (lf 8707709976289488486564) (lf 13758980293) (lf 9372026984762366017742)) (node (node (lf 118208171548823) (lf 14630920282) (lf 118208171548823) (lf 118208171548823)) (lf 35737953558553) (lf 48934106603545) (lf 210015244501054)) (node (node (lf 14832378013) (lf 139650460008506) (lf 14832378013) (lf 14832378013)) (lf 16980091037) (lf 122610245099727) (lf 3162407)) (node (lf 127005338443943) (lf 1663171) (lf 61030076604459) (lf 3424613))) (node (node (node (lf 1695889) (lf 17046741118) (lf 1695889) (lf 1695889)) (lf 16040452267) (lf 6375989323) (lf 13577312604388730732592)) (node (node (lf 84628054252200188107210772) (lf 100065759117336) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 136901614297241) (lf 16711884953) (lf 141304358969537)) (node (node (lf 14966579355) (lf 131955623329876) (lf 14966579355) (lf 14966579355)) (lf 69823216705567) (lf 1585318751787155488) (lf 3506487)) (node (lf 89464347790445215167578120) (lf 14430101703) (lf 62129722712109) (lf 3408241)))) (node (node (node (node (lf 1597587) (lf 3473789) (lf 1597587) (lf 1597587)) (lf 102816082665643) (lf 1044953874094915720) (lf 1135039063399170220)) (node (node (lf 10134659219) (lf 1106020) (lf 10134659219) (lf 10134659219)) (lf 8855301943827497320592) (lf 1080978823360118928) (lf 2039929)) (node (node (lf 10404224882845128286226) (lf 126455112319016) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103916399583387) (lf 6241869853) (lf 3178761)) (node (node (lf 1351843) (lf 15704342628) (lf 1351843) (lf 1351843)) (lf 9371810785588751483038) (lf 16040911047) (lf 3227975))) (node (node (node (lf 1122439) (lf 10201636888) (lf 1122439) (lf 1122439)) (lf 7315365933) (lf 129207314768067) (lf 132507192090831)) (node (node (lf 30238247673875) (lf 11275477032) (lf 30238247673875) (lf 30238247673875)) (lf 1396149973036613654) (lf 12617996333166656798742) (lf 1711436585126035516)) (node (node (lf 1286173) (lf 138550679928886) (lf 1286173) (lf 1286173)) (lf 139101174472891) (lf 1826911) (lf 3408153)) (node (node (lf 30239724216359) (lf 139654083887216) (lf 30239724216359) (lf 30239724216359)) (lf 9445602264933595545776) (lf 16175145191) (lf 3391835))) (node (node (node (lf 1417361) (lf 1089636) (lf 1417361) (lf 1417361)) (lf 4228259887) (lf 14832771277) (lf 9372026984762097385646)) (node (node (lf 118209782145171) (lf 15436226662) (lf 118209782145171) (lf 118209782145171)) (lf 66524279136281) (lf 8120901717) (lf 141304358887647)) (node (node (lf 8117414157133615939732) (lf 12885721152) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738356244527) (lf 140202699612319) (lf 3457321)) (node (lf 127005875298467) (lf 14295802051) (lf 16040960235) (lf 3424615))) (node (node (node (lf 1433759) (lf 10201653272) (lf 1433759) (lf 1433759)) (lf 8781505959783715651750) (lf 14966989007) (lf 141303419363537)) (node (node (lf 88520954929301) (lf 117657945423896) (lf 88520954929301) (lf 88520954929301)) (lf 12416524441) (lf 1558297154291458074) (lf 141303956250817)) (node (node (lf 1318945) (lf 119861129461846) (lf 1318945) (lf 1318945)) (lf 140200686117051) (lf 1892515) (lf 3440955)) (node (lf 101716705222823) (lf 127008023109831) (lf 68727060930661) (lf 3506545)))) (node (node (node (node (lf 73733) (lf 3408255) (lf 73733) (lf 73733)) (lf 102816082649251) (lf 58829979623499) (lf 62129856929871)) (node (node (lf 1220629) (lf 15704580202) (lf 1220629) (lf 1220629)) (lf 12416491669) (lf 121510599237781) (lf 141303956185273)) (node (node (lf 102814874558611) (lf 138549740404776) (lf 102814874558611) (lf 102814874558611)) (lf 855787295844155546) (lf 121510733455565) (lf 3244301)) (node (node (lf 1351717) (lf 17046683748) (lf 1351717) (lf 1351717)) (lf 35738222010417) (lf 1908841) (lf 3342667))) (node (node (node (lf 1122313) (lf 12214902838) (lf 1122313) (lf 1122313)) (lf 12684992683) (lf 1053962173398212802) (lf 132507192058031)) (node (node (lf 47832447000599) (lf 12483436602) (lf 47832447000599) (lf 47832447000599)) (lf 105015642742935) (lf 122609976533143) (lf 140754468831452)) (node (node (lf 4093878293) (lf 117660227125306) (lf 4093878293) (lf 4093878293)) (lf 139100906021037) (lf 6376054863) (lf 3522841)) (node (lf 56628003266595) (lf 1597507) (lf 15638257833) (lf 3375457))) (node (node (node (lf 1679533) (lf 15704563818) (lf 1679533) (lf 1679533)) (lf 7449600047) (lf 15906611405) (lf 62129856716849)) (node (node (lf 7896026205551489900678) (lf 16107315312) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 66524279021593) (lf 136903762043093) (lf 140754603065566)) (node (node (lf 6375858207) (lf 136352327729216) (lf 6375858207) (lf 6375858207)) (lf 35738356211743) (lf 1004422578034032798) (lf 3457325)) (node (lf 8486322021408760414342) (lf 1630279) (lf 16040943819) (lf 3359083))) (node (node (node (lf 139273) (lf 12214919222) (lf 139273) (lf 139273)) (lf 62126769446959) (lf 16040714443) (lf 141303419314353)) (node (node (lf 119309428007063) (lf 128653061865496) (lf 119309428007063) (lf 119309428007063)) (lf 136902151184553) (lf 122610379350171) (lf 3162371)) (node (node (lf 4362346525) (lf 131955757547606) (lf 4362346525) (lf 4362346525)) (lf 140200686117039) (lf 7315726437) (lf 3309885)) (node (lf 128105521160329) (lf 15637995717) (lf 139104396091627) (lf 3408249))))) (node (node (node (node (node (lf 1204357) (lf 3539321) (lf 1204357) (lf 1204357)) (lf 1400875) (lf 15637995657) (lf 139104396091597)) (node (node (lf 1319057) (lf 14227767303) (lf 1319057) (lf 1319057)) (lf 91880723694654925561987088) (lf 1712209) (lf 9445818464106941382832)) (node (node (lf 7969822190145161576584) (lf 100066832859176) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 34638710399019) (lf 999920078253801626) (lf 3252619)) (node (node (lf 864779649745649808) (lf 126458467762266) (lf 864779649745649808) (lf 864779649745649808)) (lf 140200551866543) (lf 1612349146718330950) (lf 3473729))) (node (node (node (lf 1220741) (lf 57349) (lf 1220741) (lf 1220741)) (lf 1053944579064422562) (lf 12175328519692063694914) (lf 69826438324327)) (node (node (lf 10537312403) (lf 16912449543) (lf 10537312403) (lf 10537312403)) (lf 103366442385556) (lf 118761551593620) (lf 140754200232120)) (node (node (lf 120409073901723) (lf 117659958689846) (lf 120409073901723) (lf 120409073901723)) (lf 35738222026781) (lf 139103053717709) (lf 3211535)) (node (node (lf 11342749859) (lf 139653412798566) (lf 11342749859) (lf 11342749859)) (lf 11806208974138999439392) (lf 62129454243881) (lf 3359063))) (node (node (node (lf 237585) (lf 14227767301) (lf 237585) (lf 237585)) (lf 12684992677) (lf 7315497035) (lf 140203773485231)) (node (node (lf 87421443301523) (lf 14362001425) (lf 87421443301523) (lf 87421443301523)) (lf 104465886920854) (lf 122060220711062) (lf 2089087)) (node (node (lf 14832345243) (lf 131953878499386) (lf 14832345243) (lf 14832345243)) (lf 139101174472877) (lf 69825364451359) (lf 3522847)) (node (lf 100616656707747) (lf 1614019) (lf 1117024664621465768) (lf 3514795))) (node (node (node (lf 9961593105864873607174) (lf 16912449541) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040468655) (lf 6376005711) (lf 111225344864161882050265136)) (node (node (lf 48932092846103) (lf 17046683665) (lf 48932092846103) (lf 48932092846103)) (lf 106115288719529) (lf 16711885013) (lf 141304359002353)) (node (node (lf 14966595743) (lf 14227898452) (lf 14966595743) (lf 14966595743)) (lf 34638576148511) (lf 1585318752055656528) (lf 3408183)) (node (lf 26940786663433) (lf 13893165251) (lf 62129722712165) (lf 3342701)))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (lf 58827831861283) (lf 1044953874766020804) (lf 1080994218401956012)) (node (node (lf 1543675923) (lf 14630469639) (lf 1543675923) (lf 1543675923)) (lf 132504104607917) (lf 14027448525) (lf 1024101)) (node (node (lf 50031738724379) (lf 117659019165736) (lf 50031738724379) (lf 50031738724379)) (lf 1414164371814563866) (lf 6241869909) (lf 3482023)) (node (node (lf 1306066984232058915) (lf 138553095848026) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 7084410014100092207262) (lf 1612349146650951718) (lf 3178821))) (node (node (node (lf 188423) (lf 1089553) (lf 188423) (lf 188423)) (lf 4094042157) (lf 129207314784459) (lf 69826438291535)) (node (node (lf 14295474325) (lf 10200743953) (lf 14295474325) (lf 14295474325)) (lf 1396149973103861782) (lf 1540282755513507910) (lf 2072701)) (node (node (lf 981886983952629915) (lf 128655075131446) (lf 981886983952629915) (lf 981886983952629915)) (lf 12953559227) (lf 1135028616763703452) (lf 3227925)) (node (node (lf 1368103) (lf 139653681234026) (lf 1368103) (lf 1368103)) (lf 141300197744801) (lf 66527500738601) (lf 3490135))) (node (node (node (lf 630829) (lf 14630469637) (lf 630829) (lf 630829)) (lf 1433647) (lf 14832738507) (lf 9372026984762366017710)) (node (node (lf 118209782161559) (lf 819217) (lf 118209782161559) (lf 118209782161559)) (lf 66524816023607) (lf 8120901719) (lf 1720444884026638398)) (node (node (lf 12684861589) (lf 116561118134336) (lf 12684861589) (lf 12684861589)) (lf 9298023808194401632412) (lf 140202699612375) (lf 3227943)) (node (lf 127005875314855) (lf 1613893) (lf 1630363545496281162) (lf 3539301))) (node (node (node (lf 1302663) (lf 1105937) (lf 1302663) (lf 1302663)) (lf 12819226791) (lf 7449731147) (lf 132507192107241)) (node (node (lf 84628054252196339615170568) (lf 102264782405656) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12953526441) (lf 1794139) (lf 141304224751857)) (node (node (lf 12819095703) (lf 136353669906516) (lf 12819095703) (lf 12819095703)) (lf 106115691405495) (lf 1585317652275527712) (lf 3522871)) (node (lf 89464347826474012186542088) (lf 15503843527) (lf 68726792478821) (lf 3441009)))) (node (node (node (node (lf 1597603) (lf 3539325) (lf 1597603) (lf 1597603)) (lf 129204361732267) (lf 1044953874766020744) (lf 1957999)) (node (node (lf 10403094675) (lf 15435874311) (lf 10403094675) (lf 10403094675)) (lf 8855301943827497287824) (lf 1744981) (lf 8121032793)) (node (node (lf 10404368998033204142098) (lf 128654135607336) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015911211163) (lf 8389369941) (lf 3227913)) (node (node (lf 11476983971) (lf 16107044964) (lf 11476983971) (lf 11476983971)) (lf 9371810785588483047582) (lf 15503777959) (lf 3162443))) (node (node (node (lf 1237127) (lf 11274616837) (lf 1237127) (lf 1237127)) (lf 90673421238059478307651620) (lf 981897982156300482) (lf 132507192090799)) (node (node (lf 47830433718291) (lf 12214255633) (lf 47830433718291) (lf 47830433718291)) (lf 105015777091751) (lf 1540282755446259734) (lf 141304224653533)) (node (node (lf 4093878299) (lf 139650191573046) (lf 4093878299) (lf 4093878299)) (lf 12685107373) (lf 6376087639) (lf 3424537)) (node (node (lf 56628003282983) (lf 138555109113976) (lf 56628003282983) (lf 56628003282983)) (lf 9445602264933595545760) (lf 132506789404841) (lf 3440987))) (node (node (node (lf 1679505) (lf 15435874309) (lf 1679505) (lf 1679505)) (lf 3154468903) (lf 15906513101) (lf 9372022478413690945710)) (node (node (lf 118209782210711) (lf 15704342545) (lf 118209782210711) (lf 118209782210711)) (lf 35737953443865) (lf 5973385241) (lf 141304358887615)) (node (node (lf 2080595991) (lf 126456722931776) (lf 2080595991) (lf 2080595991)) (lf 35738356244511) (lf 140202699579599) (lf 3506473)) (node (lf 127005875364007) (lf 117111747289283) (lf 131407546245323) (lf 3457383))) (node (node (node (lf 1695903) (lf 11274616839) (lf 1695903) (lf 1695903)) (lf 1450033) (lf 16040730831) (lf 141303419347177)) (node (node (lf 84122774184073) (lf 119856968712216) (lf 84122774184073) (lf 84122774184073)) (lf 16711622825) (lf 12765570287955624935450) (lf 1157564759124345024)) (node (node (lf 2214846489) (lf 14362116182) (lf 2214846489) (lf 2214846489)) (lf 106115691372719) (lf 1925315) (lf 3506491)) (node (lf 101716168335497) (lf 8486466157489704943750) (lf 62129722662989) (lf 3539313)))) (node (node (node (node (lf 172037) (lf 3441023) (lf 172037) (lf 172037)) (lf 129205167055019) (lf 58829979639883) (lf 62129856929839)) (node (node (lf 10182981046450943836164) (lf 16107044871) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12617973924) (lf 119311307415701) (lf 141303956054201)) (node (node (lf 120407060603027) (lf 139649252048936) (lf 120407060603027) (lf 120407060603027)) (lf 103366643761306) (lf 139103053766869) (lf 3260685)) (node (node (lf 55528088969251) (lf 128658296356966) (lf 55528088969251) (lf 55528088969251)) (lf 11806208975238779568176) (lf 62129454243941) (lf 3178833))) (node (node (node (lf 9739988966106397196292) (lf 12482723845) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 15906218155) (lf 1679437) (lf 140203907735759)) (node (node (lf 47830836371475) (lf 12885426193) (lf 47830836371475) (lf 47830836371475)) (lf 104465954168998) (lf 122060287959238) (lf 140754468831420)) (node (node (lf 85837127663781805736280084) (lf 119859250413626) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139100906021021) (lf 8523604055) (lf 3244315)) (node (lf 56628540137507) (lf 5033730115) (lf 16712081641) (lf 3408225))) (node (node (node (lf 918828892453732484) (lf 16107044869) (lf 918828892453732484) (lf 918828892453732484)) (lf 91277957943850287122169894) (lf 8707854109071898132676) (lf 62129722695729)) (node (node (lf 7896026205551422750854) (lf 16643981329) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12953526455) (lf 119311441764505) (lf 140754603065534)) (node (node (lf 86441664369572614550798358) (lf 138551351017536) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 69823350956087) (lf 1144036915530088606) (lf 3522863)) (node (lf 8486322024707295297670) (lf 56630687883331) (lf 16040943787) (lf 3391851))) (node (node (node (lf 270353) (lf 12482723847) (lf 270353) (lf 270353)) (lf 35737416605737) (lf 14966972615) (lf 9445818464107210014928)) (node (node (lf 101715631349909) (lf 131951596797976) (lf 101715631349909) (lf 101715631349909)) (lf 136902151184537) (lf 121510733373595) (lf 3187075)) (node (node (lf 4362346521) (lf 136353804124246) (lf 4362346521) (lf 4362346521)) (lf 140200686117023) (lf 7315693605) (lf 3350935)) (node (lf 8560118009301034123428) (lf 13356277897) (lf 132507057873101) (lf 3424633))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x26f6345868d12cd 0x26fe4b784cb12fd 0x26fc26a84cf12c5 0x26fe267897689ab) (w 0x27062d085ab1341 0x27044c985a5132d 0x268c2cf89b09383 0xa7a4e1c9c11332)) (q (w 0xb6448349c58592 0x24aa4e4c923138f 0x1a2c4aa49cb8d16 0x273e05684a6939b) (w 0x1c9a4e8c72700cd 0x1403387011016 0x27560df81c113a7 0x1b2a4ebc3f1097d))) (q (q (w 0xcbc18d49d986d2 0x27762a9850293b7 0x180c02f49df8866 0x206c3b249e18c0a) (w 0xab44f2c7fb13c7 0x1bf4404871893cf 0x124f4c00500a2 0x18642c446fd8dfa)) (q (w 0x144381871a93d7 0x278238dc7270e07 0x148c02f4727867e 0x27be0dc82ac93db) (w 0x12124f8c0bd055d 0x4a428249f387ba 0xc6c0b9850493eb 0xe242ac86e293ef)))) (q (q (q (w 0x27ee3f987d693f3 0xab42c489fd8ed6 0x30c06089d493ff 0x18fc37386dc93ab) (w 0x280e10a831c9403 0x1d42502c4510d79 0x7ac503c7d11036 0x282e22885089413)) (q (w 0x2836228823f00bd 0x1b72507c5750031 0x9cc03d4a118dd6 0x1f7640d87dc9427) (w 0x1ea50ac5e70ba1 0x284a50bc64b0902 0x20243c74a138902 0x94410847978f2e))) (q (q (w 0x286626e84c08423 0x1292502c44f1409 0x1aec1504a1b8152 0x17a50ec0ad05f2) (w 0x206c3e84a1f88b2 0xfc427084c29443 0x28961a286be9447 0xb941614a278dd2)) (q (w 0x28ae1a283ba9453 0x13ca516c4db0985 0x1a2c4294a2f8a1a 0x28ce3fc87949463) (w 0x28d617986f50d49 0x1eac51bc801103d 0x28ee2d188529473 0x211c51ec3f11459))))) (q (q (q (q (w 0x290617486a6947f 0x1ba435e4a438de2 0x1c4c3fd8698948b 0xde41bb807a948f) (w 0x20b441482e9058a 0x1dc63898770858b 0x1a92524c2f30d49 0x29363788a4b85d2)) (q (w 0x131a3a7c7f90e9d 0x206c40c4a4f8a9e 0x1b2c529c7fb14a3 0x1aa252ac6210d32) (w 0x1bc43534a5785ee 0x296e17082c294b3 0x296a52ec34700bd 0xb0252fc1af0166))) (q (q (w 0x14d42604a6185be 0x299629c86cc94c7 0x1a8a533c37513b5 0x1bb45244a6989c2) (w 0x29b629a86cc94d7 0x2c4537c4dd0d4d 0xa7c15183430756 0x9bc0ed80130322)) (q (w 0x20a400d8a2914c2 0x13743544a7185d2 0x29d6348884694e7 0x29de423869310a5) (w 0x1af2407c811101d 0x18e436f4a798a4e 0x16ec17e86a494f7 0x29fe1eb84a294fb)))) (q (q (q (w 0x2a062a684330a15 0xb02541c70f0ea9 0x1c3c3c34a8585ca 0x2a260f78836950f) (w 0x2a2e433868f10a5 0x1b32546c33b0635 0xc6a547c7131032 0x28c44314a91866a)) (q (w 0x2a4e1af82ac9463 0x2a5637284d910c5 0x20dc54bc5c514ad 0x17140dc88369533) (w 0x20043c24a9b90ae 0x1b642604a9d8ffe 0x1c343ff4a9f8992 0x288e5118a9a9543))) (q (q (w 0x2a8e2648a9b8d46 0x1d94552c81b0f01 0x1c343b482ac954f 0x14d43668aa9903e) (w 0x2aae26b88471432 0x28fa556c6270b1d 0x16fc3514a3f89ae 0x1d5454383a4955f)) (q (w 0x20dc543c1ef050a 0x16742df85c510be 0x1324010801d0d46 0x1ef2558c4d910c6) (w 0x144c2b5858f1442 0x153c42b884f0c46 0x28641ee83f10a6a 0x135c2448847145a)))))) (q (q (q (q (q (w 0x2a54375886710be 0x1b2a510c4d910c6 0x1f1c39d4a37946e 0x288c17e86a88e77) (w 0xfc442b81b9106e 0x182402f4a23945a 0x1f2e40887ca952b 0x1324559c2f30d4d)) (q (w 0x138454d4ab59462 0x16742e28a889537 0x1b22544c021003a 0x2a7c542446988d2) (w 0x2ade17286a6953f 0x1f0255cc5b30d45 0x9bc03d4abb8e1a 0x2afe52887bc957b))) (q (q (w 0xd445424ac18d92 0x2b1632486dc9587 0xc6a563c53f0d99 0x2a243524ac9870a) (w 0x2b2e51482e5035e 0x2b36310859f0b11 0x2a2e42186f11515 0xa8c1a184e70161)) (q (w 0x76c0098191053e 0x2b3e414801b0b06 0x171456785b910ad 0x2a1455b83770d4a) (w 0xb24567c0e11452 0x2b4e310858695a3 0x20dc56ac5c50d49 0x2a5256bc2c905ae)))) (q (q (q (w 0x132454b4a958c0e 0x20dc0dc8aaa95b3 0x28fc42b4aab95b2 0x6e45434aab9556) (w 0x2a64010801d1476 0x28fc375885710be 0x2a1e2648aab10d6 0xa140f68a070b15)) (q (w 0x281e010801d1476 0x1c1c3ca83e31532 0x19c42b885f0e52 0x21ac5108a3f0dd6) (w 0x2a1c155835f06b6 0x2cc4158001104e 0x212c07380e50992 0x2a8c55840018172))) (q (q (w 0x39607380e50166 0x1a8c50385c5106d 0x211c42f8a2d07ba 0x155c03d84d70c82) (w 0x1b8436f88570ab2 0xaac1af886b147e 0x20a400080e506a2 0x212c26480b3105a)) (q (w 0x206453186cc8003 0x7bc3a880e58e26 0x8400e8ad9106e 0x1324354859d035e) (w 0xe52155ca2905ca 0x21aa383c17304de 0x2cc56182ab153e 0x441d884b01ce))))) (q (q (q (q (w 0x1e562648ab68557 0x1b223a9c8010ea5 0xaac3ca48278c5e 0xab2000c0011076) (w 0x6bc54442ab9446 0xb1617482c50d52 0x169c35482fd106d 0x20ec511858d1512)) (q (w 0x1c343a887d5058a 0x1b2440c881f0e26 0xf7429a858d8c42 0x28b41f68a1910ae) (w 0x21ac42f8847147e 0x132437686f509ae 0x210c05980e7156a 0x1d62000c84b0002))) (q (q (w 0x451847598e22 0x1e561a286c08003 0x2415c1290641 0x5fc079400189a2) (w 0x3cc0728732940f 0x39600f801d02fe 0x392510c2e50d51 0x39642580010166)) (q (w 0x1e141d282851531 0x5fc07987370e1a 0x39443586eb10be 0x1384000801f003a) (w 0xaac41d40e59096 0x1c343a88769058a 0x1b3440c881f0e26 0x2864516853508fe)))) (q (q (q (w 0x219c43584e114ea 0x39442186f10dda 0x20ea072c84b0166 0xd44059835f150a) (w 0x144c42740e581ca 0xaae29a854f0ad2 0x286442385170931 0x1c343d287c10556)) (q (w 0x3cc39a87370e16 0x21ac372886702fe 0x8c00f801d01ca 0x39642580010166) (w 0x14d41f8858d10ad 0x2864261847f07ba 0x1bd442f86ed10d6 0x210c378886714ea))) (q (q (w 0x138442580b301ca 0x2a6c41d40e59096 0x1a8c3aa8ab71512 0x1c3c39c8a068557) (w 0x39400f801d0556 0xaae05980011096 0x3941558ab31085 0x1ea072c84b09c2)) (q (w 0x130c260847f02e6 0x20dc5428a290396 0x20a416682d71076 0x29c441d42ab905a) (w 0x16e42e2883705a2 0x210c16486a901c2 0x1a9a155c4e10556 0xaac07242c58592))))))) (q (q (q (q (q (q (w 0x142a072c84b0166 0xca441f42ab8252 0x21ac372838510ce 0x2a141a883a1158e) (w 0x1e1439987131032 0x7c07987370e1a 0x2b0c5634499803a 0x126442186ed10d6)) (q (w 0x3cc39987131032 0x2a2a24cc01f003a 0x126641d849902fe 0x2b2a2c6c53709e9) (w 0x3cc39c870f0eaa 0x1c2e0bf801f003a 0x1c2c42182e9159d 0x20ec05980010932))) (q (q (w 0x76a000c0e5017a 0xeac14f81910b72 0x2a5c41b82d71086 0x20a45428a2904de) (w 0x29da24cc2c90d52 0x210a24cc49909ce 0x424c8ad715a2 0x2cc07280bd1076)) (q (w 0x19c384872a8003 0x1266197829e81cb 0x17a384c28b0765 0x1284152470b8c0e) (w 0x119e23384688e1f 0x1c2a000c0011461 0x1e9a234c34d0696 0x2874433470b9036)))) (q (q (q (w 0x2b442984a50d1e 0x1cae53b80011066 0x1cac3aac4eb14ed 0x1a9a395c0011066) (w 0x20043d547a585f2 0x212e51c84ae905b 0x20cc39587550f49 0xd7c366472b8002)) (q (w 0x218a435c53f0eab 0x18cc508472b8e56 0x28760d782c2940f 0x2b1a511c2f90d49) (w 0x71c1614a3186d2 0x28fe0e282009477 0x130a538c4a10831 0xd141504a7589be))) (q (q (w 0x27b629289ec94ef 0xd1e35e86bf068e 0x17c543c3490d81 0xd1c304860713da) (w 0x2a2e31e86869513 0x284a54cc45907b5 0x2a6e36e86e106fe 0x2a5252ec34914b9)) (q (w 0x2a7e36086bf0a52 0x2a7c52e860714f1 0x11341ed4a798de6 0xd643674aa3878a) (w 0x108420e89e88d9f 0x13d4279810f0226 0x1bf2555c20b041e 0x140c46646fd8dfe))))) (q (q (q (q (w 0x14237fc5350a72 0xd741d247198e32 0x139c4624ab182f2 0x2b0e05e82b0956b) (w 0x1c0238dc71b00cd 0x28dc3b447019016 0x2b3e1af8acb855a 0x2ad2568c6e50d79)) (q (w 0x206c3994ab58d26 0x1bbc3524ad78eca 0x1a4c4624adb8b66 0x27964f282ae95bb) (w 0x2f456fc353055d 0x2b8e34588e095c3 0x1622572c2dd0d31 0xb9414f4ae78c4e))) (q (q (w 0x2bae34788e495d3 0x161a576c53f0d91 0x1c443c54aef8c4e 0x1e2e41283a10e23) (w 0x2992578c6e70d79 0x10e42854af386b2 0x2bde17b86a495eb 0x140a57cc3510d99)) (q (w 0x186c3644afb8a3e 0x2bfe29b856695fb 0x2304580c2850cc9 0x2c0e17b82f3116a) (w 0x1a419d8ab7071d 0xea635383a900d6 0x2c1638987a70961 0x2342583c0bd0961)))) (q (q (q (w 0x2c2e4628b098d26 0x15a2586c70b0ff5 0x1ef42b44b0f82fe 0x5fc25887a70e26) (w 0x2aec3ff4b11817a 0x2aee34588d08fff 0x21c44188573141d 0xf2c1e38412941f)) (q (w 0x4c00a857a9627 0x1ebc3e3876c962b 0x2c661b486d2962f 0x207c58dc8010fa9) (w 0x1da64008768963b 0x2aa43aa4b1f903e 0x6e42c44aa986be 0x16742e288b51643))) (q (q (w 0x2c9627086a89647 0xfc42dc84e1082d 0x2ca60458085164f 0x1f54386881f0d91) (w 0x2cae18d88bc8e1b 0x1e92596cabb11c1 0x177c1904b2f89ca 0x2c2c26e8aae9663)) (q (w 0x15c2a785310dce 0x5fc4584b3380a6 0x2cde0568302966b 0x2cce4688b3315c5) (w 0xa9253ac0cf14e9 0x185c36f4b398152 0xab42c483511677 0x19923b2c7650fa2)))))) (q (q (q (q (q (w 0xe942bf83511676 0x1d443c087eb03d6 0xa140dc87650e26 0x1d4659488d48e27) (w 0x22e4460817f0e26 0xb9455988b51162 0x167446882f70f4a 0x137435386a30592)) (q (w 0x2c2c55d88e10dca 0x14c02b854f0a62 0x1b7a389cb3311ba 0x18642c3476586a2) (w 0x1a428f85609653 0x41a599cb0b00da 0x15c446a4b3b85da 0x2bf43108b3d91b2))) (q (q (w 0x2d0634788d0967f 0x1c4c5998b4391ca 0x2cce40d87ea8e27 0x2d1e3318b459032) (w 0x1b4034851f0ab9 0x1ef2389c7131616 0x1c4c5a14b498e16 0x2cc58287bc8e27)) (q (w 0x540948af4960b 0x1f163e387c495eb 0x5fc2b487ff0d31 0x2d2e55f85688fff) (w 0x1f5e3f987d70b0d 0x23825a6c4af0f5a 0x206255dcabb09ce 0x2aec2964a47948e)))) (q (q (q (w 0x19a55dc05300ae 0x275415647298e52 0xbcc5154b4f855e 0xaba515c089010e) (w 0xb34583835f162e 0xd643654b51817a 0x2d563f987f096a7 0xc6c09680990981)) (q (w 0x1a40298359117a 0x2c3434c405386a2 0xd441ac8b2a961b 0x2d5e2dc86a89657) (w 0x1c345694b598592 0x2d6446a859f0c42 0x22c25acc8d107ba 0x171408488b505ae))) (q (q (w 0x21420884170942 0x2d64164808b010e 0x230437788dd1576 0x1b9447485390de2) (w 0x1b225accb43119a 0x2cfe4668539167e 0xe9434e81091669 0x12842e288b5050a)) (q (w 0x21c0428411082e 0x1a745384b358116 0x134445881070206 0xf7425b84af0166) (w 0x13d40858b2b166a 0x206c3d587b50f02 0x207440c88011022 0x2142868b3f103e))))) (q (q (q (q (w 0x1aec55d808b010e 0x1bc446086ef11ba 0x233437288e90a72 0x1b32538cb591686) (w 0x2cae2cf8ad3163a 0x14c25f83dd0ea2 0x230429c8a711192 0x1bbc37888e911ba)) (q (w 0x233438986bb0dca 0x14e5a188d11576 0x105a3a8c5b90d45 0xa14538c8b50b8a) (w 0x20843f987f10cca 0x188459586cd07ba 0x2143a888d50b3e 0x176418c4b2b8116))) (q (q (w 0x2cac1a88359117a 0x15c35f85e50c1e 0x233429c88d100aa 0xc0445a48bd8cb2) (w 0xe7c0bf82851162 0x1e0435382c90742 0xd7c3aa88191036 0x22f41918ab71172)) (q (w 0x230240cc8cd0a72 0x237240cc8191456 0x14c55d8819155e 0x2aac2e848199686) (w 0x28ae5aa8786917b 0x1f5455b8b231171 0x20043f78b029657 0x1a8c2ce86a71656)))) (q (q (q (w 0x1afa581c8d511ba 0x2c0c2f283a98752 0x1b8435185b90c2e 0x19bc1d44b038dba) (w 0x1b8435186dd1606 0x1c4c029881911d2 0xe3a029cb431576 0x294c36443a98676)) (q (w 0x1c4e4fd87ac8cdf 0x206637386390db9 0x2b74468805315c5 0x2b4c46a405391a2) (w 0x186c59e4a53941e 0x17841904abb8c42 0x1dbe3c6876e95bb 0xaba571c0a90541))) (q (q (w 0x136c4eb4b038ed2 0x2cae2f0850a93af 0x1a9a59ac6f51565 0x200439b4b3d8dda) (w 0x2d0c28f8b0a8e6f 0x208c364405380a6 0x1f32585c7af0f8e 0xa1433647cd9002)) (q (w 0x2d6637286dc967f 0x1bea5adc385058d 0x1b8c36e8b5d86ea 0x9c01584a896bf) (w 0x11a642a846896c3 0x2d8e013814f1529 0x10e25b2c4e71319 0x20243924b67878a)))))))) (q (q (q (q (q (q (q (w 0x2da6452807a8e4b 0x2dae1c685590dc1 0x1af25b6c33b0d81 0x13742524b6f88aa) (w 0x2dce2708aae96e3 0x2dd632083870dbd 0x2dca55ec0391579 0x170457b4b778dd6)) (q (w 0x2dee1a982ac96f3 0xd141d44b7d8596 0xa7c0a780b08753 0x1bac3514b7f8546) (w 0x2e0e0b983949703 0x2e161d883ab057d 0x14f42b68465095d 0x14a4293805e8a7b))) (q (q (w 0x2e261368224970f 0x276251bca370fa9 0x152c3664b8b968e 0xe8455287a6971b) (w 0x1e9e166817f160e 0xe461c980750721 0xe4e0b781731431 0x92c0a28a0500bd)) (q (w 0x1b04552c5050a06 0x1643074b8f8a3e 0xd644914b9180b6 0x2e564ec86cb1727) (w 0x16225cbc5ad1601 0xafa3eac8010faa 0x1743064b99839e 0x203c3f6460b8c16)))) (q (q (q (w 0x2e6e34589668c1b 0x1f525cec5c50d51 0x1f5640f86210b3e 0x1f425cfc5c51649) (w 0x1eac25847d19666 0x167c4b347ab9002 0x2e8624384109667 0x6125d1cb9b12dd)) (q (w 0x2e820a0c1610282 0x153c3714ba187ba 0x2e9e31386c8974b 0x1aae2e284e10d55) (w 0xc620dfc1bf0b11 0x28e45834ba98476 0x2eb605e88f29757 0x2ebe02184ed020d))) (q (q (w 0xc625d8cb450cc9 0xf7420b4bb3832e 0x179c4b54bb5890e 0x2ee619a86be976f) (w 0x259a380c7010009 0x2ef64b88bbb8d1e 0x1fc63f887f30f85 0x1a0634084570d0d)) (q (w 0x12ba5dfc51312c9 0x1eec3904bc18a86 0x96c156472180a2 0x8fc112425b84ba) (w 0x19e39280669787 0x17a392c21b0631 0xc6a5e2c5ff0c02 0x20443ef4bc782da))))) (q (q (q (q (w 0x14225e4c7fd0fbf 0x2ccc4b445db8bb6 0x2f2e02181089667 0x12123f1c7f30fc5) (w 0xd443654bcd8866 0x2f465a286ca979f 0x2c1a5e9c043020d 0x6ac1124bd589a6)) (q (w 0xac5514bd7834e 0x2d9e2268b669547 0x6b20a0c0870281 0xac1ed40298052) (w 0x76e01c81da835b 0x7720efc03903bd 0x21c0c341dd8072 0xa560448294830f))) (q (q (w 0x76206fc03701bd 0xdc06e41d98072 0x36e01b80da81bb 0x284a06cc03701b1) (w 0x21c0c243db8076 0x8461158210830b 0x622022c0350089 0x22414c4087810e)) (q (w 0xa5e04482968313 0xa4a148c0890521 0x9c05842938112 0xa6604584948163) (w 0x2a621fbc03b07ed 0xbcc24c44958056 0x2a663788bb89427 0x1232020c01d0081)))) (q (q (q (w 0x7c050448d8106 0xfe00e803e8143 0xf921e8c02307a1 0xcc1f143e58066) (w 0x70e01881c287c7 0x68a062c02f0189 0x20414341a38042 0x27e00f809e850f)) (q (w 0x2eba50bc03b142d 0x1bcc5444baf8602 0x2a6e01d8a9a9513 0x124eac02f13a9) (w 0x1c7c02840058e0a 0x1c7638e80508e0b 0x24a028c72300a1 0x1d0c09f40938e5a))) (q (q (w 0x1c7e3a2815e827f 0x63a0afc74702bd 0x1d7411b418f8e92 0x97e3af825e846f) (w 0x8da0c7c7f3031d 0x1f1c3d742378fe6 0x1cb63e387b88e47 0x1cf209fc7c7027d)) (q (w 0x1e343bc473d8f1a 0x57e3c6815e8e87 0x1eca12fc78d04bd 0x206c38f47459036) (w 0x1d1e40887728e3f 0x24a3a4c8110f69 0x202439840939002 0x1d36404874c8e63)))))) (q (q (q (q (q (w 0x1e623adc8090eb5 0x1fe438b475d9016 0x1cbe3fc872e8e2f 0x123a5c7f90e95) (w 0x1fa438240058ff2 0x1d7e3dd879a8e0b 0x62028c77f00a1 0x1cc00c4037806e)) (q (w 0x1dce414801880e7 0x6201ac0350031 0xec00c40398072 0x1be03780188077) (w 0x62038c0710031 0x21c400c477990de 0x1e3644880188eff 0x623ccc8810031))) (q (q (w 0x225400c479b90f2 0x1ece44c80188f5f 0x623dac8750031 0x22b400c47b9913a) (w 0x1f1e45280188f77 0x623f4c8a90031 0x221400c47f390fa 0x200644480188ff3)) (q (w 0x62404c88d0031 0x3403d40199142 0x3e007807a801b 0x102008c01100f5) (w 0xb401f4041805a 0x10603e8040807f 0x11201fc07d007d 0x6c3b94045804a)))) (q (q (q (w 0x9601280348037 0x1dfa01ac82f0ef1 0xdbc548407b9062 0x1de6428878c8ee7) (w 0x1e6a3bfc8410f31 0x21543d7478d9072 0x1e6e42c87b28f33 0x1ee23d7c8350f69)) (q (w 0x21b43dd47b390ba 0x1ee643287c68f6b 0x1fca3ddc8690fd1 0x21143fc47c7907a) (w 0x1fce42488008fd3 0x623fcc84d1011 0x167c569401990c2 0x16962d28a549003))) (q (q (w 0x20262b587f10cd9 0xe7a405c4d1160d 0xb2c0dc82ad154e 0xb5c1d3481186a6) (w 0xb2c1cf481b82fe 0x139c5ab482986a6 0xa841238028905f 0x20d605488318546)) (q (w 0x4aa41cc59f1229 0x1344480483d80b6 0x4c41a484192fe 0x133c26c88f4906b) (w 0x214606a82c0909b 0x216625381510945 0x23e242ec5131309 0x17d44ca486189b2))))) (q (q (q (q (w 0xb2c47648698bd2 0xb34475486d85ae 0x1daa437c86d120e 0x67c10782b1031e) (w 0x65414f418f8362 0x16b42d88998833f 0x2106426884090e3 0x1042426c3d50821)) (q (w 0x2c5c158487587b2 0x21f60b880da90f3 0x2206039806f0ac5 0x156e2af80770ab5) (w 0x19542afc0750ac5 0xda436648858906 0x26a42f789969113 0x1d54490486990d2))) (q (q (w 0x5b4095488d9272 0x225630c85ce9123 0x22244988afd125d 0x26bc2f7899c9133) (w 0x1b344448b92913b 0xd641b489229143 0x2236450888c914b 0x15aa454c47f07ed)) (q (w 0x5c406e48ad82fe 0xec01b84c294ab 0x2b4e2d787fe9523 0x24aa5c9c1670309) (w 0x23aa5dcc92f0bde 0x23b25ecc2d505a6 0x2f665ec890705ba 0xa8225ac0bd0969)))) (q (q (q (w 0x1c6a5edc0af0686 0x256a5eec48b0912 0x105a5efc90b0b5a 0x178a5f0c47508fe) (w 0x14dc4c84217842e 0x14fc4ba4be39306 0x27825f1cbe30a72 0x2f9635e86c10692)) (q (w 0x22f211bc5f3046d 0x1a9a45ec7450fba 0xa144084be785fe 0x3400787789023) (w 0x26123bcc8cd0022 0x1a9a466c9770a6e 0x297435f4be989da 0x2f94294852713c2))) (q (q (w 0x20c03f856c97d7 0x2f9e2758be697db 0x1a9a4f4c11313d1 0x82c11b4bef85da) (w 0x8de0d0832504fe 0x26aa5f8c5b30d49 0x219643288e117d6 0x23861b6836b0e35)) (q (w 0xaba5f9c81d0d91 0xbfc3564bf586d2 0x2fe6388882497ef 0xc2a5fdc1530a59) (w 0x2ff63ba87b71556 0x2b9a5ffc7c50acd 0xa1440d4c018372 0x301606782c09807))))))) (q (q (q (q (q (q (w 0x301e0db81b313a5 0x1c6a604c0cf0981 0x1a8a605c8d3112e 0x14a44f04c0d89ba) (w 0x23044ac86bf0d82 0x2cc50c4845908a 0x1d0c4124c0f8a6a 0x304e30d89d89823)) (q (w 0x147c60ac4e70949 0x306604b8890982f 0x53c02f8a050a12 0x92c5b08b8f182e) (w 0x2d8628f86c10d7a 0x2d9a5c7cc110619 0x278435f4c1b88f6 0x1b0455286bc983b))) (q (q (w 0x142460c84a8954b 0xd2452e8a0508b6 0x17dc24586629833 0x440068038983f) (w 0x308e05e88ea9843 0x1994331827b17b9 0x3096270841884f7 0x2a1a613c4ed0ea1)) (q (w 0xd644aa4c298a4a 0x256430d895a9857 0x265c30d8994985b 0x30c63108956985f) (w 0x7c2619c4e10ea1 0x130a61ac07d0102 0x2fba61bc4e307e2 0xd4c49b4c3989ca)))) (q (q (q (w 0x27841a34c3b92c2 0x2cc5314c299852 0x1d9c40e82af0d9a 0x30f629f84b094c7) (w 0x1af43608c191549 0x212c4134c198a3e 0x139460445498a92 0x24604884b0904f)) (q (w 0x7c00e800101dd 0x30fe31389a2803f 0x1ee2047c08f0961 0x3c3c64c41801e) (w 0x31160a681089887 0xe825dfc517177d 0x31261948c4782fe 0xdac4e84c4b86b2))) (q (q (w 0x1d1c3c1436b86da 0x3ba626c30d06db 0x11242b440ef8166 0x5b42844c4f8ada) (w 0x314e2d5891298a3 0x315627a844509f1 0x315e28a810f09e9 0xa62628cc510a05)) (q (w 0xd643664c5988e6 0x25642f3895498b7 0x1d163a287bc98bb 0x2cee06784e51675) (w 0x2f725abc4ed16ad 0x11342844bdd8106 0x318628f84a498bf 0x1c72631c4db0945))))) (q (q (q (q (w 0xd646234c658e2e 0x31a60d9858898cf 0x3022635c5f90cc9 0x5fc1d24c6d89c6) (w 0xb5c6254c6f85ae 0x31c62d986a89897 0x31ce04180810cd5 0x31d60078011006d)) (q (w 0x96615782590561 0x31de2b985750f65 0x1b8a63cc16901b1 0x199263dc5570c92) (w 0xb9415f4c7d8fa2 0x32061c680da98ff 0xc621e8c44307a1 0xe0c06d4c83870a))) (q (q (w 0xb9451482bf012a 0x9641ae8066990b 0x16c4335435d855e 0x9ac5e14c87850a) (w 0x2042644c31b063e 0x8f41904c8b8652 0xf0c1fb4c8d8636 0x32460908508991f)) (q (w 0x287a649c45b0d79 0x1afc35e834b069a 0xd2c1a6805e943f 0x1c4e389858a992b) (w 0x2b415044b38966 0x223264cc2f9192f 0x1a4c42a4c9b8a7e 0x11ec28448499092)))) (q (q (q (w 0x327e2fa8018993b 0x316620a8c590831 0x61a650c4e71091 0x328e084810502c6) (w 0x9c65084a71091 0xa1441440278056 0x212618086a68057 0x9c3dc868b10a9)) (q (w 0x1e0058009000e 0x1992004c68d0f71 0x1302005c27d04b6 0x4ec1cf402789c6) (w 0x1ba454d413b874a 0x2156197831884b7 0xa9254dc68f0f75 0xcd418c4ca1868a))) (q (q (w 0x12c2653c375194b 0x1dbc1584ca98186 0x32b61df84229957 0xc6a3bdc7050ef5) (w 0x32be27a83510216 0x12a2658c5390d9a 0x18ac0334cb38a3e 0x1bd42df86ac996b)) (q (w 0x32e62dd86a8996f 0x1b2a0b1c16301bd 0xe1c1904cbb8c36 0x9cc1cb4cbd843e) (w 0x330610f8320997f 0x2ae2661c4df094d 0xcec1524cc58dde 0x1d3e3a78760998f)))))) (q (q (q (q (q (w 0x1b823b0c26f03b5 0xa52664c6e30ce6 0x154c3714ccb84ca 0x1bc43524ccd8c8a) (w 0x334629b84b0999f 0x1b32669c6e70dc1 0x150c2584cd58a86 0x28760598a1c99af)) (q (w 0x7aa66cc0d7058d 0x57a0d0c27f0342 0x36a0afc11106ae 0x2f4076427f82d2) (w 0x337629f856699b7 0xa8266fc68b0f31 0x1bc4670c6c102a2 0xd3466f87b905e6))) (q (q (w 0x339634987f299c7 0x2d4629f84cb16a1 0x1a7c673c2990821 0x2bc0a881ad0d82) (w 0x1cc17b8029054a 0x1c1a6803b004a 0xa42e2820299d3 0x338c14a8ce9053e)) (q (w 0x180c3028071004a 0x1ec4f0834d0bfa 0xa2671c0070072 0x33a615082a505ee) (w 0x338c675ccdf0f71 0x33b634687f299c7 0x1afc0038ce11529 0x338603d86f3068a)))) (q (q (q (w 0x4b2676cb8719d9 0xbcc6754cef828e 0x612670cce119e3 0x1a4c3cc4cf3829a) (w 0x5343604cf58fe6 0x33b43ca4cf7868a 0x33dc1dd82f30f72 0x1c1a2807b00b2)) (q (w 0x2acc00487f299db 0xa9c0c28101015a 0x1afc22e860f0492 0x33b460e8ce100de) (w 0xd1467883bb00f6 0x261a286c1000e 0x338c122845d0c1d 0x33841a287950d7e))) (q (q (w 0x1bc467540098012 0x8ec11140098012 0x128424e84108203 0x4aa670c1510a5a) (w 0x13745484ceb828a 0x33c6226843699db 0x1b22676c00719d9 0x2bc2524cf98a86)) (q (w 0x54c0a3831c99f7 0x1c9e0038726863b 0x17a4f0c00713c1 0x1c506405f800e) (w 0x27b600389ec941b 0x2972544c0071511 0x1c53c4a5d800e 0x2a560038a9494f3))))) (q (q (q (q (w 0x2dfa54fc007153d 0x1c5e24b7f800e 0x2e1e0038b86978b 0x2a4201dc0070075) (w 0x1c01c4a91800e 0x1ce00380728073 0x1ba01bc007006d 0x1c440406f800e)) (q (w 0x1c600380709103 0x30625f2c00717c9 0x1c6104c19800e 0xd1e00383469843) (w 0x2a92614c0071851 0x1c5f54aa5800e 0x30760038c1c97d7 0x325263ac00718e9))) (q (q (w 0x1c50f4c95800e 0x287e141871a800f 0x23ea67ec9ef12f1 0xab415781b9017a) (w 0x14c5c34cff99fa 0x5f428c85689a03 0x4400687ae8a33 0x14123d7c8b1001e)) (q (w 0x2bc09648b1993a 0x842c04c9d8152 0x2dec49a40218046 0x362011c95f1296) (w 0x340e4eb8a3d02e2 0x3c00680110f8d 0x1bb453e4d059172 0x192c1be86de9a0f)))) (q (q (q (w 0x1b82685c6e91a13 0x173a686c55906fe 0x1b02687c5eb083a 0x2a52688c9e1069a) (w 0x344e36086bd067e 0x15cc06585750071 0x34561f88a3d0b36 0x345e22e815300bd)) (q (w 0x208a68cc4dd0945 0xbe40224d1b8e5a 0x16ec52b4d1d85ee 0x3486125805e9a3f) (w 0x348e19b833900bd 0x53c6904d25853e 0xc2a690c2a3053e 0xdb61a9882906da))) (q (q (w 0x20a616187610581 0x24844a68c011289 0x34a62f385ce9a4f 0x1a92695c33b0631) (w 0x34be2e08d2d85d6 0x276a698c2df0541 0x34c61b78d310286 0x37a699c0ad0949)) (q (w 0x34d60848107012a 0x175436f82e50751 0x15c36086bd0c1e 0x14c035806900aa) (w 0x2c8a1d4c6590d4e 0x22d445c8b970fa2 0xbcc17b82e51182 0x2d0a2eac8d111aa))))))))) (q (q (q (q (q (q (q (q (w 0x16fc46e43a98752 0x17521d4c6a30752 0x1af42f2860f0ae2 0x237455d8b4111ca) (w 0x14c02a8057155e 0xea447486a70d46 0x175609485088753 0x14142bc809900f5)) (q (w 0x1bfc1e587790872 0x232425f84c10a72 0x1b402b85350a7e 0x6b2034c06b00d2) (w 0x5fc5a546ff878e 0x22e62b084c0916b 0x15e430986570d05 0x15403680a900f6))) (q (q (w 0x1294045808900d6 0x16fc1d486eb0dde 0x2c2446284a3078e 0x283a02ac05700a6) (w 0x129402a80578152 0x1560298b09118a 0x294c5cb83dd14e1 0x1bc458d8b551182)) (q (w 0x2bf4472881f1042 0x22c04280690d1e 0x179c2cf80530752 0x15446e861911a2) (w 0x23a43728aea80ab 0xea446c8b1500aa 0x1ea02ac8d111aa 0x129402a85790152)))) (q (q (q (w 0x2c2446284a3078e 0x2314252805700a6 0x14e55a80531612 0x234202ac7111805) (w 0x1e84246405380a6 0x1a6094831e80af 0xfda029c0531659 0x2545bf406b8796)) (q (w 0xa141d3406d8546 0x21621a850280f7 0x12c2044c35f13e1 0xe5a045c0bb0a96) (w 0x9f450f43a99452 0x184e0ad84b08a97 0x2a5a460c9e313e1 0x17f435e48c589ce))) (q (q (w 0x234629c87549193 0x235630d8bd1172d 0x2a4a46cc7ab103d 0x6e42c487db0ede) (w 0x1c6246ec2cb0b46 0x64401448e58bf2 0x283e2658c3c91d3 0xe9a50fc5390d91)) (q (w 0x1b42118c231046a 0x1ba43ca4235963a 0x1aae17b86aa94a7 0x2f2a538c3750dbd) (w 0x2abe17a84e9015a 0xa9255ac1c7057d 0x13a42524abb815a 0xcae3bd832a95d7))))) (q (q (q (q (w 0xa23bdc33b0d85 0x133c6684b098326 0x2cb637a8bf69647 0xa8a5a0ccab0fb5) (w 0xaa5a1c0ad05ea 0x4c414402b8652 0xb0a5bfcb7f00da 0xafa5e8c0cf05c6)) (q (w 0x14fc57e4bf7870a 0x3c450e81ee987b 0x30820f7c7370ea6 0x14c55e4a1d801e) (w 0x9fe04c827e957b 0x3c00680110fd1 0x443cd4c2180a6 0x32ae029800f001a))) (q (q (w 0x31e263bc57118ed 0x64c0804c798132 0xefe1df83d08203 0x1ffa1e8c6270d95) (w 0x215c60547ff85b6 0x301e0188c069817 0x1e9a569c4d915a5 0x16c29747a789a2)) (q (w 0x1e4327452b8a56 0x50c02f452f8c9a 0x13643ff464d80a6 0x22616680888c9f) (w 0x326a3ffc2d915a5 0x14c50e4ad38736 0x80a64dc271143b 0x10c1024d378086)))) (q (q (q (w 0x34ee0b783da9a73 0x105420b84530359 0x4400687ba9a7b 0x194269fc053001e) (w 0x191c36f4d4184e6 0x155c32286dc9a87 0x351e1c58d429a8b 0xbac190819703b5)) (q (w 0x61c0a481049a93 0x35365d780431a97 0xa626a7c1cb057d 0x2462225c4710896) (w 0x11c62c385a30b3e 0x31d6029800d18e9 0x354616683531891 0x14c3708d3b0db9))) (q (q (w 0x354e04c812a9a77 0x2bfa6aac0590a65 0x113c21c4aff8996 0x7260e482009aaf) (w 0x2f726acc2070ba1 0xda415a4d5b82f2 0x14c0fc8044856b 0x357631f86dc83f3)) (q (w 0xc7a6afc3ed097d 0x5ac2824d618242 0x5a46a94d6382e6 0x359632586e29aa7) (w 0xb1a6b3c01501b5 0x1bc46144d6981aa 0x344435e4c2980a6 0x325460e4d1180a6)))))) (q (q (q (q (q (w 0x35ae02985230a4a 0x178c2bc826b0445 0x34008877e9adb 0x193a3bfc053001e) (w 0x1b426b7c9770a6e 0x14742844d7186be 0x188411a8acc9ae7 0x35d658e8588846b)) (q (w 0x2544184d778da2 0x35e60098a2905ca 0x325c6bdc69312e1 0x240c17c839f0646) (w 0x2f1a1cfc28518de 0x25406c4bc782e6 0x354a6bfc4c11afb 0x293c2818d81828e))) (q (q (w 0x310a527c47d0a16 0x112621c0530022 0x16e4209840f09da 0x15d43c64d8380a6) (w 0x9241534d858ae6 0x54c1a74d878496 0x348a6c5c2471b13 0x27f41574d2380a6)) (q (w 0xd7c1574d8d9652 0x364625e8a549b1f 0x364e4da835f12b5 0x365622d845d0951) (w 0x18460298b870c21 0x2e1e36f8c9b058d 0x14c2a9855516d1 0x14c0088c4096d3)))) (q (q (q (w 0x365e12482a49883 0x36660298c950d7e 0x366e2ba85730f71 0x367616d84d30d31) (w 0x2b46cfc14d0949 0x148428e805e9b43 0x17f42f14da380a6 0x3c01d859a9b4b)) (q (w 0x14c50e800d0022 0x36a61f7859a9b4f 0xc7c18c816b19dd 0x1c9e029872699df) (w 0x17a4f0c05313c1 0x14c1ed405f80a6 0x116029804487b7 0x285a506c0531419))) (q (q (w 0x14c4f64a1780a6 0x2a260298a8893db 0x29e252ec05314b9 0x14c54a4a7980a6) (w 0x2a7e0298a9e952b 0x11a25b1c05316c5 0x14c5e2446980a6 0x460298010978b)) (q (w 0x3a006c0530019 0x14c5f2400f80a6 0x30660298c1897cb 0x2d821a3c053068d) (w 0x14c5524b6180a6 0x2fae0298bea954b 0x325260ec0531839 0x14c0034c9580a6))))) (q (q (q (q (w 0x96e029825a800f 0x3492689c0531a25 0x14c6904d2580a6 0x34760298d1c9a43) (w 0x2452029c0531a2d 0x264a68bc5a10b5e 0x345e68b89130b52 0xc62052c0a515d5)) (q (w 0x5ac19e8aeb8432 0xafa6d5c12d00be 0x2cdc1524dad86de 0x107438d4daf853e) (w 0xcfc19e805e9b63 0xccc198805e9b67 0xc7c0b5812c8667 0x36de34589769b6b))) (q (q (w 0x25da6dcc64b0dbd 0x36f64c08dbb8d1e 0x1af46dfc6071929 0x69c14f4dc18d82) (w 0x37161428c6e9b87 0x2b9a6e3c6f117d5 0x1b22386c6270e1a 0x16e46674d759aea)) (q (w 0x372e1c58d649b93 0x1afc35e85271929 0x139c2df8b809b9b 0x2a7c6df8dcc9b9f) (w 0xd4c29b87a69b7f 0x26344ae89491266 0x25626e8c97f1202 0x248a6e9c8fd05b6)))) (q (q (q (w 0x23b26eac2db05aa 0x37566ea88f1059e 0x171427382eb0d51 0x376619e87249baf) (w 0x1e926edc4dd097d 0x116c02f4ddd89da 0x377e5b88d19029e 0xd0e1a1834100bd)) (q (w 0x19f633e86770499 0x19f414b860b0499 0x1dc02f812d0866 0x73c161467d80f2) (w 0x1b7c31f8c749bc3 0x18b465a4de396ea 0x178c0cd8222996b 0x2b06560856a9bcb))) (q (q (w 0x1a626f3c3850dc5 0xe2c15f4a9d953a 0xa4a6f5c1d71bd3 0x1640144ded8482) (w 0x15cc01b4def8162 0xb846a74df18aea 0x37d632286e29be7 0x80c10082410529)) (q (w 0xe2c64d86e2852b 0x2a746e24c9b98ea 0x10254ec4d90b62 0xc9c5ee4df78e2a) (w 0x37ee1708de09bf3 0x44006800f0ff1 0xfd4006803a8ff3 0xb845cc4dfd87e6))))))) (q (q (q (q (q (q (w 0x35666ac83189bff 0x156406b8599098d 0x1d2e3a5871c8b33 0x1a1c33f82450521) (w 0xddc63a82c29c03 0x380e1bc8abd05be 0x381600680110f69 0x37c2703c69312e5)) (q (w 0xdbc18d4e0981aa 0x38363e2856c9c17 0x3362707c68b1339 0x35a46f84cd9871a) (w 0x19246d44d69858e 0x37c60cd8bc29b53 0x3e625480f90945 0x38461c5838d0021))) (q (q (w 0x264a6afc4db1abd 0x75c6b44e138d1e 0x2f1c11e82249ad3 0x36fa11ec16d0642) (w 0x16d468a4e158dce 0x15642ab8c749a2b 0x27a270bc9d7147a 0x356c1d249e9821e)) (q (w 0x38660568cc29ab7 0x325470dc1ab054d 0x2b425284591a02 0x34ca70ec4df1c32) (w 0x133c2574e1f89be 0x11641a14e218a6e 0x7260d381c89c47 0x38964588b670a11)))) (q (q (q (w 0x389e1a586090d7d 0x1622702c00f1c09 0x2742314c1b70c52 0x266a1b2c36506ce) (w 0x26406f4e298d16 0x348c6b04e2b82d2 0x38b634787989ac3 0x38c60088e2f9a7e)) (q (w 0x17a719c6891881 0x1a3c4db4e35867e 0x26da71cc9991c6f 0x11f436e4e3b9c52) (w 0x2d765ae85530a06 0x38f628383130d85 0x38f42148db30d85 0x258c26b88f49c7b))) (q (q (w 0x132c26888f29c7f 0x1a444b34e3f9c7e 0x35ec4cd4e418d1e 0x171433e4d7b9c82) (w 0x10a423e81950dba 0xc5c18981210a06 0x2d741ba80131162 0x38ea33ec5531c7a)) (q (w 0xbd40584b5d9c82 0x1be271ec29f054a 0x390636186bd066a 0x349233ec67d16ba) (w 0x171c0d2824d03f6 0xc5c1ec805f0aea 0x19f445883130242 0x390e29f897e8cfb))))) (q (q (q (q (w 0x142418986c31af5 0x1c344d44e459546 0x3712723c9b51342 0x23ec61e8e4997f2) (w 0x255c4bc8915133e 0x284c14b4e4b934e 0x25f2726c079049a 0x25e2727c9b50a7e)) (q (w 0x14fc4bb4e518a7e 0x260272ac68f1ca7 0x35da72bc9bb0a7e 0x6547264e598372) (w 0x396e34789969c9b 0xa7a72ec68f1339 0xbdc6e14e5f85ee 0x398e0dc870c9cc3))) (q (q (w 0x17141ec8e4d00bd 0x22c41898121062e 0x26e233ec67d1c8a 0x189c4c94e4d9c1e) (w 0x30fc4d54e65932a 0x399e1788c96987f 0x38e4714c6891c51 0x22c418986c31c73)) (q (w 0x39ae72e89ba9cd3 0x19f633e85bf1cd1 0x1af2734c5530a0d 0xe545ae86c30756) (w 0x6b402d812b1cd2 0x1dc5518013002e 0x35ea736c67d00f2 0xe547368a410de2)))) (q (q (q (w 0x102c0958e690732 0x4c0d68aa300b6 0x19f403c8077002e 0x102c1fe84be9cd3) (w 0x39be16f829e9cdb 0x29743614e718686 0x39d620584a49ce7 0x26ec4d6870d1349)) (q (w 0x39e60a1812a9cef 0x39c405781a900bd 0x22c473c84a49cf7 0x39a420580770026) (w 0xe2c007467d8cfa 0x5ac2834e69871a 0x37144764e7d82e6 0x4c09585089cff))) (q (q (w 0x6b45518e7d00b6 0x18847284e81802e 0x3a0e36686cb1c9e 0x25a4486861b11b9) (w 0x24944a7896712da 0x2c746004e8592d6 0x265449583d11d0f 0x35ea744c9131326)) (q (w 0x179c4d94e8b8ef6 0x39147404e8d935a 0xe1c1c4800e9d03 0x389473c8e749d1f) (w 0x15e403a8e810026 0x3a4e34789ba9d23 0x3a364348e8d1335 0x1a9a74acbf91895)))))) (q (q (q (q (q (w 0xddc15c8e978dee 0x3a66142895486ef 0x19f46b18e91001d 0x3a6e34e819e9d23) (w 0xf6402f81a90499 0xc4c090826504d6 0x3a046b1800f1c4a 0x19f62bc8e910cfa)) (q (w 0xd3e02d805d069d 0x1e41bb84bb0ac5 0x130c2b14e8180ea 0x25dc4f888f89d23) (w 0x25c73c4e9d9256 0x3a7e36c86bc9cf3 0x3a86349868d1331 0x33ac3614ba39746))) (q (q (w 0x1d45d185b9162a 0x3a8e55185091af6 0x6b2752c2df1061 0x20f6008800d107a) (w 0x277441e8e9f0a0d 0x1af274fcaa31cfa 0x3a7c1ca8ba30de2 0x2a8c73e8ea31af6)) (q (w 0x3a8e0dc89ea9d3f 0x3a7a753ca911101 0x39e473a4e9f9c8a 0x3a7c712816b1d53) (w 0x3ab617a82a09d57 0x44717c00d1c5d 0x26b431389a49d5f 0x3a5674a8c5a9d63)))) (q (q (q (w 0x25544ce891311f2 0x1292759c68f1282 0x2a40384eb59cf2 0x3ae62df8e389d6f) (w 0x1534008800d1521 0x347198d3e9d77 0x141e75a85069c67 0x3ad65b383c500e5)) (q (w 0x38e41e38ced1101 0x27747184ebd870a 0xf1c03849dd870e 0x3af44ee83971d7f) (w 0x140c18986c31ac6 0x19f471281291d6a 0x38c24eece9f1d56 0xf1c4404e318a9a))) (q (q (w 0x27741b883751c62 0xc4c3618eb50a06 0x358c7558e250252 0x1e41c749dd8cfa) (w 0x40c15c81089c63 0x7e00f88329d3f 0x2522755c06d0585 0xd0c1524ebd861a)) (q (w 0x249c67e890e9d83 0x250c310894699fb 0x250c69389089d87 0x12fc2728c789a4f) (w 0x1a444b94ec5898e 0x3b261a18b389d8f 0x3b2e006847b0ba9 0x3b364fa8eb50a05))))) (q (q (q (q (w 0x35b2767cb1d07a1 0x1422768c273042e 0x35b241ecaa3107a 0x140c24186ff00ba) (w 0x2a8c73e8ed1107a 0x1c42058a1a9cfb 0x19f44ee8e7d078e 0x3b5675485049da7)) (q (w 0x27746b189df1d5d 0x2202757ced30cfa 0x3abc20583d51d76 0x19f44ee8e7d1ac6) (w 0x3aa44584eaf9da6 0x358c76a8eaf001a 0x3aa676989dd1cfa 0x3b541d586d90729))) (q (q (w 0x3b4c75486c30d7a 0x39f64ee8e7d1ac6 0x3aa62f183170a11 0x19562df85b90ca9) (w 0x34fa722ce451cf9 0x1cc18986c30d1e 0x27d428280710f32 0x39f44ee867d010a)) (q (w 0x348c18f4eaf9ac6 0x3aa4094842f1da7 0x19f4139826b1d7e 0x1e624eece7d13ba) (w 0x19f41ea8a9b9536 0x39f475789dd1d96 0x17a33ece451ac6 0xcf419f831318be)))) (q (q (q (w 0xcfe73e867d0d86 0x4aa33ecd230549 0x1bfa4eec14702d6 0x317e19f86ff88b2) (w 0x2c542dc85b50df5 0x2d9c285812b0dba 0x1e403a827306fa 0xcfc62f851f0a42)) (q (w 0x5ac5b3850a9c8b 0x27742854e7d80ee 0x39f45b3800d1d53 0x66406d8a289d5f) (w 0x61c74f857b162a 0x2c540954e9f871e 0x1bb436e847d0a16 0x3abc71c85b91d3e))) (q (q (w 0x10341fe84bf1c8a 0x147c24d84a10a42 0x391662f8e7d067e 0x391400a83c51d51) (w 0x204448e4e45867e 0x24d44af89a51366 0x1da474e4e9f9296 0x3a7c35a88130d1e)) (q (w 0x37c12681030646 0x16e42bd8b15032a 0x3a34164840d0b8a 0xdf4342818707aa) (w 0xd4413582650716 0x3c7164e9d8d4e 0x3abe0068d3f1c5b 0x38e474e8ebf8022)))))))) (q (q (q (q (q (q (q (w 0x1b6c2a785530812 0x143472281730db2 0x368c24d84a10a42 0x391619f8c5f0a3e) (w 0x3aa274ec0790731 0x147c71c4ea9802a 0x3b6619f8c5f1daf 0xe4476dc6f7156d)) (q (w 0x3b7e1a182a09dbb 0x3b642df8edd05e6 0x147c24d84a108b2 0x317e722833f18be) (w 0x4463a8a2d0359 0x5cc27d854d1da2 0xcfc22c83fd1cda 0x3aa424a4e4598be))) (q (q (w 0x15e47174ea99546 0x38ba770cbcd1dbb 0xe2c77086451cd2 0x13fc04d4ee3871a) (w 0x3b4403880dd1dcb 0x61c1c781091dcf 0x3ba441a806e9dd3 0x14842bc86dd0d3a)) (q (w 0x5ac2ee850a9dd3 0x17147748273071e 0x3b8e28f8ee31dae 0xdf477086451d5d) (w 0x39141fe8ee306fe 0x1284204840d0816 0x317c75483d50a3e 0x26c0374eaf867e)))) (q (q (q (w 0xe62770c16f02d6 0x147c75c43999dce 0x3b862bc8ee09d73 0x3b4403883771dc9) (w 0xddc701839486ef 0xb0a1bbcbcd0af2 0xba43b0850b1aa6 0x19541ca85790866)) (q (w 0x17142dc837704e6 0x34d21bbcee11c72 0xe6417f8be7075e 0x3b5c77083910af2) (w 0xf547578eb906ee 0x3aa429084a10a3e 0xff4205840d0812 0xdde7228c5f067e))) (q (q (w 0x147c0b985531c5d 0x178c0808ec88733 0x158c1ca88810906 0x15e472284590732) (w 0x13ec76881730dfe 0xf1c62f833f06ee 0xdde17182a28203 0x1b721ccc2db1539)) (q (w 0xb8415146ff84e6 0x317e03b8e9c953b 0x34d60a881530549 0x31d2717caa71b89) (w 0x19145e64e4582de 0x5cc73e4bcd8aa6 0x2e8a74ec3971cfb 0x9941264ea99dae))))) (q (q (q (q (w 0x6a42bd4eaf84d6 0x12846d185b90cfa 0x116476c8101035a 0x2f3476e4eb9867e) (w 0x1ca764c3870712 0x9cc32a84830556 0x13fc76942ab8bc6 0x86c76485790556)) (q (w 0x6b428f8da30812 0x116476c810107fa 0x4061e38eb9067e 0x26a2155c2f30541) (w 0x267a19fc9a10c4e 0xcfe19f86210c36 0x38e227fc35312a9 0x1dc5b346558dce))) (q (q (w 0x125275cc5031daa 0xd644ac4ec98a3e 0x30ac4a04ed1928a 0x140c75c8aa29857) (w 0x20d40b181049da7 0xda449a41638212 0x5b473c4ed79296 0x3b767128c611db3)) (q (w 0x2c52770cbf918cd 0x142402d88910b6a 0x102c76e81ad1546 0x3b7671c8ec91da6) (w 0x31d2771c3691249 0xb0415f803703a2 0x9a46a982c69dcb 0x2a8c41e85e30a12)))) (q (q (q (w 0x3ba62bc806e9dcf 0x3bae2828ed5012e 0x3bb62818ed90a11 0x130c06a8579006d) (w 0x3bc60928ee89ddf 0x3bce26180951521 0xee41da82f119e5 0x26403c8e909deb)) (q (w 0x14246288de51122 0x2a8c02d805d0a06 0x24826f2cec9035a 0x3252748c93906be) (w 0x19cc6f28ef787b2 0x3b2457888c90d86 0x3b741fe840b1c72 0x389476c84a48ce7))) (q (q (w 0x1a3c4954af19d72 0x3ae60d5829e9bcb 0x129276ec12500dd 0x191c10b4eeb9dd6) (w 0x178c03c82229df3 0x4c26188850ac6 0x14246288d531122 0x6b4551805b00ba)) (q (w 0x22244964223892a 0x22244a348859286 0x221644286211262 0x3bee4a089d91255) (w 0x24ac77ec68b1265 0x2e8c2058af09dff 0x20c2780ce391d92 0x15c47804f038606)))))) (q (q (q (q (q (w 0x3c1e1a9894e9e0b 0x1e9a5cdcea11735 0x24cc4ae890106a6 0x40c5cd894912fe) (w 0x1b0c5228323030e 0x153c41e86471dce 0x354c29a82230aa6 0x16c28185091dda)) (q (w 0x88e76481ad1546 0x1b0a3d3c095006d 0x10341fe82231dee 0x19cc0808f050816) (w 0x88e7808e391d92 0x10bc339cc950d85 0x88c628807716ce 0x244a111ce391d92))) (q (q (w 0x3c1c492483d9d32 0x68e3a581a29737 0x33f23a5c51712c5 0x24f4493895106a6) (w 0x25f403d895099fb 0x2c1c47d4e99921e 0xb8414f4ea192f2 0x30c6618895a9dcf)) (q (w 0xd64780c53f1279 0x3c1e57e89469e0b 0x26e2784c8850d91 0xd7c49c4e439c86) (w 0x250c1ac89569e17 0x252c28b893a9e1b 0x30ee61d894c9e1f 0x2512788c099006d)))) (q (q (q (w 0x199244cc8991e0e 0x189c7864f078bd2 0x23f2789c6cd1da2 0x26b44ac89171896) (w 0x30c43644f15928a 0x6e45be4f1798b6 0xa7c17c80b096fb 0x1d2c4c04f19854a)) (q (w 0x3c6e349893a8e97 0xd4c4964f1d9282 0x322c6824f1f92ae 0x1fa43cd8019150a) (w 0x1e9c3c6807100de 0x12945e685790152 0x10241fe840b15e2 0x1a3c4a044098b8a))) (q (q (w 0xa8c0ca88308f1b 0x24aa5e6c2e50f37 0x3c8648989551916 0x384c791ce5b0d1e) (w 0x1e3420484a1179a 0x2a43dd44098b8a 0x3c9657884a50af2 0xb2c3b48785073d)) (q (w 0x24d45be839f86a6 0x257c79284a1179a 0x266c4d289b3123a 0x102c2e284091296) (w 0x4041118d7b0b7e 0x3c961798b3c8813 0x1026111840b0812 0x1b945b084950d79))))) (q (q (q (q (w 0x16e42044f278446 0x24da204c2231e4e 0x26d448f89611916 0x39e2793c94d134e) (w 0x38945b38f2980ee 0x204449b4f2b9dda 0x269c4da891f12c2 0xda47444f2d929a)) (q (w 0x75c15f4f2f9256 0x3c9e79389ba83af 0x3bca798c5791101 0x10247758f310af2) (w 0x102c25280a907fa 0x14d473643fd9af6 0x3944791878c9dd7 0x1bdc6ee8eb29e47))) (q (q (w 0x3c8e7938f231d67 0x24d4798c62111b9 0x266c4d9891d12be 0x3bac7914f33934a) (w 0x2adc7938f331d66 0x88c2e2840b0dee 0xff479544098812 0xff66bd840b094a)) (q (w 0x368c15381a91535 0xd0c41a83fd0942 0xf6411185c505e6 0x1292153c4091af6) (w 0x1e42af43fd9dda 0x88c2df82a68813 0x2672153c2230b72 0x30ac744455f9c0e)))) (q (q (q (w 0x1714776879a9d67 0x325422686bd0d3a 0xa9c76482230d86 0xa9e24a8e8b0447) (w 0x3a2e4aa85ef12b1 0x2a6a764c32f1ccd 0xf64691805f15d6 0x3a22575c0a9015e)) (q (w 0x3a26495895506be 0x88c3bd810115d5 0x2bae20582a7094a 0x2ea66918ba90cf9) (w 0x2bac22c84a11b46 0x4061118101054e 0x245a111c2210641 0x1ee4d4895900f6))) (q (q (w 0xa9e4ab835f1259 0x392a575cd931261 0x364e4d389a1054e 0x2ec657e861b1761) (w 0x2562725c33d0d85 0x17a775c92f06be 0x140c282844d0242 0x3c9e19f86c89e47)) (q (w 0x2b720e2c1c504e9 0x18cc36f4add8a02 0x1bac5ba4f358dd6 0x25643aa892e9e6f) (w 0x11d424186849e73 0xb3c169890a8d0b 0x1d5449542d39392 0xd7c4ae49c992aa))))))) (q (q (q (q (q (q (w 0x2bf45754f3b9266 0x1b22575c6cd1e72 0x13fc4a04f139e26 0x249456188f289ff) (w 0x1b243138f389587 0xc6413083b49e73 0x3cf6241865284c3 0x34ca79fc2f3053d)) (q (w 0x1646744f4189d6 0x3d0e0958e7919d6 0x280a080c3c70201 0x1a741d94a03867a) (w 0x1bc41a34f458772 0x3d1e3498996868f 0x396c4d94f4992da 0x24c40dc8e469e97))) (q (q (w 0x2df27a6c9191342 0x24dc4a68ea313fa 0x269c48f89af12c2 0x3d462f789549e9f) (w 0x3d4e48681b91249 0x249a7aacd231e31 0x3d5e48789791642 0x26727acc8a51875)) (q (w 0x147c5d14eb39d66 0x44093850a9eb7 0x3d7e729899c9ebb 0x26aa7b0c2f31061) (w 0x8927b1c9a315de 0x3d9618d831f04d6 0x368a6aac05d1aa9 0x346204f67991a)))) (q (q (q (w 0x54c22785329883 0x323418d850b1b46 0x17a7b4c12913ea 0x14142818121085a) (w 0x3db66d184a89ed7 0xc8413a8127001d 0xe0c1c0800e9edf 0x3dce19e89ec9ee3)) (q (w 0xaca7bac5531ab9 0x368c2824f778372 0x3cee79d89b89ef3 0xc627bdc7df0b9d) (w 0x3db27bec331047e 0x100c2604f6d815e 0x273c4204403898e 0xda7bfc4c909aa))) (q (q (w 0x13a44e74f818192 0x2d4c29f89509f07 0x1f8c4104f859e26 0x251c4ec89309f0f) (w 0x3e2605484a893b3 0x3e2e16c82db11d5 0x2b9e4d08ae71351 0x3e3606a83e90075)) (q (w 0x250447c8ee116a5 0x1b0c3bd8f830646 0x255433b82d90202 0x147c6df8e651226) (w 0x38a45d1868b1512 0x2c2611d8b089f1f 0x3e4601980310b15 0x16227c9c21b00bd))))) (q (q (q (q (w 0x3b927cac1b70c62 0xfb41f48e0310a2 0x2cc076485185be 0x14fc63689509dcb) (w 0x31b629a892311e2 0xc6c18c81211f25 0x1e7e3cf848c9f27 0x38d67c98dd91c69)) (q (w 0x117a7cbc49308bd 0x17f421784930a46 0x3e6e23285869f33 0xe92621c00d1885) (w 0x117a7cec07f0102 0x10bc24983d90a3a 0x348c7c944938bfe 0x3db40578e748bff))) (q (q (w 0x147c3394e759b46 0x2e8c2498e391f27 0x17f471c44939f1e 0x15aa249cf8f0926) (w 0x3e3e4e8848d02f2 0x18be31783e10b0d 0xc842a8821f0019 0x3e7e0948f691502)) (q (w 0x4047cc8f931745 0x1e847c74f939c72 0x2e8c28f877a8f43 0x318c7214f8f9c72) (w 0x319a7cccba30a3e 0xc8c274890105ae 0x29e436184a312ba 0x20943888ba30a3e)))) (q (q (q (w 0x3e3c4a48f990d92 0x38e47c989ab0c4e 0x124c48d89a30202 0x3e3e64a86c08927) (w 0x38e4304860713da 0x17a249c4930cee 0x1cc21c4d619ac2 0x3e6619b8eb89f27)) (q (w 0x23e27d0c1cb1439 0x170c2494fa39c3e 0x3e9600980b08927 0x3e9e5e28637042d) (w 0x2d8c0a28e250951 0x2a7c46486bd152a 0x85418c48c98a3e 0x3eae135831a9f53))) (q (q (w 0x19de36086770d85 0x4027d6c3dd0b15 0x13a46994faf9b0e 0x124e2498e4c9f63) (w 0x52e0a4814b0541 0x38647d88e231ccd 0x3ece7cc8da29c47 0x2b47c18faf1b45)) (q (w 0x361c6d14faf9f62 0x35ae6b58d109f6b 0x30142a685511579 0x27b2604cc0917a2) (w 0x3ede17783451d72 0x176e09085db1ac1 0x34a26b0c3cf0b01 0x14fc6b84fb98fbe)))))) (q (q (q (q (q (w 0x3ef63ef8a149f77 0x1a27dfc12900e5 0x2646754fc18436 0x1b027e1c5050806) (w 0x3f164f085250e4e 0x1d8a3c5c78b07a1 0x1da4044475f8ebe 0x181473a4763903e)) (q (w 0x1be41a286c313c2 0x12a27e3c51f1a22 0x116c2288fc99dda 0x1b0435e833b192a) (w 0x34ac7694fcb8a3e 0xd442818c63141a 0xf4429a8e431da7 0x3f364d5851f174e))) (q (q (w 0xa1c211c75f0845 0x118c1e082510456 0x285460f86650cc6 0x1f7c5aa8f631a52) (w 0x207c40e88211636 0xd143618b911f9a 0x179c7e586f90736 0x26c43108fc71356)) (q (w 0x1674277868b1346 0x147c24985c703c2 0x394a3afce391746 0x2e9c1e885351da6) (w 0x70a769c9950a3e 0x63411582870e9e 0x174433282d504a2 0x1f7c5aa89eb0d32)))) (q (q (q (w 0x20744108b1b1542 0x17945c88ed3103e 0x26541cd83450d86 0x23e44308fc70df2) (w 0x26643108fb11f96 0x147c3af89971326 0x171c0f0859d1746 0x9467268e390926)) (q (w 0x18942c482530cc9 0xda129c9fb16aa 0x153c36e44938196 0x1d7e02c8f6c8e9f) (w 0x2cae0948b2b00d1 0x336a769c57900e1 0x2df44954f6382fe 0x9427b6c91312aa))) (q (q (w 0x5bc20146558caa 0xe2c36f4fc78a9e 0x33243208e449f9b 0x1d3e3a784031eea) (w 0x195471c88c91745 0x24ac7b188f88cab 0x3d9a664c95512ee 0x153c3a74e4589fa)) (q (w 0x3c00887988e9f 0xe146f18b869ec7 0x378e5be8932970f 0x3d9e2828e790951) (w 0x1ba7e7c44f0a15 0x268a7e8c3891ed2 0x3b547b34de39bc6 0x3f4e14683b29dab))))) (q (q (q (q (w 0x3b7a7eac6510dc5 0x327c3cc4edf85de 0x255264fc00d001e 0x31d27ebc9410652) (w 0x3f1c20183db149e 0xf7c4ea4a4f84e6 0x293e52786e09fb3 0x3f6e03b80750ca1)) (q (w 0x3bc21a7c34f0871 0x147c2828ed5010a 0x3f760d58ee69de3 0x100a7efc9ed0d76) (w 0x31d27f0c577006e 0x34e2018fe101a6 0x3bc671c8ef11745 0x34a27f0c14500bd))) (q (q (w 0x4ac2854fe38c32 0x10c603b80150862 0x2e927f2c38d0dc5 0x1dc7184ba59f8e) (w 0x3f1e5c886c29c63 0x3f9458a8ceb0256 0x354c7e18fc69fcf 0x2e962828403174a)) (q (w 0x3f0e4b38fe312d1 0x25f27f4c6e90db9 0x25f469489790c32 0xd4c4f24feb92ee) (w 0x25dc4958699017a 0x3f944308dd512aa 0x250447c8fe9174a 0x1a2c28f8ed51f62)))) (q (q (q (w 0x38e4128859d1746 0x2e8a4f2c6551de2 0x3b567ed8ea91daa 0x279632a8ef113ca) (w 0x3f963748c191745 0x23f27f4c51f1ecd 0x2df448b4fed82fe 0x3fbe4cf8959125e)) (q (w 0x256c4988b7d1231 0x24e27f9c9a11fe3 0x3fd64a389091602 0x250c4a389450c32) (w 0x1dc63b8830c9fef 0x1b8a3eec7dd0fd5 0xe745a74ff986a2 0x24cc59483df061a))) (q (q (w 0x12245d28fe712fe 0x1d0c3f686630cca 0x1f943ef87691636 0x42c20d88950fc2) (w 0x218c75485050a06 0x268c30c88df1146 0x3fe44cc89ab0bce 0x26c4778895d1c72)) (q (w 0x19544f289490b3a 0x3f9471c474384a2 0x14123a1c2510e86 0x3d6c3f2c0851dba) (w 0x191c3228c410af2 0x38e44f2874304a2 0x94476a874284a3 0x183435a42518caa)))))))))) (q (q (q (q (q (q (w 0x142a306c3291602 0x2a9232ac5031b02 0x1a3c4d247438a3e 0x942552c99313cb) (w 0x39944ce4b4f8b7e 0x3606771893a974b 0x2dfa732c01501b1 0x15dc3d34ea9904e)) (q (w 0xb942bc8bcd1052 0xbe427581629dab 0x2a9c5be4163815a 0x3b8e0068f629dbb) (w 0x3bc612082430549 0x3d841c882750312 0x7743d385dd0bc2 0x3b542bc865501a6))) (q (q (w 0x12fc1f483ed0806 0x20c2069c25109c2 0xd3c74d41dd8f4e 0x1bb434e81dd0af2) (w 0x19541f683e91a76 0x9442708403097e 0x3aa21a7c2510b8a 0x37404d45dd85ca)) (q (w 0xd4476789ea9d53 0x3d6e5148a85035e 0x24644988e8713b1 0x171476a49d99352) (w 0x3d8e0ed8c7e9d0f 0x376a1bcc07506f2 0x20a41bc80db10a2 0x20d428e86f71cf6)))) (q (q (q (w 0x3e0c25184a7156e 0x182c08084e71bae 0x2a121bcc2e51d0e 0x10c41e68e110caa) (w 0xe3405680da9c23 0x6545148c7f0546 0x1d7c708857b0332 0x3a1c3058b150202)) (q (w 0x35ec5a78379069e 0x2a6a1bcc25105ca 0x129c05485790aee 0x2a6a7f2c25109ce) (w 0x92c1248b390af2 0x4041ec83d50c2a 0x3d327f2cb4f1fca 0x18644d74fe79c9e))) (q (q (w 0x31f42c34ff9867e 0x3d1413b8fe71ff2 0xf24285814113ba 0xa6420883dd07d2) (w 0xd0c0cf8a9b0862 0xde42ce86a70dee 0x3e0c022875f1d1a 0x129c05484a30a3a)) (q (w 0x139c7f2860b0202 0x27766bd8251169e 0x39ac759868f1e65 0x3ace77d899c98fb) (w 0x3f9463e82f313b9 0x9445a783790b3a 0x1cc67349dd9af6 0x3c844a04c7d8076))))) (q (q (q (q (w 0x15dc63e4efb8d1e 0x129c022851d0152 0x15e42738f830946 0x92459c8a9a9e43) (w 0xf641ea86150496 0x3c862bc8f210202 0x2d547fb8efb1fe1 0x1ad440988150ed2)) (q (w 0x1042409ce8d1d3e 0x10c440ac29900d6 0x1b747188d408863 0x31f474d8e9f8dc2) (w 0x3c9440983230862 0x114286851d0152 0x1d7c7c184a3094e 0xd3c790860b0202))) (q (q (w 0x2d3c2ce84e713ba 0x17141bc8d7b04a2 0x117430a434f84a2 0x265c310899c86f3) (w 0x26cc31089ba8863 0x277600687989027 0x37021a7c34f1549 0x2d3e3778e2713da)) (q (w 0x30c4452853f1cb1 0x25844a889231216 0x6e41658aa8914b 0x2aa64ce8e531256) (w 0x1a4c4b98f311249 0x1a4c4894e599552 0x229472c8e9b921a 0x3cc449c48a58b3a)))) (q (q (q (w 0x25344a089091242 0x3d2476a88a5914a 0xd3c5a780d31852 0x9244f640d384a2) (w 0x39663ca845d1a42 0x3c8617283470de2 0x3cc60598a0f12f9 0x3cc47f2c4e1097d)) (q (w 0x2bbc0d783dd1452 0x207c4168b1b15ce 0x256c4d4833f16a6 0x16744a389b512da) (w 0xd3c79080d3169e 0x1a4c4a74ae784a2 0x23f27f3c9551e63 0x2c046e28ff78bce))) (q (q (w 0x20844128b550e22 0x23527fdc35916a6 0x3fec70348d58bce 0x23e47248b529ff7) (w 0x3a6c7fd899d1856 0x179c5d84e9b9fce 0x24e429f8ffb850a 0x25344a08909128a)) (q (w 0x3a6e74d8ffd927a 0x3d6c40f80b30f55 0x25646368f850996 0xaa44b08951129e) (w 0x25ac507897a8f57 0x3f0c5078fea98db 0x1aec64a845f0836 0x40420880f70542)))))) (q (q (q (q (w 0x2c0433585e5090e 0x3de059859d050a 0x3dc4868a0f121d 0x6bc51480b318da) (w 0x2d542c3858907ba 0x20844168b1b0fbe 0x16745a9881f103a 0x2d3c6ee84ed05ca)) (q (w 0x3a6c07087ab0abe 0x3fe4790859d1ffa 0xf340ee40f7969e 0x17742018655032a) (w 0x2b9a2eec25105ca 0x9441a785dd01ee 0xcfc4ec40f781a6 0xa7a3d5c9b50bbb))) (q (q (w 0xbcc72c49d98492 0x14121a3c3470de2 0x10e402d85231aa6 0x195425f83c908f2) (w 0xd1c452840309c2 0x167406980f70f56 0x34e128834f169e 0x94207bc69312d9)) (q (w 0x1e52069c0d30b8a 0x264a201c6f11f6e 0x22964b487ab8d26 0x13b45f740d381a6) (w 0x2fbe06a882895cf 0x27b464a82490d7d 0xb945bf4c6d8a46 0x31b46ee83471d3e)))) (q (q (q (w 0x1b846a0847d0a06 0x1b945a78d6b16b2 0x39661a7825101a6 0x39642018ee71d3d) (w 0x140c2918c6d192a 0x2d3c6b58d4108fa 0x94437286e116b2 0x3caa069c0d3069e)) (q (w 0x128c0a1810113c2 0x147c34d84a50a0a 0x9441a780d316c2 0x946349892a81a7) (w 0xd3e48f8bf5120d 0x2c92201c3010d51 0x50c0584e5985ca 0x31e42604e9b812e))) (q (w 0xb345704f2189c2 0x3e1617286a495c3 0x31247dbcaa715c1 0x258c4a7892511e6) (w 0x24944a788f3059a 0xfc39736 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1677910021),(2,14647012050793696116740),(3,140754468831429),(4,1139517371305967762),(5,7464694291124311021026320511852591),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,106663500726277),(15,1261091464453488645),(16,1603340847951945733),(17,767598993767958985974502326310),(18,106663500726409),(19,122060220342422),(20,94569275629730),(21,96718677764131257345040425),(26,106663500726289),(27,106663500767378),(28,106663836401810),(29,109414427410578),(31,17716936713),(32,17717067785),(34,11275534473),(40,15089778950057228369924),(41,130306960498860),(42,15975389310328519335961),(43,1765472632016846924),(47,13691617436),(51,14351918195407746891782),(52,986391685037899923),(53,126458200178887),(54,954864287079399575),(55,106663500832914),(56,106664373272722),(57,113812473921682),(61,6490965355116636272038198720790560),(66,1058467972988494019),(67,105563922088088),(68,11437553330685716389913),(69,12618144951954359705625),(71,12617996333166656397331),(72,12617996333166656446483),(73,1896029738250698771),(79,1243039678521843730),(80,1243039678521868309),(82,120960574496915),(88,954848893111279762),(98,10256632915856673923090),(105,1049465171914481850),(108,819742003801809042),(109,963857191877664914),(110,963870386419859607),(111,963870386419851410),(114,15089787958356128956422),(119,84630378686081857726087176),(123,131955623329893),(124,990909029164458135),(128,129758010237125),(157,11806208975238511067165),(159,129660688624812113319378964),(160,10805797016),(165,12349350045),(175,1072084487135500449676905406486),(177,75263528436841001277137032),(194,88521290514584),(195,105563922088092),(196,1080969475564863656),(199,264949695960984680731255267350),(207,12617973923),(208,732891939054790170753278222374),(209,188180185631299740482142339076),(214,116561924366530),(223,13208364209916567019555),(225,10846928735012546469922),(226,71938096822548198619160739),(228,8560329682881567023240),(235,1040435979876753583),(236,819750800968704162),(237,1035923583082487970),(238,873799494055248023),(239,1035927981531652258),(247,573066081850701901132260924682485511692296),(252,101716705083529),(264,1342104578082299938),(267,8781713157803979694253),(273,1058450378587398298),(280,11806407135271382786080),(282,38387564200851427920691238),(283,128452316392185424108691497),(286,70730388551099426396192927),(296,12214509622),(297,15680241428791619805231),(300,1396146674501804054),(301,1148557008100188353),(303,130870278536229392593797158),(304,77378373754336014912389295),(317,4103490942438558622012673108465986585506136068),(319,117658147291287),(323,11215908654132681343016),(328,864788446912544936),(329,1080961229026328744),(330,594281343638898662748470952072),(331,1080969475564880040),(332,131955422773452),(339,8486367065098930667583),(341,136902151209108),(346,11437553315291882373142),(354,140754200231993),(361,864791195288543289),(398,995399983804268701),(405,307032101584110996091390001156),(409,112163139592379),(415,1080992568865448047),(417,13691789501),(419,139104932815041),(423,767599597861852779397077336086),(430,7890624882221308542132586534797318),(434,118477608298068373619736582),(437,118479416146543790858043398),(438,19647258443769187041361961),(443,100616321048724),(444,1135039063399309484),(456,1144019871287689398),(457,1121514519010992287),(460,4464621008333893345305),(463,51678850119890345214028824538713088041),(468,628948802673654197816829132950),(479,178126521458757),(488,1720444883825385534),(493,131404995747998),(497,1468220762757849154),(498,1468229558850871362),(507,1035945575865442498),(510,8117553799512148492474),(513,1121523865060974745),(516,139652943757487),(529,11252919251815344201794),(536,1144046254197366884),(549,16107839691),(563,210015244394575),(564,1139543212782231652),(568,108207716049329909171789894),(582,1513271052884099148),(585,968380583385440407),(586,121510263562434),(588,106115422945444),(601,31435871735624143372337174),(602,103366625961301252495564825),(618,136353804877913),(639,864793389747920951),(643,549711876443434445575661502622),(652,12986931214640713572381),(661,138553297944788),(663,1144046262788374758),(670,12988048107348435787808),(676,4685936913868196012102),(677,18776927656597554358921924727409786884),(685,139652943790294),(687,17047388286),(710,1558296054712688666),(716,77077839584549566758051999),(722,38387859393793702656196664),(746,990912328102273171),(749,586854611130726402679532519581),(750,39881586526903370515251939569612685415),(767,1058466322647072955),(773,138554573168874),(774,2535581008154782303482700324364329),(776,72544293987532511945261228),(777,12617996333166656741407),(788,13208350699117684842537),(791,13208440771110232580175),(806,112161730027669),(807,4464580491882179076121),(810,999919527357005975),(823,207266465562718),(825,139104060408012),(827,1139543212514050236),(830,112162736734356),(832,9445818464106941358256),(834,9445818463006825767088),(853,140754200223913),(871,14093884489946221781051),(894,14351864145614343290884),(895,1153061707239121071),(896,14499438098204019703812),(897,14499483139698522718212),(898,14794631044877875544068),(899,9371950397727291424935),(900,58337681405931764070031520),(901,3383639),(902,4685954937063872380966),(903,995412628859224228),(904,3547457),(905,1544791853705510950),(907,3252489),(908,14315015698961427202052),(909,1582216129875072045039775274549252),(910,14610163604140780027908),(911,124825059142337090847719446),(912,14942204997467551956996),(913,3514711),(914,1058450378654703789),(915,1139541013624758459),(916,14610172612439680614406),(917,8053252101),(918,3514715),(919,3252501),(920,3186967),(923,3449113),(925,3514649),(926,3547417),(929,1153060607727722709),(930,2892123),(931,3416379),(932,3416411),(933,1135024768069378134),(934,3186983),(935,9445881516151059210455),(936,140754200355032),(937,3449129),(938,1720444882952658999),(940,3547433),(941,3186987),(942,3219787),(943,120410819035293),(944,1035932928931324066),(945,14130777965447310925849),(946,140754603065407),(948,3449143),(951,3547447),(952,1860020734991491098),(953,1139516821147672730),(956,981897980142665818),(957,139104060407995),(959,927843789497942074),(965,314469112544483328403635109920),(966,12483272762),(970,140754468700353),(971,2711877),(972,106663500726372),(973,12349407380),(975,1747458233507364940),(976,533621239635708683153523776458716673605638),(978,140754200232089),(979,106663500767381),(981,15435874389),(983,927837191354384408),(985,1053948976305422442),(986,1144020968852832382),(988,1116999371088609400),(989,1135013769598091388),(994,3514721),(995,873798394140835894),(997,3416421),(998,3449189),(1000,3023207),(1002,14130777979743512600614),(1003,1914090321752154182),(1006,3023211),(1007,3416427),(1009,3481963),(1010,8670969634721742733471),(1012,873803891698974784),(1016,3023201),(1017,954869784503271508),(1020,963883581633183830),(1023,36573732709034368734404633),(1024,13208440776058035019846),(1028,279807093712971693394382684192),(1029,1540282755446136857),(1031,3416445),(1032,34155954726159423440871465),(1033,9372081028500267327591),(1034,594280740061567696555298291848),(1036,1148557009375518942),(1037,11806208974138462511129),(1043,1121518367435841689),(1044,8486331036854419472534),(1045,986392784549527699),(1046,3449175),(1047,136904701550776),(1048,101166345371796),(1050,117110337765523),(1052,8486258940773246214184),(1054,864783495015989297),(1056,136353804386393),(1058,77380587467209850577829952),(1060,1153058408301404313),(1061,1724930340235698246),(1062,7969952820925654655112),(1064,968383334245130398),(1066,106115624296618),(1068,118761551593629),(1070,119855156854877),(1072,83571004702809),(1074,77380587624847382743548010),(1076,131957099831405),(1077,1720444882482896951),(1078,819738699427684393),(1079,819747501359243321),(1080,136347026006057),(1082,7969952820926124441736),(1084,1544765462204956694),(1086,1004420374849577106),(1088,9371950409822120460434),(1090,945858734049547451274579796062),(1092,1720444882952609847),(1094,14094177265709348806750),(1096,1004404981955256466),(1098,13355951675504417628234),(1100,115461271264297046370148446),(1102,1144042956669296749),(1104,14094177263506634293307),(1106,15436775526),(1108,1035950524204638402),(1110,12986931216839401283609),(1112,120960977592474),(1114,14130629349409930354713),(1116,76774833298840820796080278),(1118,562164749229097569010686127702842412154884),(1120,15237402452140289875993),(1122,16711852201),(1124,1153060609002791125),(1126,119861129543775),(1128,1720444882751332407),(1130,38387564218865824484016169),(1132,1724930340235698198),(1134,38387453520386983717167145),(1136,21103076649220553042591711637287256068),(1138,960675626661704320010273554436),(1140,94569275646117),(1246,1736825),(1247,117655865163865),(1248,131956831363177),(1249,136355549855849),(1250,12617809977),(1251,6715371514092491055158),(1252,14094177263506634342494),(1253,12214804534),(1254,12885893184),(1255,118761551593625),(1256,14462598659850004201478),(1257,1582191371073917402547305542893572),(1258,2089303614319446410256819423412228),(1259,127008492937429),(1260,130304745865389),(1261,106115624296602),(1262,7600932352364429688932),(1263,1148547112361484495),(1264,139104127639708),(1265,3383607),(1266,138553900974181),(1267,1697891148137685030),(1268,15121510078609214046209153087049875460),(1269,13208377722364784074790),(1270,139103053766828),(1271,11437445230550160171049),(1272,11437373172956122243097),(1273,8781650092566125297735),(1274,999920078253678739),(1275,8117553784117240520858),(1276,1148548761293119647),(1277,3481959),(1278,2941239),(1279,33249297426074484129325094),(1280,1148557009375445199),(1281,9334908288042316177562),(1282,140754468577483),(1283,1148554810352296158),(1284,108504929485408270180204580),(1285,1067474072664383642),(1286,130305752391836),(1287,1540300897388240918),(1288,1148554810352320734),(1289,136902151200932),(1290,13355951676603929239594),(1291,1148549312122773662),(1292,1121518367436087446),(1293,120960776315027),(1294,113261375971486),(1295,210015244632155),(1296,136904768684215),(1297,140754200363161),(1298,140754468831425),(1299,140204713017537),(1300,136901479940246),(1301,3023169),(1302,118211795796118),(1303,1558366973414039626),(1304,1720444882482847799),(1305,3252551),(1306,136905372795073),(1307,197370860912702),(1308,3137879),(1309,828762948092846230),(1310,127008023158934),(1311,70124486727690471777525896),(1312,1153058408301600951),(1313,1139547609419489463),(1314,1148557009039884481),(1315,1724945184716423224),(1316,140754200363201),(1317,1153058409375342775),(1318,1139547610493231287),(1319,633902377953708261365071405242),(1320,3383679),(1321,140204712886465),(1322,1004420376862851223),(1323,136904768684201),(1324,1139547609419489464),(1325,100616656699542),(1326,139101912703165),(1327,100616655659031),(1328,106115624263830),(1329,125736255201705019729969207),(1330,210015244476478),(1331,140200686084250),(1332,140754200363223),(1333,140204444549313),(1334,210021687222334),(1335,1153058408234655928),(1336,1153061708312879291),(1337,1121523864994226360),(1338,968391031162069145),(1339,139101174431892),(1340,139104395894977),(1341,1153061708514517182),(1342,1153058409308233897),(1343,990910679573176515),(1344,1058466323385409690),(1345,3481897),(1346,136901949841558),(1347,1153060607593291933),(1348,139104395944129),(1349,77380144830941916288123055),(1350,139100973129882),(1351,227057674731582),(1352,972895730032459922),(1353,11437553318590484504614),(1354,139104396091548),(1355,16711876777),(1356,1139547610761666747),(1357,138551485546642),(1358,100616656683156),(1359,1153060609002741948),(1360,3449209),(1361,14228742341),(1362,16913317990),(1363,2629943),(1364,76774685571704264023613481),(1365,57491281268285738268900803298793144324),(1366,13208440772759499882534),(1367,117109331067033),(1368,11806208971939909074975),(1369,140754200232129),(1370,855785096552456355),(1371,140754200232119),(1372,1153058409979633880),(1373,117110606168217),(1374,113262516822174),(1375,3137889),(1376,4685968442364458041376),(1377,767586904140674783591746961446),(1378,1153061707843354831),(1379,210015244443710),(1380,1148521271623344282),(1381,4685968424769855873062),(1382,13208440776058035019814),(1383,4685968426419123314726),(1384,1148557009912430812),(1385,14094150241908870012993),(1386,140754199969961),(1387,2547993),(1388,16711491673),(1389,1139547611097522360),(1390,8670974137770540777659),(1391,11437274092115052650518),(1392,11437373174605591011353),(1393,117110606332051),(1394,13872496536165005205529),(1395,140754199961753),(1396,136901815623844),(1397,945862965659067162234245341278),(1398,210015244632151),(1399,13208440772759567261766),(1400,579426366432104320314365223098),(1401,1720444882751332411),(1402,70730351788226115544768659),(1403,140754200363177),(1404,210019539738718),(1405,1139532766214004938),(1406,1720444884228071518),(1407,12986922209090860654672),(1408,111225344864161882050142249),(1409,1896049531741986838),(1410,1589853687898636375),(1411,12617996333166656675865),(1412,11476992165),(1413,188574767890526),(1414,1544801199621603384),(1415,12986931216839938154521),(1416,28413151358217948490031129),(1417,127557309063304),(1418,15705358483),(1419,2810167),(1420,14093884489946221731895),(1421,3449191),(1422,3137895),(1423,3137847),(1424,13208364209916567019561),(1425,1540297599121809430),(1426,136904768676024),(1427,1121523315238371464),(1428,13208377722364784074822),(1429,8670969634169906749587),(1430,9187564043775398912153),(1431,140754200223897),(1432,1076489516310028442),(1433,1035944470111920212),(1434,136905372664001),(1435,74961259993875254596665493),(1436,117110606168211),(1437,9187446923243293974664),(1438,1148554808674230456),(1439,111225344855152482161532969),(1440,1616823056242884630),(1441,117109331099801),(1442,3137905),(1443,14130714927699797540944),(1444,2892119),(1445,1724930340504141856),(1446,33249297426092078463115334),(1447,139104932995291),(1448,4685864854623414050841),(1449,1720444884026400827),(1450,3481969),(1451,136904701313177),(1452,1148557009912447198),(1453,1148520721598955670),(1454,16913465556),(1455,77078319276470424458477755),(1456,9445872513348911407290),(1457,1139543212782231701),(1458,981904030073552986),(1459,128656686538949),(1460,9408956492909703970936),(1461,1153061706769293471),(1462,140754468700347),(1463,1153060608667164877),(1464,1121517267924459668),(1465,140754200436951),(1466,1153061708514156719),(1467,140204444623063),(1468,140754200436905),(1469,11437274092115052650534),(1470,11437445232199628939305),(1471,69521056876091378421235864),(1472,1148554810352271576),(1473,9371950397727291424942),(1474,1157531219791372454),(1475,77380661380294631497326750),(1476,1076488965346123938),(1477,314470926191660845254394208311),(1478,1720444882482872351),(1479,1724912746170376218),(1480,131957302050973),(1481,122606352302232),(1482,14094177263506634424379),(1483,111225344864161881848815657),(1484,1040435979876753577),(1485,7822284278442500808763),(1486,136903694680233),(1487,136903627571369),(1488,972885280779018311),(1489,2031828),(1490,1144042963648503908),(1491,1720444883825385566),(1492,918838790138994836),(1493,14130629347210839908377),(1494,7822104082230603603991),(1495,1121489226686472342),(1496,38387564223372725263777840),(1497,855787295844130979),(1498,1044953869933224007),(1499,8634031051746795364436),(1500,1053942376752324662),(1501,14228103252),(1502,16913170516),(1503,119860995530845),(1504,12618144953603694714950),(1505,1067481766225600674),(1506,132507057873052),(1507,122608164495519),(1508,3088747),(1509,7969822195093433688212),(1510,136901479956628),(1511,210019539738734),(1512,118209782268057),(1513,7969822195093433688214),(1514,12618117933655130562585),(1515,1053937981793312933),(1516,819747501359702073),(1517,117110941876381),(1518,279798931323641768027426439172),(1519,8855301938875063902272),(1520,1044957723593662600),(1521,139652608213087),(1522,1153060608600146113),(1523,1153058408100274329),(1524,140754199969945),(1525,1153060608600088769),(1526,193520355442705),(1527,69521167556555820678529171),(1528,1153058409979633848),(1529,228706942304350),(1530,11437553315291949621270),(1531,1148520721666203814),(1532,3137857),(1533,995415378645057725),(1534,571692156758394553084105021472792922603524),(1535,1932095923363184720),(1536,108203546810446375008264233),(1537,11806425149670160670745),(1538,968378385838825625),(1539,2089281327771039405301756061679620),(1540,8080646800014145151129),(1541,569483248557709473859642834972),(1542,1153058409375523029),(1543,1121514519010205719),(1544,3137851),(1545,14093884491596361588791),(1546,136903963353236),(1547,1139547609620979860),(1548,9445872496855834173626),(1549,128657827389637),(1550,1153060608599883932),(1551,13577312605488242532429),(1552,927847088032825408),(1553,6198790603742216781847),(1554,9187523502032366895240),(1555,140754200354969),(1556,1139547610694770881),(1557,864793391560163391),(1558,8855491103255029473344),(1559,1080992561953103972),(1560,8855473088856519991360),(1561,140754200355031),(1562,10920940896786378424337),(1563,127008022667414),(1564,1153058408234410137),(1565,9371810782839703584831),(1566,1720444884228071511),(1567,9150639029325103300719),(1568,1117005968963780728),(1569,927837192025522216),(1570,66801121355896757796634760),(1571,11806208975238779568153),(1572,96718677547956825963823129),(1573,96718751605150747711578137),(1574,1445689569273405466),(1575,1585318751787130912),(1576,120960977551519),(1577,756671265435885608),(1578,1558297154224234522),(1579,1558297154224087069),(1580,8855482109255082344584),(1581,1720444882952659003),(1582,1053947873505157184),(1583,1144028117624897718),(1584,1139531116745236628),(1585,120960709206212),(1586,9777116656828877504516),(1587,96718751334932021290401817),(1588,13208364209916566904867),(1589,111225344864159682825420845),(1590,1153060607660613797),(1591,11806208975237974138905),(1592,1121528813870317752),(1593,1657386792662138897),(1594,113261375897751),(1595,15503343722),(1596,100065961246871),(1597,1148544913002586302),(1598,594276508378396116190976163976),(1599,136901949841574),(1600,77076917067184301919101074),(1601,1148521271623344298),(1602,75263528319747960587092117),(1603,111225640025578958186094633),(1604,8744810636617775857818),(1605,37783101291024319775170601),(1606,104466155413658),(1607,1035945575865442501),(1608,990912328102273181),(1609,1153060607593390277),(1610,16980213949),(1611,117110606332057),(1612,136903493386393),(1613,77077212282643476689174679),(1614,981901827359596693),(1615,72543150109230114643353709),(1616,139101174268052),(1617,65289078637662383513960584),(1618,1139516821349032106),(1619,1148557006153932970),(1620,12617996333166656675871),(1621,1035941175671111782),(1622,12175256455500821782597),(1623,104579020214661951943041087),(1624,115465181766875636000587867),(1625,1139531116543770772),(1626,117572721930475793989894150),(1627,1121528812863496376),(1628,1121523315305283753),(1629,1720444884228071486),(1630,1148547110146531482),(1631,9372022455321329320094),(1632,1058450378587496602),(1633,968391031027605652),(1634,1139547611097522392),(1635,139100771614868),(1636,5679604585394436502410042695680020),(1637,1080969476504428716),(1638,1148547112294277310),(1639,1139547610493231288),(1640,1540281106246066198),(1641,1148557009375445182),(1642,1720444882751512638),(1643,12618144953603694714902),(1644,1148536114761744543),(1645,693273021577830176428665282580),(1646,12987079835627641561168),(1647,106663500726393),(1648,66801195250985285234892936),(1649,9335119983614356635794),(1650,954869784503271525),(1651,72543519098171279722184840),(1652,1121499672852316308),(1653,851282594758877330),(1654,9187446939738250166418),(1655,8154442768665032343698),(1656,981897982089142466),(1657,121506840690840),(1658,116561252991122),(1659,1153060605781090461),(1660,1720444884026613847),(1661,120960776315037),(1662,6288116494234704843226664334442552),(1663,767592345487454656394670039081),(1664,139103053717676),(1665,8523364153083900919954),(1666,927841590474686518),(1667,1148554809680863401),(1668,1153061707843117231),(1669,1148557008704118959),(1670,1153061706769375391),(1671,13355951676603929157709),(1672,140754468823260),(1673,1153060609002799291),(1674,8892402627247341215897),(1675,126455112474729),(1676,1121517267924459716),(1677,3137883),(1678,16711622793),(1679,136904701575337),(1680,130305819607204),(1681,13691756731),(1682,112162736898212),(1683,7261731582377901772452075353735226),(1684,13355951676603929239626),(1685,139100973129898),(1686,1153058409375260841),(1687,1153058409979240617),(1688,869298094726373533),(1689,120960776315033),(1690,14832402589),(1691,8560118009301034123417),(1692,8560118009301034107033),(1693,1153061707239186583),(1694,8560262144282265665672),(1695,1135020367473262716),(1696,8855513644349823500479),(1697,1153061708111528111),(1698,1153061708111732943),(1699,1153061708111470767),(1700,5050889501158213557734320394002586),(1701,534848132199752766493616685192),(1702,616559428642757046430438989974),(1703,855785096552505513),(1704,11806479192865622122521),(1705,102265051635863),(1706,138553297895597),(1707,1053963822665654466),(1708,109414797284651491606233195),(1709,3568273052854499934299202544631279802908721156),(1710,1153061708514443471),(1711,122060220833999),(1712,13134969048988400787492),(1713,120960977461407),(1714,1148544913472209071),(1715,963877533245440151),(1716,1040449724174753967),(1717,140754468823259),(1718,71939794188730202729169068),(1719,529874910657559278067326132249),(1720,14093884489946221781047),(1721,986405430141468826),(1722,4685968447862754492454),(1723,38387453524891684802379814),(1724,1121496923804844179),(1725,2064596),(1726,819742003801809045),(1727,67103352950425747769720981),(1728,7822257256847622438975),(1729,9187518994583777738920),(1730,127004868493352),(1731,130304477339796),(1732,9298154414233064259756),(1733,9298154414233064259749),(1734,2292177235816917483830473052839958),(1735,11437553318590484504598),(1736,1004412130525642903),(1737,42207857223901414881854686077522215014),(1738,130306423758996),(1739,130304745775252),(1740,1153060606519386260),(1741,136354945187960),(1742,13872496536164938293273),(1743,972894628306198676),(1744,972894628306198681),(1745,121510733455532),(1746,9335137999664885350570),(1747,8781695141206715383966),(1748,1148545463832141990),(1749,626463553862685261213461602450),(1750,869297544769233062),(1751,74961259993876903864107172),(1752,145655974592827369775372087065332959723524),(1753,139101912670395),(1754,65893504672012992762839186),(1755,14362288214),(1756,1153061707843092655),(1757,14362320982),(1758,16913186902),(1759,140754468872405),(1760,140754468872412),(1761,103366442426531),(1762,11806425149670294888473),(1763,1139547610694721729),(1764,1139547610426122424),(1765,1148544913472151727),(1766,140754468831445),(1767,140204444623061),(1768,5030577388247358427815336102264892),(1769,8633941001195530043449),(1770,864791194214801465),(1771,136903493345449),(1772,1139539911093215405),(1773,1121518367436087494),(1774,17181909145),(1775,75264377018611734270156972),(1776,1040432681274646678),(1777,767597786244073872459924201513),(1778,12214837302),(1779,1148548761762881719),(1780,1148519072331587750),(1781,1148544910922014895),(1782,1080961229026295973),(1783,64079267288767121828520082),(1784,130307832791211),(1785,104465886994601),(1786,1148547112495603902),(1787,26038566921),(1788,18776988476590475892842163757469712388),(1789,127005875314838),(1790,8523364145386782736542),(1791,127006345191593),(1792,633898146676441610717519790248),(1793,113262651236535),(1794,1144027566728003710),(1795,139652204839013),(1796,127008022913175),(1797,869298094726373530),(1798,1932095923094683680),(1799,17046683769),(1800,631424683859155715124981325980),(1801,15436062822),(1802,140204713058517),(1803,1148544913002635438),(1804,118211795779737),(1805,846777896626626708),(1806,9335020892327255548057),(1807,120960709206169),(1808,1540297599121809478),(1809,118211795755161),(1810,1053963273782206618),(1811,140754468872365),(1812,2064505),(1813,117659959255191),(1814,7600932352364161155197),(1815,11474383756343522959385),(1816,932350688801276086),(1817,1135043459365060766),(1818,9335110967619680190651),(1819,138555109081189),(1820,2064632),(1821,16913465468),(1822,7822266256902535217298),(1823,117661972496473),(1824,76776124715054914449670331),(1825,1144050659156230239),(1826,8228243272802927886523),(1827,628946084140262173389234094118),(1828,14130714902957698392089),(1829,1139540462862295213),(1830,17047683198),(1831,1144046261109653599),(1832,1035945570563047519),(1833,117656267817055),(1834,117656268021855),(1835,1144052858179518559),(1836,136904768676023),(1837,16107151472),(1838,17046683773),(1839,136901815509156),(1840,136901815509155),(1841,38387342844427242545012777),(1842,878301993499820183),(1843,117110941909145),(1844,1148531167496429731),(1845,17047715966),(1846,128108004565189),(1847,106115490046116),(1848,112163139543204),(1849,1139540462862434497),(1850,1049459123996164253),(1851,628949710917721023873827979302),(1852,102265185853589),(1853,7859231815839406907541),(1854,1053962722549948575),(1855,792336636875754982466774286377),(1856,5152356036371811831914930241921175),(1857,115461787800176899405111358),(1858,4868357730335843371835618782863444),(1859,1121525515469766839),(1860,579425458704555281634485403748),(1861,1053947874310463552),(1862,138554573144173),(1863,1148531167496462499),(1864,7084387493899240202298),(1865,139654889193573),(1866,38388006882157006745313305),(1867,76776087826070365315530936),(1868,6490965349072007173954057730981920),(1869,116558635663509),(1870,628944270197981854432786563246),(1871,5192928280499046461524914407424182),(1872,846820508001719015980996952119),(1873,108203030301612311140818985),(1874,869295344672063636),(1875,9371950410921632088210),(1876,64684246675878904845205651),(1877,7822248250200741413016),(1878,103365435662484),(1879,8707723493685574607012),(1880,9298212981914779746415),(1881,14094456488886245638244),(1882,1053953926456688786),(1883,959373385003188373),(1884,103366442459305),(1885,67405695090315589963759774),(1886,94909827262544455701856282),(1887,138552290951326),(1888,112163139387540),(1889,8855473085557985108026),(1890,9187478466035421986971),(1891,139652204839037),(1892,117110941900953),(1893,67405731997299143102152851),(1894,70730351792736861527957666),(1895,1616862092395864126),(1896,8633941019887630368831),(1897,129205636817042),(1898,1121525515268055208),(1899,9297996782744386895935),(1900,122608030015637),(1901,76776087826070365315530935),(1902,11843273601821239074857),(1903,112163139428500),(1904,115759332993862430792024089),(1905,113261375897700),(1906,84630378686081858195890196),(1907,103366375317668),(1908,129205636685970),(1909,8633941017688607113279),(1910,990912328102264981),(1911,8670942610373790417079),(1912,11879686292),(1913,7969961822627082551445),(1914,77379406785516041108062366),(1915,139102516715709),(1916,9408902456310104449197),(1917,58035302350045119886794855),(1918,136351656484918),(1919,16644489270),(1920,963872583362273338),(1921,74960485185578815330648212),(1922,7896044202903743242303),(1923,111225787599531549674766384),(1924,115461271246282647860666462),(1925,7084387463658375430199),(1926,8486367067297953923135),(1927,1135023666812919866),(1928,106663500800151),(1929,115461049885357062149365854),(1930,6490995065677579202263680627499114),(1931,115461271246285942704291899),(1932,9187433415193459392658),(1933,116560715620410),(1934,14228602938),(1935,8486367065097252626491),(1936,9187478466034348023960),(1937,8191345281054807646380),(1938,140204444418241),(1939,14094393464882962882654),(1940,113811936993429),(1941,8634067138823836876949),(1942,5152326320066700285549632944062524),(1943,579425458335557327223979278395),(1944,116561118273600),(1945,623994323835375601401323315324),(1946,1148554810352296126),(1947,1148554810351902895),(1948,115461049714214774791528542),(1949,9372062987717371166783),(1950,9372026984762365960366),(1951,136902151209124),(1952,136903963353241),(1953,9187316307309093937298),(1954,75264229323048209081565344),(1955,16107044949),(1956,16107864176),(1957,16913399920),(1958,5152326321277028039691765195538526),(1959,42207735519528786829200049394252914792),(1960,864759855247614016),(1961,7822239234750920949799),(1962,75263454609335058303254674),(1963,886434589258986329051547631702),(1964,9371810782839703068731),(1965,616549453454961987579636678759),(1966,67103463590368790980288686),(1967,139652338843743),(1968,1121502421362950292),(1969,75264118629069118711857314),(1970,8633923006041897058458),(1971,67103500542409780936261790),(1972,9298158932676165722259),(1973,8191345281054673428652),(1974,93698835389605563578744891),(1975,4827755765672994872631162500858019),(1976,927846539149631651),(1977,1139532216457994427),(1978,1153061708514418895),(1979,93695551328666912121233430),(1980,999919528095088794),(1981,1878061525001658442),(1982,1067459227311104173),(1983,136353804746841),(1984,873798943896707223),(1985,14295793817),(1986,140754200363191),(1987,3137899),(1988,120960574849171),(1989,756688308402659385),(1990,968383333573869719),(1991,140754468700364),(1992,196819561537543),(1993,8633995072433504403602),(1994,13208440771110232252457),(1995,8892393614000101343428),(1996,102816686645417),(1997,13208364209916567232591),(1998,1441187619047669777),(1999,76170997591842810142089363),(2000,927842139895029918),(2001,990910129816502296),(2002,954852741670437013),(2003,8892389100502855819420),(2004,855787295844196525),(2005,846779546028302490),(2006,1612398074985766950),(2007,1049459123996262553),(2008,14765695129),(2009,8154447286008555176105),(2010,8744752106866795282580),(2011,11843201544227201146905),(2012,15385093524711979917386),(2013,14093884489945752018999),(2014,15385093524711979917354),(2015,8080606256072827879579),(2016,8670956106328527184019),(2017,529902416966951796011006853179),(2018,9445872506752915431611),(2019,9335133493865227976861),(2020,8117553797862142804154),(2021,140754468692181),(2022,1153061708312797359),(2023,999920628009640090),(2024,631425590553520425547173478559),(2025,58337681405931763935813792),(2026,631421964218832994419017760942),(2027,864793391425945661),(2028,2089303614319630877697556518928388),(2029,1080995317913796767),(2030,103366375350441),(2031,9482765986103167475881),(2032,112162871017627),(2033,13355951674954393362506),(2034,136904097587398),(2035,14228652096),(2036,76472749431399451878441118),(2038,1053925882802479137),(2039,767593555003750291345859493947),(2040,767595366990482119991082410043),(2041,767595368392479713289621602363),(2042,7464521003397973985507378178359354),(2043,8633760835769153134616),(2044,76775645036653097404719207),(2045,314470926080962364765299548201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2223197,get4 s2223197 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2223197 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12047f5ce310dc5 0x120620b8419191e 0x1a927fecbf9158d 0x3b746244fff8dda) (w 0x241461d8937123e 0x2eb44b14c4992c2 0x3b765a78d7a975b 0x35ac17982e51d3d)) (q (w 0x34c37286a51dba 0x2d4449050019af6 0x24f449c894d11de 0x3a144b950039276) (w 0x26742cf8f4ea00b 0x255455489129e9f 0x40146c98aa98d26 0x26d42ee89a09b27))) (q (q (w 0xd1c5348d928bbb 0x3b7480080d315ee 0x1a4c4ce4d939af6 0x34c5118d92a00f) (w 0x1aa26c9c0d31f0a 0x3e3425f500989ca 0x2d4a7c6c4e10982 0x256c47f8e4f116a)) (q (w 0x14fc45a8c3ca017 0x258c4a788f312d6 0x3f642c4500d9c7e 0x23ec47688f90b3e) (w 0x5fc58389229fb3 0x12bc39584891fb2 0x283c66e8bed0ad2 0x207c58d882d0a7e)))) (q (q (q (w 0x403e5ca88230f8a 0x403c808c69312ed 0xa8458a80b0a01f 0x403c806501385ca) (w 0x400c19f8e3f2016 0x1bc434a855f2026 0x400e35d85250a1a 0x3a14805c4e114ad)) (q (w 0x403e34988f8a01b 0x3f9640083dd1fc9 0x37147f2900b1225 0x1c4440f8b1b201e) (w 0x25527f2cb95104a 0x1eac7f2900b8d26 0xcfc7ac8f49201a 0x1a4c4a047ab8abe))) (q (q (w 0x39643d58f1c9fcb 0x3b7480080d32006 0x1eae6c98d7b0de2 0xbe472cc4ed0d51) (w 0x1eae06987ab2007 0x2492806c4510c1d 0x258c4a788f315c2 0x14fc5d58c3ca027)) (q (w 0x251c4778921128a 0x25da80ace3f127a 0x255449588f915c2 0x207c3b490130d26) (w 0x157c19f9015172a 0x364c80086f11dba 0x6541514d939af6 0x140c74d83cd0af6))))) (q (q (q (q (w 0x1eac6c982e50a0a 0x69c1e6857a9b27 0x3c841728bcd0546 0x364c28285031d36) (w 0x2f450747ab8f56 0x3c867a789a69b27 0x1eae06990030f55 0x40227a7c2ed1cb1)) (q (w 0x40042af501585f2 0x3f645708250a02f 0x2fb4257872b07c2 0x1da4310853f141e) (w 0x248a395c82d1636 0x20b439588f11b26 0x2e5441187c5103e 0x1da480990110c42))) (q (q (w 0x188471f8b95103e 0x10bc64a82a08e57 0x3f7c28285031d36 0x1eac6b582e51daa) (w 0x20b47504d939af6 0x3a0c728892d103e 0x394671f8f590e56 0x188429f8bab1ae1)) (q (w 0x24f449c88ef1242 0x3d246c98e511286 0x30a476e86951c7e 0x35ec3d590172002) (w 0x10623d5c0d32006 0x195468e844b1546 0x1eac27084c10d52 0x16223d5c0d31dba)))) (q (q (q (w 0x15a2551c625037a 0xe9a614c54102f2 0x34e26b8c07f0102 0x2a8c37e4d3985f6) (w 0x2a8e381871913a2 0x33c2029c24b00a5 0x110c65643c5878a 0x32b616f8a768887)) (q (w 0x3d62678c51f0945 0xebc67b4d93860a 0x184622e8610875f 0x27d267bc24b1bbd) (w 0x16473a4ddf9d96 0x3a862c18ff89ceb 0x3022765c0591f4d 0xc145694c0985c6))) (q (q (w 0x2bfe2878afe95a7 0x2ea2795c4a11e55 0x168c7ca4ba980ba 0x327e0088c9e9eb3) (w 0x8f26ccc05d1b31 0xdc4130423d80ea 0x94e2cf825284c3 0x4c22a4c3e10a91)) (q (w 0x9463e41319b56 0x2bae3638aea98fb 0x128a2edc5db00bd 0x31cc13d4af195e2) (w 0xce619c8d3084f7 0x3a8267bc05319ed 0xbd470e4d318cb2 0x38762d38ea29b57)))))) (q (q (q (q (q (w 0x35a211ec1730479 0x154475d4d698716 0x2fbe0098bee9d43 0x326a098c0130261) (w 0x1b1c7414c9b81ae 0x3a061c58e809d07 0x2e02751c4570531 0x34b275dc5bf09da)) (q (w 0x18644b54d2d8b8a 0x3e9e00787f29f2b 0x158c0b88167175d 0x13b402185c517c2) (w 0x1bac32086de82cf 0x340088fa6975f 0x350e1be8d429f4f 0x1ab27ecc11f02a9))) (q (q (w 0x3712356c2fd0b8a 0xbdc3b4890d0f0a 0x288c35288f32026 0x2c827fccb9b129e) (w 0x40062cf8b970fa2 0x3fe480085c51219 0x1b7a7fcc94f124a 0x3fe41c58c7f04e2)) (q (w 0x25ac4b386190bce 0x2d3c372896d1ad6 0x15547d38bbb12e2 0x3d4a5ddc7ab0aa6) (w 0x14d411a8e5102ce 0x253c4b9835912da 0x3fe60d78c7e9ca3 0xd6429a82351ca2)))) (q (q (q (w 0x2e0c4b6894f12e6 0x2ef45a789670812 0x2eba5ddc7ab1776 0x28745144e518716) (w 0x2c5c570501798ea 0xbdc56a5019960e 0x23e480c892a95ab 0x132c80ec6932037)) (q (w 0x407e8088ddd2016 0x2c2810c6e51a59 0x2f343608b15029e 0xb946ee8b7f18da) (w 0x1b9480f90211ad6 0x407e3d58d7b0a6a 0x3d1c0b3872b200d 0x1eac5dd8edd203e))) (q (q (w 0x2eec80f8aa88e57 0x3874491472b8e56 0x20b45074aa99216 0x9fc2844a0f903e) (w 0x11ec56a81671fbe 0x26ec0b8840918ea 0x20b440f8f170d22 0x2cc29a84cb0962)) (q (w 0x1eac2048b83150a 0x76a7a3cedd203e 0x2e0c7a38c7f0332 0x3d1e3d5901f0812) (w 0x6bc810c23512ed 0x25444be8c7f06b2 0x2e0c3958f471306 0x2eec76e901f0812))))) (q (q (q (q (w 0x4002395c7ab0a6a 0x1cac78e4bbb8bce 0xd1c6bd472b914a 0x336a395c72b1e8f) (w 0x5fc1668ae115ae 0x1cae3958ba295af 0x814100826303bd 0x407e6f28934840b)) (q (w 0x2c82811c68f12a9 0x4471650258b4e 0x16fc72c4e2d801a 0xb046a482c69cb3) (w 0x3b4e2bb8ed29a93 0x100a7aec4351eb9 0x40a627690278b8a 0x40ae1c383891841))) (q (q (w 0x1d42aa8f5d1fa1 0xe2400889dc9ebb 0x3d724eec3871d1e 0x32f2816c1270446) (w 0x3b8c65eced30252 0x1afa4eec9dd205a 0x12ca769c6bd1ee6 0x12ce019802f0062)) (q (w 0x245a7b9c27d0cc9 0x40be59f86630c32 0x120bdc17b0ad1 0x28ac1d35031817e) (w 0xe2437050338cca 0x3c281bc555206b 0xf7c2c34df79bee 0xd6c13e83a487bf)))) (q (q (q (w 0x40e6646822486b7 0x32f4666902d1841 0x31d45ad8d04a077 0x40b46554b5b943a) (w 0xaca816ccbd199a 0x1f44580503d954e 0x18642d38e1d0fa3 0x3f462aa8fd0a07f)) (q (w 0x27b43bd86030bb5 0x18541bc8a0a8bb7 0x18562178d2286f3 0x1c403780370751) (w 0x176c7e08dd90072 0x91c03443a98676 0x35ea2edcb090052 0x1cac2bb85790752))) (q (q (w 0x1b946b54a0b8d2a 0x24d2505ca0b1af6 0x266c4dd891d11ba 0x2a127e0c9a512be) (w 0x142a068c38301a2 0x18560948b2b0c2a 0x17402c8b091ea9 0x1b42595cf65063e)) (q (w 0x169c7444f55867e 0x264c4cb899d1226 0x4014821c6932083 0x3dac0b38e9aa00b) (w 0xa840d589ed1eca 0x1cac19d82f71cbe 0x59e505857b0d2a 0x12c441687c10acd))))))) (q (q (q (q (q (q (w 0x397c3498f5e9cbf 0x23544864e5f8996 0x259c4b6897312d6 0x121c72f4f5f929e) (w 0xe040598c75090a 0xf3429782e51052 0x1434093857b0796 0xa4124877b09fa)) (q (w 0x2c2469583511ebe 0xcec59581211e32 0x59c34a872b162a 0xd447af90431416) (w 0x48478c8b091a56 0xcec58a81671656 0x35ec50586950e56 0xcec172819e82cf))) (q (q (w 0x2cae0b386950e56 0x39845958a0b2009 0x59c34a872b0676 0x2cae698900082cf) (w 0x3c620b3c1671af5 0x27b4636823f00d2 0x1b9435f86c11722 0x1cac0b38d7b0676)) (q (w 0x1ea0b3ca0b0d2a 0x400203dc9591fda 0x26b449a891d0c32 0x1bac5bc4a0b92be) (w 0x59e76e816698db 0x397e4dd8eb11f81 0x59c7afd01112c5 0x26742188aec82cf)))) (q (q (q (w 0x59e7a3816695db 0xc625ebcbd71611 0xe41614f6b9612 0x2af41614fc1806e) (w 0x3f167e28ed2a00b 0x30142a68f711051 0x411641380cf05da 0x411e1c083831d7d)) (q (w 0xcdc21783790bc5 0x32fc10f80691a46 0x2a042a89047001a 0x2a6c7cf81290c2a) (w 0x59c2bc85770752 0xf2463c850a86f3 0x2562540c4bf0982 0x2a6e4ab890b1cc6))) (q (q (w 0xa9c7aa8ba71dd5 0x2afc5d34e639eaa 0x179c4984f558ada 0x40227cfc92b125e) (w 0x59c804c3010b8a 0x41262f38b96a08f 0x410a825c9a1122a 0x34c45dd5043a08a)) (q (w 0x26d449b891f135e 0x410a5ddc9a712c2 0x410e1bc8167208e 0x33c17685511a99) (w 0x3a12413d045104e 0x410c4b988272012 0x2bba413c37902ce 0x35364c98995146e))))) (q (q (q (q (w 0x3532577cecf15dd 0x2a4455a83510d26 0xcfc25f83dd0796 0x353e1c08d4e9a9b) (w 0x15342a8800f1d41 0x35366a690069d0b 0x25a44b98aef12d5 0x2a4455a83511a9a)) (q (w 0x3a1425f83dd0796 0xbac354859d1a9e 0x6226a6c16706f2 0x3dc47b783190486) (w 0x2a440cc819b07da 0x35620c4c4bf0796 0x34aa6acc5e50d72 0x3b3e1c082bf04d2))) (q (q (w 0x3dbe20a83c71a79 0x62474282e51d9d 0xde429781671a9a 0x141403b8d568313) (w 0x2a0463c80d90a16 0x161c452452f8982 0x207c58d8a570b3a 0x35362af833f1cc6)) (q (w 0x11c44ab904b133d 0x207c4108b1b16aa 0x2eec731c33f1cc6 0x130c1ee8d4d2082) (w 0x14bc29a855101b2 0xde40b388270312 0x14be12889248313 0x59c58a84e10311)))) (q (q (q (w 0x355c282418986f2 0x209e63c83798a16 0x3f020c4c1891af5 0x15e452d857701aa) (w 0x6243d58e850396 0xb0a5ddc2eb02ce 0xbac5dd84bb1f42 0x6243d585510a9a)) (q (w 0x2e725ddced502ce 0xf342844d4d85d6 0x3aac0d3857b1e86 0x130c06a80cf1fbe) (w 0x207c58d858707ba 0x167419f88a51e4e 0x1aa435381cb0abe 0x1eac2a885351d0a))) (q (q (w 0xbac0c48bbb02ce 0x355e55e8a849777 0x15345dd84bb14b6 0x59c0c487ab0aa2) (w 0x355e6ab8a289777 0x2f72604c4e11811 0x6546f74e8586c6 0xb945bf8bef179a)) (q (w 0x35ec0b38bbb1812 0x23cc16689249777 0x3a443684bef929e 0x3c2a442c8851142) (w 0x2a5a604c2af17ea 0x3aae0b38def89c2 0x24244a088dd1241 0x101c08348dd9272)))))) (q (q (q (q (q (w 0xe9405981750986 0x250c165828517ea 0x255c7868915125a 0x259c7a982349d9f) (w 0x1a4c7b64d819b02 0x360631088dd1b02 0x1c4440f87691d9e 0x251a767c885104a)) (q (w 0x1aa47678f0b9fe6 0x221440f876905f2 0x2eec0c487ab0a6a 0x157c0b384e51d56) (w 0x24546e288fa9d9f 0xa627a1c9571e1a 0x3e8620b841508a6 0x3f7e2b686610749))) (q (q (w 0x1c447858d811e85 0x221440f88250ed2 0x3b3c0c487ab0a6a 0x2df26c0ceab1776) (w 0x247c4828e2f9c5e 0x269c4b089b5126e 0x3b3c6c0894d1876 0x6260c48bbb1d56)) (q (w 0x130454083ed104d 0xa9c3664827897e 0x1bbc69742a79e72 0x2eee34788f89503) (w 0x2a526c0cec50a15 0x1bbc7698d130a4a 0x3b16811895e9d57 0x1b32755ceab1af5)))) (q (q (q (w 0x3eac18f4ecf916a 0x3404d829b1da7 0x4a430a85511b22 0x6226c8c5790076) (w 0x2df449a41899dba 0x3b764a5895f123a 0x2232624cc491299 0x26ec76e8f39963e)) (q (w 0x3eae0e582029e87 0x33c17690051809 0xec01b84c69fe7 0x224c467871aa00b) (w 0x235c38d504390a6 0x3b4a38dc85b1136 0x6e473b43b18762 0x216e4d2891d126a))) (q (q (w 0x25020c4cf470311 0x11f46c048d79e5e 0x40dc1c28d4107b6 0x1b945ac8fc50dc2) (w 0x153c3d58d7b0a9e 0x1b823d5c1670312 0x1d3c5344d8186ea 0x59c0c487ab0dd6)) (q (w 0x11434e8c2482cf 0x13847f98d4d17ee 0x1d3e3728d7a8313 0x252a3d5c33f0d95) (w 0x90c18c4c258d1e 0x3d4211cc2910472 0x39de5dc8eeb06be 0x3cbe0dc86211595))))) (q (q (q (q (w 0x257c48e88d51359 0x3d1e4dd899b1366 0x240a7a8c5a71601 0x3a6c18f4ff39776) (w 0x353e1758d4ea08b 0x34de2e283011a6d 0x4002823c6931dc5 0x34fc62180190bea)) (q (w 0x44771800d1956 0xe1c747902b16b6 0x212c7dd45f58712 0x15d42b98cf49f77) (w 0x2bd429189f499eb 0x41360b3857119ea 0x101635484050405 0x2674495853f1f75))) (q (q (w 0x112c2094fbb92ee 0x140c766803b004a 0x186c4b5504f93ea 0x41368268d7aa0a3) (w 0x3da44fa8c8d13d9 0x15cc2ba80730252 0x29f27b4c167209a 0x3e1c36550538de2)) (q (w 0x186c2f38f878b9e 0x415e1398652a0ab 0xc7a57acfcf15e9 0xbfc5ab4fcf8432) (w 0x166c15b829ea0b3 0x16ec2c98d78a0b7 0x2a641cb905b1af3 0x36cc0348bc30476)))) (q (q (q (w 0x1e403b8f6913da 0x11f44fa844f0ae2 0x1cc094850b08f2 0x41340b385750ae6) (w 0x8940a980689533 0x2a64299cd550a66 0x4a44fa850b089e 0x15cc2ba857100e6)) (q (w 0x2a660b3904d00f2 0x27d27b4cfbb12a9 0x3d1a57ac12915ea 0x26727ddc95f06be) (w 0x3eec49a504d985e 0x2b0c4b14fbb9376 0x4146828896c9587 0xc82034c22500d1))) (q (q (w 0x2c2418f5039a072 0x417e03a9038a0bb 0x1c2830c5b31469 0x3cf679e826d1056) (w 0x166c03882691055 0x166a415cf3d1b4e 0x20ae4158abd20ae 0x1a9437b86bb20b5)) (q (w 0xe5c0e782b70bb6 0x166c0948ddf2072 0x20ac03c848300e6 0x15c42ba85731532) (w 0xa6c3544f3d82ce 0x12f425c8ed30136 0xec6d385630252 0x2a6479e859508fe)))))))) (q (q (q (q (q (q (q (w 0x16560b385750ae6 0x1ed43cc8ffb0fd1 0x15cc63b8d850032 0xe5c81c47b58aea) (w 0x3b4c19d8d7a98ef 0x4a42b8857518ee 0x33d263bc16719ea 0x165463b81671af2)) (q (w 0xeac6aa80688b2b 0x76417e8a7d199e 0x4a46ef859b2072 0x1024440847f0906) (w 0x15d42b98a990ac6 0x1a62ca81670ae2 0x4a435183b10d51 0x20ac01d84b91bfa))) (q (q (w 0x15cc54c80690a9a 0x16540b385710aea 0x33d42ed8a1280d3 0x59c2ba80690b76) (w 0x4a481c40698b2a 0xdbc17481d71f82 0x15d42b9859500d2 0x1a675581670ae2)) (q (w 0x130c35480fb0089 0x3ee1f884e11ede 0x417a0ebc6f51495 0x15c4034812702e6) (w 0x1a60b38a990aea 0x411a1d8c4550531 0x15cc3f9807100e6 0x2d646bd440982ce)))) (q (q (q (w 0x59c03486490973 0x3592204c409001e 0x2d642994595870e 0x142c32484330852) (w 0x4c09489f5001a 0x10a60b380690b2a 0x61a299d0471f4d 0x10a4204482b8296)) (q (w 0x102603481670b2a 0x1012214c57300e1 0xbe45ab440585ee 0xe1c3a78db89103) (w 0x10240b385530a66 0x1d3c81b440980d2 0x24c2204c0690812 0x15c43294a7d855a))) (q (q (w 0xec01c80710b36 0xdec17482c08ca7 0x31de2738f249533 0x2aca667c60b0201) (w 0x17143514cf589ce 0xec42514d5589ce 0x139c7d081010822 0x355403580450c16)) (q (w 0x9cc7e586e10a9e 0x318466784a69af3 0x13ac3d24ccf8d46 0x368a6bccd791b0b) (w 0x2bc414d829d1d5e 0x139c35186a7199e 0x1b7c1c38b610c16 0x1a3c7eb429d9af2))))) (q (q (q (q (w 0x373c14e4af18d6a 0x2af4514838e853b 0x17d2667cc7718ea 0x3f2c27386a30b8a) (w 0x3c00c861918ee 0x333c6558011001a 0x44006800f0f66 0x194436e86df0aaa)) (q (w 0x3e1214ec29d1b9e 0x31dc7ba8e9f01a6 0x266a3d9c29d0aa6 0x2132667c9b31416) (w 0x15ec6ee804509ce 0x182c14b824d032a 0xbdc7cc4d798e86 0x212627588489b73))) (q (q (w 0xc4c18b8db91af1 0x140c2858da30f66 0x1b741ed847708fa 0x1e42a98f750dc2) (w 0xa7663b829d00ee 0x104402982490e1d 0x13ec14c85e300d6 0x3ada1edcda30a3a)) (q (w 0xf6c25184a5078e 0x155436d838f04d6 0x38c427386a301a6 0xa742bc8dcf18ee) (w 0x34146458018871f 0x3462180110efe 0x191c69f8c211956 0x1b8436f8ccd0aaa)))) (q (q (q (w 0x153c52786dc87b7 0x2fa40224477981a 0x15e41ed838f1a3a 0x31dc6e78477053a) (w 0x40f41d2438f96c2 0x2f400c82850372 0x34621886f02fe 0x2d6c3d787f91956)) (q (w 0xd442a785532056 0x185c32285f487b7 0x11dc1ed86dc88ef 0x621edccbd206e) (w 0x310c4ee8c9f2002 0x185c5ad8d3f001a 0x1b7c666903b205a 0x31dc2bb8ddd07b6))) (q (q (w 0x32f47e290371b9e 0x3b5414e838f0af2 0x354214ecad5053a 0x24c44a38f0b154e) (w 0x3edc015438f91fe 0x24544bc8943125a 0xf6e1c78efb11f6 0x11de7468ccf1349)) (q (w 0xb4455481b91681 0x25444858923017a 0x255c4ad88f112b2 0x35421edc47707b6) (w 0x25f44a385f59f6e 0x36ea36dc8ff1262 0x35443c2876915c2 0x1c3e3c68bbb1bca)))))) (q (q (q (q (q (w 0x240c4c084d12031 0x3b14387894b126a 0x153c29a86e518ee 0x404354470f853a) (w 0x3ed427582f9139e 0x13ac69980ad05f2 0x3332387c70f0eff 0x140c28e82991c62)) (q (w 0x1141ed84810896 0xa7437586e518ee 0x2314273870f01a6 0xe3c77d8e1287b7) (w 0x10121c7d023118a 0xe940d7891d04ee 0x27ec3c2858b1b8a 0x167c157876b0ed2))) (q (q (w 0x240c4cd835302fe 0x26944d9895f126a 0xf74164838f1296 0x28646ed86a90166) (w 0x1b9463b83db09ba 0x1c3c069829d0dd6 0x1854039438f8efe 0x1dc7ae43db8aa6)) (q (w 0x61c0a48d9e8903 0x142c2bb8fbe8293 0x244a30ac5530866 0x37943478995207e) (w 0x3a344628f4b1c26 0xf6c34789dc8e1f 0x1bac38785790aee 0x408c14e86e5071e)))) (q (q (q (w 0x185469f43db98ee 0x120665e85790902 0x1bac63b88c508ed 0x1b941c783db0902) (w 0x320415f429d853a 0x1b8a1c7c2e51452 0x9c43b0882910fa 0x155400843db83b6)) (q (w 0x3ecc28144818aa6 0xf1c3af84811c22 0xe41e683db0396 0xb9458a838f0332) (w 0xb1a1c7c77f053a 0x323c7d043db84fe 0x375c76a838e8903 0x326c63f438f853a))) (q (q (w 0x28646af8f8d1cd2 0xa7614e838f0a9e 0x256a1c7c6391421 0x2fc230ac9b30db6) (w 0x19247f546db8dd6 0x1ece7db8dc48e1f 0x252c48189cf86a6 0x277649a8981123a)) (q (w 0xc7a527c17f11f1 0x2d0633e83370476 0xa725adc1cd0b35 0x16c6a94b618ae2) (w 0x195632a843906f2 0x4a47228e250945 0x1b6436a8da70852 0x16e435185530aaa))))) (q (q (q (q (w 0x2d8414e857509ce 0xa641f5840e8853 0x2eee251851d18fa 0xf54012803b1f41) (w 0x2bd657a8bbb9776 0x37420a84a10135 0x1cc81381f70252 0x379c2b981d9209e)) (q (w 0x1dc32483ef1b52 0x2d84214859515ea 0x16e46e7882f0aea 0x1062214c4e7053a) (w 0x128c28e82991a3a 0x220452a4af589ce 0x129427e8a210136 0x16e44178af51e56))) (q (q (w 0x15d40384b6189ce 0x2bd41ea8b6117d3 0x154c2aa86d51b4e 0x1a8c6e78429105e) (w 0x2d8614e84e70b72 0x139c2dc85751775 0x2a9e5538c6e97e3 0x24744a587b31205)) (q (w 0x1dc23d9c9351302 0x2bc43c6880d0652 0x18544628ec50f66 0x2af42cd83ff0206) (w 0x192c6e58d6506a2 0x2fc4092800d0292 0x1954252810b0a1a 0x2bd41ea8f2b06f2)))) (q (q (q (w 0x3a34214882f18ee 0x16e435186e51b9e 0x4965b0829d09ce 0x1c3c6d482b70dc5) (w 0x31dc5b081250c92 0x10a414e882f0b72 0x275a092c29d0ae2 0x49614e81250a9e)) (q (w 0x25720a4c68b1dc5 0x49471c429d939a 0x26642f789b68853 0x1a2c62046559356) (w 0x2a45a0470f9dc6 0x38e437388c88ee3 0x15cc2ba806e8f67 0x232628f8428901b))) (q (q (w 0x2242578c6e91831 0x224658a8ceb1f8e 0x3c10e8e8f0631 0x2c56374874295eb) (w 0x283618a8a0d0d85 0x48450683851a55 0x283628f85030a0a 0x178c28483150d85)) (q (w 0x147c71a8add0c06 0x2faa5b0c6d50db2 0x18147254bf18dd2 0x1a2c6644c198a3e) (w 0x310634c88050e76 0x36544e18c43813a 0xb1c0388dd50ae6 0x874134812900be))))))) (q (q (q (q (q (q (w 0x2a34420827f042a 0x2e447d88a531a56 0xe1c2a781250c16 0x8760928e390ef6) (w 0x5225f4c57317d1 0x8762aa8553043a 0x32062e380450825 0x3102454c3c91151)) (q (w 0x3ec46ea809d1082 0x326e5f489c2991f 0xb1c0e883cd0071 0x21f42548eed191e) (w 0x3ec410e8af10a9e 0x4947e58c9b0db2 0x1c42ba88908073 0x155401c83d51c4a))) (q (q (w 0x365a01cc429043a 0x38e410ec673192a 0xf64712811f00be 0x49401c8f890152) (w 0x23242aa85530292 0x1b7c75286fa8073 0x110a0a4c38b1be6 0x38da221c3bf0f2e)) (q (w 0x17543dc8af51b66 0x1e5e4cc85550aa6 0x336c39a87df0ba1 0xb1c0bf8933059a) (w 0x294c103826912ba 0xe1c2a7897f1a56 0x179c71b812516d2 0x3e2443e89011332)))) (q (q (q (w 0x12a404e854f1f06 0x26ac4d889a30c32 0x2b5c4994735824a 0x2bc436c895d1be6) (w 0x153c4bf8b691f96 0x320471c81251292 0x1cd4776844b1152 0x3e24254809d1b36)) (q (w 0x494480854f1efe 0x2f7239acf830072 0x147c71b417782ee 0xe44cc87350f73) (w 0x8743074735824a 0x38e4454c6731123 0x49401c87971e56 0x1cd460d83d907aa))) (q (q (w 0x49401c89990f72 0x5fc1668cda8073 0x3e242288f928e6b 0x1e5e28f877b0a06) (w 0x2d7c7e886491d7d 0x16542ba85730f2e 0x3dfc6214595824a 0x318c6598a0d1baa)) (q (w 0x270c7c1851f162a 0x38a409280390b2a 0x19261c38fa88b2b 0x27442089c31881) (w 0x8744e28d5f0aea 0x3c8c1248439141a 0x1dec2818fb11d9a 0xe4092851f162a))))) (q (q (q (q (w 0x16541ec8d2307aa 0x10e423e8b5e8f2f 0xf641ea81250a06 0x4a40d48cde8873) (w 0x368c2508b410cfa 0xf541ec87970872 0x230221cc0390b2a 0x1cd418c873306a2)) (q (w 0x3dfc04e8933059a 0x2574806823f12fe 0x318c6598a0d0a06 0x147c58a833b0ef6) (w 0x38e40928f831202 0x11f609284390072 0x210439a88c10e65 0x24cc04e835112fe))) (q (q (w 0x87418c82c91abe 0x34845b38901141a 0x3c8c4ae823f0492 0x2c543bd85031f62) (w 0xf6469181250a3e 0x49421c847d1c72 0xbec5e944398072 0x3f6c0b586e288fb)) (q (w 0x11e41e483788b2b 0x3e244068fe88793 0x14147f485950a3e 0x38e421c80390a3e) (w 0x147c4544039824a 0x10e41ec8e391e56 0x3f1201cc1250072 0x2784339443996c2)))) (q (q (q (w 0x10e4776842f0ebe 0x10a401c851f1966 0x1d465e812a8853 0x49c60c8e328257) (w 0x3d9a21cc039024a 0x17c09584391dd2 0x1414217875f1f12 0xe44ef80850a06)) (q (w 0x365a095c8c90852 0x206c4aa442980a6 0x265c47c8913107a 0x16be2d789188873) (w 0x338a3afcf6d1325 0x38e428f86730af2 0xf641ea8039024a 0x3f644f047978256))) (q (q (w 0x19cc64a80a5010e 0x21e054851f17e2 0x368c27d8429042d 0x92c1248b3889f7) (w 0x140408f805f042e 0x13ec0528a550136 0x3432380870292 0x15543cb80130152)) (q (w 0xe4092854f0aa6 0x21a052c12b07b2 0x38e4009851f0fca 0x4ac1ec80a50f2e) (w 0xb1a01cc039024a 0xc62043c38b03a2 0x1ecc01c40a584d2 0xfe43414039824a)))))) (q (q (q (q (q (w 0x4ae1e4850a824b 0xed20a4c1cf1b51 0x2e8a07fc3b901fe 0x13f450143b98072) (w 0x16f45ad43c993da 0x13ee01c89bc87f3 0x1b946e28ad51219 0x3f0c58189710f0a)) (q (w 0x22044798bad17de 0x14064a789251736 0x14043cbc2e51bd5 0x1ece4408e3e8a03) (w 0x59c2a785011275 0x140601c83b90812 0x3f94808901d2015 0x14043cb85351102))) (q (q (w 0xe40b3854f0812 0x59c2a787b30772 0xe47a480390772 0x1e5e5ef89548a03) (w 0x1ece49d8fc312e1 0x2ae42cd84011515 0x1bac2d9826f04ca 0x19041dc8167175e)) (q (w 0x2d72200c0390a02 0x140601c84011a16 0xdf419a83c90d81 0x13ec3958b5d0dd2) (w 0x10042a780390a02 0x59c3768d088793 0x14cc01c84010792 0xf2601c85530aaa)))) (q (q (q (w 0x271a200c3250e05 0x150465444fb859e 0x192c1e484b88a03 0x12e601c83b902ce) (w 0x15064388c531235 0x15044d885af132d 0x154e27f892a8a9f 0x15562f682810cc9)) (q (w 0x28522d7c0bf0125 0x187c1068b010fba 0x17b4332472b8bce 0x4ec6ad42838506) (w 0x1f762ba88308f73 0x9a3f2c58712d1 0x49c1bc4027819a 0xde62cc8cd8819b))) (q (q (w 0x4aa2ccca2b1b89 0x2d643218a1702d6 0xf2437286e102ce 0x14ca406c0390772) (w 0xf243728ac50972 0x12e601c83b902ce 0x142c2258ad51b05 0x2d6432188191cfa)) (q (w 0x5ac406803902ce 0xee437286e10972 0xe46bd43b98792 0x34d478c40398772) (w 0xf262dd8af68773 0x3f3225cc4c90ea1 0x192c36e46438c82 0x22a61c286e0901b))))) (q (q (q (q (w 0x2402464c3df180d 0x1be47e549c5859a 0x265a4e3ce390072 0x271c5d149df8d16) (w 0x27b601c8e4c938f 0x26fc501ca470d91 0x283601c868b209a 0x132450bcd331081)) (q (w 0x2a2e7d888f894ab 0x147c50682d50d16 0x21845014a0d9396 0xe43458e1f209a) (w 0x3e8a55cca0d0a3e 0x147c55c82d50d16 0x3bfc29a89ed141a 0x24ac16a8a8a941b))) (q (q (w 0x25dc5838a8a9573 0xf547794ad7937e 0x136c631857518c2 0x207c4168ad707e2) (w 0x26744ca892b15fa 0x14d401c8a0d0b56 0x16ae5d189df0a3e 0x1a62506cad71255)) (q (w 0x387c43088f905aa 0x207c4168aa1141a 0x1a2c4ca892b15fa 0x147c4e1853513da) (w 0x38e42d58ba313be 0x25fc52a8b068b57 0x3ec459c89011a06 0x110c2c0819d068a)))) (q (q (q (w 0x179c49986630912 0x2d5440f882d0f9a 0x20743ef8d291042 0x110e24b861b15fa) (w 0x15d463080951775 0x16742a684db147a 0x3ec4583890093db 0x110c4f6897f14aa)) (q (w 0x207c416893309de 0x26c429a8afd0a3e 0x26644d580391372 0x12241e084228887) (w 0x200470e822b050e 0x2ec460f866304a6 0x2c6c2f389c31346 0x34a44108b55103e))) (q (q (w 0x2bf440e87df142a 0xa1e4d8861b1332 0x13bc14384431745 0x26e429a89330736) (w 0x16ac4db89ab0072 0xe47074287938e 0x110e01c86f88847 0x2a843458ab90d31)) (q (w 0x2d9a2d5cafd103e 0x16ac7298c631abe 0x16ae28f85030d16 0x2bf440f882d15ad) (w 0x16ac4e189d71ca6 0x108c143851f0d16 0x16ae34589948847 0xeb469244238846))))))))) (q (q (q (q (q (q (q (q (w 0x3c8c73982491efa 0x33c4630844d1e56 0x140c3a184430992 0x108c4e544438a3e) (w 0x38e44ef82870886 0x110e01c893e8847 0x19c654f86710d85 0x26445f185131621)) (q (w 0x92402f4743895a 0x271e1508d25015e 0x27b61a286f10d7d 0xb2c0dc8a091641) (w 0x13ac6d081089413 0x31ba084c0af05f2 0x37a13cc27906aa 0x38e2506c3f7002a))) (q (q (w 0x71c1004a5594ee 0xde01b80df034e 0x77c03c80751419 0xd0c70d805e8403) (w 0x105c20a818308a6 0x283617d80431796 0xa2c1018abd0765 0x77a54fc07900ea)) (q (w 0x2a7c10183b3057a 0x13b42748ba283bf 0x7341458202953f 0xd0c7e9805e9573) (w 0x2ac20b841508a6 0x6040378bcb07d6 0x72454f80c702de 0x31e2de82fb0086)))) (q (q (q (w 0xfbc50680ad1edd 0x16f455c80c718ea 0x31e54f82fb0086 0xd0c02f828d03bd) (w 0x34f20e4c7a707a6 0x28fc007803707da 0x3eaa0efc017034e 0xfa463a80df0516)) (q (w 0x1e9c0e4841507ce 0x28c05580f503be 0x2a7c17d8043015a 0x12f480240df818e) (w 0x72c10080cb07d2 0xa2c69c8203034e 0x283406382fb0086 0xf645ae40f5953e))) (q (q (w 0x29dc10281ab00be 0xdc20c80130192 0x31d41f683e708e6 0x28340c18a9701ea) (w 0xbec02180df1796 0x2e8a01bc0c7153e 0x2a7c0c08aaf152e 0xd1471e4037806e)) (q (w 0x17145d140c7834e 0x3b7a01bc0370193 0x2b42538fb108b2 0x26aa01bca9f006e) (w 0x37e4d889a313d6 0xbec05581831795 0x60e22e852c81eb 0x123c75184550d85))))) (q (q (q (q (w 0xf4c20a84110b86 0xa340648d388393 0xd140e4805f0356 0x2b407a80c70012) (w 0xbec01b81050146 0x1bc45d140c98086 0x44145834501fe 0x2423e818107ce)) (q (w 0x28c05680f5018e 0x10c17d8037020a 0x2af469b8ba281ff 0xf9c008828b01fe) (w 0x31c004847d0302 0x41405180ad01ea 0x32401b804305f6 0x157401c8562818f))) (q (q (w 0x3d634789848193 0x41405680c71af5 0x2a7c01b804305f6 0x31e0b880c8806f) (w 0x3d3a07fd04d1d65 0x13ac07b41058b3a 0x7261ec84aa8303 0x326405686bb192a)) (q (w 0x6043d280f70397 0x14c6e640f79e96 0x263c28789708303 0x143c4c241df977e) (w 0x23c2d7420192ce 0x2f743c9800507c6 0xf0427887030e3a 0x285444a818d0456)))) (q (q (q (w 0x159441685150a22 0x14540bd408f88ca 0x80e80c893682f7 0x3342102c5f711c9) (w 0x35da115c0bd09a2 0x17a145c70d1da2 0x3a44365428d9d72 0x20044a142fb972a)) (q (w 0x30221e9c9471282 0x1e143b4888d181e 0x2a5a1f5c78114a2 0x14e449443ef89ba) (w 0x26ec40986c888a7 0x11f62e08a5688e7 0xab22aec3290d69 0x2c3c4a845639b26))) (q (q (w 0xd7c4a945af91ea 0x1a4c4b245f79252 0x17bc4c448e5930a 0x26ea506c985131e) (w 0x2ee449a489d913a 0x30ec6c98e90947f 0x2af61a883191573 0xc7c18c816b197d)) (q (w 0x2bc656d8d7a95af 0x2d2a581d00f11e5 0x24dc4948ad30a1e 0x4064492817f2032) (w 0x2d762878b10962b 0x24ec4908939127e 0x2c547f34b5f927a 0x2f8c71f8b5f1ebe)))))) (q (q (q (q (q (w 0x22046bd8b4f1606 0x417258ac5b3146a 0x1afc54a8d35028e 0x35ec3778d130676) (w 0x2d2c4684b15962a 0x24ac4ce8b4b8a72 0x26125afc17f0d26 0x2d7e5af8b618d26)) (q (w 0x24944b98b4b12c9 0x3f9c581817f16be 0x2d3c2d99015146a 0x2c546bd8cc50992) (w 0x2c563778dc09607 0x1fa25a5c50d1af6 0x2d2a3f4c5750ae6 0x15d45484b5f89ce))) (q (q (w 0x2da62b98b710152 0x2ebe2868b4b16be 0x3a9c0378ecd0a0d 0xf542b885751d6a) (w 0x2d7c25284a30152 0x1b32283c50d1696 0x23dc4a985f70ec6 0x2f8c4c8892912ea)) (q (w 0x28d42898baf0a0e 0x2d7c63882f90b66 0x1da40f382b28a0f 0x1ccc40f83a501e2) (w 0x134405e8ac70f02 0xd7c72b8981151e 0x24d45b489bb02fe 0x141c481891d12be)))) (q (q (q (w 0x2d7c63882c905f2 0x2d2c58a85b3146a 0xd7438c42b38a1a 0x2a3e28980f48a0f) (w 0xace5a58dcf0565 0x25ca58ac7630ea9 0x1d8c4354b4b918a 0x40625afc93d0ec7)) (q (w 0x145c481895f1cae 0x23143a587b31e1e 0xbdc56d8a570992 0x16cc51a82b318da) (w 0x26ec72b8b148a2f 0x231420481de8e97 0xacc17b8adb0a2e 0xacc17b8adb203e))) (q (q (w 0x145c2758d7a8a2f 0xbdc56d85b314ae 0x13746bd45178566 0xbdc52b8adb0a2e) (w 0x31fa159c5b30566 0xb94578451782de 0xacc172882f0566 0x1ece62589408567)) (q (w 0x1d2e4af874b1269 0x240a55fcabf0ea9 0x3fb44ac474b8e96 0x26ec29c898e95e3) (w 0x10061938400962b 0x35ea5b4c20d0615 0x2ce256dcadb105e 0x8ac47c45db8bb6))))) (q (q (q (q (w 0x2ee602c8530975f 0x129c2528ce908b2 0x176e00980a90bb6 0xe9a5ddcbff1045) (w 0x24a25dfc17d026e 0x14fc29b89370072 0x232c01c88e69797 0x2f7e1778f9897a7)) (q (w 0xa9469a84a10a59 0x17646f84bef88b2 0x19f4326831f1da6 0x1a3c4c74bff9a46) (w 0x30140b2882a980f 0x2c0a415c2f91676 0x2c0e56d82b305ca 0x60a59dc3511ff1))) (q (q (w 0x303e52989ed1722 0x1e0452886cd1c99 0x1d2e3a589809833 0x2a42b985750f75) (w 0x121c55f88ac9877 0x1144eb8b270a6a 0x26ec4af893505ee 0x137435489030a1a)) (q (w 0x176c3dd4abf8e96 0x176e26e8d230af2 0x1dac6ed89fb1f59 0x6e47a18edd0a6a) (w 0x2c9e48e85a3126a 0x310e253845916e1 0x15dc2ed87bb0152 0x266c72f8b270af2)))) (q (q (q (w 0x176e3a589a509ba 0x153463c8ed318e9 0x2c9e25f84c30aa2 0x312e17b847d1d2d) (w 0x1292629c6f71865 0x314c2d98abf1876 0x35ec3a58c4b0bb6 0x1d2e17b8ada8bb7)) (q (w 0xe9255fc59f1dc5 0x41a61dc7690f0a 0x340128c751a96 0xe6c2648011001e) (w 0x28b426887f8820f 0x44006803b18ea 0x41c3d78533001e 0x260048ebe820f))) (q (q (w 0x3c00681071842 0xbe43d741078022 0xec51687f909a2 0x3c006810718ea) (w 0x41e38785330022 0x22625c4e71669 0x26008800f001a 0x1bac7168dbf0f75)) (q (w 0x14cc008800f001a 0x405c012816298db 0x4429984eb1522 0x100a0b1c00d001e) (w 0x14cc27581630b82 0x405c3b18d0482c7 0x31b470280091842 0x33b43fc81630f5e))))))) (q (q (q (q (q (q (w 0x3400780110a66 0x58e29b8b108013 0x340078ced19c9 0x1f1a201cee30022) (w 0x16244ea85339452 0x152440f882d0962 0x6c63a8a1d0d92 0x340088107006a)) (q (w 0x1fe41ef853f001e 0x1b2440f8b1b0806 0x100c3fc8e050a7e 0xd62dc86528037) (w 0x32ac00c8abf0035 0x3c0088009006a 0xd46558621001a 0x4400480191c0a))) (q (q (w 0x2dba00cc00f001a 0x9463e84110c06 0x3664680401b8076 0x6c68884950942) (w 0x1eec3728b590ca2 0x100c06480091c5a 0x3c00685830032 0x2c44299401b8022)) (q (w 0x14dc0838c75143a 0x13b43d784030ff2 0x3427387f30a1e 0xe43bc800f0022) (w 0x139c67240358032 0x3c00687990036 0x29ac610401b8022 0x32ac2dc8fa1006a)))) (q (q (q (w 0xec01280190036 0x240078011001a 0x335c2a18b0a8013 0x3e0dc8aca801b) (w 0x1c3a008c9e10d85 0x16a42c440198012 0x6e0dc880313f6 0x259a012c6191ea1)) (q (w 0xd2c35f4035976e 0x33c20384c48077 0x33e80a84e51056 0x350c6a28d0d0011) (w 0x91414941078dda 0xdfc1be8cf30776 0x1b840a68b928807 0x3772201c403076e))) (q (q (w 0xd1452984030dca 0x100e37282f313da 0x30c2203c2e51245 0x2bf436489590ae2) (w 0x2f847d0449592b6 0xfc42dc89d709cb 0x65c3b0453389ba 0x28a4542831f105e)) (q (w 0x248c059810b05ca 0x1d241158cd709ea 0x14e440f881d105a 0x1bbc24a454989a2) (w 0x125637886e512c2 0x15246a6822b1245 0x152640f882d09ce 0xe4c14f82e5072d))))) (q (q (q (q (w 0x3b4c18d83ef1612 0x15240858951063e 0x125440e874909ea 0x25844788fe70a72) (w 0x125619d86f10dca 0x248c41385351535 0x14cc4e389e105ca 0x34645b8845b015e)) (q (w 0x2584377833b09ba 0x147c3bd86f10dca 0x2a6c2034549808a 0x116c3f489e1138e) (w 0x318467880a9015e 0x1bc437289610676 0x14fc273851f0ef6 0x3f9c3cb854912a2))) (q (q (w 0x1bc437289610dde 0x116c27384a2880f 0x1dec20382f7138e 0xcec3788fe70a3e) (w 0x5ac1128d2a880f 0x180c644812d00ea 0xa844e380a9015e 0xcec17b8e611d72)) (q (w 0x16a66da8d2a8a93 0xa8441a8b09015e 0x2a6a329c33b053e 0x14e437789e10f6a) (w 0x1c3e37886e512c2 0x19f43b0c5790051 0x16c02c8b91015e 0x1de450d870e8ef3)))) (q (q (q (w 0x194c172869f1246 0x14343bd85490f2e 0x3f9c2038953092a 0x3cc2203c6f10dde) (w 0x255420382f9192e 0x265a203c6f10676 0xe0c09640f781ee 0x125619d8d2b063e)) (q (w 0x353c2a4c5770449 0x8ec0c98fc11612 0x325c20480a3092a 0xbe415080ab053e) (w 0xcec2d444958676 0x1c403780088b53 0xe5c18d465380e6 0x1522387c12d1da6))) (q (q (w 0x1b9424a870f00ea 0x64c329823b0de2 0x325c20480ab0b52 0xbe415080a3053e) (w 0x117436044958676 0x8ec02f84950d7e 0x102405580a30b52 0xbe464b829f0542)) (q (w 0x64c67444958676 0x340402f83b902a2 0x1b0422e8cef047e 0x33a22a4c33b0d7e) (w 0x36623bcc05902a2 0x307402f8c89012e 0x1b0422e80130ef2 0x1a23ccc33b0d7e)))))) (q (q (q (q (q (w 0x152401c87af8a3e 0x152619d86c10f32 0x8ec3bc80b119d1 0x339a0c9c3b90326) (w 0x1a7c38780770796 0xa7c5f7865305ca 0x149c11d8219008a 0x64c68085291b72)) (q (w 0x125419d87af19de 0x152437786e50de2 0x247c59589a68327 0x14d47318937136a) (w 0x3e848208a1907ba 0xe5c03c8be90902 0x1a7c0938c7919e2 0x101c02282e50d3a))) (q (q (w 0x271c695831f0b52 0x164302823f1b72 0x1bc424a833b00ba 0x17942a486ef0dca) (w 0x19321dcc1930ef6 0x1c3e25184a508b6 0x27823bcc4e719e1 0x33ec4f04799815e)) (q (w 0x1eee22d84a28f6b 0x1dec37787b50c1e 0xee40c984e70a92 0x9240ca80288773) (w 0x25a45a8892c8f6b 0x1645ff47c792f2 0xbdc3da8f1900b6 0xee40c9877b0676)))) (q (q (q (w 0x23ec3e389a68fd3 0x9445a8900e8f8f 0x2eb4310800c8fe7 0x1fcc4b2896d124a) (w 0x26445ae89048fe7 0x38fc3f9893712e6 0x260a3e3c7c717c6 0x2bfa3f9c97d2042)) (q (w 0x26143fcc8230f8a 0x188411a86d112ce 0x25b43fc8cd49057 0x1fcc2af882b1316) (w 0x176418f47f397c6 0xa840588e9b1722 0x64c3bd83b90fd2 0x152437784950676))) (q (q (w 0x1cfc51983e48163 0x13cc23281150782 0x143c57f8c2909ea 0x37ec48641158a32) (w 0x2eb44b48dc5124a 0x2cc08a88f312da 0x1f1438884af0962 0x208c412882d0e92)) (q (w 0x45666a881f103a 0xa7c1508b092089 0x24a417282bd1bf6 0x23dc4b2898716a2) (w 0x64e71f8305022a 0x24bc15ec4d11621 0x371447c43b991fa 0x244228cc8d508cb))))) (q (q (q (q (w 0x1d24388851909ea 0x1fa661e881d104a 0x1fa447f82bd1261 0x1e421b85e30772) (w 0x42c091850d072e 0x8ec5a084a515ae 0xb9434f805d0492 0x2ce41508ce905ee)) (q (w 0xaf600a80130152 0x23dc4b28b511251 0x321208ace3f022a 0x45417282a10326) (w 0x2f8c0468305057a 0x25c5d48ce8822b 0x2c4009833b151a 0x3e241d48c1a8327))) (q (q (w 0x1a43d789f50baa 0x4c2a486e50de2 0x2c4215ec0b1002a 0x1a7c49b84a50a1a) (w 0x134405482a105ca 0x454482899d1c0e 0xcec203819306a2 0x2c437786f1092a)) (q (w 0x152437282bd17c6 0xea617282a0822b 0x17564bd88d5121d 0x2a4150857105ee) (w 0x64c4bb83511ebe 0x25f44a8898312f2 0x1b94378833b022a 0x45605885490dde)))) (q (q (q (w 0xc7c03c80991171 0xe4c5e68b09072e 0x2a459c84dd07de 0x152437286f10676) (w 0x2660c980b1057a 0x17402c852d0439 0x2c4009833b19d2 0x14b43bd4393857a)) (q (w 0x22923d7c05d047e 0xc7c3d78f650ae2 0x2641c98e9b014e 0xaf400984950676) (w 0x1eba08ac1150162 0xcec18f8f6500b2 0x239465889b480b3 0x207c2c7858b0cb6))) (q (q (w 0x1eb4416874913f6 0xf743f984af0f52 0x28a46ab81af090a 0x38fc7af87c701a2) (w 0x3462c18be30ab6 0x3441728b9f1da9 0x113c22a85830bbe 0x143418f87af00be)) (q (w 0x16405389e10ef6 0xe4c04a80131d36 0x454203819306a2 0x1b9437780b1057a) (w 0x1f1e19d84950a92 0x2f1c3f4c4e10981 0x177c06887c7072e 0x1dec286844f08aa)))))))) (q (q (q (q (q (q (w 0x1643d7805f13c2 0x29c04a831f1da6 0x125419d83931d36 0x4c37786e50de2) (w 0x101c08a82bd0162 0x1660c983510a92 0x120404ac079072d 0x17425387710246)) (q (w 0xb9468e869d0d3e 0x2a404c82a119d2 0x4542c1819300b2 0x1b9437780b10026) (w 0x16619d85490de2 0x120403b812f1d51 0x36640d4869d0ca6 0x3474680852907aa))) (q (q (w 0xa9463084a5094e 0x26664c80590542 0x34c47908b4705f5 0x1afc60e85e50bba) (w 0x21342ce869d090e 0xbcc17b8d1d082a 0x29e1ea858300b2 0x2d542f3902f1551)) (q (w 0x207c4108af11636 0x34c479082fb1582 0x121c2bb85dd2082 0xecc20a884d0b3a) (w 0xa7c75c8ded008a 0x2f8c2868d01014e 0xf541f38cf10946 0x160c04c80af1932)))) (q (q (q (w 0x2c602c8c5f00f2 0x340402f87bb0d85 0x3fc42cf866281a3 0x208446e876916aa) (w 0x160c442833f103e 0x64e79089b4822b 0x64c7318bb50229 0x17943028be32082)) (q (w 0x1b0436188b10d3a 0x2e8408a42fb8b06 0x181482081931cc6 0x93208ac5830bca) (w 0x12845f181150336 0xbcc14b82fb0a3e 0x398402281a9053e 0x16403c80b10ca6))) (q (q (w 0x2bc06880a91932 0x1b02058c5830132 0x104420b84a10d3a 0x6a41fb8045053e) (w 0x45664c80171cc2 0x45432983cb014d 0x2bc068805d0532 0x29e2c180990152)) (q (w 0x3ae402283cb1099 0xa6408a8653014e 0x34402e80a91932 0x29e2c18099015e) (w 0x1dc0c28e790161 0x16404c80af014e 0x296204ccc990b06 0x120c37040a785e6))))) (q (q (q (q (w 0x2054058ce310dbe 0x11746808d990942 0x231435f86c1008a 0x16404c86e51e4a) (w 0x250204ccc990b06 0x4564bb89552036 0x620c9cf9512d9 0x167c4964297871a)) (q (w 0x249a17dc9311256 0x15a21c9c93719f2 0x97436643e7899e 0x368c7e4425d8d92) (w 0x15642ab801887ef 0xe340a48018880f 0xe44a941498716 0x63450a449592c2))) (q (q (w 0x150c4258cd48a93 0x335451c8cd68bbf 0x1dc61718c048ca7 0x1ebe17282f30229) (w 0x15641f883f90031 0x16b448e43f98aae 0x16b448845599336 0x16b447547bb930a)) (q (w 0x1bb452547c791f2 0x24b457088fa8fe7 0x25da3fcc94312ae 0x133608a88f9099a) (w 0xec62e383b10831 0x18ee31e863b0031 0x222231ec11b0a11 0x25244bf85431756)))) (q (q (q (w 0x26e4480898d1266 0x1cc0388018902b 0x2f6c1a1828c80e3 0x1bc038407385de) (w 0x1c62ba857300df 0x1cc22d845d1f12 0xd0e3458984851b 0x2922415c61b1361)) (q (w 0x414c5d148358de2 0xfc4263428d851a 0x25fc006898c9097 0x1d45eb48859372) (w 0x22e61b98018914b 0x214a4c8c3730631 0x14e44c240218042 0x9240144a1b933a))) (q (q (w 0x292e0b786e2943b 0x2a46482861b11f9 0x184625284290c21 0xc7a54dc3d5081d) (w 0x52c0c24abf8442 0x1d40b78f628297 0x2532585c2e51052 0x258449b891f16fa)) (q (w 0x11cc4d24b2b934e 0x2144fa806e88e7 0x27d671f8b10810b 0x14ae20480590a55) (w 0x2c461c483870031 0x33e259ccb910d7d 0x5ac1cb4b518c42 0x28a25aec31f0632)))))) (q (q (q (q (q (w 0x276401d4b6f8166 0x1b9429c897293b3 0x9cc202859a9757 0x5bc0d583951996) (w 0x37ec6ff81cf00da 0x1b656d88810b8a 0xe52202d0071695 0x29625a5c07700f2)) (q (w 0xe046604a5985fe 0x129422c84a6975b 0x625dbcd230536 0x1b7436f8b7502e6) (w 0x13741f684c296eb 0xdc400c8e9b18f2 0xc644c8831f06de 0xcbc1798b090542))) (q (q (w 0x3b546bf4a139426 0x3a6c09684dd0a9a 0x13025f4c0970286 0x2ffe2ab8d450d3e) (w 0x2d740b58c790032 0xe5a610c319063e 0x1fa21cbc07717fe 0xc6c1cb801902e6)) (q (w 0x15dc03787a7012e 0x30845848221054a 0x62110ca1305ca 0xc6418f816b17d2) (w 0x88414f82a11612 0x28642bc8ea68443 0x25c74d84dd0aee 0xc641c08c79070e)))) (q (q (q (w 0x85a1cbced3043e 0x15dc6c8805d086e 0x15e42618029143a 0x102421b47e980f2) (w 0x15dc26e805d042e 0x15e43f48029143a 0x31e41cb82a50542 0x3b4c18c838104e6)) (q (w 0x88210bc079043e 0x2c8210bc2170ae2 0x1dc04a422193fa 0x188c7cd8662812b) (w 0x1c1c06742738b3e 0x33e1768c0517a2 0xe5e31a86370031 0x1bda204c4d10e85))) (q (q (w 0x18d635486a70b7e 0xbdc5cf90292025 0x24944a78b7d121a 0x185c10385e28c6f) (w 0xc8c2d18b210616 0x113c56a86bf121a 0x23444b98ad10dca 0x1da43a389fb103e)) (q (w 0x2e6c31b87670ed6 0x59c4b28969124a 0x16449d89670ae2 0x35ec30189ed129e) (w 0x8d452f800c8e0f 0x3d7c4b983590c42 0x25b426486e51756 0x2a046a68ad5173e))))) (q (q (q (q (w 0x253c3838ed505ca 0x259c02c89ed1276 0x15c40b3896512d2 0x2d4a11acd7b0c06) (w 0x2b6466e4707968e 0x243417b8b9f12c6 0x2d543e2866b050a 0x14345a988211046)) (q (w 0x8d402c86731276 0x1bbc4b686e512e6 0x13ca3a1c6f1129e 0x2e7c80947e99756) (w 0x371448682f700da 0x24ec1ac888111e6 0x2a8a52fc973129e 0x4441e0854b18d6))) (q (q (w 0x315c27a87e90226 0x25a43f289651756 0x1c444b38a5f02ce 0x1da458d874916aa) (w 0x207c40e8821104a 0x19cc49d850d16a6 0x1d0c244848b00b2 0x8d442388c3110e)) (q (w 0x1bbc4b686e512e6 0x2cca3a1c6f1129e 0x1bc4372805914be 0x207c3b486ef12da) (w 0x1b243f2c8250e22 0x1b944b989651756 0x1f945a947e98e86 0x1d0c3f480691276)))) (q (q (w 0x1bc44a786e512e6 0x57c05d88f280d3 0x152c4b18d3702f2 0x199460f8b9f04ee) (w 0x9cc17b8bab035e 0x24344b28acd0b3e 0x297c5cb816712d2 0x1da458d8b550e22)) (q (w 0x2d4c40f8821104a 0x4d44b380591276 0x221c03485e513c2 0x1b944b988471186) (w 0x1bc44a786ef12da 0xd3 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1677910021),(2,14647012050793696116740),(3,140754468831429),(4,136903023509662),(5,7464694291124311021026320511852591),(6,4685968440714922221590),(7,38387453520365542636445737),(8,1139539913106489500),(12,13825851550),(13,13909390027611965939753),(15,1261091464453488645),(16,195720318353413),(17,767598993767958985974502326310),(18,111225344855154132972478505),(19,122060220391577),(20,94569275629730),(21,96718677764131257345040425),(26,1053958868621434964),(27,12953395353),(28,2089179),(29,140754468831405),(31,17716936713),(32,17717067785),(34,11275534473),(40,15089778950057228369924),(41,15906611389),(42,15975389310328519335961),(43,1765472632016846924),(44,16980582587),(47,13691617436),(51,14351918195407746891782),(52,77682819084266735567487060),(53,126458200178887),(54,5152348603290376774084984665727145),(55,13020446866),(56,1892498),(57,117111680147625),(61,6490965355116636272063490575269944),(66,8670969634721742938274),(67,1148518522038804630),(68,11437553330685716389913),(69,12618144951954359705625),(71,11623760832073026240460198493763882310267426529509857911708633974007971844),(72,12617996333166656446483),(73,1896029738250698771),(74,1144028117692047542),(76,5132066196406955870840578211496039),(79,1243039678521843730),(80,1243039678521868309),(82,855787295844196519),(83,139104932790465),(88,9445881497456609804470),(98,10256632915856673923090),(99,122609909481623),(100,122609909481630),(102,70730351788226114873680031),(103,76775976992457145435218073),(104,9335025395927151378588),(105,1049465171914481850),(108,819742003801809042),(109,963857191877664914),(110,963870386419859607),(111,886440030384639507981885308966),(114,15089787958356128956422),(119,84630378686081857726087176),(122,14630756442),(123,136905305038960),(124,990909029164458135),(125,9187523510828929810600),(127,115461787800179096549769316),(128,129758010237125),(130,136901479833705),(131,1148554809949479105),(132,1121513415740956808),(138,529896372116492793978941063256),(146,72846562344937562287153328),(149,1053964373293850778),(152,9335034398176925941915),(157,11806208975238511067165),(159,129660688624812113319378964),(160,10805797016),(164,9408884439711833579689),(165,101165875576984),(175,1072084487135500449676905406486),(177,27808651554922486483574809),(179,136904634491092),(187,2292112845403273377191477546893316),(189,12986931216290182045721),(192,1153060607660564669),(193,1067474622353146012),(194,88521290514584),(195,105563922088092),(196,349852647387942753031700115698405355077790),(199,264949695960984680731255267350),(201,8855491114249071943764),(207,12617973923),(208,732891939054790170753278222374),(209,188180185631299740482142339076),(214,116561924366530),(223,13208364209916567019555),(225,10846928735012546469922),(226,71938096822548198619160739),(228,990910679573176468),(229,9482766001496129183897),(235,1121528813937238199),(236,819750800968704162),(237,1035923583082487970),(238,873799494055248023),(239,138553096568925),(247,573066081850701901132260924682485511692296),(252,101716705083529),(256,119860995326045),(257,5152182687586455868213941833785369),(258,117269973957727574904930308),(264,1342104578082299938),(267,75264303209102596143120536),(270,1139531665695416468),(272,11474370266987869167657),(273,1058450378587398298),(277,1540281106178695193),(280,11806407135271382786080),(282,1121525514060275796),(283,128452316392185424108691497),(284,7084405511049885106344),(286,1053964920901877919),(296,12214509622),(297,15680241428791552679983),(300,1396146674501804054),(301,1148557008100188353),(302,210015244501039),(303,130870278536229392593797158),(304,9445602263834016809135),(316,11806208973588639588377),(317,500914421684394363038656385310789378031620),(319,117658147291287),(321,111225344864161332294328365),(323,74962256307227312466083964),(325,4746559272449313045757337442959398),(326,1139541013356355753),(328,864788446912544936),(329,1080961229026328744),(330,594281343638898662748470952072),(331,1148531167496429742),(332,131955422773452),(334,16644571200),(339,115461049885357061880930398),(341,136902151209108),(345,136905372786781),(346,11437553315291882373142),(350,139104932815035),(354,140754200231993),(361,864791195288543289),(381,1080990366620786742),(398,995399983804268701),(405,307032101584110996091390001156),(409,112163139592379),(412,106115422937245),(415,1080992568865448047),(417,14630723674),(419,139104932815041),(423,767599597861852779397077336086),(429,96718234826095758131191840),(430,7890624882221308542132586534797318),(434,118477608298068373619736582),(437,118479416146543790858043398),(438,19647258443769187041361961),(443,100616321048724),(444,9408915964910835785887),(455,1148554810352263390),(456,1144019871287689398),(457,115461787683056913834795062),(459,132507192090782),(460,4464621008333893345305),(463,51678850119890345214028824538713088041),(468,136901815623828),(471,1139516821415927965),(472,5030631862445860309283409430380680),(476,579410950118638065931665465409),(479,178126521458757),(482,119860593516741),(484,140754200354985),(488,1720444883825385534),(489,108207716328594869120974906),(493,7896062248093343768728),(495,13208364209916567281731),(497,1468220762757849154),(498,1468229558850871362),(499,12987052815129657401376),(501,53340324183239657943196312268735709239),(503,136903627808937),(507,8080633282069242790060),(508,9408911461311745548457),(510,8117553799512148492474),(512,118779765975004035110010884),(513,9408979025202901426344),(514,139654688219262),(515,140202699579566),(516,628939431063284681300123246617),(529,614090803668788126025115467897),(532,130306960367764),(536,1144046254197366884),(540,96722920871109212194504764),(545,140200215527482),(549,16107839691),(553,981884782848499766),(562,96719673888330479517024297),(563,210015244394575),(564,1139543212782231652),(568,108207716049329909171789894),(569,115461787854225593565413470),(571,623994323983120696275337805948),(574,136905372663977),(576,594281345040995349531188568200),(582,1513271052884099148),(585,968380583385440407),(586,105561572720704),(588,106115422945444),(601,468430992001654791),(602,103366625961301252495564825),(604,140754200354905),(614,529896372116492793978941063253),(618,136353804877913),(626,8855482113104178364552),(637,819747499278868537),(639,864793389747920951),(640,1540279456911253535),(643,3456721686499710374985483809723621700668538884),(651,1121496923670569111),(652,792327569009770692152431984681),(661,136904030453947),(663,14228570166),(665,9187559539625948782728),(670,12988048107348435787808),(672,136350717059177),(676,109411956134739388330729507),(677,18776927656597554358921924727409786884),(679,136355549347945),(681,864793395251150911),(682,111225344864161332294164521),(684,1134999473396523113),(685,139652943790294),(686,14020088505352482988091),(687,17047388286),(689,767599598230850711266051678246),(710,1558296054712688666),(714,77077876491556762013655195),(716,13614206068893830946841),(722,38387859393793702656196664),(724,9335034388831546867858),(725,15704465514),(727,871574472272491419320879611990),(746,4746613736370875427732750191829054),(749,628949711471060333078961651836),(750,5152326321277028057713864044576872),(751,4685882870672667492414),(762,4612077867333056913433),(763,8043645207329901330495),(767,1058466322647072955),(773,138554573168874),(774,2535581008154782303482700324364329),(776,8855504637149629292692),(777,12617996333166656741407),(778,623994323245079793242580648048),(788,13208350699117684842537),(791,13208440771110232580175),(794,9372081033454244331704),(795,767598087811491059547358527547),(797,132507192058014),(798,990912328102043805),(801,1153061708514123951),(804,1148521271623278765),(806,112161730027669),(807,4464580491882179076121),(809,4685882870672667426838),(810,1135043461243666541),(823,207266465562718),(824,9335138000213634621628),(825,139104060408012),(827,1139543212514050236),(830,112162736734356),(832,9445818464106941358256),(834,9445818463006825767088),(853,140754200223913),(854,1153058408301600937),(871,14093884489946221781051),(877,1148554810352263352),(894,14351864145614343290884),(895,1153061707239121071),(896,14499438098204019703812),(897,14499483139698522718212),(898,14794631044877875544068),(899,314470926191660845254394257467),(900,58337681405931764070031520),(901,3383639),(902,4685954937063872380966),(903,8744747601617900372123),(904,3547457),(905,1544791853705510950),(907,3252489),(908,14315015698961427202052),(909,579387977797812130688010534940),(910,14610163604140780027908),(911,124825059142337090847719446),(912,14942204997467551956996),(913,3514711),(914,1058450378654703789),(915,1139541013624758459),(916,14610172612439680614406),(917,279806791481548300089664331817),(918,3514715),(919,3252501),(920,3186967),(922,84628054391829920510844948),(923,3449113),(925,3514649),(926,3547417),(930,2892123),(931,3416379),(932,3416411),(933,136905372786857),(934,3186983),(935,141304358969556),(936,140754200355032),(937,3449129),(938,1720444882952658999),(940,3547433),(941,3186987),(942,3219787),(943,93700237387198862721843259),(944,129204160364709),(945,572004985794387993),(946,140754603065407),(948,3449143),(951,3547447),(952,118210252169369),(953,1139516821147672730),(956,1139547609620979908),(957,139104060407995),(959,136903896244377),(965,314469112544483328403635109920),(966,12483272762),(970,140754468700353),(971,1080969474960334912),(972,1139541013624955029),(973,12349407380),(975,1747458233507364940),(976,533621239635708683153523776458716673605638),(978,140754200232089),(979,106663500767381),(981,14094393464882962882622),(983,616558823958490804481222754392),(985,792337844879291455847654563865),(986,15906177189),(988,435580206647277824011133123123935522635780),(989,981877085327663194),(994,3514721),(995,756688307866116120),(997,3416421),(998,3449189),(1000,108505261770028966407053353),(1002,14130777979743512600614),(1003,1914090321752154182),(1006,127005942415508),(1007,3416427),(1009,3481963),(1016,3023201),(1017,1148554809747972279),(1020,767592344675951105515920867415),(1023,36573732709034368734404633),(1024,13208440776058035019846),(1028,279807093712971693394382684192),(1029,1540282755446136857),(1030,1153061707843354799),(1031,3416445),(1032,34155954726159423440871465),(1033,9372081028500267327591),(1034,5152346123481363049529385952411736),(1036,1148557009375518942),(1037,11806208974138462511129),(1043,70730351788231613841064088),(1044,8486331036854419472534),(1045,9150665994297548857451),(1046,3449175),(1047,136904701550776),(1048,101166345371796),(1050,139104932921537),(1052,8486258940773246214184),(1054,864783495015989297),(1056,136353804386393),(1058,77380587467209850577829952),(1060,1153058408100077721),(1061,127008492937366),(1062,7969952820925654655112),(1064,968383334245130398),(1066,106115624296618),(1068,118761551593629),(1069,5152356031837970888818363579826270),(1070,119855156854877),(1072,83571004702809),(1074,77380587624847382743548010),(1076,131957099831405),(1077,1720444882482896951),(1078,819738699427684393),(1079,819747501359243321),(1080,136347026006057),(1082,7969952820926124441736),(1084,1544765462204956694),(1086,1004420374849577106),(1088,16711999641),(1090,628948501401533539093289041942),(1092,1720444882952609847),(1094,14094177265709348806750),(1096,76473413595262445197820052),(1098,13355951675504417628234),(1100,115461271264297046370148446),(1102,1144052859521712237),(1104,14094177263506634293307),(1106,128654337417375),(1108,1153061707239088311),(1110,12986931216839401283609),(1112,120960977592474),(1114,14130629349409930354713),(1116,927847638929727662),(1118,562164749229097569010686127702842412154884),(1120,15237402452140289875993),(1122,16711852201),(1124,3991983132060480004077042327381809062998048772),(1126,119861129543775),(1128,1720444882751332407),(1130,38387564218865824484016169),(1131,579425458483194352749970784356),(1132,1724930340235698198),(1134,475425196851569623211933753402),(1136,21103076649220553042591711637287256068),(1138,14631469146),(1140,94569275646117),(1224,869298094726267039),(1246,1736825),(1247,117655865163865),(1248,131956831363177),(1249,136355549855849),(1250,9150269673678358126647),(1251,8744716069821761413304),(1252,14094177263506634342494),(1253,12214804534),(1254,12885893184),(1255,34155364430348514710855705),(1256,14462598659850004201478),(1257,1582191371073917402547305542893572),(1258,2089303614319446410256819423412228),(1259,127008492937429),(1260,1153060605445734573),(1261,106115624296602),(1262,5111697114678801073203759654248513),(1263,16107118704),(1264,139104127639708),(1265,3383607),(1266,138553900974181),(1267,1697891148137685030),(1268,15121510078609214046209153087049875460),(1269,13208377722364784074790),(1270,139104932954305),(1271,11437445230550160171049),(1272,11437373172956122243097),(1273,8781650092566125297735),(1274,4340960587700764019582033874837529),(1275,8117553784117240520858),(1276,1148548761293119647),(1277,3481959),(1278,2941239),(1279,33249297426074484129325094),(1280,1148557009375445199),(1281,38387859380283453932765240),(1282,140754468577483),(1283,1148554810352296158),(1284,272378244514415684236087730212),(1285,41875428426496091896392134494203469925),(1286,1135035763588440154),(1287,1724948482110431254),(1288,1148554810352320734),(1289,9187446928742664175768),(1290,13355951676603929239594),(1291,9150575971239577952345),(1292,1121518367436087446),(1293,139652607279199),(1294,130303403532450),(1295,210015244632155),(1296,136904768684215),(1297,140754200363161),(1298,140754468831425),(1299,140204713017537),(1300,136901479940246),(1301,3023169),(1302,118211795796118),(1303,1558366973414039626),(1304,1720444882482847799),(1305,3252551),(1306,136905372795073),(1307,197370860912702),(1308,3137879),(1309,828762948092846230),(1310,127008023158934),(1311,1135035761172521014),(1312,1153058408301600951),(1313,1139547609419489463),(1314,1148557009039884481),(1315,1724945184716423224),(1316,140754200363201),(1317,1148548761762652311),(1318,1139547610493231287),(1319,83569595129889),(1320,3383679),(1321,140204712886465),(1322,136352395362452),(1323,136904768684201),(1324,1139547609419489433),(1325,100616656699542),(1326,139101912703165),(1327,53175408007322571046578527114407845972),(1328,106115624263830),(1329,125736255201705019729969207),(1330,210015244476478),(1331,140200686084250),(1332,140754200363223),(1333,140204444549313),(1334,210021687222334),(1335,1153058408234655928),(1336,1153061708312879291),(1337,1121523864994226360),(1338,968391031162069145),(1339,139101174431892),(1340,139104395894977),(1341,1153061708514517182),(1342,93700606277005850618298406),(1343,990910679573176515),(1345,3481897),(1346,136901949841558),(1347,1153060607593291933),(1348,139104395944129),(1349,120960574062616),(1350,139100973129882),(1351,14630756445),(1352,9371999915327724838936),(1353,11437553318590484504614),(1354,139104396091548),(1355,16711876777),(1356,1148554807130644630),(1357,8560262144832692601027),(1358,100616656683156),(1359,1777817),(1360,3449209),(1361,267897727131297790417200844082690896016707963490189316),(1362,16913317990),(1363,11474167581911202209817),(1364,886423103283045288725422334016),(1365,57491281268285738268900803298793144324),(1366,13208440772759499882534),(1367,117109331067033),(1368,11806208971939909074975),(1369,140754200232129),(1370,855785096552456355),(1371,140754200232119),(1372,1144019870952112191),(1373,117110606168217),(1374,9371810783939215573055),(1375,1058449279075770522),(1376,4685968442364458041376),(1377,767587509710524379051856429094),(1378,1153061707843354831),(1379,210015244443710),(1380,1148521271623344282),(1381,4685968424769855873062),(1382,13208440776058035019814),(1383,4685968426419123314726),(1385,14094132197271106232379),(1386,17181909161),(1387,76775607953990680858509482),(1389,136905372786872),(1390,8670974137770540777659),(1391,11437274092115052650518),(1392,11437373174605591011353),(1393,117110606332051),(1394,13872496536165005205529),(1395,140754199961753),(1396,136901815623844),(1397,115461271264300344905031774),(1398,14094456518567757906007),(1399,4685954937063872184382),(1400,1053947876122378273),(1401,1720444882751332411),(1402,9408767322481753350302),(1403,140754200363177),(1404,210019539738718),(1405,1139532766214004938),(1406,1720444884228071518),(1407,1585317102452645968),(1408,111225344864161882050142249),(1409,9372067518258322505896),(1410,1589853687898636375),(1411,12617996333166656675865),(1412,11476992165),(1413,9187514477238241476767),(1414,1544801199621603384),(1415,12986931216839938154521),(1416,140201558532283),(1417,127557309063304),(1418,1144052858447954015),(1419,2810167),(1420,14093884489946221731895),(1421,3449191),(1422,3137895),(1423,3137847),(1424,13208364209916567019561),(1425,1540297599121809430),(1426,136904768676024),(1427,542283027134247518169220956312),(1428,13208377722364784074822),(1429,767599599632848366691696312446),(1430,9187564043775398912153),(1431,140754200223897),(1432,1076489516310028442),(1434,136905372664001),(1435,74961259993875254596665493),(1436,9445872508402115510429),(1437,136901479096359),(1438,1148554808674230456),(1439,111225344855152482161532969),(1440,918837139931873428),(1441,117109331099801),(1442,3137905),(1444,2892119),(1445,1144028117692047546),(1446,33249297426092078463115334),(1447,139104932995291),(1448,14093884491596093415511),(1449,1720444884026400827),(1450,3481969),(1451,136904701313177),(1452,1148557009912447198),(1453,8781695141206178521257),(1454,76773873942032803559751850),(1455,64684394110170971496701977),(1456,14630469717),(1457,1139543212782231701),(1458,981904030073552986),(1459,128656686538949),(1460,11585037197538614534191),(1461,1153061706769293471),(1462,140754468700347),(1463,136901479940119),(1464,1121517267924459668),(1465,140754200436951),(1466,9445881516151394648251),(1467,140204444623063),(1468,140754200436905),(1469,11437274092115052650534),(1470,11437445232199628939305),(1471,69521056876091378421235864),(1472,1148554810352271576),(1473,9371950397727291424942),(1474,1157531219791372454),(1475,77380661380294631497326750),(1476,1076488965346123938),(1477,314470926191660845254394208311),(1478,1720444882482872351),(1479,1724912746170376218),(1480,131957302050973),(1481,122606352302232),(1482,14094177263506634424379),(1483,111225344864161881848815657),(1484,1040435979876753577),(1485,7822284278442500808763),(1486,136903694680233),(1487,136903627571369),(1488,972885280779018311),(1489,2031828),(1490,1144042963648503908),(1491,1720444883825385566),(1492,104466155413652),(1493,77682819084254083331874900),(1494,1058448729051619482),(1495,12618257548542382628919),(1496,38387564223372725263777840),(1497,855787295844130979),(1498,1044953869933224007),(1499,972894630185492665),(1500,1135028616763637933),(1501,1724930340504141904),(1502,16913170516),(1503,11806208971939439157275),(1504,12618144953603694714950),(1505,1067481766225600674),(1506,132507057873052),(1507,122608164495519),(1508,3088747),(1509,100061934182454),(1510,136901479956628),(1511,210019539738734),(1512,118209782268057),(1513,8456454161),(1514,12618117933655130562585),(1515,128654538793125),(1516,819747501359702073),(1517,117110941876381),(1518,279798931323641768027426439172),(1519,106115422855337),(1520,1044957723593662600),(1521,139652608213087),(1522,1153060608600146113),(1523,1153058408100274329),(1525,1153060608600088769),(1526,193520355442705),(1527,995415377638293668),(1528,1148557008972718273),(1529,228706942304350),(1530,11437553315291949621270),(1531,1148520721666203814),(1532,3137857),(1533,995415378645057725),(1534,571692156758394553084105021472792922603524),(1536,108203546810446375008264233),(1537,11806425149670160670745),(1539,138553095659610),(1540,93698835407597418945372182),(1541,569483248557709473859642834972),(1542,1153058409375523029),(1543,631425893781194106769271062721),(1544,3137851),(1545,14093884491596361588791),(1546,136903963353236),(1547,1139547609620979860),(1548,1445795135006425150),(1549,128657827389637),(1550,1153060608599883932),(1551,13577312605488242532429),(1553,6198790603742216781847),(1554,138550948175930),(1555,140754200354969),(1556,12986922207441593049119),(1557,864793391560163391),(1558,8855491103255029473344),(1559,1080992561953103972),(1560,8855473088856519991360),(1561,140754200355031),(1562,10920940896786378424337),(1563,127008022667414),(1564,1153058408234410137),(1565,11474167581911739138080),(1566,1720444884228071511),(1567,9150639029325103300719),(1568,4340911079168276204407043614244884),(1569,9187451444438664585364),(1570,66801121355896757796634760),(1571,11806208975238779568153),(1572,42206883549383687023161825113462857784),(1573,136905372639425),(1574,1445689569273405466),(1575,1585318751787130912),(1576,120960977551519),(1577,76776087826070366322352320),(1578,1558297154224234522),(1579,1558297154224087069),(1580,8855482109255082344584),(1581,1720444882952659003),(1582,1053947873505157184),(1584,1139531116745236628),(1585,120960709206212),(1586,9777116656828877504516),(1587,96718751334932021290401817),(1588,13208364209916566904867),(1591,11806208975237974138905),(1593,1657386792662138897),(1595,140204444393665),(1596,100065961246871),(1597,1148544913002586302),(1599,136901949841574),(1600,614090803521164625594140655768),(1601,1148521271623344298),(1603,111225640025578958186094633),(1604,8744810636617775857818),(1605,37783101291024319775170601),(1606,104466155413658),(1608,990912328102273181),(1609,1153060607593390277),(1610,16980213949),(1611,117110606332057),(1612,136903493386393),(1614,981901827359596693),(1616,139101174268052),(1617,65289078637662383513960584),(1618,1139516821349032106),(1619,1148557006153932970),(1622,139101174423700),(1623,104579020214661951943041087),(1624,115465181766875636000587867),(1625,1139531116543770772),(1626,117572721930475793989894150),(1627,1121528812863496376),(1628,1121523315305283753),(1629,1720444884228071486),(1631,9372022455321329320094),(1633,968391031027605652),(1635,139100771614868),(1640,1540281106246066198),(1641,1148557009375445182),(1642,1720444882751512638),(1643,12618144953603694714902),(1644,1148536114761744543),(1645,693273021577830176428665282580),(1648,66801195250985285234892936),(1652,1121499672852316308),(1656,1139531116745236676),(1657,121506840690840),(1658,140754200207553),(1659,1121526613773295805),(1660,1720444884026613847),(1661,120960776315037),(1662,6288116494234704843226664334442552),(1663,767592345487454656394670039081),(1664,139103053717676),(1667,1148554809680863401),(1669,1148557008704118959),(1671,13355951676603929157709),(1672,140754468823260),(1673,1153060609002799291),(1674,8892402627247341215897),(1675,126455112474729),(1676,1121517267924459716),(1677,3137883),(1678,16711622793),(1679,136904701575337),(1680,130305819607204),(1681,13691756731),(1683,7261731582377901772452075353735226),(1684,13355951676603929239626),(1685,139100973129898),(1686,140754199961769),(1687,1153058409979240617),(1688,1144042955796766823),(1689,120960776315033),(1690,14832402589),(1693,1153061707239186583),(1696,8855513644349823500479),(1697,1153061708111552687),(1698,1153061708111732943),(1699,1153061708111470767),(1700,616563659809352239834249511062),(1702,136903694672041),(1705,102265051635863),(1706,140754200207529),(1708,896346271261645517826315632747),(1710,1153061708514443471),(1711,122060220833999),(1712,13134969048988400787492),(1713,120960977461407),(1714,1148544913472209071),(1715,963877533245440151),(1716,1148544913002389679),(1717,140754468823259),(1718,71939794188730202729169068),(1719,529874910657559278067326132249),(1720,1441187618913452049),(1721,986405430141468826),(1722,4685968447862754492454),(1723,38387453524891684802379814),(1725,2064596),(1726,819742003801809045),(1727,67103352950425747769720981),(1728,1153061707239137467),(1730,140754200207513),(1731,130304477339796),(1732,9298154414233064259756),(1733,9298154414233064259749),(1734,2292177235816917483830473052839958),(1735,11437553318590484504598),(1737,1144019870682701883),(1738,130306423758996),(1739,130304745775252),(1740,140754468315284),(1742,13872496536164938293273),(1745,121510733455532),(1746,9335137999664885350570),(1748,1148545463832141990),(1749,1139528917520294041),(1750,869297544769233062),(1751,74961259993876903864107172),(1752,145655974592827369775372087065332959723524),(1753,139101912670395),(1755,14362288214),(1757,14362320982),(1758,16913186902),(1759,140754468872405),(1761,103366442426531),(1762,11806425149670294888473),(1763,1139547610694721729),(1764,1139547610426122424),(1766,140754468831445),(1767,140204444623061),(1768,5030577388247358427815336102264892),(1769,8633941001195530043449),(1770,864791194214801465),(1771,136903493345449),(1772,1139539911093215405),(1773,1121518367436087494),(1774,17181909145),(1776,1040432681274646678),(1777,767597786244073872459924201513),(1778,12214837302),(1780,1148519072331587750),(1782,1080961229026295973),(1783,16711868585),(1785,104465886994601),(1786,1148547112495603902),(1787,960726098539707297908343906326),(1788,18776988476590475892842163757469712388),(1789,127005875314838),(1791,127006345191593),(1792,633898146676441610717519790248),(1793,113262651236535),(1796,127008022913175),(1797,869298094726373530),(1798,1932095923094683680),(1799,17046683769),(1801,15436062822),(1802,140204713058517),(1803,1148544913002635438),(1804,118211795779737),(1805,846777896626626708),(1806,13208377722364716572713),(1807,120960709206169),(1808,1540297599121809478),(1809,118211795755161),(1810,1053963273782206618),(1811,140754468872365),(1812,2064505),(1813,117659959255191),(1815,279805581116707004026873782297),(1816,932350688801276086),(1820,2064632),(1821,16913465468),(1824,76776124715054914449670331),(1825,1144050659156230239),(1826,8228243272802927886523),(1827,628946084140262173389234094118),(1828,14130714902957698392089),(1830,17047683198),(1831,1144046261109653599),(1832,1148554810351870127),(1833,117656267817055),(1834,117656268021855),(1835,1144052858179518559),(1836,136905372401817),(1837,16107151472),(1838,17046683773),(1840,136901815509155),(1842,878301993499820183),(1843,117110941909145),(1844,1148531167496429731),(1845,17047715966),(1846,128108004565189),(1847,106115490046116),(1848,112163139543204),(1850,128107803222173),(1851,70729244816905070747426879),(1852,102265185853589),(1853,7859231815839406907541),(1855,792336636875754982466774286377),(1856,623997044287544232328415273111),(1857,14094393462682865885246),(1858,21103786545936685854403128440490344452),(1859,1121525515469766839),(1860,579425458704555281634485403748),(1861,1053947874310463552),(1862,138554573144173),(1865,139654889193573),(1866,38388006882157006745313305),(1868,6490965349072007173954057730981920),(1869,116558635663509),(1870,628944270197981854432786563246),(1872,8228234263954539790498),(1873,131957301846222),(1878,103365435662484),(1879,8707723493685574607012),(1880,9298212981914779746415),(1884,103366442459305),(1885,140204444623001),(1886,94909827262544455701856282),(1888,112163139387540),(1889,8855473085557985108026),(1890,16913006656),(1891,139652204839037),(1892,117110941900953),(1893,1085496716369977517),(1894,70730351792736861527957666),(1895,38386863175029882284916761),(1897,103366643802266),(1898,1121525515268055208),(1899,9297996782744386895935),(1900,122608030015637),(1901,76776087826070365315530935),(1904,115759332993862430792024089),(1906,84630378686081858195890196),(1907,103366375317668),(1909,8633941017688607113279),(1910,990912328102264981),(1911,8670942610373790417079),(1912,11879686292),(1913,7969961822627082551445),(1914,77379406785516041108062366),(1915,139102516715709),(1916,9408902456310104449197),(1918,136351656484918),(1920,963872583362273338),(1921,74960485185578815330648212),(1922,7896044202903743242303),(1923,111225787599531549674766384),(1924,115461271246282647860666462),(1925,767595368392479715489584840816),(1926,8486367067297953923135),(1928,106663500800151),(1929,115461049885357062149365854),(1930,6490995065677579202263680627499114),(1931,115461271246285942704291899),(1933,116560715620410),(1934,14228602938),(1935,8486367065097252626491),(1938,140204444418241),(1939,14094393464882962882654),(1940,113811936993429),(1941,8634062631925674623125),(1942,5152326320066700285549632944062524),(1943,38387564200829984893755433),(1945,623994323835375601401323315324),(1946,1148554810352296126),(1947,1148554810351902895),(1948,11474739607242592477278),(1949,9372062987717371166783),(1951,136902151209124),(1952,136903963353241),(1954,75264229323048209081565344),(1955,628949711139100004544542638142),(1957,16913399920),(1958,5152326321277028039691765195538526),(1960,111225344864161881983033385),(1961,7822239234750920949799),(1962,38387342839918694712868896),(1963,886434589258986329051547631702),(1964,13208440770560342220841),(1965,616549453454961987579636678759),(1967,14363033686),(1968,1121502421362950292),(1972,628938224572692002226102272070),(1973,855787295844139173),(1974,93698835389605563578744891),(1976,927846539149631651),(1977,111225344864161882050142255),(1979,93695551328666912121233430),(1980,999919528095088794),(1981,1878061525001658442),(1982,1067459227311104173),(1984,873798943896707223),(1985,14295793817),(1986,140754200363191),(1987,4685968450062046019646),(1989,756688308402659385),(1990,1121518367435841698),(1991,140754468700364),(1992,196819561537543),(1995,8892393614000101343428),(1998,1441187619047669777),(1999,1080992565644075062),(2000,8855482109255216578696),(2002,954852741670437013),(2004,855787295844196525),(2006,1612398074985766950),(2007,1049459123996262553),(2008,14765695129),(2012,15385093524711979917386),(2013,628949711139100004545482522748),(2014,15385093524711979917354),(2021,140754468692181),(2022,1153061708312797359),(2023,846779545894019226),(2025,58337681405931763935813792),(2026,631421964218832994419017760942),(2029,1080995317913796767),(2030,103366375350441),(2031,58492522465415653591948238278678216736),(2032,112162871017627),(2033,13355951674954393362506),(2039,767593555003750291345859493947),(2040,767595366990482119991082410043),(2041,16912678936),(2042,7464521003397973985507378178359354),(2043,8633760835769153134616),(2046,176480139796542),(2047,1148554809747972280),(2048,279807698323495990642088534057),(2049,16712007833),(2052,136903627448473),(2054,1080994218401947820),(2058,136904768675993),(2060,28413003779749664155688985),(2063,16912924726),(2065,12885925952),(2066,13208377724013984014377),(2067,136903694557337),(2068,16711491737),(2072,982950687764291913615419686916),(2073,2292184664666115886695801392857120),(2074,1153061707239088287),(2076,8633932013241286017178),(2081,30226023524740091458338844),(2084,111225344864161332093001769),(2085,7464521014882104927849273736601665),(2086,1144046262451822692),(2088,8855491114250145751124),(2090,4685981960310769664062),(2092,136904701386905),(2095,8633932013240480686234),(2096,136905372786881)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2223197 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a4310857112d1 0x1b94377897312da 0x9ce29b901880d3 0x258c4798925129e) (w 0x12e46138f851492 0x23ca25cc5b91866 0xb9417c892513ea 0x25944b185370542)) (q (w 0x30ec31b47438a1a 0xa14164817f1736 0x243415088f3156e 0x1d0c3558b2f09c2) (w 0x259425c8969129e 0x1d0e0a882aa8c6f 0x30744b681510c6e 0x35ac68880591276))) (q (q (w 0x8d464a86bf0bfa 0x994149406980d2 0x8aa11ac3b70776 0x258c5618265962e) (w 0x2494168892511e6 0x1a46bd42939ea6 0x18de29c8f5480d3 0x1f7c50a808f1555)) (q (w 0x207413e8aef0e92 0x2ec41ac8707103e 0x25cc4a78f170516 0x221c37286f11756) (w 0x25944b588471186 0x35ec02c893b02ce 0x167c03480350326 0x23e4b4896712da)))) (q (q (q (w 0x1bbc57b427d95aa 0x9f66bd827d0b82 0xa2e47982931219 0x13b427085bf1f0a) (w 0x9f40b3896512d2 0x30044fe85628527 0x25cc4928f531276 0x2ddc172805905e6)) (q (w 0x1a8c164859d1af6 0x25a4034896b0d4e 0x1706149827d121a 0x59c4b287a50515) (w 0x9f44b485c10526 0x35ea149c293156e 0x23c149c2930dde 0x5ec7428dc48b83))) (q (q (w 0x1c1e29c817f1eaa 0x1c443838ae711e5 0x208c41285ed0f8a 0x132429c8afd1762) (w 0x2c6c31485c1156e 0x25944b58847110e 0x25a42d3806902ce 0x25cc13e890d050a)) (q (w 0x1706149896d129e 0x170440f853915f9 0x59c4b2896b12e6 0x1706149896d00d2) (w 0x3f6c314c4830191 0x1b94383c6e10dbe 0x31bc5158b968f4b 0x2b9c4798967006a))))) (q (q (q (q (w 0x1a40c987a506a2 0xa4c4b6828512d2 0x1f96372827d121a 0x25b44b580350049) (w 0x27ac59d8dc4806b 0x1fbc3fb8b1b0e22 0x1f9461c88f3006a 0x169c034896b0dca)) (q (w 0x25a413e890d12da 0x25bc149894f0b82 0x2fdc0d789ea8fcb 0x18343f7893b1636) (w 0x77c17285e91e0e 0x25ac2e087e512e2 0x169c034819302ce 0x25b44a7828512d2))) (q (q (w 0x25bc13e890d0526 0x253c01a89688b83 0x249470e8b1b0fde 0x25a4034896b0b82) (w 0xa4c4b6827d121a 0x2dc551403592de 0x23cc006817b0116 0x221c5208ae70992)) (q (w 0x1f1441688471186 0x20743ef8d0f1046 0x207c58d862f07be 0x1a44b5853915fa) (w 0x1c347a98963011e 0x2bf44108b550aaa 0x169c0b389650a72 0x25ac13e890d12da)))) (q (q (q (w 0x1a44b482930326 0x13840478ab68aab 0x14e43868f530aaa 0x59c4b2806912d6) (w 0x2434149896d0b4e 0x35ea047c96904fa 0x13b4145837b0f4a 0x23c4b98f2509c2)) (q (w 0x259413e8293006a 0x25bc034816712d2 0xe46078d7a806b 0x9f61798dc8811f) (w 0xa2e4b780351af6 0xa4e49d80591af5 0x1a44b5861b16a6 0x1a6145894f12de))) (q (q (w 0x1b1c01a805914bd 0x207c3b4828b12de 0x35ec03488250e22 0x25bc3a784b880d3) (w 0x25cc01c8965006a 0x1a64b7829300d2 0x1bbc5a784b912c9 0x1a44b680591276)) (q (w 0xd66bd896f006a 0x1a62e885ed1545 0xa2e05582e30541 0x44c235842100d1) (w 0x13d42798aab0222 0x1742034cd0f0b0e 0xd2149c5ed0416 0x2fec35f44b9937a)))))) (q (q (q (q (q (w 0x21e411545558d7a 0x30ac76745c1817a 0x17f44f645e992aa 0x26745d28b188c1b) (w 0x3ffc3068adb103e 0x8ac26687af105a 0x25045a7898501c2 0x1bbc7c2892b00b2)) (q (w 0x132c349868d1332 0x133451188f8899b 0x16fc5b98f5f119a 0x26646bd8b4f0dde) (w 0x133625c86930d1a 0x18364ad88b518b5 0x12e434984cd132d 0x3c4c68d84f2899b))) (q (q (w 0x13d2346c50f0a72 0x139425f474f9a36 0x2ae0558c448f5f 0x30f23f2cb1d1641) (w 0x2c5c5fa47e9941e 0x211e05e82d1160e 0x35146a38b6b0031 0x22d65dd8c5a90f3)) (q (w 0x1d0400282090e09 0xc2c04881170e7e 0x2cc7ad4117861a 0x13847af87e911ae) (w 0x2b5441a8ab30b3a 0x1bc402c84cd132a 0x1a4c6bd827d1326 0x1d0c60e42098972)))) (q (q (q (w 0x9f6378834517ca 0x9f404782091339 0x1a4c6bd84cd0cb2 0xd3459c408f8972) (w 0x138446685688413 0x5fc3c48ab70f8a 0x23e421c892b09ae 0x19644c98ddd1022)) (q (w 0x452382c9551226 0x30cc7c284c9119a 0x1cfe2dc88810ea2 0x60e36081830d7d) (w 0x80439f87050646 0xe43728ad50412 0x1644a084cd0cb2 0x12e4349808f1af6))) (q (q (w 0x197c0de825e8e7f 0x174408889e900ce 0x1c64210841f00d2 0x1a3462b8aab09ea) (w 0x261450d82011a1e 0x224c429899302ce 0x2c6c4128c2b119e 0x1f7c1498749103e)) (q (w 0x25544ce8b53103a 0x1644a08995011e 0x196439f904d1af6 0x1a625c8693099a) (w 0x2e7c0368e530229 0x146426b891305ee 0x1c44034888111f2 0x41346158b53104a))))) (q (q (q (q (w 0x19644ca873f133a 0x35ec02c8941099a 0x12e4349808f12aa 0x3db20dec57100d3) (w 0xa841728553154e 0x23e41918c1d02a2 0x244c41e8ddd0e0a 0x25043728d1115aa)) (q (w 0x97e4c9895500b2 0x146634984d70bd1 0x244c2c4862f1191 0x33c81481051ebe) (w 0x196421888cf10a6 0x44440f8b1b1326 0x20743a484f50226 0x26144a0895515e6))) (q (q (w 0x267450d851911f2 0x804266806904be 0x16404781bd02ce 0x33e25c86931af6) (w 0x132c5e08bb515fd 0x171480480431ebe 0x23e427680cf1eda 0x1da441687c50a32)) (q (w 0x286c579881f1046 0x2614100825f133a 0x13340de899302ce 0x25546bd80591282) (w 0x1a425c8693011e 0x5dc2b340699746 0x2fe4637408f8ad2 0x4161ac8af3019f)))) (q (q (q (w 0x1c442e883071b89 0x40cc3f687f70fbe 0xa140bf8619004a 0xd5c1928df882ef) (w 0x1a3c48941bd86aa 0x25c0a185a88403 0x97e19d8cc7063e 0x26221aac6ed14e1)) (q (w 0x12e6497895911a2 0x2842266cd0100d1 0x146600c80c90c82 0x17a636f81730db9) (w 0x1ba320c4e700d1 0xd6449f409b8136 0xda44f8465f92a6 0x241410189608d1b))) (q (q (w 0x4c0ed4203929a 0x1c1616082bf10fa 0x1a239fc49700d1 0x1a2377c6ef1b7e) (w 0x107c6d8474194f2 0x1aac37284048e87 0x1fa629c8ba68d57 0x204632286470031)) (q (w 0x2b3a43ec5571ab9 0x2d2458348c98c42 0xe2400c48d78ada 0x20363708ac5101a) (w 0x1de415e8f2b182d 0x16c5c88672857b 0xaf615e80688ef3 0xeec1da816519e5))))))) (q (q (q (q (q (q (w 0x1a8434d89d891e7 0x2f2c493469b8696 0x25be31d859a92db 0x347a4b8cae300e1) (w 0x1a24ecc06909ce 0xbf437b49eb918a 0x137460689f58d52 0x3ac43478ba4941f)) (q (w 0x297e15e8e6a9423 0x328a538c4e70c69 0xf643264a81815a 0x368c25184a51c4a) (w 0x84429d8c56954f 0x1e443ad806700a2 0x32c26142118f1e 0x1a2038c0710b22))) (q (q (w 0x13ac35340cb89d6 0x1b042948c1c8eb7 0x1c9c68086bc8f23 0x1b32393c791067a) (w 0x3ebc0b34ac3903a 0xdde0568376958b 0x3402567c0391315 0x294c1788dcd1b0e)) (q (w 0x6644144ad1815a 0x117435f4ad58586 0xa3435f4ad994a6 0x2b3c7274ae3868a) (w 0x17a567c4ad0a6e 0xedc1da814d048a 0x8ec2d443b788ba 0x544680851f0152)))) (q (q (q (w 0x3b4c55f8e9c8b53 0x47c0374abf8072 0x2bbe1428104823f 0x261c48a88fb12ae) (w 0x254257fc9a11286 0x25e449e890f1916 0x248a58bc9271302 0x21bc478890b05a2)) (q (w 0x58e268816290df 0x1bb45204b198a26 0x257c0bf8902963b 0x19141bf80089667) (w 0x1bb46a186dd0dc2 0x101c81a800886ff 0x244479789869673 0x2d1e07b88fe9677))) (q (q (w 0x2d263648f171d85 0x2602239cb1508e5 0x36a58ac98f0a6e 0x4c06c40db8026) (w 0x2d3e009813281b3 0x4ca009c0130259 0x540964133802a 0x236046806e802b)) (q (w 0x1ba04bc09700dd 0x28c03741298252 0x35606a806e8147 0x1ba091c12300dd) (w 0x2a4037411d823a 0x2a63a58b0280df 0x1cd2096c12320bd 0x16b4395473589a2))))) (q (q (q (q (w 0x16560b685948e57 0x100a2b1c2a90ac5 0x1d8c20444038dde 0x1e9637787a48813) (w 0x1b246bc4d111ad 0xaa41f5406d9bae 0x2a8e7c88aa287d7 0x2da2581c6e50dbd)) (q (w 0x14380872906ca 0x15cc2ba87a686cb 0x19c1028b3e96d3 0xa14558813b0f72) (w 0xd8c5c6413b8b5a 0x37142fc8e8496d7 0x3d647fa866b02f6 0x2c6c5aa87c50e22))) (q (q (w 0x207c4108823104a 0xe6c41f887f0d92 0x188448485ad050a 0x3b5415e4b77928e) (w 0x16e41f887ae971b 0x2a5e2708a97008a 0x25325cdc6e51849 0x14e45a444438886)) (q (w 0x2e8e3bf8166973f 0x105424080790529 0xc0402184ed0b8a 0xa541f78f1a852b) (w 0xf4c56683dd035e 0x207c58d89471282 0x2e8c49f86ef173e 0x309214ac943129a)))) (q (q (q (w 0x13ac35443018dde 0x13b62768a588903 0x242480082e51241 0x251430c89410bce) (w 0x3d645ee4a599272 0xa5433289090bf2 0x5e424488ef0a96 0x15a42b3817f02fa)) (q (w 0x307c41f88bb10fe 0x250c4a686210b3e 0xf7c8184bab9272 0x24f45ee871d19a2) (w 0x31a453a85f90cd6 0x23747fa82851eb2 0x22ec43f82951212 0x307c4168f1d107e))) (q (q (w 0x24e41e983dd0b3e 0x208c3e28bab0a2a 0x207c58d882116aa 0x253429c86210d92) (w 0x251c4a1878d1296 0x375c4904bab9282 0x2ddc1f7893d0112 0x250449c8bab11de)) (q (w 0x1b2440f87691e3a 0x14e44a189470c42 0x1ab46934b77929a 0x2fac2738a410d5b) (w 0x207c58d8b770de2 0x167c78e85390d92 0x252c4a386211282 0x2dde4a689430f1a)))))) (q (q (q (q (q (w 0x11d45d5c84d1ddd 0x35c2f38561128a 0x28b446e8ff5008a 0x134449e83ef1bb6) (w 0x18844a0859f11de 0x25164a684c9128e 0x1e74028810d01c9 0xf7c27984f5084a)) (q (w 0x19ac49e84890aca 0x3d6453a85f90bce 0x242446e8ff5050a 0x307c1ee8945052a) (w 0x2c6c3a48b5507a6 0x2e7c40f881d1042 0x20fc45d887f1272 0x18844a0859f1e3a))) (q (q (w 0x2ddc29c84ef128e 0x25344a1878d1296 0x207c58d86ac821b 0x1b243788a4117d6) (w 0x2ddc2648539021a 0x18844a0859f1e3a 0x1e344a5894d128e 0x2d7c477410d9286)) (q (w 0x248446e8ba307de 0x3c741a389391286 0xf4e6eb8b8c852b 0x250c31082951e3a) (w 0x1e344a5810d127e 0x2504180894d128e 0xa561808940821b 0xc060868c771e39)))) (q (q (q (w 0x6063c881811a21 0x1a9c52c8941184a 0x3c744a1894709ce 0x25040868b9b0602) (w 0x34ec6ed4301852a 0x3c746aa83008acb 0x43608689411736 0x432180c6eb1a5d)) (q (w 0xb9441746ad9102 0x24843c8c10d0f1b 0x114299893d0ec6 0x23bc32c810d03c2) (w 0xfbc5af8920907f 0x23bc41f89091bae 0x1ab639f893b0d5a 0x43441fc2f3105d))) (q (q (w 0x1ab449c873f1276 0x1d4627387508d5b 0x24fc289894b0dca 0x1cfc49d810d0072) (w 0x2374356894c91bb 0x251c159810c8d5b 0x15e403746ad8d5a 0x24260b780da91bb)) (q (w 0x15d449dc57300dd 0x28a40b78d66927f 0x4324a1c2e5057e 0x58c2214945905e) (w 0x14cc49e44438ec6 0x1ab408686590886 0xa544a3444391de 0x34743c889210886))))) (q (q (q (q (w 0x22044a282f31272 0x32e2086c069021a 0xfc43d7804505fa 0xbb45ab429589c2) (w 0x151c1b186cc8887 0x1ab60d482a48a8f 0x1e4678881690029 0x5a63c881690025)) (q (w 0x1e4647e85ef11f1 0x2b427581091945 0x25ac2f789668213 0x25ec2f7897691df) (w 0x195472c8868928b 0x1abc32a82f90d5e 0x4184434494d8d2a 0x25ae58f8a3092cf))) (q (q (w 0x1bbc51f85f51d15 0x28c61728ada8beb 0x17be4c985ef133d 0x29662a8854d0031) (w 0x21a43448a310ca9 0x73c2cd4a758d5e 0x29a44a241cf8b6e 0x16cc53a8a350bea)) (q (w 0x21a435786890caa 0x203423a8b748b6f 0x16dc3c845f58dd6 0x19fc2fa810d1446) (w 0x19542d985e50dd6 0x16de43486af0d12 0x303474587631b79 0x28fc3c88d7b146a)))) (q (q (q (w 0x1a2432a85b314ea 0x19fe357889d10d2 0x1a2432a85b31445 0x16dc33f88690d5e) (w 0x203617c84808cff 0x195403488690b66 0x26a51ac6af0d12 0x2cc0378b578252)) (q (w 0xfac3b48d8f0aea 0x39dc35983a10f0a 0x25142b982cd02fe 0x28fc51a87910ec6) (w 0x3a2c2db889d14ea 0x1954034867f0dea 0x2d7e43486af0d12 0x209438886b30741))) (q (q (w 0xb345af8a0d11a2 0x39dc51a879102fe 0x227433f86f51d16 0x29d451f88690b6e) (w 0x16de35786890caa 0xbe43598c470f21 0x20943888adb0592 0x29d451f835f0d96)) (q (w 0x18e444e86890caa 0x16dc30b86af10d2 0x16dc4b38e8a8b6f 0x16de35786890caa) (w 0xf7425f45ef8bde 0x1bd626e8b348cff 0x1a2432a8c4b10d1 0x26524b3c0690d5e)))))))) (q (q (q (q (q (q (q (w 0x25343c84a358d1e 0x253626e80688f23 0x1bac79b887d1671 0x29d61718c9690fb) (w 0x2a0254dc3e91535 0x9c00c4a8185ea 0x12c2013c4071abe 0x28822a2c5450176)) (q (w 0x28fc2df8b3589ce 0x3a2c44e89450ec6 0x1a444778dcf12ce 0x1abc344865510d2) (w 0x294451082a6928b 0x19542df85b70f7a 0x259c43486af0d12 0x16dc35885688b6f))) (q (q (w 0x139c4348dcf113a 0x16de35786890caa 0x283429a84e7104d 0x5fc4a285b70a72) (w 0x227407089671d16 0x21a434888ef1b9e 0x288435786890caa 0x16fc34888ef09ce)) (q (w 0x21a435786890caa 0x16dc2648a208b6f 0x1abc34486550b7e 0x1e2c51a46b190d2) (w 0x1acc4b38e8b0bde 0x28fc73b82cd02fe 0x1abc4b38e8b0d62 0x373c26b88ee8bdf)))) (q (q (q (w 0x19542db85ef113a 0x1e4443486af0d12 0x16de35786890caa 0x15742f7c4f10619) (w 0x2d4c40e880f0e8e 0x43461583291f0e 0x2d1467c455d92aa 0xac51586648d63)) (q (w 0xae4898955107a 0x2df2359c6ef13c9 0x24d44d2891d0442 0x50c0b4479192be) (w 0x22764fe89ee90d3 0x1b7436f8387080d 0x3be04e80ee8dbb 0xb2417c868d11e1))) (q (q (w 0x14242bb812891df 0x17fc4a2c42f0a3a 0x2234366857906a2 0x15e44a242a7854e) (w 0x2f47bb45ff8bfe 0x23c4485886f157a 0x17c64c8e610432 0xc6a4a2c2a91a46)) (q (w 0x348c4a28121157e 0x2516154803907b2 0x148605785211829 0x6bc121810103fd) (w 0xad414f8d2110de 0x6a449c88ef0d1a 0x17c252806f128a 0x2f41ec84e707aa))))) (q (q (q (q (w 0xaa401c896111e2 0x59c7a085210ed2 0x147c76241ff92ae 0x23c20ffc16703fe) (w 0x7fc29f8f831016 0xe44b08167105a 0x2584153816683ff 0x30c481242438072)) (q (w 0x2562153c95712b6 0x2c9c1ee8aad042e 0xa9c2df86a9176e 0x242c0dc8563021a) (w 0x25443bf88c510de 0x207c3b48b1b03fe 0xe44b082a90486 0x7fe0b384e712ae))) (q (q (w 0x248c6a68b8d1d89 0x7fe0b384e703fe 0x105c15d86750b35 0x2d42121ca3d07e2) (w 0x14fc24a42a78faa 0x186c69442bb8a6e 0x148609389f6892b 0x1414284847b0031)) (q (w 0x2b72290c5211da6 0x142445880191ac6 0x15e40428129175a 0x19d640989a4810b) (w 0x3d2a042c5770109 0xc7a1e9c57107a6 0x368c094821b066e 0x202e49f8bcc8fab)))) (q (q (q (w 0x26b2409ce932099 0x22c64d289b30c32 0x16e445886191c25 0x3d2c2dc88b1146a) (w 0x24e669889a691df 0x2472084c2f90211 0x16e449c49458402 0x36c5144967936a)) (q (w 0x1a6c5bf802911d2 0x16e41728ab709ce 0x1b947e684070bd2 0x1a6e477861716b2) (w 0x264c4ca8619132d 0x1e26706878891d3 0x1a6a4f2c0bb02bd 0x2b9c47786e51a5a))) (q (q (w 0x1a6e4b388ef0dca 0x3404029824511e5 0x64e0c9896893ef 0x1c7a4b4caab06d9) (w 0x10044e881110172 0x1e04245874912d2 0xa146e288090f06 0x24b448a861d02fe)) (q (w 0x234c44b898711f6 0x234e4d0899f10ae 0x245c47e8e2f125d 0x2fbc20849698c32) (w 0x1dac4fd858b07ba 0x24644988f0b0372 0x143412488d312d2 0x3a8c67b86c101a2)))))) (q (q (q (q (q (w 0x8240348dcd0bca 0x16742e284e1008a 0x1a6c1a88535057a 0x1b9436e810d0aae) (w 0x2d64203837d049e 0x259c47786171606 0x18644ab40d18b72 0x342469c95b12b2)) (q (w 0xdf446986e5165e 0x185c5818b59080e 0x3462dc896711de 0x38c24b4cb2f12d1) (w 0x1a6c581839b00b2 0x17a45ac80d10192 0x259c30b88ef0dca 0x27b442489f681a3))) (q (q (w 0x100c17b8c0f14a6 0x34446986e5057a 0x3462dc88ef12ce 0x100e4c5861b1311) (w 0x34606885b9067d 0x20d234dc059128d 0x344801484981a2 0x37141f7891691df)) (q (w 0x20943b1871112f6 0x2cd425c892f1dd6 0x1a436388ef1522 0x186c15e8849185a) (w 0x1a3c61744b981a2 0x12e630d84b9135a 0x22a424c57500dd 0x396a045cb6b1472)))) (q (q (q (w 0x1bc41849478972 0x143c29c860c92cf 0x164510810d0992 0xaf42018b4720a2) (w 0x12e44a389b3149a 0x27f60688b3501a2 0xfbc506c0450a65 0x1344828897d146b)) (q (w 0x2d1c07b833f09ae 0x3dc51a4a398972 0x183251ac4b9067e 0x28e434d8b47106a) (w 0x28d4828850f0a72 0x26cc06882bd0806 0x30b2306c4b9128e 0x18344be8763106a))) (q (q (w 0x251c4d989fd1262 0x12e606884b9168e 0x3e140588a690191 0x2d642f4883500b2) (w 0x42c04d460d8dca 0x18347a5469b8166 0x12e44da861701a2 0x1cb6396876c8c1b)) (q (w 0x33fa4a3c68f11d1 0x101c48a897904ca 0x29341be82fd125a 0xb24581835116b2) (w 0x99647d8039130e 0xb9405884e10191 0x1a942f4826500b2 0x1b94351861716b2))))) (q (q (q (q (w 0x24e44a380d11162 0x1a8c06584b90c1a 0x251c45880d10dca 0x32e25c860d1272) (w 0x34445886e51445 0x12e43068939128e 0x143c17283b884cb 0x1a9446984e70326)) (q (w 0x14d406886e50d46 0x185c4a388b116b2 0x12e449c80391312 0x1834065861904ca) (w 0x22c4068897b106a 0x18340658619128e 0x234c17b89688327 0x101c086837d1f9a))) (q (q (w 0xd4406581930dba 0x1b945ac8b030d4a 0x185c49c89471162 0x32e30684b901a2) (w 0x3ea0c9c6e50d45 0x12e406886ab141a 0x29a207dc2f90196 0x3ec40942658dee)) (q (w 0x73450640fb8972 0x13742cb84bf080e 0x7341f8859a839b 0xbe406580d10c2e) (w 0x344592806901f6 0x15cc03787dc81f7 0x1bc15041cd8aea 0xbb6176848085fb)))) (q (q (q (w 0x6415b847f0b35 0x1b941c581730d4a 0x141a1becb591606 0x257a1dcc0bd059a) (w 0x2204535890302c6 0x141e4c7893503be 0x10641d382331ac1 0x1f2c3b787110772)) (q (w 0x1ec428a8511090e 0x58c46b82850f52 0x2ccc48e85590456 0x22044628d1d1206) (w 0x266c47188a710ce 0x257c41782c909ce 0x141c3a886ed126a 0x26ec06880cb1d1a))) (q (q (w 0x3ec58a898f0972 0x8ce30689ad0c3a 0x80e48284d10405 0x20d4283c88100b2) (w 0x32c25c80d117c6 0x324c0d6460d81f6 0x7dc05884130a56 0x11d42ba81d91a0e)) (q (w 0x1e423f8da90ae6 0x139c0b986a50192 0x2d640c98b030dca 0x32c07d82330c1a) (w 0x26ea0d6c61701a2 0x37fa0fbc039057a 0x1e3403442338292 0x12e40fb81ad0827))))))) (q (q (q (q (q (q (w 0x1a7c27241ad8196 0x7de16382c10b2e 0x1b8c0fb8b691799 0x34422180450dbe) (w 0x1a20fbc0cb0c2e 0x36a415b8443905e 0x7dc1c5838d0032 0x3e120fbc0cb01a2)) (q (w 0x1abc06881f70dee 0x1a20fbc1ad0736 0x1abc06586f70ea2 0x24aa1c6c1ad0736) (w 0x1a3c4c288f902c6 0xe3401c81ad151e 0x408a0fbc8ef03ee 0x1a43a88e5d0dda))) (q (q (w 0x6b40fb80cb0972 0x5241758b98835b 0xbdc22180ca8293 0x3ec6dd81ad835a) (w 0xbae1918c0283ef 0x36a42ba8af703b1 0xdf42f480c900f2 0x7dc4c08b590dca)) (q (w 0x34430b81ad1306 0x32e07d80cb0972 0x3ee4c18be30a0d 0x3ec5398d1d0a65) (w 0x3ee15e8835166a 0xeec0b283af0309 0x1bc41798345076a 0x2ec05b89d282cb)))) (q (q (q (w 0x25cc2dc80fa830b 0x26742f3817681f7 0x169c4d7896105ae 0x29c0868905136a) (w 0x101448f84e700b2 0x6b64b980fb134e 0x24dc0ecc1cb156d 0x267427585e72002)) (q (w 0x32c27689b512c2 0x247a0fbc9a7135e 0x3ec0d681f7080a 0x3ee39f8e6b12e6) (w 0xc641c183810031 0x7de358866a835b 0x15e45db806f0549 0x1bbc735437d8aee))) (q (q (w 0x5fc16b80f08703 0x3ec6e38e6a871b 0xebe2af82f315b6 0x39aa1dac0db03b9) (w 0x139c65b80fb04fa 0x104213ec2f300d2 0x3b5407d444388aa 0x29c476344b98dde)) (q (w 0x9f417284b91376 0x80c02c89ba8973 0x24dc4b08be30812 0x3cb2101c9051306) (w 0x1bbc02c80990646 0x139c25c827d134e 0x1a204cce6b00d2 0xbe459786350396))))) (q (q (q (q (w 0x2edc10b440989c2 0x141e02c8e6a89db 0x1e143778dc51369 0x312455c87691376) (w 0x102448285071656 0x12e449b82cb0132 0x9f44b089a7123e 0x80c2b88a5e8133)) (q (w 0x3ea101c0991102 0x2641018a310ae2 0x22041c08a9681f7 0x80c1d780fa8407) (w 0xf7420a40998132 0x24c4423897c81f7 0x40a101c91911fe 0x30c4007427d87fe))) (q (q (w 0x3e485892312ae 0x256c4988ae112f9 0x14e44c5438191fe 0x8261048182875f) (w 0x3d643188361146d 0x102628f86c287ff 0x53c31e84350135 0x124c04d441582a6)) (q (w 0x17c1f484428973 0x129c42c804500de 0x110e26d8e1918c6 0x275c51e817101b1) (w 0x39bc00884228a0f 0x2a8a211c6af068a 0x142205bc17b016e 0xc7a295cecd1836)))) (q (q (q (w 0x15dc037455f8252 0x187634788ce8c1b 0x1b7c54c8645018d 0x81c3b2830a818f) (w 0x218c4e946318bc6 0x35404d463d9146 0x2a437b83c88d57 0x26620280988153)) (q (w 0x39321e4c2ef0931 0x1a2c46f44058132 0x11c34590428933 0x12c030806300ca) (w 0x1a3c47146b18092 0x1e3634988c28ecb 0x410a3eecae9116d 0x18c03280470eca))) (q (q (w 0x204e024804b00c2 0x22fa3eec3530fb9 0x22c619183451ae2 0x2b44618693119d) (w 0x19a42f388ce8d27 0x196406580810106 0x18c02380610e36 0x234e02480650096)) (q (w 0x1f72477c3451e7d 0x1fdc3888f9d1162 0x22ec45f88d305ae 0x1bbc02c88ef11b6) (w 0x204c35888df0ae2 0x1a4e34987dd915e 0x1a4c15182f90fb9 0x22da349c6b111be)))))) (q (q (q (q (q (w 0x28c51488af05a2 0x15d42b9883103ba 0x20403e81ed035e 0xb24349819d03c2) (w 0x16b456d88da80fb 0x194023904300fa 0x124025806100c6 0x14e4473407d8592)) (q (w 0x238c15e86e51196 0x1d5c3e28bed0d1e 0x1a9435484c900fa 0x19402390430ae2) (w 0x124025806100c6 0x14e45d8407d8592 0x1f62dc807c8147 0x236c06585e70ccd))) (q (q (w 0x1fbc34788e30dde 0x2040418c350ea6 0x18c02380610e36 0x7b602480650096) (w 0x16b446d86ef0ec9 0x1a4c0ce807d03da 0x18c03280472086 0x15c4024804b00c2)) (q (w 0x19402390430932 0x124025806100c6 0x7b61ea84a280fb 0x7da333cfad0985) (w 0x2f3c63f41f78c42 0x2b3459081af116e 0x1fac52887ef1636 0x236c31085a718e6)))) (q (q (q (w 0x302c30e88e30dde 0x194023804b00fa 0x233c03080630092 0x135c287856e8d27) (w 0x2ada26bc07f0106 0x135c46186a589ce 0x2c8445b8ae7115e 0x1fbc3fa8b1b0f8a)) (q (w 0x1bbc46d85a718e6 0x11c025807d1816 0x184031804900ca 0x1a4c47386e517a6) (w 0x60226bc61d11c6 0x135c37780cb0dca 0x1874471869311ce 0x178c1888d6c8e37))) (q (q (w 0x1afc2aa805d140a 0x230c28788090bca 0x2c0c5ac85350e36 0x20c26b86170196) (w 0x236c2d3808100fe 0x12c03e8c0b0dde 0x18c0248065008e 0x1b9401c8bd300c2)) (q (w 0x1874471869311ce 0x3a203ec8cf0932 0xd14737407f8166 0x1ac441788de8933) (w 0xbdc45944d780d2 0x135c35888df00fa 0xfbc3c6904289af 0x18402580470092))))) (q (q (q (q (w 0x1ac446f806500c6 0x7da287c07d1166 0x135c60580810106 0x12403280470096) (w 0x143c463806100c6 0x2042cf88ce8103 0x11c02584d71816 0x184031804900ca)) (q (w 0x1ac446f86ef11b6 0x239c3728d54808f 0x237c03e88b3008e 0x22da023c0690d62) (w 0x1f445987631bae 0x1a41a388bf17a6 0x1ac446f80471196 0x22ba024c50f118e))) (q (q (w 0x11c46580491746 0x204c26b86b111be 0x746328040808f 0x58c4c0401d808e) (w 0x263c4af89351206 0x12e3ce84248093 0x1864c586ef1319 0x1bcc031cbeb00d1)) (q (w 0x1dc0d68b5c80cb 0x1334361407d80ea 0xc6408c89e10436 0xa82040c3890636) (w 0x20e1708dfb16d2 0x2b1208cc68b1125 0x14dc439888f05f2 0xbc25984b709a2)))) (q (q (q (w 0x1c8c08c88a30b06 0xc42ce858b0fb2 0x1a3c45341f78066 0x12ce44f86ef068f) (w 0x1336453868f1125 0x14fc0178033096d 0x143e01c88ab09af 0xc401986210b1d)) (q (w 0x2cb443588828aab 0x163e27582ed10f6 0xbc15a85ff0219 0xad601c88ab0062) (w 0x4342b4850d0109 0x75c4418c5b02fe 0x13441a882b510f6 0x227c2c78873158e))) (q (q (w 0x207c556889b0aaa 0x20b44fd876f0f82 0x14fc28787ad0f62 0x22ac0fb80310066) (w 0x75e2c181670072 0x224a0fbc59f1125 0x46445142b58b42 0x12da0ebc1d70233)) (q (w 0xbc01985370e26 0x143e0eb888f0062 0x155444f86ef0999 0x150c25b87ad13f6) (w 0xcc0eb888f005e 0xad615a88a283af 0x143a0ebc50f03ae 0x2de443b42b5856a))))))))) (q (q (q (q (q (q (q (q (w 0x224c2cf85a3113e 0x227a2aac2b50a1e 0xad42aa86eb03ee 0x75e28781d71156) (w 0x7de44986e5068d 0x20844418b5310fd 0x229c4fd86f100b2 0xc43478621159a)) (q (w 0x12cc0fb88ab1126 0x101a0fbc1191126 0x9861978d8104c2 0x1dbc15882e510f5) (w 0x16741648f910fb6 0xbc0348c0d14de 0x7dc0eb888b0062 0x416414a40318232))) (q (q (w 0x220444b41d78b72 0xc444b8a970062 0x229a0fbc4cd0dde 0x13441c642958d22) (w 0x375c176887710e6 0x7dc445802d005e 0x1ccc01888970b72 0x2a402c806c856b)) (q (w 0x21cc1c688770292 0xbc265888105ca 0x16e40fb888b005a 0xe6c3998031112e) (w 0x3c2036c2b5110e 0xbc0bf82cd09a2 0x2204439402d805a 0x225c036887b005a)))) (q (q (q (w 0x1ccc0fb888b0062 0x220c3788294805b 0x29244178887005a 0xc444b85b905e6) (w 0x222a016c02d1106 0xb438581f709ae 0x223c29b84b68063 0xcc01888ab0072)) (q (w 0x1c2c0fb888b005e 0x1ba4571402d805a 0xb60168118805f 0x331a018c33b14e9) (w 0x8d2019cd2b1612 0x2952036c3bb048a 0x1a41788695015a 0x8d4036803a8153))) (q (q (w 0x275c034406d868a 0x226429c84028233 0xd1437482088293 0x342c71c41f78072) (w 0x46608c8695080e 0x18840dc83691aed 0x268c48d89b91266 0x103a104c9c31362)) (q (w 0x138435342358b86 0xad673482be852b 0x25f2176c16d0c51 0xafa139cb4704e6) (w 0x2d3a1a3c2c31212 0x285c26a43bb82d6 0xaec4a844038992 0x103e16882008577))))) (q (q (q (q (w 0x3182259c7631fe5 0x12de28f86730f32 0x12ce76284b31b79 0x27520ffc2bb03fd) (w 0x11c55544cb808e 0x11c38c44cd805a 0x135e023870289ab 0x142287c0470e39)) (q (w 0x11c3904051808e 0xb402380e48aab 0x11c016806681cb 0xb4023872880cf) (w 0xb402389d08b07 0x168601686fc8b1f 0x2ff2002c02d0009 0x1c022ffc047005a))) (q (q (w 0xb45ee461d805a 0x11c01688e08c53 0xb4023836a8d27 0x9ee016827a86d7) (w 0xd76023802d06b9 0x1ac601680471179 0x32d2195c0470655 0x27a237ec02d008e)) (q (w 0x1e82380c02d008e 0x152a381c02d008e 0x1ee22a5c02d008e 0x11c0d14713805a) (w 0xb402381168347 0x23e016808e822f 0x6f2102c0470409 0x11c20041bd805a)))) (q (q (q (w 0x11c016813a8803 0x11c01687428277 0xb402383648e33 0xb4023821086cb) (w 0x11c01683b88423 0xb402381848773 0x2de02380b6805b 0x1352023c0470c79)) (q (w 0x1bbc4cd418580ce 0x168426a463d932e 0x1c764f189ee8e37 0x25e2390c3511aed) (w 0x142c147298ff2 0x12e028804a8e87 0x22123abc76312a9 0x218c4808841005a))) (q (q (w 0xe44c6476592fe 0x1e364bf8e430a6e 0xb0c16081af0e41 0x88c20a805e8e43) (w 0x49c18d8c8d085e 0x105641589aa8447 0x49c190819b0259 0x33603b80cd02e6)) (q (w 0x5c4722822318a1 0x1f2111c0cd02e6 0x323410d8373066e 0xe406682231ef2) (w 0x88e2bb80cd824e 0x4ae52c812b1bb5 0x40e40b983cd0a15 0x49c06680170446)))))) (q (q (q (q (q (w 0x9a45eb40cd80ea 0xb7c7378319057e 0x1ba093c36f065e 0x13f419b8b411f9e) (w 0x25da111cda30a3a 0xf221b9c8f909a6 0x380c38444d3834e 0x105227ec07905ce)) (q (w 0x4a429544158196 0x108c0578ca08a17 0x159a211c51f0d2a 0x1df42aa848b088a) (w 0xc3c186822d065a 0x207441187470f8a 0x250449583691112 0x4d409084c9195a))) (q (q (w 0x92402f870f0c9a 0x1a5437c839b0846 0x42c28185350d12 0x214c20d851f0a12) (w 0x1a47e58039133a 0x3562196c68b132e 0x1be440e836f0fbe 0x41341fb8afd0847)) (q (w 0x180c22d8287132a 0x1a544cb832d00ba 0x147c28185350d12 0x1a2c01c899d0836) (w 0x345a196c0691f96 0xb8434c8a1d0aea 0x132415282a10592 0x3041e0874287ef)))) (q (q (q (w 0x25dc7b484610a02 0x6bc13a8a590032 0xe441678a931b1e 0x83410783f71256) (w 0x1d1c18782070b9a 0x20743b4882d1542 0x25046158c5b103e 0x255409089950992)) (q (w 0x19c433d870f0c9a 0x181c5448a950bfa 0x3f2c35c832d0c12 0xe43458853133a) (w 0x42c281853518a2 0x1a420d851f0a12 0xcb6714868b130a 0x316a1fbc359171d))) (q (q (w 0x2554615830d1822 0x1dec1a2848b9282 0xc8c29a810b133a 0x147c20485030a12) (w 0x38a419683430072 0xcb6345841b00d2 0xe82280c3d90951 0x23e40bf82db0f12)) (q (w 0x117c26480ad090e 0x1a2c03484a30952 0x19cc20d806907b2 0x1b0c1a289550646) (w 0xf64631452b8d16 0x15b458282c08aab 0x117c0bf829b090e 0x3ec41ec88f90952))))) (q (q (q (q (w 0x1a5420d80690806 0x1736345897706a2 0x2cc4e18dfb0a81 0x20b45508cd10d32) (w 0x13a4255467b8d2a 0x154c2aa85cc8e13 0x2554339877b0a56 0x1a2c03486c3068a)) (q (w 0x14ac2aa88cc8a57 0x13bc34580690ce6 0x198402b452b865a 0x15b41d083a50802) (w 0x2a843e287110d32 0x2bcc40f8823104a 0x255461582db02fe 0x107c345894110a6))) (q (q (w 0x1332200c32d083a 0xcb4245830b09e2 0x1d243a38c2b10a6 0x25044aa8c5b103a) (w 0x2fc2d0448b8d16 0xc3c106820f00ce 0x1a205fc4d50d26 0x83c01645cd9f62)) (q (w 0x20743ef85d1041a 0x108420f8afd001a 0x2a544ca8997209a 0x2bc47c837313c2) (w 0x214c1968069015a 0x1b1c34589770bca 0xdcc016800c8d27 0x1d0e4bb885311f2)))) (q (q (q (w 0x168439780a10125 0x145426a850f017e 0x83c278874301c2 0xa4c2e884cd041a) (w 0x20743a387490fbe 0x265c8268afd103e 0x17944298069092e 0x1a2c4a089770a56)) (q (w 0x107c21085c90d8e 0x19a049c32d083a 0x1c0416785630376 0xa2c05f892b0222) (w 0x135447c87690e8e 0x1004329881f103a 0x122c4df8af3064a 0x29e409a89551856))) (q (q (w 0x10740498469152a 0xcb40348421083e 0x25044bb852b10a6 0xf9a049c6c70d16) (w 0x13c4050c15502ea 0x8b418640bf8216 0x1d1c3e280bf061e 0xdac66a881d1046)) (q (w 0x10943ce875d00a2 0x24aa05fc135065a 0x1b344448c2b195a 0x42c05041559282) (w 0x25dc196844518aa 0x20743a486b913c2 0x34440aa88230f8a 0x25043498093132a))))))) (q (q (q (q (q (q (w 0x12ba050c68b0a56 0x1a2c4bb83c1137e 0x12bc34b8662845b 0x2fc237846b08c6) (w 0x20b45aa80a1045a 0x265c0aa881f1042 0x34442fe89e10d72 0x214c3498093132a)) (q (w 0x25044bb852b0bca 0x2abc47c40938d16 0x15b441e817502fe 0x20b45aa87c10cd2) (w 0x11ac23184af0f5a 0x1a2c4aa806908de 0x14440bc854a8143 0x2fe2b3856d0cd2))) (q (q (w 0xd5c088839d0619 0x8b6330854b0d32 0x15040418ead0229 0x110411686651386) (w 0x25544298695017e 0x1dd44bb89970142 0x1edc62b87ef0f82 0x2fe3458941065a)) (q (w 0x8b632d8d9d1515 0x152c3368aaf0a81 0x5d40bf817911f2 0x214c2b3856d0a22) (w 0x6f41d34179932e 0xb6c0bf828b874a 0x214c32e85cd11f2 0xa2a187c68b12aa)))) (q (q (q (w 0x151416d817f0a96 0x1fec3858a8b0517 0x5e4220830f017e 0x1edc3e087ef18ae) (w 0xcb434a80690f0a 0x2844aa894110a6 0x2fe3458977132e 0x23e408a82db0cf5)) (q (w 0x25544bb80691f62 0x72187c68b132e 0x8b46ce82930b62 0x1c8c39e880501e6) (w 0x5fc14589950f62 0x110447c89e105b6 0x5e404e80ad015e 0x1f843f780bf18ae))) (q (q (w 0xc3c3c287b70f82 0x1b9c4df89970142 0x214c19680690d72 0x25044bb852b0bca) (w 0x24c7268a5312aa 0x152a05fc68b0d2a 0x315c1d083a706ae 0xc3c3db878502fe)) (q (w 0x214c47c837305b6 0x1a2c4cb89551282 0x3cc05684a881e7 0x265421f845b083e) (w 0x6046df8f8f0646 0xcb403480bf0d82 0x24c7268a530a56 0x1ed2049c68b0d2a))))) (q (q (q (q (w 0x1d5c49580bf85c2 0x267433e85cd11f2 0x2a5437389c7015e 0x1a2c4bb80690c0e) (w 0x1be2079c33b0d82 0xcec36086950d8e 0x7a4020417981e6 0xd741588d9d0e2a)) (q (w 0x1cf43b7880501e2 0x2f411587b10e46 0x76a0f4c17f059e 0x2ecc1348bc30ae2) (w 0x9fc16082c705c2 0x24ac6418ac9070a 0x2842e688f903d2 0x265c0bc8e4d137e))) (q (q (w 0xcb434a895501e6 0x1a2c4bb852b0bca 0x34aa050c0930676 0x39bc4f08c9d114a) (w 0xce46568e0b06de 0xa342a040f38676 0x264c0f4c69902f3 0x343918431100a)) (q (w 0x24ac16a80bd0456 0x265c4ce88f901e6 0x29e45298e67137e 0x1a4049833b0142) (w 0x14ac19684ef0d2a 0x1a2c466868b12ee 0x3252049c32d09de 0x1a2050c0690aaa)))) (q (q (q (w 0x19fc59440f38aaa 0x1a62116c80313f6 0x27844ca822d10c2 0x12944c989c1015e) (w 0x14ac4cb84db13ae 0x24c70f88f905b6 0x8b6345853500d2 0x1b0411686e71435)) (q (w 0x28419684ef0d16 0x28634589550126 0x270447487d70e71 0x2da44f080ed1326) (w 0x27405783dd0166 0x23e425284bf0982 0x136c34580691c3e 0x23e416d886102fe))) (q (q (w 0x8b634580691c3e 0x139403784bd010d 0x171c26d8a9b094a 0x37cc6b48ea3008a) (w 0x3e3c20385570db2 0x1a5470a80f3045a 0x3e3a116c0691c3e 0x3cc11686950df2)) (q (w 0x1292116c68b12aa 0xa4e057828b89b6 0x14ac116830f952a 0xcaa116c0690126) (w 0x30641d083a5045e 0x5fc200835f060a 0x2654430899d083a 0x2a542fe8e15026a)))))) (q (q (q (q (q (w 0x214c19686890d2a 0x23e44aa82db0a56 0x28403480931c3e 0xc16345822d1256) (w 0x21840bf8fdf0d31 0x1f1438888f905b6 0x207c41188251542 0x387c4ce835f0eaa)) (q (w 0x24ac05080690126 0x25541828997045a 0x192c5ad436b8d16 0x16744e18e1707e2) (w 0x2e41178628873b 0x2c2b683a1074a 0x278c3e28711055e 0x1fec402880716aa))) (q (q (w 0x193c34c85151006 0x1a41cc8913073a 0x265c16d88530d2a 0x183a005c17f0d16) (w 0x13fc695823f0bb2 0xdac430800b06a2 0x8b4495830501e6 0x179419689550142)) (q (w 0x24c70f88f90a56 0x1c3a005c68b00d2 0x25045468f7d09b6 0x294c4ce835106d2) (w 0x7a2050c68b00d2 0x169440f89931542 0x1a5416a80a10d9a 0x265c0348e1f11f2)))) (q (q (q (w 0x2863458a53133a 0x2bc124855500bd 0x2844958cad1cde 0x2184345834500d2) (w 0x294c0348e1f1436 0x24c0058a790d16 0xcb427780690a56 0x44437e85d08017)) (q (w 0x13d426685fb0127 0x1443a487df0fce 0x316c193881d09aa 0x214c34489410916) (w 0xcb420e868b12aa 0x23e44308b0e80a3 0x42c5a080ad0143 0x208c3a487c509ea))) (q (q (w 0x3ce3458069103a 0x23e443087bf02f5 0x151c53a87492086 0x3cc4e4825d1962) (w 0x1a420f841d00a2 0x1a2c4aa8229065a 0x3cc57c8dd880a3 0x7a626d84c081e7)) (q (w 0xe541c88b8301ae 0x15c44c9422d80d2 0x1dc47568f6d060b 0x2b44a08ecb045a) (w 0x1da43e280a100d2 0x250462d881f1046 0x2554028899501e6 0x38544ce8a1b0e82))))) (q (q (q (q (w 0xcb4277841b0cb2 0x149c64a8d010a1a 0x8b634580690016 0xf5415281a90971) (w 0x28408580ad1986 0x208c3a487c509ea 0xdae3458069103a 0x2bf437c81811329)) (q (w 0x265c34a80690d8e 0x65425c43918d16 0x1d432482a5025e 0x2b4661802707aa) (w 0xe742a0439580d2 0xe5447c864f073b 0x1a41b583911c9a 0x25544cb84ef0d2a))) (q (q (w 0x104077436b8d16 0x136c38a84c1054a 0x1cec388835b00ce 0x1a644958805100e) (w 0x218477382db02fe 0x7846d581ab11f2 0x1302077c68b00d2 0x6f4195813d1dca)) (q (w 0x15bc21c844709b6 0x1f1438886170cca 0x201c3718b550e76 0x1a641a88803100a) (w 0x23e4430817f0732 0x1a541ce88530d12 0xb644cb883d00d2 0x4f634589551226)))) (q (q (q (w 0x13041e186ad0925 0x2b466184df097e 0x14ec1ce80ef027a 0xdac29a846d1436) (w 0xcb4277869512aa 0x149c64a85290a1a 0x1a40058d010452 0x3be345822d132e)) (q (w 0x12fc124849d1941 0x286c374825b144a 0x1ac209ecd010a6a 0x1a643fd811911d2) (w 0x23cc12f82c91282 0x91411f824910c2 0x289456889950bca 0x1a543748bf1073a))) (q (q (w 0x3254680850d10a6 0x13bc09e89970a4e 0x23a08cc0690d16 0x29443e2825d02f6) (w 0x2b92047c7fb100a 0x23c03989130a82 0x1a447c8861011f 0x1a2c4cb88530d2a)) (q (w 0x4f408c899d1c46 0xcb4277822d01de 0x340411485270a1a 0x3be34580690016) (w 0x2c2938c951ccd 0x2c34115411980d2 0xb24177892b0a82 0x91412488f30932)))))))) (q (q (q (q (q (w 0x23e434a86e9144a 0x4f4047899c827b 0x1d044cb811911f2 0x325428688530d2a) (w 0x25dc68082290a4e 0x26fc19684ef119a 0x1a4005868b01de 0x46633d8996811f)) (q (w 0x26746588af31281 0x1d2452881191c2a 0x1f043df87bd1256 0x23e405082db02c6) (w 0x25dc2938c950a1a 0x26fc19684ef119a 0x2c047895501de 0x12a08cc68b00d2))) (q (q (w 0x1d242578c570782 0x20742208463105a 0x25040aa88b5103e 0x2674028899501e6) (w 0x143442986591c2a 0x34041148527192a 0xcb427788cd12ee 0x23c4aa80ef137e)) (q (w 0x464056868b0016 0x6ec5bd405180d2 0x135439880c5059e 0x55c42987012086) (w 0x3ab453a875e818b 0x31420e89950ae2 0x2445a0894118ae 0x325428684f50216)))) (q (q (q (w 0x255468082290a4e 0x46405680e1011e 0x12bc1e0846b0ed2 0x13bc466882d0962) (w 0x1a400589bf065a 0x24634580ef12ee 0x29d42a084fb0d31 0x1efc1f38175155e)) (q (w 0x1a5455080910e92 0x25dc2938c950a1a 0x26fc19684ef119a 0x2c047895501de) (w 0x1444cb811900d2 0x154c4f340918d16 0x2d0449581b50d32 0x29d4489854109f6))) (q (q (w 0x5d40be8629155e 0xf9c61485670216 0x2443db87c109ea 0x4640568051132e) (w 0x23344df808f12aa 0x325411480ef12ee 0x2c28685271a02 0x1a2c34a806910a6)) (q (w 0x2d32005c32d09de 0x2972028c46f08d6 0x1ba452286bf0a4e 0x14e40a486c8811f) (w 0xe2c14b409189de 0x1a2c005899a818b 0x2e042ed400b8d12 0xbe41798f4b01df))))) (q (q (q (q (w 0x347c51086a90ab2 0x26dc03484e70b3a 0x139c23e40f38016 0x167c2d18f4b123a) (w 0x3cc4d280691336 0x2a4a079c00b136e 0x24c208cc8d1163e 0x23fc4be898b1632)) (q (w 0x118c26b8702827b 0x14c20a4c8ad0882 0x30c02341559a6a 0xabc0d881b50182) (w 0x1a6c27a4047855a 0x1efc41687490962 0x2cd403440c18f82 0x55e71c859d0187))) (q (q (w 0x167403484e70d51 0x26401c898482eb 0x6d64aa875702c6 0x15845b882230219) (w 0x5c45f08ef31d2a 0xfc451e85070a6a 0x15cc375899d13ae 0x6d44bb8c0d09ba)) (q (w 0x244c49580690566 0x23e417989551a3a 0x1eca0ddc68f05f2 0x1da4508878509da) (w 0xd7c5498acb12ee 0x139c6e7899d0eae 0x1a40dd89930372 0x244c0ab892b0b3a)))) (q (q (q (w 0x23e417989550592 0x1a3c71c817505f2 0xe442e81b48447 0x2a5c116cdbd0dee) (w 0x169c27389930d46 0xbe447c8223132e 0x1a4489817505e6 0x55c4958e390b3a)) (q (w 0x38e446281578d1e 0x24aa079c06901e6 0xbe43e381758eae 0x1aa452b8a21133a) (w 0x18f44bb86410326 0x88e2ce88350d5e 0x96e2d68763120d 0x96c56784d10405))) (q (w 0x243c2d6897c8407 0x80c3e38b4684b7 0x26417c879704b6 0x64c3548a571442) (w 0x4342ce88350dde 0x1a4273822300b2 0x407 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1677910021),(2,1787965338231652356),(3,140754468831429),(4,136903023509662),(5,991307),(6,4685968440714922221590),(7,4868347815329626889693385250553912),(8,1139539913106489500),(9,981874339568910491),(10,981891931754954907),(12,13825851550),(13,13909390027611965939753),(14,342297763620552713),(15,1261091464453488645),(16,195720318353413),(17,767598993767958985974502326310),(18,111225344855154132972478505),(19,1148536116775075993),(20,94569275629730),(21,31904879653170560464841916741084209207),(22,215425143324316055107249823748),(23,1148557008704118953),(24,1139527816263950489),(25,1139515171880108180),(26,14228062292),(27,12953395353),(28,2089179),(29,140754468831405),(31,17716936713),(32,17717067785),(34,11275534473),(35,51512615171379102132344893827237470249),(36,623987674153071910581083013212),(37,262466865186226009010262474756),(40,31435871762646292033560651),(41,15906611389),(42,15975389310328519335961),(43,1765472632016846924),(44,16980582587),(47,13691617436),(48,1139530560546144346),(49,140754468823233),(50,139104396075201),(51,213860246470686),(52,212),(53,126458200178887),(54,77380587588807590004719776),(55,117111008805013),(56,1049465721267609753),(57,117111680147625),(61,6490965355116636272063490575269944),(62,9371810783939551117471),(63,84630378541953475510697992),(64,9408979017502830321823),(65,127006210973865),(66,1058466873409495223),(67,1148518522038804630),(68,11437553330685716389913),(69,4685869359322552852505),(70,13020446739),(71,1148557009039827137),(72,115461271264297046370148443),(73,7890753642796322161654097143742491),(74,1144028117692047542),(75,106663500800149),(76,17047691390),(77,873787398487720084),(79,1243039678521843730),(80,106391080481276311880040513),(81,38387564223372725263753264),(82,855787295844196519),(83,139104932790465),(84,12953264249),(85,8154433759264740941960),(88,9445881497456609804470),(91,147290334891500605585932112537883296228380032330810402523547099140),(95,130304544530597),(96,7160170959791238741227288782372951),(97,16712007863),(98,140201558532279),(99,5192928283219166417616382098653367),(100,122609909481630),(101,136905305702511),(102,120410818961567),(103,14130498728525377642521),(104,1121528264315969647),(105,1049465171914481850),(106,968380584794800279),(108,819744752983539863),(109,963859941059395735),(110,963870386419859607),(111,886440030384639507981885308966),(114,224855362748446),(119,5111783787106125960126300939288700),(121,16912293963),(122,14630756442),(123,136905305038960),(124,990909029164458135),(125,1044953873960206407),(127,115461787800179096549769316),(128,129758010237125),(130,38386752372952306028978201),(131,1148554809949479105),(132,1121513418089767048),(134,16711630906),(138,529896372116492793978941063256),(139,255943465721080584165211313218247484937959382246981636),(140,4685882858026203275302),(142,873801142919995547),(143,986394981894955163),(145,873801142920011931),(146,72846562344937562287153328),(147,128655813992631),(148,986394983572717723),(149,75264266333643692385353882),(150,8633950029289935356063),(152,9335034398176925941915),(153,981891933634019483),(157,33618105931666944952287266946092745903124066410500),(158,594277113210177731492743872577),(159,129660688624812113319378964),(160,10805797016),(164,479136183723396651758895032078049887854596),(165,101165875576984),(170,1135028616763637924),(171,138549740413033),(175,1072084487135500449676905406486),(177,3394610784961766547481),(178,1139547607875846296),(179,136904634491092),(180,119857237680279),(186,7084369449262349213721),(187,18777536205649735363875465815851868185),(188,76473708743165973470519401),(189,12986931216290182045721),(192,140754468823253),(193,9445872496306011209884),(194,23576857594774246886965252),(195,105563922088092),(196,349852647387942753031700115698405355077790),(199,264949695960984680731255267350),(201,1148557009912398040),(207,12617973923),(208,732891939054790170753278222374),(209,22971214066320769101824004),(214,927844889882189994),(218,75262716271145516704129049),(221,616566985905080841739735203965),(222,34155143069421829622292484),(223,13208364209916567019555),(225,10846928735012546469922),(226,71938096822548198619160739),(228,990910679573176468),(229,9482766001496129183897),(230,127007888703656),(231,8892402627246200119465),(235,1121528264114495681),(236,9335174016365799858329),(237,1035923583082487970),(238,873799494055248023),(239,138553096568925),(244,122060220833942),(246,120960776315075),(247,573066081850701901132260924682485511692296),(251,9408979020254696603841),(252,101716705083529),(255,9187514497032538030144),(256,11275313192),(257,139104932773993),(258,14315182367886666858500),(260,5152346130131045335198107880374331),(264,471004797551800011190476262536428080349188),(267,75264303209102596143120536),(270,1139531665695416468),(272,11474370266987869167657),(277,1540281106178695193),(278,42706561148377225647349114571407679513),(280,11806407135271382786080),(281,1148545463831945385),(282,8892303535410014355625),(283,128452316392185424108691497),(284,7084405511049885106344),(286,1053964920901877919),(289,42706337999778904134067996359914872968),(296,12214509622),(297,15680241428791552679983),(300,1396146674501804054),(302,210015244501039),(303,1139530565042913444),(304,9445881501854723432632),(306,76776087826070366389461184),(313,5050914267209786748025937901084727),(316,11806208973588639588377),(317,61146779990770796269367234535008468996),(318,65289336950628409626771604),(319,117658147291287),(321,111225344864161332294328365),(323,74962256307227312466083964),(325,120960709206164),(326,1139541013356355753),(328,864788446912544936),(329,120960709206173),(330,140754200223928),(332,131955422773452),(334,16644571200),(339,38387564200851427719569446),(341,136902151209108),(346,9408767320282461683875),(349,117660629852224),(350,139104932937947),(354,140754200231993),(361,864791195288543289),(373,11806767449630455439385),(374,131406606549147),(381,1080990366620786742),(382,959373385875783842),(384,1148554810351870121),(386,15771418724),(391,9335137999114123010261),(398,995399983804268701),(405,37479504587904174327562244),(409,112163139592379),(412,106115422937245),(415,1080992568865448047),(417,14630723674),(419,7896035226495579611288),(423,767599597861852779397077336086),(426,1148554810150625467),(430,117579473290164895983525910),(434,427412432859333708665878816354712972050436),(437,344405636525056763087213742072121478840411),(438,19647258443769187041361961),(441,963853891261988953),(443,117110270623897),(444,9408915964910835785887),(446,8670942609273540518052),(447,1148554809949536449),(448,767595367802183902929842208827),(454,84628054292737532555870216),(455,1148554810352263390),(457,115461787683056913834795062),(459,132507192090782),(460,4464621008333893345305),(462,77078171666475292189139049),(463,51678850119890345214028824538713088041),(468,136901815623828),(471,1080983765860089951),(472,5030631862445860309283409430380680),(474,64684689514837961170157719),(475,77379997207428838781845688),(476,51509349599442625887765859588190183428),(477,981889734610804891),(479,178126521458757),(482,119860593516741),(484,106115422822564),(488,1720444883825385534),(489,75264487766632369961230448),(493,7896062248093343768728),(495,13208364209916567281731),(497,1468220762757849154),(498,1468229558850871362),(499,12987052815129657401376),(501,6511270041899372307519077395922999),(503,136903627808937),(507,14130777953352347508762),(508,9408911461311745548457),(510,8117553799512148492474),(511,4685936921013544935465),(513,136354207547481),(514,2080894),(515,140202699579566),(516,1139540462795399356),(519,756673460700635161),(521,16711999671),(522,1080992561953177711),(529,521355292724600828397965944207298911912043),(532,130306960367764),(536,1144046254197366884),(540,96722920871109212194504764),(545,7933059326179420733602),(549,16107839691),(553,981884782848499766),(562,96719673888330479517024297),(563,210015244394575),(568,108207716049329909171789894),(569,115461787854225593566183548),(571,623994323983120696275337805948),(576,1121523864859771033),(582,1513271052884099148),(585,968380583385440407),(586,13356014728647979868234),(588,139101174423716),(601,9298122889033189154871),(602,103366625961301252495564825),(603,9335110967620485685452),(613,255041945107354298127053152260),(614,856686849419560108615469981700),(617,106115422822563),(618,1747438439814627332),(619,1769956437951479812),(626,8855482113104178364552),(637,819747499278868537),(638,7121289989798891954336),(640,120960574922900),(643,8523364153083901010072),(645,70730278001244872233148578),(647,1783467236833591300),(651,1121496923670569111),(652,9408961006404600709278),(656,990912327162749082),(663,14228570166),(665,9187559539625948782728),(670,12988048107348435787808),(672,136350717059177),(674,12617982822367774367769),(676,109411956134739388330729507),(677,279798025736176287515788148740),(679,136355549347945),(681,864793395251150911),(682,120960709206221),(685,139652943790294),(686,41376116052001490285968093129451798619),(687,8080547705979137245346),(690,77380661416332226488606871),(705,217708537167902),(710,1558296054712688666),(711,215509513912350),(714,9408920470160737034395),(716,13614206068893830946841),(722,38387859393793702656196664),(724,9335047913925221064853),(725,15704465514),(727,871574472272491419320879611990),(731,15704498285),(736,3357699265372736503833),(742,1802393),(746,4746613736370875427732750191829054),(749,628949711471060333078961651836),(750,5152326321277028057713864044576872),(751,4685882870672667492414),(756,140754603065503),(759,94904108344014902129033275),(762,77078208564479684828078267),(763,8043645207329901330495),(767,8518876981115260021151677093994500),(773,138554573168874),(774,129206911778965),(776,8855504637149629292692),(777,12617996333166656741407),(778,623994323245079793242580648048),(782,1769950939722170372),(788,34155142983842989261160452),(791,13208440771110232580175),(792,6369310517924541341410599121682491),(794,9372081033454244331704),(795,38387342839917045445427232),(797,132507192058014),(798,136897520074852),(800,2040025),(801,1153061708514123951),(804,1148521271623278765),(806,112161730027669),(809,4685882870672667426838),(810,1135043461243666541),(815,8043645209528924586047),(819,108206830817305543899406374),(823,207266465562718),(824,9335138000213634621628),(825,139104060408012),(826,9372081028507380973679),(827,1139543212514050236),(830,112162736734356),(832,9445818464106941358256),(834,9445818463006825767088),(838,93696436884974090198638617),(845,873787398084059159),(850,140754200207543),(853,7932973750639003910292),(854,103365704179860),(856,8376907545761727824966402764660740),(857,1121528813802274917),(871,14093884489946221781051),(877,1148554810352263352),(878,1153061708313059515),(887,16980582641),(890,1121528812796551361),(894,1751970081485447198),(895,1153061707239121071),(896,225328059175747842285173432324),(898,4665506394781947418004091710013592),(899,77380661375806427918680254),(900,990909029164458132),(901,3383639),(902,4685954937063872380966),(903,8744747601617900372123),(904,3547457),(905,53171411944247781251359023818839785476),(907,3252489),(908,264946674236686412472698241028),(909,22972025741072761161400324),(910,15237474509734327803945),(911,124825059142337090847719446),(912,455617248347862550193281753182),(913,3514711),(914,1058450378654703789),(915,1153060608600088763),(916,767592345487634868557942292582),(917,34156102462244348481626153),(918,2842935),(919,3252501),(922,10330568530182749233172),(923,3449113),(925,3514649),(926,3547417),(927,85),(930,2892123),(931,3416379),(932,3416411),(933,136905372786857),(934,3186983),(935,1724930340504166426),(936,140754200355029),(937,3449129),(938,1720444882952658999),(940,3547433),(941,1153058408100200601),(942,3219787),(944,129204160364709),(945,572004985794387993),(946,345768095281637989147335773720146124062754),(948,3449143),(951,3547447),(952,118210252169369),(953,1139516821147672730),(956,1139542662825345181),(957,139104060407995),(959,136903896244377),(965,314469112544483328403635109920),(966,136353804124255),(968,5111736730573446934779106085896251),(970,140754468700353),(971,1080969474960334912),(973,12349407380),(975,1747458233507364940),(978,77078356174458872433131710),(979,106663500767381),(981,14094393464882962882622),(983,8855482109255820558472),(986,15906177189),(989,981877085327663194),(994,3514721),(997,3416421),(998,3449189),(1000,108505261770028966407053353),(1002,71032546349645473038950562),(1007,3416427),(1009,3481963),(1010,14130701413602044600361),(1012,1720444883825385563),(1016,3023201),(1017,1148554809747972279),(1023,36573732709034368734404633),(1024,13208440776058035019846),(1029,1121523315103948968),(1030,136904768659609),(1031,3416445),(1032,140203773485214),(1034,5152346123481363049529385952411736),(1036,1148557009375518942),(1037,11806208974138462511129),(1043,70730351788231613841064088),(1044,8486331036854419472534),(1046,3449175),(1047,136904701550776),(1048,101166345371796),(1050,139104932921537),(1052,8486258940773246214184),(1054,864783495015989297),(1055,136904701550785),(1056,136353804386393),(1058,77380587467209850577829952),(1059,314465182982266336189729808409),(1060,127007888785557),(1061,127008492937366),(1062,7969952820925654655112),(1064,968383334245130398),(1066,106115624296618),(1068,118761551593629),(1069,5152356031837970888818363579826270),(1070,119855156854877),(1072,83571004702809),(1074,77380587624847382743548010),(1076,119857170538645),(1078,819738699427684393),(1079,864791195288797241),(1080,136347026006057),(1082,7969952820926124441736),(1084,1153061708111732919),(1086,1148554810352132283),(1088,16711999641),(1090,628948501401533539093289041942),(1092,1720444882952609847),(1094,14094177265709348806750),(1096,76473413595262445197820052),(1098,13355951675504417628234),(1100,115461271264297046370148446),(1102,13245226149773696229417),(1104,14094177263506634293307),(1108,1153061707239088311),(1110,12986931216839401283609),(1114,38386863175029883291574331),(1116,927847638929727662),(1120,15237402452140289875993),(1122,16711852201),(1124,38387564200831634161197094),(1128,1720444882751332407),(1130,38387564218865824484016169),(1131,3468379743009133297689),(1132,1724930340235698198),(1134,129206912041109),(1138,14631469146),(1140,1080992568865316964),(1145,77379406785514941327999128),(1181,127007888523413),(1183,15503892629),(1185,9187442426242279981208),(1186,16912810024),(1190,16711885015),(1203,959373385607217314),(1205,1400689308939542583),(1206,117659958763574),(1207,8892375605648435757214),(1208,127007888736440),(1224,869298094726267039),(1246,1736825),(1249,136355549855849),(1250,9150269673678358126647),(1251,8744716069821761413304),(1253,12214804534),(1254,12885893184),(1255,34155364430348514710855705),(1259,127008492937429),(1260,16711999657),(1261,106115624296602),(1262,5111697114678801073203759654248513),(1263,16107118704),(1264,139104127639708),(1265,3383607),(1266,8782516118614831367528893548584985),(1269,2039977),(1270,139104932954305),(1271,11437445230550160171049),(1272,11437373172956122243097),(1273,8781650092566125297735),(1274,636377956280511531664539320489),(1275,633901773416957429610569990296),(1276,1148548761293119647),(1277,3481959),(1279,33249297426074484129325094),(1280,1148557009375445199),(1281,38387859380283453932765240),(1282,140754468577483),(1283,1148554810352296158),(1284,272378244514415684236087730212),(1285,41875428426496091896392134494203469925),(1287,628949711471168441462466191529),(1288,9372081025208846114927),(1289,9187446928742664175768),(1290,13355951676603929239594),(1292,1121518367436087446),(1293,139652607279199),(1294,130303403532450),(1295,210015244632155),(1296,136904768684215),(1299,140204713017537),(1300,136901479940246),(1301,3023169),(1302,118211795796118),(1303,1558366973414039626),(1305,3252551),(1309,828762948092846230),(1310,127008023158934),(1312,1153058408301600951),(1313,1139547609419489463),(1315,1724945184716423224),(1317,1148548761762652311),(1319,83569595129889),(1320,3383679),(1321,140204712886465),(1323,136904768684201),(1324,122610245099694),(1325,100616656699542),(1326,139101912703165),(1328,106115624263830),(1329,125736255201705019729969207),(1330,210015244476478),(1331,140200686084250),(1333,140204444549313),(1334,210021687222334),(1335,1153058408234655928),(1336,9372081033454043005112),(1337,1121523864994226360),(1338,117110606323865),(1339,139101174431892),(1340,139104395894977),(1341,1153061708514517182),(1342,93700606277005850618298406),(1343,990910679573176515),(1344,65289853436949423361040520),(1345,3481897),(1346,136901949841558),(1347,1153060607593291933),(1348,139104395944129),(1350,139100973129882),(1353,11437553318590484504614),(1354,139104396091548),(1355,1121528264114495640),(1357,8560262145932539855043),(1358,100616656683156),(1359,1777817),(1362,16913317990),(1363,1053962723825197228),(1364,886423103283045288725422334016),(1368,11806208971939909074975),(1369,140754200232129),(1370,855785096552456355),(1371,140754200232119),(1372,1144019870952112191),(1373,117110606168217),(1376,4685968442364458041376),(1377,228706942173246),(1379,210015244443710),(1380,1148521271623344282),(1381,4685968424769855873062),(1382,13208440776058035019814),(1383,131948912304215),(1384,9445881522746786586777),(1385,14094132197271106232379),(1386,1035929081647267990),(1387,76775607953990680858509482),(1388,9445881522746249715900),(1389,136905372786872),(1391,11437274092115052650518),(1392,11437373174605591011353),(1393,1153060608331489449),(1396,136901815623844),(1397,115461271264300344905031774),(1398,14094456518567757906007),(1399,38387564146788438833963033),(1400,1053947876122378273),(1401,1720444882751332411),(1402,9408767322481753350302),(1405,1139532766214004938),(1406,1720444884228071518),(1407,4868347823188013733157288264327270),(1408,111225344864161882050142249),(1409,1148557009912447166),(1411,12617996333166656675865),(1412,11476992165),(1413,9187514477238241476767),(1415,12986931216839938154521),(1416,140201558532283),(1417,127557309063304),(1418,1135026967227105375),(1419,5111736737222907958637723760074838),(1421,3449191),(1422,1148554808674230455),(1423,3137847),(1424,13208364209916567019561),(1425,1540297599121809430),(1426,136904768676024),(1429,767599599632848366691696312446),(1431,140754200223897),(1432,1076489516310028442),(1433,1135012669415194657),(1435,74961259993875254596665493),(1437,4665494001476583029073111455039543),(1438,1148554808674230456),(1439,111225344855152482161532969),(1440,918837139931873428),(1441,117109331099801),(1443,136905304703000),(1444,115461271246285946663985246),(1445,1144028117692047546),(1448,14093884491596093415511),(1449,1720444884026400827),(1450,3481969),(1451,8080547705427703546004),(1456,14630469717),(1457,1139543212782231701),(1458,981904030073552986),(1459,128656686538949),(1460,15503384725),(1462,140754468700347),(1463,136901479940119),(1465,140754200436951),(1466,9445881516151394648251),(1470,11437445232199628939305),(1472,1148554810352271576),(1474,1157531219791372454),(1475,77380661380294631497326750),(1476,1076488965346123938),(1477,314470926191660845254394208311),(1480,131957302050973),(1481,122606352302232),(1482,14094177263506634424379),(1483,111225344864161881848815657),(1486,136903694680233),(1488,972885280779018311),(1490,1144042963648503908),(1491,1720444883825385566),(1492,104466155413652),(1493,581897108391447251956257972360),(1495,12618257548542382628919),(1496,38387564223372725263777840),(1497,855787295844130979),(1499,972894630185492665),(1500,1135028616763637933),(1502,16913170516),(1503,11806208971939439157275),(1504,12618144953603694714950),(1505,1067481766225600674),(1506,132507057873052),(1507,122608164495519),(1508,3088747),(1510,136901479956628),(1512,118209782268057),(1514,12618117933655130562585),(1515,128654538793125),(1516,819747501359702073),(1517,117110941876381),(1519,106115422855337),(1521,139652608213087),(1523,1153058408100274329),(1525,1153060608600088769),(1527,995415377638293668),(1528,1148557008972718273),(1529,228706942304350),(1530,11437553315291949621270),(1537,11806425149670160670745),(1539,138553095659610),(1540,93698835407597418945372182),(1542,1153058409375523029),(1545,14093884491596361588791),(1546,136903963353236),(1549,128657827389637),(1551,13577312605488242532429),(1553,6198790603742216781847),(1555,140754200354969),(1557,864793391560163391),(1561,140754200355031),(1563,127008022667414),(1565,11474167581911739138080),(1566,1720444884228071511),(1567,9150639029325103300719),(1568,4340911079168276204407043614244884),(1569,9187451444438664585364),(1573,136905372639425),(1574,1445689569273405466),(1575,1585318751787130912),(1577,76776087826070366322352320),(1579,1558297154224087069),(1580,8855482109255082344584),(1581,1720444882952659003),(1582,1053947873505157184),(1584,1139531116745236628),(1585,120960709206212),(1587,96718751334932021290401817),(1588,13208364209916566904867),(1596,100065961246871),(1597,1148544913002586302),(1599,136901949841574),(1600,614090803521164625594140655768),(1601,1148521271623344298),(1603,111225640025578958186094633),(1604,8744810636617775857818),(1606,104466155413658),(1608,990912328102273181),(1610,16980213949),(1611,117110606332057),(1614,981901827359596693),(1616,139101174268052),(1618,1139516821349032106),(1619,1148557006153932970),(1622,139101174423700),(1623,104579020214661951943041087),(1624,115465181766875636000587867),(1625,1139531116543770772),(1629,1720444884228071486),(1631,9372022455321329320094),(1635,139100771614868),(1640,1540281106246066198),(1641,1148557009375445182),(1642,1720444882751512638),(1643,12618144953603694714902),(1644,1148536114761744543),(1645,693273021577830176428665282580),(1648,66801195250985285234892936),(1652,1121499672852316308),(1656,1139531116745236676),(1658,140754200207553),(1659,1121526613773295805),(1661,120960776315037),(1662,6288116494234704843226664334442552),(1663,767592345487454656394670039081),(1664,139103053717676),(1672,140754468823260),(1673,1153060609002799291),(1674,8892402627247341215897),(1675,126455112474729),(1676,1121517267924459716),(1678,16711622793),(1679,136904701575337),(1681,13691756731),(1684,13355951676603929239626),(1685,139100973129898),(1689,120960776315033),(1693,1153061707239186583),(1696,8855513644349823500479),(1700,616563659809352239834249511062),(1705,102265051635863),(1706,140754200207529),(1711,122060220833999),(1714,1148544913472209071),(1715,963877533245440151),(1716,1148544913002389679),(1718,71939794188730202729169068),(1719,529874910657559278067326132249),(1721,986405430141468826),(1722,4685968447862754492454),(1726,819742003801809045),(1727,67103352950425747769720981),(1728,1153061707239137467),(1730,140754200207513),(1731,130304477339796),(1732,9298154414233064259756),(1733,9298154414233064259749),(1734,2292177235816917483830473052839958),(1737,1144019870682701883),(1738,130306423758996),(1739,130304745775252),(1740,140754468315284),(1745,121510733455532),(1746,9335137999664885350570),(1749,1139528917520294041),(1750,869297544769233062),(1751,74961259993876903864107172),(1753,139101912670395),(1755,14362288214),(1757,14362320982),(1758,16913186902),(1759,140754468872405),(1761,103366442426531),(1762,11806425149670294888473),(1763,1139547610694721729),(1766,140754468831445),(1767,140204444623061),(1768,5030577388247358427815336102264892),(1769,8633941001195530043449),(1770,864791194214801465),(1771,136903493345449),(1772,1139539911093215405),(1773,1121518367436087494),(1774,17181909145),(1776,1040432681274646678),(1777,767597786244073872459924201513),(1778,12214837302),(1780,1148519072331587750),(1782,1080961229026295973),(1783,16711868585),(1785,104465886994601),(1786,1148547112495603902),(1787,960726098539707297908343906326),(1789,127005875314838),(1791,127006345191593),(1792,633898146676441610717519790248),(1793,113262651236535),(1796,127008022913175),(1797,869298094726373530),(1799,17046683769),(1801,15436062822),(1802,140204713058517),(1803,1148544913002635438),(1805,846777896626626708),(1806,13208377722364716572713),(1807,120960709206169),(1808,1540297599121809478),(1809,118211795755161),(1811,140754468872365),(1813,117659959255191),(1816,932350688801276086),(1820,2064632),(1821,16913465468),(1824,76776124715054914449670331),(1827,628946084140262173389234094118),(1828,14130714902957698392089),(1830,17047683198),(1831,1144046261109653599),(1832,1148554810351870127),(1833,117656267817055),(1834,117656268021855),(1835,1144052858179518559),(1836,136905372401817),(1842,878301993499820183),(1843,117110941909145),(1846,128108004565189),(1848,112163139543204),(1850,128107803222173),(1852,102265185853589),(1853,7859231815839406907541),(1855,792336636875754982466774286377),(1856,623997044287544232328415273111),(1857,14094393462682865885246),(1859,1121525515469766839),(1860,579425458704555281634485403748),(1862,138554573144173),(1866,38388006882157006745313305),(1868,6490965349072007173954057730981920),(1869,116558635663509),(1872,8228234263954539790498),(1878,103365435662484),(1879,8707723493685574607012),(1884,103366442459305),(1885,140204444623001),(1886,94909827262544455701856282),(1888,112163139387540),(1892,117110941900953),(1897,103366643802266),(1898,1121525515268055208),(1899,9297996782744386895935),(1900,122608030015637),(1901,76776087826070365315530935),(1904,115759332993862430792024089),(1907,103366375317668),(1910,990912328102264981),(1911,8670942610373790417079),(1912,11879686292),(1914,77379406785516041108062366),(1915,139102516715709),(1916,9408902456310104449197),(1918,136351656484918),(1920,963872583362273338),(1921,74960485185578815330648212),(1922,7896044202903743242303),(1924,115461271246282647860666462),(1925,767595368392479715489584840816),(1926,8486367067297953923135),(1928,106663500800151),(1929,115461049885357062149365854),(1930,6490995065677579202263680627499114),(1931,115461271246285942704291899),(1935,8486367065097252626491),(1938,140204444418241),(1939,14094393464882962882654),(1940,113811936993429),(1945,623994323835375601401323315324),(1946,1148554810352296126),(1947,1148554810351902895),(1948,11474739607242592477278),(1949,9372062987717371166783),(1954,75264229323048209081565344),(1955,628949711139100004544542638142),(1957,16913399920),(1958,5152326321277028039691765195538526),(1960,111225344864161881983033385),(1962,38387342839918694712868896),(1963,886434589258986329051547631702),(1964,13208440770560342220841),(1965,616549453454961987579636678759),(1967,14363033686),(1968,1121502421362950292),(1973,855787295844139173),(1974,93698835389605563578744891),(1976,927846539149631651),(1977,111225344864161882050142255),(1981,1878061525001658442),(1982,1067459227311104173),(1984,873798943896707223),(1985,14295793817),(1986,140754200363191),(1987,4685968450062046019646),(1989,756688308402659385),(1990,1121518367435841698),(1995,8892393614000101343428),(1999,1080992565644075062),(2000,8855482109255216578696),(2002,954852741670437013),(2004,855787295844196525),(2008,14765695129),(2012,15385093524711979917386),(2013,628949711139100004545482522748),(2014,15385093524711979917354),(2021,140754468692181),(2023,846779545894019226),(2025,58337681405931763935813792),(2026,631421964218832994419017760942),(2029,1080995317913796767),(2030,103366375350441),(2032,112162871017627),(2033,13355951674954393362506),(2039,767593555003750291345859493947),(2040,767595366990482119991082410043),(2041,16912678936),(2043,8633760835769153134616),(2046,176480139796542),(2048,279807698323495990642088534057),(2054,1080994218401947820),(2058,136904768675993),(2060,28413003779749664155688985),(2063,16912924726),(2065,12885925952),(2067,136903694557337),(2073,2292184664666115886695801392857120),(2076,8633932013241286017178),(2084,111225344864161332093001769),(2085,7464521014882104927849273736601665),(2086,1144046262451822692),(2090,4685981960310769664062)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2223197 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x88e48c85a31341 0x88e11185ad1071 0x88c31e84651225 0x2a5c1ac82fb07d6) (w 0x1e5c51082c90132 0x137453990150dca 0x4341018c0d07de 0x1a43778059106a)) (q (w 0x1be2101c6af0b3a 0x1844003852700e6 0x2da42b884a5094e 0xe744e184db147a) (w 0x1a410186590a82 0x1aec0d58bee800f 0x12942538dbf1a02 0x136c51e8b6918c2))) (q (q (w 0x6ac152425b80d2 0x1a42528d010d76 0x52409b83a0852f 0x70427a87c50e22) (w 0x4643a48823104a 0x3cec1668a630eaa 0x8a40d58ee71266 0x147c68086bb131a)) (q (w 0x5fc70a88630a1a 0x24044d886f312ba 0x4de00580691b56 0x2a5409b85550ce5) (w 0x1a426d8297015e 0x263209bc00b1362 0xab629a853915f6 0x106c15681371b7d)))) (q (q (q (w 0x268c00580691362 0x3cc00589b104b6 0x29e4121830284b7 0x34540e680451b7e) (w 0x275c51e81710c76 0x96c48d85a31346 0x39344cc859d09b6 0x2c00389b11c2a)) (q (w 0x1e079820300d2 0x1a45718a791385 0x2f449942438406 0x10544208083110a) (w 0x240412186f31386 0xd14363897f006e 0xa3c47942438406 0x96e54a86c51a02))) (q (q (w 0x90c2a08a791361 0x90e034820309de 0x2a244d881791385 0xd1410180690812) (w 0x1942b889c282f3 0x1c0bc898d0486 0x19607982030016 0x1a40bcc0ad1d59)) (q (w 0x90c3b189008487 0x25744e180831266 0x340467d428f8406 0xace0348609152a) (w 0xb8475c8d010d85 0x1a415987631266 0x2a547cb805e8567 0xa8468080af093e))))) (q (q (q (q (w 0x1d8c49982e11d72 0x2c20d80690566 0x25fc07989010567 0x25fc14782430016) (w 0x80c032895d000e 0xc32147c00b01e6 0x1d1c0d384b10d36 0x207c40e8b43105a)) (q (w 0x12a43c683d7158e 0xd64293897f0806 0xb3e03480ad12ba 0xf042788139022d) (w 0x1f14257830d0ad2 0x2074411882d0e8e 0x5fc563808b103e 0x25fc431878d1082))) (q (q (w 0x2c480895d06b2 0x32544a4843f059e 0x1c14783230676 0x2c079820300ca) (w 0x181c1ec8f96822f 0x15d401441398a4e 0x182454a80af054a 0x168c4d186c300d2)) (q (w 0x266448d8139192a 0x80c08b85411362 0x3cc034841b0016 0x133404984d4851f) (w 0x1d243ef8c5709ea 0x2b1a049cc5b103a 0x2d041a8810b0e9e 0x107404989491a56)))) (q (q (q (w 0x2fbc58485711356 0x25fc2be88630942 0x32542d189a312ba 0x106c4cc891b0272) (w 0x26c428f898d0a1a 0x340411481170a82 0x1a4147878d00ca 0x1c00580f30406)) (q (w 0x3f3c49d8b408127 0x2ea216cc069059f 0x207456383511276 0x42c09884f50e92) (w 0x263464a806905b2 0x9e40a442fb8016 0x9e47c1890084f3 0x1d243e2871118ae))) (q (q (w 0x316c40e8823104a 0x1e3404982fb1292 0x14a4680898d0452 0x4e4147850d0a3e) (w 0x15042d189b11346 0x1944ae81171236 0x2664431841b00d2 0x80c005800712fe)) (q (w 0x58c480406581e6 0x325404182431266 0x2574034850d0a4e 0x1dbc1ae8df68127) (w 0x235c3d884630e7a 0x1e34420817f0456 0x240405e895d059a 0x3ec408bc00b12fe)))))) (q (q (q (q (q (w 0xbc04982331266 0x26c44e188710a82 0x26e401c8e15131a 0x80c003897f00ca) (w 0x3cc2ce800b00d2 0x6437f86e0800f 0x3abc7d440658192 0x3060608b0e8127)) (q (w 0x3ce03484291a01 0x1a468086bb0d59 0x14d4281898c8407 0x1da440f875519aa) (w 0x106c4ae8f3b0112 0x22600589331372 0x1d243ef84cd1429 0x10541568949103a))) (q (q (w 0x26344dc8d2b0122 0x1024513850d075a 0x287402e821d1b32 0x26c417780291612) (w 0x29e46508cad14ee 0x26644318069068a 0x24600589ab0836 0x15cc2ba8493186d)) (q (w 0xb1c2cb84c684f3 0x15cc06a816b02da 0x25bc37c428f8aea 0x6b464182b707ea) (w 0x26c147812f1a56 0x6ac13c830301aa 0x36644b882a50476 0x147c2948d01192a)))) (q (q (q (w 0x15d42b9806f0a4e 0x38e4048828b00d2 0x1a42b9806f0ae2 0x210458342798aea) (w 0x2b843b687230f1a 0x2c480893312fe 0x17c6ca86c2851f 0x25c418181ab1a02)) (q (w 0x252419d811d198e 0x1a42b9806f051e 0xade005895d0aea 0x5bc096828f1291) (w 0x1bc15b809b01ba 0x15c42ba80690ae6 0x13d2096c00b12ba 0x1d24210841d0e02))) (q (q (w 0x8a43b3850d131a 0x2b7c2528c61031e 0xb2407e891b0052 0x218c4b882a51d5a) (w 0x1a42b9806f1332 0x2c2b889ab0aea 0x17bc2ff40fd8166 0x12c43d4882d0e8e)) (q (w 0x149c6b98403131a 0x2cc07e8323192a 0x1bc20d88630136 0x15c44d585750ae6) (w 0x2c034878d12fe 0x149c7d840fd86a6 0x11a0c7c069192a 0x108420f84f50e5a))))) (q (q (q (q (w 0x1024023c50d131a 0xb2448d8a1d0d86 0x63c4b882a51d5a 0x1bc1a980fd0216) (w 0x15c44d585750ae6 0x1a43c6893312fe 0x42c02340fd8016 0xc7c2af86c306a2)) (q (w 0xa45848a1d1752 0x331c75682c91236 0x3f44a4833b192e 0x1bc499812d0f1a) (w 0x26ac2ba80690ae6 0x2c4ae897f0ae2 0x3e046f081cc808f 0x3f62b9857505c6))) (q (q (w 0x6ac64a8d010a01 0x15cc0378a9d0106 0x20e0348e390aea 0x4b603485270a01) (w 0x26343c688410181 0x287410e84090a1a 0x1bc64a82a50052 0x306480897f00d2)) (q (w 0x3f4041812d825a 0x1bc71c895d008e 0x2c2ba80690ae6 0x15c4037809104f2) (w 0x1a471c85750ae6 0x26145d7892a8107 0x9e62098082831f 0xaf2147c9eb0105)))) (q (q (q (w 0x14a43bc42b78ae2 0x15c4037809b025e 0x1dc06e85750ae6 0x2b3c4be407780d2) (w 0xbee25785ae85c7 0xcb64bb85d512a1 0x63c2688ff70b01 0xa940ce82fb065a)) (q (w 0xf3c28686bb0702 0x1f343b4882d0f8a 0x208c1ee84a7094a 0x2bac7d0806f103e) (w 0x2f8c03b85730ae2 0xadc2ba80991572 0x139c54b87510326 0x1bbc003828f008a))) (q (q (w 0x43441a827900d2 0x1a4406808300b2 0x93468040778106 0x1b2404c424d8d86) (w 0xa3e320808284f3 0x347c51081bb01dd 0x160217dc2f905e6 0xd741e781e5040a)) (q (w 0x1dbc20c838d0562 0x121c23187cb0e7a 0x145446b87a90f62 0x2c5459984d10456) (w 0x263c43380070092 0x240c49a80bd12be 0x8166de899b123a 0x1a3c495822d11f1))))))) (q (q (q (q (q (q (w 0x3eea196ca97045b 0x2a5c10280390ae2 0xbe417d8f4b065a 0x347c16482f31a3a) (w 0xa3c35186a91442 0x16e403bc08300ee 0x89a102ce390107 0x24ea113c5710aea)) (q (w 0x26aa10cc0690432 0x19dc00889b111aa 0x2bc4dc82191a02 0x89c19d8cc7070a) (w 0x1dc0348b0904d6 0xd4448d82051332 0x2c04182df12ba 0x15d42b9850a8433))) (q (q (w 0x1a428f8cf10ae2 0x80c00a80c0844f 0x36fc33b85270a52 0x26aa101c069193a) (w 0x80c4d888d50ae2 0xe141c189b9044e 0x266403b833b063e 0x2c041891b040a)) (q (w 0x16c060420386a2 0x5ac1dd812f0266 0x15cc037809a8183 0x3182099c0690aea) (w 0x4cc0b580c11cf2 0xb7c4ae82190406 0x164c6fd82c70586 0x1a405980bd1266)))) (q (q (q (w 0x20c480820500ee 0xff2101c4ad0016 0x257210cc0690a3e 0xb1c16180c105be) (w 0x732060c27f1bf6 0x164c06081330572 0x106c10c807700d2 0x3060058083040a)) (q (w 0x359c099c06f0949 0x1292135c06901b6 0x304163806916d2 0x9aa147c0770b26) (w 0xa3c6ff8dfb02de 0xb7c587895c84d7 0x1f047ee80c1057e 0x32543c68cd1105a))) (q (q (w 0x9ac28685271a02 0x240403b80690b26 0x8644c68203095a 0x2c041841b040a) (w 0x1c645f889aa8183 0xb4442382591372 0x2574680822910c6 0x315c3d8876f2032)) (q (w 0x1ea43a484f50222 0x2c034878d0456 0x205212cc50d095a 0x257412c891b005e) (w 0x12b4480878d2032 0x2c499898d1292 0x9665298814805f 0x9644ae878d2031))))) (q (q (q (q (w 0x8640608933005e 0x240420d82051292 0x80c256800b0106 0x1e3c1df85808183) (w 0xd74158811703ca 0x1cf43b7846301e2 0x1ea43d888d70f96 0x26343c6822b02fe)) (q (w 0x1c03484970072 0x24044ae82cd095a 0x24cc48080890016 0x193476040898016) (w 0x276c7be86031612 0x30f41a889ab1a56 0x20b43b7881f13e2 0x246c58382d10f62))) (q (q (w 0x294c14689b90f1a 0x19dc2f289b10112 0x24044cc80770ef6 0x30419d8203095a) (w 0x2c0418933040a 0x13d408582ce8113 0x1e3411587a90e92 0x149c28f8d01131a)) (q (w 0x1a449980890a1a 0x12b400580831202 0x22610280c10676 0x1d2427a810b05b1) (w 0x34043c68cd10f52 0x12b4034850d0a4e 0xf6c56440f18676 0x15c420a41e5870a)))) (q (q (q (w 0x7944dc888504b3 0x89c4c680f10cee 0x30419d80890b26 0x81404180770016) (w 0x12b44208203095a 0x15c404840898106 0x5c46be88310606 0x141c4eb8a3d0b7a)) (q (w 0x20c005808912fe 0x3824034820500ee 0x2244bf85910986 0x22604180770016) (w 0x11a048c0fd00d1 0x20c0488e6700e2 0x34cc2938c9500ee 0x11e10280690112))) (q (q (w 0x1b0a038c2f51c35 0x11a041c345051a 0x3cc2544089953e 0x1dc0348dcd0816) (w 0x2572060ce39008e 0x58c5d482a1075a 0x340401786bb131a 0x102c2548cb30a1a)) (q (w 0x11c264807700d2 0x240449980bd1c72 0x304005897f0112 0x4b42de8076805f) (w 0x32b44ae85750ae6 0x2c71c8089005e 0x1a426d8069127e 0x914680402f808e)))))) (q (q (q (q (q (w 0xba023c1650f2a 0xa92017c0770b72 0x207c3e68581033a 0x268c00389ab174e) (w 0x14d401c89b9005e 0x12a41e785031332 0x179428f841b1dda 0x1a40058fcb0d72)) (q (w 0x199411781a280ef 0xc342208581037e 0x1f3458d874716aa 0x20841b48b8b03c2) (w 0x24cc104881f103a 0x4d43108cad0d92 0x17f400889b10df2 0x1c2f286b900ee))) (q (q (w 0x26e401789a310c6 0x14d4284810b0072 0x3f2c28189491332 0x3bb425483cf0016) (w 0x1de034851f0836 0xd144ae83f718b5 0x252403b86c30646 0x142408580391372)) (q (w 0x106c28f85030a6a 0x3c9a03bc0690016 0x26ac19f82870846 0x1dec64889e1152a) (w 0x140c29a8fcb00ee 0xbc20d86af0a3e 0x2c01c89b900d2 0x1745dc40779c72)))) (q (q (q (w 0x1a415686c88113 0x208471c800b0836 0x26643108acd13f6 0x2c01789a30372) (w 0x15fc3f78f508183 0x1c5908a091636 0x24cc4cc802f1346 0x19ca078c2850016)) (q (w 0x1c344d581390bfa 0x268c003841b00d2 0x26342a18e39005e 0x19ca07ec00b00ee) (w 0x38e420d80690272 0x10843138764825b 0x4b42fe85cd1356 0x1441ff80fd0366))) (q (q (w 0xbc4d180070806 0x25fc2a189991c72 0x25744dc8077131a 0x316c4a440fd8016) (w 0x1ef43a48a511962 0x6e408c412d8f7e 0x325c49982c90233 0x15820b2c06914ea)) (q (w 0x26c26083ed02da 0x15dc03780d51dde 0x2522101c0690af2 0x42c3808ce11682) (w 0x1d242c384f507ba 0x207c40e81b31636 0x108431387e90e1a 0x46449982031356))))) (q (q (q (q (w 0x121c22084c91082 0x5fc16b88ad0ad2 0x4b40b28901008a 0x1c20d89b9055a) (w 0x263401789a310c6 0x14344ae891b00ee 0x34041148527192a 0x4b600580691c72)) (q (w 0x15ec26086d50bc5 0x6a458483d501aa 0xa946cc80f3094e 0x1a42938c951a02) (w 0x80e2ab8d5e82cb 0x5960b284a10762 0x11470a84c91082 0x1a42938c9514ea))) (q (q (w 0x136c0b242059c72 0x325453a80451c2a 0x59671c80690a4e 0x42c1848ac91291) (w 0x1c4427a8c031b8a 0x15a43df87c90e92 0x5fc10281650f1a 0xbc20d8a751202)) (q (w 0x143448d8077131a 0x38544d88527192a 0x59600580691c72 0x185c30c85e31355) (w 0x67458482491412 0xa140b289331b5e 0x32540968e151362 0x106c03485271a02)))) (q (q (q (w 0x38e401789a3000e 0x4b6005895d1236 0xc0c2bc857712cd 0x3c430c85cd1356) (w 0x246c01789a300d2 0x3c6096800b12ba 0x3bdc3618a1d0549 0x15e42bb806f0952)) (q (w 0x24020b2ce3900d2 0x6741bb82a505d6 0x1a425483cf0b02 0x2522102c0070016) (w 0x300c0bb83231906 0x814056890105ae 0x1f7c3888a15040e 0x1fbc3f687f70f9a))) (q (q (w 0x26ac2f38619004a 0x268c00380f102ca 0x257448d8999005e 0x38e470a89b1025a) (w 0x3f2078c00b00d2 0x15dc37c806f0d56 0x13344d581810af2 0xc34185810b09e2)) (q (w 0x1da43a387491bc6 0xab4579881f103a 0xc8c19d894906b2 0xbc431841b00d2) (w 0x257471c8077131a 0x3f20b2c00b1372 0x38e40b286c3061e 0x59436086f900d2)))))))) (q (q (q (q (q (q (q (w 0x246c71c812d01e2 0x1ed424c40f18016 0x1b0c4dc80c11266 0x26c41a2891b14a6) (w 0x38e403480f114f2 0x382c4a440c18016 0x24cc1e0810b0e02 0x200463484f5183e)) (q (w 0x2c6c3a48b551642 0x1b2440f881d1042 0x1c20d8621055a 0x263401789a310c6) (w 0x29e44d8899900ee 0x3f60058e3900d2 0xd9c18380b506c9 0x28544f782b1041e))) (q (q (w 0x1f6c3a387df0ede 0x25240dc8e1d0fa6 0xb2416f8ca71266 0x8fc210841f0c32) (w 0x1ba4513886513ee 0x340411480fd1372 0x26c448080c10a1a 0x3c453c83451cce)) (q (w 0xbc4d1886300d2 0x266471c8077131a 0x27da060c00b1236 0x149c03940f195a2) (w 0x15243b240fd80d2 0x1cc30185551356 0x3f436185e504a6 0x20743ef80c100d2)))) (q (q (q (w 0xf042358acd1042 0x1b2440f8b1b1002 0x188403b898d0a72 0xbc4d189b91332) (w 0x90c71c83450016 0x3f60608e39068a 0x68c12f8c571291 0x8441df8581033a)) (q (w 0xa0c1298207031a 0x26ac2f28bb1142a 0x257437c81811b9a 0x200460f846b01fa) (w 0x1d243ef8b55159a 0x207441087cd1636 0x125c29c86c9103e 0x2634431800700d2))) (q (q (w 0x7844cc8e3900ee 0x26e431086590182 0x3f6005802f1346 0x37c50a818d0059) (w 0x2c6c3ef825301d6 0x1f043df87c30e6e 0x186432c8863000e 0x4b600589a31356)) (q (w 0x13540c6874d0385 0x94c14180df142a 0x1c5aa89fb0fc6 0x26ac30c865910c6) (w 0x37a0b2c00b1346 0x19940d787ef1636 0x1514059854b14b6 0x59439c87ad01d6))))) (q (q (q (q (w 0x784431812d02f6 0x1c028817f0cb2 0x186420e84211266 0x4b600589a31356) (w 0x19c06f82571429 0x1fb42a28b1b0fbe 0x59414187ad0fde 0x107432c8007003a)) (q (w 0x2c4d189ab0c32 0x19a0b2c0410e2a 0x1f0c41682530a8a 0x1c540b2817b0f82) (w 0x2bc4f0812d0082 0x17940f08069013a 0x2c4d1800700a2 0x210408b84a90083))) (q (q (w 0x1a4631897f0f1a 0x2c480895d03c2 0xb8402082a080a3 0x1e3442081171266) (w 0x24044ae81e112fe 0x2d46c640418016 0x143c3c9800507c6 0x1ddc186400589ae)) (q (w 0x1428a8327027e 0x24cc4a483530e02 0xb24210841f083a 0x26ac1148fdd04be) (w 0x62c0ca819b033e 0x2bc03789e100be 0x12b426d84a5013a 0xf541ec8c950082)))) (q (q (q (w 0x218c003806900a2 0x1dc4c6802f1346 0x5fc06089991c72 0x106005895d1202) (w 0xc9c0878c4d0741 0x83c7de87d280a3 0xd4c0288005037e 0x186416681631292)) (q (w 0x97c210841f083a 0x3f7411f89ab1266 0x14c4f082290356 0x10428685291a02) (w 0x1c034890102fe 0x263401789a310c6 0x3044cc8e3900ee 0x3ec2020c00b12ba))) (q (q (w 0x2b417a8d871a02 0x30471c80690082 0x294c37480f08083 0x1a402082ef016b) (w 0x10607e80c11c72 0x2b468086bb00e1 0x37340608fb101e3 0x45e0348e390082)) (q (w 0x1f04059882d19a1 0xb84062856d0582 0x21046e88487091e 0x155422f897f0f1a) (w 0x19cc3bd832307b2 0x263420d80690d86 0x24040bf80c100ee 0x104513895d022e)))))) (q (q (q (q (q (w 0x4b60058e3901fa 0xf2c54d81fd1099 0x7e420c413f89b6 0x1bc0cd824d03f6) (w 0xa642508eb9027e 0x149c26d8203052e 0x34040d58dcd0d76 0x24cc0b1897f00d2)) (q (w 0x143468086bb1fba 0x257408b8901025a 0x3f40208dcd144e 0x1dc4c680690cb2) (w 0x1060608e390016 0x2404159813712fd 0x14e409c8c950486 0x36fc53c89b912ba))) (q (q (w 0x30402089b11c2a 0x268c20d80691c72 0x2c03b898d005e 0x1de2b28a188083) (w 0x1bbc0328d410bd1 0x2da032c7a50dca 0x2f9c02340c18a8a 0x139c05340478de2)) (q (w 0x72c6ee40fd80d2 0x5bc1da411789ce 0xb947ad8c7f1286 0x33f42658906825b) (w 0x179c46a8021069e 0x3a2455c886f1552 0x6bc0868099025a 0x23f45778916825b)))) (q (q (q (w 0x264096898912b2 0x79c0f7412d821a 0x134417282d703c6 0x3c2c48c817f020a) (w 0x2d1c4be895b00c2 0x162423583c1025a 0x43408b8aff0b0e 0x1da458d8059118a)) (q (w 0x3f4793881f0f9a 0x1c005806917c6 0xaf437780cb005e 0xd3a096c0410132) (w 0x21bc7448aa911aa 0x1da463f8fef1572 0x3c5c2b0881f1696 0x130c29a81710166))) (q (q (w 0x16241ee81af097e 0x1a426e80cb0b0e 0x4de04c8aff021a 0x1b2436585390cbd) (w 0x32c09b89fb1042 0x1cdc03f41378132 0x79c40f8721013a 0x1c345a982e5179a)) (q (w 0x24640bf810505ae 0x256c03085dd075e 0x2bfc09b8b471352 0x32c01780070016) (w 0x4341f78099057a 0x4b426e80a700b2 0x45c02086ef00d2 0x23da03fc04100d2))))) (q (q (q (q (w 0x261c4c4891102ee 0x1fac41986b0825b 0x3a209bcb0102ee 0x1cbc05c8003013e) (w 0x742878719000a 0x5fc1a9873300a2 0x20dc47589070d62 0x108420f841d026e)) (q (w 0xe0038069092e 0x265448b9001125d 0x1ac43f540038006 0x264c42b899f2096) (w 0xe003812d0006 0x1d243ef84cd0ba1 0x255c4858b210fa6 0x254c4218923108a))) (q (q (w 0x8847f8400580d2 0x1464d089311232 0x340411480050006 0x179467b86c10a1a) (w 0x37345978ab7021a 0x32c0038059014e 0xb2426e84ad057a 0xfbc377853514de)) (q (w 0x1dc203824f005e 0x1fc03480410dca 0x1a40238a268007 0x38c2002c04100fe) (w 0x1b9403480590d4a 0x1fc00180650f4a 0xe002802f0082 0x1092002c89d1c39)))) (q (q (q (w 0x163c3ae861d009a 0x95c0c681130222 0xc2c186846b0782 0x2c6c3a385890b0e) (w 0x136003881f103a 0x1c446e288c51229 0x261a03fc8fb104a 0x3a0c57984dd0432)) (q (w 0x1a4377895700fe 0xd3a03fc059021a 0x21bc0078c091cfe 0x13742618ed50166) (w 0x4346e386ef07de 0x604372809900b2 0x2dc006409f80d2 0x13426889e5064a))) (q (q (w 0x20dc488890f183e 0x1f144108b551226 0x161c1e0846b1046 0x5fc003881f1636) (w 0x1b2c41287111b8a 0x4342e488c50c42 0xf7404f8be300b2 0x1c440038b1b0b0e)) (q (w 0x1b2c40f8769104a 0x106c6e3807f0c42 0x604372802f0132 0x2de03480410006) (w 0x315c60f83250095 0x23dc47c8833009a 0x4342e48be3016e 0x2d5440e874900b2))))))) (q (q (q (q (q (q (w 0x27c1e0846b1042 0x1c58d858707ba 0x207c3b488250e22 0x371c03f86210d96) (w 0x60437280990836 0xbc020800300d2 0x1a427382188097 0x2dbc491404d80b2)) (q (w 0x23c4268822b001a 0x134025895312a2 0x1c444168769013e 0xf742c481af104a) (w 0x1b2c40f8b1b0b0e 0x371c03f8621000e 0x1b9404c841b005e 0x10403480030302))) (q (q (w 0xaec1f78ed48097 0x2b344fd88210d92 0xd643108c7f035e 0x2646c98f0d1856) (w 0x1640c0810d0dca 0x12c1a880691b8e 0x12e0208003005e 0x315c02784450291)) (q (w 0x163c3ae8427084a 0x2cc1d7817f02be 0x6dc1e98a2900c2 0xf04462891900a2) (w 0x16242c381af08d6 0x209458d87490f8a 0x2d4c40f881d1046 0x217c2e480070016)))) (q (q (q (w 0x26846e3895b168e 0x26402c810d005e 0x1bbc02581810dca 0x2e02080690006) (w 0x13629a8ddb1c9d 0x207c3b48ed514f9 0x246416b804d18b6 0x2d1c1ee8585118a)) (q (w 0x256c02c810d06b2 0xbc4d0800b1b8e 0x12c0c086e50132 0x10403480030dde) (w 0x13e76a8f0a8017 0x162c0dc8ed51261 0x2464027876b13f6 0x268402c800b13d6))) (q (q (w 0x1bbc01780070096 0x10403480031b8e 0x2e08b80688007 0x1e6a001c0410006) (w 0x12e03482f9015a 0x1a402584eb204d 0x1b5c36c84848097 0x12c020404f818a)) (q (w 0x4343208bb680a3 0xa94418832306da 0x1a42bb857900de 0x2c241038f4b050a) (w 0x1fe001804103c2 0x287415280530949 0x1a42bb857900de 0x55204fc64103c2))))) (q (q (q (q (w 0x129c5048459033a 0x15dc0378617094a 0x190404f85790bc6 0x6e446480990072) (w 0x3d2c142807f154a 0xbc003841b00d2 0xaa443680030082 0x3cd404c407f80a2)) (q (w 0x6e44f78a9306a2 0x1b7c188810c813f 0xc8c2f186eb0c62 0x1a7c3508680816f) (w 0xdf433e83110472 0xd7c185810d043e 0x20c419180b70132 0x81c584806f054a))) (q (q (w 0x1a42f185770af2 0x65415240b78736 0x14c60a40e999d2 0x2f14057806901d2) (w 0x2c8430b80b70c02 0x1d9c3b5874713f6 0x106c0348aa5013e 0xc020802f000e)) (q (w 0x144154886d03c2 0x884549405380fe 0x2a940dc80991422 0xbc00380691b9e) (w 0xaa443680030082 0x2c8203fc05300a2 0x3d2c5528e8d0fa2 0x14c03f80cb013f)))) (q (q (q (w 0xc020802f000e 0xc0178aa480a7 0x3c9429a827880ff 0x2f44c084e71432) (w 0x257c16882b10166 0x3d1205bc0691206 0x28645398b930646 0x146c6de81350d6a)) (q (w 0x2cc0ad80bd04f6 0xbcc4f782b106a2 0x1a3c47c895505a2 0x199413b8281016e) (w 0xc0348e8d0042 0x1f2c0dc805300a2 0x1f6c3b787d3101e 0x2c6c3f789fb1042))) (q (q (w 0x104065807f1642 0x1fe0018f4b000e 0x2bb205bccf500d1 0x1a3c6de84310fca) (w 0x10400380b70dda 0xc0178aa50006 0xda4509810c816f 0x23e421882d11596)) (q (w 0x41c04c8aa50372 0xc020802f016e 0x1a3c03f81e100a2 0x2de029868f12aa) (w 0x19d45658a131dad 0x3a615481070132 0x27ec5908f250ce9 0x2f4158876b09ce)))))) (q (q (q (q (q (w 0xb440dc80e91302 0x2dc481895f134a 0xbc003806900fe 0x1440f080030082) (w 0x312c4af400780a6 0x312c034407f80d2 0x1fc3478955016f 0xc0208053000e)) (q (w 0x1a44628944800f 0x1e00380030082 0x3a841208e811e89 0xd0473d8e711f1a) (w 0xe4553851d0dee 0x139c51085bf156e 0x62431a405380d2 0x66442883ed1b12))) (q (q (w 0x11542218411033e 0x52c02985310112 0x1142738ab705ca 0x346406b80af118a) (w 0x23145e6805380d2 0x1b6404c407f80d2 0x66419b8c7f0aba 0x17c4c2819f1cf6)) (q (w 0xf6473681010af6 0x2b54057807f07aa 0x2654068860b1d1a 0x23143478ed5179a) (w 0x28842df8ab705ca 0x145a03fc06909ce 0x359a068c0db0332 0x344074c06f1616)))) (q (q (q (w 0x1a4068cbcd15aa 0x231403f811385ca 0xc017868f1256 0x1a4020800700a2) (w 0x3d1c10182b480ff 0x36c76a819f170a 0x31fc514835102de 0x375c028802f0332)) (q (w 0x28842df8ab705ca 0x1fc49a806909ce 0x4b602080070006 0x3b5408983c700a5) (w 0x4b4414883103ba 0x375c028802f05ca 0x1c001807f126a 0x20a2001c04100d2))) (q (q (w 0x15e4306400781aa 0x1065198582805f 0x407c23b868f0055 0x1c62015ce8d1e96) (w 0x5ea028c20d0416 0x304a029cc570e8a 0x1fe168868d163e 0xa82089c2d113dd)) (q (w 0x18a096c151069a 0x99c77a40638dd2 0x1b7c3708fdb080e 0x1f64391822b12fe) (w 0x24cc48d85a71642 0xbc416f82ef1202 0x268c30c8039131a 0x1ba41db89ab1362))))) (q (q (q (q (w 0x14177891a826f 0x2e440c189f70592 0x26ac4d180391362 0x4dc1bd893306a2) (w 0x1ba436086bf00c6 0x2e445688182826f 0x1afc0318039026e 0x24fc07941378dd2)) (q (w 0x1afc01c8b910306 0x1ba409b80630d82 0x1e403a80c880c7 0x41c1bd80c68193) (w 0x5c40b68d48818f 0x1b7c2418e51170e 0x1c743c040f3870a 0x2cea09bc2cd1b8a))) (q (q (w 0x259209fc9290bee 0x301a0a8cb61118a 0x160a0aac9850dde 0x5340c1415b8e2e) (w 0xbcc1a2806d1a22 0x25d2036c6ef0de2 0x23dc4e78dc507d6 0x4fc02c8881021a)) (q (w 0x244415482cb06be 0x2645b0896502a2 0x544405413f92a6 0x1c4a0a6cb6112ca) (w 0x1c447a8866b0bf2 0x2d4c410882516aa 0x5344c3862107fe 0xa143dd8985109e)))) (q (q (q (w 0x24a40a8891112a6 0x26432f810d027e 0x23dc27581d8829b 0x57e0a8891105ae) (w 0x24a40af80590299 0x2d844b28953027e 0x1bc45b28ab2827f 0x2d844b28695027e)) (q (w 0x301a09fc985180e 0x261434a813f00c2 0x1840ab898e827f 0x1860a886950f76) (w 0x360413082ed06a9 0x53617986ed14ce 0x27b4023806d03ed 0x4fc0aa80f5131e))) (q (q (w 0x604034404782a2 0x4fc07a898f0dca 0x371444088f680db 0x24a470e8353130e) (w 0x1fbc58d86e50d4a 0xa1433287f70e22 0x16408680610bce 0x11c4a9813f0196)) (q (w 0x262c4c281511222 0x263c036898902aa 0x2a02023c8e501ea 0x10e02182f50156) (w 0x3f3a030c4cf1b6d 0x340428f8db30262 0x14a454a406d8a4e 0x4409085208157))))))))) (q (q (q (q (q (q (q (w 0xeb401940f58a3e 0x180c5ed80af00e6 0x29da019cbeb13c2 0x376412f83ad0b52) (w 0xcc7208d010436 0x2fac6e38a7901ea 0x2522019c34517e2 0x14dc6dd40f58412)) (q (w 0x262098c039008e 0x11a098c1311caa 0x14fc29b80990072 0x5560018f8682a3) (w 0x2b6a0afc3510dc1 0x5962d9874b0376 0xe1456488691509 0xc8c19483a9021a))) (q (q (w 0x60e0a2816882ef 0x62603a83892071 0x29ea0c5c0c90dc5 0x39940ee418d8dd6) (w 0x16e474340d981b2 0x1f7c00188948337 0x3a3401287ed0347 0x26cc2e2891d135a)) (q (w 0x16fc4af85b9134a 0x6440ed40258336 0xdec37687068337 0x6ec063837e8377) (w 0x9437682e9052a 0x240a012c5b90b7e 0x2cf416282ff0b82 0x1bb408389810c82)))) (q (q (q (w 0x24d40dc8039008e 0x24742dc89a5004a 0x6841dc40c78b8a 0x1ec42448a830ede) (w 0x235c28a84490f5a 0x240c59980490456 0xb2c0dc88670093 0x2c5448e893512be)) (q (w 0x11c02581079302 0x266c4d9859d0072 0x31c2df85b9134a 0x8a0d0c5c5004a) (w 0x1b7c36e83511876 0x101c0af41bb92be 0x2ccc0dd8647026e 0x1a740d08ddd1206))) (q (q (w 0xa142dc89a50372 0x257c16585bf1366 0x24740128935018e 0xbac10b41378b8a) (w 0x1e443ed894b0e22 0x257c49a89a51642 0x199a0afc903123a 0x1e144188b1b1afa)) (q (w 0x27e419183a70af2 0xd4c61d41a1842e 0x257c49a810d0046 0x2ccc0af86170342) (w 0x16e44d281b90b3a 0xb2c2df89b3050a 0x9449a80c712be 0x138409b85c5123a))))) (q (q (q (q (w 0x4341cf8022826f 0x24d44af82cb0372 0x4de02581368047 0x2c544c0804b0091) (w 0x31c4af82cb026e 0x167401c804710ce 0x6e42df89b31336 0x16e44d28025126a)) (q (w 0x1f4a024c5c5123a 0x24d44d68e1d0346 0x171448e89b3004a 0x12474685b9134a) (w 0x29ac4af40258b7e 0x9401c804702c6 0x1247c289348093 0x77c4c08c271206))) (q (q (w 0x9401c87511866 0xc8c7b5867c818f 0x300c1ec809d06a2 0x1c4420c8cdb1b8a) (w 0x235c3d884870e7a 0xb2449a89dd0456 0x20bc48e80451442 0x1a426888c509ce)) (q (w 0x2ccc54b8b151302 0x9401c80471206 0x1bb44af86eb1366 0x282a063c881018e) (w 0x26cc4cd89a51442 0x1a8c3768b811d1a 0x1aa417b80c7004a 0x12209bc641004a)))) (q (q (q (w 0x1543ed415f83be 0xf7410b858b0646 0x41c0dc87af0046 0xe4023891d008a) (w 0x266c4d9859f026e 0x12c48189a5126a 0x9435186ed12be 0x8e0128a57018e)) (q (w 0x1384273815f1301 0x24d402589030046 0x8e01280c30072 0x380202ac4370bc5) (w 0x24d424887f30602 0x3240b980490a32 0x1b7c48181df1302 0x373c5b98a070c66))) (q (q (w 0x4dc01186eb1d76 0xeca011c0250072 0x3a409582411d02 0x39ec5c983411ce2) (w 0x34c6a98da30a3a 0x39d409384a3094e 0x28847ad86f70202 0x182c2738ab705ca)) (q (w 0x14d44138e56804b 0x12c4d6802510b6 0x266c4d989a50b3e 0x9601189bb09ce) (w 0x176c2bb806f1ec1 0x12c0128ed50af2 0x76a012c02309ce 0x27d2024c199014a)))))) (q (q (q (q (q (w 0x139c0128d550b8a 0x139c5ce40258046 0x3a342438baa814b 0x20845aa8b970cd6) (w 0xf7425f85350d92 0x266c4d2859f0cea 0x26cc1428f33008a 0x12c462891d12be)) (q (w 0x30e01189bb09ce 0x31e4fd882108e5 0xf7c01684d10019 0x30c4c081078c5e) (w 0x219c063847118d2 0x167c33a804b1206 0x257c1ff89b3027e 0x266c4dd89a5004a))) (q (q (w 0x30e462891d0046 0x21d41d48e7b01a9 0x158423a8b85109a 0x28b425f8a4101ae) (w 0x2b341ee8935035e 0x207c58d84711642 0x26942cf867508e6 0x2474012899b1366)) (q (w 0x30c02588c5008a 0x30e01189bb09ce 0x6dc0d98b1b020d 0x26045a882a7103e) (w 0x4fc462891d0186 0x269433a859f004a 0x266c01189bb10ce 0x964d9804b1206)))) (q (q (q (w 0x30e01282e9105d 0x236401186c91375 0x30c49a80bd09a2 0x395c12c804b1206) (w 0x1a5401189bb1302 0x25ac5fa40c3804a 0x41e37b8750818f 0x30e01180250186)) (q (w 0x12fc261817101b1 0x13741798a730b22 0x202c06180250096 0x8c76d40d9804a) (w 0x8c06c85db09ba 0x36606184dd0096 0x30c06c85bb141d 0x1e7a011c023004a))) (q (q (w 0x19e233802580ce 0x139c01185bf1441 0x312c2df80ee8187 0x30c011804b09ce) (w 0x75c629402380d2 0x36600184948187 0x3be04c80c31e11 0x3ce37580f31151)) (q (w 0x49e01c81772045 0x4ae1fa8e09098d 0x25da09bcd69080d 0x14dc1f3413f831e) (w 0x5ce359899282bf 0x29ec0e7847f0189 0x1afa0bbc8190c72 0x280423d85e30622))))) (q (q (q (q (w 0xe1c00c863f0bfa 0x1a14500418f8712 0x68e00184f28343 0x45e0348117203d) (w 0x407a0d9c8c50a5d 0x33c56941b78dde 0x24dc02c89211572 0x14cc2738193124e)) (q (w 0x24d412889250b72 0x45c02288ed1bca 0x6cc4838923050a 0x1a441f81b71262) (w 0x2ae472488a0819f 0x241c08b88ed1242 0x64e49189370366 0x139c67883d9096d))) (q (q (w 0x379449a8069057a 0x37940538934836f 0x6ec02c81928377 0x24c436381b708a6) (w 0x139c6f289350dde 0x2c4032419380d2 0x1b9402c818100cb 0x1a427380cf014e)) (q (w 0x3712058c193126e 0x1f1438888ad037a 0x1b043fa87f70a1a 0x3e7c67b8b972066) (w 0x6046e689210196 0x248c142817f00b2 0x2c403b853501fa 0x24c427386a70592)))) (q (q (q (w 0x23b441d86ef0dca 0x24ac2d18069022e 0x33c49681b3120e 0x1de80f8193126e) (w 0x312058c92b1dfa 0x2632067ccd31402 0x3ec2023c0470686 0xde01b84e90086)) (q (w 0x276a021ca7f0265 0xdbc530833902d2 0x45e1b888b881fb 0x4ca0c1c1830641) (w 0x6f4601419383da 0x6260b681888367 0xafa036c52900d9 0x35c0a541b785be))) (q (q (w 0xb7c3b88a610766 0x10602083e48297 0xa20ddc6210cdd 0xcbc15282a105de) (w 0x1b9c0c786de837f 0x1434361418f8c66 0x6f4336856f0bca 0x5fc1cc8c030646)) (q (w 0x2b7a0e1c28509b2 0x16c40f841cb8166 0x75e53a8068839f 0x3dca02bc4d700ad) (w 0x107438d41d98c3e 0x2644dc41dd8842 0x78e086894883bf 0x15dc2ec811d063d))))))) (q (q (q (q (q (q (w 0x7b637288a883cf 0x3ce1c2818d01e5 0x29c20f7cd23138d 0x7de357806905ca) (w 0x7e63a485130345 0x244a07ec0fd03ed 0x88c31e89930b4e 0x8a0fbc0230dde)) (q (w 0x3f607e81fb80b2 0x3f41c281d518fd 0x65c0c18bb283ab 0x3f41c28c7f0307) (w 0x5142ca8012832f 0xb1c0438bb31a92 0x3cc1c281d5032e 0xe14542401381fa))) (q (q (w 0x2e240c5408781fa 0x3ce1908c8d2072 0x3c4413f83c701f1 0xf1c68c40f381e6) (w 0x4c04380f301aa 0x4e07e838500d2 0x4e00985711da9 0xe1463f81831509)) (q (w 0x15c4112408781fa 0x5a4163826903b6 0xe146418ac9028e 0x76c2b8903881e7) (w 0x2a140b4832104d2 0x224079815318fe 0x21c00980fd070a 0xcf4324800881e7)))) (q (q (q (w 0x340439384830312 0x3cc3728b0303da 0xe140348013010e 0x375c034400981fa) (w 0xccc02440098012 0x174538836f1b5a 0xe4273882f154e 0x27ac00482bd00d2)) (q (w 0x15e43ea401385ca 0x240098577010a 0x1134254400980d2 0x178418f8d23089e) (w 0x1264088cbe8027 0xc7c2f18d951a45 0x86c1888ce8810b 0x5bc0098049010a))) (q (q (w 0x242bc88dd0136 0x237415540138aee 0x4e2bb8013065e 0x1c9a042c4dd1885) (w 0xc4c15540878dca 0x4c2bc8577012e 0xf1422784a881e7 0x365c02f40f9886e)) (q (w 0xc4c07c85e31b2a 0x25c08e816b0092 0xc5c2bb85790252 0x3e607980090026) (w 0x14c42158d950bc5 0x305408e812901f2 0x240b580f30092 0xc5c2bc8577012e))))) (q (q (q (q (w 0x25402a40f98026 0x3e404389e10a4e 0x4740798049182a 0x15dc2bc8129012e) (w 0x24009831702d6 0x4c5d4805e8027 0x1260098c15063a 0x12422e844f0bc5)) (q (w 0x25c1904049982a 0x4c2bc80490aee 0x25c18a8ce88093 0x1242bc85770436) (w 0xbc27384a680ab 0x86c0a9805f08b2 0x4c02a831b0092 0x12427381328093))) (q (q (w 0x1c92024c5790aee 0x25a02ac013066e 0x17c0428b310aee 0x15e4024801300aa) (w 0x13741ea885880ab 0x21408e8b30810b 0x124009857900aa 0x1240098b3080ab)) (q (w 0x12cc37b8d84810b 0x1dc02c8ba9037e 0x20441cb80990012 0x2142bb80970246) (w 0x15402480130af2 0x7d42cd401380d2 0x380436d868708fe 0x1bac79b8b750bea)))) (q (q (q (w 0x1262d98639071e 0x156475822b121d 0x23c2042cb970279 0x15404289510456) (w 0x7e43d487ed027e 0x1dc54b85b70262 0x8c00489eb1102 0x4c0658039008e)) (q (w 0x2072024c0590092 0x4c29c8aeb03f2 0x8c00481650132 0x2d5a042c0590092) (w 0x303449f857301ba 0x11c06685b90aea 0x1240b286f7010a 0x8c00480691102))) (q (q (w 0x7e45f9404980b2 0xbcc4b840858a72 0x1260348049065e 0x2074043c7490345) (w 0x8c0428098812f 0xc62066c0130196 0x29641988215022e 0x244138aa70a9a)) (q (w 0x3340238ec90026 0x8c3488bbd029a 0x27a06ec94d00b2 0x265c48989930b4e) (w 0x1dc357868f12aa 0x32c6f780490012 0x27e0fd80dd0026 0x8a06ec0690dea)))))) (q (q (q (q (q (w 0x27c37780f38d1e 0x3e40ab8e8881f3 0x21f4011809901ba 0x246f7809f0dde) (w 0x55204fc0490026 0x1240098995174a 0x2403b835f0d8e 0x37400985b681bb)) (q (w 0x409c48940dd83f6 0x1f4c47c8e1d09ce 0x21744cb81f9036a 0x2403b899512ee) (w 0x8c04f81310026 0xe4023839b00b2 0x1a434a80dd03be 0x1a5406e81df1b9e))) (q (q (w 0x376024899300d2 0x37606e805901e5 0x1c1a079c1f90fa5 0x12400986ed06ea) (w 0x139c5de40f9813e 0x12d207ec0230d22 0x11c08084d11742 0x3343058ff30cc6)) (q (w 0x1dc76480450b6e 0x3f44108b55105a 0x3c9c40f8b1b1eae 0x16747a680cb0132) (w 0x8c098801301f2 0x1aa40048049013e 0x27ac03482f301fa 0x3cc02340cd80b2)))) (q (q (q (w 0x253c46281ff1552 0x255c02c80230d22 0x3344ad82bb12b2 0x27c02480130012) (w 0x189c042400981ba 0x4c4ac8dcf0132 0x3744a7804912ae 0x11c37780230d22)) (q (w 0x37402481ff0012 0x2600480b7013e 0x192009c0970da5 0x33f2024c0090dca) (w 0x1dc67f8bf51846 0x3a5202cc009021a 0x255448988f91436 0x9c458140658d1e))) (q (q (w 0x77c57480230336 0xd64191832918fe 0x1a546e2881b06a2 0x27e1428009021a) (w 0x20a205bc0031f71 0x592066c83101d2 0x376377802305ca 0x32c4aa80031a51)) (q (w 0x25641a8818d12b6 0x2fd456f82af03be 0x43434a807710de 0x1dbc3d487df0012) (w 0x202c0238cd10f62 0x2dc3f640e993b2 0x19642f380cb172e 0x3ce06e8ada816f))))) (q (q (q (q (w 0x45446280b711d5 0x23c447e80f304e6 0x240868077017a 0x3a40238151095a) (w 0x3e46fd880a81f3 0x23e2074c0e90166 0x23ac0798b47016e 0x134468f88f111fa)) (q (w 0x15c444080e90992 0xe415e8106816f 0x1a407980b70ae2 0x3cc172822c816f) (w 0x2dc4b1882f0ea2 0x3a644080230d22 0x3a454b80dd1649 0x43206ec8810b72))) (q (q (w 0x19604c800900ca 0xa1408282b7008d 0x1bbc4be8009021a 0x220447a40e992a2) (w 0x3744f5890f01d2 0x1442e740e9816e 0x2dc7af40518ba2 0x3a40ef86e50ea2)) (q (w 0x2a5a05bc0dd0d2a 0x2dc06e86ef1102 0x396437b8ddc816f 0x12aa005c2f90016) (w 0x103464b82a31b16 0xbe424081090012 0x1d6c37280ad09d6 0x2e17c800b00d2)))) (q (q (q (w 0x16206ecf3900b1 0x21bc06e4059963e 0x37604c80091572 0x2002032c0650045) (w 0x207c48c89131636 0x3c1ee8b490232 0x2ae43d7853915fe 0x1b9434e80470132)) (q (w 0x139c05b81810a3e 0x2c462886f008a 0x33a2007c00900ee 0x992074c0091b12) (w 0x22421480390202 0x129c418800f01d2 0x64c462857711ba 0x3b52007c4e70af2))) (q (q (w 0x3db2044c8c5016e 0x4946ed40e98d1e 0x22345ca85350c2e 0x3ce2df8009021a) (w 0x207c3b480e91549 0x129c3008ef101e6 0x15e409988dd1b46 0x8c04c80650aee)) (w 0x22400786ef1b9e 0x2c05b8009021a 0x7c4e7118a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1677910021),(1,75),(2,34156102471249898267664425),(3,69521167601592367714730146),(4,2039995),(5,16711680153),(6,4685968440714922221590),(7,1121525514261668032),(8,1139539913106489500),(9,4685968442364458131518),(10,981891931754954907),(12,13825851550),(13,13909390027611965939753),(14,342297763620552713),(15,1261091464453488645),(16,195720318353413),(17,16913473660),(18,4132435506966810705950),(19,1148536116775075993),(20,94569275629730),(21,41875550224955185101926951372484051003),(22,215425143324316055107249823748),(23,15772328085),(24,1139527816263950489),(25,1139539912636768443),(26,14228062292),(27,14295572633),(28,2089179),(29,140754468831405),(31,17716936713),(32,3763487110844775776286),(33,990910679573176482),(34,11275534473),(35,1785946),(36,631425893781167082972214984886),(37,2039961),(38,76775977105058681796296799),(39,77682892686577302802784439),(40,7342504655975492619816148031209476),(41,3468397761805957701657),(42,103371053540202648514781224),(43,33852911673072113168908292),(44,521353963009730636744287082879084214599736),(47,13691617436),(48,14362288217),(49,77078356169958568857403512),(50,76776087826058269076816024),(51,115457101750639501997621278),(52,212),(53,126458200178887),(54,1139532216055324835),(55,117111008805013),(56,846771849044107412),(57,117111680147625),(59,16711598134),(61,6490965355116636272063490575269944),(62,9371810783939551117471),(63,314470926080885780479272624153),(64,9408979017502830321823),(65,1139537714083274921),(66,69827377872987),(67,229254483378267),(68,1121525514127278263),(69,4685869359322552852505),(70,13020446739),(71,1148557009039827137),(72,15503646873),(73,8707709982336936681636),(74,1144028117692047542),(75,210562785706075),(76,17047691390),(77,873787398487720084),(79,6490987636828085547879039584509977),(80,106391080481276311880040513),(81,38387564223372725263753264),(82,136903493353641),(83,139104932790465),(84,12953264249),(85,1139543212782493909),(88,1490998),(90,9408979018604019720376),(91,16711999680),(95,130304544530597),(96,147290336295273255710075337365237959724013648138309880737578541060),(97,9372081033455855263959),(98,140201558532279),(99,4685864840329158909974),(100,14967029935),(101,136905305702511),(102,5050889508412727701610328308859032),(103,1148557009375445175),(104,616563660694913049512979529880),(105,1049465171914481850),(106,968380584794800279),(108,1630372891680661605),(109,963859941059395735),(110,5152348602988219106155422113005662),(111,886440030384639507981885308966),(114,224855362748446),(119,7748509418306409270379964662202462),(120,9482765986102764707993),(122,5152346130131045353220206192689246),(123,136905305038960),(125,1044953873960206407),(127,115461787800179096549769316),(134,16711630906),(137,11437445230550092947481),(138,529896372116492793978941063256),(143,986394981894955163),(145,873801142920011931),(147,9408960979464484790333),(148,986394983572717723),(149,1040453574143369399),(150,139103053480093),(152,136903559979103),(155,1148544913539522743),(156,1139543211171750090),(157,33618105931666944952287266946092745903124066410500),(160,10805797016),(164,479136183723396651758895032078049887854596),(165,7932969250889412305072),(170,572017633064214590),(173,145690525548574),(175,12987052814030078664736),(177,3394610784961766547481),(179,136904634491092),(185,136905372778598),(186,7084369449262349213721),(187,77380661434357071432048809),(188,117110606209177),(189,12986931216290182045721),(192,140754468823253),(194,23576857594774246886965252),(195,105563922088092),(199,1148557009375551675),(201,120960776315042),(205,1035923583082487973),(207,12617973923),(208,77380661434357071767789744),(209,190221820592219),(214,927844889882189994),(217,6490650872100559239290285512138756),(219,106115624263846),(221,1697926886091186270),(222,34155143069421829622292484),(225,4103816287276510920041132881065777058015289348),(226,71938096822548198619160739),(228,990910679573176468),(229,11437661404981742731319),(230,127007888703656),(231,732897077432204853901338640392),(235,12617965721),(236,111225344855154133039587375),(237,1035923583082487970),(238,264946674236677399775751061508),(239,17046683768),(241,12483231802),(242,77076917053675704140742808),(243,8744815140217403228317),(244,122060220833942),(247,1067470223366906040),(251,1121522762327752809),(256,11275313192),(257,140202162692303),(270,1139531665695416468),(273,1080990365681262693),(277,1540281106178695193),(280,11806407135271382786080),(281,1148545463831945385),(282,8892303535410014355625),(283,128452316392185424108691497),(286,1053964920901877919),(301,5192923329040345845004497855938712),(302,210015244501039),(318,65289336950628409626771604),(319,117658147291287),(321,111225344864161332294328365),(325,120960709206164),(328,864788446912544936),(329,120960709206173),(332,131955422773452),(334,16644571200),(341,136902151209108),(342,76473708635063635065897055),(349,117660629852224),(350,139104932937947),(361,864791195288543289),(369,131955757547615),(382,959373385875783842),(386,15771418724),(391,9335137999114123010261),(405,37479504587904174327562244),(415,1080992568865448047),(419,7896035226495579611288),(437,344405636525056763087213742072121478840411),(441,963853891261988953),(443,117110270623897),(444,9408915964910835785887),(457,115461787683056913834795062),(459,132507192090782),(460,4464621008333893345305),(484,106115422822564),(488,1720444883825385534),(489,75264487766632369961230448),(495,13208364209916567281731),(501,6511270041899372307519077395922999),(508,9408911461311745548457),(511,4685936921013544935465),(513,136354207547481),(514,2080894),(515,140202699579566),(519,756673460700635161),(522,1080992561953177711),(540,96722920871109212194504764),(549,16107839691),(568,108207716049329909171789894),(582,1513271052884099148),(585,968380583385440407),(588,139101174423716),(617,106115422822563),(618,1747438439814627332),(619,1769956437951479812),(626,8855482113104178364552),(637,819747499278868537),(638,7121289989798891954336),(640,120960574922900),(670,12988048107348435787808),(677,279798025736176287515788148740),(679,136355549347945),(681,864793395251150911),(682,120960709206221),(685,139652943790294),(710,1558296054712688666),(711,215509513912350),(716,13614206068893830946841),(722,38387859393793702656196664),(724,9335047913925221064853),(725,15704465514),(727,871574472272491419320879611990),(731,15704498285),(751,4685882870672667492414),(774,129206911778965),(777,12617996333166656741407),(778,623994323245079793242580648048),(788,34155142983842989261160452),(791,13208440771110232580175),(795,38387342839917045445427232),(801,1153061708514123951),(804,1148521271623278765),(809,4685882870672667426838),(810,1135043461243666541),(824,9335138000213634621628),(825,139104060408012),(827,1139543212514050236),(830,112162736734356),(854,103365704179860),(871,14093884489946221781051),(887,16980582641),(894,1751970081485447198),(896,225328059175747842285173432324),(898,4665506394781947418004091710013592),(900,990909029164458132),(901,3383639),(903,8744747601617900372123),(904,3547457),(908,264946674236686412472698241028),(911,124825059142337090847719446),(912,455617248347862550193281753182),(916,767592345487634868557942292582),(917,34156102462244348481626153),(922,10330568530182749233172),(923,3449113),(925,3514649),(926,3547417),(927,85),(930,2892123),(931,3416379),(932,3416411),(937,3449129),(940,3547433),(944,129204160364709),(945,572004985794387993),(948,3449143),(951,3547447),(952,118210252169369),(953,1139516821147672730),(956,1139542662825345181),(957,139104060407995),(959,136903896244377),(965,314469112544483328403635109920),(966,136353804124255),(979,106663500767381),(981,14094393464882962882622),(986,15906177189),(994,3514721),(997,3416421),(1007,3416427),(1012,1720444883825385563),(1016,3023201),(1023,36573732709034368734404633),(1032,140203773485214),(1037,11806208974138462511129),(1046,3449175),(1047,136904701550776),(1054,864783495015989297),(1056,136353804386393),(1060,127007888785557),(1061,127008492937366),(1062,7969952820925654655112),(1064,968383334245130398),(1066,106115624296618),(1072,83571004702809),(1079,864791195288797241),(1082,7969952820926124441736),(1084,1153061708111732919),(1092,1720444882952609847),(1096,76473413595262445197820052),(1098,13355951675504417628234),(1100,115461271264297046370148446),(1114,38386863175029883291574331),(1120,15237402452140289875993),(1122,16711852201),(1128,1720444882751332407),(1134,129206912041109),(1140,1080992568865316964),(1183,15503892629),(1206,117659958763574),(1224,869298094726267039),(1246,1736825),(1249,136355549855849),(1250,9150269673678358126647),(1253,12214804534),(1254,12885893184),(1259,127008492937429),(1263,16107118704),(1264,139104127639708),(1265,3383607),(1269,2039977),(1272,11437373172956122243097),(1273,8781650092566125297735),(1277,3481959),(1279,33249297426074484129325094),(1281,38387859380283453932765240),(1282,140754468577483),(1284,272378244514415684236087730212),(1290,13355951676603929239594),(1294,130303403532450),(1295,210015244632155),(1296,136904768684215),(1299,140204713017537),(1300,136901479940246),(1301,3023169),(1302,118211795796118),(1303,1558366973414039626),(1309,828762948092846230),(1310,127008023158934),(1312,1153058408301600951),(1313,1139547609419489463),(1315,1724945184716423224),(1317,1148548761762652311),(1319,83569595129889),(1320,3383679),(1321,140204712886465),(1326,139101912703165),(1330,210015244476478),(1334,210021687222334),(1336,9372081033454043005112),(1337,1121523864994226360),(1338,117110606323865),(1339,139101174431892),(1340,139104395894977),(1341,1153061708514517182),(1345,3481897),(1346,136901949841558),(1347,1153060607593291933),(1350,139100973129882),(1354,139104396091548),(1357,8560262145932539855043),(1362,16913317990),(1368,11806208971939909074975),(1369,140754200232129),(1370,855785096552456355),(1371,140754200232119),(1372,1144019870952112191),(1373,117110606168217),(1376,4685968442364458041376),(1377,228706942173246),(1379,210015244443710),(1381,4685968424769855873062),(1384,9445881522746786586777),(1387,76775607953990680858509482),(1388,9445881522746249715900),(1391,11437274092115052650518),(1396,136901815623844),(1400,1053947876122378273),(1401,1720444882751332411),(1402,9408767322481753350302),(1406,1720444884228071518),(1408,111225344864161882050142249),(1412,11476992165),(1416,140201558532283),(1417,127557309063304),(1419,5111736737222907958637723760074838),(1421,3449191),(1422,1148554808674230455),(1424,13208364209916567019561),(1425,1540297599121809430),(1429,767599599632848366691696312446),(1435,74961259993875254596665493),(1439,111225344855152482161532969),(1440,918837139931873428),(1444,115461271246285946663985246),(1445,1144028117692047546),(1450,3481969),(1457,1139543212782231701),(1459,128656686538949),(1460,15503384725),(1462,140754468700347),(1470,11437445232199628939305),(1480,131957302050973),(1497,855787295844130979),(1503,11806208971939439157275),(1504,12618144953603694714950),(1505,1067481766225600674),(1507,122608164495519),(1508,3088747),(1512,118209782268057),(1514,12618117933655130562585),(1515,128654538793125),(1516,819747501359702073),(1517,117110941876381),(1519,106115422855337),(1528,1148557008972718273),(1530,11437553315291949621270),(1537,11806425149670160670745),(1545,14093884491596361588791),(1549,128657827389637),(1561,140754200355031),(1566,1720444884228071511),(1567,9150639029325103300719),(1568,4340911079168276204407043614244884),(1573,136905372639425),(1575,1585318751787130912),(1580,8855482109255082344584),(1581,1720444882952659003),(1582,1053947873505157184),(1587,96718751334932021290401817),(1588,13208364209916566904867),(1596,100065961246871),(1597,1148544913002586302),(1599,136901949841574),(1600,614090803521164625594140655768),(1601,1148521271623344298),(1603,111225640025578958186094633),(1604,8744810636617775857818),(1610,16980213949),(1616,139101174268052),(1618,1139516821349032106),(1622,139101174423700),(1623,104579020214661951943041087),(1629,1720444884228071486),(1640,1540281106246066198),(1643,12618144953603694714902),(1644,1148536114761744543),(1662,6288116494234704843226664334442552),(1664,139103053717676),(1672,140754468823260),(1673,1153060609002799291),(1675,126455112474729),(1684,13355951676603929239626),(1685,139100973129898),(1693,1153061707239186583),(1705,102265051635863),(1711,122060220833999),(1714,1148544913472209071),(1715,963877533245440151),(1718,71939794188730202729169068),(1719,529874910657559278067326132249),(1722,4685968447862754492454),(1727,67103352950425747769720981),(1746,9335137999664885350570),(1751,74961259993876903864107172),(1758,16913186902),(1759,140754468872405),(1761,103366442426531),(1762,11806425149670294888473),(1767,140204444623061),(1769,8633941001195530043449),(1770,864791194214801465),(1772,1139539911093215405),(1773,1121518367436087494),(1777,767597786244073872459924201513),(1780,1148519072331587750),(1782,1080961229026295973),(1785,104465886994601),(1786,1148547112495603902),(1789,127005875314838),(1791,127006345191593),(1793,113262651236535),(1799,17046683769),(1801,15436062822),(1802,140204713058517),(1803,1148544913002635438),(1806,13208377722364716572713),(1807,120960709206169),(1808,1540297599121809478),(1809,118211795755161),(1811,140754468872365),(1813,117659959255191),(1820,2064632),(1821,16913465468),(1824,76776124715054914449670331),(1827,628946084140262173389234094118),(1833,117656267817055),(1843,117110941909145),(1848,112163139543204),(1853,7859231815839406907541),(1857,14094393462682865885246),(1862,138554573144173),(1868,6490965349072007173954057730981920),(1869,116558635663509),(1886,94909827262544455701856282),(1897,103366643802266),(1900,122608030015637),(1904,115759332993862430792024089),(1907,103366375317668),(1911,8670942610373790417079),(1915,139102516715709),(1916,9408902456310104449197),(1920,963872583362273338),(1921,74960485185578815330648212),(1922,7896044202903743242303),(1925,767595368392479715489584840816),(1929,115461049885357062149365854),(1930,6490995065677579202263680627499114),(1935,8486367065097252626491),(1938,140204444418241),(1940,113811936993429),(1949,9372062987717371166783),(1957,16913399920),(1960,111225344864161881983033385),(1962,38387342839918694712868896),(1964,13208440770560342220841),(1974,93698835389605563578744891),(1976,927846539149631651),(1981,1878061525001658442),(1982,1067459227311104173),(1987,4685968450062046019646),(1989,756688308402659385),(2002,954852741670437013),(2008,14765695129),(2025,58337681405931763935813792),(2026,631421964218832994419017760942),(2029,1080995317913796767),(2030,103366375350441),(2032,112162871017627),(2033,13355951674954393362506),(2039,767593555003750291345859493947),(2041,16912678936),(2046,176480139796542),(2048,279807698323495990642088534057),(2054,1080994218401947820),(2060,28413003779749664155688985),(2084,111225344864161332093001769),(2085,7464521014882104927849273736601665),(2086,1144046262451822692),(2090,4685981960310769664062)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2223197 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23c206ec13101b9 0x1ca402a822b16fa 0x240868769105a 0x1edc0d1405580ee) (w 0x144c30a8b1700aa 0x37401c80471b9e 0x15600480230262 0x26455c80591d05)) (q (w 0x2437781810dca 0x2314437800f016e 0x231400780550016 0x3e04480b70016) (w 0x1a202cca4f12a9 0x7dc590400f801e 0x22635786ef0196 0x3fbc7858fe31ed9))) (q (q (w 0x1f4c3ed87df0ede 0x3c05b8009021a 0x2c842d38f4a81bb 0x3c06580dd0112) (w 0x2260018077016e 0x1963778dcf00c9 0x22627780690112 0x2dc004802b0219)) (q (w 0x28b2015c00f0196 0x1241ee87690396 0x34a40ef84710fc2 0x1a54001815501ba) (w 0x240868353016e 0x179c00780cb00ee 0x19448c82230056 0x242c4868913122e)))) (q (q (q (w 0x2dc007886f0112 0x27a015c9eb09de 0x36c06640499456 0x2d2c0b785611bb6) (w 0x6bc1ee8a2918fe 0x207c58d85890b0e 0x2404c85391692 0x32c17284ef016e)) (q (w 0x1a3c21c4065801e 0x49c35a88170e22 0x1b940118e8d0a26 0x28842ce85bf00ca) (w 0x27ac03484e7156e 0x552015c00f0056 0x1541f58f150c4e 0xb2417280771572))) (q (q (w 0x23140118a710b6e 0xe40b382bd0132 0x15600780b70012 0x154023873f0055) (w 0x2684024904a8057 0x267c4ab86ef0196 0x2a9405b8915001e 0x23ec4f580b71326)) (q (w 0x4122024c0b70056 0x267c06589a10b32 0x3c7c4f5891502e6 0x255c4c988fb0092) (w 0x2dc004810d0056 0xe4023400f801e 0x2e005800e8057 0x31a007c70109f1))))) (q (q (q (q (w 0x2647f980bd081e 0x3c940118009021a 0x29c273800b00ee 0x12c00588c509ce) (w 0x2143108aa48073 0xeac57440498046 0x32438283470322 0x1aa43bf80d3019a)) (q (w 0x24052882f1482 0x12e00584e705d2 0xba4052882f01a1 0x3da02ac4ad0016) (w 0x12c02380550092 0x20bc5218b1d0132 0xe41748c4b09ce 0x2a01cc4ad0016))) (q (q (w 0x36f2024c4e71e4a 0x12e273800b014e 0x2c61986f10185 0x3bc1ee804c80ab) (w 0x1da44fd881f0b16 0x24640dc81130ed6 0x29c7118ff3118a 0xbcc539859d09ce)) (q (w 0x1dc1b4800b1896 0x19604c8009021a 0x18840dc82d11595 0x8c46280650402) (w 0x139c0538e231fe6 0x43403b83690016 0x8c70980990012 0x312c02a84e7014e)))) (q (q (q (w 0x21d473840098016 0x158403c84750336 0x312c02a8aa48047 0x19600584e7014e) (w 0x21446ed85351ae9 0x31fc54281af01ae 0x18841798a730b3a 0x39ec3d340778016)) (q (w 0xaac5168875109a 0xeac6af83ed08ea 0x1142738ab31c06 0x216462800b1c46) (w 0x13472383d30045 0x6bc06b88511bb6 0x21463f8a8500ee 0x1142ce800900ca))) (q (q (w 0x23141798e2314e6 0x12404c804b00aa 0x2c01c8c4b09ce 0x3dc4163400980d2) (w 0x15840f4400b8332 0x2c04d81290246 0x8e004829c8017 0xe619b8215063d)) (q (w 0x6ac24980d50605 0xa8415283c7032a 0x38ea024c009094e 0x2471c404b8012) (w 0x24cc4e2895c809b 0x13da02ac0091baa 0x113c6b640658836 0x1afc6888c950dbe)))))) (q (q (q (q (q (w 0x1b9c0c786331c4e 0x138c25f40778bfa 0x1dc71c408587da 0x244e140778012) (w 0x26600485c68113 0x268a04fc0091331 0x2448040a58012 0x2de004897e814f)) (q (w 0x26c205ec0090df5 0x2449940c38012 0x32e00489aa818f 0x2572066c0090df1) (w 0x2443140d18012 0x36e004891a81a7 0x2cda06ec0090605 0x2442040e98012))) (q (q (w 0x3ce0048e4081df 0x3af207bc0091b5d 0x2479d40f98012 0x4060048de281fb) (w 0x3202082c0090ca9 0x2406f41078012 0x426004840281bf 0x3c0a07ac00901e9)) (q (w 0x24031410d8012 0x44e00482ac80c7 0x153a08bc0090f19 0x2461f41198012) (w 0x476430809e8013 0x1552091cdd30195 0xdcc04f41258a4e 0x4c63748ad0824f)))) (q (q (q (w 0x2a6a099c34515b1 0x16f4119413d89b6 0x2162ab8084827f 0xb20a2c05d1681) (w 0x264403e40018002 0x1f637381a0805b 0x27a08ac1270229 0xb2c09d40a18142)) (q (w 0x4ee2178046824f 0x11a0a3c435008d 0x10cc023414d8a9a 0x54e2a8804682a3) (w 0x11a0abc523008d 0x147c0234165885a 0x486090804682cf 0x11a08dc11b008d))) (q (q (w 0x47c02341698a4a 0x4a60948046823f 0x11a0b5c505008d 0x1424023416f8a06) (w 0x5ce277855a808f 0x10f2097c4ef025d 0x13bc21b418389de 0x62e277843a8313)) (q (w 0x14b200ac4ef0029 0x13bc2b0418d89de 0x4ce3748132831f 0x8720bbc6e702ed) (w 0x3bc2d7405d80ba 0x1ee091807a8323 0x48e5e8826f0ee1 0x13ec06382cb01b5))))) (q (q (q (q (w 0x65e28a854a832b 0x1b9c0678643080d 0x65e2888196819f 0x1b8c6b283790031) (w 0x25da0cdc13718f6 0x29ea0d0c97b0bce 0x14f402b41b58dce 0x5fc0bd80578ada)) (q (w 0xb8c47f85f30be2 0x26a44be899712b6 0xcaa0dfc061003e 0x244c21c85150386) (w 0x17ac27a895511f2 0x46435785e70bda 0x70c0bd832a8397 0x23f403d8c4f0462))) (q (q (w 0x72c578891712b2 0x3344059809b0216 0x1ff43a486af0a6e 0x1fec385880316aa) (w 0x7c40387110f8a 0x46434c88050e76 0x1cec3e281bf0342 0x1a643fd88050e16)) (q (w 0x2440e6893f0592 0x6d408c802b0ae6 0x23c0cd80611bfe 0x1342f28571137a) (w 0x179c04f407b8aea 0x1ec047c0cb0186 0x1ee0268571036a 0x1b9c03e803b0521)))) (q (q (q (w 0xe2c047803b82ee 0x1f62f2837b018a 0x23e20bbca751379 0x255448983990122) (w 0x1ec03e837b06a2 0x4fc2f38571009a 0x31409b812a8123 0x2442d5807c8257)) (q (w 0x277c03d8571009a 0x3141c5803b00fa 0x1794026807b06f6 0x33c025403b8ae2) (w 0x131a025c0770b6e 0x15e42bb80d507da 0x1de20386e3018a 0xb04170857903b5))) (q (q (w 0x204436b8cd901ae 0x256a03bc87900ee 0x357c034407b98ba 0x24637180c500fb) (w 0x2bc42f3817f11fd 0x2462038090819f 0x1dc048807d0ca1 0x1f6025803b080e)) (q (w 0x2f416f8577000d 0x37cc74688790af2 0xa6c04d40918716 0x16c227812f0d86) (w 0x9a469585e30312 0x15dc06a8007058e 0x1e401586470af2 0x1e1c58df300ea))))))) (q (q (q (q (q (q (w 0x117c06784870ad9 0xc8c64a86bb0872 0x15a203cc07b0bca 0x1b0c28680a1019e) (w 0x201c3e2871100f2 0x2242f28699100a 0x1e6047807b1f16 0xf1c03c84c909c9)) (q (w 0x7442bd83cb079a 0x14d409180450132 0x12ec25e84e480f3 0x1b7c3748079058e) (w 0x37cc02280990dc6 0x24400381230716 0x6cc64340798bca 0x200c4038b550e22))) (q (q (w 0x250448986990732 0x1a2c08e885311f2 0xb244ef807b011e 0x9b40db8de91a56) (w 0x23c03c861704e2 0x48c6f98091000e 0x2242f2807d0716 0x30201dc03b0096)) (q (w 0xf7c2f685eb07c2 0x23a44ca899311f2 0x388459185370112 0x36fc01a404b811e) (w 0x23c08286e70e7e 0x1ee40e8af280f3 0x13dc088810f0309 0x1f6315862d0b96)))) (q (q (q (w 0x135c2c7811109f1 0x18b42e5807d0a2a 0x1f63a485390c56 0x118464a81830271) (w 0x135c1de81110b1e 0x145400784f90d86 0x13cc106820f0a1a 0x41404785e50ba6)) (q (w 0x17cc03e87df0e92 0x14e406980cb0be2 0x1ec001807903be 0x3e03c81df01a2) (w 0x20743a48a2f0ef5 0x77c29c85e50d9a 0x1ec1a88a8c80f7 0xd400781e30216))) (q (q (w 0x32c2e58079020a 0x2074033856a80f7 0x5f427b87490f7e 0xd8c37e84d50a2a) (w 0x18b429c80d101a6 0x2b0a033c5cb03be 0x19c27c85390e92 0x17c42f385cb00f6)) (q (w 0x77c29c80cb0be6 0x14343bd406780f2 0x163c1b1801280f7 0x14e406880d309ae) (w 0x4a03ec5e500f6 0x2b02009c1df0a72 0x3943d181df091a 0x1f40be801306c6))))) (q (q (q (q (w 0x17c42f385e500f6 0x14e406880cb0be6 0x3c0f1807903be 0x4e0338035020a) (w 0x20743a4841f09e5 0x1ec06585390d92 0x1e40ef85e50026 0x41401a800f03c6)) (q (w 0x1ec0f1401380ce 0x213411a804480f7 0x1f626180d5078e 0x20743a4807b0345) (w 0x14e406883610da2 0x3c033801303be 0x41401a80790bca 0x4e0b3877a801f))) (q (q (w 0x3e2033c44d0ce5 0xd64366881d0e8e 0x11c085811303c6 0xc8c254806702ce) (w 0x77c06881670d86 0x2d9c794816a80f7 0x3b6402340919836 0xfcc42440a182de)) (q (w 0x24fc03d40bd898e 0xc8c085830c80f7 0x170c34140c183c6 0xb5c13b848701b6) (w 0x5fc63383a31eaa 0x32432b84e9014e 0x2941e888250e22 0x13240ef83590196)))) (q (q (q (w 0x5ac23d84db0a6a 0x28404884a30182 0xf4440e87470646 0x78c1ac80cb014a) (w 0x3e2060c1df01a2 0x12a403380470216 0xf4440e87470182 0x78c1ac807b014a)) (q (w 0x59c36183230026 0x23c2f280d1001e 0xd4065807903be 0x5b4097400f820a) (w 0xd453c800e8027 0x2972007c105011e 0xd635f86bd02ae 0x19e0a9814d0031))) (q (q (w 0x212a007c73f001d 0x51401c8b6900ce 0x55c2b9805f0252 0xe63bd857502d2) (w 0x19e03a8bd70059 0x1d618f8ed317ad 0x1e60b4815700bd 0x66a007c00f013d)) (q (w 0x1d142b4407b8256 0xc7bd408f89e6 0x15dc17e40c1903a 0x370c03740c98af2) (w 0x5ac5028fe0819f 0x1af4360824b02de 0x1b1c0668a6d01cb 0x41544bd40f982ce)))))) (q (q (q (q (q (w 0x1eac4eb8e5305c6 0x74c2cd41058836 0xa2c1fd840b1d06 0x47c38780190952) (w 0x51c2eb811b0286 0x414008860502a2 0x59c361816b02de 0xb8c65d897a820b)) (q (w 0x14d429f8104821f 0x43a082c6cd14ca 0x354c254833f017a 0x5bc0b5844d0276) (w 0x1b343658ac70a6a 0x41452e83350692 0x2f6532816701f2 0x14d407283450199))) (q (q (w 0x1b0a072c1670d8e 0x17c68084a5029e 0x7141fc857a81f3 0x41620386d90daa) (w 0xfe408282130af5 0x41636a84070512 0x264c44a8bc90d31 0x1a2c4cb811d132a)) (q (w 0x3dc164803b0006 0x2b464a81a9033e 0x1e9c04481250dd2 0x136c26084bf07d2) (w 0x78a01dc9d70dce 0x2bd46e2881b060e 0x325406b8a15014e 0x31c3ef8711015a)))) (q (q (q (w 0xa1480087ed0fee 0x29406d86191602 0x27c06180cb001e 0x494101803b01a2) (w 0x1b9c4eb80890dd2 0x130425f83e90f4e 0x3f6c525403b89b6 0xdc64a8ee71afe)) (q (w 0xfa43d3803b034a 0x136c4eb84c1097e 0xa7a01dc1250dce 0x4f41f4884d03fa) (w 0x136c0828c950356 0x32540cf40d7824a 0x264074813d00de 0x49414c86e901ae))) (q (q (w 0x183c07c40d78406 0x35e06b803a81d3 0x3a464a81ab054a 0x27fa074c4db024a) (w 0x32c05283530c32 0x184a07cc0d10186 0xb4c068410582ba 0xd2c038410f832a)) (q (w 0x15401b810e80e3 0x37ec008800880ab 0x9fc0a18b090b52 0xc6c69582a1053e) (w 0xd640f1833b0062 0x12b4006865306a2 0xc61a58fdc801b 0x1b0c0578a950199))))) (q (q (q (q (w 0x71c1a3410f8d82 0xa8477b84a88227 0x32c30c82828237 0x1bc0758577003a) (w 0x1cf43e0817b189e 0x1eb43d8882d16aa 0x45c0778cd102fe 0x29c0f080b70226)) (q (w 0x3854061802b1f62 0x46c04e813f014a 0x17c09280311a02 0x4fc044811b015e) (w 0x760188d011c2a 0x4e405080cd16d9 0x3bc037800d02ca 0x17c09280b70226))) (q (q (w 0x34047d8811b015e 0x34400e81df0062 0x722006c2c900aa 0x13a41238c951a02) (w 0x3ae1bb80ad14ea 0x3406d82d7014e 0x312006c0d100aa 0x121c31b81df091e)) (q (w 0xf3406580a108be 0xb0c0e3806f0aee 0x29407180e70582 0xcec00680b31bf6) (w 0x36c0188d010592 0x15406880a705ae 0x1f4c3ef805081c7 0x45c05d80df00a6)))) (q (q (q (w 0xb0c0d78125016e 0x22405380b301a6 0x32c05280c30c32 0x11444f080a100a3) (w 0x340407385e516c6 0x340598dfb0062 0x34405382d701b6 0x78c02d82c900aa)) (q (w 0x28ec02140df8676 0xb2406f80e3093e 0xc4680800d0166 0x34405382d701b6) (w 0x1c840ef404380aa 0x13a06fc0c30c32 0x37c36082c10796 0x114454a84570112))) (q (q (w 0x16c00880cb014a 0x49408b86c300b7 0x2cc6fd8043019e 0x36c0188d01001a) (w 0x15406880a705ae 0xc4680811b0592 0x34405382d701b6 0xa82006c2c900aa)) (q (w 0x3464a805f015e 0x29c16b80db0062 0x3606880550592 0x34021c0eb00a9) (w 0xb6c34588f8801b 0xf643844055939a 0x34021805481bf 0x10e1cb8da4801b)))))))) (q (q (q (q (q (q (q (w 0x359c7ed81710dc5 0xc3c36140558582 0x29c0bf83a10646 0x38e41287111c3e) (w 0x2dc3b18fb1014d 0x1b3400680e301cf 0x31c068835f0a6a 0x29463c8a3c81d7)) (q (w 0x38c46883d102d6 0x387c063835f0196 0x38e07580d1001a 0x3ae05680df0ce5) (w 0x34406380e301cd 0x12649f804881c7 0x234404bc539012d 0x38c073c50d02ce))) (q (q (w 0x552071c0c701a2 0x3441af80e3082a 0x38e00780cb018e 0x136c0c9857501d1) (w 0x3740cf41139c2a 0x1b0426d81930226 0x46e07181df0227 0x46e08d81251929)) (q (w 0x27402e850100bd 0x8ac3d8873d0e6a 0x344053811b016e 0x38543bc802b018e) (w 0x17a08dc0e303be 0x46c05680df00ba 0x38c0ef8e150ef2 0x101c70b8fd48237)))) (q (q (q (w 0x47e10186491622 0x15ac05c83270c51 0x1e0c3df8adf0742 0x3e40e080870ece) (w 0x30c0bf80d3014a 0x31c06881e306a6 0x136c0248a3c8173 0x130469d84be8093)) (q (w 0x3e429a80b881f3 0x22400280db01d2 0x78c1a98049014a 0x58c05b84db023e) (w 0x31c068800d014e 0x3854061802b0196 0x8a428680e303be 0x1608d8d010696))) (q (q (w 0x76401f848902b5 0x1fb40f88ab1167e 0x1f3c3e587590e22 0x129c0ce83cf0b02) (w 0x46414284e91576 0x384056807101b6 0x46c680834b000a 0x27c06380d1001a)) (q (w 0x3854061800f0196 0x11a002c0e303be 0xc34468810b0276 0x1e0c3c0874714a2) (w 0x1b0c0f1832318ce 0x39c063877b0ce6 0x31c068800d014e 0x3f40ef80050bfa))))) (q (q (q (q (w 0x1946d2403f9c2a 0x86c0a28ad70216 0x78c2b88100808f 0x20743b48749008e) (w 0x234429c80db103e 0x59c68086bb01e2 0xfc05680eb0a1a 0x34470a85fd03be)) (q (w 0xfe0028181018e 0x37433e81a703cd 0x4430181ef015e 0x4062023c33b0ef6) (w 0x29c05b80ef022e 0x136c2bc819280cb 0x34402381e300ca 0xa92032c005018e))) (q (q (w 0x372038c57711ba 0x1aec03880c90356 0x140c080651a02 0x2e606f8c9480cb) (w 0x11ec6fa8351024d 0x1d4c0c487870fde 0x188c0f585e31506 0x28240dc86170c4a)) (q (w 0x67411d80a507aa 0x13a455d8571094e 0x8a406d8119050a 0x149c35d86b701e2) (w 0x1940568fb11a02 0x34c00680cd0056 0x60404f80c701a2 0x1601f80c3000a)))) (q (q (q (w 0x62c0b989f30bbd 0xc7c695812106a2 0x313c02b403f835a 0x208c41682370f8a) (w 0x15e62d881f1042 0x344c3388679007d 0x45c077805703c6 0x2c2400b828b016e)) (q (w 0xa8417080db0052 0x181c09a80af054a 0x34c3618609152a 0x29c0bf80cb000a) (w 0x38540ef865901a2 0x3ff405b4017813e 0x78c092835918ce 0x5c191833b192a))) (q (q (w 0x3440068e1503be 0x3343604017814e 0x1b3c29c80e48053 0x1054633878114a2) (w 0x101a01fc1e30646 0xec0cc86d504ea 0x12940c9823f048a 0x80c26d860f018a)) (q (w 0x9a45e1403b824a 0x79464183851766 0x183c059805a80af 0x4fc150801d019e) (w 0x45c06882e10062 0xa436086c30076 0x183a02dc005002e 0x176361805d0a02)))))) (q (q (q (q (q (w 0x1962b687f1167d 0x18a460182370f0d 0x18a2062c357037a 0x1cdc11b80ed0176) (w 0x3146e287850f0e 0x1cac02e809d00ca 0x14c02d80db0232 0x45c077805703c6)) (q (w 0x1b0c04f803b016e 0x34014802b0d82 0x3c065800501a6 0x30c06880a702fe) (w 0x14400e4057802e 0x78c00782e1027e 0xac64a812501de 0xcec01f81df000a))) (q (q (w 0x344053801700ae 0x2ec38f401d801a 0x31411b86290222 0x300c03287870f02) (w 0x7406d81190e56 0x3bc015809f00a6 0x4940ef80b7022e 0xcec64a81e3007e)) (q (w 0x5c06180570646 0x34c00680a702fe 0x5e00780cb01a2 0x5c05680b914e9) (w 0x21c3df4017800a 0x121c03e401d8ad2 0x15ec00483e91582 0x14e426d806d0092)))) (q (q (q (w 0x29c0bf8e1503be 0x34041a58a7501a2 0x1400b850d02ce 0xc9c3e28148807f) (w 0xffc3c58f871046 0x34c05280090fd2 0x14e40bf80cb001e 0x78c02481df06b2)) (q (w 0x385432c8229007e 0x3f7406d80d1014e 0x34041a5809f14ea 0x1400b850d02ce) (w 0x9740204009801a 0x20b45288bc10fd2 0x1f043de8421083e 0x3bc0458569011e))) (q (q (w 0x77c29c8009016e 0x32c0b3850d1c2a 0xd2c53a80a702fe 0x5c06880051a02) (w 0x32c05181de8013 0x46406d828502ce 0xd2c00480c31fba 0x3c00b80051a02)) (q (w 0x1ab42bd403f81a2 0x26462c8b130942 0x136c101807b0532 0x10653a8fdd008a) (w 0x37140ac8bbf0e31 0x2d5438884f503b2 0x1efc3e187c90e92 0x45c0778569011e))))) (q (q (q (q (w 0x464142803f0082 0x29c0bf80090186 0xd2c7ee8a7501b6 0x59c68085270452) (w 0x32c00780170a1a 0x1406880d3001a 0x26c00984c08013 0x3bbc06a83ed0016)) (q (w 0x2e26d857711ba 0x2c00bc0ef0039 0x14340b385290a72 0x3342fe86c30af2) (w 0x5fc004818103be 0x1453a80a701a2 0xa841708760803b 0x4430280af054a))) (q (q (w 0x1c03b403f8d86 0x1c08b8016800f 0xfc28686b70ae2 0x3440bf801d0056) (w 0x29d405380090302 0x15c40034005800a 0x5e05680de800f 0x761ac8ee1158d)) (q (w 0xfe2bb88dd0951 0x1464a86bb07b2 0x3c4a002c0090302 0x3340c040098a72) (w 0x260a028c6c30bfa 0x432029c5370a72 0xa940d482a50356 0x16e345805880af)))) (q (q (q (w 0x8f415c80150635 0xa7c1e584bf0986 0x59c03685a900de 0x383a02ec49d0a52) (w 0xdaa02ec05d0012 0x62402140658a6a 0x5140168095002a 0x128a016cdd90436)) (q (w 0x25da021c0a10122 0x1a2c20288f902ea 0xaea03dc00500ef 0x1f67898a651e0a) (w 0x21e62c893f0131 0x32ba045c0530321 0x1ffa048ca650a86 0x2674482891f00a6))) (q (q (w 0x244045405392c2 0x20143a48a510f8a 0x345a048c7fd0ff6 0x1bc04886990ae6) (w 0x14c077800d00da 0x59c03d8d011fba 0x246002810f0a1a 0x22c2da80fb1781)) (q (w 0x294438587c500fa 0x1f607787fb100a 0x394c4a084871169 0x167434580230832) (w 0x14c048807d0d32 0x12747ee8045010e 0x59c68085270942 0x3bc03d810f0a1a))))))) (q (q (q (q (q (q (w 0x47203ec005001a 0x345c34c80918d16 0x101429c836a812b 0x2bc092805f000a) (w 0x645e384be8147 0x170c1f4813d0922 0x16a404980f700de 0x49402f84db00da)) (q (w 0x2200cc0ab015e 0x64202893f012e 0x43c28681670146 0x1740b3400980fa) (w 0x24fc04a87fb14a2 0x17c0048fdd021e 0x14057807d024a 0x166c2bd4009801a))) (q (q (w 0xa8406e81a703e6 0x12a41ea83fb054a 0x2fc1504019894a 0x19c433b8019054a) (w 0x6600480290d86 0x1a2c7298059011d 0x3f7402980ef0006 0x59c286800500f6)) (q (w 0x63a014c0191a02 0x130404d83ed02da 0x15c0d480d5145a 0x136c25383d5054a) (w 0x640b38d010052 0x667d880098012 0xa61a88d2b1571 0xa4707809714c9)))) (q (q (q (w 0x2c2400c850d02ce 0x2453a81791576 0x2246204009800a 0x3449f809d01de) (w 0x6600480051c2a 0xf2c02a8457009d 0xc4067860f201a 0x24fc3608e1505c2)) (q (w 0x3d444c940318d86 0x25544cb891311d2 0x200c5aa80310d16 0x6449f80890d32) (w 0x3854002800d01de 0xc600486c30bca 0x1b0c018803b0225 0xc60048e150d82))) (q (q (w 0x38547ee8045010d 0x35c03280f88077 0x127401d893f0032 0x143468085270942) (w 0xac00280af0062 0x183a00cc0091c2a 0x1b0c25483d900ae 0xc402b8d008063)) (q (w 0xc600c80091c2a 0xb8415287b50d85 0xee01880190542 0x1a2c47c8d6f12a9) (w 0x143468085270082 0xa8417081190076 0xac00280190062 0x1b0a00cc0091c2a))))) (q (q (q (q (w 0xc605680171122 0x2efc27981b103b9 0x1c442c6853703d6 0x244c41e87491506) (w 0x26544bb892b132e 0x200c403885312aa 0x18434c868b0ffa 0x1242bd403b8232)) (q (w 0x129c1ea808d0076 0x143468082290352 0xdc55d819d0062 0x640568a7509d2) (w 0x34004802b1c2a 0x660288009800a 0x25dc2a988c10ff5 0x224345869911f2))) (q (q (w 0xa4c08480b10ae2 0x17f4002800d008e 0xc600480110d86 0x265c48981c31281) (w 0x8434588f912aa 0x1f2c5aa87c50e22 0x1ff44018805100e 0x2c2407786991906)) (q (w 0xa84170828b0232 0x2bc00c8031054a 0x1b0c00885e50bfa 0x860048005001a) (w 0x340402b802f0011 0x8ec038402f8042 0x13cc30b841b0bc6 0x22c0298543143e)))) (q (q (q (w 0x14a40b3850d0016 0x1d240c086b70af2 0x1f143fd8a510ffa 0x34047ee8095100a) (w 0x84004802f0ae2 0x178a005c00d000a 0xa6422580318c8a 0x1ac23c8030806f)) (q (w 0x41c24d84168063 0x1c411d80370062 0x2c70a80070132 0xbc7ee8571008a) (w 0x8468085270d6e 0x2caa003c0090302 0x1fec52889e314ca 0x9f2005c0610d32))) (q (q (w 0x4c09784c502c2 0x345c00584930136 0x129c01683d50ae2 0x14a429380cd0352) (w 0xa400c81671a02 0x29d40c08005001a 0x2b41528b0909d2 0x2e00381790012)) (q (w 0x73a009cfb1000d 0xf44cb8913107a 0x61c71581030d16 0x200c5418081063e) (w 0x6608c80610d32 0x2cc04d810b0b19 0x1c2c00c8cfd1646 0x1ff43fd874913c6)))))) (q (q (q (q (q (w 0x46401580610d32 0x9c0c48ef88033 0x15c41ea8019010a 0x149c35b81a9094e) (w 0x4c2868d010a52 0x2c24005802b1c2a 0x13a41528179033a 0x60400380ad14ea)) (q (w 0x1e002800d0012 0x1292004c12500ed 0x24002400b8086 0xe82004c007192a) (w 0x4e403871100b6 0x1a2c4bb85370229 0xcec00281250056 0x260048007192a))) (q (q (w 0x23e44bb801d1281 0x34011868b080a 0x49419d8323000a 0x4a00cc007192a) (w 0x140038323001a 0x46409f80888027 0x15b40cb8024803b 0x41429b815f0a7a)) (q (w 0x1542bd402184aa 0x3a64170813f156a 0x10fc19183a70042 0x1c443e287fb0e16) (w 0x1cec00f8351100e 0x3bc34c8013100a 0xac70a8009003a 0x140038c950032)))) (q (q (q (w 0xfc002805b001a 0x1c64a852707b2 0x1c64a81250046 0x1c64a8527002e) (w 0x1e80680f2800b 0x267d28e9b1911 0xe4a002c00500d1 0x4032006c61b1826)) (q (w 0x14d41a8816f1efa 0x24f2009cafd1976 0x22642a1897b001a 0x5e1b480bc801b) (w 0x24ac47c82d51405 0xcfc0b7868b0a6a 0x2f6c04180150112 0x1c03a806700de))) (q (q (w 0xf242698a771a02 0xcd4177803317be 0x4940394007800a 0x32200cc005002b) (w 0x76002834505de 0x23e44bb882d17a9 0x1a2c40f8e531256 0x6400e89df001a)) (q (w 0x5c780400d800e 0x265200bc89912da 0x1794001868b0b9e 0xd1404186c3067e) (w 0x136c00b881d0fbe 0x340b3801d0016 0x26f40488005000e 0x1a40198004800f))))) (q (q (q (q (w 0x2450e8ca0801b 0xcd401c8b910aea 0x24fc6504009800a 0x21540048b09002f) (w 0x264c1a885391ca6 0x294470e86cb15fa 0x1a6440187fb13f6 0x41344ca811d1226)) (q (w 0x2f6408c80050d16 0x277c4e5800d000e 0xda42d283048013 0x1a2c495811d1282) (w 0x277c004800717b2 0x47452380fe801b 0x2f64004800d0d16 0x12003c0070232))) (q (q (w 0x892003c0070152 0x329427e8fd3156a 0xcd41b787730282 0x1832004c00505ce) (w 0x1465681251cf6 0x4200cc9bd001b 0x141a280af02ce 0xd140bb8006803f)) (q (w 0x34040084021800a 0xd147ee8069015e 0x460038005195a 0x264c72981bb0d31) (w 0x244c2b8801905ba 0x47447c80110232 0x4600380210d16 0x1a200ccb691bf5)))) (q (q (q (w 0x28200ac005002a 0x173c025800902ca 0x1f1403980cf1a02 0xc4168b1b0fbe) (w 0x207c40e882300d2 0x54729897715fa 0x47482689950032 0xd147ee868b10a6)) (q (w 0x1c00282df195a 0x98c6f640038022 0xd440a582bf0013 0x294457e8cbb1ca6) (w 0x244c16e86990ff6 0x1a2c08e88f9132a 0x12641a280030232 0x44003800505be))) (q (q (w 0x141a2800703ae 0x289a001c40513be 0x4b2003c005016a 0x140018a5305de) (w 0xac1778007031a 0x14001813314a6 0x340412480168023 0x5e0028a2714a6)) (q (w 0x23a4489801b0129 0x5c34589931256 0x4c400382c905be 0x44002800317e2) (w 0x1e4543400380d2 0x1e01a8609152a 0x4640e87df01b1 0x740344017987a))))))))) (q (q (q (q (w 0x5400b80b68033 0x30c00c80cb013e 0xd1403140158006 0x77c00bc003000a) (w 0x1200ac003002a 0x1a400a801994f2 0x143798006802b 0x29c0008cd6800f)) (q (w 0x1a4733801f01de 0x3d6463483df0c5e 0x1b2440f882d1636 0x5406d84ad0a7e) (w 0x1a2000c005068a 0x188400080b7001a 0x4640618571014a 0x540028cad013e))) (q (q (w 0x6da000c00303be 0x2dc1a8814b0012 0x32c0088c3d0d96 0xd1424c8001082a) (w 0x54061800503be 0x600b8003013e 0x1bcc7338bdb04b5 0xb7c0348005068a)) (q (w 0xa000c0050002 0x26034800514f2 0x2bf2006c01900d1 0x14e400680c30022) (w 0x24065809f03be 0x1453c80168013 0x1fc26d80b6801b 0x36c0b381e30016)))) (q (q (q (w 0x4a005c0cb002a 0x399c053800b0182 0x3c06581df0c36 0xc06186c3018e) (w 0x4004800702ce 0x1a40068005068a 0x2dc0598a3c800f 0x36c16889f117ea)) (q (w 0x1da400a80f506d2 0x40638889103e 0xc0ef803303c6 0x34002800714f2) (w 0xd14733400180d2 0x59c1454009800a 0x408b8539003e 0xc0ef8009014e))) (q (w 0x1a4006800714f2 0x4d000a 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h48 h58 h64 h89 h90 h100 h105 h112 h114 h123 h125
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have good : Claims4 f s2223197 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3861,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1001,(R u100 Z1830 100),Z2783⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3952,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1176,(R u71 Z2003 71),Z2907⟩,⟨⟨Z566,Z4029,Z566,Z566⟩,Z1421,Z2317,Z3319⟩,⟨⟨Z771,Z4130,Z771,Z771⟩,Z1571,(R Z2564 u49 49),Z3614⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3884,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1048,Z1869,Z2811⟩,⟨⟨(R Z447 u26 26),Z3972,(R Z447 u26 26),(R Z447 u26 26)⟩,(R (R u90 (R Z1318 u89 89) 90) u122 122),Z2161,Z3098⟩,⟨⟨Z616,Z4063,Z616,Z616⟩,(R (R Z1480 u89 89) u125 125),Z2362,Z3378⟩,⟨⟨Z858,Z4154,Z858,Z858⟩,(R Z1610 u64 64),Z2649,Z3690⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3912,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u70 Z1095 70),(R u6 Z1909 6),Z2841⟩,⟨⟨Z490,Z3990,Z490,Z490⟩,(R (R Z1371 u89 89) u123 123),(R (R Z2219 u105 105) u123 123),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u70 Z661 70),(R Z4083 u114 114),(R u70 Z661 70),(R u70 Z661 70)⟩,(R u90 Z1518 90),(R u48 Z2389 48),Z3446⟩,⟨Z916,(R u1 Z1653 1),Z2691,Z3760⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3932,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1139 71),Z1958,Z2878⟩,⟨⟨Z527,Z4010,Z527,Z527⟩,(R u90 Z1403 90),(R u100 Z2257 100),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u71 Z714 71),Z4101,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1543,(R Z2432 u112 112),Z3547⟩,⟨Z951,Z1763,(R u113 Z2745 113),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1009,(R u100 Z1837 100),Z2794⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3958,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1190,(R u48 Z2019 48),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z579,Z4034,Z579,Z579⟩,Z1431,(R (R Z2327 u105 105) u125 125),Z3328⟩,⟨⟨(R Z790 u112 112),Z4135,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1576,(R (R Z2616 u49 49) u59 59),Z3618⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3896,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1057,Z1880,Z2819⟩,⟨⟨(R u90 Z457 90),Z3976,(R u90 Z457 90),(R u90 Z457 90)⟩,Z1322,(R (R Z2168 u105 105) u122 122),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z625,Z4068,Z625,Z625⟩,Z1485,Z2374,Z3385⟩,⟨⟨(R u90 Z876 90),Z4158,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1614,Z2656,Z3718⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3918,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1102 70),(R u6 Z1920 6),Z2849⟩,⟨⟨Z503,Z3996,Z503,Z503⟩,Z1375,Z2223,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u70 Z670 70),Z4087,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1523,Z2399,Z3483⟩,⟨Z928,(R u65 Z1679 65),Z2700,Z3764⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3936,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1148 71),(R u7 Z1968 7),(R Z2883 u64 64)⟩,⟨⟨Z548,Z4014,Z548,Z548⟩,Z1408,(R u100 Z2264 100),Z3294⟩,⟨⟨(R u71 Z723 71),Z4117,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1547,(R (R u48 Z2458 48) u64 64),Z3575⟩,⟨Z961,(R u100 Z1774 100),Z2755,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1025 u5 5),(R u100 Z1847 100),Z2803⟩,⟨⟨(R u1 Z379 1),Z3962,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1210,(R u100 Z2043 100),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z596,Z4039,Z596,Z596⟩,Z1456,(R u48 Z2331 48),Z3339⟩,⟨⟨(R u65 Z821 65),Z4139,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1582,(R u113 Z2623 113),Z3641⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3902,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1073 6),Z1889,Z2824⟩,⟨⟨Z469,Z3980,Z469,Z469⟩,(R (R Z1346 u25 25) u59 59),(R (R Z2193 u41 41) u59 59),(R u58 Z3175 58)⟩,⟨⟨(R Z631 u69 69),Z4073,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1509,(R Z2379 u112 112),Z3422⟩,⟨⟨Z900,Z4162,Z900,Z900⟩,Z1626,Z2665,Z3724⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3922,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1113 7),(R u70 Z1941 70),Z2855⟩,⟨⟨Z512,(R Z4002 u114 114),Z512,Z512⟩,Z1383,(R u48 Z2230 48),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u70 Z677 70),Z4092,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1534,Z2421,Z3508⟩,⟨Z935,(R Z1715 u36 36),(R (R Z2722 u49 49) u61 61),Z3784⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3942,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1155 71),(R u71 Z1988 71),Z2887⟩,⟨⟨Z552,Z4019,Z552,Z552⟩,(R u90 Z1413 90),Z2285,Z3303⟩,⟨⟨(R u71 Z730 71),Z4121,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1562,(R u121 (R u113 Z2525 113) 121),Z3589⟩,⟨Z977,(R u100 Z1780 100),Z2759,Z3829⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3880,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1035,(R u100 Z1851 100),Z2807⟩,⟨⟨(R u65 Z405 65),Z3968,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1215,(R Z2139 u41 41),(R (R Z3077 u59 59) u64 64)⟩,⟨⟨Z609,Z4044,Z609,Z609⟩,(R (R Z1476 u89 89) u125 125),(R u48 Z2342 48),Z3372⟩,⟨⟨(R u113 (R u65 Z834 65) 113),(R Z4150 u114 114),(R u113 (R u65 Z834 65) 113),(R u113 (R u65 Z834 65) 113)⟩,Z1586,Z2639,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3906,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1086 70),(R Z1901 u69 69),Z2837⟩,⟨⟨Z480,Z3986,Z480,Z480⟩,Z1354,Z2201,Z3199⟩,⟨⟨(R u6 Z642 6),Z4077,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u90 Z1513 90),(R u48 Z2385 48),Z3436⟩,⟨⟨Z907,Z4166,Z907,Z907⟩,Z1637,(R u100 Z2681 100),Z3739⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3928,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1127 7),(R u70 Z1949 70),Z2859⟩,⟨⟨Z521,Z4006,Z521,Z521⟩,Z1393,(R u48 Z2242 48),Z3247⟩,⟨⟨(R u7 Z700 7),Z4097,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1538,Z2427,Z3515⟩,⟨Z945,(R u100 Z1730 100),(R u113 Z2733 113),Z3791⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3946,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1168,(R u71 Z1997 71),Z2899⟩,⟨⟨Z557,(R Z4025 u114 114),Z557,Z557⟩,(R u90 Z1417 90),(R (R Z2302 u41 41) u61 61),(R Z3315 u112 112)⟩,⟨⟨(R u48 Z749 48),Z4126,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1566,(R u121 (R u113 Z2532 113) 121),Z3596⟩,⟨Z994,(R u100 Z1826 100),Z2766,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3862,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1002,(R u100 Z1833 100),Z2787⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3953,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1178,(R u71 Z2004 71),Z2908⟩,⟨⟨Z575,Z4030,Z575,Z575⟩,Z1426,(R (R Z2323 u105 105) u125 125),Z3320⟩,⟨⟨Z777,Z4131,Z777,Z777⟩,Z1572,Z2594,Z3615⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3885,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1051 u69 69),(R Z1874 u5 5),Z2812⟩,⟨⟨(R u90 Z450 90),Z3973,(R u90 Z450 90),(R u90 Z450 90)⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R (R Z2164 u105 105) u122 122),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z618,Z4064,Z618,Z618⟩,Z1481,Z2363,Z3380⟩,⟨⟨(R Z866 u26 26),Z4155,(R Z866 u26 26),(R Z866 u26 26)⟩,(R Z1611 u64 64),Z2651,Z3696⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3913,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u70 Z1097 70),(R u6 Z1912 6),Z2843⟩,⟨⟨Z493,Z3993,Z493,Z493⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2220 u105 105) u123 123),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u70 Z664 70),Z4084,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u90 Z1519 90),Z2394,Z3456⟩,⟨Z919,(R u65 Z1670 65),(R u100 Z2692 100),Z3761⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3933,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1142 71),(R u7 Z1962 7),(R Z2880 u64 64)⟩,⟨⟨Z533,Z4011,Z533,Z533⟩,(R u90 Z1404 90),(R u100 Z2258 100),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u71 Z717 71),Z4113,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1544,(R Z2433 u112 112),Z3550⟩,⟨Z952,(R Z1768 u36 36),(R Z2750 u125 125),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1013,(R u100 Z1839 100),(R Z2800 u114 114)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3959,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1194,(R u48 Z2025 48),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z580,Z4035,Z580,Z580⟩,(R (R Z1450 u25 25) u61 61),(R (R Z2328 u105 105) u125 125),Z3331⟩,⟨⟨Z792,Z4136,Z792,Z792⟩,Z1578,(R (R Z2618 u49 49) u59 59),Z3619⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3899,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1060 6),Z1881,Z2820⟩,⟨⟨(R u90 Z459 90),Z3977,(R u90 Z459 90),(R u90 Z459 90)⟩,Z1339,(R Z2169 u122 122),(R Z3103 u123 123)⟩,⟨⟨(R Z627 u69 69),(R Z4070 u114 114),(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1506 u26 26),(R Z2376 u112 112),Z3390⟩,⟨⟨(R u90 Z882 90),Z4159,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1617,Z2658,Z3719⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3919,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1103 70),(R u70 Z1935 70),Z2850⟩,⟨⟨Z504,Z3997,Z504,Z504⟩,Z1380,(R u48 Z2224 48),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u70 Z673 70),Z4088,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u90 Z1525 90),Z2401,Z3491⟩,⟨Z929,(R u113 (R u65 Z1682 65) 113),Z2703,Z3776⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3937,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1150 71),(R u7 Z1971 7),(R Z2884 u64 64)⟩,⟨⟨Z549,Z4015,Z549,Z549⟩,Z1410,Z2265,Z3295⟩,⟨⟨(R u71 Z726 71),Z4118,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1549,(R (R u48 Z2459 48) u64 64),Z3577⟩,⟨Z973,(R u100 Z1775 100),Z2756,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3876,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1031,(R u100 Z1848 100),(R Z2804 u114 114)⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R Z3965 u114 114),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1212,(R u100 Z2049 100),(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z599,(R Z4041 u114 114),Z599,Z599⟩,Z1457,(R u48 Z2332 48),Z3341⟩,⟨⟨(R u65 Z824 65),(R Z4147 u114 114),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1583,(R u113 Z2624 113),Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3903,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1074 6),Z1892,Z2834⟩,⟨⟨Z474,Z3981,Z474,Z474⟩,(R Z1347 u59 59),(R (R Z2194 u41 41) u59 59),(R u58 Z3176 58)⟩,⟨⟨(R Z632 u69 69),Z4074,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1510,(R Z2381 u112 112),Z3432⟩,⟨⟨Z902,Z4163,Z902,Z902⟩,Z1634,Z2678,Z3733⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3925 u114 114),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1116 7),(R u70 Z1944 70),Z2856⟩,⟨⟨Z513,Z4003,Z513,Z513⟩,Z1384,Z2233,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u70 Z679 70),Z4093,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1535,Z2422,Z3510⟩,⟨Z937,(R u100 Z1720 100),(R (R Z2726 u49 49) u61 61),Z3786⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3943,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1156 71),(R u71 Z1991 71),Z2890⟩,⟨⟨Z553,Z4021,Z553,Z553⟩,(R u90 Z1414 90),(R (R Z2297 u41 41) u61 61),Z3305⟩,⟨⟨(R u71 Z732 71),Z4122,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1563,(R u121 (R u113 Z2528 113) 121),Z3591⟩,⟨Z979,Z1786,Z2760,Z3830⟩⟩⟩,⟨⟨⟨⟨Z35,Z3881,Z35,Z35⟩,Z1039,Z1852,Z2808⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3969,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u90 Z1307 90),Z2154,Z3095⟩,⟨⟨Z610,Z4045,Z610,Z610⟩,(R (R Z1477 u89 89) u125 125),(R u48 Z2345 48),Z3373⟩,⟨⟨(R u113 (R u65 Z837 65) 113),(R Z4151 u114 114),(R u113 (R u65 Z837 65) 113),(R u113 (R u65 Z837 65) 113)⟩,Z1587,(R Z2645 u123 123),Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3909,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1089 70),(R Z1903 u69 69),Z2838⟩,⟨⟨Z481,Z3987,Z481,Z481⟩,Z1356,Z2203,Z3200⟩,⟨⟨(R u6 Z647 6),Z4079,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u90 Z1514 90),(R u48 Z2386 48),Z3437⟩,⟨⟨Z909,Z4167,Z909,Z909⟩,Z1639,Z2682,Z3756⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3929,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1129 7),(R u70 Z1950 70),Z2865⟩,⟨⟨Z522,Z4007,Z522,Z522⟩,Z1394,(R u100 Z2251 100),Z3257⟩,⟨⟨(R u7 Z703 7),Z4098,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1539,(R Z2429 u112 112),Z3517⟩,⟨Z947,(R Z1744 u114 114),Z2736,Z3792⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3949,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1170,(R u71 Z1999 71),Z2900⟩,⟨⟨Z561,Z4026,Z561,Z561⟩,Z1418,Z2304,(R Z3316 u112 112)⟩,⟨⟨(R u48 Z752 48),Z4127,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1567,(R (R u113 Z2537 113) u114 114),Z3602⟩,⟨Z995,(R u100 Z1827 100),Z2779,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3863,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1003,(R u100 Z1834 100),Z2788⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3954,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1181,Z2005,Z2909⟩,⟨⟨Z577,Z4031,Z577,Z577⟩,Z1428,(R (R Z2325 u105 105) u125 125),Z3321⟩,⟨⟨(R Z787 u112 112),(R Z4133 u114 114),(R Z787 u112 112),(R Z787 u112 112)⟩,Z1573,Z2613,Z3616⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3886,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1053 u69 69),(R Z1875 u5 5),Z2813⟩,⟨⟨Z451,Z3974,Z451,Z451⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R (R Z2166 u105 105) u122 122),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z619,Z4066,Z619,Z619⟩,Z1483,Z2365,Z3382⟩,⟨⟨Z872,Z4156,Z872,Z872⟩,(R Z1612 u64 64),Z2652,Z3708⟩⟩,⟨⟨⟨Z188,Z3914,Z188,Z188⟩,(R u70 Z1099 70),(R u6 Z1914 6),Z2846⟩,⟨⟨Z495,Z3994,Z495,Z495⟩,(R Z1373 u123 123),(R Z2221 u123 123),(R Z3210 u122 122)⟩,⟨⟨(R u70 Z667 70),Z4085,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u90 Z1520 90),Z2395,Z3460⟩,⟨Z925,(R u65 Z1673 65),(R u100 Z2693 100),Z3762⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3934,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1144 71),(R u7 Z1965 7),(R Z2881 u64 64)⟩,⟨⟨Z534,Z4012,Z534,Z534⟩,(R u90 Z1405 90),Z2259,Z3291⟩,⟨⟨(R u71 Z720 71),Z4114,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1545,(R u48 Z2446 48),Z3572⟩,⟨Z954,(R Z1769 u36 36),Z2753,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1019,(R u100 Z1841 100),(R Z2801 u114 114)⟩,⟨⟨Z368,Z3960,Z368,Z368⟩,Z1200,(R Z2034 u36 36),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z584,Z4037,Z584,Z584⟩,(R (R Z1451 u25 25) u61 61),Z2329,Z3333⟩,⟨⟨(R u1 Z804 1),Z4137,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1579,(R Z2619 u59 59),Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3900,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1065 6),Z1883,Z2821⟩,⟨⟨(R u90 Z463 90),Z3978,(R u90 Z463 90),(R u90 Z463 90)⟩,(R (R Z1344 u25 25) u59 59),Z2170,(R Z3104 u122 122)⟩,⟨⟨(R Z628 u69 69),Z4071,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1507 u26 26),(R Z2377 u112 112),Z3405⟩,⟨⟨(R Z894 u114 114),Z4160,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1620,Z2660,Z3721⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3920,(R u6 Z260 6),(R u6 Z260 6)⟩,Z1105,(R u70 Z1938 70),Z2853⟩,⟨⟨Z507,Z3998,Z507,Z507⟩,Z1381,Z2227,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u70 Z674 70),Z4089,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u90 Z1526 90),Z2419,Z3498⟩,⟨Z931,(R u113 (R u65 Z1685 65) 113),Z2716,Z3778⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3938,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1152 71),(R u7 Z1973 7),(R Z2885 u64 64)⟩,⟨⟨Z550,Z4017,Z550,Z550⟩,Z1411,(R u100 Z2269 100),Z3297⟩,⟨⟨(R u71 Z727 71),Z4119,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1550,(R (R u48 Z2460 48) u64 64),Z3578⟩,⟨Z974,(R u100 Z1777 100),Z2757,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3877,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1032,(R u100 Z1849 100),(R Z2805 u114 114)⟩,⟨⟨(R u65 Z396 65),(R Z3966 u114 114),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1213,(R Z2061 u112 112),Z3052⟩,⟨⟨(R Z601 u5 5),Z4042,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1462,(R u48 Z2333 48),Z3351⟩,⟨⟨(R u113 (R u65 Z828 65) 113),(R Z4148 u114 114),(R u113 (R u65 Z828 65) 113),(R u113 (R u65 Z828 65) 113)⟩,Z1584,(R u113 Z2632 113),Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3904,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1077 6),Z1895,Z2835⟩,⟨⟨Z477,Z3982,Z477,Z477⟩,(R (R Z1348 u25 25) u59 59),(R Z2195 u59 59),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z633,Z4075,Z633,Z633⟩,Z1511,Z2382,Z3433⟩,⟨⟨Z903,Z4164,Z903,Z903⟩,Z1635,(R u100 Z2679 100),Z3735⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3926 u114 114),(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1118 7),(R u70 Z1946 70),Z2857⟩,⟨⟨Z516,Z4004,Z516,Z516⟩,Z1385,(R u48 Z2235 48),Z3245⟩,⟨⟨Z682,(R Z4095 u114 114),Z682,Z682⟩,Z1536,Z2424,Z3512⟩,⟨Z939,(R u100 Z1721 100),(R u113 Z2727 113),Z3787⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3944,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1158,(R u71 Z1993 71),Z2893⟩,⟨⟨Z554,Z4022,Z554,Z554⟩,(R u90 Z1415 90),(R (R Z2299 u41 41) u61 61),Z3308⟩,⟨⟨Z739,Z4123,Z739,Z739⟩,Z1564,(R u121 (R u113 Z2529 113) 121),Z3593⟩,⟨Z982,Z1789,Z2764,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3882,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1041,Z1860,Z2809⟩,⟨⟨Z421,Z3970,Z421,Z421⟩,(R u90 Z1309 90),Z2156,Z3096⟩,⟨⟨Z612,Z4046,Z612,Z612⟩,(R Z1478 u125 125),Z2360,Z3375⟩,⟨⟨Z845,(R Z4152 u114 114),Z845,Z845⟩,Z1598,Z2647,Z3670⟩⟩,⟨⟨⟨Z141,Z3910,Z141,Z141⟩,(R u70 Z1091 70),(R Z1904 u69 69),Z2839⟩,⟨⟨Z484,Z3988,Z484,Z484⟩,Z1365,Z2214,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u6 Z650 6),Z4080,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1516,(R u48 Z2387 48),Z3439⟩,⟨Z911,Z1640,(R u100 Z2683 100),Z3758⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3930,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1130 7),(R u70 Z1951 70),Z2869⟩,⟨⟨Z525,Z4008,Z525,Z525⟩,Z1395,Z2252,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u7 Z706 7),Z4099,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1540,(R Z2430 u112 112),Z3531⟩,⟨Z948,Z1746,(R u113 Z2738 113),Z3801⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3950,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1172,(R u71 Z2000 71),Z2903⟩,⟨⟨Z563,Z4027,Z563,Z563⟩,Z1419,Z2306,Z3317⟩,⟨⟨(R u48 Z755 48),Z4128,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1569,(R u58 Z2552 58),Z3603⟩,⟨Z997,(R u100 Z1828 100),Z2781,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3864,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1004,(R u100 Z1835 100),Z2793⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3957,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1184,Z2011,Z2910⟩,⟨⟨Z578,Z4033,Z578,Z578⟩,Z1430,(R Z2326 u125 125),Z3322⟩,⟨⟨(R Z789 u112 112),Z4134,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1575,(R (R Z2615 u49 49) u59 59),Z3617⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3895,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1056 u69 69),(R Z1878 u5 5),Z2817⟩,⟨⟨(R u90 Z453 90),Z3975,(R u90 Z453 90),(R u90 Z453 90)⟩,(R (R u90 Z1321 90) u122 122),(R (R Z2167 u105 105) u122 122),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z622,Z4067,Z622,Z622⟩,Z1484,Z2372,Z3384⟩,⟨⟨(R u90 Z873 90),Z4157,(R u90 Z873 90),(R u90 Z873 90)⟩,(R Z1613 u64 64),Z2654,Z3716⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3917,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1100 70),(R u6 Z1915 6),Z2847⟩,⟨⟨Z501,Z3995,Z501,Z501⟩,(R (R Z1374 u89 89) u123 123),(R (R Z2222 u105 105) u123 123),Z3211⟩,⟨⟨(R u70 Z668 70),Z4086,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1522,Z2398,Z3467⟩,⟨Z926,(R u113 (R u65 Z1676 65) 113),(R Z2695 u114 114),Z3763⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3935,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1146 71),(R u7 Z1967 7),Z2882⟩,⟨⟨Z537,Z4013,Z537,Z537⟩,Z1406,(R u100 Z2263 100),Z3292⟩,⟨⟨(R u71 Z721 71),(R Z4116 u114 114),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1546,(R (R u48 Z2456 48) u64 64),Z3574⟩,⟨Z957,(R u100 Z1773 100),Z2754,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1022,(R u100 Z1846 100),(R Z2802 u114 114)⟩,⟨⟨(R u1 Z370 1),Z3961,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1204,(R u100 Z2038 100),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z590,Z4038,Z590,Z590⟩,(R (R Z1454 u25 25) u61 61),(R u48 Z2330 48),Z3335⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4138,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1581,(R (R Z2620 u49 49) u59 59),Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3901,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1071 6),Z1886,Z2823⟩,⟨⟨(R u90 Z466 90),Z3979,(R u90 Z466 90),(R u90 Z466 90)⟩,(R (R Z1345 u25 25) u59 59),(R (R Z2191 u41 41) u59 59),Z3158⟩,⟨⟨(R Z630 u69 69),Z4072,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u90 Z1508 90),(R Z2378 u112 112),Z3415⟩,⟨⟨Z898,Z4161,Z898,Z898⟩,Z1623,Z2662,Z3722⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3921,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1110,(R u70 Z1940 70),Z2854⟩,⟨⟨Z510,(R Z4001 u114 114),Z510,Z510⟩,Z1382,(R u48 Z2229 48),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u70 Z676 70),Z4091,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1531,Z2420,Z3501⟩,⟨Z933,Z1693,(R (R Z2721 u49 49) u61 61),Z3783⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3941,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1153 71),(R u7 Z1974 7),Z2886⟩,⟨⟨Z551,Z4018,Z551,Z551⟩,(R u90 Z1412 90),Z2276,Z3301⟩,⟨⟨(R u71 Z729 71),Z4120,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1561,(R (R u48 Z2461 48) u64 64),Z3579⟩,⟨Z975,(R u100 Z1778 100),Z2758,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3879,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1034,(R u100 Z1850 100),Z2806⟩,⟨⟨(R u65 Z399 65),Z3967,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1214,Z2117,(R u58 Z3066 58)⟩,⟨⟨(R Z602 u5 5),Z4043,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1468,(R u48 Z2341 48),Z3353⟩,⟨⟨(R u65 Z830 65),(R Z4149 u114 114),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1585,(R u113 Z2636 113),Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3905,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1079,(R Z1900 u69 69),Z2836⟩,⟨⟨Z478,Z3985,Z478,Z478⟩,Z1353,(R (R Z2196 u41 41) u59 59),Z3198⟩,⟨⟨(R u6 Z641 6),Z4076,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u90 Z1512 90),(R u48 Z2383 48),Z3434⟩,⟨⟨Z905,Z4165,Z905,Z905⟩,Z1636,Z2680,Z3737⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3927,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1122 7),(R u70 Z1947 70),Z2858⟩,⟨⟨Z519,Z4005,Z519,Z519⟩,Z1392,(R u48 Z2236 48),Z3246⟩,⟨⟨(R u7 Z697 7),Z4096,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1537,Z2425,Z3514⟩,⟨Z942,Z1724,Z2729,Z3789⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3945,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1163,(R u71 Z1994 71),Z2896⟩,⟨⟨Z555,Z4023,Z555,Z555⟩,(R u90 Z1416 90),(R Z2300 u61 61),(R Z3314 u112 112)⟩,⟨⟨(R u48 Z746 48),(R Z4125 u114 114),(R u48 Z746 48),(R u48 Z746 48)⟩,Z1565,(R u121 (R u113 Z2531 113) 121),Z3595⟩,⟨Z985,Z1798,Z2765,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3883,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1045,Z1866,Z2810⟩,⟨⟨(R Z446 u26 26),Z3971,(R Z446 u26 26),(R Z446 u26 26)⟩,(R (R u90 (R Z1317 u89 89) 90) u122 122),Z2158,Z3097⟩,⟨⟨Z613,Z4047,Z613,Z613⟩,(R (R Z1479 u89 89) u125 125),Z2361,Z3376⟩,⟨⟨Z849,Z4153,Z849,Z849⟩,(R Z1609 u64 64),Z2648,Z3689⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3911,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u70 Z1093 70),Z1905,Z2840⟩,⟨⟨Z487,Z3989,Z487,Z487⟩,(R (R Z1370 u89 89) u123 123),(R (R Z2217 u105 105) u123 123),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z656,Z4081,Z656,Z656⟩,Z1517,(R u48 Z2388 48),Z3445⟩,⟨Z913,(R u1 Z1647 1),(R u100 Z2690 100),Z3759⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3931,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1132,Z1952,Z2872⟩,⟨⟨Z526,Z4009,Z526,Z526⟩,(R u90 Z1402 90),Z2253,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z709,Z4100,Z709,Z709⟩,Z1541,(R Z2431 u112 112),Z3543⟩,⟨Z950,Z1760,(R u113 Z2739 113),Z3803⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3951,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1174,(R u71 Z2002 71),Z2906⟩,⟨⟨Z565,Z4028,Z565,Z565⟩,Z1420,Z2311,Z3318⟩,⟨⟨(R u48 Z758 48),Z4129,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1570,(R u58 Z2559 58),Z3613⟩,⟨Z999,(R u100 Z1829 100),Z2782,Z3860⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
