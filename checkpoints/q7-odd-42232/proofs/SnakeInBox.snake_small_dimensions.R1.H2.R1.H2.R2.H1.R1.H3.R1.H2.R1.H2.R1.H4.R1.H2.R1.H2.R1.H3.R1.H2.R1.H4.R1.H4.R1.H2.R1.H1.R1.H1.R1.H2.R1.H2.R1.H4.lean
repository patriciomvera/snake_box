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
private def s2223197 : Store4 := (node (node (node (node (node (lf 548869) (lf 68723839311931) (lf 16712081641) (lf 1105925)) (node (lf 10182981046450943836164) (lf 127007486173379) (lf 9372026984762365821102) (lf 17046757502)) (node (lf 14966841503) (lf 1712209) (lf 141304359002361) (lf 15704342582)) (node (lf 16040468655) (lf 121510733455565) (lf 3211591) (lf 139653681234026))) (node (node (lf 188423) (lf 69823350956063) (lf 130857655943338) (lf 14228168788)) (node (lf 117657945956486) (lf 1044953874766004360) (lf 9445818464107209818288) (lf 14630920282)) (node (lf 1368103) (lf 990910679573102740) (lf 3252619) (lf 116561118134336)) (node (lf 106114751783081) (lf 69825364418639) (lf 3440987) (lf 106114751783081))) (node (node (lf 1286289) (lf 11806208975238511067168) (lf 139104396091597) (lf 17046683653)) (node (lf 7969822190145161560200) (lf 1053962173398221003) (lf 140754200232120) (lf 10201022488)) (node (lf 89464347826477860678582280) (lf 8120901717) (lf 3424531) (lf 136353669906516)) (node (lf 1396149973103861782) (lf 1585318752055590944) (lf 3359083) (lf 1396149973103861782))) (node (node (lf 1433759) (lf 1613893) (lf 69826438291535) (lf 14362001415)) (node (lf 12684861589) (lf 5436465227) (lf 2089087) (lf 117659019165736)) (node (lf 4094009381) (lf 1558297154291458074) (lf 3359031) (lf 138553095848026)) (node (lf 16711688377) (lf 1908841) (lf 3449251) (lf 16711688377)))) (node (node (node (lf 1597575) (lf 139101174472877) (lf 1117024664621465768) (lf 1187973)) (node (lf 14295474325) (lf 14564335815) (lf 62129856913489) (lf 11275477032)) (node (lf 4362346527) (lf 14027448525) (lf 141304358969537) (lf 17046683702)) (node (lf 12819226791) (lf 139103053766813) (lf 3293515) (lf 138555109113976))) (node (node (lf 1237127) (lf 140200686117039) (lf 62129722712109) (lf 14630821978)) (node (lf 48932092846103) (lf 58829979607107) (lf 991317) (lf 15436226662)) (node (lf 30239724199971) (lf 1540282755446259734) (lf 3547567) (lf 126456722931776)) (node (lf 8855234388183685070992) (lf 140202699612367) (lf 3473761) (lf 8855234388183685070992))) (node (node (lf 1679533) (lf 141300197744801) (lf 1080994218401956012) (lf 10200743943)) (node (lf 50031738707987) (lf 14027432139) (lf 2072701) (lf 119856968712216)) (node (lf 8560118009301034107016) (lf 136903762043093) (lf 3424537) (lf 14362116182)) (node (lf 35737953558569) (lf 1892455) (lf 3539307) (lf 35737953558569))) (node (node (lf 139273) (lf 14295867589) (lf 132507192090799) (lf 819207)) (node (lf 1302559) (lf 7449731143) (lf 210015244501054) (lf 128654135607336)) (node (lf 15906250925) (lf 122060556427466) (lf 3506487) (lf 16107044964)) (node (lf 106115288604825) (lf 66528037642343) (lf 3187075) (lf 106115288604825)))) (node (node (node (lf 172037) (lf 1564735) (lf 1630363545496281162) (lf 11275378728)) (node (lf 47830433718291) (lf 15638077637) (lf 13577312605488242360368) (lf 1187898)) (node (lf 106113677893785) (lf 12544200349672429617172) (lf 141303956250817) (lf 14630469690)) (node (lf 1450033) (lf 1135028616763637916) (lf 3359063) (lf 1450033))) (node (node (lf 9740061023700435124228) (lf 139650863194270) (lf 68727060930661) (lf 15436128358)) (node (lf 84628054252200188107210760) (lf 129206375243971) (lf 2039929) (lf 16643981329)) (node (lf 88858040197222780681601030) (lf 118761685827734) (lf 3326217) (lf 138551351017536)) (node (lf 1515685) (lf 1144036915530088654) (lf 3391845) (lf 1515685))) (node (node (lf 647185) (lf 9445602264933595480224) (lf 69826572574827) (lf 442375)) (node (lf 4093878299) (lf 14027432133) (lf 141304224653533) (lf 131951596797976)) (node (lf 58827831861283) (lf 136903762043033) (lf 3359007) (lf 136353804124246)) (node (lf 66524279136297) (lf 1612345848116068390) (lf 3457393) (lf 66524279136297))) (node (node (lf 1187977) (lf 56630687948871) (lf 140203907735727) (lf 15704580202)) (node (lf 10805829783) (lf 16040730831) (lf 141304358887647) (lf 139649252048936)) (node (lf 1433647) (lf 122060489179290) (lf 3350935) (lf 128658296356966)) (node (lf 1116998273120665752) (lf 62129454227497) (lf 3359103) (lf 1116998273120665752)))) (node (node (node (lf 1220741) (lf 69823350956091) (lf 130857723322570) (lf 1089594)) (node (lf 47830836371475) (lf 972891882010476680) (lf 141303419347177) (lf 14228267092)) (node (lf 2886000675) (lf 120960776315076) (lf 3187075) (lf 16107044922)) (node (lf 62125695672361) (lf 8523604059) (lf 3490135) (lf 62125695672361))) (node (node (lf 368657) (lf 35738222010417) (lf 132507057873101) (lf 16643981317)) (node (lf 119307817394325) (lf 129207314800843) (lf 141303956185273) (lf 17046683665)) (node (lf 1384489) (lf 48934106603545) (lf 3326221) (lf 14227898452)) (node (lf 1351829) (lf 1144036915261587614) (lf 3424615) (lf 1351829))) (node (node (lf 1695889) (lf 13356277955) (lf 62129856897071) (lf 12885426183)) (node (lf 12684861595) (lf 15906480325) (lf 140754468831452) (lf 11274731560)) (node (lf 1417261) (lf 16711884953) (lf 3424553) (lf 126458467762266)) (node (lf 66524816023577) (lf 130857454854310) (lf 3252619) (lf 66524816023577))) (node (node (lf 1543675923) (lf 15503777987) (lf 140203773485231) (lf 16644104312)) (node (lf 12819095707) (lf 14966972615) (lf 140754603065566) (lf 14362001462)) (node (lf 4228243495) (lf 8389369947) (lf 3473729) (lf 139653412798566)) (node (lf 1414164371814563866) (lf 16175145191) (lf 3473791) (lf 1414164371814563866))))) (node (node (node (node (lf 286739) (lf 12953559213) (lf 136905372803241) (lf 139269)) (node (lf 10182981046451145187332) (lf 127008023044291) (lf 9372026984762097385646) (lf 10200743953)) (node (lf 8191210140627843104918) (lf 7583965263) (lf 141304359002353) (lf 16107044918)) (node (lf 11745452199) (lf 139103053766869) (lf 3227975) (lf 136355548954736))) (node (node (lf 319495) (lf 69823216705591) (lf 1941613) (lf 14362001413)) (node (lf 117658348609670) (lf 1663051) (lf 9445818464106941382832) (lf 819217)) (node (lf 30239724216359) (lf 1761367) (lf 3416479) (lf 117660629778496)) (node (lf 106114751766697) (lf 122610245099727) (lf 3318163) (lf 106114751766697))) (node (node (lf 1679505) (lf 11806208974138999439392) (lf 139104396091565) (lf 17046741118)) (node (lf 1269787) (lf 1053962173398212802) (lf 136904768684216) (lf 105563317338136)) (node (lf 8560118009301034123428) (lf 5973385241) (lf 3227925) (lf 138552693194836)) (node (lf 1396146674501730326) (lf 1585318751787155488) (lf 3391851) (lf 1396146674501730326))) (node (node (lf 1695903) (lf 13758931139) (lf 69826438291503) (lf 14362402902)) (node (lf 14832345237) (lf 5436465223) (lf 69826438225983) (lf 119858042454056)) (node (lf 11611234469) (lf 12765570287955624935450) (lf 3408183) (lf 139652607492186)) (node (lf 12416524441) (lf 62129454243941) (lf 3473785) (lf 12416524441)))) (node (node (node (lf 13020217476) (lf 139101174472861) (lf 1925227) (lf 10200743941)) (node (lf 954848893111279748) (lf 15638143175) (lf 62129454063665) (lf 442385)) (node (lf 2214830105) (lf 16174948557) (lf 141304224751857) (lf 12885426234)) (node (lf 16040452263) (lf 139103053717709) (lf 3342667) (lf 139654620758136))) (node (node (lf 1368199) (lf 140200686117023) (lf 68726792478821) (lf 819205)) (node (lf 84626873552489231146975240) (lf 12175256455500821782594) (lf 1024101) (lf 15704662122)) (node (lf 56628003266595) (lf 122609976533143) (lf 3383707) (lf 128655746220096)) (node (lf 8855301943827497320592) (lf 140202699612319) (lf 3490145) (lf 8855301943827497320592))) (node (node (lf 918828892453732484) (lf 7121298999747529801888) (lf 1135039063399170220) (lf 10201653272)) (node (lf 10604478619) (lf 13758980293) (lf 8389501021) (lf 10201366552)) (node (lf 1400875) (lf 119311441764505) (lf 3473689) (lf 126458199326806)) (node (lf 35737953558553) (lf 61029808136231) (lf 3375473) (lf 35737953558553))) (node (node (lf 270353) (lf 954875284410613892) (lf 140203907735783) (lf 1106020)) (node (lf 4228112407) (lf 7449862223) (lf 1720444884026638398) (lf 131952670539816)) (node (lf 15906218149) (lf 122060556427418) (lf 3522871) (lf 16643981412)) (node (lf 136902151184553) (lf 62129454243881) (lf 3219847) (lf 136902151184553)))) (node (node (node (lf 303109) (lf 35738356244535) (lf 1630363545496281130) (lf 442373)) (node (lf 30238650343447) (lf 15638143173) (lf 13577312604388730732592) (lf 12885426193)) (node (lf 725166411895472272) (lf 121510599237781) (lf 1157564759124345024) (lf 819258)) (node (lf 62125695688745) (lf 1826911) (lf 3408215) (lf 62125695688745))) (node (node (lf 11342651529) (lf 1144019871287591070) (lf 62129722662989) (lf 15704563818)) (node (lf 84628054252200188107194376) (lf 129207314784459) (lf 8121032793) (lf 16644186232)) (node (lf 127005338443943) (lf 122060220711062) (lf 3178765) (lf 139650862661696)) (node (lf 1515669) (lf 1004422578034032798) (lf 3424613) (lf 1515669))) (node (node (lf 9961593105864873607174) (lf 9445602263833815416992) (lf 62129856929871) (lf 1105974)) (node (lf 4093911069) (lf 14832771277) (lf 141304224653501) (lf 136349643374616)) (node (lf 129204361732267) (lf 16711885013) (lf 3522847) (lf 138552827412566)) (node (lf 66524279136281) (lf 13208364209916567142438) (lf 3482023) (lf 66524279136281))) (node (node (lf 1319057) (lf 12027664488512300269574) (lf 140203773485287) (lf 16107044871)) (node (lf 12819112095) (lf 13893198023) (lf 141304358887615) (lf 475190)) (node (lf 3288719403) (lf 1810525) (lf 3375425) (lf 131956831289446)) (node (lf 34638710399019) (lf 66527500738601) (lf 3383707) (lf 34638710399019)))) (node (node (node (lf 1351813) (lf 35738356211759) (lf 130857723322538) (lf 12885426181)) (node (lf 47832446984211) (lf 1044949476048404616) (lf 141303419347153) (lf 14362001425)) (node (lf 55528357437477) (lf 120960776315028) (lf 3195139) (lf 16643981370)) (node (lf 62126769446957) (lf 8523604055) (lf 3539287) (lf 62126769446957))) (node (node (lf 630801) (lf 11806208975238779568176) (lf 132507057873069) (lf 16644087928)) (node (lf 7969714099905612644488) (lf 129207314768067) (lf 141303956054201) (lf 17046839422)) (node (lf 89464347826477860678582308) (lf 8120901719) (lf 3162383) (lf 126458065109076)) (node (lf 103366442385556) (lf 6241853521) (lf 3457383) (lf 103366442385556))) (node (node (lf 1302663) (lf 13624713411) (lf 69826438324327) (lf 12886007872)) (node (lf 14832345243) (lf 15906611405) (lf 140754468831420) (lf 11274764328)) (node (lf 3288703019) (lf 1794139) (lf 3457321) (lf 128657491050586)) (node (lf 66524279021593) (lf 127558852591782) (lf 3375481) (lf 66524279021593))) (node (node (lf 1812127763) (lf 14430101703) (lf 140203773452495) (lf 16912449543)) (node (lf 14966579355) (lf 16040714439) (lf 140754603065534) (lf 14630469686)) (node (lf 7449468967) (lf 6241869853) (lf 3506497) (lf 131957099724906)) (node (lf 1548349) (lf 16712016103) (lf 3506559) (lf 1548349))))) (node (node (node (node (lf 9518817198302440767492) (lf 12953559197) (lf 16175145129) (lf 1187845)) (node (lf 10537345173) (lf 8486466157489704943750) (lf 9372022478413690945710) (lf 10201735192)) (node (lf 1318945) (lf 7583965261) (lf 141304359002305) (lf 16643981366)) (node (lf 12819226795) (lf 121510733455517) (lf 3342663) (lf 138554572243056))) (node (node (lf 581639) (lf 69823216705583) (lf 62129722712165) (lf 14362386518)) (node (lf 1253401) (lf 58829979623499) (lf 1024121) (lf 1187940)) (node (lf 56628003282983) (lf 1540282755513507910) (lf 3449251) (lf 119859653066816)) (node (lf 132504104607917) (lf 140202699612375) (lf 3375457) (lf 132504104607917))) (node (node (lf 1417373) (lf 106115691421881) (lf 1135039063399416012) (lf 1105937)) (node (lf 50031738724379) (lf 5436448843) (lf 1153058409375531192) (lf 116558433779736)) (node (lf 8560118005452542083208) (lf 8120901657) (lf 3375385) (lf 139652204838996)) (node (lf 1396149973036613654) (lf 7315693605) (lf 3441003) (lf 1396149973036613654))) (node (node (lf 1695919) (lf 14295802051) (lf 140203907735787) (lf 14630469639)) (node (lf 14832607389) (lf 5302214727) (lf 210015244632158) (lf 11275108392)) (node (lf 15906218155) (lf 1558297154224209946) (lf 3424567) (lf 15435874404)) (node (lf 16711622825) (lf 66527500755045) (lf 3506553) (lf 16711622825)))) (node (node (node (lf 1089541) (lf 16980091053) (lf 61030211084363) (lf 10201636888)) (node (lf 1237015) (lf 14564253833) (lf 13577312605488510992464) (lf 1187894)) (node (lf 4362346521) (lf 1080978823360118928) (lf 141304224751809) (lf 14227767354)) (node (lf 16040583343) (lf 139103053717661) (lf 3211601) (lf 139654889193596))) (node (node (lf 1630343) (lf 105565935485086) (lf 59930565189709) (lf 1089636)) (node (lf 84628054252200188107210772) (lf 12175328513094859710530) (lf 1024085) (lf 16107044881)) (node (lf 56628540137507) (lf 122060287959238) (lf 3178761) (lf 131954281152576)) (node (lf 8855301943827497287824) (lf 140202699579599) (lf 3514795) (lf 8855301943827497287824))) (node (node (lf 253969) (lf 9445602264933595545776) (lf 1957999) (lf 11274616839)) (node (lf 14631010459) (lf 14832738507) (lf 8389500989) (lf 126454038577176)) (node (lf 58827831877675) (lf 16711885015) (lf 3490073) (lf 128657222615126)) (node (lf 66524816023607) (lf 1612349146718330950) (lf 3408241) (lf 66524816023607))) (node (node (lf 401425) (lf 1630279) (lf 132507192058063) (lf 15435874311)) (node (lf 86441664369572614550798358) (lf 14027448523) (lf 1720444884026638398) (lf 136350717116456)) (node (lf 15906349229) (lf 999920078253801626) (lf 3391803) (lf 16912449636)) (node (lf 136902151184537) (lf 66527500754985) (lf 3391869) (lf 136902151184537)))) (node (node (node (lf 565253) (lf 35738356244527) (lf 1630363545428901930) (lf 1089590)) (node (lf 47830836387863) (lf 15637979273) (lf 132507192107241) (lf 12886089792)) (node (lf 864779649745649808) (lf 119311307415701) (lf 1157564758855909568) (lf 15435874362)) (node (lf 62126769446959) (lf 6376087639) (lf 3424599) (lf 62126769446959))) (node (node (lf 6198790635083801870468) (lf 139650795946142) (lf 62129722662957) (lf 16107044869)) (node (lf 88520954929301) (lf 120410416439491) (lf 1693419987324829752) (lf 16912449553)) (node (lf 95668787273862) (lf 1777753) (lf 3195149) (lf 117661971955796)) (node (lf 1548453) (lf 1144036915530088606) (lf 3359079) (lf 1548453))) (node (node (lf 1302673) (lf 1597507) (lf 69826572574823) (lf 475143)) (node (lf 10805813403) (lf 15906513101) (lf 141304224522429) (lf 138548666662936)) (node (lf 11678351531) (lf 14564368537) (lf 3227943) (lf 139652339056726)) (node (lf 35737953443865) (lf 1612349146650951718) (lf 3506545) (lf 35737953443865))) (node (node (lf 1450129) (lf 13893165251) (lf 131407411994799) (lf 16107233392)) (node (lf 14966595743) (lf 14966972619) (lf 141304358756543) (lf 12885426230)) (node (lf 3288719399) (lf 6241869909) (lf 3408193) (lf 136354877866086)) (node (lf 1414164371881812010) (lf 66528037642281) (lf 3408255) (lf 1414164371881812010)))) (node (node (node (lf 1613957) (lf 35738356211743) (lf 1071986469458493610) (lf 12885991488)) (node (lf 47832447049751) (lf 1044953874094915720) (lf 141303419347121) (lf 14362484822)) (node (lf 11611218085) (lf 118761551593620) (lf 3219847) (lf 16912449594)) (node (lf 62126769446953) (lf 6376054815) (lf 3359067) (lf 62126769446953))) (node (node (lf 630789) (lf 11806208975238779568160) (lf 139104127639757) (lf 16912449541)) (node (lf 7969822186296669536392) (lf 981897982156300482) (lf 140754200363224) (lf 92369177608216)) (node (lf 89464347790445215167578120) (lf 5973401625) (lf 3211535) (lf 128657088397396)) (node (lf 34638307581975) (lf 1585318752055656528) (lf 3506535) (lf 34638307581975))) (node (node (lf 1433735) (lf 13624729795) (lf 69826438324303) (lf 14227767303)) (node (lf 10805813397) (lf 8707854109071898132676) (lf 140754468700348) (lf 105564391079976)) (node (lf 4094009387) (lf 51133398212635) (lf 3244337) (lf 131956025983066)) (node (lf 12953526441) (lf 1071984270166769830) (lf 3408249) (lf 12953526441))) (node (node (lf 1234000593027235859) (lf 15503843527) (lf 140203773452463) (lf 16912539772)) (node (lf 12819095703) (lf 16040845519) (lf 140754602934462) (lf 819254)) (node (lf 7449600047) (lf 8389369941) (lf 3522881) (lf 136355146301546)) (node (lf 35738222026797) (lf 136904835915945) (lf 3539327) (lf 35738222026797))))) (node (node (node (node (lf 1597573) (lf 16980123837) (lf 16712016041) (lf 1089553)) (node (lf 14295441557) (lf 15637995717) (lf 1974385) (lf 11274616849)) (node (lf 2214846489) (lf 12396716465226540220432) (lf 141304358969585) (lf 16912449590)) (node (lf 16040452267) (lf 139103053766861) (lf 3195211) (lf 139654083887216))) (node (node (lf 1122439) (lf 69823216705567) (lf 68727060930667) (lf 14630469637)) (node (lf 48930482233367) (lf 58829979639883) (lf 991333) (lf 15435874321)) (node (lf 56628540153895) (lf 1540282755513507862) (lf 3482023) (lf 12885721152)) (node (lf 132504104607913) (lf 122610245099679) (lf 3440993) (lf 132504104607913))) (node (node (lf 1679517) (lf 141300197744829) (lf 1135039063399415980) (lf 1187975)) (node (lf 50031738740763) (lf 6241755211) (lf 1153058409375531192) (lf 117657945423896)) (node (lf 8560118009301034123400) (lf 14564384981) (lf 3408153) (lf 119861129461846)) (node (lf 1515577) (lf 13134568226422339960868) (lf 3457387) (lf 1515577))) (node (node (lf 927837191354318982) (lf 117111747289283) (lf 132507192090831) (lf 14630838362)) (node (lf 8117414157133615939732) (lf 7449731147) (lf 210015244632126) (lf 126455112319016)) (node (lf 11879686309) (lf 122610379350219) (lf 3473719) (lf 15704342628)) (node (lf 16711622809) (lf 57731273498665) (lf 3539321) (lf 16711622809)))) (node (node (node (lf 73733) (lf 16980091037) (lf 61030076604459) (lf 11274616837)) (node (lf 30238247673875) (lf 15637995657) (lf 13577312605488510992432) (lf 475153)) (node (lf 106113677910169) (lf 1744981) (lf 141304224686273) (lf 14362001466)) (node (lf 8781505959783715651750) (lf 995415378645057692) (lf 3391829) (lf 8781505959783715651750))) (node (node (lf 9739988966106397196292) (lf 139650863194286) (lf 59930565189677) (lf 15435874309)) (node (lf 84628054252196339615170568) (lf 129206509478091) (lf 827477) (lf 16107315312)) (node (lf 56628540203047) (lf 122060287959190) (lf 3227913) (lf 136352327729216)) (node (lf 1548473) (lf 140202699579551) (lf 3539297) (lf 1548473))) (node (node (lf 385041) (lf 9445602264933595545760) (lf 62129856929895) (lf 11275395112)) (node (lf 1286173) (lf 15906480331) (lf 1711436585126035516) (lf 128653061865496)) (node (lf 58827831894059) (lf 14564384921) (lf 3522841) (lf 131955757547606)) (node (lf 31339772715033) (lf 1612349146718330918) (lf 3441009) (lf 31339772715033))) (node (node (lf 663569) (lf 56630687883331) (lf 132507192058031) (lf 15436144742)) (node (lf 10805829787) (lf 14966989007) (lf 1720444884026638398) (lf 138549740404776)) (node (lf 8707709976289488486564) (lf 120960977551514) (lf 3522875) (lf 17046683748)) (node (lf 136901614182553) (lf 66528037642341) (lf 3416479) (lf 136901614182553)))) (node (node (node (lf 1122437) (lf 35738356244511) (lf 131407546245323) (lf 475141)) (node (lf 47832447000599) (lf 1044953874766020804) (lf 141303419363565) (lf 14227767313)) (node (lf 864779649611399312) (lf 121510330671253) (lf 3162371) (lf 15704342586)) (node (lf 35737416605737) (lf 6376087631) (lf 3473751) (lf 35737416605737))) (node (node (lf 237585) (lf 1581121) (lf 139104396091627) (lf 16107217008)) (node (lf 101715631349909) (lf 129206509461699) (lf 141303956185305) (lf 16912621692)) (node (lf 126455515504774) (lf 5973401685) (lf 3244301) (lf 119860995244116)) (node (lf 1548437) (lf 1144036915530023070) (lf 3408231) (lf 1548437))) (node (node (lf 1433745) (lf 5033746499) (lf 62129856897103) (lf 1105978)) (node (lf 10537361557) (lf 14832738501) (lf 139104127525053) (lf 139648178307096)) (node (lf 15704899755) (lf 136903762026649) (lf 3375401) (lf 14630551642)) (node (lf 66524816023593) (lf 130857454854342) (lf 3539313) (lf 66524816023593))) (node (node (lf 1712273) (lf 14430036163) (lf 140203773485263) (lf 16643981319)) (node (lf 10671579287) (lf 16040714443) (lf 140203773386943) (lf 14227767350)) (node (lf 3154468903) (lf 6241869901) (lf 3440961) (lf 138553901154406)) (node (lf 1414164371881811994) (lf 136905372803303) (lf 3441023) (lf 1414164371881811994)))) (node (node (node (lf 73735) (lf 69823350956087) (lf 129758144315562) (lf 14227767301)) (node (lf 86871620378758) (lf 1044953874766020744) (lf 8892402629997261095088) (lf 14630469649)) (node (lf 94569275629700) (lf 120960574849172) (lf 3227907) (lf 17046683706)) (node (lf 91880723694654925561987088) (lf 69825364451415) (lf 3391835) (lf 91880723694654925561987088))) (node (node (lf 9887797121271134814212) (lf 11806208975238779502624) (lf 139104127639725) (lf 16912523388)) (node (lf 7969822190145161576584) (lf 1053955576194228418) (lf 140754200363192) (lf 10200989720)) (node (lf 89464347826474012186542088) (lf 66526426882073) (lf 3244303) (lf 131955623329876)) (node (lf 1396149973103861798) (lf 1585318752055656480) (lf 3539303) (lf 1396149973103861798))) (node (node (lf 1695879) (lf 111063963566275) (lf 69826438324271) (lf 14228185172)) (node (lf 14832378013) (lf 1695823) (lf 139104060407996) (lf 116559507521576)) (node (lf 4094042157) (lf 1558297154291458122) (lf 3309873) (lf 136354072559706)) (node (lf 12953526425) (lf 130857387475110) (lf 3424633) (lf 12953526425))) (node (node (lf 1220629) (lf 15503909063) (lf 8855513644349823500462) (lf 17046683655)) (node (lf 14966579351) (lf 8781650092566125297862) (lf 140203706269886) (lf 15435874358)) (node (lf 12819243183) (lf 8389369885) (lf 3547567) (lf 138554169589866)) (node (lf 35738222026781) (lf 15638257833) (lf 57349) (lf 35738222026781))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e3e25384a90e71 0x1e463a083370ea1 0x1e441a0833b0e69 0x1e4619d87488683) (w 0x1e4e1f283ef0ee5 0x1e4c3b283e90ed1 0x1dd41f187828f27 0x1b623cac7930ed6)) (q (w 0x1e6637a879783ae 0xc723cdc4a70df9 0x96c20c479d810e 0x1e8629e80528f3f) (w 0x14c28d85eb0a79 0x4b409787a3800a 0x1e9e13f832c8f4b 0xda23d4c22309cd))) (q (q (w 0x1eb615c87ab8752 0x1ebe21f843d0095 0x176c3d8c5f30ac1 0x145c2f485328f67) (w 0x123dac005007e 0x113c1e745178a2e 0xfc28e85348f6f 0x13f229ac53d0a3b)) (q (w 0xe1c025453d8a02 0x1eee09381be8f73 0x16ea3dec0970381 0x1f062b387bf8ba6) (w 0x1f0e04e809b0f49 0x155a3e2c2cf09b1 0x4ec3e3c5b50be6 0x1f2e0c680668f93)))) (q (q (q (w 0x104a2e0c5f30b81 0xbec03347cd884a 0xbec3e547cf88fa 0x1f461a4832e8f97) (w 0x2a3e2c2cd0f89 0x1f4e043831d04ca 0x16d23eac2d70095 0xd3419847d78be6)) (q (w 0x81c26d47d984fe 0x94a3eec5050fb7 0xd1c19847df840e 0x1f8e253862a8fc3) (w 0x1f960f08511097d 0x16543f3c5e10bed 0xc9417583cc8fd3 0xf9c31542eb84e2))) (q (q (w 0x1fb613f87e08fd7 0x176c25a47ef8c3e 0x78425f47f18a56 0x15562ec85548fe7) (w 0x176c3fac5f30be1 0x1fde22a84b509ce 0x13023fcc1e50985 0x82402547fb8a1a)) (q (w 0x1ffe22683d88ffb 0x13a2400c393065d 0xd3425e48038732 0x201e28487f2900b) (w 0x130a404c3490981 0x12b430f480b8692 0x187c257862a901b 0x17b62f785ec901f))))) (q (q (q (q (w 0x13ea408c38b09b1 0x7ac25f481388d6 0x149c2ad481587fa 0x20662938578902f) (w 0x13a240dc13f0c1d 0x18e240ec52b0be2 0x87c0df47e38fc6 0x14041a28638903f)) (q (w 0x208e20387f89043 0x49c30748258c1e 0x2072413c62f080e 0x15da40ec5730726) (w 0x177a414c5df0bc2 0x1f64413482b8a4a 0xcd4413c4bd0fb3 0x20be2f98572905b))) (q (q (w 0x15940df48318ac2 0x13a4419c5f70a4a 0xd0c30f87d10726 0x1fbe1a187ee906b) (w 0x90241bc4010979 0x4fc0ce855b1032 0x101c31a860f027f 0x3c25e83e10802)) (q (w 0xd1431c83350026 0xf543eb85a49033 0x189c22b83790782 0x9fc1c983a50c5e) (w 0x187c3f087d104da 0x18f431a83430606 0xd1431c88210a0e 0x1f9e3f384e68faf)))) (q (q (q (w 0x130a2a6c5ad0a99 0x49c30787d903d6 0x1f663f0827f0c5e 0x16c2410c4430095) (w 0x78426045b18bde 0x20ee3f183351073 0x206a413c34d104d 0x4c00783e1080e)) (q (w 0x20f61fb84bc9037 0x19a41fc5250b4d 0x1fd42d248418312 0x211613f83d69087) (w 0xeb4423c47b09f1 0x212e1cd84e89093 0x213622a83e3079d 0x12fa427c4550799))) (q (q (w 0x11044104851880e 0x215619a882290a7 0x215430781271069 0x20d43f7862e906b) (w 0x1fac093813e906b 0x18d44128013001e 0x19043f785070c5e 0xf4209fc335106a)) (q (w 0x1fac0ce813d0f8e 0x209409ec013001e 0x14fc290858304e6 0x141c029862f0c6a) (w 0x86c32087d70fde 0x17fc09f81bd043e 0xcd404686030002 0x24c31180a9014e)))))) (q (q (q (q (q (w 0x23441688188003 0x183a053c0a9014e 0x9b425e813d080e 0x11c430f86350fc2) (w 0xebc1d680670686 0x1fbc27e84fb0c5e 0x8440de821f0c82 0x18143008001014e)) (q (w 0x63118335011a 0x14ac2f8880109d1 0x4f62f08558814f 0x184a09fc46109c9) (w 0x1f640df40018002 0x130c0f5860e837b 0x1f641e9881b07d6 0x14942ab85b90c26))) (q (q (w 0x13942f885f70a56 0x9b41c9821b88aa 0x1fbc3f087d10c5e 0xd0c32086350c3e) (w 0x20ec19a85090a22 0x430d808d0152 0x1372000c7e30c46 0xcf400040a9840e)) (q (w 0xf4e08680b28003 0x43405980a70a89 0x40468011001e 0x67441240a78c46) (w 0x152429285770482 0x141c31a810d0166 0x4400780a70c82 0x29e311834d0002)))) (q (q (q (w 0x14942b281bd0c25 0x1f441c984e90bee 0x18f4320834d101a 0x29c30d850d0a12) (w 0x184a053c623011a 0x189a053c0a7043e 0xe4c1d283bf06f2 0x187c1be8310837b)) (q (w 0x163c2d381bd0fa2 0x151c2a485230a4a 0x140431e810d0166 0x4400780a70c82) (w 0x188c000808d002a 0x9fc10d862e814f 0x1f44198826d0726 0x144431a85090c82))) (q (q (w 0x186c286863d101a 0xd34311808d014e 0x209c30940a78c46 0x2ce25e855b1036) (w 0x2cc293854b07a5 0x188c0538011001e 0x186a000c08d0002 0xd3405380011072)) (q (w 0x73c30940018c46 0x71c26184070c1e 0x71c26040a7869a 0x188c05380008167) (w 0x404b86128003 0x17cc2c840018fc6 0x180400687d2814f 0x6f640780010c16))))) (q (q (q (q (w 0x182c0de8357101d 0x79c26041bd8002 0xc462f085948437 0x13a21e9c7e90649) (w 0x14861cd8461843e 0x12fa0dec1bd0c71 0x88c425452383ce 0x152618b82a08a8f)) (q (w 0x152e06f82db1041 0x1ee22acc34b0661 0x136c104855b8712 0x82c26e420989b2) (w 0x11042ad804b0b07 0x128a2c7c2090886 0xb5c13545ff88de 0x13f411587ca8c07))) (q (q (w 0x1f1415e460589f2 0x121c13f87948c47 0x18d610587fc8c4f 0x137426d838d10a5) (w 0x18d422088108f73 0x9aa3e3c50f0f72 0x13aa3e9c25b0596 0xa943da44eb8432)) (q (w 0xd7c06280c90552 0x1f5e0a6815106c2 0xfa28bc5190a2d 0xffc1eb45198a66) (w 0x42410e82408a67 0x1f8e04b81c28fb3 0x146a29ac53500a5 0x1f9c2b2451b8bd6)))) (q (q (q (w 0x1fae10f87e7837e 0x15123f7c50109b1 0x12fa3fec5610be6 0x1a62406c3f70a16) (w 0x1ecc0e0480f895e 0x204610981c08f67 0x129c3594819812e 0x208622d83ce9037)) (q (w 0x1392412c4ab0d6d 0x116c1e648278736 0x14a6294857c905b 0x13622bec5fd047a) (w 0x86440148358a06 0x215e0f284be9077 0x139242cc38306d1 0xe541de485b88a2))) (q (q (w 0x217e0ce848e90bb 0x7940f086890d2a 0x15c02a822c90c3 0xc9a122c4c1048a) (w 0x12bc3524863812e 0x29c2ed48658d32 0x21a608683be90cf 0x164429585a5077d)) (q (w 0x21ae04b810d064e 0x177a436c19d0281 0x129c35245df907e 0x16642d68568907f) (w 0x13be11184ee90df 0x17dc438c5e10b71 0x15962f0856490e7 0x20cc23048758bee))))))) (q (q (q (q (q (q (w 0x49c1e74833843e 0xf84203868910ef 0x21ee1a684c290f3 0x9fc1fd834d053d) (w 0x21fe03b807110fb 0x16e429285f709c9 0x220622a84e48a4b 0x1d428583f70945)) (q (w 0xd4410d44a380ee 0x149c2b381be9107 0xd2441b45278b76 0xe941c8850310ca) (w 0x1a122ddc0410086 0x16ec40d4885821a 0x113427d45bb8d4a 0x6fc1e78211110f))) (q (q (w 0x123a2b0c5610b6a 0x9041e28211110e 0x155c2b985cb0276 0x67409385610a56) (w 0x155e43f86a88a57 0x1a3434a810d0a56 0x86c41c86890d0a 0x71c1f086a503ca)) (q (w 0x14041a484c1097a 0xe44432883f0d66 0x1abc0208043074a 0x113c1e643918b76) (w 0x1541c183b68a57 0x1a921dbc86500b2 0xedc2b0c6b70956 0x21c06043918722)))) (q (q (q (w 0x16ee2f985ca876f 0x221e246887f8be2 0x16402a83830765 0x16921c8c39110ca) (w 0xe442b04889814e 0x79c1ab83b68723 0x16aa1dbc07300e2 0x177c25a45ab8b5a)) (q (w 0xefa2efc10d077e 0xd4c359488b9086 0x1fc42f8483f907e 0x10c41f838e8fe3) (w 0x14fc02940438082 0x7043e181be8a7f 0x1cc0f087de907f 0x21bc0e047df80ea))) (q (q (w 0x25c0e58863043e 0x223e10c84e6911b 0x1a32448c5d30ba1 0x219c25a4893843e) (w 0x22561fd84c290cf 0x14944274897838e 0x225c35483e308aa 0x1a1244bc6a504da)) (q (w 0x101c060868903aa 0x1c414c829f062e 0x225c0e3807700e6 0x1a5428586af0086) (w 0x140435d83990a1a 0x1a3244bc5610d42 0x30444248998a42 0x1a240ce82410972))))) (q (q (q (q (w 0xa6414f8317080e 0x221603b807300e2 0x2fc05d84b90a91 0xc94046833d0d0a) (w 0x224c442826d0652 0x17842f985950ae6 0x1c444c85f70be2 0x1abc021807700e6)) (q (w 0xe6428686950a16 0x158435085010d76 0x21cc2744549912e 0x155c2cac3e3109e) (w 0x1a74449832d04da 0x1abc34a83990a92 0x1404285850d0d76 0x1a9402186a10722))) (q (q (w 0xfec25e45498ac2 0x1a24203829e8aaf 0x174c2e8848f033a 0x1654274826d0bf2) (w 0x155c35483e308aa 0x108c449807700e2 0x1a841cc86a509b6 0x1a140f7868880e3)) (q (w 0x8f411d810d033a 0x17cc2b984c1038e 0x1a3410f84610be2 0x1a841cc807103f6) (w 0x1c43ef869480e3 0x1c441b86ae80e3 0x1c62b085490086 0x15e22cac7d70825)))) (q (q (q (w 0x21e434645f19122 0x173c43045b98b72 0xf8426085b90bc2 0x16e635486af097a) (w 0x108c122c24509b5 0x12f41fd844d0b72 0x9122dcc4f909fa 0x12f427c85b9092a)) (q (w 0x152403886bb09fa 0x10e2b080430722 0x116c25084370d55 0x1c603b8075089a) (w 0x13e2122c7bf0b2d 0x206a24ac50308d6 0x1a9440786a50086 0x15402080ca8087))) (q (q (w 0x12862bf856a8083 0x1e9a2a4c5650381 0x144441c456b868e 0x1aae28484c08b73) (w 0x10c2b0838310c9 0x16b42fd84e48087 0x17842d945618b32 0x1e9e23984f88b67)) (q (w 0x13e2430c19d0925 0x14343ef48658a02 0x6400e831e8fbf 0x64070885290f3) (w 0x224e1a9875e910b 0x14ea44bc25b057d 0x3f4199453b8bd2 0x226633c80668bd3)))))) (q (q (q (q (q (w 0xc6a44dc2d309b1 0xd3441b489d8692 0x21060158840906f 0x149e09385270799) (w 0x141c41b489f8392 0x228e20188569143 0x724452c213037d 0x22a6103822c914f)) (q (w 0x12a455c5070979 0x1642456c38d0716 0x434431823d105e 0x18411745918396) (w 0x1f14025422f8462 0xdac1b4816d01b2 0x20be1c184dd0463 0x22be02380450891))) (q (q (w 0x139c458c2190de9 0xfc442f48b38f52 0x11140248446916b 0x111e2538738888b) (w 0x21ea45bc4070985 0x16ec2da487b880e 0x16ee1f187388b6b 0x44a223c4470e81)) (q (w 0x13fa06ac0ef01aa 0x9dc19640ef874a 0x22ee22d84e49173 0x1316203834d0989) (w 0x218a096c12d079d 0x25c36248bd8fd2 0xcc1ac80be917f 0x230e43f848e9183)))) (q (q (q (w 0x2316180826d053d 0x131a463c4250e79 0x12464c40706b2 0x12ac39c451b8a36) (w 0x16a2466c7431197 0x1cda2d4c5d10ba6 0xe7c19245d186f2 0x5f40bd81be919f)) (q (w 0x14e29d805282f7 0x10ee21c843b0095 0x14ee26d854b09b9 0x1cea2a5c5ef0b85) (w 0xcc06045bb8b76 0x171e2e985c68b87 0x139a15cc2b905fd 0xcc05f42ff90fe))) (q (q (w 0x234619f88628ba7 0x225a3e9c01d0fa5 0x1cc06a48978596 0x6e00d811e81ab) (w 0x4da08fc01d04d5 0x1cc08a41378056 0x6ae03a81aa822b 0x4d2051c0290145)) (q (w 0xa405041358056 0x27e014809e8143 0x44a135c02d0f95 0x1cc08b411380e6) (w 0xd60138034822f 0x6a20d6c0750359 0x64045407580ea 0x1de03b830c8117))))) (q (q (q (q (w 0x180a0d4c02d0509 0x3c0184285803a 0xc1e03783068063 0xba041c0110105) (w 0x94139402f801e 0x4c6011813084e7 0x2020cfc06d033d 0xb43e740818022)) (q (w 0x180e0f788c0861b 0x163a3e5c1ef1191 0xb4302458f8a1e 0x1ce039853a8c0b) (w 0x1f0a29dc0230f49 0x147c00247a58042 0x147e29b803e800b 0x1f201fc539007d))) (q (q (w 0x1544076407d8a82 0x3b62a980ec8a6f 0x153a29cc5ad0b31 0x15fc2b745418afe) (w 0x3b62bf80ec8a9f 0x14da2a8c5f30b39 0x17bc2b645378be6 0x15b62f7859e8aa7)) (q (w 0x161a03ec5e100f9 0x1764297456f8bd6 0x150e2ec85428a5f 0x1622002c5d90009) (w 0x15c4298457f8b46 0xfe2b8803e8a63 0x2a014c0290015 0x1804005405f80be)))) (q (q (q (w 0x9e013800a8ae3 0x2a015c02b0015 0x16c005402d805a 0x17602e800a80b7) (w 0x2a2c3c6450015 0x199c00545898c8e 0x167632b800a8b33 0x2a2cfc64f0015)) (q (w 0x19bc00545a38cd6 0x1766325800a8b5b 0x2a2f0c6710015 0x19e400545eb8d02) (w 0x17ce33e800a8bdf 0x2a300c6530015 0x197c00546458cb6 0x192e331800a8c8f))) (q (q (w 0x19a005c6750015 0x7c01840098012 0xbe00f802e8063 0xba018c0690061) (w 0x5c01a402f80d2 0x360068570806b 0x161a00bc017004d 0x18242c440278c0e)) (q (w 0x15c6314859880cf 0x167a2c3c6190b39 0x18b42d145898c22 0x167631885ac8b33) (w 0x17822cfc60d0bb1 0x190c2f545a38c66 0x176631d85ee8b5b 0x18022f0c63f0be5)))))))) (q (q (q (q (q (q (q (w 0x187432245eb8c2a 0x17ce31086468bdf 0x2a300c6250c95 0xf8c427400b8c6e) (w 0x18261f487f68c0f 0x16a61e085a90925 0x49c0df88310475 0x1082306c2130392)) (q (w 0x97a308c41902ca 0x72411d46158576 0xd4c44a46198426 0xe14308804a8c4b) (w 0xf8c373462986ce 0x1064308844a8c63 0xb401583de8c67 0x18fe02380ca8c6f))) (q (q (w 0x190e3a8833d0da5 0x18ce12d82670c65 0x1b1a322c33b0c01 0x18a2323c33b068a) (w 0x1d5a1c8c3910702 0xd14365462986f2 0x109c21887668c97 0x7540e486be884f)) (q (w 0x1b640e586bc8863 0x6c0dd464f8862 0xfc41fa876a8ca7 0x190e32386428caf) (w 0x70a323c2650531 0x16c1dc465b90de 0x18c1d8465f80be 0x1841dc43b1876a)))) (q (q (q (w 0x198e11184e8876b 0x109c3bd842b0ed1 0x1c2c23086f2884f 0x19ae07d80ca8ccf) (w 0x1c02337c44f0821 0x19c6331870310b6 0x19d63c0842b0edd 0x19e627486631161)) (q (w 0x19f610c82230de9 0xf02333c6790ccd 0xa41984681821a 0x17c1d947c3805a) (w 0x18440aa47cf80b6 0x19417a87f78842 0x10ee21d8418909f 0x1bf2458c0f50225))) (q (q (w 0x1af2460c7010856 0x1afa464c1d303a2 0x76e46486d903b6 0x232618283030a69) (w 0x234e36e83f10e59 0xbbe17782f9053d 0x1d8e3aa83950ec5 0x1d8c1cc839b0e8d)) (q (w 0x137410587ae8ec7 0x17042ca48d589b2 0x7b426045518aa2 0x17060ce860c8b2b) (w 0x183635080090ae1 0x1a863a483950ead 0x1ebc46bc63509b5 0x236646a838d0716))))) (q (q (q (q (w 0x236e037806b0785 0x1ed22cac3570b29 0x23643be47b58192 0x14d231dc63b0d66) (w 0x70246ec227044a 0x14a42fe48df8446 0x238e072838e91c3 0x14d2472c1271041)) (q (w 0x12f2473c6a70cda 0xe343d748e98692 0x1a5439584db09ba 0x2343e8461d8c3a) (w 0xd4426048eb8726 0x23be2a785fc91db 0xc6a478c4510f51 0xdba479c38306a6))) (q (q (w 0x12c335c7c50cd6 0x21e441788f301c2 0xe0c26e84d902da 0x21e617a8896905f) (w 0x136247ac7af09b5 0x18d2118c4dd0462 0x1232105c20b0cd6 0xaa335c433060a)) (q (w 0x3d412848f78012 0x23ee04b86bc91f3 0x123c24681931191 0x23f61ac85568327) (w 0x160a476c1ed11d9 0x86439348ff8712 0x1cac228872c9203 0x1da422887669207)))) (q (q (q (w 0x241e22a8728920b 0x1c22484c34d0aad 0x822485c7330426 0x2002486c8ff0f5e) (w 0x17d40e084e9011a 0xe6c19348018ac6 0x24461fc8844921f 0xe0c26e820b0461)) (q (w 0xe841e9813e8417 0x3c00080ae827f 0x1e419340018022 0x1e606f80c08023) (w 0x8f2057c37d0ba1 0xe86100837d821a 0x8943d045d18432 0x154c2ba4225844e))) (q (q (w 0xdba489c1f7044f 0xfbc372491581f6 0xd841638364922f 0xdec06283609233) (w 0x245648a83689237 0x225248ec21909d1 0xfec422489586b2 0x232603788c8923f)) (q (w 0xc62490c3830635 0x14a42d74923868e 0x14be297851e924b 0x123a493c21906f9) (w 0x4341204929886a 0x7542e8492b83aa 0x24b61fb84c28ba3 0x24be037806d0921)))))) (q (q (q (q (q (w 0x139442d84550ee1 0x24ce00480289263 0x5e60e081790385 0x123a49ac0f7013d) (w 0x21fc45a49378b6a 0x87402944eb89d6 0x170210ec1c102f2 0x9640d445c18402)) (q (w 0x83410787d48353 0x12a3eac4db09b2 0xf4249cc20d041e 0xe6c3334245848a) (w 0x1884257862c9277 0x24f607a81148c43 0x13f249fc2f506dd 0xd4c31049418a12))) (q (q (w 0x2f407881149287 0xc7431049458182 0x6600e80191286 0x130200ec19d0c31) (w 0x11bc09a462183de 0x18b2237c3d707b6 0x1c00c85d9094e 0x6625385d8800f)) (q (w 0x123a316c4a90bb1 0x8ea0bdc19502f6 0x1812069c24101a6 0x12ac2f046058a0a) (w 0x27604e83269287 0xc7a4a3c4a10385 0x100426349498706 0xff4261494b8a22)))) (q (q (q (w 0x3c607880a2929b 0x20f24a7c34b0639 0x15542ae49518a16 0x15762f685748aab) (w 0x254e23b83a909fd 0xc9a4aac50d097d 0xe7c2744957872a 0x256e1cf832692b3)) (q (w 0x4ea4aec8911169 0x3b208dc1970236 0x13ea076c0c7042e 0x25c056413b88e6) (w 0x65e1cd83bc815b 0x191619a87c30c89 0x93a4afc4a70b31 0x143426e80df046a))) (q (q (w 0x1744af85d903c2 0x2586003820f00b6 0x12fc07184070ca5 0x17ca4b1c20f09ba) (w 0x12dc18d8965895e 0x166400b8653028e 0x25924b3c0070056 0x258c26889670112)) (q (w 0x19c3d7820f0b32 0x10fc02e82370356 0x22324b1c007086e 0x17cc446c39b066e) (w 0x12ec3e1831b0c02 0x13aa25dc00709a2 0x188c1cc87f7089a 0x12ec26e855b0ae2))))) (q (q (q (q (w 0x79c0f2859f0b12 0x17c4b185870366 0x17ac107859900ba 0x1ebc4b085ef0b5a) (w 0x10dc005843f00ce 0xa6225dc0070846 0xe344b2462380ee 0x166425d850109ba)) (q (w 0x1c03387af041e 0x115431b859c8977 0x257c2ec47f7889a 0x17ca25dc4bb12bf) (w 0x1cc12949618952 0x1ce003850f040e 0x214c32980e309b9 0x69c0d284db000e))) (q (q (w 0x19c287820700e6 0x696456896080e7 0x1cc4b0c1e112bd 0x258e06f811280e7) (w 0x259e10380df09b9 0x7842ec81a50151 0x19c022896704a6 0x17ca0d2c007040e)) (q (w 0x2e404388390c5a 0x11240b581bb0226 0x1cc02d84db05b6 0x94c03381a511ea) (w 0x1374003820712c2 0xb6c22440b9840e 0x2a426d84bb02d2 0x1ce05c8073040e)))) (q (q (q (w 0x1ce039850d12bd 0x1fda05cc3db0b39 0xc4c14c41a5800e 0x18b6071838f062e) (w 0x17aa322c0070c89 0x178403985ef039a 0x623fbc4b5094a 0x22b410687b90a16)) (q (w 0x25862cc800700ce 0x16724b4c21f0bd5 0x514237859907ca 0x1fdc1f081b5035e) (w 0xe6427485f71056 0xac01680170ae2 0x17bc2d689690c8a 0x6be00380670f8e))) (q (q (w 0xdac0dac0d90195 0x43440e823c88df 0xee42ac859f03b2 0x17644b481af08de) (w 0x20d428581fb0b5a 0x17bc4b084d909be 0xb402f80670f8e 0x6be003805b0052)) (q (w 0x2e22acc3490f85 0xac01683e107d2 0x6dc18d40b9800e 0xfa626f895f06a6) (w 0x2076003850d11ad 0x25a426d85010b59 0x14a4121892b03f6 0xcf40ea83bf0b5e))))))) (q (q (q (q (q (q (w 0x67405d859f021a 0xd4c14f84070b12 0xb400b83950c5a 0x15c41b9800b0052) (w 0x17c0d780770706 0xe2c40e81150bde 0xfa41c6805b00ce 0x1c2ac45af800e)) (q (w 0x15642d786008ab3 0x2ee1aa80ba8b5f 0x2ec2cf88630bd5 0xe541df81050c5a) (w 0xdcc014802d002e 0xe2c03b83830ae2 0x16ac2ed80a700be 0xfa432287f70bca))) (q (q (w 0x17640d7800b0172 0x180205cc0070b5e 0xa401680b90fc2 0x25742f740b9800e) (w 0x16b449880730bf2 0x11fc2c4844f10ca 0x12f42ab84070b3a 0x108c02e805f06a6)) (q (w 0xe3447a85a30b32 0x1f3c2b88601072a 0xe0c014802d0fc2 0x19c26b87b90016) (w 0x6400380b909a2 0x6dc18f40bb8b32 0x6be0b6844904d2 0x1da1f4c39f09c9)))) (q (q (q (w 0x1c05c805f0936 0x2ec044831a8937 0xe6c275858689af 0x17bc2d68589034a) (w 0x18042868501080e 0xa7c00c80070f86 0x2c0d784dd0936 0xb6426b88530f5e)) (q (w 0xb400b80670632 0x166405d80b90846 0xd4c00c4067800e 0x1eba00cc59900ce) (w 0x1c0254067800e 0x2e6003855a8097 0x18d205dc0070b1d 0x1c3e341a5800e))) (q (q (w 0x126e0038852835f 0x22b226bc0070f71 0x1c31b44eb800e 0xb6003802c8ab7) (w 0xaa2b8c0070f85 0x1c02f402b800e 0xa6003802880bf 0xe4202dc00700b5)) (q (w 0x1c21d4391800e 0x163e003865e8877 0x235202ec00700b9 0x1c10545af800e) (w 0x176600388f68417 0x2432104c0070411 0x1c118462d800e 0x18d600388d88463))))) (q (q (q (q (w 0x24ca31bc00711e9 0x1c49c4645800e 0x1e00387d48cbf 0x1d2a0cdc19b0a69) (w 0x25c36647af8f76 0x1ebc0df81c1024e 0x13ae02184ea8f73 0x167e34280090b3d)) (q (w 0xf1a3e1c93f06d5 0x1c1a009c0150026 0x56398871d114a 0x1fb43e3c0ff013d) (w 0x242f547cf8ad6 0x8a427d47d58d1a 0x207628287f788fa 0x20d61d7822b09f9))) (q (q (w 0x214e033820f09b9 0x39616d80e50095 0xd2456c3490631 0x1fe246ac1e503ce) (w 0x89c0fa43fd87fa 0x1c5a113c2130c32 0x1866379871f11ca 0xc6a46bc4250821)) (q (w 0x43444548d9810e 0x23d62c683069117 0x1ef247bc2bb06d1 0x1041b5490d843e) (w 0x66e0ca819a8083 0x203c498c3531045 0x10dc26c49339036 0x24fe1cc84609273)))) (q (q (q (w 0xbfe22882ff1169 0x183423083930081 0x15402b8059127e 0x1c2020c68d0086) (w 0x16622a86af0a16 0x1c625783b70d31 0x1abc0ce892b0d0a 0x1acc02c86a90946)) (q (w 0x1042fe8529094e 0x24cc344821f089a 0x1aba020c8250d1a 0x1a740ce834912a2) (w 0x159429487bd0482 0x1a142fb85fd021a 0x12bc03884e70d32 0x24cc34481c9043e))) (q (q (w 0x16641280410d1a 0xf3c2df84a1103d 0xede0e483e7024e 0x206a251c4350a31) (w 0x1041db86a900b2 0x10634689330d12 0x139202cc337121d 0x1c440d46998732)) (q (w 0x1aa643984ec80e3 0x1a5425587df0d6d 0x2a2020c81b0082 0x72c34646b78a0a) (w 0x13123efc2070d2a 0x1a7434484c583ca 0x159444887bd116a 0x8f422685770af2)))))) (q (q (q (q (q (w 0x1a34454821309f6 0x108c02b80550d22 0x136426e87df03f6 0x10435d80430a02) (w 0x1acc35b8695021a 0x10435d8043094e 0x100440d4043904a 0x1aec455881a80ab)) (q (w 0x206a020c0550082 0x1abc407804106a6 0x1c434240418086 0x21c2e140418082) (w 0x16fa021c1e306aa 0x4843ff4055928e 0x1c6100801c80af 0x6fa342c39b10b5))) (q (q (w 0x10435246898446 0x156a346c8410083 0x17ba2adc0410012 0x16722f7c0410012) (w 0x552348c0410012 0x11cc1ef46958306 0x1a9622d84e68d3b 0x177a357c2fd109d)) (q (w 0x18bc47345df83b2 0x164619e85908d67 0x1aee02080d70095 0x24322efc3450bbd) (w 0x8dc49d47df8396 0x176602085d88fff 0xcc0a3480f8316 0x52601981489037)))) (q (q (q (w 0x1782412c0fd04d5 0x11fa420c0410012 0x11e427d484f831a 0xeb423b84f89153) (w 0x45406e80bc91cf 0xbb4164807681bb 0xf9c1f186ea822b 0x10432242c9879a)) (q (w 0x72c10983a085db 0x13f441284f88c8b 0xcdc42e48258082 0x243616682be90bb) (w 0x2322487c45b076d 0x88c0e249338212 0x24ee13d832c838b 0x251e08080f906d5))) (q (q (w 0xaf207bc0f70195 0x18b215ec2f304ba 0x1362316c0410a1a 0x18da429c04110a6) (w 0x1041c383890cbe 0x104004858692a3 0x10640c381548b0f 0x87c2764155883e)) (q (w 0x1154354884c92bb 0x13b443983ce8d53 0x124c219851c92bf 0xba422c88c90f42) (w 0x22443df83d1079e 0x34c0df81fd0ace 0x1d0a11dc7d90476 0x8ec38e4961895e))))) (q (q (q (q (w 0x1ad433d863d024e 0x4d211dc19d07e2 0x62e1ed83d70316 0x16224b4c0db01ed) (w 0x106a4b5c0410012 0xd24b6c04100ce 0xfec14d829706b2 0x5ac0dd429b8082)) (q (w 0x1f040e0496f82da 0x87c0e049718a56 0x1e1c10f872c92e7 0x2266020889892eb) (w 0x1041c283810095 0x2401683dc92ef 0x19a2ecc0410bb2 0x10402540678082))) (q (q (w 0x9ae020826a8097 0xc3201ac0410069 0x10405c430d8082 0x2ee02080ba8173) (w 0x6ba0d2c0410349 0x10424d41af8082 0x135e02084d68937 0x22442c0411109)) (q (w 0x10421d40098082 0x16be02085ae8877 0x822105c0410415 0x10441742098082) (w 0x8c60208230905f 0x18da31ac0410c69 0x10432f46378082 0x1e02080068cbf)))) (q (q (q (w 0x2352302c0410c09 0x10407248d58082 0xf941f986e68083 0x1b941f6876481cb) (w 0xa9429a40e581ca 0x25ee255874892f3 0x110432f497d8ea6 0x260626e84d912ff)) (q (w 0x18d24c1c19d1255 0x149441049858a1a 0xfec4aa452588b6 0x13641c5865e9043) (w 0x1004455495589b6 0x25fc4aa498786a6 0xe542c8497f89ae 0x1cbc38d87050426))) (q (q (w 0x16463a886d30ebe 0x26260ec81d30de9 0x262436181cd0d7d 0x262e1a4832c9313) (w 0x12a4c6c3590435 0x227445680e105b2 0x814101804a913b 0x81641484b48407)) (q (w 0x51c0a281670355 0xfd41028982828b 0x14b40184167868a 0x8160ff88c88357) (w 0x16b21a2c0090c01 0x12bc3a243f58012 0x20a62d583c28c03 0xb24c7c4a70edd))))))))) (q (q (q (q (q (q (q (q (w 0xd1c49d49918506 0x264e25587649277 0xbb24cac50312fd 0x15ac3f683af075a) (w 0x1ed606287b4932f 0x253a499c9330481 0x4740dd494f810e 0xb5c275865f1333)) (q (w 0xd2c4a780870636 0x26761a588d89337 0x267e1ca833b0649 0x1f0e3e1889706dd) (w 0x2686106844309b5 0x16624d1c4a70ed9 0x269e42089a58956 0x1dac4d4c4ab0f11))) (q (q (w 0x26b64d187889357 0x26be39a83430d8d 0x26bc19b833d0d89 0x12ac2568738935f) (w 0x26c44b0876c9363 0x26b64d889ac92c3 0x1dea4d8c39b0ea1 0x26ce3c387730a4a)) (q (w 0x1a144dac8e11305 0x1d2c37387710d9a 0x1d3a4dbc7790e52 0x1d2a4dcc7870736) (w 0xe6c3a449bb8736 0x1d4a4dfc4ab137b 0x257a4e0c78d0736 0x12ac3b449c3824e)))) (q (q (q (w 0x271e255876e938b 0x1d924e4c98f0f15 0x268a4e5c76708b6 0x26ae4d589a3894a) (w 0xcb24e6c9c70f19 0xc6a4e7c293050e 0x35c06549d18526 0x40407c836c93a7)) (q (w 0x275e4c186be93ab 0x106e0c681850835 0x139c4dc84551375 0x11441db49d989d2) (w 0x1ce439f873b0dbe 0x276e39e86f70e42 0x1a944eec87311c9 0x1b943b287670dfa))) (q (q (w 0x1dfc212878493bf 0x17424f0c4270eda 0x144c26049e391c2 0x279e0ce872693cb) (w 0x1daa4f4c4f509b1 0x111e22384af0952 0x258403081b509bd 0x47a4f5c7d306de)) (q (w 0xdb231fc0090c7e 0x27543d5863f13d2 0x143426c436d8fa6 0x25841b68233088e) (w 0xdb63e989d513d6 0x27423d5c1270f6d 0x1f0c07c89e993a6 0x244d3436d86da))))) (q (q (q (q (w 0x1dfc22d877693d7 0x278e4f1891c93db 0x27be1d180090ae1 0x182a4f8c0650459) (w 0x7dc38d40018002 0x1be43d786e093e7 0x1c5430c86da8f5f 0x27d643986a48c33)) (q (w 0x2c2c4859d0f56 0x16262f585ad0b46 0xdba2cec18d0831 0xda22d1c7d30c7e) (w 0x27542ce85a30d5e 0x1e7c02e45a38fa6 0xdaa2d6c36d031a 0x1eb44f5463f93d2))) (q (q (w 0x1eb62d6836d128e 0xa4c13289ef0b1d 0xdb42d189470f5a 0x168c4a3863f0b5a) (w 0x13d411947ad86da 0x137c26c863f048e 0x168c4a385ad0f5a 0x250c2cc423386da)) (q (w 0x36c07c80ca848f 0x13d432f84da81b7 0x8bc28688ec86db 0x8d227ac331013e) (w 0x111c27a83b900ca 0x25841b8810106da 0x1f4c143829301b6 0xdc21b6c23305ae)))) (q (q (q (w 0x18444b84f58196 0x8cc1b6838500ca 0x3e444b83708b47 0x36c1b845ad80c6) (w 0x13d2476c8970f5b 0x8b428484f905ee 0xe142d188ed1356 0xdb42d682330706)) (q (w 0x168e132805c870b 0xe1408083a913d6 0xe16119836d0706 0xdb4476c3831355) (w 0xfec2c449438466 0x250c1328401080e 0xe141b6821107c2 0xbb43f0811e86db))) (q (q (w 0xd9c1d1859d0012 0xb5c14389cf0202 0x1eb21c2c36d0466 0xae44d345898fa6) (w 0x16c20d822c8573 0xae423b89a69287 0xa1c4a1822b0452 0x162413283830522)) (q (w 0x8d2143c23306da 0x994143805b0836 0x8d61b682330b12 0xa1e14286af0011) (w 0xe0c08083a9134d 0x40414383850b1e 0x8cc11a83670b3a 0xbf4004428786da)))))) (q (q (q (q (q (w 0xd9c2ce82870f3e 0x8cc1b682350202 0x59e0ec81668467 0x1eb20c6c18d09f1) (w 0x20c44c142358576 0x106417e8482850f 0x4042d6429186ce 0xdb647684468573)) (q (w 0xe163b9845b0ef5 0xe1422a84510ee1 0x16261098726870b 0x225a2c7c5031355) (w 0xda431f859d80c6 0x1e7e1c182848b5b 0x1eb638b82190e55 0x1f4a480c9010e25))) (q (q (w 0x2f22d6c3690b5a 0x1c1a078c0c101e2 0x274a4a1c71d0446 0x238449340fb81f6) (w 0x269e11186f6928f 0x273e1b480fb06dd 0x94412681df12c5 0x1c2c10f86f293ab)) (q (w 0x27be134865e93d3 0x5524fbc4ab0df9 0x198c37f40498092 0x198c38c41558e2a) (w 0x5560aa84550e06 0x27e638987a90df9 0x27ee20c8187083d 0x1bf44fec4a70e09)))) (q (q (q (w 0x2806109872093ff 0x1f4c02380cb06dd 0x137a08fc79f023e 0x26ac3cf811f13de) (w 0x27be32f84de823f 0x245403188970566 0x47e4d5879f023e 0x1bda4f3c9e70dc9)) (q (w 0x84c3814a019402 0x84c3d74a038e5a 0x1ebe38786f90e46 0x28163a588630d99) (w 0x1c3a483c9070e59 0x216c38c4a078736 0x282e0aa84e49413 0x1c2a4d8c9b10f15))) (q (q (w 0x8643944a0d843e 0x242c38f4a0f8e2a 0x19c450487169217 0x1eb422d8a0e8ce3) (w 0x17443674a0989d2 0x1c5c3bf872b0dd2 0x247448384e49423 0x229e09388a69427)) (q (w 0xf3c296845900a5 0x1f64495802f05d6 0x1efc29c85770282 0x159c2b48565102e) (w 0x49c0e48213114e 0x245406542eb833a 0x12bc386452d86de 0x1bfa50bc713142b))))) (q (q (q (q (w 0x1f5250cc7290426 0x1c4a50dc00b0b82 0x170437e4a1d8956 0x12ac50fc6e50e4e) (w 0x101c50e8993138a 0x15942bb823a9443 0x178211dc2130392 0x288608f84011442)) (q (w 0x2884511c1e10d55 0x1362510c11f0526 0x47c280882f050a 0x28941fd8a20944b) (w 0x18c4e9411f823e 0x273c3e188971443 0x1bf411189de944b 0x28a622a83b6944f))) (q (q (w 0x1e1437787310e0e 0xc6a515c7770eda 0x1941da4a2d939e 0x1806300876e876b) (w 0x12bc4efc90113bd 0xb2c2964a2f93b6 0x1e7c26f820f0cbe 0x27ec241452d848e)) (q (w 0x243c37b44838832 0x1cec36f87210e7a 0x1c9c215872a8f3f 0x25d64ba8702921f) (w 0x1de43b98a0f136d 0xbe417e83de936f 0x216c22888c293f7 0x28c61c284e49187)))) (q (q (q (w 0x1196283846509f5 0x1e640e681d10db9 0x1c1410f872e83a3 0x282650484e48f33) (w 0x25822c4c5890e25 0x1f8c3624a3384ca 0x28cc29647e38dee 0xdbc48a81b49467)) (q (w 0x14b412d8a3309be 0x96e22388ed036b 0x61e0c3818307bd 0x14b251ac40104b5) (w 0x12e4125452d84ca 0x14341044a3784a2 0x1c7c17587088413 0x19fc3aa87330de2))) (q (q (w 0x26dc51787870d72 0x5bc0dc80c1135e 0x6b4003865f0972 0xa440ab8209127a) (w 0xa4c14a840707f6 0x2e41c48383076a 0x6d416b83e11466 0x47a060ca3504b6)) (q (w 0x47e4b080c104ca 0x1cfc0abc4af0ed1 0x47c280800682df 0x1e12003c25b0182) (w 0x49c4d940c1938a 0x47e37587730e06 0x1c7c3d587c1114d 0x1bc43c087330e12))))))) (q (q (q (q (q (q (w 0x82408f8a2f0ef2 0x101c1fd848312c2 0x1c1d283a30a5a 0xd9c1c983e1146a) (w 0x1c9a003c25b036a 0x49c37b41ad8856 0x19f448542918dbe 0xb5e4ef876e852b)) (q (w 0xb5c257879f0e89 0xf8406580630906 0x10043e983710712 0x1c29681b5080e) (w 0x14f4519825b0412 0x1c1198a3304b6 0x6d61c18446800f 0x1e00383fb04b5))) (q (q (w 0x8ce3ba882d0ef9 0x120a12dc977063d 0xaec12f841905f6 0xd9e3cc878a85d7) (w 0x13944ba8455141d 0x22412d43b589d2 0xccc145832e84b7 0xd043ce86428517)) (q (w 0xd543ce4341866a 0x12e62e385f88907 0x14b638c87a90e05 0x1c4c3658947111d) (w 0x1c26f848303f6 0x1b94393849903ae 0x2ec1c1897f1396 0x75e4d18447094e)))) (q (q (q (w 0x14f6012802307a1 0x4960928463079d 0xb72231c30b05b9 0x10dc159830b070e) (w 0x1e6617183cc8b8f 0x1e7e035806d0481 0xc2c134838105b9 0x2742185c4390566)) (q (w 0x10e64bb825b0112 0x26ac49ec38313dd 0xc2e0eb84470616 0x75c18584371355) (w 0xc1c08483c083af 0x24f422343078f42 0xc2e4d580070b8e 0x26c2183c58d060d))) (q (q (w 0x163622383831246 0xd5436981d5124d 0x137c18c872f03f6 0x14a42238383035e) (w 0x1c6c2c684e50bfa 0x26ac185877d08b6 0x75c3768775000e 0xc2e32f84dc83af)) (q (w 0x26ac22184410172 0x1b2a0ebc1d70932 0x10140eb4499933a 0x3643e1831e83af) (w 0x24e426c849b110a 0x23e206cc38309ae 0x9b41e8458d8202 0x22161aa88d88b8f))))) (q (q (q (q (w 0x15c20ebc1d71391 0x9942b848b99172 0xd3e1a7894f11f3 0x214a49cc96f12ed) (w 0x9841e3493d92a2 0xf1e2a588d684c3 0x1f324a7c39b12b9 0xbc420c49518a96)) (q (w 0x1a924d9c11500ee 0x15fc2af457d8afa 0x17dc2b287de8abf 0x19c21f84388aff) (w 0x214c28a820709be 0x273c18f44398706 0x136432f82d9059e 0x248a4e8c38309ba))) (q (q (w 0xe4c4d885ad8b5a 0x28be3be83831176 0x67c155c55f0555 0xb8412b817302b6) (w 0x1f34335848f091a 0x152c448823311ae 0x17dc2fa85f910e2 0x274428a8237145e)) (q (w 0x115421c877d084a 0xd6c25387750f06 0x75c204813907c2 0x26f2119c9ab088e) (w 0xe0c45d83930b5a 0x1554098455f8ece 0x5cc08c815b033e 0x12d4209848f03a6)))) (q (q (q (w 0x20ac2a588910f6e 0x17dc2fa85f910e2 0x81c26f84230abe 0x10e428a8767046e) (w 0x22144e886cb0c96 0x1da43b2876b08aa 0xf8422383830466 0x26ac0eb84090272)) (q (w 0x5d424741319392 0x1efc4488459079e 0x5d61d284f882e7 0x2b2022c04504b5) (w 0x229c37e41d7821a 0x4c2119c6e50e4e 0x3f4145425b8b1e 0x3642234409874a))) (q (q (w 0x1b2a12dc25b1356 0x1c9c3a486fd03ae 0x10e6004859883af 0xc7a2aac8a70e09) (w 0x1dd22afc36b13a6 0x18fc2af45558aaa 0x16b60d1824a8b1f 0x11fa31fc26f0f49)) (q (w 0x16a4e9c06300c2 0xe0c2c78a2f91ee 0x235a519c9ab088e 0xad427a4a35889e) (w 0x102407742b580c6 0x18e03189f081df 0x3dc23788af09bd 0x3be1b5828b01de)))))) (q (q (q (q (q (w 0x1eca204c50509f1 0x1bf425a80970426 0x192c4c487270e92 0x1c4c365840901de) (w 0x111c2538383110a 0x28cc4d5813107c2 0x163c223440984b6 0x1024237c9d306da)) (q (w 0x111a204c25b1466 0x1ba227ac5050416 0x1dc43958701114e 0x1c0c45386ea8b1f) (w 0x27c63b987b38e5a 0x1c6436d885f0e15 0x8a411588989473 0x28f610884fe9477))) (q (q (w 0x9bc0fb8239107d 0x3bc3a887050a56 0x1734246848f0606 0x152c2b288710a9e) (w 0xa8c33785c50b92 0xdb41b583690186 0x113c35886770c72 0x1dac3be84250eea)) (q (w 0x28cc39789ab147a 0x102438d83e10f06 0x26aa077c13104b6 0x3be09880ef09ea) (w 0x11dc44c81b5145d 0x1024077813108f2 0x11bc07741319356 0xdc2077c25b0262)))) (q (q (q (w 0x8c2098c36912d2 0x12ac3bb41b58706 0x3ba11cc7650463 0x272c3b7425b8802) (w 0x10264d3870c86db 0x21c0f3835701e1 0x3bc1a688b881e3 0x1c0c4ee852c88df)) (q (w 0x144a27ac77b0dd6 0x5a426080d50496 0xbac0d981b706e2 0x25dc12382350576) (w 0xd4c241831d0632 0x91a0dbc25b01de 0x6de0db82eb84ca 0x1e0208fc9b9023d))) (q (q (w 0xf32296c385089e 0x64408f852d126e 0xdc406a80db146e 0xa64136827704ba) (w 0x80c12382b500ee 0x27841f084c10a26 0xe042418035008a 0x6dc22280070632)) (q (w 0x2584077825b06a6 0xb5c2558a2a81ab 0x27e43b7411f939a 0x47c0f080d4848f) (w 0x3bc12d83e1036e 0x17c31140d592c2 0x280c44f411f805a 0x1c6437587030e5a))))) (q (q (q (q (w 0x12ac50f8712836f 0x73c109852685af 0x1bbc36a87310e0e 0x25040db82d70e3a) (w 0x185427f826d089a 0xd41c0811f046a 0xbac1a984830632 0x274c27f41b787c2)) (q (w 0x9741b880db0196 0x36e15a80770532 0x13f427c8063109d 0xe0406d811e846b) (w 0x1142418319006a 0x3540db8445000e 0x2584077825b06a6 0x112a06ac0ef080e))) (q (q (w 0x11543b740db85b6 0x11543c641b78ed2 0x35411c425b8f0a 0x268405c898081ab) (w 0xe6c4e142b58a16 0x1bd436e89070cfa 0x20ca175c7330e46 0x26f437e81270392)) (q (w 0x28a437b45278ede 0x153e29384af0e8a 0x153c36f84af0dc9 0x1c2a175c3e105d6) (w 0x1c4c36d86f31452 0x5bc175c2eb0e3e 0x35415a846f0c5a 0xd34196446f81de)))) (q (q (q (w 0xbfe21282fe8a9f 0x1e1c27ac38509e9 0x2634045896e8b93 0x78447f80a90172) (w 0xdaa045c2090a1a 0xafc023838701ee 0x4c4196825d05e6 0x22c175828b069a)) (q (w 0xad41f0846f0b92 0x3ba05cc0ef01aa 0x1d9205cc0b9080e 0xa2e39d8209895e) (w 0x22c11a40b98172 0x8d628082b5127a 0x2e606a80ef0172 0x35c00380671449))) (q (q (w 0x12dc18d836b0632 0x35405c882f0706 0x12bc37e40b981de 0x1bc446f86d881ab) (w 0x3be0f784c281af 0xafe1a68935065d 0x20c4175c1cb1031 0x1b141d0c3a108df)) (q (w 0x72c39a87210dee 0x280437b87210d8a 0x172603184fe896f 0xa7c15081a905f6) (w 0x185628484be85f7 0x2582311c8bf0e69 0x8d44b0467d856a 0x1b0444686f2846b)))))))) (q (q (q (q (q (q (q (w 0x1c34387870b0e3e 0x20664ed87448ef7 0x12bc39385270dc9 0x206640c89b70a4f) (w 0x13d63c384f50ee5 0x215c04588051031 0x258433e82350172 0x20ce257876e9033)) (q (w 0x206605c85231031 0x223a41fc3510985 0x1cb436889b91116 0xe6c4458684913f) (w 0x1cd439086c50e7a 0x18fc1e748bf935e 0x1b3435f86cb07c6 0x43443186f48c7f))) (q (q (w 0xc940de83030c7e 0x1640cb88db077e 0x17dc43883110736 0x23fe45985fb0b56) (w 0x23fc49bc4af0e91 0xe144d7889f117e 0x143425886010ef6 0xd343fc477b86e6)) (q (w 0x1b2a45fc9db113f 0x9b42a748ff895e 0x227c372454f8c0e 0x21c447f89830a9e) (w 0x22cc2fe85290bee 0x227e25787268a9f 0x5bc45f82090a9e 0x8263008385052a)))) (q (q (q (w 0x285a2a7c4af0e25 0x8d405c877b0412 0x20644b0850d0cfa 0x1dee1ac84c28413) (w 0x2e410488bf83ce 0x1b1417586f68413 0x1a1247fc7350e42 0x1bcc38b839b117a)) (q (w 0x26bc38787190d82 0x1b2c17587489283 0x23fc25787270dfa 0x250445985f70aca) (w 0x143433e8601070a 0x20664b08819046a 0x82440c82bf06d5 0xafe04b80588413))) (q (q (w 0x82605c88bf0411 0x180240cc1e7107d 0xbac06a4941846a 0xc940de82710c7e) (w 0x11541cd805911b6 0x16618888710aca 0x16436182bf0de9 0x17ec2d585f70622)) (q (w 0x23fc49b84551166 0x26bc45985f70aca 0xc44502405988aa 0x27644dd86ff0bee) (w 0x6f64d7829500b2 0x11541cd88bd12b9 0x1c3c38586c10de6 0x26bc0b781bd0e2a))))) (q (q (q (q (w 0x8d4316867d0962 0x22fc4b082091282 0x1f4c15042098172 0x130c09888d5022a) (w 0x19f4104834d065e 0x4bc1e741318172 0x116409583ce8413 0x1ac03682428257)) (q (w 0x5260f48148846b 0x14643d0812b0a2d 0x5b4020412b8a3a 0xafe1c183188083) (w 0x2272124c24912cd 0xf24296416d82da 0x18fe1ba885c8a5b 0x4923e9c3171449))) (q (q (w 0xf8c0b9412587ce 0x4fe138813e82e7 0x64a08fc017023d 0xb3c15e4193925e) (w 0x156c0c284210836 0x13e41d7868d07be 0x11cc0ba813b1092 0x5b6020816c82eb)) (q (w 0x266a0c2c4870a59 0xfac3d5427183c6 0x106e27089d8857b 0x22aa16ac2d500ed) (w 0x1cf2296c40106b2 0x3d4301455b889e 0x101c17783b901fe 0x13ea07ac3590066)))) (q (q (q (w 0x17ca301c50708e2 0x8a445447ab8012 0x7ac20384c69093 0x1b7c2bb8982898f) (w 0x1b1447f81e50aca 0x28043908523097e 0x22d42da887690bb 0x101c36f489d87c6)) (q (w 0x1c8437b885d113a 0x1cf439c844f084a 0xad4280873f127a 0xa4242ec8cb0e86) (w 0xe4c35481bd01ea 0x1c843a282190e7e 0x217446682b50e72 0x21bc17541bd8262))) (q (q (w 0x794428485d90c6 0x1b2c42e86fc90a3 0xcdc459c4af1153 0x140449b898d113e) (w 0x232e09889610726 0x55c07a80591065 0x4c40de867d1196 0x6f4465852680b3)) (q (w 0xaf437a405980b2 0x16450b40f58dba 0x22c4b040598516 0x2b202cc0590117) (w 0x4340e582eb0ffa 0x16602c8446815b 0x1c9a0abc9f70e0d 0x244d241bd8956)))))) (q (q (q (q (q (w 0x149e200877a8517 0x3be1ac840701dd 0x90a085c10b077d 0x2c23bdc48f0be2) (w 0x9bc1e641ab8356 0x16d62da885e84df 0x22723fec4b100b1 0x1dfc38386ef089e)) (q (w 0x24dc39a48cb8e62 0x1dbc0db8826919b 0x97449a8370904f 0x22ea46dc32d065e) (w 0x1c0a45dc3c31086 0x250637e8701084a 0x20fe0f78407107d 0x1b9c4aec4251169))) (q (q (w 0x27d441649678ee6 0x25a606a86f6905b 0x24361b8890d06d5 0x8844644977926a) (w 0x1b140e586f68443 0x27a4276499b8e42 0x28320aac1550cf2 0x208a276c1c111be)) (q (w 0x1bca4d0c7fd069a 0x1c2c36d8713076e 0xcc414780be876f 0x237c120808d020a) (w 0x1bfc38a81c9033a 0xa3e3948a0f0dce 0x102439c82910d51 0x102425782328813)))) (q (q (q (w 0xa3c204c455076e 0x17f429485f70aca 0x27c438c428f82aa 0x79c261828f0d53) (w 0xe4c0aa85f70aca 0x1ff41a889a10262 0x260c366428f8c02 0xd463948a0f0dce)) (q (w 0xa7c14e82d100ed 0xf0c24582408c03 0x1aa42048350934b 0x17dc2fe85650a52) (w 0xa3c098839302aa 0xa1c45343519342 0x1c2437886d7050f 0x242c3bc87330f0e))) (q (q (w 0x268414783510e3e 0x236c13d8976851f 0x1b2a13dc32d065e 0x6f4398432f8956) (w 0x102644584e886a3 0x1c1a147c67d051d 0x1c7439886ef114e 0x236e43a86668cfb)) (q (w 0xcca4bbc78d0cfa 0x14d24d0c02d0052 0x14d631586690d46 0x1c4a045c08b051d) (w 0xe94098428f944e 0x2582045c7fd0116 0xe1427341318a02 0x269e255871c8ffb))))) (q (q (q (q (w 0x23043d6821f0359 0x49c22a87e6835b 0x26ee1f5885e936f 0x206a4e1c32f0da9) (w 0x10e240dc40703de 0xbcc1eb49cb895e 0x203c1eb49d985ee 0xf4c4a7480f87b6)) (q (w 0x130c1468146929f 0x1bf41cd894e851b 0x1cf24a7c7490ede 0x9e40c549db88a2) (w 0x2056286881493bb 0xae015802d07b5 0x12e620884b909cd 0xf624f8c451084a))) (q (q (w 0x9ae407868d04d6 0x1c9a4fac1ed1129 0x24143b7494f929e 0x1f8e3f1873493f3) (w 0xf5a4edc9db0e7d 0x1f9217cc2f905fa 0xa041eb4a0387ee 0x21944b0428188f6)) (q (w 0x1eae4e587aa940b 0x11f402e827907ad 0xa360f2828c9397 0x1c0a44ac1e71129) (w 0x11d42104a0d837e 0x276412e880e941f 0x28961a98a22943f 0x12f2513c3531071)))) (q (q (q (w 0xc72514c353080e 0x130422280070366 0x28ae4e88353097a 0x1d221d0c64f0741) (w 0x1b2c37e8713015a 0x28ae4c38a2a945f 0x232e3c288cb0ed9 0x172310c3570c41)) (q (w 0x8b41c883190c66 0x12f405c83ab09ee 0x20bc4c38a2506a6 0x286c2c3422d9456) (w 0x17bc348896b0012 0x254c1d584791082 0x28ac11684fd09f6 0x21444178a25130e))) (q (q (w 0x1aa44188644845b 0xe4636887030e32 0x1c5437f846f00e1 0xb5c36686e70e96) (w 0x232c3bb44f78722 0x49c02a458793c2 0x1bd404b81cf01ea 0x1b0c39587230dba)) (q (w 0x161c27b87290e5a 0x13de237864480ab 0x1b44381874f0e32 0x1594175897a8c67) (w 0xcbc4fb86450aee 0xcf442e432f943a 0x1c7438386d50ea6 0x14045128351065e))))))) (q (q (q (q (q (q (w 0xcbe11683a50726 0x79c3ce80070985 0x21c0f3893906ae 0xcbc003c35711b2) (w 0x1dc0318952865f 0xbec08a83690702 0x1404512803500aa 0xcbc05c822d0a0e)) (q (w 0x264a02ac93106a6 0x6f4498839105ae 0x1bbc0c8828c85af 0xf444c182410242) (w 0x159c2b287bf0aee 0x84c08683e30382 0x1cc438386d50eda 0xb5c38e87770f0a))) (q (q (w 0x130c046826d038e 0x1541a487d11316 0x8b42838501144a 0x156003832f0172) (w 0x1cb20d4c1a90c01 0x1722116c7850c66 0x11bc4c1428d88f6 0x1c7436a82d78426)) (q (w 0xbee38387530dde 0xa5a197c13307b9 0xe0408f807704f2 0xb430043518632) (w 0xd461a88265002e 0xe0403b88d50541 0x17642d183530632 0x18941d483ab09e2)))) (q (q (q (w 0xd4c1fd84bd130e 0xfec1a8407780aa 0x20c4495435186a6 0x1544c383508703) (w 0x1545128077051a 0x1de253843880ab 0x1e22146c0551355 0xd463be876b0856)) (q (w 0xe4621c84a71131 0x3664d5850301b1 0x82a237c3830519 0x21c0dd420b8a0a) (w 0x6d628281b488f7 0x75a2ecc5050c69 0x12d42f2854d094e 0x18ce13c825e83af))) (q (q (w 0x262403f864303ad 0x272c3ca4645910a 0x191418f479d87c2 0x1543ce820b074a) (w 0xea403b828d0b46 0x1c1203bc46f0756 0x1d44105872f015a 0x26ac02a871b074a)) (q (w 0xe941a0831f00fe 0x120c03b80550da6 0x41e08388c88417 0x82c237c3831351) (w 0x82e02a80770ed6 0x32e4f788af0195 0x1541d587c31356 0x1dac237820b04d2))))) (q (q (q (q (w 0x174a03bc05500ee 0x3e427f420b83d2 0x974486446f93a6 0x28bc39342f385e6) (w 0xd040da8483094e 0x252403f80551246 0x1544d580770706 0xdac237855e89ff)) (q (w 0xda42ce80ca88df 0x26ac065c38306d6 0x15427f807704d2 0x1cbc03f80ac89ff) (w 0x26ac02a81b51292 0x120c369871b0e0a 0x15ac1a084ff0ea2 0x11ba0dac05500ee))) (q (q (w 0x15403b81b511da 0x1dac06589a8836b 0x1dc27f81b504d2 0x19c4f7407780aa) (w 0x25244e782b3008a 0x32e14680770706 0x27ba0dac3f30dd5 0x1544d583830976)) (q (w 0x32c134826500ee 0xdc202ac05501b2 0x2dc126407785e6 0x15422340b784a2) (w 0x36602a878e8197 0x14044c188510dbd 0x12dc2a487430aee 0x225436286231336)))) (q (q (q (w 0x94639086f71402 0x1c32146c895135d 0x32c04583a504a2 0x22cc44f425180aa) (w 0xe4c44a854f126e 0x15404583a504a2 0x22c1d2828d0196 0x1540b780550196)) (q (w 0x946469872682df 0x20f41ee82890bfd 0x141c1fb818902fe 0x11c4065808b0c06) (w 0x26b20b7c05502de 0x62602a816f103a 0x162144c2030499 0xe9402a818901b2))) (q (q (w 0x22c28487f680b3 0x16602a816f00b2 0x1eaa06cc3fb07b1 0x1541d483ab00b2) (w 0x5be0fe851c80b3 0x2720c4c1cd0f2d 0x164502409d873a 0x154065808b08fa)) (q (w 0x195c48b86ec851b 0x1e0c0da876885e7 0x162437e41b585e6 0xe7604c807c8683) (w 0x8221d2c0d31265 0xf3439d420988b2 0xeae2f889828753 0x11cc18680f900ed)))))) (q (q (q (q (q (w 0x140427e808b10ca 0x1de02a80cb00b2 0x1404423828d0f55 0x154065808b00b2) (w 0x454428829a851b 0x11cc24a82b906e2 0x1dc02a808b10ca 0x140427e828d01f2)) (q (w 0x258202cc0590196 0x133a02ac05900aa 0x16610080710aba 0x1b4a03bc3350aad) (w 0x14544e840cb8396 0x1da207cc9ab00aa 0x3e4223428d894e 0xa6e02a89c881f3))) (q (q (w 0x1e4415cc7f109c9 0xc3602a84a713f2 0xdc619a88d90c85 0x129c1eec8850d95) (w 0x1e6c1c1830d03a6 0x27e432582b8861b 0xe0c02a84a7133a 0x129c24c42b9861a)) (q (w 0xc341c182b903a6 0xa6e4ff83930536 0xae637e81d307b9 0x1e443a4886307b9) (w 0xd1c47c8922861b 0x17dc188830d07bb 0x1dbc3b386fd10b6 0xe4c02a829b07de)))) (q (q (q (w 0x26ac223828d0706 0x1d441b888628537 0x1c1444286d30f9e 0xe0c42d85f70622) (w 0x1543c587830726 0x95c15543718efa 0xaf40ad819f0606 0x19ac24681730c0e)) (q (w 0x10943ca87751186 0x17e444885f710e2 0x17d42a587cd11ae 0x1e0c228876b10b6) (w 0x5cc1b8844682e7 0xe4c382823706b6 0x1e243be80550f16 0x263a07cc0f90536))) (q (q (w 0xae425a417380aa 0x216c2fb882b094e 0x248c49d8896833f 0xda4253819f137a) (w 0xc44186419f8706 0x15ac4de885b0bee 0xe0c253819f0f2a 0x1d9a07cc17301f2)) (q (w 0x248207cc0f9094e 0x5ce19a82bf0fa6 0xa340b980f90f35 0x13cc08140f99356) (w 0x154388417389e2 0x135c24b84de833f 0x81c28684da8537 0x49c3e488768557))))) (q (q (q (q (w 0x18405142b98392 0x2664025430d826e 0x44416883718406 0xcc2e1829f053a) (w 0x1a3412543ef83d2 0x19403081a1028e 0x92c09b81468497 0xd641aa8446826f)) (q (w 0x4cc0d081468497 0x80c2d6804a87e7 0x21414f829d05a2 0x43c02d85c304f2) (w 0x7a4019824b01fa 0x211405140fd87fe 0xbb413e829f05e2 0xcc1ff83f301fa))) (q (q (w 0x4da07ec24b03d2 0x98c101804b0346 0x9dc05141378052 0x2d40148137053a) (w 0x92c0f48033010a 0xcac4d040b581fa 0x6840a3830d04ee 0xfbc07e81e90066)) (q (w 0x9d401440fd8496 0x2d41f780fd05da 0x208c22340298496 0xa4125810f0086) (w 0x2d620384468053 0x43c05140fd8052 0x1df2021c0fd0086 0x28e3c187750f6e)))) (q (q (q (w 0x101c021834f088d 0x4442e140298052 0xe3a021c1e9010a 0xb4c26f40fd85b6) (w 0xa64202830905aa 0x522088c263053a 0x12c08e81a3016a 0x10c03982070222)) (q (w 0x7a401480bd010e 0x143422340438066 0x240d08207016e 0x1cc105810f04ea) (w 0x7a401480bd010e 0x206c22340b58066 0x240d080b50d1a 0x1cc105810f04ea))) (q (q (w 0xcc0f480bd010e 0xee2021c0430052 0x1d5a05ac3b300aa 0x10c4b040b78956) (w 0xcc0f480bd010e 0x91a014c24b0052 0x1044aa404393f2 0x1d841ba8742817b)) (q (w 0xdd43ab40af815e 0x441ce410f8e72 0x23242c0800504e6 0x95c1ae851d0a3e) (w 0x1f34337811902b6 0xeec188837b06ee 0xdec085401185c6 0x44642e87088217)))))))))) (q (q (q (q (q (w 0x255a09bc4330945 0x257a0a3c097067a 0x1c520a4c5250f5a 0x56e38c87130c0e) (w 0x159433388eb09d9 0x6862b987f50aee 0x1bea0f4c3491045 0x100c3fc420b8732)) (q (w 0x98e14a81be848f 0x9d637d821f0e49 0x1d5c3b0842b0eb5 0xa7e33a878c84fb) (w 0x27a2168c8c10e0d 0x1d5a169c90b052a 0x142c4c042e3895e 0xd4c178c37312c2))) (q (q (w 0xc360d9831a8613 0xdcc1788309125a 0xc2610e851885e3 0x11821cec379016d) (w 0x24c43a243b38afe 0xeee2bf85208773 0x27041d943ef8e1e 0x174438943b38f1a)) (q (w 0x1b5c1d0871e87e7 0x1ccc384878d0eaa 0xecc38343a185a6 0x210c23043b38e62) (w 0xece1d986d48867 0x25820b7c1ff02dd 0x1a6222cc80d0c4a 0x15437d446f88aa)))) (q (q (q (w 0x11c61cd83950e12 0x120e34f80550d71 0x3f224ac4ab0ec1 0x126635b82ab115e) (w 0xcae19580ff101d 0x1a021d9c3b30ea5 0x21f41c983010866 0x1c1c0f280350ad6)) (q (w 0x1b541b9878d0e62 0x10ce1d983490986 0x159c4c587bf0b8d 0x49c4bb867d0726) (w 0x1db437783e70e0e 0x2792251c3b30eee 0x242225bc1e5048e 0x10cc18644bb8a26))) (q (q (w 0x128c25d83f7125a 0xc364b083b3096e 0x10e2219c1e508b1 0x15dc12044a387c6) (w 0x37405f44b78aca 0xcd4004801705da 0xcf41a240bf846e 0x2401682ed0fc2)) (q (w 0x2fe05f859f0f56 0x17bc039c07313d5 0x167a05fc009017e 0x1f841a2833d03ce) (w 0x2405f82ed005a 0x16e205fc3910f56 0x2403940dd86a6 0xa2c4bf85e080e7))))) (w 0xbb63d580090a0e 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1261091464453488645),(2,14647012050793696116740),(3,136903896244377),(4,113262785314974),(5,16107716720),(6,1589253),(8,11623760832073026240460198493763882310267426529509857911708633974007971844),(9,1603340847951945733),(10,11438116338367457591334),(11,1589385),(12,16980287682),(13,11544101029),(14,96718234826097957422948393),(19,1589265),(20,12953395353),(21,15571148994),(22,1630402),(23,17716936713),(24,17717067785),(26,11275534473),(31,15089778950057228369924),(32,15906611389),(33,1720514711740301412),(34,120410819035293),(36,129758144340170),(37,13691617436),(41,14351918195407746891782),(42,2089179),(43,127558851878951),(44,309519165960660268824035516457),(45,1589407),(46,1589423),(47,1695938),(49,13893107903),(51,139104127639708),(56,96718677764131257345040425),(57,113262651097246),(58,1080961229026328744),(59,140754200354905),(60,66801121355896757796634760),(62,1896029738250698771),(64,1243039678521843730),(65,1243039678521868309),(69,136904634491092),(78,1540279456911253535),(79,10604445847),(80,14362542231),(81,886440030384639507981885308966),(83,3383639),(84,140754468700353),(86,26599578057757082368811028),(87,138553096568925),(89,140754200231993),(90,122609909481630),(91,14630756442),(92,128108541493467),(93,139104395944129),(94,1153060607660564669),(95,113261375897689),(96,16913399920),(101,9150269673678358126647),(105,11806208975238511067165),(106,696374),(107,93701122722760382241636374),(108,136905171460262),(109,1135039063399309484),(110,136905372639425),(114,126455112474729),(118,1072084487135500449676905406486),(119,16711491737),(120,1121513969254867080),(122,108205945161900482590728256),(123,10470252695),(124,74962256307225113039700089),(125,14966546581),(126,1067474622353146012),(131,2292112845403273377191477546893316),(133,12986931216290182045721),(135,119860995326045),(136,628911624588675290925481025561),(137,88521290514584),(138,16107839691),(139,105563922071704),(141,732891939054790170753278222374),(143,1080982671516532930),(146,13208440770560342220841),(149,267897727131297790417200844082690896016707963490189316),(150,13208364209916567019555),(152,141304358969556),(154,11678318759),(155,117269973957727574904930308),(157,1153061708111863998),(158,3449129),(159,572013783431176271),(162,594281343638898662748470952072),(163,1540281106178695193),(164,579413971510867918715930525734),(170,14094393462681389490270),(171,2064438),(173,13208949747138968469562),(179,4464621008333893345305),(182,1121526613773295805),(183,118779765975004035110010884),(185,77682892826165798889537686),(186,1153061708111864023),(188,1396146674501804054),(189,7464694291124311021026320511852591),(194,1144042955796766823),(195,127006881996971),(196,92367097438265),(197,127558852591784),(198,1153061707239121071),(201,500914421684394363038656385310789378031620),(203,12987079835627641561168),(205,18776927656597554358921924727409786884),(207,17113497658),(208,794832768786544471128739872823),(210,139101912703165),(212,594281345040995349531188568200),(213,960726098539707297908343906326),(214,8633940987451903156287),(215,139104395894977),(218,136355549347945),(219,1144046254197366884),(222,12885925952),(226,11437553315291882373142),(232,105564391546937),(235,529896370861839451000337268756),(237,92369178271801),(244,136903627808937),(257,13691789501),(258,18776988476590475892842163757469712388),(260,13208377720715449131055),(261,119855291031606),(269,140754200232089),(270,7890624882221308542132586534797318),(272,21103786545936685854403128440490344452),(274,118479416146543790858043398),(275,19647258443769187041361961),(278,9298239994720813252720),(279,17047224511),(280,138553900974181),(281,11437846109194266902587),(282,1441187618913452049),(284,16913317990),(285,51678849810402010477744934109510557737),(290,1544791853705510950),(291,136905372663977),(292,1139516821415927965),(293,1777817),(296,1080969474960334912),(301,9372081028500267327591),(304,13134969048988400787492),(305,93701122830846773298651174),(309,1044962120968954014),(311,13208364209916567281731),(312,1139528917520294041),(313,1468220762757849154),(314,981890280406597695),(317,8634076146024366923928),(318,1135035763588440154),(320,1148545463832142019),(322,121510263562434),(323,279805581116707004026873782297),(324,9445651806178898280624),(325,113261375897725),(326,16107118704),(327,8634112146777865781348),(328,954855486892179495),(330,139650862145595),(333,9335138000213634621628),(335,1144052859521712237),(341,139104932954305),(346,139104932995291),(348,272378244514415684236087730212),(350,13208377722364716572713),(351,1139531116745236676),(356,108207716049329909171789894),(360,138554169466934),(361,17047224383),(362,131957301846222),(363,34155364430348514710855705),(369,14630469717),(373,11437373174605591011353),(374,9408961006404063576222),(375,1044957723593662600),(376,136905372786781),(377,136350717059177),(380,127558852796623),(381,76170222598873494298959937),(383,38387564218865824484016169),(387,533621239635708683153523776458716673605638),(388,3456721686499710374985483809723621700668538884),(389,140754468700364),(390,76776087826057169565057148),(392,3449175),(405,8560329704325131124887),(407,8781695141206178521257),(416,12885721151),(418,963883581633183830),(423,14430150809),(424,1135043461243666541),(435,1144050657679835199),(438,1144042963648503908),(440,7527140877967991996564),(446,11806208975238779568153),(448,11474167581911202209817),(450,1080992568865448047),(456,136353267695774),(462,14630756445),(464,76776087668417986856943742),(466,435580206647277824011133123123935522635780),(468,108207347312606818652028998),(469,13614206068893830946841),(472,139652943790294),(473,9372081014211179905148),(474,115461787800176897928716382),(475,7084306398868237246522),(476,1144051205892194388),(477,572004985794387993),(483,15385093524711979917386),(489,1724930340235698246),(494,14765711573),(500,1720444884026613847),(503,7895778456438384812057),(505,96718751605169989567717401),(506,1144027566728003710),(510,136904701575337),(516,38386863175029882284916761),(525,14094393462682865885246),(531,131957099831405),(536,83567246254121),(537,136905372786857),(540,113261375897700),(541,1085498367852232860),(546,138554573168874),(547,2031828),(556,136905372786872),(560,1720444882952658999),(561,8892393614000101343428),(562,1148554810352296126),(567,1720444884228038747),(568,6376054838),(573,959370087072301209),(577,8456454161),(586,138553095659610),(588,631425893781194106769271062721),(589,139104396091548),(592,3547447),(593,7600842271572500488295),(603,11474167581911739138080),(604,4685968450062046019646),(605,76776087826070366322352320),(610,140754200223913),(611,1153058408301600937),(629,139103053717676),(630,11437846086651124047894),(631,14093884489946221731895),(634,76775645036653101095714920),(635,4612077867333056913433),(651,14351864145614343290884),(652,14315015698961427202052),(653,14499438098204019703812),(654,14499483139698522718212),(655,14610163604140780027908),(657,140754200363161),(658,4685954937063872380966),(659,136905372401817),(660,3547457),(661,13208377722364784074822),(662,140204444623001),(663,9777116656828877504516),(664,3350793),(665,130857387475113),(666,30226023524740091458338844),(667,124825059142337090847719446),(668,3514711),(669,2089281327771555914135819929124868),(670,196819561537543),(671,14610172612439680614406),(672,3547417),(673,3252501),(675,1720444882482847799),(677,3416427),(678,3514649),(680,562164749229097569010686127702842412154884),(681,3416379),(682,93700901641088210332770345),(683,140754200355032),(684,136903627808962),(685,8634031051746929598548),(688,188574767890526),(690,3449143),(693,127008492937429),(694,3416411),(695,3219787),(696,14497276098),(702,314469112544483328403635109920),(705,1153060607593291933),(707,76171182126845788119433340),(708,105559827669047),(710,9445737374571684036767),(711,93700385132293735796523067),(712,74961444560399029771370556),(714,1153058408100274329),(716,1589348),(719,927837191354384408),(724,279807093712971693394382684192),(725,3514721),(727,1153060608600146113),(728,3416421),(729,3449189),(730,108505261770028966407053353),(733,1035944470111920212),(736,37783101291024319775170601),(740,1148548761763045568),(748,1148557008972718273),(751,4464580491882179076121),(752,16913023100),(756,999917328065355935),(757,1589302),(758,3416445),(759,927847088032825408),(760,3023169),(761,14228668500),(768,8855482109255216578696),(770,1148557008100188353),(771,13208440776058035019846),(772,38387859393793702656196664),(774,981897980142665818),(776,130857655943341),(778,1148554809747972280),(780,108208232855467523505455162),(782,77380587467209850577829952),(784,1153058408100077721),(786,136904701550776),(787,1117010918443458665),(788,119855156854877),(790,1139547610694770881),(792,8486258940773246214184),(793,127007150604483),(794,1153060608600088769),(795,1153060608599883932),(797,77380587624847382743548010),(799,1585317102452645968),(801,136353804386393),(803,7969952820925654655112),(805,83571004702809),(807,92369177813049),(809,846777896559509652),(811,136347026006057),(813,1544765462204956694),(815,16980213949),(817,1720444882952609847),(819,210019606847582),(821,13577312605488242532429),(823,13355951675504417628234),(824,1720507014755377246),(828,1720480619295391803),(832,12986931216839401283609),(834,1720444884228071511),(836,11437553315291949621286),(840,1035941175671111782),(842,11544125607),(844,210015244632155),(846,1148547113099509926),(848,119861129543775),(850,1720444883825385534),(852,11438062316067214393456),(853,1148554808674230456),(855,15772410063),(857,569483248557709473859642834972),(859,140204712886465),(861,112161730027669),(945,139652608213087),(957,2292184664666115886695801392857120),(967,1736825),(968,117655865163865),(969,131956831363177),(970,136355549855849),(972,13208364209916567232591),(975,1441187619047669777),(976,14462598659850004201478),(977,1582191371073917402547305542893572),(978,2089303614319446410256819423412228),(979,1153061708111864030),(980,1720444884026351671),(981,116562058395806),(982,1053947874444656703),(983,93700237486283552082018360),(984,3383607),(985,93700606322072636573409339),(986,15121510078609214046209153087049875460),(988,767592345487454656394670039081),(989,11437445230550160171049),(990,11437373172956122243097),(991,3481959),(992,2941239),(994,140754468577483),(995,14966522007),(997,140754199847065),(998,13355951676603929239594),(999,127008023158936),(1000,1121518367436087446),(1001,1053962723623739541),(1002,113261375897654),(1003,57491281268285738268900803298793144324),(1004,11806208971939909074975),(1005,140754468831425),(1006,140204713017537),(1007,11437553330685716389913),(1008,118211795796118),(1009,93699647181443998251679782),(1010,136905372795073),(1011,4685968424769855873062),(1012,3137879),(1013,4685968426419123314726),(1014,127008023158934),(1015,1148557009912430812),(1016,1724945184716423224),(1017,140754200363201),(1018,3383679),(1020,136904768684201),(1021,1139547609419489464),(1022,14094393464882962882622),(1023,210015244443713),(1024,125736255201705019729969207),(1025,210015244476478),(1026,140754200363223),(1027,140204444549313),(1028,1153058408234655928),(1029,1121523864994226360),(1031,1044962120969011358),(1032,11437274092115052650518),(1033,1153061708514517182),(1034,1139547610426122409),(1035,3481897),(1036,136904768675993),(1037,1121493075581255833),(1038,1148557008704118959),(1039,11437553318590484504614),(1040,1139547610426122424),(1041,16711876777),(1042,1153061707239186583),(1043,14094456518567757906007),(1044,1932095923094683680),(1045,3449209),(1046,4685954937063872184382),(1049,17046683733),(1050,1153061706769375391),(1051,140754200436951),(1052,140754200232129),(1053,1720444882751332411),(1055,136903627448473),(1058,130857454854359),(1059,1153061707843354831),(1060,1153061708111552687),(1061,210015244443710),(1062,13208440776058035019814),(1063,8855513644349823500479),(1064,17181909161),(1065,140754468823260),(1066,16711491673),(1067,140754200363177),(1068,1139532766214004938),(1069,1720444884228071518),(1070,28413003779749664155688985),(1071,111225344864161882050142249),(1072,111225344855152482161532969),(1073,12617996333166656675865),(1074,1148557009912447198),(1075,1544801199621603384),(1076,12986931216839938154521),(1077,28413151358217948490031129),(1078,732894659248564768110910160904),(1079,2810167),(1080,3449191),(1081,3137895),(1082,3137847),(1083,13208364209916567019561),(1084,128657827389637),(1085,136903627571369),(1087,3137905),(1088,1720444884228038750),(1089,140754200223897),(1090,14765695129),(1091,14130714927699797540944),(1092,2892119),(1093,14130629349409930354713),(1094,4685864854623414050841),(1095,1720444884026400827),(1096,3481969),(1097,981904030073552986),(1098,16711999641),(1099,128656686538949),(1101,1153060608667164877),(1102,279807698323495990642088534057),(1104,140204444623063),(1105,140754200436905),(1106,11437274092115052650534),(1107,11437445232199628939305),(1108,45942870917557399872610363),(1109,1148554810352271576),(1110,1121517267924459716),(1111,131957302050973),(1112,122606352302232),(1114,111225344864161881848815657),(1115,136903694680233),(1116,14899937495),(1117,38387342839918694712868896),(1118,14130629347210839908377),(1119,16712007833),(1121,38387564223372725263777840),(1122,1044953869933224007),(1123,8634031051746795364436),(1124,279798931323641768027426439172),(1126,14363033686),(1127,12618144953603694714950),(1128,12618117933655130562585),(1130,16711622793),(1131,13355951676603929239626),(1133,170986944061534),(1134,21103076649220553042591711637287256068),(1135,11437553315291949621270),(1136,3137857),(1137,995415378645057725),(1138,108203546810446375008264233),(1139,1153061708111732943),(1140,1153058409375523029),(1143,3137851),(1144,14093884491596361588791),(1145,1139547609620979860),(1146,1765472632016846924),(1147,1058467972988494019),(1149,6198790603742216781847),(1150,140754200354969),(1151,93699647181465993047867451),(1152,105561639911487),(1153,8855491103255029473344),(1154,1080992561953103972),(1155,8855473088856519991360),(1156,140754200355031),(1159,1053947874310463552),(1160,132507124949207),(1161,1445689569273405466),(1162,120960977551519),(1164,1558297154224234522),(1165,1558297154224087069),(1166,1720444882952659003),(1167,136905171460311),(1168,1139531116745236628),(1169,120960709206212),(1170,2892097),(1171,96718751334932021290401817),(1172,111225344864159682825420845),(1173,11806208975237974138905),(1175,1657386792662138897),(1176,16711852201),(1178,10403119255),(1182,140754468823259),(1183,1720444882751332407),(1184,131957099700278),(1185,138546988941375),(1186,65289078637662383513960584),(1187,115759332993862430792024089),(1188,1139531116543770772),(1189,1121528812863496376),(1190,1121523315305283753),(1191,76774685616744108588204102),(1192,15385093524711979917354),(1194,140754468831445),(1195,1540281106246066198),(1196,1720444882751512638),(1197,12618144953603694714902),(1198,111225344864161332093001769),(1199,38387453524891684802379814),(1200,2064596),(1201,121506840690840),(1202,14228668517),(1203,7464521014882104927849273736601665),(1204,1736758),(1206,1139541563380416668),(1207,130304477339796),(1208,2292177235816917483830473052839958),(1209,11437553318590484504598),(1210,1144046259633258559),(1212,145655974592827369775372087065332959723524),(1213,14362320982),(1214,16913186902),(1215,140754468872405),(1217,11806425149670294888473),(1218,1139547610694721729),(1219,140204444623061),(1220,105563317805113),(1221,1121518367436087494),(1222,17181909145),(1223,17046683769),(1224,15503909063),(1225,15436062822),(1226,140204713058517),(1227,1148544913002635438),(1228,846777896626626708),(1230,120960709206169),(1231,1540297599121809478),(1233,2064505),(1234,58492522465415653591948238278678216736),(1235,16912261178),(1237,2064632),(1239,117661972496473),(1240,1144050659156230239),(1241,1080993668713291980),(1242,14130714902957698392089),(1243,38387564200829984893755433),(1244,1144046261109653599),(1245,111225344864161881983033385),(1246,117656267817055),(1247,117656268021855),(1248,1144052858179518559),(1249,16912678936),(1250,16107151472),(1251,17046683773),(1252,17047683198),(1254,17047715966),(1255,120960977551509),(1256,140754468692181),(1257,1080995317913796767),(1258,77379406785516041108062366),(1259,96719673888311237862146089),(1260,127558852665547),(1261,8855491114250145751124),(1262,127558852567208),(1263,70730646814513209069600868),(1264,138554573144173),(1265,38388006882157006745313305),(1267,864783495015989297),(1270,9298212981914779746415),(1271,139104060408012),(1272,4685981960310769664062),(1273,11585672236972045205530),(1274,136904701386905),(1275,1024054),(1276,1144046262451822692),(1277,127008559980710),(1278,16643825718),(1280,954868679756472379),(1281,136905372786881),(1283,117656267776058),(1284,14094366441083625267294),(1285,1720507014486941790),(1286,11438062251187303284774),(1287,1058472919582498986),(1288,792357796103220107567149604970),(1289,115461271246285942704291899),(1290,14227906618),(1291,1736762),(1292,1035933474257100859),(1294,1024058),(1295,1044962120767660190),(1296,13892804757),(1297,140204444418241),(1298,140204444393665),(1299,140754200207553),(1300,140754200207529),(1302,990912329042010314),(1304,14094393464882962882654),(1306,13355951674954393362506),(1307,75264229323048209081565344),(1308,911196411547523149598492000314),(1309,9408956483562110443640)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2223197,get4 s2223197 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2223197 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd5c2b8801701e1 0x1f52078c0090f56 0xfd403985ef0776 0xd14078859f05da) (w 0x1ce00487ab0ab2 0x2592078c39510d5 0xbb621c80090ab2 0xc9c1e787a50bd5)) (q (w 0x139409f85f70622 0x2405f8027001a 0xbb41a2826f0736 0xe6c27285f710e2) (w 0x36176834507ea 0x32013c3fb0055 0x9c348800b0946 0x1a4422a800900e6))) (q (q (w 0x1cc00583f5004e 0x10f444d400b8012 0xb400b811f0532 0x214c00c8284801b) (w 0x1404432847f001a 0x2d4039828b0bc2 0x241e4800b05da 0x2fc43585ea801b)) (q (w 0x167c1768345072a 0xd4c2f9837506b2 0x2c02a860d0012 0x341a989648033) (w 0x17ba006c0090b32 0xfec3008019100e 0x5c005800d0d22 0x260398009005a)))) (q (q (q (w 0x2e4ad839f0ac1 0x137a006c1270fcd 0x241c8401780ce 0x1efc1f683ce8033) (w 0x26ea013c1270bc6 0x231c39c402d889e 0x2fe10684da80e7 0x212447388350011)) (q (w 0x5a403a40098a12 0x8ac114896304a6 0x13f406f88b0823f 0x263208fc11f049e) (w 0x81c35b811f0a02 0x47e28081e10556 0x15ac09fc2ef0c01 0x8361a4827f07f6))) (q (q (w 0xc6418d82d90d75 0xa161a982be84df 0x21aa145c08900cd 0xa663678701067a) (w 0x1fea176c9830d95 0xbf427e42ef83c2 0x1c4a193c06309f6 0xd163a487271152)) (q (w 0x1bfa1c8c55b0e7d 0xf2638186fd07c6 0xfb638483e90df1 0x13a219dc33b077d) (w 0x620bec4e502fa 0x10821d7c3af075a 0x1fa44ad43f58d2a 0x7841a2443992b2))))) (q (q (q (q (w 0x1db41f886ee88ff 0x1d5c1f886e28947 0x1b2c1f886bc89af 0x1bfc17586cc89e3) (w 0x1d22279c7150e52 0xce61a286cb0672 0xf5a27fc2cf0c65 0x99413c8633082e)) (q (w 0x22f433144178056 0x1c1438d8751073e 0x14863c586d30ebe 0xa2612980f30511) (w 0x17602f805d0031 0x276424080550581 0x4cc13c863307ae 0x5ac22481a30286))) (q (q (w 0x6bc13284ff0892 0xffc20b802b03ba 0x287c24b828880bf 0x80c13c863307ae) (w 0x11140d3802b03ba 0x13fc02f83ff082e 0xac13283ff0056 0x16c02e402b87fe)) (q (w 0x17e253875680bb 0x1fca099c4510f05 0x205422341438a1a 0x4042f441a38056) (w 0x1d44005875e834f 0x4c31542038f16 0x1dbc1cc87568027 0x11cc1fa869c8513)))) (q (q (q (w 0x105e17c880e87eb 0x27ea00dc16b0035 0x1b3a0b5c019026a 0xa5a222c6d708a2) (w 0x1c7a14bc27904ca 0x1ccc38486f1114e 0x26bc43544818ef2 0x1bdc4358734892f)) (q (w 0x1f2c26286c5135e 0x22bc26d44ff86e6 0x14041cc87448a93 0xee641983b88a9f) (w 0x21da2acc1ed0ff5 0x1e64246455b8f82 0x6222bc3e308ae 0x144a233c46708d2))) (q (q (w 0x11a626184c10802 0x62024c43d0091 0x52c4b6847500b6 0x8642fa855303ea) (w 0x7ec2a78745123a 0x1f1426f87370a02 0xb3415882af0566 0xaac38687210092)) (q (w 0x1264b0843d008e 0x79443d80ef11fd 0x1bdc39088a70dbe 0x11340a5841c80b7) (w 0x7ec1f3887703ea 0xb3442884db0dbe 0x24fc3a287ef0a02 0x15942a987bf0bee)))))) (q (q (q (q (q (w 0x280402d85630ace 0x22c39b873b0dee 0x1c8438687390092 0x1264b0843d0556) (w 0x65a157c887111d 0x79443d873510aa 0x16ac248819d0dbe 0x223c2fc85fb1122)) (q (w 0x1244f7870d06e6 0x142c39f85010e8a 0xd7a158c50d0e42 0x21ec47f42cd8a9e) (w 0x1b144c186df03ca 0x1c843868219112a 0x24a4095441d8e8a 0x32406382570336))) (q (q (w 0x153c48d8361059a 0x22c39d83a90e6e 0x22442948739083a 0x17f42b288710ada) (w 0x223c2fb85f50bf2 0xc144f7870d06e6 0x1a5c32e82b10606 0x14043a280490c3e)) (q (w 0x1434390850b0e7e 0x140420e85ba8563 0x1594285873f0a1a 0x223c2fe85290bee) (w 0x14043a282b10e1a 0x1b12158c50d0e42 0x206c08480ed012a 0x21ec0c8819b0e6a)))) (q (q (q (w 0x153c090848f0cd6 0x21341f1845703ca 0x22c39d86df0e6e 0x2244294841d116a) (w 0x17e42fe856510e2 0x1ce4386888f0bee 0xac42118067019e 0x1d1430f86970cba)) (q (w 0x1c84285873f0a02 0xf4c48e41098a1a 0xe6c44a870d135e 0x247c1eb826d0e6a) (w 0x113422a873b07f6 0x1d1439f87210212 0x426280850b0a1a 0x1c840cdc39510b9))) (q (q (w 0x1fcc39a86c50dee 0xfec484807711fa 0x1bdc24b86c480ef 0xe5427f865303ce) (w 0xac61b987370e6a 0x43450084b700b5 0x194c362819d038e 0xac426288830dbe)) (q (w 0x1cdc03b873b0e42 0x784428865280b7 0x38c02d82b181c6 0x1c3431b843f0e7e) (w 0x136c21b893d10a6 0x12608480490cbe 0x93c129817f00e9 0x1d6437814680b7))))) (q (q (q (q (w 0x1bdc36287350fc6 0x38e14886f7039e 0x1f5a024c04912c1 0x15b42a587cd0022) (w 0x17dc2fa8195105a 0x5244618219055e 0x153c3a287211426 0x1a5c32e85010a1a)) (q (w 0x22c39b873d0c3e 0x1cc1c889610e1a 0x1ce439f83e30092 0x215a008c8510e76) (w 0x258400884030a16 0x1b1407186de8023 0x4261ac834d01c7 0x4404587370e76))) (q (q (w 0x23943e082628293 0x1d1437b82910e1a 0x71c1f088a103c2 0x12439e84c1097a) (w 0x52400886df0e76 0x1cdc10d80e282ff 0x1cec0bf81490116 0x142c4b040e38022)) (q (w 0xbf405a40e381c6 0x140427e84fb13a6 0x1cf4039802c8293 0x173c390873b0e7e) (w 0x1cf437b82bd10e2 0x4436f873b0092 0x1ce3a080e30e7e 0x1cf41cc82910a49)))) (q (q (q (w 0xfac04587370092 0x4436f80e30e7e 0x42451140e38e76 0x4403980e30e8a) (w 0x1d04045873b0e6e 0x15424c89608023 0x38e0f0882080e7 0x4263a0801112c2)) (q (w 0x1cf4228888f0e19 0x42439087410092 0x138420e80108093 0x17dc2b281090e82) (w 0x12602485fd0a52 0x443a0813100ed 0x1243a280550e6e 0x1dc39b40498e1a))) (q (q (w 0x1cfc386850b056a 0x25843a080110092 0x10a40a684128023 0x1de3c780108093) (w 0x42626c88e309b5 0x4c604b865b028d 0x53639389010811 0x13ba0bfc4370555)) (q (w 0x11642fb876f06da 0x11fc188861502fe 0x1d5c05281470672 0x1dac37e8713056a) (w 0x5fe19b84af0952 0x1a840bf85230d95 0x142c2008837119a 0x12a43b58961056a))))))) (q (q (q (q (q (q (w 0x24720bfc077095e 0x1da20cac72d1116 0x5fe03b84af02fe 0x1e209fc13f0659) (w 0x21cc43b4079810a 0x218c43788de810b 0xa3a10dc097039e 0x1434428814307c2)) (q (w 0x1dc257896101c6 0x18dc21f82b081c7 0x143410385af0556 0x1cc071876e851f) (w 0x25840bf8487051e 0x1522039c077095e 0x1a841a240e3841e 0x22542ab8909066a))) (q (q (w 0x137407e84da841f 0x208c01a813e81fb 0x22343a4834d04fe 0x121c36583fb0dfa) (w 0x2254039872702fe 0x83a148c077095e 0xa443b780550a02 0x1cc03b84af12c2)) (q (w 0xd041c08232841f 0x1b944f3898d0d96 0x1c9c389850110a2 0xd0c0a642918eca) (w 0x231431f414d895e 0xcc4668337119e 0xd641198407107e 0xc442d5814d0d96)))) (q (q (q (w 0x20ec2fb85fb0aca 0x43c148876f0512 0x83c3b2808b0eae 0x1c9c4b0871302fe) (w 0x111c03b84af00e6 0xefc08383bc80e7 0x41e470892a80ef 0x260a087c2191076)) (q (w 0x152c294841303e6 0xb43bd85cd0bae 0xb60ce810d089e 0x85410b81fd0409) (w 0x5fe25586e4829b 0x7ce27e822b0031 0x1c04395893f0eb5 0x13ec08084f8840b))) (q (q (w 0x8561a98072841f 0x1cca10bc2230f79 0x44638f86d70222 0x1ca148c30f00e5) (w 0x1ca157c50b12fe 0xc9c05a42b1835e 0xad609d87a70202 0x62a166c2a712f1)) (q (w 0x11e400c418b9322 0x11543f542fd88ee 0xf0c4448862866f 0xa143e988f28673) (w 0x11c45789ee850b 0xa161428072808f 0x94c12680f312c5 0xea623886f88703))))) (q (q (q (q (w 0xf4e039835307f9 0x144a201c93100e5 0xdb2204c4c303d6 0x11a21b6c9ed0956) (w 0x21c4a2441d86a6 0x9ae080826a8853 0x18da21ec35700e5 0x1eca21fc4dd071a)) (q (w 0x159444a877301de 0x1e1c4dc891d0bee 0x1cb44c687190a02 0x111e3c280ef8646) (w 0x25d41da88750f75 0xed63c387730e06 0xe4c1cc80b90eb9 0x1e1c38181c9076a))) (q (q (w 0x1bac44188190a02 0x1e14223874f107e 0x2e64e2872d112a 0x7b41ac87fb0181) (w 0x1543ae40b98172 0x25544b784ea876b 0x111e04386b703be 0x115e35b82db09b5)) (q (w 0x11c610381a309b5 0xc8c1ca83b51371 0x37c0b4804a876b 0x93e16d824f049a) (w 0x1b520c3c187141d 0x1c1c3a986ef0436 0x43a23ac78d0e3a 0x1b34394810f833a)))) (q (q (q (w 0x1dcc38a87590dce 0x1b842e0872288ef 0x1be43a9874b0e1e 0x1b740e786f488f3) (w 0x3c223fc64f0d86 0x43436a40f1867a 0x26dc3ac44978e62 0x2e436844a98dc6)) (q (w 0x1d841ca8752898b 0x13fe316828489df 0x2b2104c3e30411 0xabc08f40ad867a) (w 0x5261578148823f 0x4aa19cc33d0671 0x140427d412b8a7a 0x14c09b88608a17))) (q (q (w 0x6743ec80d3074a 0x10d411040d387e2 0x28e4248810b1306 0x22442d58529024a) (w 0x17e42fd85fd10e2 0x185c32a84e50bee 0x1b6c1f8819d046e 0x4fa092c71908aa)) (q (w 0x208c01a83fb04fe 0x14044d34137869a 0x67e0cf871e8443 0x22a0aac39902a9) (w 0x1940a24007800e 0xd64203829d0352 0x28520a2c1ef0066 0x9b4090814503d2)))))) (q (q (q (q (q (w 0x1c64389815b109a 0xabc0aa85f710e2 0x1c5438f80070e22 0x55615789a6828b) (w 0x15620adc3570985 0x227437941a986b2 0x113c38984250db6 0xeda0f7c70b0e2e)) (q (w 0x1c7c22a8145828a 0x1c6438a8a1d0e3a 0x1c3c3ef86f2853b 0xa74360812503d2) (w 0x159450b87130e16 0x1c6422a84e50bee 0x49638f83990e2a 0xd4c14ec4c70c31))) (q (q (w 0x21c4092850d0c6a 0x285c1cc84e50bee 0x1c6422a871307c6 0x1c7c38a8a1d0e3a) (w 0x1c3c0f483b6824b 0x1c6422a86c1067a 0x115450b81450e3e 0x287438e81250e32)) (q (w 0xa720a2c71f0e2a 0x143431a85f710e2 0xcd41cc814509ca 0x1c4c1f18a17024a) (w 0x1c7438f871908aa 0x1b02092c715143a 0xedc00381e907de 0x13fc38587150de6)))) (q (q (q (w 0x1c4438a8455142e 0x1c6450e871d024a 0x49638981550e3e 0x285a0a2c1550e25) (w 0x214a0aac125144a 0x269c05ec43f017a 0x1c5438c81ef0e26 0x4941108155142e)) (q (w 0x262a0aac1450e26 0x28a40aa41ef904a 0x4943898221142e 0x1bca0aac895024b) (w 0x834110c70f0776 0x121c0928139006a 0x7a4110429d8d82 0x554360829d0db6))) (q (q (w 0x18920aac2910e1a 0x1c34092822183c2 0x5560aa870b0522 0x140414ec3530aad) (w 0x15438883790e3a 0xd5e148870d024a 0x5561ab81550e3d 0x55438c82f10249)) (q (w 0xd5e312812482ab 0x67e1dd80f1033d 0x121c0cf820d0e1d 0x5563608155024a) (w 0x1bcc0aa81450e31 0xd5c0f0870b11aa 0x4960398125112a 0x4fc01a81eb1299))))) (q (q (q (q (w 0x1b2a09fc34d04fe 0x1ce20a2c6cf0856 0x1d220aac73d0856 0x109a0cfc74d0856) (w 0x79c26483510a4e 0xd5e25884c906a2 0x2a1dbca03084d 0x21d42a343ef889a)) (q (w 0xb4427b890e886b 0x10ac3b8443f855e 0xe8c00c442b8eca 0x20140cf43a3874e) (w 0xd441fb87e5087e 0x51421384c9094a 0xfdc28381250a46 0x109c26484a506a2))) (q (q (w 0x243c1dd897c887f 0x5144b087e511d2 0x12941a883f705a2 0x131e264829f084e) (w 0x12941a883f70a45 0x10fc26384270992 0xfdc0f3815a898f 0x12941a88073084e)) (q (w 0x21140cf415b8992 0xb440ad81450776 0x1444487843f053e 0x12941a883f7098e) (w 0x5120adc4270992 0x71c0f384cd06fa 0x139c2fe852908b2 0x12941a882d1043e)))) (q (q (q (w 0x1324213846b053e 0x243a0adc15b089a 0x12941a8815b076e 0xdf6215815b8992) (w 0x109a1dbc26d0659 0x1324252835101ba 0x12ac3b3442b80e6 0x5161ab8144887f)) (q (w 0xb421abc1e30851 0x243c14f819f0776 0x12b40aa89870856 0x13242528351084e) (w 0x16943fa8a08833f 0xefa0adc42b02b6 0x261c14f815b0996 0x13242528351084e))) (q (q (w 0xe4c1a9827a82b7 0x67c0ad839904fa 0x294215890f021a 0x12b40aa8987053e) (w 0x13242528351084e 0xdf42be843e82b7 0x434266842b121e 0x243c16881ad0396)) (q (w 0x5520cfc4c90856 0x67c14f89870686 0x1324252835102b6 0x12941a88145084e) (w 0x21fc1f441458992 0x1c42f8848e82ab 0x1c6372872713ce 0x229a0adc2af0461)))))))) (q (q (q (q (q (q (q (w 0x1c1c3bb86ef0ab6 0x1f043dd419f8e62 0x8c622888d6835b 0x1dfa12dc25b0eed) (w 0x9ee3bb8785089e 0xfec13d844f1325 0x3041fd827b087e 0x6160c2877884fb)) (q (w 0x61214fc17f0ddd 0x1da2168c78707f6 0xdf63b28767089e 0x3b21dfc8290af5) (w 0x5a41c040ed812a 0x1cea1f4c4eb0082 0x1f5c11343918722 0x31c0498536884f))) (q (q (w 0x15b4213816f0f42 0x16a42ba8573060a 0x114c086819d1306 0x1d6436686ff0dce) (w 0x1dc431786a70cda 0xa1c38043058ee6 0xa1e22786e90d9e 0xf44136864700b9)) (q (w 0x1aa409385670f7e 0xc1414386eb0e06 0xb540b684dd06e6 0xd403989550846) (w 0xa141f08407069a 0x4941d682110726 0xebc11481710a02 0x9f4226850b10ca)))) (q (q (q (w 0x1ca216ac3fb05a2 0xc16396872b089e 0xc14280888305a9 0x142c43283af0452) (w 0xfec168827d089a 0xa1e441828685ab 0x2d4285823700c5 0x1404107886505aa)) (q (w 0xb56168844d04fa 0x1adc155862107d1 0xa1408f81e50932 0xb4416a83050a02) (w 0x1d6a08fc3fb04fa 0xe1213ec75d08a2 0x50c08fc11f07f6 0xb5608f88be85a3))) (q (q (w 0x1d344c181e90dd1 0x1eb42fe83bb0a52 0xb5422282050e02 0xb44481807309c2) (w 0x2412102c451050a 0x1144102877f0956 0x832168c9c5040b 0x1d3c1d6c1e9006a)) (q (w 0xe141a1833d13b6 0xd0e10284c50172 0x8141c280b90759 0x13140a181948173) (w 0xdd41cc83430e32 0xa1413e80b913b6 0x8141688785023e 0xeec0a189028173))))) (q (q (q (q (w 0x1e1438180b90e9e 0x47c10284c505a2 0xc9c40280b48173 0x1404432820f0286) (w 0x1e1c226811f0182 0x12ac1be41958172 0x1d2c03a87b8840b 0x7ac37f83af0dce)) (q (w 0x142c10888650452 0x1b3402a8759038e 0xc9c1a680b480eb 0x219425f820f00ea) (w 0x9ec28084bd089a 0x6540c28205023e 0x140425e843d0172 0x614102827b023e))) (q (q (w 0x148a03ac0b9032a 0x81408f827b0a02 0x9f605c8195030a 0xd4c1c883750531) (w 0x47c28084bd060a 0x81413d88650726 0x61402a875b089a 0x1d4227827d0172)) (q (w 0x47c3a68143032a 0x1d4227820504f6 0x794143427d832a 0xebc0928229060a) (w 0x12fc108807504fa 0x9ec28088650a16 0x47c2268185040a 0x12f203ac1950172)))) (q (q (q (w 0x113442241858a02 0xc22102c075023e 0x1cc213dc0970396 0x225440386d501e2) (w 0x9f63b08707015e 0xa84121816104c1 0x16c4250852904f6 0x166c1bd83770602)) (q (w 0x3c419c819d0b26 0x125c37784a3028e 0x225449888d50daa 0x1db435a867b0c7a) (w 0x1cc431281c706a6 0x9f414e85090e0e 0x1e3408f807513c2 0x81427787610172))) (q (q (w 0x5860ca877f08a6 0x225436b833d0221 0x47c3b181430223 0x65610280750172) (w 0x142c08082f90169 0x5840ca810190ca 0x113408f8075040a 0x154142878c82c3)) (q (w 0x1ca0b0c0b902c2 0x132403a8513053a 0x1bf20cac161046e 0x1d5c121c6cb01e2) (w 0x1540b0839d0956 0x6f20cac2d5032a 0x1cc14e89c70a12 0x5840ca80750172)))))) (q (q (q (q (q (w 0x656102897b02c3 0x1d540ca81010ea5 0x2e408f844d02c2 0x44203ac20500ea) (w 0x83205cc7550ec6 0x50c05c880b11aa 0x92408940b9850a 0x81c126825301e6)) (q (w 0x1e8a079c50d03c2 0x2e204ac0950122 0xb205cc74507f6 0x1ccc0ea876f084a) (w 0x1b5c3c383eb0f02 0x1bc41a982ef024a 0x1d1405c87790772 0x109444e87088203))) (q (q (w 0x6a43c387330ede 0x4463bc878100ea 0x40408883b90de1 0x2e614889cd0172) (w 0x2732080c1550921 0xd4c4a580b9051e 0x1e1a05cc1e100e6 0x1e1a088c2af1306)) (q (w 0x79c017852710da 0x161404f8531014a 0x22e4198827301fe 0x17412a8323069a) (w 0xbe13687090392 0x149c077820901a5 0x7241ac81e708d2 0x1b5c08883a081a7)))) (q (q (q (w 0xba4017875501a6 0x15dc08d83d110ee 0x159444888170f7e 0xb4c09381c90ace) (w 0x2e439987090902 0x190433f877907ce 0xbe3b786f10d72 0xfec05cc9dd00b9)) (q (w 0x86c3a7402f805e 0x34e37586d10e06 0x1bd439489070019 0xbac3a7400d8dba) (w 0x3be368872d0e06 0x137a071c0e301f9 0x5c07c41118706 0x4aa07cc4c9040e))) (q (q (w 0xef2048c10b0122 0x1a8a089c303072e 0xbe4135411b8956 0x19dc31c87a2823f) (w 0xbe1dc802e8257 0x129c35841559392 0x656132831c82c3 0x14401b84a70a69)) (q (w 0xe401d804d009e 0x6f625586b48353 0x1ac2102c4af0d2d 0x14d2104c1a907f6) (w 0x13c0288037037a 0x6f601c803b009a 0x1e7a124c2af02c1 0xe6410c83c1124a))))) (q (q (q (q (w 0x136c1b98501005e 0x1a3c035806f09be 0x904109868a849b 0x108c24985d70a52) (w 0x1b4035806f049a 0x15c497424d8d1e 0x15e409e88910282 0x82403680690aee)) (q (w 0x7ec126848280af 0x15c12082350432 0xfc4036806b0d1e 0x50c34982490d5a) (w 0x15e10484a70d62 0x1a4c02b81c90d15 0x82425386b10286 0x40202bc1bd0d46))) (q (q (w 0x21dc345406988aa 0xfac49785cf10e2 0xabc3568455027b 0x15c359811b0d6a) (w 0xe402880370076 0x1ab20a0c04d009e 0x15c35982af027a 0xe402880370076)) (q (w 0x46c35a804d009e 0x1d428080bc827b 0x50435c813d055e 0x1062104c11b0d6a) (w 0x16a421181090f8a 0xe4c104869706ea 0x4f4226807510ca 0xfac036806b00de)))) (q (q (q (w 0x15c35982af0d5a 0xe402880370076 0x154241804d009e 0x1ad40a086b90a02) (w 0x15e35181610236 0x1cc0d486250d61 0x15c0f2868680d7 0x1ae03581a90d62)) (q (w 0xe40f482050a69 0x13c026803b006e 0x1a1c0d486b100a2 0x1bc034410980ae) (w 0xec03586b300da 0x13c01c8051006e 0x1a6084869b009a 0x1acc03483e30d45))) (q (q (w 0x14401b803b00d6 0x1ab4026804f0072 0xde0d486b1055e 0xdc35c85011451) (w 0x6a435880570d0e 0xeec345403780e6 0x1a7c27f86930906 0x1a6c0d486b1006e)) (q (w 0x1c34140398212 0x1ac401b869f0072 0x1e0de806b0352 0x1c007852f0061) (w 0xc62c582ac801f 0xde3ae82af0ebd 0x143c01cc63500e5 0x13625386688077))))))) (q (q (q (q (q (q (w 0xabc027c4ab0cf5 0x12ac33440518ce6 0x9419440578cf6 0x19fc034c39b0042) (w 0x11541ea406b80aa 0x492036c023004a 0x19fc0118021038a 0x166c250865100aa)) (q (w 0xf8c334406b80d6 0x4261f2866880df 0x1ac026c04d0ced 0xe54122832880d7) (w 0x19940118021004a 0xabc02b411b80d6 0x165c3df806d0ce6 0x1994010839f0652))) (q (q (w 0x19da035c02500d6 0x46c035806d8212 0x1b6036811a80d7 0xf9c33988a30c99) (w 0x1b408d866907c6 0x141c03786728213 0x1ac33f806d0212 0x1404027406b8236)) (q (w 0x223c32a404f8cd2 0x1efc28685f90cb2 0x12ac22a884d0cf6 0x13c33f86690046) (w 0x13e026866900a2 0x16fc25081c30ca1 0x20241f081c70a7a 0x8c010807311d2)))) (q (q (q (w 0x134027806b0cc2 0xfec4fa813e8047 0x8c44a866c809f 0xabc011866d026e) (w 0x12b433d405180ae 0x72c19e80b080af 0x7e00f8021021a 0x194400f88950c91)) (q (w 0x14433080230cda 0x143402b401f8a8a 0x189432e801f0cb2 0x19b41fd81e10fe6) (w 0x7e00f86590046 0x29c02880690cc1 0xe541944023803e 0x8c33f80550cca))) (q (q (w 0x1443308021004a 0x11c200fc01f014e 0x7c02640218a0a 0x8e0438194803f) (w 0x5a402d402580ba 0xd54011404d84a6 0x146039802380ba 0x81c02d804d017d)) (q (w 0x15e2b58072809b 0x154103850501c5 0xebc40e89aa80b7 0x257a02bc0570962) (w 0x1c1422a81270446 0x1e0c3ba86ed0f16 0x66c3a740698f2a 0x73c0bf406b898a))))) (q (q (q (q (w 0x27bc145892080db 0x1c29d406f8706 0x2fe00387a48163 0x38e00f80070fad) (w 0x1472084c0070a31 0x1c28f411b800e 0xfe003803e827b 0x14e003801f00a5)) (q (w 0x4fe00f80070a7d 0x50600f80070f41 0x120b0c01f0a2d 0x7c28d4005803e) (w 0x66e00f88c8832b 0x6a6003801f11b9 0x6f600f80070449 0x8720c9c01f0325))) (q (q (w 0x15420e2c007003e 0x1ed20f2c01f000e 0xc1a102c01f000e 0xe92104c01f000e) (w 0x7c03b421d803e 0x53600f814c80ef 0xb320b7c00702dd 0x252112c007003e)) (q (w 0x24200fc01f000e 0x1c0954091800e 0x2560298108800f 0x4ae3b482af0ed9) (w 0x4fa11ac4f30e95 0xfc018413f800a 0x9161dd87268063 0x26c41ca80550ebd)))) (q (q (q (w 0x4cc3be42498ea2 0x1b2c19f87488267 0x4ce03a8132849b 0x114129c26500b9) (w 0x14541c184b101f2 0x1cc4e880550962 0x26c12b813e808b 0x1d244a782df013a)) (q (w 0x4840c783a30032 0x8bc0e6881f12e6 0x103c0a781510dfa 0xc442a981f90296) (w 0x24742fb85f50aca 0x1d9c19a87131202 0xa6c24e826f0e4e 0x11422180bb086e))) (q (q (w 0x18ac3b789d109a6 0xe4c48a8055094e 0xe0c1b780c306d2 0x129c3ab80730546) (w 0x23bc48e40459346 0x1c4c393890103ee 0x30c3b782070137 0xda41b781fb0726)) (q (w 0x17c02a83830222 0xa8c03989a3008a 0xefc11e4045894e 0xc04365810d03b2) (w 0xc7c16e8335010e 0x9a425380730632 0x7ec4f782a300e6 0x129c26f82070e4e)))))) (q (q (q (q (q (w 0x3e61348922813b 0x27209fc3550641 0x129c26f82070682 0x27407c86a0813b) (w 0xd6c253807313de 0x122c47a409d808a 0xf0c11e824102de 0x20ac2d58529096a)) (q (w 0x20ec2fb85fb0bfa 0x1c9c48081d9021a 0xa9c25387130c56 0x38a0b7c045054a) (w 0x11404d81f506ba 0x15b42a989010c56 0x1c4c393891d0bea 0x2640b0409b894e))) (q (q (w 0x7e40a7815100a6 0x1ca04cc1090352 0x54400f418f910a 0x17d42a58413029e) (w 0xaa4153885b0016 0x126c3b3876913f2 0x224365824d00ce 0x18ac0228073010e)) (q (w 0x138425387490846 0x93400f800a8353 0x7e3a4862b0d96 0x5842a1808300f9) (w 0xdec084813d0132 0x5441ae801f014a 0x12420980e3029e 0x17d42a9856d0a96)))) (q (q (q (w 0x1da44fc885b0bee 0x108c3158073061e 0x129c3898749013a 0xa9c154840b09c2) (w 0x14a00fc045054a 0x8140e682630252 0x154c04c86fd018e 0x17dc2fa81090aca)) (q (w 0x1e4441d81fd0872 0x33c39389010136 0xa9400f849b035e 0x11403982a9054e) (w 0x1c4c3a4809d0c56 0xcea00fc4e1094e 0xd74024c0e7020a 0x5740fb40538186))) (q (q (w 0x154c2d5805303f2 0x6f44ac85f50bf6 0xab42c5856f007e 0x1bf201fc0cf008a) (w 0x122029c7130cc6 0x11416389190186 0x15b426980670e92 0x14c2fd85ab0bea)) (q (w 0x6a400f876710a6 0x126253809d0e26 0x1d2412b87910649 0x12cc246407d894e) (w 0xb9c17282e1064a 0x2244024807d007e 0x14c2fb85f90622 0x10dc03384d30ed2))))) (q (q (q (q (w 0x6a400f876710a6 0x1d2404e84230c56 0xd1200fc4a70e26 0x1e4425380730046) (w 0x12c400f89c90d6e 0x68c179401f894e 0x7a024c4b5007f 0x1141ad84a70d42)) (q (w 0x1cc07c865e803f 0x1efc1db852a80a7 0x192c25a407d8bc6 0x224033876700fa) (w 0x15ac18d87650f26 0x76404e8769068e 0x1cc00f899d0d96 0xa2203ec4a70726))) (q (q (w 0x129c26e807d0a06 0x7c029804506b6 0xc6a029c4a70e4e 0x126c044807d868e) (w 0x192c0b7876e8107 0x27421b89950ece 0x1cc00f899d0d96 0x12d204cc4a700a6)) (q (w 0x764325810d134a 0x20ac2d585290d96 0x11842fb85fb0bfa 0x7c4ce876f043e) (w 0x1da437e805300e6 0x26e25387270132 0x265c13f847d065d 0x66a052c3e10f2a)))) (q (q (q (w 0x8f4120809302be 0x14a40e0817b0786 0x179c44887b10b56 0xdec2f185db0bca) (w 0x1b9405285df096a 0x18ac258807302ce 0x434253876903b2 0x26404d864b0b12)) (q (w 0x11439380530dfa 0x2674365809d0846 0x14e2538073003e 0x1adc3b782230e25) (w 0x20ac0244099894e 0x13a430485f70eca 0x1b2c25881d30132 0x1dbc3b48073133a))) (q (q (w 0x129c37e84a70d6e 0x1cc4ce82890c96 0x14c0d784a70d6e 0xd6c039809d003e) (w 0x192c434401f808a 0x16ac1a780498d96 0x1c9c389891d0bf6 0x26543b782890562)) (q (w 0x7c1b9804506b6 0x122029c4a700e6 0x1cc2fd85ab0046 0x2f43b34049894e) (w 0x1cc270885b0a2a 0x26625387690962 0x177c04dc0a505e5 0x2644e480510d96))))))))) (q (q (q (q (q (q (q (q (w 0x1da425880730092 0x22e2024c4a70e4e 0x1241c98073068e 0x266029801f06e6) (w 0x13f419981a7013d 0xa242828605088e 0xdf40f2409d8726 0x1c4c25a85db00ae)) (q (w 0x5a43258381038e 0x1f6c22387670846 0x12c428285d90136 0x197c27583730c56) (w 0xd6c04e87690716 0x1da02bc073094e 0x1fd42d5817d0216 0x1e5203bc5db0bca))) (q (q (w 0x1bf40e984b50f9e 0x192c03b86cb0962 0x1da431580730d96 0x15c3b7834f094e) (w 0xd6c0298099013a 0x13ac0ac8373008a 0x14e2538073003e 0x1bf41798867028d)) (q (w 0x5a41c081c703ba 0x1b2c25885050fb6 0x12242d3819680af 0x74c0058311096a) (w 0x1dc37e8097028e 0x14436580570ede 0xdcc31582b10ed2 0x13ac0ac838b0cbe)))) (q (q (q (w 0x1141ad86a10e92 0x7c25380530f22 0xdcc121405780e6 0x1c9c02980450e92) (w 0x8c253801f00ae 0x1294253876d00e6 0x116455830c803f 0x128c0f381e10182)) (q (w 0xd4c1f083fd0986 0x14e00f878900e6 0x3043778353048d 0x1cc3b683e307ce) (w 0x7c3c480530eee 0x24fc43a881e80a7 0xb8408d820880af 0x130a03bc681058a))) (q (q (w 0x2661f0807306a6 0x3c401780550ead 0x49204dc727048a 0x1dbc2b5839313c6) (w 0x26c3a488e90a0e 0x1b9437e807305e2 0x79c36581e10e4e 0x15dc1f9409d8956)) (q (w 0x261c3b7881f0aca 0x1cc04e8765024e 0x71c37286fd07c2 0x79c36581e10e4e) (w 0x27e25589ab0132 0x144c02a86290135 0x12f409b809b92fa 0x1da41f583530eca))))) (q (q (q (q (w 0x7840f386cb013e 0xf8403986e50132 0x26625586fd1356 0x1cc02989ab1262) (w 0x27e12286fc80a7 0x1fe43b781e709e2 0x1d2410a81850986 0xf840a184c90256)) (q (w 0xfc41dd86d8814b 0xed419e80d281cf 0xfc43a740d381ce 0x13c426240e78dc2) (w 0x79c12880e701a6 0x61426187f9005e 0x4941f08143055e 0x2960398353014a))) (q (q (w 0x34e37583e70ee5 0x34e06983f10c61 0x34c09582ed0dc9 0x4dc10c83c90342) (w 0x140412881c7005e 0x23a40f4880b1032 0xabc0a18125014a 0x29626483e100e6)) (q (w 0x39e3f680ff082d 0x121c31387950ad6 0x3fe03980a507c2 0x39e2b5827f01cd) (w 0x94c18e410580e6 0x8f2085c0730213 0x16ac294807701a2 0x17ec2fe812f06c2)))) (q (q (q (w 0x200423080570ada 0x56438283670396 0xdcc1c184eb0ebe 0x1cbc08689950c72) (w 0x9c436987830a1e 0x27ba03bc01f00e6 0x22424d807701f2 0x1e0c03983470216)) (q (w 0x21643af4077803e 0x25fa068c3930732 0x1e0c15180d100ee 0x4143ba801f00e6) (w 0x416029801f07c2 0x1bb41f380e70ee9 0x27243b583e1020a 0x7c07f8783132a))) (q (q (w 0x39e02980a500e6 0x1cc23881af0f29 0x25c38240ff814a 0x4cc3218203020b) (w 0xa436980ff0a1e 0x3fe05284e10ea2 0x3fc17981af0f05 0x3fe03980a506b6)) (q (w 0x2ec3c1803f0f29 0x81c05280730222 0x106404b83ee807f 0x68c38286d30c86) (w 0x1e0c3ca82f30052 0xfc3af80ff0076 0x7c07387510546 0x1b4a01dc053014a)))))) (q (q (q (q (q (w 0x1cbc38280510776 0xeec382403f814a 0xfc3a840bb803e 0x14c052803b01ce) (w 0x9a4231403b803e 0x1b4a01fc38b0882 0xdcc028870501e2 0x7140d540ff8e5e)) (q (w 0x166c17085410942 0x190c08681470672 0x25c39781cb0492 0x44600f87510da6) (w 0x8407f8705110a 0x1e0c3ca865705e6 0x1e2c02a89950ebe 0x29407387510076))) (q (q (w 0xee029801f00e6 0x2d400c818d09f9 0x27bc18b863280a7 0x26ac15180b90346) (w 0x97a052c07300ba 0x3fe14180e784ca 0x2b4397412980e6 0x1b4c0948751014a)) (q (w 0xa8c039807f010e 0x7c382871b00ba 0x51c01186d2814b 0x1ffc3c580550ebe) (w 0x15a42b285390bee 0x1c1438d8073114a 0x77405c40ad838e 0x7c09080ad0e5e)))) (q (q (q (w 0x2b407f8750815b 0xa8c03980a50376 0x26ac32f801f00ba 0x29413c83da814b) (w 0x99c31940a580ba 0x2b602e82a300e6 0xa6c02383f50a29 0x9644b783d70096)) (q (w 0x1cc18f89ef0616 0x47405c40478cbe 0xa8c039804709d6 0x2940dc81b100ba) (w 0x2e2023c9ab015a 0x6e40d8838d06e2 0x1cc02380ad014a 0x68c00d40ff9356))) (q (q (w 0x29402380ff13de 0x402023c9ab015a 0xf640fe844d043a 0x484091801d033a) (w 0x182c36186c90d7a 0x11a00ec217037e 0xed43a740478806 0x11e02380b8814b)) (q (w 0x1b2a056c4e5005d 0x26e25586fd0136 0x26ac07fc3fb008d 0x3fc08286d28203) (w 0xe0c5164105803e 0x17643be411d80e6 0x86c0bc878b044a 0x13ac0ac8639039e))))) (q (q (q (q (w 0x166c250885d0e5e 0x15b41b080c71236 0x1cc12481470b26 0x48e1b98323003e) (w 0x48c37680210a41 0x1b4c124885d0e5e 0x1c143af871b0646 0x1adc2904123803e)) (q (w 0x1cbc124885c8253 0x47438281230252 0x1b4c15181010e36 0x414191801f01fe) (w 0x40607f83230c86 0x7c08087cf0ea1 0x266207fc07301fe 0x9407f410183c6))) (q (q (w 0x68c26f402580e6 0x92c01240ff840e 0xc7c4a48122820b 0xcd402380730526) (w 0x1c1404b89ab004a 0x7c3a881050da6 0xc54319805c820b 0x941518073020a)) (q (w 0x960128073068e 0x3cc054816909d5 0x11c1fd80248153 0x11e129831e804b) (w 0x1cc1c182a3139e 0x18443be40f39356 0x41643b88e5089a 0x17e40d788810f05)))) (q (q (q (w 0x41402b87bf0e5e 0xec15180730732 0x1dd409380f30ebe 0xfa2082c01f004a) (w 0x1adc28287dd0366 0x48e03989ab010e 0x4a625085550e35 0x21dc051844d0c21)) (q (w 0x1cbc09485bf0147 0x4143c589950246 0x1cc04386d3039e 0x1c14093803b0546) (w 0x943ba89ab0dda 0xa8c0514105803e 0x943ba81270076 0x4a42df40a3803e))) (q (q (w 0x15c3c589950146 0x3cc3af80730392 0x1dd44d58705024e 0x1a091c01f004a) (w 0x70c0a880eb011e 0x71c38d814f0f76 0xa9c22786d30826 0x111c211896f0552)) (q (w 0x1cc28287dd0c76 0x1e2a003c127003e 0x12842fc800708de 0x16dc2df87bf0a96) (w 0x1cbc0d787830146 0x1dd403981050246 0x26ac079875f004a 0x1e00f87050dda))))))) (q (q (q (q (q (q (w 0xa8c03980d109c9 0x1efc2fc89ab003e 0x49c3b58455109a 0x28e00f80250eea) (w 0x21c41e285cf1375 0x1dd401d88770572 0x7c382876b004a 0x7c43294105833a)) (q (w 0x134c033818f0112 0x113c3be80bd0832 0x1adc3978105089a 0x1c1415180a30f16) (w 0x7c01287750dda 0x1cc4d5800709d6 0x1cbc23f80568147 0x26540d7878b031e))) (q (q (w 0x1c27580a30f06 0x1dd40398705024e 0x26ac079875f004a 0xfa2003c01f0dda) (w 0x39c02e4057888e 0x9b415180a380e6 0x13942fb88710c0e 0x1154079875f0732)) (q (w 0x943ba878b0ed6 0x7c38240e7803e 0x4e403989230222 0x9cc0478970820b) (w 0x46c09e8581000a 0x1cc1298104800b 0x7c00380f30ebe 0x314489823c811f)))) (q (q (q (w 0x25442db410583fe 0x414002812d02a2 0x72c078871b0426 0xaa415382a5089e) (w 0x19c0ac877d0e0a 0x23c1b9838d09d6 0xec03986d3021a 0x1d7c01287750c72)) (q (w 0x1cbc3b589ab01e6 0x13ac4424067803e 0x19c04381e312de 0x19e00389ab00e6) (w 0x15e35b850500ad 0x26ac039806703ba 0x402033c0e7000e 0x23e04384eb09aa))) (q (q (w 0x19c4aa8007110a 0x1642080c0731356 0x137c4f781fb01f2 0x1f7408080f300e6) (w 0x7c4d580e700ce 0x17413b825e8223 0x1cc1a3810b062e 0xdcc38280f10ea2)) (q (w 0x1cbc08086d30222 0xa8c07380670fba 0x26ac00f80f30ebe 0x2ec03b875080cf) (w 0x1cbc1cc80510da6 0x26544bf81af0f16 0x26ac00380670f06 0x1d7c012877500e6))))) (q (q (q (q (w 0x1f42003c01f01e6 0x213c107401f83de 0x52428082af00a6 0x14342ca80a880a7) (w 0x1cc1a982ee80cf 0x1ebc05f86d880ef 0x109417f801301ae 0x277c169847f01ea)) (q (w 0x1ba2054c125005e 0x1d6c39586cf021e 0x1aa4092802f0152 0xf341e782e504ae) (w 0x21c4498802308ee 0x28c42fb85b30aca 0xec039876300ee 0xa141578075004a))) (q (q (w 0x35a054c007005e 0x11fc4ef80f505fe 0x17dc2b2858f05a6 0xcc41c9808d1426) (w 0x1d41e6826d065a 0x11dc09280730692 0xe6413a40bb805e 0x1efc2fc84e509ce)) (q (w 0x13d401780750176 0x7a414280250076 0x1cc054834905de 0x1cc0118007055e) (w 0x1b8c01686c88153 0x79205dc7590eb6 0x217c01685cb0c16 0xc04080aa805b)))) (q (q (q (w 0x89400285430126 0x1514082800f027a 0x1b640f2810d0426 0xa94016860f0d7a) (w 0x1cc18782a9054e 0x227438040038076 0xe00187670dd2 0x1dc44b381e50b95)) (q (w 0x2ec00187650c5e 0x38c20940038076 0x21dc2db856d0a96 0x1bd430e87290dba) (w 0x1603987250c36 0x1c0c375855b0f65 0x14001800f8ee6 0x13741b984eb02b2))) (q (q (w 0x220c092842302da 0x1d401d82ef12aa 0x71c1a48323050a 0x7a415783931012) (w 0x7c1d78171004a 0x2a403980070a02 0x1cc03387dc8007 0x522002c0070152)) (q (w 0xc016c05300c6 0x1401280070152 0x160d682bc8007 0x15bc0ca803d0559) (w 0x46406480c70282 0x7dc172825702ee 0x154c1e783cd03ea 0xec2fb85f510e2)))))) (q (q (q (q (q (w 0x260c49886e6807b 0x18e36685fd0a52 0x20ec1a4811d0eb1 0xabc39480630836) (w 0x35a031c12500e6 0x11fc00684ed13ae 0x7a41a48331011a 0xbc0928985055e)) (q (w 0x3603980bd0a02 0x3b40fe80910015 0x1b84335803d067a 0x2244372860f0dc6) (w 0xb942fd85ab0bf2 0x17dc43883cd04ae 0x14a44c1810d0076 0x24c422a84e70bfa))) (q (q (w 0x343b181250816 0xec43883cd04da 0x17dc2b285fd0a52 0x2614031845509ce) (w 0x1404012802f0546 0x1cc0038003017a 0x19ac0fe80308103 0x1b2c305803d1236)) (q (w 0x102c3b180810d92 0x22442fa856d024a 0x3412b82e50bf2 0xec43883cd04da) (w 0x17dc2b285fd0a52 0x2614031845509ce 0x2f4280802f0546 0x94003800300e6)))) (q (q (q (w 0x1cc1a9811c8063 0x1b0c0a386f4807b 0xf401887250e46 0x14a41888565001a) (w 0x21c41e6826d0bfa 0x115401d84e70bee 0xa8c012898500c6 0xc05e8501005e)) (q (w 0xa52006c00700e6 0x261405e81250a02 0x1c001800d00e6 0xec498800e801b) (w 0x340928025130a 0x1c0398003055e 0xe4c4c589b88063 0x17dc2b28a0c807b))) (q (q (w 0x1bac0ea803d123a 0x131413683cb1262 0x261439681250432 0xbc01287730062) (w 0xabc00680bd0a02 0xc600380730006 0x1efc1e881270e05 0x100c37586a90ace)) (q (w 0xec00687730062 0xc4c282af004a 0xe028800700e6 0x674006c201044d) (w 0x8dc09c8125001e 0x1134092819f0296 0x9401d82a30832 0xc00382370272))))) (q (q (q (q (w 0xb6445682fa801f 0x594225800d01b6 0x1cc0a5800f024a 0x674003813900a2) (w 0x492006c0030182 0x108c255862900b2 0x22742268420801f 0x154211800f0eda)) (q (w 0x10c40938337005e 0x3040068239083e 0xc00380250546 0x1194017400d80a2) (w 0x49c3dd881f0422 0xf4413680a2801f 0x49c00785670f7e 0x9401d82a30472))) (q (q (w 0x1442188003000e 0x156c40f400d801a 0x8e4093802f06da 0x9401d8073130e) (w 0x1442188003000e 0x16d443b400f801a 0x1d4060823913c2 0x9401d800d001e)) (q (w 0x8e2006c003000e 0x2b2007c003004a 0xd4c3e88a230726 0x70c04680970ea6) (w 0x1cc36a8731039e 0x22c40fd8a368063 0x33c26787d11016 0x25c0c9837f12fa)))) (q (q (q (w 0x70c108808d01d6 0x1c9c0e781e10f76 0x66401884ab0d96 0x2784009848f0322) (w 0x34028800300e6 0x16dc2f685b1024e 0x1efc2fc85bf0942 0x3c43b88710b9e)) (q (w 0x30401d800700ea 0x289c039400f8006 0x6dc04288268027 0x4c28484ab12fa) (w 0x8e400180070076 0x492009c003004a 0x6dc0e787e70446 0xbc11c81270d96))) (q (q (w 0x1c01280130012 0x12ac00780510006 0x4e00684ab0e4e 0xbc12d89430fcd) (w 0x288c12d40318012 0x159c1a987bf10ee 0xc43a980970386 0x1cc43bb81cf024e)) (q (w 0x1cc00780130daa 0xc00380250076 0x1cc2007c00d00a2 0x1ca009c07301ba) (w 0x4c255872701ba 0xc003800d001e 0x1cc498829e801b 0x1e0068003000e)))))))) (q (q (q (q (q (w 0x1c001870713ee 0x161c25580708007 0x1e4f080c102ae 0x1fb41fc846d0655) (w 0x23c2006c9110ad6 0x3e0e7821710ea 0xe2009c1cf0f75 0x6044ea40258a0a)) (q (w 0x13ec27e89d3075e 0x16f429c81470ea2 0x1c1437683eb10ee 0x1d7c0ef81dd0da6) (w 0x1e0c3ba844f00aa 0xc6282824f0efa 0x71c00281dd0dd9 0x1e0c45780fd07d2))) (q (q (w 0x8443be877500aa 0x136c01280310e0a 0x3f2002c50509ba 0x15400288af088e) (w 0x1628284db004a 0xc64238a3b09f9 0x2074018802b02d5 0x3f40b4858d0a0a)) (q (w 0xb6c02a88af0892 0xc401284dd09b6 0x2d2002c505000a 0x4ea018c06500c2) (w 0x12a201cc7a7023e 0x1cda01dc6fb04ea 0x125202cc2e31262 0x3f2030c757055e)))) (q (q (q (w 0x81c026885301be 0x136157850d03c2 0xb5c4c181a10e8d 0xec44a81250d92) (w 0x16437181c9043e 0x1c9401782e30e6e 0x224c41c403b8df6 0x1cdc258803b0a1a)) (q (w 0xee3ab849505c6 0x12c401d80370929 0x2643b0403b8eae 0x16425884d7006e) (w 0x19c026805a806f 0x18405b87610556 0x1ca026c0590076 0x2dc3b08501017a))) (q (q (w 0x2254364403b8076 0xaf410987591306 0x14a42e788710df6 0x10940ce848f0bae) (w 0x1c9403a8125006e 0x1d5c02c86e3009a 0xec3ad80610eba 0x78c03c8356806f)) (q (w 0x1a438d40338066 0x1360ef847a8077 0x15401b839512f5 0x1644df802e80b3) (w 0xbc02a803680b3 0x12e202dc39b072a 0x27422c40618006 0x204a031c3f70866))))) (q (q (q (q (w 0xc33740658a0e 0x4c436a40678a96 0x85435580b303da 0xdc28480090ea6) (w 0x1ddc383812700aa 0x2620386ef07f6 0x49400a8213096d 0x49c24b87310e0e)) (q (w 0x1e140ce83fb0eee 0x2439881c90802 0x2620386ef0e0e 0x49c092823b0029) (w 0x5638387310392 0x16da004c0510011 0x1c1c3bf82bd00ce 0x1ddc20386ef0f0a))) (q (q (w 0x100400489e107f6 0x3c440387308013 0x19e0048055006e 0x24c405c40698e0e) (w 0x4d2038c00900e6 0x2bc03340798306 0x1e1400a86ee80cf 0x12f428487770eda)) (q (w 0x243fc80710012 0xd4c03387528013 0x14436a8009069a 0x1d4a004c0550e0e) (w 0x20dc36a80af00d2 0x24283852d130e 0x1a2438e400980aa 0x49c43b85bf0942)))) (q (q (w 0x14436a8707039e 0x1e143bb83e304b6 0x1bbc004878d0eda 0x28a42038408802b) (w 0x560048353002a 0x11d2033c353116d 0x14436a833d1382 0x1a63a980090272)) (w 0xa72038c43511bd 0x818a26 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1261091464453488645),(1,75),(2,77078356169958568857403512),(3,5111761502069724743879866832453691),(4,140204646015100),(5,4685968440714922221590),(6,132506655056085),(7,314470926080885780479272624153),(8,14228062292),(9,11437445230550092947481),(10,9298280541413661384828),(11,1139539913106489500),(12,13825851550),(13,15906177189),(14,16071280910684689807249513835017712659000539224130946502950967),(15,9445881520548367491285),(16,1148557008704118953),(17,1745049),(18,140204713009345),(19,13909390027611965939753),(20,12953395353),(21,1067480119575584937),(22,77078356174458872433131712),(23,17047691390),(24,14967029935),(25,8154433775210008486041),(26,11275534473),(27,16711893082),(28,1153061708111872231),(29,76775940211579878212829278),(30,76775977105058681796296799),(31,1139543211171750090),(32,15906611389),(33,1720514711740301412),(34,623997044324478266616979849340),(35,14765695124),(36,76473413496160157006807132),(37,13691617436),(38,959372836119806105),(39,1121528264114495681),(40,153),(41,77078356174458872433131726),(42,2089179),(43,9408979018604019720376),(44,136903559979103),(45,16710885463),(46,194),(47,14630723674),(48,572017633064214590),(49,136905372786813),(50,1148554810352263358),(51,136903493353641),(52,1135044009657335849),(53,5050914267209786748025937901084727),(54,756673460700635161),(55,9335110967620485685452),(56,4685864840329158909974),(57,212),(58,136905305702511),(59,16980582593),(60,11476992167),(62,120960709206164),(64,76776087826070366322335936),(65,9335137999114123010261),(69,136904634491092),(71,9482765986102764707993),(74,23576857594774246886965252),(77,636377351706880713214712283261),(79,864760954155098137),(80,14362542231),(82,131955757547615),(83,3383639),(88,255039224581488759049782706180),(90,122609909481630),(92,15571148968),(94,140754468823253),(96,16913399920),(101,9150269673678358126647),(104,76473708635063635065897055),(105,1080990365681262693),(106,696374),(108,136905171460262),(110,136905372639425),(114,126455112474729),(119,93700606421165025199521851),(120,3394610784961766547481),(123,10470252695),(124,120960709206221),(125,14966546581),(127,1139537714083274921),(131,14130498728525377642521),(132,14497259668),(137,12987016785233059709007),(138,16107839691),(139,105563922071704),(141,1769956437951479812),(146,2039866),(149,136897520074852),(153,1080992561953177711),(155,1121528264114495640),(159,990909029164458132),(160,215509513912350),(162,15704498285),(163,1540281106178695193),(166,34155143069421829622292484),(170,2080894),(171,2064438),(173,1121528813802274917),(181,1040454121147400350),(182,1121526613773295805),(185,77682892826165798889537686),(186,1153061708111864023),(191,11275313192),(194,1148557009912398040),(195,1058472919582687407),(196,92367097438265),(197,127558852731048),(208,794832768786544471128739872823),(209,1139541013356355753),(210,139101912703165),(215,139104395894977),(218,136355549347945),(232,105564391546937),(235,529896370861839451000337268756),(237,92369178271801),(249,9445881505703886594222),(258,225328059175747842285173432324),(261,119855291031606),(262,9187559539625948782728),(272,136904701550785),(278,9298239994720813252720),(279,17047224511),(280,13356014728647979868234),(281,11437846109194266902587),(282,11438017271274847535206),(292,136353804124255),(294,963853891261988953),(295,77379997207428838781845688),(305,93701122830846773298651174),(320,1148545463832142019),(322,139104932937947),(324,139652607279199),(326,16107118704),(328,85),(331,8560329700476706226371),(334,140754200355029),(343,16980582641),(346,9445881512852390068416),(351,1139531116745236676),(356,108207716049329909171789894),(361,17047224383),(375,139104932790465),(382,140203773485214),(392,3449175),(403,140754602811584),(418,7896071238245738594392),(423,14430150809),(424,1135043461243666541),(435,1144050657679835199),(440,7527140877967991996564),(446,1080992568865316964),(450,1080992568865448047),(468,14362075190),(469,13614206068893830946841),(472,139652943790294),(473,9372081014211179905148),(477,572004985794387993),(483,15385093524711979917386),(489,16711999657),(494,14765711573),(502,14094456504274576433206),(510,136904701575337),(513,2039977),(525,14094393462682865885246),(526,9372081033454043005112),(540,4685882870672667426838),(541,1085498367852232860),(547,9445881522746786586777),(555,9445881522746249715900),(563,132507192090782),(572,76170813101871429049000022),(575,105564391800889),(589,139104396091548),(592,3547447),(605,76776087826070366322352320),(610,136905304703000),(629,139103053717676),(632,756688307866116120),(660,3547457),(661,13208377722364784074822),(665,130857387475113),(675,1720444882482847799),(677,3416427),(678,3514649),(681,3416379),(682,93700901641088210332770345),(690,3449143),(693,127008492937429),(694,3416411),(705,1153060607593291933),(710,9445737374571684036767),(711,93700385132293735796523067),(725,3514721),(740,1148548761763045568),(748,1148557008972718273),(772,38387859393793702656196664),(793,127007150604483),(801,136353804386393),(805,83571004702809),(815,16980213949),(817,1720444882952609847),(819,210019606847582),(824,1720507014755377246),(828,1720480619295391803),(832,12986931216839401283609),(834,1720444884228071511),(844,210015244632155),(850,1720444883825385534),(852,11438062316067214393456),(855,15772410063),(859,140204712886465),(957,2292184664666115886695801392857120),(967,1736825),(970,136355549855849),(980,1720444884026351671),(983,93700237486283552082018360),(984,3383607),(988,767592345487454656394670039081),(990,11437373172956122243097),(991,3481959),(995,14966522007),(1006,140204713017537),(1008,118211795796118),(1011,4685968424769855873062),(1014,127008023158934),(1016,1724945184716423224),(1018,3383679),(1022,14094393464882962882622),(1023,210015244443713),(1025,210015244476478),(1029,1121523864994226360),(1032,11437274092115052650518),(1038,1148557008704118959),(1053,1720444882751332411),(1059,1153061707843354831),(1061,210015244443710),(1069,1720444884228071518),(1070,28413003779749664155688985),(1082,3137847),(1083,13208364209916567019561),(1084,128657827389637),(1090,14765695129),(1098,16711999641),(1099,128656686538949),(1106,11437274092115052650534),(1107,11437445232199628939305),(1111,131957302050973),(1114,111225344864161881848815657),(1116,14899937495),(1117,38387342839918694712868896),(1126,14363033686),(1128,12618117933655130562585),(1131,13355951676603929239626),(1133,170986944061534),(1135,11437553315291949621270),(1144,14093884491596361588791),(1147,1058467972988494019),(1149,6198790603742216781847),(1156,140754200355031),(1162,120960977551519),(1171,96718751334932021290401817),(1176,16711852201),(1178,10403119255),(1183,1720444882751332407),(1184,131957099700278),(1187,115759332993862430792024089),(1194,140754468831445),(1195,1540281106246066198),(1198,111225344864161332093001769),(1204,1736758),(1206,1139541563380416668),(1214,16913186902),(1215,140754468872405),(1217,11806425149670294888473),(1219,140204444623061),(1220,105563317805113),(1223,17046683769),(1224,15503909063),(1225,15436062822),(1226,140204713058517),(1230,120960709206169),(1231,1540297599121809478),(1237,2064632),(1241,1080993668713291980),(1242,14130714902957698392089),(1246,117656267817055),(1249,16912678936),(1255,120960977551509),(1265,38388006882157006745313305),(1271,139104060408012),(1272,4685981960310769664062),(1273,11585672236972045205530),(1275,1024054),(1278,16643825718),(1283,117656267776058),(1284,14094366441083625267294),(1285,1720507014486941790),(1288,792357796103220107567149604970),(1292,1035933474257100859),(1296,13892804757),(1297,140204444418241),(1306,13355951674954393362506)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2223197 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x2602880090765 0x1bbc00481eb00cd 0x1f1c198400980d2 0xd244c88067865a) (w 0x26004801500a2 0xd4c06e84010089 0x26039800900a2 0x8c200ac04f0975)) (q (w 0x5450540458006 0x56c3b2404f805e 0x216001835e80d3 0x1abc12c81870031) (w 0x24615d88f7063e 0x55a049c93112d1 0x41c3ff4099855e 0x61437c870905a6))) (q (q (w 0x1bdc1fd820d06a6 0x1afc4fb870701aa 0x1bd40ce8051006a 0x26438180930db2) (w 0x2464e78090806b 0xd603982210069 0x1bcc16989b50cf1 0x24c36c80510d7e)) (q (w 0x1ba04cc6f50e12 0xa141a982bf04d2 0x1be4fb870700e6 0x2644fb82ef0e0d) (w 0x1c0c270806f0416 0xd4c4fb8707055e 0xc9c029406f80e6 0xd41778501017a)))) (q (q (q (w 0x1bc384807306a6 0x1a040a6898280a7 0x175c1b985ab0a52 0x22d43bd84dd0baa) (w 0x1bcc03a894102da 0x67408680bd12aa 0x7c1c980770dea 0xd4c26081c700a6)) (q (w 0x184c15785010e06 0xf9c03980510d7e 0x1bfc04986d90dfa 0x55c0378709006a) (w 0xd637e89fd003f 0xde01b805f0ebd 0xa41aa80331109 0x207442381f28067))) (q (q (w 0x23440840538a0a 0x1be017878a80bf 0x1b9203bc1250e35 0x34c095876507d6) (w 0x1b82049c009055e 0x1b0a04cc6bd028e 0x21204ec723028e 0x1eba051c5f50ada)) (q (w 0x7c3dc88df11f6 0xa244f140a9824a 0x12ac39386e50d96 0x2b60ba82b48157) (w 0x22057c003078d 0x235a031c2af00c6 0x1cb403a87270006 0x1bc395821100ca))))) (q (q (q (q (w 0x11fc46f88110382 0x152c09284b1003e 0x255c2cd84a10b26 0x1732032c3d3006e) (w 0x109403a88b5015e 0x24c435e80af890e 0x1b3c031806b068a 0x49400f80970d86)) (q (w 0x19401b805b0646 0x131405786ca80b7 0x1b0c36786bd00c6 0x16c19a833d07fa) (w 0x26c056405b912a 0x225419180090102 0x13c400e406580b6 0x225449883fb08fe))) (q (q (w 0x51c2fe85290aca 0x4942a385f70622 0x15940778037003e 0xbc16985470bee) (w 0x49403280bd0a02 0x7c02d88950646 0xa14040401d80c6 0x2454048405b80aa)) (q (w 0xe0c04040658576 0x15402d805d00ca 0x760398063003a 0x1cd414e80630135) (w 0x225400484ad003a 0x16c031813680b7 0x2ac092405b912a 0x113406c4063805e)))) (q (q (q (w 0x1fd413187a90242 0x260c2bb85730aca 0x7c0e4821909c2 0x1c8c157874f024a) (w 0x19444a86c680cb 0x7402d84030dc2 0xa7400e88cc80cb 0x12c4032806f0a02)) (q (w 0x225409b401d80b6 0x7600e805b055e 0x2a202dc17305f9 0x21d4054406591b6) (w 0xb4c23f806480d7 0x18c0044065805e 0x9dc3e387e080c7 0x206028805d1172))) (q (q (w 0x164032409186a6 0x51c45386c280cb 0x159418882350132 0x21204cc01f024a) (w 0x8b423c80990b42 0x15401b898706f2 0x166004805900ca 0xbc169806b0835)) (q (w 0x7415780bd0a02 0x144498847f0122 0x144498809100b2 0x21da032c073003a) (w 0x132415780750126 0x1aa451a823280d7 0x16fc2a584a10b1e 0x19400e81250b6e)))))) (q (q (q (q (q (w 0x21dc1f580c0810b 0x19403a808500d6 0x1ae001801f003a 0x18e157898700c5) (w 0x1ae1ad807300d6 0x1d400e80070249 0x17c3f0400780ca 0x1714016826d0aca)) (q (w 0x21446b806f0592 0x74258800300c2 0x1d400f81250426 0x34c003842500ca) (w 0x1b9437480630dd6 0x11fc03586dd0dbe 0x100c1ad801d00ca 0x284422d8060800f))) (q (q (w 0x7c16980590342 0x2420e8145038e 0x22c142802f1262 0xb6032801d00aa) (w 0xb401b8291000d 0x1dcc1d5895c800f 0x1b9c034877100ea 0x1d943668a190806)) (q (w 0x7409280070e52 0x15401b400780ca 0x1e0288006803b 0x1c2016c20506c9) (w 0xbc4e1809700da 0x7c5118009024a 0xd4c1778353000e 0x15602880071262)))) (q (q (q (w 0x1661a98a23000d 0xd4c00382ef12f9 0x2424286801480bf 0x9b401e4015800e) (w 0x1efc2fb83d1009e 0x49c00985670aca 0xd3c4e189310dd6 0x202c1f0835305de)) (q (w 0x88c00380dd03c2 0x4e0178125003e 0x115409381cf0fcd 0x24498801302fe) (w 0xd4c177834f1386 0x49400f8223000e 0xbbc0048993005e 0x1c06e801506a6))) (q (q (w 0x1cc02a805900be 0x1cba004c9ab000f 0x1c4c487050196 0x5600387948027) (w 0x1dd200fc0070ed5 0x1c369402f800e 0x13e0038750807b 0x1c1202ac0070f05)) (q (w 0x1c3be4059800e 0x18e003851480bf 0x18e2032c0070e5d 0x1c3764069800e) (w 0x1b600381f080d7 0x27ca03ac0070c85 0x1c1b34085800e 0x24600385548117))))) (q (q (q (q (w 0xea049c00706a1 0x1c002403b800e 0x26600380d0800b 0x6d204dc0070491) (w 0x192c00f4007800e 0x2ae1c580f88153 0xdc2056c24d003d 0x141422340af83ba)) (q (w 0x106020824e8167 0xd1205bc20708ad 0xacc01b40ad815a 0x2fe15d80368177) (w 0xda060c3a7006d 0xe0c01b40c9870e 0x33e1c480368197 0xda068c36b006d))) (q (q (w 0xdbc01b40d386d2 0x3561ad83b0806f 0xb0206bc35b0585 0xd6c06640d986b6) (w 0x36e1ad838e819b 0x20205bc505016d 0x7240354081868e 0x7a06ec18900b2)) (q (w 0x37e02f8055084a 0x140c148897f0021 0x20ea071c0df0126 0x31404a40e78bea) (w 0x117c2068363018e 0x31c1b2409588ba 0x2541bd811b0282 0xe6422e845f081a)))) (q (q (q (w 0x35c01f40958ada 0x31c0a082df0cbe 0xd9426f811b04aa 0x5441b9837b005a) (w 0x108c20a835f029e 0x152c2b6809301be 0x17c216842f012a 0x38c037839900d2)) (q (w 0x1bc03280e70006 0xb6008807701c6 0x21201fc2cb13dd 0x13a4034c5f50aa6) (w 0x30c04c80770432 0xc7c01f80cb006e 0x19406584df03f6 0x2884068409580de))) (q (q (w 0xda04cc879112e 0x249a062c0d301f6 0x7ec032803d0026 0x212c2fe8529010e) (w 0x1dc10c80c1009e 0x251a060c06f00ca 0xd2c01e86670026 0xe4c17a80c1016a)) (q (w 0x1dc0fd806500de 0x3064c88332816b 0x30402780691095 0x2d406880c301ee) (w 0x38406280990632 0x32c26f81fb012a 0x1bc03280770432 0x7ec06181f680d3))))))) (q (q (q (q (q (q (w 0x101424f409580ee 0x7540c8830100d6 0x434493823f1176 0xc42428355007a) (w 0xbc35285fd0a52 0xcd4037821900be 0x34417a83470726 0x31404c8319012a)) (q (w 0x1a942fa855303f6 0x1dc10c805f005e 0x212018c06f00ca 0xc7c01f80370186) (w 0x1a942fa85530062 0x1dc10c8069005e 0xb406584df03f6 0x1bc06f842300ca))) (q (q (w 0x24c008805f01c6 0x24c06f8011035e 0x136406481a48023 0xa44008402d89b6) (w 0x33c064804a8023 0x46008801e8063 0x13201fc28304bd 0x73c01e801b8036)) (q (w 0x1d32015c02b00d6 0x15ac4de80a513e2 0x172025c2a30ffa 0x32c069804b017e) (w 0x12e40183930736 0x13a2026c2650c65 0xac26f404b8096 0x744032402b840e)))) (q (q (q (w 0x4e009803301ba 0x137c044849b00c5 0x9a409f403389ba 0x7ec04184de80d3) (w 0x267401e810d047a 0xf2041c5fd0a52 0x21602783bb110a 0xe4c27480130106)) (q (w 0x24e02c8065043e 0x34401789350fd9 0x17c041893f0d4a 0x4c4ce8059043e) (w 0x27ba041c09300ca 0x212049c08700d2 0x20e03280590106 0x24fc042c3990145))) (q (q (w 0x20c04ac3730196 0x182041c05900ca 0x19410f80830266 0x46008805f00b2) (w 0x26c03a885d00ed 0x19401e83dd009e 0x20e011806180b2 0x28e0788081009d)) (q (w 0x7402c8065007a 0x20c1b9801100de 0x2ec01b40118046 0x1fd40fb893f0186) (w 0x249c2ba85730aa6 0x27bc26f807703f6 0x4c01e809500b2 0x4421b805900ca))))) (q (q (q (q (w 0xde4ca808b00de 0x1dc04883f90171 0x24fc03585f70aca 0xdc04980cb011e) (w 0x1944ca843700de 0xde00880bd00b2 0xf403083730145 0x18c00e805900ca)) (q (w 0x8c01b8011017a 0xde04380688023 0x2822030c0ef0e31 0x54c00c40658732) (w 0x119c21d896d056e 0x8bc066810280d3 0x18c03481170142 0x354275838d017a))) (q (q (w 0x26418c40638196 0x27c3a44069818a 0x20e25381550d96 0x129c05440878022) (w 0x122045c0e5096a 0x12600881550732 0x554006808500c9 0xcc1b980cb0092)) (q (w 0xd1c084400d810e 0x200a006c00d010e 0x32019c98f010a 0x540eb400d8046) (w 0x1fc032c0750093 0xa0416780d8810f 0x21c1ff805d009a 0x444ca801d0026)))) (q (q (q (w 0xbdc2e44087801a 0x75a047c0d905ea 0x440098087000e 0x3403a807f132a) (w 0x132043c3dd09be 0x12400e805d011e 0x1fc4ca80110026 0x3403a80870716)) (q (w 0x14ac3a640498102 0x23c00e404d933e 0x1840268234810f 0x176c3df87b1014e) (w 0x20403a84b50bc6 0x97c319826d002a 0xe2c02e8265010e 0x740088013008e))) (q (q (w 0x8c024800d132a 0x5c0448046801b 0xca024c00d008f 0x32c1b9801105a6) (w 0xffc03c40338092 0x9e414b896d07be 0x204032404d88e6 0xcc4ca89b3009a)) (q (w 0x4c03f831300ba 0x13441c6838b0022 0xce0068049017a 0x13636081470e1d) (w 0x2044058807b03f1 0x44c02688a50426 0x18411a8001013a 0x1ec4053854d0b56)))))) (q (q (q (q (q (w 0x17742ed85e50aa6 0x3a42998015096a 0x9740dd801900da 0x52c0b18153056e) (w 0x16c01a896d0832 0x18c03a80a1132a 0x1740408255019a 0xdcc00880130066)) (q (w 0xe3408b84eb0196 0x3402480bd09a2 0x2ac04140018046 0x4e034831a801b) (w 0x432f800d0021 0x1d241ca80ac801b 0x44055801d094e 0xdc00680010cbe))) (q (q (w 0x1cc000865f0716 0x114447883ec8003 0x19c41cf874d0e1e 0x46111804a801b) (w 0x2bc02e8313052d 0x10641c6838b022a 0x282c1ff81a301fe 0x1a64401844d09c6)) (q (w 0x81c02340158002 0xdcc04240338002 0x234200ac0150066 0x1bf436587490622) (w 0x3425385f7137a 0x360408015051a 0x3400ac0cb0065 0xea40088a068067)))) (q (q (q (w 0x10443b340118ce2 0xe142118003094e 0x152c10380ff09be 0x4c1a380110bea) (w 0x400680cb0066 0xa4c03340038f1e 0x62c05f8283007e 0x198c40189bd00ba)) (q (w 0x176c30487f50eca 0x2a438984b50446 0x76c00384a70dfa 0x10a006c28d0006) (w 0x3425380a90fe2 0x144001800703b6 0x22406580168007 0x552003c001040e))) (q (q (w 0xffc01c40038006 0x1f72006c0010a0a 0x13e2008c00100ae 0x6445786af05fa) (w 0x77402082290456 0xc35b85050fba 0x77400880db0002 0xc05b86b7003a)) (q (w 0x16340b540178002 0x81c282881d00a6 0x1f7435b84eb02d2 0x9c04540198002) (w 0x1d9437e837d0dca 0x440e38019094e 0x400185d90166 0x1ca001c073002e))))) (q (q (q (q (w 0xc42c140118102 0x5e01684430936 0x13c21c822300ed 0x1c403b40198022) (w 0x25c00c80cb0056 0x13c0008075007a 0x1bc03980290022 0xc02c8001001a)) (q (w 0x17d42a58044801b 0x15400ec6850033 0x3402f8011009e 0x1ba006c003003e) (w 0xc000800d0042 0x25c0058014801b 0x1640278075007a 0x115403980290022))) (q (q (w 0x3401780550002 0x94037400b8006 0x2e00180010016 0x7c008801d009d) (w 0xc02a800b00be 0x410380048017 0x2c03780058006 0x6bc000400b8006)) (q (w 0x2e039800b001b 0x46000850f002d 0x1cc00081af0005 0x360068072802b) (w 0x3402a801910b5 0x17c00f806f0732 0x6bc002400d802a 0xd1c02740058002)))) (q (q (q (w 0x32c03b8013001e 0xf402f800b00d6 0x137c02c806f0036 0x44065800300aa) (w 0x4103800b001a 0x1fb2006c073000a 0x1ef446f804f011a 0xec111806b039e)) (q (w 0x198c2fb85650016 0xc037807700b2 0x1cc0028001035e 0x1c065807c8017) (w 0xf4005809b0732 0x6bc001806f0046 0x40398005001a 0x12))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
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
  have u25 := (R u89 Z1216 89)
  have u26 := (R u90 Z1269 90)
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u91 := (R u121 (R u90 (R u89 Z1246 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1249 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1251 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1252 89) 90) 121)
  have good : Claims4 f s2223197 := ⟨⟨⟨⟨⟨(R u1 Z7 1),Z1485,(R u100 Z2690 100),Z3896⟩,⟨(R Z446 u26 26),Z1784,Z2856,Z3978⟩,⟨(R u71 Z732 71),Z2011,Z3291,(R Z4072 u91 91)⟩,⟨(R u71 Z1146 71),Z2360,Z3644,Z4161⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1544,(R (R Z2752 u113 113) u125 125),Z3918⟩,⟨(R (R Z524 u73 73) u91 91),(R u100 Z1851 100),Z2909,Z3998⟩,⟨Z898,(R Z2169 u122 122),Z3322,Z4091⟩,⟨Z1194,Z2399,Z3737,Z1194⟩⟩,⟨⟨(R u70 Z271 70),(R Z1612 u64 64),Z2793,Z3937⟩,⟨Z579,(R Z1902 u69 69),(R (R Z3101 u122 122) u123 123),(R Z4018 u93 93)⟩,⟨Z976,(R u48 Z2235 48),Z3405,Z4120⟩,⟨(R (R Z1345 u25 25) u59 59),(R (R u48 Z2459 48) u64 64),Z3801,(R (R Z1345 u25 25) u59 59)⟩⟩,⟨⟨(R u71 Z311 71),Z1693,Z2823,Z3959⟩,⟨(R u70 Z676 70),(R u7 Z1962 7),Z3211,Z4038⟩,⟨(R u6 Z1074 6),(R (R Z2299 u41 41) u61 61),Z3572,Z4138⟩,⟨(R u90 Z1414 90),Z2647,Z3861,(R u90 Z1414 90)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1522,(R Z2695 u114 114),Z3902⟩,⟨(R u90 Z466 90),(R u100 Z1830 100),Z2865,Z3982⟩,⟨(R u48 Z749 48),(R u100 Z2038 100),Z3297,(R Z4076 u91 91)⟩,⟨(R u71 Z1153 71),Z2365,Z3668,Z4165⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1569,Z2757,Z3922⟩,⟨Z537,Z1869,(R u58 (R u57 Z2949 57) 58),Z4004⟩,⟨Z909,(R (R Z2196 u41 41) u59 59),Z3339,Z4096⟩,⟨Z1212,Z2422,Z3761,Z1212⟩⟩,⟨⟨(R u70 Z279 70),Z1623,(R Z2802 u114 114),Z3943⟩,⟨Z599,(R u70 Z1935 70),Z3158,Z4023⟩,⟨Z1003,Z2252,Z3434,(R Z4125 u114 114)⟩,⟨Z1380,Z2594,Z3809,Z1380⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u100 Z1730 100),Z2836,(R Z3965 u114 114)⟩,⟨Z686,(R u7 Z1977 7),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4043⟩,⟨(R u70 Z1099 70),(R (R Z2323 u105 105) u125 125),Z3578,(R Z4149 u114 114)⟩,⟨Z1418,Z2652,Z3866,Z1418⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1534,(R (R Z2721 u49 49) u61 61),Z3906⟩,⟨Z478,(R u100 Z1837 100),(R Z2884 u64 64),(R Z3988 u93 93)⟩,⟨Z777,(R Z2139 u41 41),Z3308,(R Z4081 u93 93)⟩,⟨Z1163,(R Z2379 u112 112),Z3716,Z1163⟩⟩,⟨⟨(R Z164 u36 36),(R (R Z1583 u91 91) u93 93),Z2764,Z3928⟩,⟨Z552,Z1884,Z3052,Z4009⟩,⟨Z919,(R (R Z2220 u105 105) u123 123),Z3359,Z4100⟩,⟨(R u90 (R u89 Z1297 89) 90),(R Z2429 u112 112),Z3776,(R u90 (R u89 Z1297 89) 90)⟩⟩,⟨⟨(R u7 Z287 7),Z1637,Z2808,(R Z3949 u91 91)⟩,⟨(R u6 Z641 6),(R u70 Z1944 70),Z3198,Z4028⟩,⟨Z1022,Z2259,Z3460,Z4129⟩,⟨Z1384,(R (R Z2618 u49 49) u59 59),Z3829,Z1384⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1763,Z2841,Z3970⟩,⟨(R u71 Z717 71),(R u71 Z1994 71),Z3245,Z4047⟩,⟨Z1110,(R (R Z2328 u105 105) u125 125),Z3613,Z4153⟩,⟨(R Z1426 u91 91),Z2660,Z3880,(R Z1426 u91 91)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1538,(R (R Z2747 u113 113) u125 125),(R Z3912 u93 93)⟩,⟨Z487,(R u100 Z1847 100),Z2896,Z3994⟩,⟨(R u1 Z804 1),(R (R Z2164 u105 105) u122 122),Z3318,(R Z4086 u93 93)⟩,⟨Z1176,(R u48 Z2385 48),Z3722,Z1176⟩⟩,⟨⟨(R u6 Z256 6),Z1598,Z2782,Z3933⟩,⟨Z566,Z1892,Z3096,Z4013⟩,⟨Z951,Z2227,Z3380,(R Z4116 u114 114)⟩,⟨(R u90 (R u89 Z1303 89) 90),(R Z2433 u112 112),Z3787,(R u90 (R u89 Z1303 89) 90)⟩⟩,⟨⟨(R u71 Z303 71),(R u65 Z1670 65),Z2813,Z3953⟩,⟨(R u70 Z667 70),(R u70 Z1950 70),(R (R Z3205 u122 122) u125 125),(R Z4033 u91 91)⟩,⟨Z1057,(R u100 Z2269 100),Z3510,Z4134⟩,⟨Z1394,(R (R Z2642 u113 113) u123 123),Z3854,Z1394⟩⟩,⟨⟨(R u1 Z370 1),(R u100 Z1775 100),Z2847,Z3974⟩,⟨(R u71 Z726 71),(R u71 Z2002 71),(R (R Z3258 u123 123) u125 125),(R Z4067 u91 91)⟩,⟨(R u7 Z1127 7),(R u48 Z2332 48),Z3617,Z4157⟩,⟨(R (R Z1454 u25 25) u61 61),(R u100 Z2679 100),Z3884,(R (R Z1454 u25 25) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u90 Z1518 90),Z2691,Z3899⟩,⟨(R Z447 u26 26),Z1786,Z2857,Z3979⟩,⟨Z735,(R u48 Z2019 48),Z3292,(R Z4073 u91 91)⟩,⟨(R u71 Z1148 71),Z2361,Z3645,Z4162⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1547,Z2753,Z3919⟩,⟨(R (R Z526 u73 73) u91 91),Z1852,Z2910,(R Z4001 u114 114)⟩,⟨Z903,Z2170,Z3331,Z4092⟩,⟨Z1200,Z2419,Z3756,Z1200⟩⟩,⟨⟨(R u70 Z273 70),(R Z1613 u64 64),Z2794,Z3938⟩,⟨Z580,(R Z1904 u69 69),(R (R Z3102 u122 122) u123 123),Z4019⟩,⟨Z999,(R u48 Z2236 48),Z3415,Z4121⟩,⟨(R (R Z1346 u25 25) u59 59),(R (R u48 Z2460 48) u64 64),Z3803,(R (R Z1346 u25 25) u59 59)⟩⟩,⟨⟨(R u71 Z312 71),(R u100 Z1720 100),Z2824,Z3960⟩,⟨(R u70 Z677 70),(R u7 Z1965 7),Z3231,Z4039⟩,⟨(R u70 Z1089 70),(R Z2300 u61 61),Z3574,Z4139⟩,⟨(R u90 Z1415 90),Z2648,Z3862,(R u90 Z1415 90)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z1523,Z2700,Z3903⟩,⟨(R Z469 u73 73),(R u100 Z1833 100),Z2878,(R Z3985 u91 91)⟩,⟨(R u48 Z752 48),(R u100 Z2049 100),Z3301,(R Z4077 u93 93)⟩,⟨(R u71 Z1155 71),Z2372,Z3670,Z4166⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1570,Z2758,(R Z3925 u114 114)⟩,⟨Z548,(R Z1874 u5 5),(R u58 (R u57 Z2951 57) 58),Z4006⟩,⟨Z911,Z2214,Z3341,Z4097⟩,⟨Z1213,Z2424,Z3762,Z1213⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1634,(R Z2805 u114 114),Z3944⟩,⟨(R (R (R Z627 u69 69) u73 73) u93 93),(R u70 Z1938 70),(R u58 Z3175 58),(R Z4025 u114 114)⟩,⟨Z1004,Z2253,Z3436,Z4126⟩,⟨Z1381,Z2613,Z3826,Z1381⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z1744 u114 114),Z2837,(R Z3966 u114 114)⟩,⟨(R u7 Z703 7),(R u7 Z1978 7),(R (R Z3235 u61 61) u64 64),Z4044⟩,⟨(R u70 Z1102 70),(R (R Z2325 u105 105) u125 125),Z3579,(R Z4150 u114 114)⟩,⟨Z1419,Z2654,Z3868,Z1419⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1535,(R (R Z2722 u49 49) u61 61),(R Z3909 u91 91)⟩,⟨Z480,(R u100 Z1839 100),(R Z2885 u64 64),Z3989⟩,⟨(R Z787 u112 112),Z2156,(R Z3314 u112 112),(R (R Z4083 u93 93) u114 114)⟩,⟨Z1170,Z2382,Z3718,Z1170⟩⟩,⟨⟨(R u100 Z187 100),(R Z1584 u93 93),Z2765,Z3930⟩,⟨Z553,Z1886,(R u58 Z3066 58),Z4010⟩,⟨Z931,(R (R Z2222 u105 105) u123 123),Z3372,Z4101⟩,⟨(R u90 (R u89 Z1298 89) 90),(R Z2430 u112 112),Z3778,(R u90 (R u89 Z1298 89) 90)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1639,Z2809,(R Z3950 u91 91)⟩,⟨(R u6 Z647 6),(R u70 Z1946 70),Z3199,Z4029⟩,⟨Z1034,(R u100 Z2263 100),Z3467,Z4130⟩,⟨Z1385,(R Z2619 u59 59),Z3830,Z1385⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z1768 u36 36),Z2843,Z3971⟩,⟨(R u71 Z720 71),(R u71 Z1997 71),Z3246,(R (R Z4063 u91 91) u93 93)⟩,⟨(R u7 Z1113 7),Z2329,Z3614,Z4154⟩,⟨Z1430,Z2662,Z3881,Z1430⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z1539,(R (R Z2748 u113 113) u125 125),Z3913⟩,⟨Z490,(R u100 Z1848 100),Z2899,Z3995⟩,⟨Z858,(R (R Z2166 u105 105) u122 122),Z3319,(R Z4087 u93 93)⟩,⟨Z1178,(R u48 Z2388 48),Z3724,Z1178⟩⟩,⟨⟨(R u6 Z257 6),(R Z1609 u64 64),Z2783,Z3934⟩,⟨Z575,Z1895,Z3097,Z4014⟩,⟨Z973,(R u48 Z2229 48),Z3382,Z4117⟩,⟨(R (R u90 Z1321 90) u122 122),(R u48 Z2446 48),Z3789,(R (R u90 Z1321 90) u122 122)⟩⟩,⟨⟨(R u71 Z308 71),(R u65 Z1673 65),Z2817,Z3954⟩,⟨(R u70 Z668 70),(R u70 Z1951 70),(R (R Z3206 u122 122) u125 125),(R Z4034 u93 93)⟩,⟨(R u6 Z1060 6),Z2276,Z3512,Z4135⟩,⟨Z1395,(R (R Z2644 u113 113) u123 123),Z3858,Z1395⟩⟩,⟨⟨(R u1 Z379 1),(R u100 Z1777 100),Z2849,Z3975⟩,⟨(R u71 Z727 71),(R u71 Z2003 71),(R (R Z3259 u123 123) u125 125),(R Z4068 u91 91)⟩,⟨(R u7 Z1129 7),(R u48 Z2333 48),Z3618,Z4158⟩,⟨Z1481,(R u100 Z2681 100),Z3885,Z1481⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u90 Z1519 90),(R u100 Z2692 100),Z3900⟩,⟨(R u90 Z459 90),Z1798,Z2858,Z3980⟩,⟨Z739,(R u48 Z2025 48),Z3294,(R Z4074 u91 91)⟩,⟨(R u71 Z1150 71),Z2362,Z3651,Z4163⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1549,Z2754,Z3920⟩,⟨Z527,Z1860,(R u58 (R u57 Z2947 57) 58),(R Z4002 u114 114)⟩,⟨Z905,(R (R Z2191 u41 41) u59 59),Z3333,Z4093⟩,⟨Z1204,Z2420,Z3758,Z1204⟩⟩,⟨⟨(R u70 Z277 70),Z1614,(R Z2800 u114 114),Z3941⟩,⟨Z590,(R u6 Z1909 6),(R Z3103 u123 123),Z4021⟩,⟨Z1001,(R u48 Z2242 48),Z3432,Z4122⟩,⟨(R (R Z1348 u25 25) u59 59),(R u58 Z2559 58),Z3805,(R (R Z1348 u25 25) u59 59)⟩⟩,⟨⟨(R u71 Z313 71),(R u100 Z1721 100),Z2834,Z3961⟩,⟨(R u70 Z679 70),(R u7 Z1971 7),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z4041 u114 114)⟩,⟨(R u70 Z1093 70),(R (R Z2302 u41 41) u61 61),Z3575,(R Z4147 u114 114)⟩,⟨(R u90 Z1416 90),Z2649,Z3863,(R u90 Z1416 90)⟩⟩⟩,⟨⟨⟨Z35,(R u90 Z1525 90),Z2703,Z3904⟩,⟨Z474,(R u100 Z1834 100),(R Z2880 u64 64),(R Z3986 u91 91)⟩,⟨(R u48 Z758 48),(R Z2061 u112 112),Z3303,(R Z4079 u93 93)⟩,⟨(R u71 Z1156 71),Z2374,Z3690,Z4167⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1581 u91 91) u93 93),Z2759,(R Z3926 u114 114)⟩,⟨Z550,(R Z1875 u5 5),(R u58 (R u57 Z2952 57) 58),Z4007⟩,⟨Z913,(R (R Z2217 u105 105) u123 123),Z3351,Z4098⟩,⟨Z1214,Z2425,Z3763,Z1214⟩⟩,⟨⟨(R u7 Z285 7),Z1635,Z2806,Z3945⟩,⟨(R (R (R Z631 u69 69) u73 73) u93 93),(R u70 Z1940 70),(R u58 Z3176 58),Z4026⟩,⟨Z1013,(R u100 Z2257 100),Z3437,Z4127⟩,⟨Z1382,(R (R Z2615 u49 49) u59 59),Z3827,Z1382⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1746,Z2838,Z3967⟩,⟨Z709,(R u71 Z1988 71),(R (R Z3236 u59 59) u64 64),Z4045⟩,⟨(R u70 Z1103 70),(R Z2326 u125 125),Z3591,(R Z4151 u114 114)⟩,⟨Z1420,Z2656,Z3874,Z1420⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1536,(R (R Z2726 u49 49) u61 61),(R Z3910 u91 91)⟩,⟨Z481,(R u100 Z1841 100),Z2886,Z3990⟩,⟨(R Z789 u112 112),Z2158,(R Z3315 u112 112),(R Z4084 u93 93)⟩,⟨Z1172,(R u48 Z2383 48),Z3719,Z1172⟩⟩,⟨⟨Z188,(R (R Z1586 u91 91) u93 93),Z2766,Z3931⟩,⟨Z554,Z1889,(R (R Z3077 u59 59) u64 64),Z4011⟩,⟨(R (R Z945 u81 81) u91 91),Z2223,Z3373,Z4113⟩,⟨(R u90 (R u89 Z1300 89) 90),(R Z2431 u112 112),Z3784,(R u90 (R u89 Z1300 89) 90)⟩⟩,⟨⟨(R u71 Z301 71),Z1640,Z2811,(R Z3951 u93 93)⟩,⟨(R u70 Z661 70),(R u70 Z1947 70),Z3200,Z4030⟩,⟨(R (R (R Z1051 u69 69) u81 81) u93 93),(R u100 Z2264 100),Z3501,Z4131⟩,⟨Z1392,(R (R Z2620 u49 49) u59 59),Z3831,Z1392⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u100 Z1773 100),Z2845,Z3972⟩,⟨(R u71 Z721 71),(R u71 Z1999 71),Z3247,(R Z4064 u91 91)⟩,⟨(R u7 Z1116 7),(R u48 Z2330 48),Z3615,Z4155⟩,⟨(R (R Z1450 u25 25) u61 61),Z2665,Z3882,(R (R Z1450 u25 25) u61 61)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z1540,(R Z2750 u125 125),Z3914⟩,⟨Z493,(R u100 Z1849 100),Z2900,Z3996⟩,⟨(R u90 Z882 90),(R (R Z2167 u105 105) u122 122),Z3320,(R Z4088 u93 93)⟩,⟨Z1181,(R u48 Z2389 48),Z3733,Z1181⟩⟩,⟨⟨(R u6 Z260 6),(R Z1610 u64 64),Z2787,Z3935⟩,⟨Z577,(R Z1900 u69 69),(R (R Z3099 u122 122) u123 123),Z4015⟩,⟨Z974,(R u48 Z2230 48),Z3384,Z4118⟩,⟨Z1339,(R (R u48 Z2456 48) u64 64),Z3791,Z1339⟩⟩,⟨⟨(R u71 Z309 71),(R u65 Z1679 65),Z2820,Z3957⟩,⟨(R u70 Z670 70),Z1952,(R (R Z3207 u122 122) u125 125),Z4035⟩,⟨(R u6 Z1065 6),Z2285,Z3547,Z4136⟩,⟨(R u90 Z1412 90),(R Z2645 u123 123),Z3859,(R u90 Z1412 90)⟩⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R u100 Z1778 100),Z2850,Z3976⟩,⟨(R u71 Z729 71),(R u71 Z2004 71),(R (R Z3260 u123 123) u125 125),(R (R Z4070 u91 91) u114 114)⟩,⟨(R u7 Z1130 7),(R u48 Z2341 48),Z3619,Z4159⟩,⟨Z1483,Z2682,Z3886,Z1483⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u90 Z1520 90),(R u100 Z2693 100),Z3901⟩,⟨(R u90 Z463 90),(R u100 Z1828 100),Z2859,Z3981⟩,⟨(R u48 Z746 48),(R Z2034 u36 36),Z3295,(R Z4075 u91 91)⟩,⟨(R u71 Z1152 71),Z2363,Z3663,Z4164⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1550,Z2755,Z3921⟩,⟨Z534,Z1866,(R u58 (R u57 Z2948 57) 58),Z4003⟩,⟨Z907,(R (R Z2193 u41 41) u59 59),Z3335,(R Z4095 u114 114)⟩,⟨Z1207,Z2421,Z3760,Z1207⟩⟩,⟨⟨(R u70 Z278 70),Z1617,(R Z2801 u114 114),Z3942⟩,⟨Z596,(R u6 Z1914 6),(R Z3104 u122 122),Z4022⟩,⟨Z1002,(R u100 Z2251 100),Z3433,Z4123⟩,⟨Z1375,(R Z2564 u49 49),Z3806,Z1375⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1724,Z2835,Z3962⟩,⟨Z682,(R u7 Z1974 7),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4042⟩,⟨(R u70 Z1095 70),Z2304,Z3577,(R Z4148 u114 114)⟩,⟨(R u90 Z1417 90),Z2651,Z3864,(R u90 Z1417 90)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u90 Z1526 90),Z2716,Z3905⟩,⟨Z477,(R u100 Z1835 100),(R Z2881 u64 64),(R Z3987 u93 93)⟩,⟨Z771,Z2117,Z3305,(R Z4080 u93 93)⟩,⟨Z1158,(R Z2377 u112 112),Z3708,Z1158⟩⟩,⟨⟨(R Z163 u36 36),(R (R Z1582 u91 91) u93 93),Z2760,Z3927⟩,⟨Z551,Z1881,(R u58 (R u57 Z2954 57) 58),Z4008⟩,⟨Z916,(R (R Z2219 u105 105) u123 123),Z3353,Z4099⟩,⟨(R u90 (R u89 Z1296 89) 90),Z2427,Z3764,(R u90 (R u89 Z1296 89) 90)⟩⟩,⟨⟨(R u7 Z286 7),Z1636,Z2807,Z3946⟩,⟨Z633,(R u70 Z1941 70),(R (R Z3182 u61 61) u64 64),Z4027⟩,⟨Z1019,(R u100 Z2258 100),Z3439,Z4128⟩,⟨Z1383,(R (R Z2616 u49 49) u59 59),Z3828,Z1383⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1760,Z2839,Z3968⟩,⟨(R u71 Z714 71),(R u71 Z1993 71),(R (R Z3237 u59 59) u61 61),Z4046⟩,⟨Z1105,(R (R Z2327 u105 105) u125 125),Z3596,(R Z4152 u114 114)⟩,⟨Z1421,Z2658,Z3875,Z1421⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1537,Z2729,(R Z3911 u93 93)⟩,⟨Z484,(R u100 Z1846 100),Z2887,Z3993⟩,⟨(R Z791 u112 112),Z2161,Z3317,(R Z4085 u93 93)⟩,⟨Z1174,(R u48 Z2384 48),Z3721,Z1174⟩⟩,⟨⟨(R u6 Z255 6),Z1587,Z2781,Z3932⟩,⟨Z565,Z1890,Z3095,Z4012⟩,⟨(R (R Z950 u81 81) u91 91),(R u48 Z2224 48),Z3375,Z4114⟩,⟨(R u90 (R u89 Z1301 89) 90),(R Z2432 u112 112),Z3786,(R u90 (R u89 Z1301 89) 90)⟩⟩,⟨⟨(R u71 Z302 71),(R u1 Z1653 1),Z2812,(R Z3952 u93 93)⟩,⟨(R u70 Z664 70),(R u70 Z1949 70),Z3204,Z4031⟩,⟨(R (R (R Z1056 u69 69) u81 81) u93 93),Z2265,Z3508,(R Z4133 u114 114)⟩,⟨Z1393,(R (R Z2641 u113 113) u123 123),Z3832,Z1393⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u100 Z1774 100),Z2846,Z3973⟩,⟨(R u71 Z723 71),(R u71 Z2000 71),Z3257,(R Z4066 u91 91)⟩,⟨(R u7 Z1122 7),(R u48 Z2331 48),Z3616,Z4156⟩,⟨(R (R Z1451 u25 25) u61 61),Z2678,Z3883,(R (R Z1451 u25 25) u61 61)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1541,(R (R Z2751 u113 113) u125 125),Z3917⟩,⟨(R (R Z521 u73 73) u91 91),(R u100 Z1850 100),Z2908,Z3997⟩,⟨(R (R Z894 u81 81) u114 114),(R (R Z2168 u105 105) u122 122),Z3321,(R Z4089 u93 93)⟩,⟨Z1184,Z2394,Z3735,Z1184⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R Z1611 u64 64),Z2788,Z3936⟩,⟨Z578,(R Z1901 u69 69),(R (R Z3100 u122 122) u123 123),(R Z4017 u91 91)⟩,⟨Z975,Z2233,Z3385,Z4119⟩,⟨(R (R Z1344 u25 25) u59 59),(R (R u48 Z2458 48) u64 64),Z3792,(R (R Z1344 u25 25) u59 59)⟩⟩,⟨⟨(R u71 Z310 71),(R (R Z1687 u105 105) u113 113),Z2821,Z3958⟩,⟨(R u70 Z674 70),Z1958,(R (R Z3209 u122 122) u125 125),Z4037⟩,⟨(R u6 Z1071 6),(R (R Z2297 u41 41) u61 61),Z3550,Z4137⟩,⟨(R u90 Z1413 90),(R (R Z2646 u113 113) u123 123),Z3860,(R u90 Z1413 90)⟩⟩,⟨⟨Z421,(R u100 Z1780 100),Z2855,Z3977⟩,⟨(R u71 Z730 71),Z2005,(R (R Z3263 u123 123) u125 125),(R Z4071 u91 91)⟩,⟨(R u71 Z1144 71),(R u48 Z2345 48),Z3620,Z4160⟩,⟨Z1484,(R u100 Z2683 100),Z3895,Z1484⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
