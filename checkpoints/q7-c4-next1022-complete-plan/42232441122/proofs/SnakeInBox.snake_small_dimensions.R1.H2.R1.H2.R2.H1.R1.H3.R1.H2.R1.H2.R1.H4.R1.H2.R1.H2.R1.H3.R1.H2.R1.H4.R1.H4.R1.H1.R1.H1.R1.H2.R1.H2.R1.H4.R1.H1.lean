import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3547567) (lf 548883) (lf 548883)) (node (lf 127004935774371) (lf 119860995244116) (lf 127004935774371) (lf 127004935774371)) (lf 11806208975238779568176) (lf 132506789159081)) (node (node (lf 1695889) (lf 1089543) (lf 1695889) (lf 1695889)) (lf 8707709976289488486564) (lf 44535120453701) (lf 140203773485263)) (node (node (lf 7895918115861830975622) (lf 16644104312) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1515577) (lf 123709085573321) (lf 8389369917)) (node (node (lf 14966595743) (lf 128654135607336) (lf 14966595743) (lf 14966595743)) (lf 35738221977629) (lf 1826911) (lf 3293453))) (node (node (node (lf 303109) (lf 3490135) (lf 303109) (lf 303109)) (node (lf 128104447402149) (lf 123159932829786) (lf 128104447402149) (lf 128104447402149)) (lf 141300197630113) (lf 129758144315562)) (node (node (lf 1712273) (lf 14362386518) (lf 1712273) (lf 1712273)) (lf 16040583343) (lf 120410282221763) (lf 132507192074449)) (node (node (lf 101715094446217) (lf 12886089792) (lf 101715094446217) (lf 101715094446217)) (lf 35737953443865) (lf 14295793812) (lf 141304358756543)) (node (node (lf 123705863954589) (lf 136351522422836) (lf 123705863954589) (lf 123705863954589)) (lf 106115557138605) (lf 123710025162911) (lf 3277083))) (node (node (node (lf 40134926082057) (lf 3457383) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034107016) (lf 138553901154406) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5167947843) (lf 139104127639725)) (node (node (lf 46732801187861) (lf 1187847) (lf 46732801187861) (lf 46732801187861)) (lf 106114751766697) (lf 14027432139) (lf 9445818464106941382832)) (node (node (lf 120407194820755) (lf 16107315312) (lf 120407194820755) (lf 120407194820755)) (lf 101716973658265) (lf 5839167561) (lf 141304224751809)) (node (node (lf 11208532131) (lf 109963645616186) (lf 11208532131) (lf 11208532131)) (lf 69823350956091) (lf 6510223393) (lf 3162411))) (node (node (node (lf 1286289) (lf 3408249) (lf 1286289) (lf 1286289)) (lf 3288703013) (lf 56630151012419) (lf 69826438324327)) (node (node (lf 30238650343447) (lf 13422878792) (lf 30238650343447) (lf 30238650343447)) (lf 103366442524836) (lf 14966989007) (lf 17249018041)) (node (node (lf 10805813397) (lf 123155503644696) (lf 10805813397) (lf 10805813397)) (lf 105015911211163) (lf 6510157849) (lf 3219847)) (node (node (lf 774711505958748292) (lf 126456722931776) (lf 774711505958748292) (lf 774711505958748292)) (lf 105015911309487) (lf 1892455) (lf 3408183)))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 1335429) (lf 1335429)) (node (lf 100617059360931) (lf 131955623329876) (lf 100617059360931) (lf 100617059360931)) (lf 106115691421857) (lf 1080992019110232232)) (node (node (lf 1433759) (lf 1187973) (lf 1433759) (lf 1433759)) (lf 4228243495) (lf 128107132035269) (lf 8855513644349823500462)) (node (node (lf 1253401) (lf 17046757502) (lf 1253401) (lf 1253401)) (lf 66524279136309) (lf 132505178579145) (lf 140754468831420)) (node (node (lf 12819095703) (lf 139649252048936) (lf 12819095703) (lf 12819095703)) (lf 68723570810909) (lf 69825498701903) (lf 3244303))) (node (node (node (lf 1351813) (lf 3162463) (lf 1351813) (lf 1351813)) (node (lf 128104984289445) (lf 136354072559706) (lf 128104984289445) (lf 128104984289445)) (lf 9445602264933595480224) (lf 8389501035)) (node (node (lf 1234000593027235859) (lf 15033475168) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 62126769446959) (lf 129206509461699) (lf 132507057856721)) (node (node (lf 828746454143238280) (lf 14228267092) (lf 828746454143238280) (lf 828746454143238280)) (lf 106115288719541) (lf 14295793812) (lf 140203773386943)) (node (node (lf 106113677893785) (lf 105565330604086) (lf 106113677893785) (lf 106113677893785)) (lf 139101174472861) (lf 140202699612375) (lf 3195173))) (node (node (node (lf 6198790635083801870468) (lf 3309933) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 102815948431523) (lf 138554169589866) (lf 102815948431523) (lf 102815948431523)) (lf 5704884293) (lf 1135039063399415980)) (node (node (lf 117108257235091) (lf 10201653272) (lf 117108257235091) (lf 117108257235091)) (lf 7084346957107568115856) (lf 15906513101) (lf 2040023)) (node (node (lf 981871590655615122) (lf 16912621692) (lf 981871590655615122) (lf 981871590655615122)) (lf 136902151184553) (lf 8120967255) (lf 141303956250849)) (node (node (lf 1351717) (lf 123157785346106) (lf 1351717) (lf 1351717)) (lf 69823350956079) (lf 141302345375905) (lf 3211569))) (node (node (node (lf 1417373) (lf 3539321) (lf 1417373) (lf 1417373)) (lf 7315234853) (lf 113812943986883) (lf 110621361574202983892762670)) (node (node (lf 47832447049751) (lf 14362402902) (lf 47832447049751) (lf 47832447049751)) (lf 846777897163456660) (lf 16040714443) (lf 1040509)) (node (node (lf 1302559) (lf 136349643374616) (lf 1302559) (lf 1302559)) (lf 855787295844155546) (lf 122610245001371) (lf 3416479)) (node (node (lf 1368103) (lf 138551351017536) (lf 1368103) (lf 1368103)) (lf 140200551866527) (lf 1612349146650951718) (lf 3359035)))) (node (node (node (node (lf 1597575) (lf 3293511) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 119861129461846) (lf 1384489) (lf 1384489)) (lf 106115691323553) (lf 7449976939)) (node (node (lf 1187857) (lf 12214902838) (lf 1187857) (lf 1187857)) (lf 11879702695) (lf 936859236700815496) (lf 62129856946225)) (node (node (lf 84626873552489231146975240) (lf 11275477032) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 31339772715033) (lf 8855378520966094717072) (lf 140754468831420)) (node (node (lf 1318945) (lf 109963242962996) (lf 1318945) (lf 1318945)) (lf 106115557187757) (lf 69825364418591) (lf 3391763))) (node (node (node (lf 188423) (lf 3375461) (lf 188423) (lf 188423)) (node (lf 128105521225897) (lf 128657893703776) (lf 128105521225897) (lf 128105521225897)) (lf 4765294659) (lf 68727060930605)) (node (node (lf 84672462880915) (lf 15704563818) (lf 84672462880915) (lf 84672462880915)) (lf 91880723694654925561987088) (lf 1053955576194228418) (lf 141303419314385)) (node (node (lf 50029725442067) (lf 14630920282) (lf 50029725442067) (lf 50029725442067)) (lf 106115288719529) (lf 52232641372183) (lf 141304359002337)) (node (node (lf 7084274890716363292816) (lf 119858981978166) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9298023808194401697964) (lf 140202699579599) (lf 3211559))) (node (node (node (lf 368657) (lf 3342703) (lf 368657) (lf 368657)) (node (lf 129204361715875) (lf 139654083887216) (lf 129204361715875) (lf 129204361715875)) (lf 117111747289283) (lf 1957999)) (node (node (lf 99516339658901) (lf 12080701492) (lf 99516339658901) (lf 99516339658901)) (lf 1482805) (lf 5436465223) (lf 2089143)) (node (node (lf 2214830101) (lf 98966247473176) (lf 2214830101) (lf 2214830101)) (lf 9150449853405433594024) (lf 8120885273) (lf 9482770506747171700960)) (node (node (lf 3020234789) (lf 136351925076026) (lf 3020234789) (lf 3020234789)) (lf 96114251527134608856825886) (lf 1153045214564843680) (lf 3326257))) (node (node (node (lf 253969) (lf 3391869) (lf 253969) (lf 253969)) (lf 12684992683) (lf 127007486189767) (lf 132507192090799)) (node (node (lf 100615582834835) (lf 15033491552) (lf 100615582834835) (lf 100615582834835)) (lf 1396146674501730326) (lf 8781650092566125297862) (lf 1040491)) (node (node (lf 6375612447) (lf 100066832859176) (lf 6375612447) (lf 6375612447)) (lf 35738222026805) (lf 14698496154) (lf 3383707)) (node (node (lf 56628003282983) (lf 119860189937736) (lf 56628003282983) (lf 56628003282983)) (lf 9371810785588751548574) (lf 1071984270166769830) (lf 3309885)))) (node (node (node (node (lf 873787397950718084) (lf 3244369) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10920724719606218145800) (lf 131955757547606) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 106115557105825) (lf 131407411765419)) (node (node (lf 663569) (lf 13422862408) (lf 663569) (lf 663569)) (lf 12819226795) (lf 1044949476249731208) (lf 1657386792661942320)) (node (node (lf 88520954929289) (lf 12215001142) (lf 88520954929289) (lf 88520954929289)) (lf 35737953542169) (lf 5704818709) (lf 17249067247)) (node (node (lf 53330676293661) (lf 123157382692916) (lf 53330676293661) (lf 53330676293661)) (lf 103916399665309) (lf 140202833862875) (lf 3277079))) (node (node (node (lf 1237127) (lf 3539301) (lf 1237127) (lf 1237127)) (node (lf 8560118009301034123428) (lf 139653010145376) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13624729795) (lf 139104396091627)) (node (node (lf 46731190509587) (lf 16912449541) (lf 46731190509587) (lf 46731190509587)) (lf 132503030849709) (lf 7315529805) (lf 9445818464107210014928)) (node (node (lf 102814874558611) (lf 15436226662) (lf 102814874558611) (lf 102814874558611)) (lf 136901614297241) (lf 14967038103) (lf 141304358904001)) (node (node (lf 8265006124671490523280) (lf 136351656640566) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 9298023808193998979228) (lf 9371950412022486253726) (lf 3408169))) (node (node (node (lf 368669) (lf 3457393) (lf 368669) (lf 368669)) (lf 1053937981860438178) (lf 954875284410613892) (lf 62129856897103)) (node (node (lf 6641530511650192507012) (lf 12483354682) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1387141674136010772) (lf 7449731143) (lf 1144050660230742198)) (node (node (lf 6241361941) (lf 109961363914776) (lf 6241361941) (lf 6241361941)) (lf 11584834534455803985946) (lf 8120868937) (lf 9482770504547611443392)) (node (node (lf 95119098552483) (lf 116561118134336) (lf 95119098552483) (lf 95119098552483)) (lf 140200686117051) (lf 23891640388) (lf 3473717))) (node (node (node (lf 647215) (lf 3383707) (lf 647215) (lf 647215)) (lf 15906250925) (lf 8486466154191170060422) (lf 140203907735727)) (node (node (lf 118209782161559) (lf 15704580202) (lf 118209782161559) (lf 118209782161559)) (lf 12819292327) (lf 62128917192777) (lf 876603)) (node (node (lf 6375858207) (lf 117659019165736) (lf 6375858207) (lf 6375858207)) (lf 33539064504365) (lf 68725718556749) (lf 3178765)) (node (node (lf 88858040197222780681601030) (lf 136352864600136) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1581121) (lf 136904835915977) (lf 3408193))))) (node (node (node (node (node (lf 548899) (lf 3391811) (lf 548899) (lf 548899)) (node (lf 100617059377319) (lf 123159530176596) (lf 100617059377319) (lf 100617059377319)) (lf 11806208975238779568160) (lf 136904835670185)) (node (node (lf 1302663) (lf 1106053) (lf 1302663) (lf 1302663)) (lf 1433647) (lf 44535120437257) (lf 140203773485231)) (node (node (lf 7896026202252887867526) (lf 16912449543) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 35737953558581) (lf 132505178595529) (lf 1711436585126035516)) (node (node (lf 10671579287) (lf 131952670539816) (lf 10671579287) (lf 10671579287)) (lf 68723839311925) (lf 53332690034775) (lf 3326221))) (node (node (node (lf 565253) (lf 3195229) (lf 565253) (lf 565253)) (node (lf 128104984289447) (lf 126458467762266) (lf 128104984289447) (lf 128104984289447)) (lf 7121298999747529801888) (lf 130857655943338)) (node (node (lf 1204243) (lf 14630469637) (lf 1204243) (lf 1204243)) (lf 8781505959783715651750) (lf 129206375243971) (lf 132507192074417)) (node (node (lf 101715631349897) (lf 13422362641) (lf 101715631349897) (lf 101715631349897)) (lf 66524816023593) (lf 1745044) (lf 17114718431)) (node (node (lf 106113677910169) (lf 138550545711156) (lf 106113677910169) (lf 106113677910169)) (lf 106115557138589) (lf 140202833862863) (lf 3178785))) (node (node (node (lf 79791760533807327459983364) (lf 3506535) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10994736874783114616866) (lf 139653412798566) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5704818755) (lf 139104396091597)) (node (node (lf 83418980732527781374738436) (lf 1105937) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132503030833321) (lf 13758980293) (lf 9445818463007429755056)) (node (node (lf 120409073901723) (lf 16643981329) (lf 120409073901723) (lf 120409073901723)) (lf 136901614280873) (lf 8120885333) (lf 141304224686305)) (node (node (lf 11476967587) (lf 116560715481146) (lf 11476967587) (lf 11476967587)) (lf 35738356211759) (lf 141302345490641) (lf 3244331))) (node (node (node (lf 1417361) (lf 3424633) (lf 1417361) (lf 1417361)) (lf 4094042157) (lf 56630687883331) (lf 69826438291535)) (node (node (lf 47832447000599) (lf 14227767303) (lf 47832447000599) (lf 47832447000599)) (lf 103366442524820) (lf 16040730831) (lf 16712016057)) (node (node (lf 12684894365) (lf 126454038577176) (lf 12684894365) (lf 12684894365)) (lf 855787295844155546) (lf 8120967193) (lf 3227907)) (node (node (lf 810740302977712260) (lf 128655746220096) (lf 810740302977712260) (lf 810740302977712260)) (lf 105015911309471) (lf 196819964190790) (lf 3424567)))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 1597573) (lf 1597573)) (node (lf 127005338427555) (lf 136353669906516) (lf 127005338427555) (lf 127005338427555)) (lf 141300197744829) (lf 1117020816129196200)) (node (node (lf 1695903) (lf 10201636888) (lf 1695903) (lf 1695903)) (lf 7449468967) (lf 114912455598217) (lf 9372026984762097385646)) (node (node (lf 18143619768341) (lf 10200743953) (lf 18143619768341) (lf 18143619768341)) (lf 35737953558569) (lf 132506252353741) (lf 17181941948)) (node (node (lf 14966579351) (lf 100067638165556) (lf 14966579351) (lf 14966579351)) (lf 95509714830349899919622172) (lf 69825498701855) (lf 3260687))) (node (node (node (lf 1613957) (lf 3318163) (lf 1613957) (lf 1613957)) (node (lf 128105521160357) (lf 138553095848026) (lf 128105521160357) (lf 128105521160357)) (lf 9445602264933327044768) (lf 8389533805)) (node (node (lf 10134659219) (lf 15435874309) (lf 10134659219) (lf 10134659219)) (lf 35737416605737) (lf 129207314800843) (lf 132507057856689)) (node (node (lf 828750302635278472) (lf 14362001425) (lf 828750302635278472) (lf 828750302635278472)) (lf 101717107974313) (lf 1761367) (lf 1153061708313116862)) (node (node (lf 123705863938201) (lf 109963377180726) (lf 123705863938201) (lf 123705863938201)) (lf 139100905971885) (lf 122610245099679) (lf 3227941))) (node (node (node (lf 7379382255801213173892) (lf 3342701) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129204227498147) (lf 139653681234026) (lf 129204227498147) (lf 129204227498147)) (lf 97926090784102505085681668) (lf 1080994218401956012)) (node (node (lf 99516339626131) (lf 11274616839) (lf 99516339626131) (lf 99516339626131)) (lf 8855234388183685070992) (lf 15906480325) (lf 2039991)) (node (node (lf 981886983818403986) (lf 17046683665) (lf 981886983818403986) (lf 981886983818403986)) (lf 136902151184537) (lf 6510272537) (lf 141303956250817)) (node (node (lf 3020202019) (lf 126456320278586) (lf 3020202019) (lf 3020202019)) (lf 69823350956063) (lf 140752589668560) (lf 3244337))) (node (node (node (lf 1679517) (lf 3187075) (lf 1679517) (lf 1679517)) (lf 7315365933) (lf 118210990497987) (lf 132507192090855)) (node (node (lf 84022336846697872777953286) (lf 14630469639) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1499191) (lf 14966972615) (lf 1024107)) (node (node (lf 2214846491) (lf 138548666662936) (lf 2214846491) (lf 2214846491)) (lf 103366643761306) (lf 14899962058) (lf 3449251)) (node (node (lf 30239321546787) (lf 139650862661696) (lf 30239321546787) (lf 30239321546787)) (lf 140200551833775) (lf 16040927463) (lf 3391803)))) (node (node (node (node (lf 1335443) (lf 3342663) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 123159664394326) (lf 26940786663461) (lf 26940786663461)) (lf 141300197744801) (lf 131407546245323)) (node (node (lf 139273) (lf 12482723845) (lf 139273) (lf 139273)) (lf 12819243183) (lf 8560226109437932765320) (lf 62129856716849)) (node (node (lf 88520954929301) (lf 12080021521) (lf 88520954929301) (lf 88520954929301)) (lf 66524279136297) (lf 8855446076609906966672) (lf 2089087)) (node (node (lf 35736342749209) (lf 116560312827956) (lf 35736342749209) (lf 35736342749209)) (lf 106115557187741) (lf 105784551419033653416149022) (lf 3522835))) (node (node (node (lf 319495) (lf 3391845) (lf 319495) (lf 319495)) (node (lf 128104984289417) (lf 131956428636256) (lf 128104984289417) (lf 128104984289417)) (lf 1450199766641705027) (lf 8389501005)) (node (node (lf 1220629) (lf 16107217008) (lf 1220629) (lf 1220629)) (lf 91882494582086001678942224) (lf 1053962173398221003) (lf 141303419314353)) (node (node (lf 10404368998033204142098) (lf 15033171985) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115288719513) (lf 1540282755446259734) (lf 141304359002305)) (node (node (lf 8264866511433774596240) (lf 123157516910646) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9298023808194401697948) (lf 8265145767599913156766) (lf 3227943))) (node (node (node (lf 630801) (lf 3375473) (lf 630801) (lf 630801)) (node (lf 129205167055019) (lf 138555109113976) (lf 129205167055019) (lf 129205167055019)) (lf 117111747322053) (lf 62129856929895)) (node (node (lf 117108525703317) (lf 12214255623) (lf 117108525703317) (lf 117108525703317)) (lf 1387141674337476644) (lf 6376005711) (lf 1892567)) (node (node (lf 4093911069) (lf 100065759117336) (lf 4093911069) (lf 4093911069)) (lf 9150449853405433594008) (lf 6510256201) (lf 9482770506747171700928)) (node (node (lf 3557105701) (lf 138550948364346) (lf 3557105701) (lf 3557105701)) (lf 106115691405495) (lf 1153045214564843680) (lf 3375413))) (node (node (node (lf 385041) (lf 3416479) (lf 385041) (lf 385041)) (lf 15906218155) (lf 127008023060679) (lf 132507192058063)) (node (node (lf 118207768879251) (lf 15435874311) (lf 118207768879251) (lf 118207768879251)) (lf 11437260579666835849238) (lf 1712209) (lf 1040475)) (node (node (lf 6375596059) (lf 102265856147496) (lf 6375596059) (lf 6375596059)) (lf 35738222026797) (lf 122060489179290) (lf 3178761)) (node (node (lf 56628540153895) (lf 123158724870216) (lf 56628540153895) (lf 56628540153895)) (lf 9371810785588751483038) (lf 136905372803303) (lf 3277119)))) (node (node (node (node (lf 1089541) (lf 3342673) (lf 1089541) (lf 1089541)) (node (lf 10920724719606218129416) (lf 136353804124246) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 141300197728433) (lf 130857723322570)) (node (node (lf 1187977) (lf 14227767301) (lf 1187977) (lf 1187977)) (lf 16040452267) (lf 1663051) (lf 1657386792527724592)) (node (node (lf 101715094462601) (lf 12482723857) (lf 101715094462601) (lf 101715094462601)) (lf 66524816023605) (lf 51132995510293) (lf 17249067231)) (node (node (lf 53330676293657) (lf 126455917625396) (lf 53330676293657) (lf 53330676293657)) (lf 139100906021045) (lf 123710025195679) (lf 3490073))) (node (node (node (lf 1368199) (lf 3359079) (lf 1368199) (lf 1368199)) (node (lf 8560081976655523119240) (lf 128658296356966) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 111063963566275) (lf 132507057873101)) (node (node (lf 46732801122323) (lf 16912523388) (lf 46732801122323) (lf 46732801122323)) (lf 106114751783081) (lf 6241755205) (lf 9445818464107210014896)) (node (node (lf 120407060603027) (lf 15704342545) (lf 120407060603027) (lf 120407060603027)) (lf 106115288703145) (lf 14430036119) (lf 141304358772929)) (node (node (lf 1335331) (lf 138550679928886) (lf 1335331) (lf 1335331)) (lf 1564735) (lf 1843297) (lf 3424553))) (node (node (node (lf 630813) (lf 3482023) (lf 630813) (lf 630813)) (lf 1417261) (lf 954875284611965060) (lf 62129856897071)) (node (node (lf 7822122132367603810436) (lf 12885426183) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11363464596172608667668) (lf 7449862223) (lf 2039929)) (node (node (lf 10805813403) (lf 116558433779736) (lf 10805813403) (lf 10805813403)) (lf 105016045559979) (lf 5704851481) (lf 3162371)) (node (node (lf 99517145063587) (lf 117660629778496) (lf 99517145063587) (lf 99517145063587)) (lf 106115691372719) (lf 23891640356) (lf 3506485))) (node (node (node (lf 9961593105864873607174) (lf 3441023) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12684992677) (lf 8486466157489772093574) (lf 140203773485287)) (node (node (lf 118208171532435) (lf 16107044871) (lf 118208171532435) (lf 118208171532435)) (lf 12819292311) (lf 101553310987325458780586000) (lf 745531)) (node (node (lf 10805829787) (lf 119858042454056) (lf 10805829787) (lf 10805829787)) (lf 33539064504349) (lf 68725718556701) (lf 3195149)) (node (node (lf 88859811084653856798556166) (lf 138551887888456) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 35738356260913) (lf 128108608430249) (lf 3440961))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3195205) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005338443943) (lf 126458065109076) (lf 127005338443943) (lf 127005338443943)) (lf 11806208975238511067168) (lf 1117024664621465800)) (node (node (lf 1433735) (lf 1187845) (lf 1433735) (lf 1433735)) (lf 3288719399) (lf 128106595147973) (lf 9372026984762366017742)) (node (node (lf 7896026205551489900678) (lf 16912539772) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 31339772813353) (lf 132506252353743) (lf 141304224653501)) (node (node (lf 12819095707) (lf 136350717116456) (lf 12819095707) (lf 12819095707)) (lf 68723839311917) (lf 69825498701915) (lf 3162383))) (node (node (node (lf 1122437) (lf 3277149) (lf 1122437) (lf 1122437)) (node (lf 101716168335497) (lf 128657491050586) (lf 101716168335497) (lf 101716168335497)) (lf 9445602264933595545776) (lf 1941613)) (node (node (lf 1543675923) (lf 14630821978) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 129207314784459) (lf 141303419363537)) (node (node (lf 720660063086346376) (lf 13422960712) (lf 720660063086346376) (lf 720660063086346376)) (lf 66524816023577) (lf 14295793812) (lf 17114718399)) (node (node (lf 123705863954585) (lf 139650057355316) (lf 123705863954585) (lf 123705863954585)) (lf 139101174472885) (lf 140202833862815) (lf 3211553))) (node (node (node (lf 79791760605864921497911300) (lf 3539303) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 102816082665643) (lf 131957099724906) (lf 102816082665643) (lf 102816082665643)) (lf 5167980613) (lf 139104396091565)) (node (node (lf 86321931657363) (lf 1187975) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607917) (lf 15906480331) (lf 2089209)) (node (node (lf 120409073868947) (lf 16644186232) (lf 120409073868947) (lf 120409073868947)) (lf 136901614280857) (lf 5839167513) (lf 141304224686273)) (node (node (lf 11476983971) (lf 117660227125306) (lf 11476983971) (lf 11476983971)) (lf 35738356211743) (lf 123710025113761) (lf 3309867))) (node (node (node (lf 1286277) (lf 3449251) (lf 1286277) (lf 1286277)) (lf 7315267629) (lf 56630687948871) (lf 69826438291503)) (node (node (lf 30238650327059) (lf 14228185172) (lf 30238650327059) (lf 30238650327059)) (lf 101167217803412) (lf 13893198023) (lf 141303956185273)) (node (node (lf 12684861589) (lf 128653061865496) (lf 12684861589) (lf 12684861589)) (lf 104466222637226) (lf 8120770585) (lf 3293443)) (node (node (lf 810742502000967812) (lf 131954281152576) (lf 810742502000967812) (lf 810742502000967812)) (lf 140200551866551) (lf 196819964190758) (lf 3473719)))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 1204359) (lf 1204359)) (node (lf 8486322024707362447494) (lf 138552693194836) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115691389105) (lf 1117024664621220008)) (node (node (lf 1695919) (lf 11275378728) (lf 1695919) (lf 1695919)) (lf 7449600047) (lf 128106595131529) (lf 9372022478413690945710)) (node (node (lf 2214797335) (lf 10201735192) (lf 2214797335) (lf 2214797335)) (lf 35737953558553) (lf 132506252353737) (lf 140754468831420)) (node (node (lf 14966841503) (lf 102266661453876) (lf 14966841503) (lf 14966841503)) (lf 95509714816837451367415836) (lf 69825364451415) (lf 3293455))) (node (node (node (lf 1105927) (lf 3342687) (lf 1105927) (lf 1105927)) (node (lf 128104447385737) (lf 139652607492186) (lf 128104447385737) (lf 128104447385737)) (lf 9445602263833815416992) (lf 7584194637)) (node (node (lf 10403094675) (lf 15436128358) (lf 10403094675) (lf 10403094675)) (lf 62126769446957) (lf 129207314768067) (lf 141303419347121)) (node (node (lf 828750302635262088) (lf 14362484822) (lf 828750302635262088) (lf 828750302635262088)) (lf 101717107974297) (lf 6376054855) (lf 141304359002361)) (node (node (lf 123708011454621) (lf 116560447045686) (lf 123708011454621) (lf 123708011454621)) (lf 139100905971869) (lf 140202699612367) (lf 3309861))) (node (node (node (lf 7379454313395251101828) (lf 3285391) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 129205167038635) (lf 136355548954736) (lf 129205167038635) (lf 129205167038635)) (lf 112713432342723) (lf 1135037413930401964)) (node (node (lf 117108525670547) (lf 11275395112) (lf 117108525670547) (lf 117108525670547)) (lf 8855301943827497320592) (lf 1062963875027697860) (lf 2089191)) (node (node (lf 1286173) (lf 17046839422) (lf 1286173) (lf 1286173)) (lf 136901614182553) (lf 8120885321) (lf 141303956119745)) (node (node (lf 3557072931) (lf 128655343566906) (lf 3557072931) (lf 3557072931)) (lf 69823216705591) (lf 123709957996704) (lf 3260721))) (node (node (node (lf 1679533) (lf 3219847) (lf 1679533) (lf 1679533)) (lf 11879686315) (lf 127007083520195) (lf 140203907735787)) (node (node (lf 84023517438318590189256710) (lf 14630838362) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1396149973103861798) (lf 16040714439) (lf 1024091)) (node (node (lf 2214846487) (lf 139648178307096) (lf 2214846487) (lf 2214846487)) (lf 104466155389082) (lf 14899962010) (lf 3482023)) (node (node (lf 56627600613411) (lf 116561655005256) (lf 56627600613411) (lf 56627600613411)) (lf 7084410014100092207262) (lf 15638257831) (lf 3178813)))) (node (node (node (node (lf 1597587) (lf 3178833) (lf 1597587) (lf 1597587)) (node (lf 10920724719606218145828) (lf 126458199326806) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 106115557171361) (lf 131407546245291)) (node (node (lf 270353) (lf 12483338298) (lf 270353) (lf 270353)) (lf 16040468655) (lf 1044945627757707400) (lf 1657386792662171728)) (node (node (lf 84122774184073) (lf 12080783412) (lf 84122774184073) (lf 84122774184073)) (lf 66524279136281) (lf 1744981) (lf 8523604031)) (node (node (lf 53330676293663) (lf 117659824472116) (lf 53330676293663) (lf 53330676293663)) (lf 139101174472891) (lf 123710025195735) (lf 3195157))) (node (node (node (lf 581639) (lf 3424613) (lf 581639) (lf 581639)) (node (lf 128105521160329) (lf 136354475212896) (lf 128105521160329) (lf 128105521160329)) (lf 13356277955) (lf 8389500973)) (node (node (lf 29138736029715) (lf 16643981317) (lf 29138736029715) (lf 29138736029715)) (lf 97318524526761) (lf 1679437) (lf 132506789224625)) (node (node (lf 102815008792731) (lf 15033573472) (lf 102815008792731) (lf 102815008792731)) (lf 136902151184567) (lf 14967038151) (lf 141304358969537)) (node (node (lf 8265006124671624773776) (lf 128655075131446) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9298023808194401632412) (lf 9371954918371161129118) (lf 3309863))) (node (node (node (lf 237573) (lf 3408241) (lf 237573) (lf 237573)) (node (lf 129205167022243) (lf 139654620758136) (lf 129205167022243) (lf 129205167022243)) (lf 918844288368394372) (lf 69826572574827)) (node (node (lf 117110136316053) (lf 12214919222) (lf 117110136316053) (lf 117110136316053)) (lf 1387141674337476628) (lf 7449747535) (lf 1892535)) (node (node (lf 6241394717) (lf 102264782405656) (lf 6241394717) (lf 6241394717)) (lf 9150449853405433495704) (lf 8120967253) (lf 9482770506747171569856)) (node (node (lf 3557138469) (lf 139650460008506) (lf 3557138469) (lf 3557138469)) (lf 106115691405487) (lf 140752589553824) (lf 3391797))) (node (node (node (lf 647185) (lf 3441021) (lf 647185) (lf 647185)) (lf 11879686309) (lf 127008023109831) (lf 132507192058031)) (node (node (lf 100615985504407) (lf 15436144742) (lf 100615985504407) (lf 100615985504407)) (lf 1396149973036613654) (lf 62128917192783) (lf 1040443)) (node (node (lf 4228112407) (lf 105564391079976) (lf 4228112407) (lf 4228112407)) (lf 35738222026781) (lf 68725987057755) (lf 3211529)) (node (node (lf 56628540137507) (lf 128656283091016) (lf 56628540137507) (lf 56628540137507)) (lf 9371810785588483047582) (lf 132506789404873) (lf 3350935)))) (node (node (node (node (lf 73733) (lf 3391829) (lf 73733) (lf 73733)) (node (lf 97318121824421) (lf 138552827412566) (lf 97318121824421) (lf 97318121824421)) (lf 141300197728417) (lf 130857723322538)) (node (node (lf 1319057) (lf 14228168788) (lf 1319057) (lf 1319057)) (lf 12819226791) (lf 120410416455883) (lf 132507192107241)) (node (node (lf 88520954912905) (lf 12483436602) (lf 88520954912905) (lf 88520954912905)) (lf 66524279119913) (lf 1531274456545656852) (lf 17249067199)) (node (node (lf 87046200935750735069642768) (lf 128654940913716) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139100906021037) (lf 123710025162959) (lf 3162395))) (node (node (node (lf 1630343) (lf 3408231) (lf 1630343) (lf 1630343)) (node (lf 8560118005452542083208) (lf 131956831289446) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1613893) (lf 132507057873069)) (node (node (lf 29139004497941) (lf 17046683653) (lf 29139004497941) (lf 29139004497941)) (lf 132503030849705) (lf 7315497029) (lf 8892402629997261095088)) (node (node (lf 120409073885339) (lf 15704662122) (lf 120409073885339) (lf 120409073885339)) (lf 106115288703129) (lf 122060220711062) (lf 141304224751857)) (node (node (lf 2617548835) (lf 139650191573046) (lf 2617548835) (lf 2617548835)) (lf 35738356244535) (lf 53332689952801) (lf 3457321))) (node (node (node (lf 630829) (lf 3252619) (lf 630829) (lf 630829)) (lf 3288703019) (lf 1630279) (lf 69826572574799)) (node (node (lf 7822230220957683957892) (lf 12886007872) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103916265447573) (lf 14027448523) (lf 25233924152)) (node (node (lf 10537361557) (lf 117657945423896) (lf 10537361557) (lf 10537361557)) (lf 105016045559963) (lf 8120868889) (lf 3187075)) (node (node (lf 99517413499043) (lf 119859653066816) (lf 99517413499043) (lf 99517413499043)) (lf 140200686117039) (lf 23891312676) (lf 3522869))) (node (node (node (lf 1302673) (lf 3473791) (lf 1302673) (lf 1302673)) (lf 15906218149) (lf 8486466157489704943750) (lf 131407411994831)) (node (node (lf 118209782145171) (lf 16107233392) (lf 118209782145171) (lf 118209782145171)) (lf 12282290327) (lf 114912858317001) (lf 13946306041454304903226)) (node (node (lf 10805829783) (lf 123156577386536) (lf 10805829783) (lf 10805829783)) (lf 68723570860085) (lf 105180088500219139439820828) (lf 3244301)) (node (node (lf 96218610196643) (lf 139651399532616) (lf 96218610196643) (lf 96218610196643)) (lf 35738356228145) (lf 136905372803273) (lf 3473729))))) (node (node (node (node (node (lf 1204357) (lf 3227973) (lf 1204357) (lf 1204357)) (node (lf 127005875314855) (lf 128657088397396) (lf 127005875314855) (lf 127005875314855)) (lf 11806208974138999439392) (lf 1117024664621465768)) (node (node (lf 1695879) (lf 1089553) (lf 1695879) (lf 1695879)) (lf 7449485359) (lf 128107132035271) (lf 9372026984762366017710)) (node (node (lf 7896026205551422750854) (lf 17046683655) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 31339772813337) (lf 123709085556937) (lf 17181941996)) (node (node (lf 14966579355) (lf 138549740404776) (lf 14966579355) (lf 14966579355)) (lf 68723839311901) (lf 69825498701911) (lf 3211535))) (node (node (node (lf 1220741) (lf 3342685) (lf 1220741) (lf 1220741)) (node (lf 128105521160359) (lf 131956025983066) (lf 128105521160359) (lf 128105521160359)) (lf 9445602264933595545760) (lf 7584194667)) (node (node (lf 1812111379) (lf 15033171973) (lf 1812111379) (lf 1812111379)) (lf 35737416622121) (lf 120410416439491) (lf 141303419347177)) (node (node (lf 828750302635278484) (lf 14227767313) (lf 828750302635278484) (lf 828750302635278484)) (lf 66524279021593) (lf 14295793812) (lf 17114587327)) (node (node (lf 123708011454623) (lf 102266795671606) (lf 123708011454623) (lf 123708011454623)) (lf 139101174472877) (lf 122610245099727) (lf 3178789))) (node (node (node (lf 110512261243017) (lf 3178861) (lf 110512261243017) (lf 110512261243017)) (node (lf 129204361732267) (lf 136355146301546) (lf 129204361732267) (lf 129204361732267)) (lf 5704851525) (lf 1135039063399416012)) (node (node (lf 99516071190675) (lf 10200743943) (lf 99516071190675) (lf 99516071190675)) (lf 132504104607913) (lf 14027432133) (lf 2040039)) (node (node (lf 837756402579759250) (lf 16912449553) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288604825) (lf 6510272585) (lf 141304224555201)) (node (node (lf 93469629776035) (lf 119859250413626) (lf 93469629776035) (lf 93469629776035)) (lf 69823350956087) (lf 141302345490593) (lf 3178801))) (node (node (node (lf 1417349) (lf 3473785) (lf 1417349) (lf 1417349)) (lf 4094009381) (lf 98530627489893313900199942) (lf 110621361578709332567638062)) (node (node (lf 47832446984211) (lf 14362001415) (lf 47832446984211) (lf 47832446984211)) (lf 103366241058964) (lf 14966972619) (lf 140754200363192)) (node (node (lf 846764701413228692) (lf 131951596797976) (lf 846764701413228692) (lf 846764701413228692)) (lf 104466222637210) (lf 1794139) (lf 3350935)) (node (node (lf 810742502202318980) (lf 136352327729216) (lf 810742502202318980) (lf 810742502202318980)) (lf 140200551866543) (lf 196819494158374) (lf 3522871)))) (node (node (node (node (lf 1335431) (lf 3227975) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 139652204838996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 141300197744825) (lf 1925227)) (node (node (lf 927837191354318982) (lf 12080685108) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702699) (lf 1044949476249747652) (lf 1974385)) (node (node (lf 2214797333) (lf 11274616849) (lf 2214797333) (lf 2214797333)) (lf 66524816023607) (lf 8265082710607389065360) (lf 16980476092)) (node (node (lf 8191210140627843104918) (lf 105565196386356) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557187765) (lf 69825364418639) (lf 3326223))) (node (node (node (lf 73735) (lf 3514795) (lf 73735) (lf 73735)) (node (lf 101716705222793) (lf 126458870415456) (lf 101716705222793) (lf 101716705222793)) (lf 1597507) (lf 7584194605)) (node (node (lf 10403111059) (lf 15704342533) (lf 10403111059) (lf 10403111059)) (lf 62126769446953) (lf 981897982156300482) (lf 132507057660081)) (node (node (lf 1269787) (lf 14630469649) (lf 1269787) (lf 1269787)) (lf 136901614297269) (lf 5839052823) (lf 141304359002353)) (node (node (lf 123708011454617) (lf 117659958689846) (lf 123708011454617) (lf 123708011454617)) (lf 7084401006900703232156) (lf 140202699612319) (lf 3162407))) (node (node (node (lf 237585) (lf 3309935) (lf 237585) (lf 237585)) (node (lf 102816082649251) (lf 138554572243056) (lf 102816082649251) (lf 102816082649251)) (lf 117111478853827) (lf 1135039063399170220)) (node (node (lf 117110136283283) (lf 12080021511) (lf 117110136283283) (lf 117110136283283)) (lf 8855301943827497287824) (lf 1695823) (lf 2089175)) (node (node (lf 2214830107) (lf 92369177608216) (lf 2214830107) (lf 2214830107)) (lf 7084382990303170461848) (lf 5839069209) (lf 141303419248833)) (node (node (lf 29140078370853) (lf 131953878499386) (lf 29140078370853) (lf 29140078370853)) (lf 69823216672815) (lf 140752589668512) (lf 3309873))) (node (node (node (lf 918828892453732484) (lf 3342715) (lf 918828892453732484) (lf 918828892453732484)) (lf 11611234469) (lf 118211393167559) (lf 132507192090831)) (node (node (lf 87421443301523) (lf 15033171975) (lf 87421443301523) (lf 87421443301523)) (lf 1396149973103861782) (lf 16040845519) (lf 1024059)) (node (node (lf 4228128799) (lf 98967321215016) (lf 4228128799) (lf 4228128799)) (lf 1548349) (lf 122060489179290) (lf 3547567)) (node (node (lf 30239724216359) (lf 117661166649416) (lf 30239724216359) (lf 30239724216359)) (lf 9371810785588751548590) (lf 15503777959) (lf 3195197)))) (node (node (node (node (lf 1597603) (lf 3211601) (lf 1597603) (lf 1597603)) (node (lf 10920724715757726105608) (lf 128657222615126) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 141300197728441) (lf 130307900137643)) (node (node (lf 401425) (lf 12885991488) (lf 401425) (lf 401425)) (lf 11745452199) (lf 1044949476249747592) (lf 1657386792662171696)) (node (node (lf 101715094462613) (lf 12214255633) (lf 101715094462613) (lf 101715094462613)) (lf 35737953542185) (lf 6241820741) (lf 1720444884026638398)) (node (node (lf 35736342732825) (lf 119858847760436) (lf 35736342732825) (lf 35736342732825)) (lf 103916399665325) (lf 123710025195727) (lf 3211543))) (node (node (node (lf 1122439) (lf 3457381) (lf 1122439) (lf 1122439)) (node (lf 6789194545579406164104) (lf 138553498501216) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13624713411) (lf 110016824881924623630434348)) (node (node (lf 29139004465171) (lf 16644087928) (lf 29139004465171) (lf 29139004465171)) (lf 106114751783085) (lf 5436448837) (lf 141303419117745)) (node (node (lf 120407194837147) (lf 15435874321) (lf 120407194837147) (lf 120407194837147)) (lf 101717107875993) (lf 122609976533143) (lf 141304358904033)) (node (node (lf 8265006124671624741008) (lf 131953610063926) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 9298010295745849426076) (lf 9371954918370892693662) (lf 3375401))) (node (node (node (lf 368645) (lf 3441009) (lf 368645) (lf 368645)) (node (lf 837765199746654370) (lf 139654889193596) (lf 837765199746654370) (lf 837765199746654370)) (lf 954873085387358340) (lf 69826572574823)) (node (node (lf 117110136348821) (lf 12482723847) (lf 117110136348821) (lf 117110136348821)) (lf 1387139475112755220) (lf 6375989319) (lf 1761463)) (node (node (lf 4093878293) (lf 105563317338136) (lf 4093878293) (lf 4093878293)) (lf 1531963) (lf 6510256153) (lf 9482770506746634698944)) (node (node (lf 88253503491431971867082756) (lf 109964048269376) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115691405471) (lf 7315431461) (lf 3424565))) (node (node (node (lf 385055) (lf 3359103) (lf 385055) (lf 385055)) (lf 12685025453) (lf 7896134315035445444742) (lf 140203907735759)) (node (node (lf 118208171548823) (lf 15704342535) (lf 118208171548823) (lf 118208171548823)) (lf 105015642742935) (lf 62128917192781) (lf 876635)) (node (node (lf 6375596055) (lf 116559507521576) (lf 6375596055) (lf 6375596055)) (lf 68723839311931) (lf 68725987057749) (lf 3227913)) (node (node (lf 56628540203047) (lf 131954818023496) (lf 56628540203047) (lf 56628540203047)) (lf 9371806279240076607646) (lf 132506789404841) (lf 3375425)))) (node (node (node (node (lf 172037) (lf 3473751) (lf 172037) (lf 172037)) (node (lf 101716168335525) (lf 139652339056726) (lf 101716168335525) (lf 101716168335525)) (lf 141300197695665) (lf 1071986469458493610)) (node (node (lf 1450129) (lf 14362001413) (lf 1450129) (lf 1450129)) (lf 16040452263) (lf 129206509478091) (lf 141303419363561)) (node (node (lf 101715631349909) (lf 12885426193) (lf 101715631349909) (lf 101715631349909)) (lf 66524279119897) (lf 1745092) (lf 141304358887647)) (node (node (lf 88521357631641) (lf 131953475846196) (lf 88521357631641) (lf 88521357631641)) (lf 139100906021021) (lf 140202833862871) (lf 3244315))) (node (node (node (lf 1122313) (lf 3424615) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034123400) (lf 136354877866086) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 4899512387) (lf 139104127639757)) (node (node (lf 46732801155093) (lf 17046741118) (lf 46732801155093) (lf 46732801155093)) (lf 132504104607919) (lf 7315628109) (lf 9445818464107209818288)) (node (node (lf 102815008776339) (lf 16107044881) (lf 102815008776339) (lf 102815008776339)) (lf 136902151184565) (lf 6510272597) (lf 141304224751841)) (node (node (lf 2885984291) (lf 105565599039546) (lf 2885984291) (lf 2885984291)) (lf 35738356244511) (lf 53332555735073) (lf 3522857))) (node (node (node (lf 9887797121271134814212) (lf 3375481) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3020251173) (lf 56630687899719) (lf 69826572574767)) (node (node (lf 1237015) (lf 13422362631) (lf 1237015) (lf 1237015)) (lf 103915996881045) (lf 14027448519) (lf 17249018089)) (node (node (lf 12684861595) (lf 119856968712216) (lf 12684861595) (lf 12684861595)) (lf 103916399583387) (lf 8120967241) (lf 3195139)) (node (node (lf 99517413531813) (lf 123158187999296) (lf 99517413531813) (lf 99517413531813)) (lf 140200686117023) (lf 195720318058532) (lf 3359031))) (node (node (node (lf 1433745) (lf 1105925) (lf 1433745) (lf 1433745)) (lf 15906349229) (lf 1646665) (lf 131407411994799)) (node (node (lf 6715326495144419672198) (lf 16643981319) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 855785096552431766) (lf 123709085573325) (lf 2072701)) (node (node (lf 12819112095) (lf 126455112319016) (lf 12819112095) (lf 12819112095)) (lf 35738221977645) (lf 105181121531399715726917660) (lf 3260685)) (node (node (lf 100616656707747) (lf 117661971955796) (lf 100616656707747) (lf 100616656707747)) (lf 96716463925156082222497824) (lf 136905372803241) (lf 3522881))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x282c50d853f1469 0x15542a18a1294b3 0x27fc2a48a0294b7 0x296652c8a5b94b6) (w 0x2976184830f131d 0x29744d4831b1315 0x26ac2a689ae94bf 0x15242a689f294c3)) (q (w 0x284c2af89ee94c7 0xc8c4b84a6394c6 0x26a2533c9a914cb 0x3542924a698636) (w 0x29b619b812a94d7 0x2722537c4370c35 0x1e1c03d4a718df6 0x1d7c436878694e7))) (q (q (w 0x7dc53ac00500f6 0x129c21d4a7783ea 0x29ee22389f294f3 0x15aa53ec38f06cd) (w 0x2a062558a7f8b5a 0x2a0e320863f00dd 0x2a0c387835f0c3d 0x27245188a37027a)) (q (w 0x28e437a86f10dd2 0x15c42b585ad09de 0x1c2a542c9351152 0xe741b2871d8e3a) (w 0x4f400c806f0492 0x28dc51c89c9028a 0x15b437586f10df2 0x139c253849d1462)))) (q (q (q (w 0x23c44548a850956 0x9cc1b24a85926a 0x22a4262806f150f 0x50c04783e7027a) (w 0x15aa544c93511e2 0x2a143858a890e36 0x10ea542c6f11472 0x1b1451a4a8988ba)) (q (w 0x2a360e485da9517 0x217c547c8790fbd 0x7f44be4a9185da 0x16b44cc808f03a6) (w 0x23c4542856b0736 0x28c43788a390286 0x22a449a813d1506 0x189441985db038e))) (q (q (w 0x1d6c43587789527 0x2a5e0028a9580be 0x149c50180bb0182 0x7340ea80b3085e) (w 0x2a4c16982d50032 0x1b7443087690faa 0xe6c4ef89990636 0x24cc47788a7072a)) (q (w 0x5141af836f11e2 0x1bc26284cb096a 0x57c49a88a904fe 0x19243418622914f) (w 0x15ac2d6808f114e 0x22a413f806f098a 0x57c347893511e2 0x1882453c14306be))))) (q (q (q (q (w 0x1d6c0024a93895a 0x2a6632985e48eb7 0x74c4be8201145e 0x1da441d87d505a6) (w 0x1b7442f88610ee2 0xe6c4ef89990636 0xdbc3758a37072a 0xa7c0474a9b83d2)) (q (w 0x28c430e862109d2 0x24d447881c71536 0x28bc10282a29537 0x1a6c3288653054a) (w 0x25f426684f30d2a 0xb4c2ec81d3087a 0x1dac3ea883310ae 0x2184431808f0ed2))) (q (q (w 0xc6c2b586dd0b5a 0x277c03789990942 0x28e41ca839d0736 0x1bac3788627146e) (w 0x2a6c00c8a931462 0xdbc49a88f11152 0x2a765418a369537 0x28e437886e91462)) (q (w 0x50c0a28a9b114e 0x57c1ae89351152 0x1d843bd48a786be 0x1e1c3bdc05f0ec3) (w 0x1a0c340808e8f0f 0xe74252806e9537 0x1ba43798a371442 0x187254fc9351152)))) (q (q (q (w 0x23c40478aa18d06 0x28843798a39126a 0x7a40e481c69547 0x1f542f282d3154b) (w 0x21843b887691076 0x2a9e18d86dd10be 0x194433d8a2f1516 0x2a8c09f80190c3a)) (q (w 0x1bc4cc84a3093e 0xe541ce839b13be 0x23c4454836f02be 0x1bcc51c8621126a) (w 0x2a2e51086ed146e 0x28dc510813d1505 0x28e431086e90de6 0xa84047868109d2))) (q (q (w 0x61449a88f11152 0x2aa61f38a389547 0x12a4510808f0de6 0x2aae49a88f1095a) (w 0x28dc556c72d0e15 0x288437986ed1472 0x2ac614e81c6955f 0x12ac037808f04fa)) (q (w 0x2aac00c8aaf027a 0x2a8c30e8623098a 0x23c449a8365030a 0xfa41b24aaf9152) (w 0x2ace51086f31472 0xd945518aab0c45 0x2a942ed4aab9566 0x1da43ef883305da)))))) (q (q (q (q (q (w 0x1b7442f88610ee2 0x26cc4ef8625061e 0x2a8c1f283d90c3a 0x2aac00c83650776) (w 0x23c451086f31472 0x2a965578a351152 0x28dc04786e91551 0x18743118a830956)) (q (w 0x50c09e83651546 0x24d447888a9154a 0x28dc541861c954b 0x28841b286ed1546) (w 0x22a455281450272 0x1bb454e4aa3926a 0x24d44548a211516 0x1ba545caa302be))) (q (q (w 0x1874311827f098a 0x28dc5418620953b 0x2a6c51c86e9153e 0x57c5458143153a) (w 0x24d447888a91546 0x2a0c1cf836a9517 0xe7c54f4aa38c42 0xdac54fc6e9146e)) (q (w 0x22a43748a371546 0x1ba551ca8b126a 0x1bb451b839f073a 0x22a425684a31442) (w 0xe7c5414aa5926a 0x2a2c1f4836c9553 0xdb2555caa31472 0x12ac0478aaf87ce)))) (q (q (q (w 0x2aa451b86ed1442 0x188c30e8a8b1152 0x2a8c51c8aab1536 0x2a2c1b588f1126a) (w 0x1bcc2b88a209517 0x2a5254dca8b06be 0x1c1a54ac00503aa 0xb52551c61b0e32)) (q (w 0x2a8a555c7690faa 0x28e449a88a91552 0x16b40474aa39536 0x28842b98ab38b5e) (w 0x28e45518a370dda 0x24d4478835f1536 0xd9a54dca8b04a6 0x28843798a390e4e))) (q (q (w 0xd9a551ca9b0ae2 0x1b3c52c471d8e3a 0x28da55bc6c5156b 0x1bcc51c86ed0e3a) (w 0x2a6c55185731442 0x11a453d8a028e3b 0x176421e843b0a4e 0x1b7443087691066)) (q (w 0x23c36889b3061e 0x4d44ef8a350032 0x1ccc396813902ba 0x1c3c38586251506) (w 0x95449a88f11152 0x2a2c38e8a9b04a6 0x2884559856a94f7 0x23c453d8a370dda))))) (q (q (q (q (w 0x29ee5458253126a 0x2a6e30d84ef0ad5 0x50c09e808f1506 0x1ba43798a371442) (w 0x22a438e8a7b1472 0x2a2c129893511e2 0x29ee0f982ec8e3b 0x20da551c0e305dd)) (q (w 0x219c2ec88378eda 0x2aee1eb83669573 0x6455ec1450ad9 0x28e451084ad1566) (w 0x23c445486e90dda 0x2a2c1298255126a 0x6342b64abf8e3a 0x1b1452c4ac186ce))) (q (q (w 0x2b02561c5150a56 0x12ac00c808f028a 0x1bcc54f8a21095a 0x95449a88f11152) (w 0x2a7e38e8a8b04a6 0x2ac06481b9031d 0x130c04785270e36 0xe7c00c806f093e)) (q (w 0x2a941af835b072a 0x23c4454870f0e0e 0x94c12a824d126a 0x28e4545871d0c2e) (w 0x6e655f8a37153e 0x28e43678ac31425 0x6e60dc8a03153e 0x210238ec3610ae5)))) (q (q (q (w 0x2a7e3f28a8b90b6 0x2a9607480e714ed 0x20cc55fc87310c1 0x2b1621e85dc9587) (w 0x2b1e1f483e7011d 0x914564c143011d 0x23c41ce836506ce 0x28dc37b8a21126a)) (q (w 0x2b2e0dc8a310dd6 0xd941b3829b1591 0x1bdc510893511e2 0x1c1a564c1b91462) (w 0x2b3e2b58acd898a 0x2b241cf806f0e32 0x288449a88a91596 0x28e43758a370dee))) (q (q (w 0x2b260dc8a310de2 0xe6c1af8aa71331 0x28c43758a3706de 0x13a42b54aa78372) (w 0x1bdc5108ac91597 0x2b1a564c1b91462 0x24d44788ac91596 0x1bc451c86f71442)) (q (w 0x1eda563c1b91462 0x179410a883b10f2 0xc0c15781f303a6 0x28e43918ac68f6f) (w 0x2b1e0dc8a310de2 0x1bc564c4c50ae1 0xd9c383839f073a 0x1bc438d8a389597))))))) (q (q (q (q (q (q (w 0x2b2c568c1b91462 0x28844788ab307ce 0x28e445489350dee 0x28c43758a370de2) (w 0x2a143874ab38372 0x2acc3758a37150b 0x6e451886f71442 0x2a9c0f288a69597)) (q (w 0x28d45178a330ca6 0x277c36286cd0c86 0x1bc56883950e0e 0x22a4565839b073a) (w 0x28e449a86eb146e 0x2884559813d0de2 0x229e0dc8a310dee 0x12843298aa70031))) (q (q (w 0x15ac51a8a2f1466 0x1cac36286cd0e5e 0x2884478835d028a 0x2b1c3788a390dee) (w 0x1bc1ca89df114e 0xe7c49a88a9073a 0x6e451886eb146e 0x28c437b8a210ada)) (q (w 0x2882553c8a70372 0x28c445386f70ada 0x28dc5538a850372 0x28c437b86eb1442) (w 0x9cc03741b98372 0x95400c48a7898a 0x9140474a85895a 0x50c25084a700de)))) (q (q (q (w 0x12740474aa7827a 0x64124824f00de 0x4f40a28143154e 0x2ace3358622954f) (w 0x1772563c2550c45 0x21e441d4acb888e 0x10b2569c7d315a3 0x2afc3ea4ad5874a)) (q (w 0x1cec2cf85d2957f 0x203e42e880e95af 0x1fa256cc8330bb9 0x21743d947e98ee2) (w 0x2b6e42d88668f67 0x218456cc76915b1 0x218c432885695bb 0x2b86568885e95bf))) (q (q (w 0x217c571c87910ed 0x2b9e41b87d895cb 0x21cc40e4ae98bba 0x21cc3ea82d6903b) (w 0x1ba576c86115d7 0x1dbc3ee43a7874e 0x2bbe163842c8fbb 0x29f256dcadb0f79)) (q (w 0x21cc4384a7d87b2 0x2bc6228851e90e3 0x2bce2d384ab0ae5 0x179257ac76d0f79) (w 0x2be64338af79516 0x10aa57dc39b06cd 0x18ac2ed4afd858e 0x2c060c683f495ff))))) (q (q (q (q (w 0x2c0e3b588630db9 0x2c1643188650ff5 0x1dc4583c85f0db9 0x1e72585c8771613) (w 0x1dac431479d90d6 0x1f7c43c87f690c7 0x2c3e229851e961b 0x1ba3cdc82f0f35)) (q (w 0x21cc4194b118c8a 0x2c5643987d49627 0xe2a576caed0db9 0x2c543fc47ed8fda) (w 0x2c6622e85e2962f 0x1ee258dc29d011d 0x195c2f24b1d9626 0x2c8632b85e2963f))) (q (q (w 0x1772588c6431621 0x1c5a591c0230042 0x21943dd4b258b12 0x1efe3b787be8f77) (w 0x179a593c3a50e15 0x2c1e58387711076 0x1c3a594c14506d9 0x1d9c3c74b2b8736)) (q (w 0x1e3e416876780f6 0x20a2416c38f05c1 0xcec577482990d6 0x2cbe22f85e2965b) (w 0x1fca3f7c86d0fdd 0x20c23f9c78b109a 0xabc10d4b3195a2 0x1da443086dc9667)))) (q (q (q (w 0x7f411e47d58faa 0x2cde1638424966b 0x1b72577c1af15dd 0x1ef43b68b3990ce) (w 0x2cee1d282e28f7b 0xd1c59ec1af0255 0x1bc1d4870a967f 0x2d0638386450c86)) (q (w 0xe9a5a1c1ad0b9d 0x81c11f43a78752 0x1d145a042078662 0xecc03483b09683) (w 0x10dc26184588763 0x2d1657385da8767 0x17623adc75d0eb5 0x1de402f475d888e))) (q (q (w 0x2d1e313875c8ef3 0xb4a5a4c6f11279 0x17925a5c31b06e2 0xdc42014b4d83d2) (w 0x2d46367892c969f 0x2d4e1e280e905dd 0x2d561338261080d 0x1d7a3c3c78700f5)) (q (w 0x189c2ec475f90da 0x2d6622485d896af 0x1c3a5adc1f30bcd 0x10f42934b5d8c4a) (w 0x1c463a1871096bf 0xbba5b0c7430e0d 0x2d960718b63877a 0x17925b3c3290859)))))) (q (q (q (q (q (w 0xe5448e4b698cc2 0x2dae1dd83cd0852 0x176a5b6c4f90d35 0x1dae43a876b106a) (w 0x21dc3b888310bb5 0x1dbe3b787fe8ee3 0x1c223ffc72f0e0d 0x20cc2ed48758e5e)) (q (w 0x24623b4c8610ed2 0x19442f14877866a 0x2dc6157869696df 0xb5a5b9c6c71271) (w 0x74c2ee4b7583a6 0x25225bcc43d16ef 0x7d42f24b7b8dd2 0x2dfe07c812a96fb))) (q (q (w 0x26c180831f121a 0xccc0954b81813a 0x14642ee433381f2 0xb4c5738aca9707) (w 0x219441f4acb83a6 0x1f8a5c2c87b107f 0x7cc2f247e390ca 0x2e263018911170f)) (q (w 0x125a5c5c0bf05ad 0x28404d84730bf2 0x2e3631285d888e7 0x1b025c7c6f51239) (w 0x28404f873d0be6 0x2e4e2aa89449723 0x21043b687e505d9 0x2e560e985da8edb)))) (q (q (q (w 0x2e5e1a880d506a9 0x2d7a5ccc0cf05cd 0x11745b74b9b8166 0x2e76312870896df) (w 0xb4a5cfc6530bc5 0x3540964ba183a6 0xc2418a8915121a 0x2e8e04e809b0602)) (q (w 0x2e961dd836f0845 0x214a5d3c68b0c35 0x152449a487990f2 0x2eae0f982f09753) (w 0x1b725d6c7230c35 0x18ac3814baf8636 0x2ece31585d89763 0x176a5dac0df05dd))) (q (q (w 0x12444924bb78c4e 0x10f40e485dc9773 0x1e263c4807a9777 0x2ef61778aa505d9) (w 0x27c04e833f15a9 0x120e241821a95ab 0x24625dfc85b10b1 0x2daa5c0cba31702)) (q (w 0x10aa5b5c09f013a 0x2741dd8b6b10ee 0x18e449e4877813e 0x27c32886610d7e) (w 0x113c23e4b6b8142 0x231404084970932 0x207a5d1c0a10136 0x15244964bc19516))))) (q (q (q (q (w 0x2f1605783669787 0x1a523aec62b0eb9 0x20043f34bc78c56 0x1f7e58487de8fcf) (w 0x2ee241ac8651069 0x28404d845d08be 0x2ee6157869a9613 0xb4a5e4c5fd1745)) (q (w 0x2f360e78bcb86fe 0x2f3e013802b0a4d 0x2f4601381651621 0x2cc62f18b310bb1) (w 0x2cc25e9c4370961 0x2b9c1694bd588be 0x1e16435878497af 0x2f6636286cf1435))) (q (q (w 0x2e525edc901011d 0x1b025ebc1d317ae 0x2c6a5eec2bd0cf2 0x1db42f14b1b8076) (w 0x2f7e37d8a248edb 0xc2c5f0c3bd05d9 0x1ac03683ae97c7 0xfc404483ee97cb)) (q (w 0x57c566806e87df 0xfc62b6856b04fe 0x1a43254be78e16 0x1ba45074be980d6) (w 0x1cd45f6ca0d17d7 0x21ac4064bef8e82 0x1f1e23387c7101b 0x191e323806d0c91)))) (q (q (q (w 0xdb41b2815f1539 0x2fc63748a0c8c93 0xe4c06e4bf38e8a 0x1bcc5004bf5871e) (w 0x20ea5fcc5a717ef 0xe545f8483b90f2 0x2fc25fdc42510f3 0x1b2c36b8a590e8e)) (q (w 0x28225fec6d1141e 0x2fd40964bf397e6 0x11c52c81af084e 0x1b2c36b889d01e2) (w 0x28325fecbfd0662 0x256a5ffca070dd6 0x27b2600c9ff0aa2 0x30045fe8c038a9a))) (q (q (w 0x1b2c50586d713fe 0x30160238b3e97fb 0x27fc52c855112b6 0x1b2c36b8c079416) (w 0x1b5c4ff8c0317fa 0x2cf25fec6cb1416 0x50c0c74b3d808e 0x56c0d94c03834e)) (q (w 0x1d045f64c0982f6 0x30363768a009817 0x72415281e9046d 0x21042ed86970bca) (w 0x21cc42d883310b2 0x281a607c86110ce 0x1b3c4ff4c118dee 0x2804542856a9827)))))))) (q (q (q (q (q (q (q (w 0x227437886f3140e 0xe541b28a8591ca 0x283c29c8beb141a 0x14e64ff80f31826) (w 0x16ac0c18a8506d1 0x1bcc50088e501fe 0x2fc41ca8bfd178a 0x304c4ff8539141e)) (q (w 0x1244265870c8a73 0x23c037846f09fa 0x109c15d82c10352 0x24a444e8395084a) (w 0xac2542c04711ca 0x13cc42e86990f96 0x10c42258491100e 0x8dc0e485dd087a))) (q (q (w 0x2c840f481f708ba 0x20cc42c8841163e 0x21cc42d862d0c5e 0x8444308867181e) (w 0x1242403c65708fe 0x1c3c235844d0992 0x70c137801900de 0x264c0638365105a)) (q (w 0x1d4440386dd0612 0x24a450486cf141e 0xfe447289271136 0x108459e8bfd135a) (w 0x58420e86c91416 0x227402381290256 0x83c14b8364900f 0x180411f82410382)))) (q (q (q (w 0x2394210841d100e 0x11c0958bfd0bc2 0x1ba43678a0e900f 0x201c5428a0d13fe) (w 0x27fc023812b0346 0x302421148078a72 0x13bc0474a8586ce 0xecc29e81870c36)) (q (w 0x189c2798a070922 0x8cc34b86990c4a 0x2a141b382a50576 0x1ba450683950e8e) (w 0x21644728929113a 0xc5436e886710b6 0x282c4ad8bfd135a 0x2cf650786011412))) (q (q (w 0x2802607c25506c9 0x2fe4379808f0b56 0x2cf25fcc8e51252 0x283c32b8b2108ba) (w 0x21043008a090d9e 0xc5436e886710b6 0x282c5fe89ad12b6 0xe543a38a84967b)) (q (w 0x7242ed862b141a 0x2832542c9290472 0x1a5c312862b0e1e 0x7a454282a50836) (w 0x21cc4198657163e 0x216c420885910c2 0x256c18a86dd10ce 0x283c5f98bfd135a))))) (q (q (q (q (w 0x2fbc5058b3d0d9e 0x14e6403853913fe 0x1a5a542cc0906cd 0xe5421282a5173a) (w 0x216c42c86e9141a 0xc5432b86dd10ce 0x2cf64ad8bfd135a 0x2e7650482c717f5)) (q (w 0x282c3678a0f167a 0x27fc40385390d92 0x1ec3f983d08a73 0x17321e8c6590cb6) (w 0x1b4c50247f38a0e 0x14e64ff8539100f 0xd9a59ec73b14b1 0x106c5e281070306))) (q (q (w 0x14ac39a8b3c9827 0x5f408347358a72 0x2cf61ca8423178a 0x2fc25e2c0ab17e9) (w 0x2ff429c852b167a 0x304c39a8a0f11ca 0x14e42958bfd11ca 0x2cf6023812a8e6b)) (q (w 0x125a5fac1c506c9 0x301a609c4f308ba 0x14e45f7852b0e6a 0x30560e181e48e6b) (w 0x305e056815d01b9 0x6bc0968bc5084d 0x30661ca870c978b 0x1ba434b8a0d0c4a)))) (q (q (q (w 0x307630186e69837 0x283260fc1af14b1 0x3086312862b1832 0x227452c8bc5180d) (w 0x14e42958c1d008e 0x1cd460e4bc58e6a 0x201643688048e6b 0x256c39a85511415)) (q (w 0xb5229cc539178a 0xd9239ac36f0166 0x13d43e34bc586de 0x1a540ea84310562) (w 0x1f1e2ed85d90d2e 0x15b2603c25306c9 0x94c5fc856b154e 0x22743138a0706ca))) (q (q (w 0x1bcc50088e51252 0x7dc3e38b20954f 0x1d843e447c7963e 0x2fca3b0c2b100be) (w 0x283c3698a050cae 0x2a9c3e347c98d9e 0x238c5f687471406 0x21cc41983f9124e)) (q (w 0x216c420885910c2 0x27fc50586dd10ce 0x283c3e48bf3141e 0x27fc36986cf140a) (w 0x264c20b847f0422 0xd245fe89ad0676 0x256c2a885390602 0x14e41a48a0b068e)))))) (q (q (q (q (q (w 0x1b3c2a889fe8f8f 0x112c41588088f93 0x1a5415884b70f9e 0x176c2ec81d50d2e) (w 0xfe4493889b1842 0x2a1654284289013 0x2fc23afc75f0009 0xb1c30086bb0c72)) (q (w 0x198432b8a071412 0x1f2450788070ca2 0x282c1a3895b0f8e 0x10a2553c5390692) (w 0x2fc41ca8b11035a 0x20225f9c50d0d86 0x30840fb85d90862 0x21644208b21163e))) (q (q (w 0x219c439885b1066 0x1f2450786dd10c2 0x256c19d89930f8e 0xc041a48a0b068e) (w 0x2ff44d6847f0a72 0x2a12404caa70422 0x24a444e887917e6 0x202450482c70c02)) (q (w 0x256c3e387c9141e 0x14e41a48a0b068e 0x15444ff880713fe 0xd24505834712b6) (w 0xe5438545398a72 0x28343628bea8f8f 0x1b023e4cbef0f8e 0x2802403c6bb0992)))) (q (q (q (w 0x1b3430245758aea 0x17c41587809013 0x20ce36986048f03 0x1d1c420c55f1405) (w 0x1cec4204879941a 0x1f24505853913da 0x14e44f6887917d6 0x27fa43cc7c91416)) (q (w 0x15944ad4a858a9a 0xb525f5c347154f 0xbb21c4c0bd0712 0x2a9a5f7c28d0516) (w 0x109c2af8a03035e 0x21e429c89ed071e 0x186a553c7c91416 0x157c4f64bf3894a))) (q (q (w 0x2fe63e48a0b0a72 0x14e44f686cf1509 0x308650787c91416 0x1ea611c27304b1) (w 0x1ba461047858f0a 0x1c340d68a82984b 0x30945068395084e 0x24a444e8655140e)) (q (w 0x2fe45018c2110f2 0x308443c8bfa97f3 0x2fec1528c1a97f7 0x219c42d885917f2) (w 0x2a9c4c983090dba 0x308443c8bfd135a 0x21e45ce87c91416 0x9341b248599842))))) (q (q (q (q (w 0x21e6541870890b7 0x14e44f68beb10b1 0x1ba29cc7c91416 0x281a3e4c63b0c7a) (w 0x61c1b348598de2 0x2e760ad8426954f 0x15c23ebc8650fad 0x11c09648658c2e)) (q (w 0x2fe61838aa297d7 0x2fee29c83d91815 0x125a5fec4ab09e1 0x19f430d4c0b808e) (w 0x2a344164c1b8956 0x3086255861a951b 0x15c2612c6390e11 0x12ac3118c2786c2))) (q (q (w 0x1bcc5038a010cfa 0x30744f64c298de2 0x1b244ff83490a8e 0x1f1c5064bfb97f6) (w 0x2fec501874d0dd2 0x2fee29c83d9141e 0x30ae25585a70ad5 0x1bc43798a071402)) (q (w 0x30be27e8490985b 0x1b62618c4ab0c41 0xf541eb808f185a 0xf4c50788e51252) (w 0x30a429c83d917f6 0x24a41ea83d7011e 0x14e41ec8a0f11ca 0x2fee255856a8a73)))) (q (q (q (w 0x100a614c06d0771 0xb32616c19b0632 0xac1d94c3384da 0x2f4e2618bd28767) (w 0x302260bc027182d 0xa40f14c09813a 0x78601481e083c7 0x116a0f2c02903c9)) (q (w 0xac22a445b8056 0x1166015845888ab 0x6d2107c03b041d 0xa40f341b5813a) (w 0xb3604f82cc83cf 0x832083c039020d 0xe4081420d8076 0x41601c81048207))) (q (q (w 0x3fa080c0390201 0x2740d940ff8072 0x12e01b804a8367 0x6da024c0370091) (w 0x2740d841b7813a 0xb3e04f82ce8363 0xb2a164c09f0591 0x9c06e42cb813e)) (q (w 0x36e01380da81bb 0x144206cc02701b1 0x28428945118142 0x143e050850e8a27) (w 0x115a026c0370099 0xf423d44578056 0x11e601e847888f7 0x11f223bc03d08ed))))))) (q (q (q (q (q (q (w 0x1d0456a447d807a 0x30ce04f8c3295ab 0x306261ac33f1059 0x9bc60a4c378e82) (w 0x11600e8044982b 0x13ea00ec01d0085 0x8c22540438132 0x119e01a84668897)) (q (w 0x7ea0fcc03303f1 0xc407541fb8066 0x75e01081d681d7 0x30a158c0970561) (w 0x2540ce40c3803e 0xace04b82b2833b 0x2cf2076c03101d9 0xd3460e44fb869a))) (q (q (w 0x29de0198a769873 0xf42552c0311549 0x1d8c00243d18cae 0x163b280048ec7) (w 0x17a3b2c77f00bd 0x1e0c02f477d8efa 0x1dfe3c5807a80bf 0x2a203dc78d00f5)) (q (w 0x1e4405447838f26 0x10ce40184328153 0x208237ec86f0df9 0x20043c1478b905e) (w 0x1e3643987ea8f07 0x10ca054c8730151 0x21ac3d7443390e6 0x1e4e43587c08f23)))) (q (q (q (w 0x1ea23cac86d0f29 0x21b441147a990da 0x1dde42e87768f5f 0x1d8a3d5c85d0f55) (w 0x21343e6476390ba 0x1d9642687648f83 0x20423bfc84d0efd 0x20ac00247cd9056)) (q (w 0x1ee415807a800b 0x17a3e8c7f50fa1 0xe400c405f8fea 0x21e04380188073) (w 0x623f5c87f0031 0xdc00c402d805a 0xee01d8018806f 0x6201ec03d0031))) (q (q (w 0x21400c40838106 0x1fd64618018810b 0x62400c8c50031 0x236400c480391da) (w 0x208646680189023 0x62411c8f50031 0x234400c482b9192 0x21364708018905f)) (q (w 0x6242ec8f90031 0x240400c486b9212 0x21be478801890db 0x62439c9050031) (w 0x237400c487f91aa 0x231647280189187 0x62464c8e90031 0x34047401991fa))))) (q (q (q (q (w 0x3e007808e801b 0x23a008c011011d 0xbc022408f9106 0x76017801c808b) (w 0x72022c0930089 0x94025401d8126 0x12601280488097 0x30ca026c0250099)) (q (w 0xa460a4883851e 0x1fae00d87ea919b 0xda016c8810059 0x221c3fa4037804a) (w 0x200644488008feb 0x200a047c889011d 0x22544084803914a 0x208644688209023))) (q (q (w 0x20aa411c8ad1045 0x223c417482b9116 0x213644c884c905f 0x21aa42ec8b110b9) (w 0x22dc436486b917e 0x21be454886e90db 0x21fa439c8bb10e5 0x225c461487f9122)) (q (w 0x226644e88c49113 0x62452c8a11191 0x2c3420040199166 0xef418581f305da) (w 0x66c19084069163 0x186c13986229167 0x230e256843a9177 0x23161de830b0801)))) (q (q (q (w 0x147a464c3171741 0x234625684a508aa 0xb94171827b03c1 0x22ec32748d5819e) (w 0x1ac0a348d98c36 0x26542a489a091bb 0x152c4b448e19332 0x2352472ca351436)) (q (w 0x114446c48d58026 0x152445248e9886e 0x158c4ae48ed90de 0x9b430e48f18a92) (w 0x23e637789c691eb 0x15444b048fd8dda 0x26c2478c8f11426 0x132480c95f01c6))) (q (q (w 0x62c083404d8136 0x239647888e4920b 0x27e2484c4530921 0x158651a89690ac2) (w 0x2c364f9856312b1 0x2c342af856512c1 0x1ba44ea45618ac2 0x16da60ac6ef161b)) (q (w 0xb92619c0870106 0x16da61dc029004e 0x30f6277868b0112 0x26245218b5b1379) (w 0x18ac3148a44987f 0x310e31485d89883 0x292a622c187028d 0xf344d44c478c52)))))) (q (q (q (q (q (w 0x1bac5124c498782 0x13ac23e4c4b8dda 0x4160c58104989b 0x313e27584e70875) (w 0x314637786eb1399 0x139c31188bb04ad 0x1f2430d4c53811a 0x9543e4861c98ab)) (q (w 0xa6c14f81c698af 0xc54189894e98b3 0x25c4193895298b7 0xe8c1714c5b98b6) (w 0x1bac42e4c5d81ae 0x31863758a1698bf 0x318e27b84f50f0d 0x125a632c2550c91))) (q (q (w 0x187a270c4e109d6 0x160c5164c67848e 0x2842634ca39143e 0x284a2c2c5850b0e) (w 0x31a42c28a210b1a 0x1bd437989c68b0b 0x23261b888c898d3 0x31ae4b7830912e1)) (q (w 0x31ac189831d1315 0x263a636c6dd18d7 0x25ba637c975063a 0x31be63783230636) (w 0x1c1a57bc1f315ed 0x31c6566843b0996 0x1c1c38583a91505 0x31d637d8a2c98e7)))) (q (q (q (w 0xabc4584c778dea 0x3400788029163 0x27aa498c9310022 0x22fc4a68a4b18e6) (w 0x31ee1e682ee98f3 0x100263ec34b0dcd 0x27b263fc2af062e 0x27ca640c53f0a8e)) (q (w 0x32066408a030a82 0x320e52284f913e9 0x2da2642c2af0d31 0x73c1694b6983e6) (w 0xabc20041cf86f2 0x17745cd82d686f3 0x321e5898b151737 0x23144b683391379))) (q (q (w 0x74c6434c899166 0x24dc47987869917 0x323663786dc926f 0x212e31b805f1095) (w 0x2c82647cae705ad 0xc740e74c9188ba 0x324e0568c44839f 0x5940378acd0ae2)) (q (w 0x9fc5e78be70a46 0x2f4a5f3c70b0e0e 0xfc43834c9589ce 0x324c29343f18e16) (w 0xe9c56684cb0ae2 0x74c2ef4c938752 0x32664308b13192f 0x74c3eac7d505a5))))) (q (q (q (q (w 0x18b427b86949937 0x327e1b78c9a993b 0x3286008800d0075 0x253452b8be7141d) (w 0x328e63b83570dea 0xdec652c0c105a9 0xdc40ca840286f7 0x32a6125861c994f)) (q (w 0x279258bcb1705a9 0x2782655c9e30caa 0xa2c10a4cad8cae 0x25c10d4287850e) (w 0xef44de428b8126 0x1b2450f4caf93d6 0x155452a853f1963 0x852651cca30dea))) (q (q (w 0x71412b47b98f72 0x32d637a8a569967 0x328e65186f51471 0x266a65bc36f0e15) (w 0x1e1a65cc99f0cae 0x324c1f84cbb8892 0x2692649c7070e16 0xc7464d4cbd8dea)) (q (w 0x328c1ab8c14997f 0x330607c81289947 0x21b2661c6cb11a5 0x3c4104cc5801e) (w 0x15f43b28824998f 0x15d62bb8574904b 0x20ba664c549143d 0x24540068011001e)))) (q (q (q (w 0x333654886dc9997 0x3340b34ccf83e6 0x334e0598b7499a3 0x33564338a8b0bd1) (w 0x335e4d48745136d 0x33660ae80ad01b1 0x15c266dc1d3042d 0xdbc5ae4cdd830e)) (q (w 0xc7464d8c9719bf 0x30b61b88c2c9937 0x12c266eccdd0ad5 0x189c4f14ce189ca) (w 0x31fe1b88c7e99c7 0x318a672c1e9163d 0x1b5c4954c638132 0x33a6261857099cf))) (q (q (w 0xb5c0598b5f1935 0x2c545898a5703a6 0x295418e86dd10c2 0x1a525afc6f51312) (w 0x283a27bc4f7097a 0x29545af8c9b8aaa 0x1df25afc6f51472 0x74316862f0eee)) (q (w 0x287c2e085470d36 0x25b40c8819916fe 0x101c644803f137a 0x1fe410d88c51166) (w 0x1f6458a8bbf15ea 0x252c45e81d31192 0x2944157831706e2 0x26243a089eb0e7a))))))))) (q (q (q (q (q (q (q (q (w 0x28e46518a5716be 0x86e1ab8c150dea 0x11522e0ccd90a4d 0x231621b88b38986) (w 0x7b42f24b5f8a3e 0xc840cd840483db 0x86e10d8cbc96ff 0x322618e831713cd)) (q (w 0x328e021805f1035 0x72675c5950b9d 0xcca00ec7850ee6 0x2842ea4773835e) (w 0x14a444e4ced813a 0xa2a294c0270056 0x25c34c4cef83a6 0x74c5db4cf18132))) (q (q (w 0x1e3e3c78592976f 0x173a679c27f075d 0x2ec3b14cf5835e 0x6fc12f824299ef) (w 0x97e55f82d4837f 0xfc255fc7430e15 0xb1435f4cf98b2a 0x327e18e8c9e99f7)) (q (w 0x286a67ec43d0a3d 0x4b267fc5650a9e 0x4401c4d01835e 0x1b745294d03801e) (w 0x341e02384949a0b 0xbc2684c0b505a9 0x3fa685c2ef0512 0xcf44164d0d8306)))) (q (q (q (w 0x2a560e68a949a1f 0x24d4007800d10dd 0x344e0dc89c89a23 0x6e45384d158dde) (w 0x345e1f2836494e3 0x6c268cc1650a45 0x175420a8d1b8302 0x346403784c90b96)) (q (w 0x3476383870b04fe 0x148c66c88d10ae1 0x342c1e2878491a3 0x2c4c42a4d1f85de) (w 0x33f42ec4d2196e2 0xdac14c8c229a47 0x5ec2e64d2586ce 0x34a656f86dc9a4f))) (q (q (w 0xddc4584d2b8d2a 0xbb40ba83d09163 0x2b4454785e505e2 0x2f5c0f988310706) (w 0x148c50743d1972a 0xb54696c0b3017e 0x283a697c8390fba 0x34ce28f8d318a8a)) (q (w 0xe0c69785d9087a 0xd241a689eb12da 0x241c37783d11312 0x1b2450f83011296) (w 0x1b2c4de86c71486 0xd9c138836c9a5f 0xdb413883b89a6b 0x147c5074d3786ce))))) (q (q (q (q (w 0x1b246998a1e9a73 0x2aac3f04d3b92da 0xdaa69ec2ef1557 0x34cc4b64d3f84e6) (w 0x34ce3648a1f069a 0x2f5a6a0c6e10e15 0xc043128d4106de 0x1b843838d331312)) (q (w 0xa9432886ba9a67 0x18ac10a85e514a2 0x2bd45458bd70c4a 0x74c1c182d30fb2) (w 0xd2c4c489eb03e6 0x34cc52b8d3b069a 0x290c37186e10602 0x34ce36589bd0d8e))) (q (q (w 0x2fbc07480e30039 0xbc410b845f08ca 0x2a3c3df8c3f0bca 0x1774418883915a2) (w 0x241c4c481f303a6 0x7652189bd1296 0x1f2c0cb82b3080d 0xe0c3ba87770ef6)) (q (w 0x2f40cb8110842f 0x11f41178496817b 0x283c286844f0d86 0x4440cd85451472) (w 0xb4a3baca1f0602 0xe0c21e830115d2 0x17523bbca5713d6 0x34bc52887cb8a1a)))) (q (q (q (w 0x133c5394ae98dc2 0x18cc528877b0eea 0x28e457486250c56 0x2f408881910336) (w 0x1b844a58907117a 0x342c3ed879b0dc6 0x1f4c54782ef078a 0x25b4071838305aa)) (q (w 0x741a489eb069a 0x1b2450f8d33087a 0x1b2c4de83010d8e 0x44621a847c817b) (w 0x2f221ac62b1a5d 0x74108847f008a 0x1b2450f8d33087a 0x11618086cb0d8e))) (q (q (w 0x85c022854f13f9 0x8444a588bd0c66 0x342c58a87f903aa 0x34b416a87d3151e) (w 0x25b407183830eee 0xd244f589bd069a 0x287c699843d003a 0xc0436586c70d92)) (q (w 0x125a022ca57086a 0x1142ec40bd8a1a 0x34b416a87d9106e 0xd344f5896d0706) (w 0x287c180801d0692 0x10f436586c70d92 0x15c2022ca571a66 0x132c0374217827a)))))) (q (q (q (q (q (w 0x10d6383839d073e 0x1dde5f387758e16 0x27523cdc6f71495 0x22fc3bb8c770eea) (w 0x287c3708d31129a 0x1160228d330d92 0x25b41a6843d0039 0x287c1808d33008a)) (q (w 0x7636386cb0d92 0x1161d583ad00dd 0x1dd6231846514e9 0x179a3edc5fd0931) (w 0x1a43264a759782 0x3541714ae980d6 0x176a685c3451783 0xe143814d2d83aa))) (q (q (w 0x139c2b846358c6a 0x225637a88949a5f 0x62698c6e9117d 0x110c54b4d338c56) (w 0x195c3db4a978892 0x34ee37988028f6f 0x6d26a0c6390c35 0x350e096812902fa)) (q (w 0x33025b6cbbf16d9 0x177a6a2c027004a 0xabc10a4d47991e 0x352e60a88729a93) (w 0x22fa6a6c6e910e5 0x1da436e4895912a 0x10aa6a7c1d30ed3 0x1b744364d51835e)))) (q (q (q (w 0x35561e382ec9aa7 0x9408681251115 0x4360c880df004e 0x18726abc6ed1005) (w 0x149444c4d5984a6 0x2f2e0ea8bca9ab7 0x357610183db05fd 0x1a5a6afc7470e15)) (q (w 0x10026b0c2a917de 0x1c5a0a9c40502a6 0x2c926b1c65d0b1e 0xefc6534b258cba) (w 0x329e61d888e877f 0x9c01483a505cd 0x359e1ca83649acb 0xc4c57ccaf90db9))) (q (q (w 0x15544364d6983e6 0x1c2a18d5a9ad7 0xac013800b0012 0x1c362886d0057) (w 0x15b26adc00b0012 0x16bc2b54d6d8286 0x35c636788a49adf 0x2c00480071ab6)) (q (w 0x1b3c01588a09ab7 0x35ce23285e28057 0xbc26bac6cf11d9 0x356c44a4d778fce) (w 0x9c0128d00912b 0x964615808e9a03 0x60c14781070292 0x7a41b38365046e))))) (q (q (q (q (w 0x37c17782f10776 0x9400480070052 0x2244184806700ca 0x2a3c1a38895072a) (w 0x1d1459b406590be 0x94032812880cf 0xc2436e8347004e 0x2f3c44c40659122)) (q (w 0x24005855d011f 0x30ae4158b37800e 0x24003887300ca 0xd1c68040658016) (w 0x22fc37480649a03 0x12f42ee40659ab6 0x9ac1c587f10f02 0x55c1fc88870036))) (q (q (w 0x2c546a782d705a6 0xc2436e88611626 0x20841ab86e903a6 0x2c004800700ca) (w 0x22544488d5b117e 0x223c6b28d4c80cb 0x2c004800700ca 0x1b9a032cd5b117e)) (q (w 0x34c21c5c74b0bfa 0x1d0438547f19ab6 0x21cc6adc3951a63 0x225403288b70fe2) (w 0x1960058009000e 0x21cc3f8c73f0e15 0x24003836f0706 0x148c44c48958016)))) (q (q (q (w 0x1b2445080270a8a 0x359600380090016 0xf1c6bcc6c5117d 0x359459b886c9af7) (w 0x2cde00380090016 0x4b46b2c17d020d 0x9c01280070252 0xc0c1de8b4e9afb)) (q (w 0x32961c08ca4969f 0x21b25a9c30316a5 0x2c00480070a86 0xdaa6bfcbcf113a) (w 0x2c545d04d8184b2 0x22b244ac8950fc2 0xbb4456c1f30d8e 0xd344108303112a))) (q (q (w 0x2cdc445852b1afa 0xf1c0058009000e 0x35fc03288971122 0x2aba44acd7f1af2) (w 0x22546b84aaf84a6 0x2e86003800b0012 0x626b8c2a107e9 0xdbc38486391642)) (q (w 0x14f40c8845d0806 0xbbc42e80df024a 0x2a2c547876f0de2 0x1b74433885f10d2) (w 0x1b24369886d1046 0x22941818027004a 0x1c0058009112a 0x22fc1e38b371116))))))) (q (q (q (q (q (q (w 0x19444b88911742 0x11745908822966f 0x24003853d0da6 0x2a3c17780df0016) (w 0x1b74433885f1516 0x1cfc3a1886d0032 0x22544528303166e 0xf1c003800b0012)) (q (w 0x225c4488ba1117e 0x165469d4b3780ca 0x22945d088bf166e 0x1c0058009112a) (w 0x1c004800b1a9a 0x22545d088be912b 0x2cde29b8490912b 0x35aa5d0c25306d9))) (q (q (w 0x22a40058009000e 0x1c04786c9112a 0x21b269dc00b0012 0x2ec3c14d4d8a92) (w 0x35ae13084008f07 0x22726bcc37f05a6 0x22544548bcf0a7e 0x208244acd3b1142)) (q (w 0xa41728343115a 0x9c0058009000e 0x22544478891113b 0xdbc08684029153) (w 0x225c013802905ce 0xbbc44a888f00ca 0x2274447410d9122 0x354c44882ed112a)))) (q (q (q (w 0x1c08687fb10c6 0x1472086c00b0012 0x11242ec84bf021e 0x179426c8a730ef6) (w 0x221c440801b0bce 0x22a43638823011e 0xa9c1558193032e 0x208441584030802)) (q (w 0xb9c1a1834506de 0x21a436e88b705ca 0x2c4c40e8a8b0ff6 0x1f843f287e30fce) (w 0x240038029021a 0x19444b80270016 0x30ea00dc895111e 0x6c44a888f0602))) (q (q (w 0x1946bd88968037 0xac45f40299122 0x22440328897078e 0x1c00d802910da) (w 0xb9a00dc00b0012 0xa1420040298736 0x1960de82d28057 0x222a015c2890055)) (q (w 0x228447685511a02 0x23e0058009000e 0x186a086c4ef0c35 0x6a087c4ab0cde) (w 0x65e45b81938d96 0x2c1a144c6d50c0d 0x10fc2ee42a788ba 0x10fe0e98aea8557))))) (q (q (q (q (w 0x356226ac4d50085 0x2e0c21f48818cfe 0x74c36e88611626 0x22946a283371042) (w 0x1574445801b0a86 0x1c0c9886d0a52 0x23a0c9c00b0012 0x2224446888b1982)) (q (w 0x1c18d831d063e 0x9c012800b0012 0x64c0cb83010036 0x21b2013cca7004b) (w 0x9c197832d1856 0x240038025111e 0x1b9a003c01b0016 0x1d1c63940098bfe))) (q (q (w 0x7c414385e48017 0x9633585f08037 0x9e22484431529 0x1c1a047c3830e05) (w 0x4f440141938e62 0xfd40cbcafb0de6 0x208c42e8a830daa 0x21440086570caa)) (q (w 0x7c6003886b0106 0xa1e2c883cb0e2d 0x2042197c6f110b9 0xcac0f0443f8dea) (w 0x21fc0ae82ff05ce 0xe41dd83c715f6 0xee003839b0076 0x4f41b586170add)))) (q (q (q (w 0x1c5c37985811006 0xcbc3208a830076 0x200437a88110736 0x1c005403b800e) (w 0xc0462e88988017 0x2bea294c6dd0aaa 0xb9c0ae870b081e 0xeb4546833b03c2)) (q (w 0x16464308b13087e 0x2c2c8852910dd 0x34c443645299002 0x14a61d6886b0a52) (w 0x2dfc4268b6d0ff9 0x1cfc43785130922 0xb9c06b84590e16 0x20ac41081e1055e))) (q (q (w 0xdc04383450686 0x1c1d68019007a 0x57457d843e8b23 0x22241e3859105c6) (w 0x214435852907ea 0x18fc32086250106 0x200454183ad0c72 0x2ab400386cb10fe)) (q (w 0x1c4008a83075a 0xd0406881288b23 0x208463180e11056 0x34ac34b8b71055a) (w 0xe401b802d0fd6 0x1b744338bbf029a 0x10fa2f8c007061e 0x641fc886b03e2)))))) (q (q (q (q (q (w 0x158c41541f18c72 0x72417380d1087f 0x1c2c398886f0bb6 0x1b744308b13075a) (w 0x2a0c31281f1061e 0x1c2c8886d1002 0x14a6399852883e3 0xfd437a81971021)) (q (w 0x14a4041808505d6 0x200454183ad0e16 0x1c43586250c82 0x217c571803a832f) (w 0xeb438585291112 0x189432088011506 0x20aa01dc00710d6 0xc0419282e301a2))) (q (q (w 0x195c36a8822910f 0x65c43f86dd0076 0x14a4444888710d6 0x190431c80190e16) (w 0xeb42c8886d0c4a 0xee00388011506 0x65e1578b7f1055 0xab43bc85f11a3d)) (q (w 0x1a5c64e84f50552 0x1b4443f81f11a56 0x14a4398888910de 0xb43fa87eb0e16) (w 0xeb40a686410c4a 0x164443688011506 0x219c5df86390032 0x1b74003885f151e)))) (q (q (q (w 0x1c2c2948889110e 0x2a0c1d686410c4a 0x1c2c8886d1002 0x7c6197803b8076) (w 0x10a2294c3090fa9 0x7c4387459182c2 0x2c9c399886b074a 0x17c6137825683e3)) (q (w 0xb323eac15f028d 0x130c25747eb84ee 0x222e2658454910f 0x2aa21e8c30507a1) (w 0x1c541488d800e 0x22460038a9c911f 0x229a037c00700dd 0x1c5a04895800e))) (q (q (w 0xe9e00383a6912f 0x1f2244ec0071621 0x1c32447c9800e 0xf6003803c8c93) (w 0xe2043c007010d 0x1c0414039800e 0x22860038c548107 0x212453c0071865)) (q (w 0x1c6324085800e 0x22b60038c569153 0x324a45bc00718e5 0x1c65048bf800e) (w 0xfc600383f09507 0x33e2546c0071a39 0x1c43c4a95800e 0x2a760038d0290f3))))) (q (q (q (q (w 0x10d2022c0070089 0x1c3bb4435800e 0x1dde1568786800f 0xbb2554c6531339) (w 0x344154aad8606 0x2bae486800f0022 0x522588cd2f0ad9 0x2d5a5a0c0cf01ae)) (q (w 0x177a5abc6dd1586 0x17525b6c0230042 0x21fa5bfc50d0e9e 0x2464007800d0022) (w 0x2f3e28685ca9707 0x30ae44783ad0e15 0x1c2c383839f1139 0x30ee0ad81489867))) (q (q (w 0x1a5a62ac6e91379 0x2b7e15786dd15be 0x315e1a183450091 0x1922550c2531541) (w 0x2ac6309827d1562 0x1ba632c76710a1 0xe640374c7384fe 0x32861708c93872e)) (q (w 0xb94170816518e5 0x329e12a862098e7 0x22ca67cc01501b5 0xe6c1b248b394de) (w 0x74c5a288c89a03 0x340e1d4888e968b 0x332a68ec2c70d75 0x4b449080d50636)))) (q (q (q (w 0x15444a4890d0e8e 0x152449a8ced0dd2 0x1f404086dd0602 0x347e04e809b00fe) (w 0xf2403d87b503f1 0x84438b828708ca 0x160432b8b1f1642 0x1d0c2e689410c0e)) (q (w 0x2304050809d0122 0x2b8c4338a8b0bc2 0x1d1c5bd4d2f90be 0x17740de8d2e9a63) (w 0xf1c492843d092e 0x1c5c22e845f1612 0x160432b8b1f1642 0x26c3a185cd1282))) (q (q (w 0x34c449080a1013a 0x219c54588611626 0x1262584c85f15c6 0x2dea697c4970222) (w 0x24a2584c6db1612 0x2c265848d1f0a86 0x248448885fb040d 0x332c083831b063a)) (q (w 0x4b409580d50192 0x1534494890d124a 0x1b7418085430aa2 0x26c03f807d0102) (w 0x81e295809f013a 0x24442fd82010475 0x20042ee81c903a6 0x147c064843d089e)))))))) (q (q (q (q (q (q (q (w 0x2c4c04f809b0a46 0x3542914d1f90c2 0x249468f89151a63 0x15442a68929121a) (w 0x24c2103c2070a86 0x2c246764d1f8de6 0x2ac0834b099752 0x1c5a5d4c12d0256)) (q (w 0x24e21e7c3cf0cbe 0x24c2103cb09040e 0x2f5a32fc5990dda 0x5142b84b09860a) (w 0x351639e8b7a9a77 0x197a16dc36f05b5 0x197e03f807d0102 0x176a6a9c38305a9))) (q (q (w 0x5141b54d7b8c52 0x35fe3138b309afb 0x360e387836f0801 0x1c2a6c2c6250d22) (w 0x9942004d878e62 0x362e2ca8d1e9b13 0x2042e68207125a 0x28404e807f00fa)) (q (w 0x36361cd8b5c840f 0x15aa103c2071299 0xf1c5514d8f895a 0x251439882069b23) (w 0x1a52103cced0e7e 0x2dea269c4d309b6 0x2cca26dc94d040e 0x3642020c0410642)))) (q (q (q (w 0xc3405f83831556 0x18c415686969667 0x1dde15487768c63 0x2cc16a80d51229) (w 0x33b60aa8402922b 0x274050865f0b99 0x81e26d82071292 0x1b1c3698bc31289)) (q (w 0x81c49a86571272 0x34ac2de840289b7 0x1c1c385862506de 0x1dbc37487171292) (w 0x1d6442f886915c6 0x1c4c36d830f0dba 0xf1c103893507f2 0x180c24b465f8d1e))) (q (q (w 0x2cbc590892508ba 0x161c38b887b107e 0x1b24363892d1272 0x26c26d865f128a) (w 0xf1c10389350142 0x18e438344db9232 0x25245e1c73d0cbf 0x2504378893d0dd2)) (q (w 0x2d340e34d9389b6 0x14a443381c91516 0x19ac1b789390dba 0x340430e83651996) (w 0x12b40a2880104aa 0x24c431c856b0ada 0x25242c0893d123a 0x1c5c37886f50de6))))) (q (q (q (q (w 0xfe41fa80810dd2 0xf1c03f871300fa 0x2c2c5a6c919061e 0x24646c98945061e) (w 0x95a585c4db1282 0x1fc0318801028a 0x4c12a814680c7 0x18603e806100c6)) (q (w 0x332c058873506cd 0x37c12a8afb1002 0x18437a82ef123a 0x18e430d861d095a) (w 0xf1c38983f907ea 0x20448c86f31262 0x24f45bd807d00fe 0x24b436989390cc2))) (q (q (w 0x217c5478861162a 0x2c2c328830f0dba 0x152448c84db1282 0x792030c207126a) (w 0x18e120823f0382 0x25142ff8d450d81 0x2504585865100c2 0x186050809f09b6)) (q (w 0x2dac39e8ccd1289 0xf1c32b81f31282 0x2dec03089110616 0x18e438744db9232) (w 0x247449e87358736 0x14a2400c6f50de2 0x332c0e98d4f19be 0x1fc03e80811002)))) (q (q (q (w 0x184488830b16f6 0x32dc20048019232 0x20044a08759055e 0x251436e88690ede) (w 0xc2c1e383f90e26 0x81c5bd80611222 0x136c49c86c71232 0xe343f78a7289b7)) (q (w 0x2c940e881d303de 0x1f8c57185db1aaa 0x215c42986f5106a 0xdbc38786250d2e) (w 0x54c2028401032a 0x81c49a88c10122 0x1bfc48c830b078e 0x244415784db16f6))) (q (q (w 0x11cc49641d180c2 0x1c5c27c8587124a 0x1fdc5df8ae30d32 0x24d415781d10ffa) (w 0x244448c83c7040e 0x2d220e8c4db00c2 0x25021c6cb910cd6 0x7465bd838d03a2)) (q (w 0xe3642287e71aa9 0x11ce18581f30bca 0x54c27cc62f0ef1 0xabc5b88c9d0f0a) (w 0x25042c4858b03de 0x1dbc5a687171aaa 0x21a45df8ae3151e 0x251436e886710be)))))) (q (q (q (q (q (w 0x136c239893903a2 0xf1c03089110616 0x230404888851232 0x1b72030c207126a) (w 0x1b5c49640918646 0x136e365806083a3 0x1823f7c1e7038d 0x136c4a2854903a2)) (q (w 0xaca030c207126a 0x154c49241d184c6 0x25043a586c10bfa 0x28404f86510cae) (w 0x1844908207126a 0x2e2c56985e48143 0x10b41ca8b8e89b7 0x25243a0809f013a))) (q (q (w 0x1ff603089210dd2 0x24340f981d309b5 0xd241a589191222 0x332c3fe8301066a) (w 0x284374894915aa 0x248403f807d0102 0x2f22050cb7300c2 0x2e1438b44db8d92)) (q (w 0x2e8c2c38b890ffb 0x24e41038935125a 0x21dc36589190d92 0x1ba432b89490e82) (w 0x1b1c49c84db1282 0x28449480611242 0x1b242a3892c8143 0x2844928207126a)))) (q (q (q (w 0x25142b1890c8143 0x136e10389350142 0x136c400c33d1781 0x136e0308921074a) (w 0x81c49a80a11725 0x136e5bd84db1252 0x15244948b811259 0x81c49a85550dba)) (q (w 0x136c66580a1128a 0x21de040807f00fa 0x37c48a8ba505dd 0x27404d812b025a) (w 0x74c5cd409f813e 0x246404f83471222 0x24a449683331702 0x27404d85550a92))) (q (q (w 0x1844908207126a 0x136c66580a1128a 0x2c4c040807f00fa 0x217c5478861162a) (w 0x2cc291406190ee 0x81c2b1893480fb 0x2844a28061121a 0x1fe632866880c3)) (q (w 0x2b62040c1bd0bb5 0x2c9a04dc86103a6 0x1b14472409d8e66 0x28631583d0813f) (w 0x81c49a854916a1 0x2faa103c061129a 0x2512199c34101aa 0x20dc59c4207840e))))) (q (q (q (q (w 0x136e059852087a3 0x1242334c2550c39 0x70c0f048779632 0x25343628206910b) (w 0x35dc422406180c2 0x23061e38aac840f 0x354486c34105c9 0x245600980d89223)) (q (w 0x24661e381f31559 0xe0c48ec30305a5 0x24960078a829243 0x2222494c0611635) (w 0x184007800d0022 0x3400888229113 0x1262496c061001e 0x343249ac49509be))) (q (q (w 0x70c2f84939815e 0x24f614b8cb28be3 0x357200ec6c50039 0x13bc62949418662) (w 0x252618b8bcc928b 0x353a455c8ab126d 0xd43ba4937863a 0x8601080268eeb)) (q (w 0x9e342808d0d0d 0x1a16030815d00dd 0x2492343c30d1b21 0x253614f892580c2) (w 0x902541c047047d 0x72457f4ad3808e 0x125c263845895ab 0x2c2e23e8ad9892a)))) (q (q (q (w 0x3c008800d10e5 0x2aac5514b1980c2 0x2c6e37b8a2a9557 0xee2593c6fb1455) (w 0xecc2b54b4982ca 0x13742608512969b 0x266a5b5c56b16a3 0x2a72554c99f1552)) (q (w 0x289a54ec061001a 0x2bc0a34b738dda 0x2e0631589ce96f7 0x2d8a5c4c1d312e5) (w 0x111c5ea4b8b8606 0x2e4637489a4971f 0x5140378ab10109 0x18425684a5027a))) (q (q (w 0x2e6e13d83649727 0x268a5d1c4eb1251 0x80411e4ba59722 0x6b43e486be9793) (w 0xb225e6c0610b8a 0x3bc0414c5384da 0xbd61e682f498cb 0x20a1e6c4f30d29)) (q (w 0x1bc44ce40fb81f6 0x33360d785d29967 0x337e3bc8d610f09 0x21c41c38ced0e05) (w 0x33b6434876f10c2 0xe161c282ad0801 0x34360f981f503ad 0x26726a2c6fb1319))))))) (q (q (q (q (q (q (w 0xc544c54d5d8dee 0x2a0e3008a829aef 0x15b26c8c13d06d5 0x1bcc4d24d93830a) (w 0x364e0c68d929b2b 0x2dea6cbc6f11349 0x540804b7b8306 0x1bc09b856c8203)) (q (w 0x9626ccc061094a 0x226cdc0170952 0x22da004c3490e96 0x1c1a6cec0610e82) (w 0x95a6cfc0611856 0xc3c5de4da18532 0x3696392861a9b47 0x3c00680111021))) (q (q (w 0xa6c12b4da780c2 0xea6d4c6210c36 0x36ae030800d0022 0x36b652786e914a1) (w 0x36be37486f31455 0x36bc52b86ed1459 0x36ce374886a9b63 0xf1c38b4db590e6)) (q (w 0x195c3fe8b1e9b6f 0x1c5c5c285e48ffb 0x16b43fe8a56970b 0x1e143f647fd8b02) (w 0x5d413183fb02ae 0x85416982d709b2 0x179c17682f10036 0x2a3c3df87dd0bca)))) (q (q (q (w 0x1774418883915a2 0x1fb618281f303a6 0x331a553c18d154d 0x1872663c0610022) (w 0x1e926dcc061111e 0x18464947958f2a 0x36ee5688b5a9927 0x1842d685af17b5)) (q (w 0x1840088cc497b7 0x36f613e82e6998b 0x187a6dfc27b03c9 0x9ac1694dc18c72) (w 0x1df26e1c1d50bb6 0xb5c2ee8157097a 0x1844464dc585a6 0x223e030888e911b))) (q (q (w 0x1ba448c0611121 0x184025406f80c2 0x12603080488097 0x225a44ac0611129) (w 0x1841d3489780c2 0x2276030889c874f 0x1f225e8c06117a1 0x18432447c980c2)) (q (w 0x4603080108c93 0x3a006c0610019 0x184450400f80c2 0x22a603088a89143) (w 0x22da456c0611159 0x18445f48b780c2 0x2f9e0308be6917f 0x2a321f8c06107e1))))) (q (q (q (q (w 0x18454a4a8d80c2 0x21e60308878952b 0x10d2022c0610089 0x184003443580c2) (w 0x2e030800a800f 0x30aa619c0611865 0x1846504c2b80c2 0x31ce0308c729943)) (q (w 0x2ac262bc06118ad 0x1846814ab180c2 0x340e064852280c3 0x371e33786710019) (w 0xd926cbcd971339 0x1c644d24dc98492 0x223c125861d0dea 0xfc4045856b17a6))) (q (q (w 0x26340a58147188a 0x340c227882f01a6 0x147c22985230d0a 0x35ae1338d6a8297) (w 0x30ca135c26b1b11 0x2e5c1734d898e86 0x1cbc6194dcb85c2 0x373e37b8a169b9b)) (q (w 0xe7c6e8c39d00dd 0xe4c1c8806e9ba7 0x375e0c884029bab 0x2652128c251001d) (w 0x1242484dd9975e 0x377632180449bb7 0xb826efc70b0e0e 0x1bdc4e34de183b6)))) (q (q (q (w 0x346c2e54de38df2 0xc544d44d1b8baa 0xc3c4a94de5864a 0x216a6f2cde512ae) (w 0x12940374de7873a 0x37a62b6856b027a 0x1ba6f5c4cb00dd 0xa021d1c3a30742)) (q (w 0xa026f6c6b30d4e 0x12ac6f682cf0c8e 0x234045806f0292 0x37c606882e29bdf) (w 0xba26ccc59b1b31 0x11bc29e4df383c2 0x137e26f84769beb 0x17326fbc2750595))) (q (q (w 0x37e603581610a22 0x8fc11e82750599 0x3400788a4859b 0x58c0d84dfb8022) (w 0x1eae3d5877c9bfb 0x1b0435c82790591 0x634150800e9bff 0x444354e0189de)) (q (w 0x13bc1508e03801a 0x377455f4e05831a 0x14442ea4ddd8e0e 0x38167008e049c0f) (w 0x186a704c3830805 0x3d417f4e0b895a 0x383e15d82369c1b 0x3482708c20305fd)))))) (q (q (q (q (q (w 0x2c25dbcbb70c4e 0x1cbc6ef4e1381e6 0xde619183789c2b 0x174a70bc1df05d1) (w 0x76c5e44e198a1a 0x1bc1d18df09793 0x124c260843a9be3 0x1f244594493889a)) (q (w 0x2f4c2b848b39142 0x17dc11f4e1b9622 0xf6c2154e1d858e 0x131c2ea43db8576) (w 0x380e0078e029c3f 0x287a710c5a10b3a 0x15542a18a390b2a 0x389657086dc9c47))) (q (q (w 0x41a713c74f1999 0xfd2714c183015e 0x60c1b64e2b853a 0x324c6c84e2d8312) (w 0x187431d87c91b23 0x1bc25288a09c5f 0x38ce3748b189c63 0x29dc1764e359c06)) (q (w 0x4f40b2836a9c6f 0x38ee1cf806e9c73 0xd7438786df0ea5 0x1bac5294e3d8ada) (w 0x2d5a720ca471c7f 0x262c4cf899d14ba 0x88c0e34e439342 0x1bc111c1d90502)))) (q (q (q (w 0x2c442298361027a 0x1b343038605169a 0xd745884e458b5a 0x374c3874e459c8a) (w 0x27fc2ab895c9c8f 0x15144b04e499426 0x152c5014e4b8a7e 0x39267248e4b12b6)) (q (w 0x291a722c6c51c89 0x21645074e4b8dd6 0x393e3788a489c9b 0xd0406d4e5194ae) (w 0x1d62729c2e105ce 0x39563878707072a 0x291c72bc6f114a9 0x17b62f681c69cb3))) (q (q (w 0x332452a4e5b83ba 0x39763748cc99472 0x169c2cb8e5f9ca2 0x1c3c7228ca70ad6) (w 0xa02730cb1106ba 0x181c1fa81d90582 0x23404586d30dae 0x261c31389369cc7)) (q (w 0x293c5298a491346 0x396e2fd8e5b1cba 0x1c3c72d82230c0d 0x4f40378e630956) (w 0x398400b849d08aa 0x3914588836106ba 0x17342098e3c8447 0x15a426e82230b96))))) (q (q (q (q (w 0x88e7228b111cc2 0x38f6653802709e1 0x396e37486eb1495 0x39760e382f90419) (w 0x28e4507853f143d 0x39760468e5c9cc3 0x261c4dd81f30ff9 0x1b2c72d8a4f1482)) (q (w 0xd8472e81e71656 0x38f465383bb0ae2 0x131c24285f90c06 0x11641d9845700da) (w 0x1ff61118e45002e 0x38f650e8547146d 0x36272ec6f11475 0x10441e98c351752))) (q (q (w 0x22c14082cf081a 0x2844de40d9811a 0x241c4c48a43134a 0x161c51b42cf9296) (w 0x2e12206ca57143a 0x1fb44d14b8583e6 0x251c52089871376 0x1b2c72d8e639206)) (q (w 0x148c06cc0d903ba 0x1bc364848d0c06 0x15ac24e84ab08aa 0xd5c00b8013087a) (w 0x1c3c09e83611c8a 0x1ff43638b1106ba 0xd0c1704e658446 0x38f671e89fa9ccf)))) (q (w 0x38f26f0c3431bc1 0x3640374e3d9cb6 0x123430184530a46 0x139c2cb8ca71c7a) (w 0x4c21e8e650b4e 0x4f41b08e4506ae 0x1b1c588835d0e1e 0x6cc2230ffa))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14942159955973048942596),(3,1153060607526346949),(4,136905372475561),(5,139103993340097),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,108209781791902498289950756),(14,136901613830197),(16,210470662604424519479910858758),(18,8892389116999288537254),(19,1144046262788374758),(20,1139513522209980564),(21,11806208974138999431207),(22,106663500726279),(27,106663500726409),(28,106663500767378),(29,76473302905768810835624082),(30,109414427410578),(32,89464679944441726964629529),(33,12396644407632502292552),(34,139101912670389),(36,11275534473),(37,13423018121),(38,13423149193),(47,15089778950057228369924),(48,1139541013624791229),(49,70124486750212318741995656),(50,11363464596172608692259),(51,76473450290568017609162921),(55,13691617436),(61,14942214005766452543494),(62,1744917),(63,2555858464789129534723152861593606),(64,195720317820963),(65,106663500832914),(66,106664373272722),(67,113812473921682),(71,14020088505352482988085),(72,206716306726953),(77,207262505672745),(78,140204712665269),(79,140202766680216),(80,2535581006037317224051904484605958),(84,1878015339741216787),(94,8892375602350102462600),(97,10182981046451145187346),(108,4868362683002953200046964485873827),(109,954848893111279762),(110,954862087519248530),(117,10256632915856673923090),(118,10256777031044749778962),(125,968380583385489559),(127,819742003801809042),(128,963877533245440151),(129,963870386017198226),(130,1004420376862851223),(131,963870386419851410),(134,1062978719642673354),(135,1085497268340744399),(136,1035945575865442501),(165,626462042594725784230890250292),(169,11806208975238511067165),(201,140204713017569),(203,53173055019998260636781322765676822569),(206,10625756950164884652056),(216,864779649745649816),(217,1008894837821505688),(218,1008911880453079196),(219,1008911880453079192),(220,15033917536),(223,1342130966160039973),(231,11363739317399145783337),(232,11216124833512066236456),(235,10773132750418941878306),(240,94569275629730),(241,98967322140834),(242,98967590576290),(243,98967590600869),(246,1612349146650714147),(248,9334926305739763105938),(252,10846928735012546469922),(253,10847144907794660253730),(259,1616823056242884630),(262,1035927981531660455),(263,1035927981531652258),(267,120410080764061),(269,1144037462735388731),(296,1058459173606678686),(303,1697890048626040852),(309,11806407135271785529389),(323,14093884489945752018975),(324,1117024664621080744),(325,1333096278779002897),(339,896282853212880934),(341,195717969240100),(344,11215908654132681343016),(345,11216124826914795126824),(356,864788446912544936),(357,1080961229026328744),(358,594281343638898662748470952072),(359,5152301546758361939615233331830842),(365,11364045560524539461652),(378,11437553315291882373142),(407,1053948976305422463),(409,7859218298442515480729),(444,96718530190178667869995049),(445,11363577187812761837597),(450,96718677764131257546375213),(452,11363757330148387692569),(453,1121528811856863416),(454,13245334237814020562982),(465,112163139592373),(467,139101912703165),(472,1135012671898730676),(473,14228742341),(479,96717644530287048760139807),(486,1657439569421647980),(487,14093884491595489140783),(488,23958855736),(493,77378373727311667563667616),(503,1144019871287689398),(504,140754468716763),(518,9372081019710214209631),(537,1878041731241902147),(538,1153060606049755323),(543,7158066367311622643809),(549,11953868503918762827842),(554,112163609419970),(555,116561655931074),(556,116561924366530),(557,116561924391109),(563,12027664488512367419458),(569,4685968447310448222249),(571,963883583378350274),(572,1035945575462789314),(573,1035945575865450695),(574,1035945575865442498),(577,732884986698327732906499579940),(585,8560212598639050645640),(617,1657386792527847503),(618,12396711969873451384904),(621,14295793685),(623,963885232645791938),(624,1044957722989633672),(635,13577312605487772573765),(636,117269973957713831009583108),(637,9187383865151929393302),(647,1008921229322191048),(648,1080978823360118984),(649,1080987069898670284),(660,544968543952085028),(668,954869236425367636),(688,136354475868312),(698,981901275388715101),(706,1144037465285902431),(712,77378373754336014173970581),(736,959374484850303128),(758,1049465718180184227),(760,102266259726501),(792,13577366650333440778285),(794,1711436584052072493),(803,138554573168874),(804,1071985916682657962),(815,140754468872427),(820,1071986469458370723),(834,112161730027669),(835,11437553330685716389913),(894,15053110685876878000186),(904,1139543212715417788),(910,8191340768108928786603),(922,1139543212647997621),(941,14351864145614343290884),(942,1603350194404630601),(943,14499438098204019703812),(944,1541621601013594069809542570573828),(945,14647012050793696116740),(946,14794631044877875544068),(947,15089787958356128956422),(948,66527701696548),(949,25569361956),(950,33249260383967549006995494),(951,3547457),(952,25703579684),(953,8302003213204337139848),(954,2089303612203088261587729672962052),(955,18776927656597554358921924727409786884),(956,14315015698961427202052),(957,14499483139698522718212),(958,14610163604140780027908),(959,14794640053176776130566),(960,14942204997467551956996),(961,15975263202939601338387),(962,14351918195407746891782),(963,1582216129875072045039775274549252),(964,14610172612439680614406),(965,3514711),(966,3416379),(967,1947346557762028715567063146561542),(968,3186983),(969,3186987),(970,2367765),(973,139653681234011),(974,3186971),(980,3219749),(981,10810134324956612395012),(983,3219805),(985,3252519),(987,38387564200831634094071849),(988,15347943297296510533668),(989,3449129),(990,19932323896),(991,3547433),(992,3285297),(995,140754468479163),(996,132507057873052),(997,1153054010859135136),(998,3318087),(1000,3350833),(1002,851282594758877330),(1003,3449141),(1005,9187564030580252770440),(1006,3547445),(1007,20871847992),(1009,3449143),(1011,3547447),(1012,3383611),(1013,1080969476370210990),(1014,2515273827054778924394453972156422),(1015,6641602579141110317219),(1016,139104932864188),(1017,1013431975708008608),(1018,106663500726289),(1023,140204713058540),(1024,959372836119945369),(1025,981891382267494490),(1026,3219781),(1027,9445818464106941358256),(1028,1148554260529357000),(1030,3187015),(1031,3252551),(1032,873800593164091450),(1038,3416405),(1040,873790697559441448),(1041,1035934577795940454),(1042,1947341606001797778061369811271684),(1044,3187039),(1045,873787398353469464),(1046,869297544769216676),(1047,873797294629208116),(1049,1117024664621342920),(1050,3449189),(1051,3481957),(1053,3023207),(1055,3449191),(1056,1008922872884396105),(1061,2515296122368746694291070814126084),(1062,900826588974825544),(1068,128657088569428),(1069,1058450378654703789),(1070,1053948976305422442),(1073,3449209),(1074,1067482319001313434),(1077,1144020968852832382),(1078,1116999371088609400),(1079,1008912980031717472),(1080,3416445),(1081,1135013769598091388),(1082,1148557009375559868),(1083,108206535606375260678373479),(1084,1153060608599883932),(1087,873798394140835894),(1088,1062978720179380399),(1089,131954281685163),(1090,94569476980901),(1091,981897982089142466),(1092,927847088032825408),(1093,130305551278274),(1094,1139541013624758459),(1095,139104127639708),(1096,1071985916615409820),(1098,130305752391836),(1099,16980517057),(1100,954869784503271508),(1102,139104396091548),(1104,1085498367852232860),(1106,963876983758012502),(1107,76775054691294352141205650),(1108,1071985916682657955),(1109,569483248557709473859642834972),(1110,8892402629444485013660),(1112,37783101291024319775170601),(1113,8892402629445357707420),(1115,140754468823233),(1117,130857655943341),(1119,9445872496855834173626),(1120,11437553318590417379366),(1121,1058466322244468931),(1122,13624737989),(1124,1387144423317872681),(1126,12080996517),(1128,8670956120073295003800),(1130,959367887847751827),(1132,9298240007917838893258),(1134,923340188796805266),(1136,1117015867252965428),(1138,136354475983000),(1140,76171182144862936817508547),(1142,8265105222005637136505),(1144,123159664853113),(1146,1071986469458288813),(1148,119859250700378),(1150,14631256189),(1152,8043600154838470156311),(1154,1004420376862843026),(1156,7859249836836194402440),(1158,815244452293714068),(1160,959366237774971033),(1162,810737553594581141),(1164,93696436957034982704324649),(1166,11363487116369903132708),(1168,11363757335096324431908),(1170,113261375971486),(1172,113262516822174),(1174,1035941175671111782),(1176,981897980142665818),(1178,1044948926493917320),(1179,66527701671977),(1180,100065961246871),(1182,102266125508775),(1184,869295345141883030),(1186,1058468521871622306),(1188,1387144422915153961),(1190,131405465313438),(1324,136354475983060),(1325,123159665344633),(1326,864790092622274615),(1327,864791196093849657),(1328,963880283634868278),(1329,123159665246329),(1330,6715371514092491055158),(1331,7084369471803746623542),(1332,7084369445960928378933),(1333,117111143178393),(1334,6752269527285920612488),(1335,1071986469458452675),(1336,15033172059),(1337,14462598659850004201478),(1338,188573156950054),(1339,2089281327771555914135819929124868),(1340,986402131136774339),(1341,11437445230550160171049),(1342,1148524020402397338),(1343,140202431078602),(1344,140203504918735),(1345,72845197051658138817970329),(1346,963886876610691145),(1347,1067457577909444781),(1348,111063829340231),(1349,3481959),(1350,9445872500154368991384),(1351,3383607),(1352,1697891148137685030),(1353,1062978719374139562),(1354,1153060607929049303),(1355,1724175665335251888982071854546948),(1356,1612350796187099174),(1357,1062978719374237898),(1358,113261375897751),(1359,2941239),(1360,1148547663123669167),(1361,11437373172956122243097),(1362,2089303614319446410256819423412228),(1363,122608164495519),(1364,8855491124149307170868),(1365,215420307399721715249061240852),(1366,11437274093764252966950),(1367,1148547110146531482),(1368,586854610503392973041473765539),(1369,1085496718316355754),(1370,140204377374932),(1371,17114595540),(1372,25300926532),(1373,869298094726176922),(1374,122060489056403),(1375,139104395993276),(1376,986391685037809818),(1377,3088741),(1378,23892369444),(1379,1071985917487964323),(1380,130306826412186),(1381,3136275288292529184809),(1382,140754468577483),(1383,1153060607727722701),(1384,3383655),(1385,70125113957525223174865049),(1386,195724143730801),(1387,9408852905719489896608),(1388,8560244123836442230920),(1389,3088681),(1390,25300598820),(1391,36574175502958527894716457),(1392,3088743),(1393,3383679),(1394,3137913),(1395,2924853),(1396,138554371817629),(1397,927837191354384408),(1398,544966344794472468),(1399,633898146196650613419950809241),(1400,14295867587),(1401,1058466323385409690),(1402,3481897),(1403,1914090321684652073),(1404,544996034964029478),(1405,1139515171880214682),(1406,77380144655278989221634208),(1407,195721459277860),(1408,9371950397727291392174),(1409,28253823032),(1410,3088705),(1411,544992184458739750),(1412,486421748796268585),(1413,574473699359205628662618013832),(1414,139650460000314),(1415,14295867593),(1416,14698537114),(1417,3416421),(1418,3416373),(1419,1445688469493293076),(1420,1135020367473262716),(1421,138553095848043),(1422,2924841),(1423,1612358493171146790),(1424,1612358493171146822),(1425,2916357),(1426,14093884491595690663998),(1427,138553095847995),(1428,986392784549527699),(1429,139104060137653),(1430,77380144655277889508679840),(1431,1612349146651091017),(1432,495455339551440964),(1433,314474552120465857517694918681),(1434,70124486727690471777525896),(1435,67405547480326508163293320),(1436,28455149624),(1437,1139516820946329748),(1438,7416419872882147139734),(1439,8301904120816382165128),(1440,8043739782374401204373),(1441,1153045214564720797),(1442,486424497843773481),(1443,1603343596932210761),(1444,9298023808193998979221),(1445,11363739320698083385380),(1446,122060489261253),(1447,11806208973589176557600),(1448,131956429430987),(1449,11437373174605322559519),(1450,11806208971939237896224),(1451,544997684500004920),(1452,195720318197837),(1453,1612345296145539113),(1454,16980082797),(1455,14295851208),(1456,139104396083425),(1457,11437274092115052650518),(1458,93694961046369001632358425),(1459,77378373745326066475860128),(1460,13208440772759499759657),(1461,1080987070771192017),(1462,23891640325),(1463,196828622020711),(1464,13577312605488510672937),(1465,131956026089584),(1466,1387139475112796180),(1467,195717633581097),(1468,195726290624553),(1469,102265051635863),(1470,1612349146650828835),(1471,1085491218744877216),(1472,1080966173539803194),(1473,927841590474686518),(1474,38387453520383135225143337),(1475,1612349146650828841),(1476,837761893560393765),(1477,11437274092114985525270),(1478,23892697156),(1479,4058770141606545367113),(1480,139650057347124),(1481,586854611093760847591421329563),(1482,195720317935657),(1483,74961259993875254596665493),(1484,959370086870974611),(1485,855786745148817573),(1486,77378373754336014710841499),(1487,1612350796187099206),(1488,1058450378587496602),(1489,1004412131129745566),(1490,139654889635892),(1491,628946084214071732560241180846),(1492,64684320570944889677881480),(1493,11437445227251558064150),(1494,1148547663123964106),(1495,206716306726965),(1496,1711436585461579836),(1497,195721459277892),(1498,1396198901773959223),(1499,4169459615445604016169),(1500,13577312604387119996969),(1501,23892369573),(1502,421967250557172199599835668075926960259076),(1503,3481969),(1504,959370087072440473),(1505,139104932995307),(1506,104466155388989),(1507,1657393389933281360),(1508,70126220762172394527023240),(1509,1387144423116546093),(1510,5192893617573520432040601749684385),(1511,1153054010859307209),(1512,1139543212782231701),(1513,128656686538949),(1514,4058770141606545268804),(1515,486421748863377449),(1516,17113743446),(1517,9408956492909703970936),(1518,77380661380308926557708457),(1519,128657491050555),(1520,11437274092115052650534),(1521,11437274092114985426982),(1522,923343489412317364),(1523,1153060607526346938),(1524,131957302050973),(1525,7416419872882147139732),(1526,139654889898068),(1527,1396176911138742319),(1528,138552693219412),(1529,1071986469458632909),(1530,855787295844130979),(1531,119860995547220),(1532,11437373172956055117849),(1533,129207516225743),(1534,71939757236704607144108230),(1535,138554170310740),(1536,963886878691369044),(1537,557140121141952939102823506070),(1538,8301940162808614428822),(1539,1058450378654703791),(1540,123156108107928),(1541,8560226109437932544153),(1542,119860995530836),(1543,1058450378654703779),(1544,128657088274516),(1545,1044945623596015687),(1546,17047175293),(1547,116560313409685),(1548,1153060608667033787),(1549,1062978720179642575),(1550,1153058407294894249),(1551,9150548947441380761753),(1552,1071986469458632911),(1553,1067481766225600674),(1554,1153060609002922172),(1555,986399381887869099),(1556,9298082356639026282652),(1557,1153060608734486709),(1558,96717644530288698228908057),(1559,7637875394953573073032),(1560,1062978719374237866),(1561,140754468872379),(1562,1121502422638174372),(1563,1139547610761666747),(1564,1153058407294771353),(1565,981873240057274514),(1566,76775645059171102991573206),(1567,108208232837426736717086790),(1568,131957099831405),(1569,195721459228740),(1570,1004404981955256466),(1571,1144042956669296749),(1572,864791192536604731),(1573,15705260157),(1574,1035950524204638402),(1575,122609439637699),(1576,15704998013),(1577,864788446912536744),(1578,139650191564854),(1579,136901614280841),(1580,131403384914083),(1581,819747501359702073),(1582,959372835851509917),(1583,1053948976305422461),(1584,128657222770774),(1585,2292152470062705267505270049783812),(1586,873787398823288983),(1587,8781713157803979694253),(1588,14631256191),(1589,819754099503210553),(1590,1693453527530406009),(1591,864790095776915513),(1592,1153060606586699971),(1593,1067465274222354596),(1594,139652607492155),(1595,17047437371),(1596,9445877019141320032320),(1597,11437553315291949621270),(1598,1153058409375342745),(1599,96718234826099056934559785),(1600,123159531028567),(1601,8855491107651666583633),(1602,13577312605486631624745),(1603,1878118146360385572),(1604,1116998264529788969),(1605,1878118146360385577),(1606,1693459025088544889),(1607,1607815856853909524),(1608,1612398076529352807),(1609,112162871140533),(1610,128657827389637),(1611,1603340845535633449),(1612,1697916437710413865),(1613,1144030862041358433),(1614,1657386792662081613),(1615,103911969431593),(1616,918837140670292132),(1617,1947311891813782304171306845863940),(1618,11363577191111296720925),(1619,1062978718233223331),(1620,1071986469458256035),(1621,8855491103255029473344),(1622,8486367034861421453376),(1623,9371810780636921716795),(1624,139654687866966),(1625,128654941085748),(1626,139654889177147),(1627,17181941821),(1628,8855473082259450224692),(1629,14124629654013445671652665942165471236),(1630,139650056806452),(1631,66524480446505),(1632,7932928714642126176392),(1633,16710549511),(1634,9150512897751291936888),(1635,7600842277073078861864),(1636,1144050659828088958),(1637,927840490963058740),(1638,9445746397715199697049),(1639,4464575970687949660201),(1640,7859159740101682217107),(1641,1387190602604912681),(1642,1697917539570991142),(1643,9482765964655509110838),(1644,98966449619093),(1645,10920724722354997215240),(1646,14698496159),(1647,2256065416017525220485614090073118354050607751473861279748),(1648,1053954476615459010),(1649,1053947873505157184),(1650,1612380484343308391),(1651,12281626641),(1652,120410282172570),(1653,1153045214363574432),(1654,113945870671121725149085725),(1655,1333096279584350225),(1656,202317723713553),(1657,8744621485983115149468),(1658,1153045214564720793),(1659,982950083301467676342885597188),(1660,954870333856481429),(1661,77380144857966262831554733),(1662,1744965),(1663,136353803739161),(1664,1139515171880214698),(1665,14295441555),(1666,1693492015000420408),(1667,8560194582591139291289),(1668,11363464596172608577555),(1669,1121513417821560985),(1670,88255385108873683681992741),(1671,869297544567750809),(1672,8265069193209423577184),(1673,15033172026),(1674,15033409632),(1675,1148521271623344298),(1676,14295736477),(1677,9445746390017544257688),(1678,77380144857966264442167465),(1679,981897980142665855),(1680,13171484235866900537385),(1681,23892500588),(1682,8744810636617775857818),(1683,1013431975908991131),(1684,24764162104),(1685,4464621033075992297528),(1686,195720317935661),(1687,70126184003807081819349128),(1688,14295670937),(1689,8855310942778535420013),(1690,104466155413658),(1691,76169411041232688092774554),(1692,139651131097172),(1693,120410080764051),(1694,18740564065547416613601300),(1695,1067456478330593434),(1696,1139543212849717450),(1697,67706930276891641863372936),(1698,102266661724212),(1699,3984802995485806985236),(1700,89464679908407982143356964),(1701,9372081003215661056146),(1702,9150458847957888016471),(1703,544994932298260521),(1704,77379554359468630516039833),(1705,11363757335096391540756),(1706,11437553318590484504614),(1707,981891382267494525),(1708,1071986469458370735),(1709,139104932602043),(1710,128654940790836),(1711,139103321989308),(1712,911217564834510601242796285999),(1713,14093884491595019575358),(1714,963870386621178002),(1715,1139516821349032106),(1716,544996034964021289),(1717,11806208975238511042597),(1718,122060489056415),(1719,140202431037599),(1720,9372022455321329320094),(1721,1612349146651091023),(1722,9408848390571903041657),(1723,6715425557287482589209),(1724,96725429056287803458363437),(1725,195721459228708),(1726,986391685037899923),(1727,4169459615448154292292),(1728,70729097265496320885670042),(1729,96723400684556881358159920),(1730,792358093870198121375482757176),(1731,140204712927420),(1732,139104395993275),(1733,68010305569566946797797503),(1734,139100771754093),(1735,129207516225731),(1736,8080592741425252483229),(1737,14698406047),(1738,139650057068596),(1739,139653681676340),(1740,8670983144969795371167),(1741,7637866384454172639403),(1742,139104932946113),(1743,140754468823221),(1744,860289794953273506),(1745,3456780219553411529659257967432839583640895492),(1746,1148547663123792063),(1747,927843789497942074),(1748,8707921659766498492578),(1749,626469297404112141561766363294),(1750,139654890127472),(1751,16913219711),(1752,17047716058),(1753,1144020968852832381),(1754,1144052856837652626),(1755,14093884489946221781047),(1756,1139541563380416668),(1757,1860043275650916393),(1758,1067456477927940244),(1759,103915929772194),(1760,9335137999664885350570),(1761,1603450795893104685),(1762,65804007091776245198062173915598422020),(1763,1085498917607686291),(1764,855787295844180131),(1765,614082641869839596455638401188),(1766,140204713058491),(1767,128657222492246),(1768,1139522868595875996),(1769,139101912670395),(1770,112163139592379),(1771,11806641322452408827960),(1772,13872915412714007478337),(1773,7674750867053080805528),(1774,1153060609002840245),(1775,140754468872373),(1776,1121499673456353443),(1777,14631256171),(1778,864791194214801465),(1779,1139539911093215405),(1780,1058467972921122988),(1781,130305349746844),(1782,77682376290325531360313508),(1783,192333252695656094637935203191610439155187858902573202),(1784,7527140877968797434009),(1785,56826302738952798155849876),(1786,999917328669417622),(1787,1080961229026295973),(1788,72543851211623300177567893),(1789,963883581633183830),(1790,864795043109781656),(1791,633898146676441610717519790248),(1792,131406606360739),(1793,1144027566728003710),(1794,1144045711958466686),(1795,77380107905914827313840288),(1796,96718677547956825762471968),(1797,1071986469458632899),(1798,7010591510957521100953),(1799,58337459986447837458366600),(1800,7010591510958125162646),(1801,968358592548864147),(1802,140204713058485),(1803,6936804533563641110676),(1804,9445818456959444656288),(1805,128657558904986),(1806,72846303896839356083912840),(1807,1153045213423902880),(1808,9371959421970586910846),(1809,9371950412566335791189),(1810,24093073464),(1811,8892344075503913148569),(1812,117659959255191),(1813,9371810785588482990238),(1814,102815747006615),(1815,72846562340426815028764842),(1816,8892402629446632571036),(1817,1135020367473262719),(1818,1144052857643057310),(1819,421967250374600801396880600072947041959940),(1820,986391134141128853),(1821,1139522868595876012),(1823,138555109081195),(1824,138555110015096),(1825,614090803668666511792611557428),(1827,139104060276923),(1828,123159665344664),(1829,136355146342520),(1830,139653681938516),(1831,138554169614460),(1832,139654890078332),(1833,64080005230591513344573586),(1834,76776124715054914449703099),(1835,139654620708971),(1836,139654621642872),(1837,17047568509),(1838,128658296528998),(1839,9372081032905696739542),(1840,1144037465017450622),(1841,623991299749885082857206480954),(1843,1121499673456353444)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2176902 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x262462389371349 0xbe436c422394aa 0x1d5435f42f9838e 0xf4c36c47558592) (w 0x13bc046870f0eaa 0xd742d385970b5a 0x295a3fec5710ad6 0x1ba452042238446)) (q (w 0x39163788a469c7b 0x131c2fa86010ff9 0x11641d9845700da 0x115a3fec0d9002e) (w 0x36400b87fd0bfa 0x33640ee8ca08ffb 0x6d42918b971752 0x39961f2806f07b2))) (q (q (w 0x3994734c7370b95 0x115424686010d9e 0x16b453f849d09ba 0x2c4409e808b002e) (w 0x39ae56e86dc9ccb 0x88c0e48e4518d6 0x3fc10680d5038e 0x4c29e85230dae)) (q (w 0x261a736c08d0116 0x1c3c72f4e6f8dd2 0x39b6387843d1cda 0x88c7228c6f1cd5) (w 0x1d3c6f781c903ba 0x17d43008e6d0b96 0x12ac26e845500de 0x10f42b5849d09ca)))) (q (q (q (w 0x4f41b080170026 0x2c441ae870f1cca 0x393a6f7c0d90ffa 0x329c72f4e4f8dd2) (w 0x37bc2d384e70b2e 0xd7438780d91cca 0x26023fec7fd1622 0x1774621899d03a6)) (q (w 0x310c6dd88309bdf 0x287c52189bd08be 0x27f44c48a4b14ae 0x15ac2d386cb1c9e) (w 0x11542618ca714fe 0x1ff42fe85ff0be6 0x1c3c06c8017087a 0x15c206ccb1106ba))) (q (q (w 0x116403585f3828e 0x22c1d98013002e 0xca417047fd81b2 0x1c3a6ddc3a31887) (w 0x1b441064e5f874e 0x2c4c6f74e65838e 0x286c2a38a349cdb 0x51a738ca6313f2)) (q (w 0x39d62918e7382ba 0x1ff404580131622 0x4c2f940d981b2 0x6340c2856e8be7) (w 0x29222f9c5f30ffb 0x314662889d30df2 0x17ca711ce23141d 0x5c22c83b300d6))))) (q (q (q (q (w 0xa8414c861c8be7 0x270c2ae89549cef 0x1bd44e94e7993a2 0x2444f54e7b982a) (w 0x2444ed4e7d9312 0x396c7284e7f92f2 0x25dc32a84729d03 0x26b44ec8a09140a)) (q (w 0x1bc45224e83940e 0x26f41878b569d0b 0x3a1e52589eb14a2 0x2952744cca71d01) (w 0xd743864e8b9d0e 0x3a362ca85710eb2 0x25a2747cde50db9 0x3a3c50d8e918a8a))) (q (q (w 0x41c0948e4d15ba 0x79c11586011d1a 0x2cac06e81c70392 0x24a465380131d12) (w 0xf841f383d5049e 0x293a115c18d001e 0x31066208a490c4e 0x180c7408b2b0fdd)) (q (w 0x24a412783e70456 0x12342b5818d001e 0x115c035806d194e 0x5c21e84590766) (w 0x3a115c5f301b2 0x71a2f9c3e707d2 0x3a3614e87ef849e 0x8ac0098e751c35)))) (q (q (q (w 0x2d5a115ce770112 0x292c52889bd0612 0x27ec2a68a1c9ceb 0x364c115800e9d27) (w 0x1c3c740422b81b2 0xf9c70d8e9586ba 0x8ac06c8d93001e 0x3a5e1c18bd68457)) (q (w 0x364c0078e770455 0x150c50340d981b2 0x1224263845a8457 0x27d42ac8a0688b7) (w 0x3a6e2a18a1c9d33 0x155451b4e9d941a 0x2b47394e9f941a 0x3a8639087069ce7))) (q (q (w 0x3a8e4ea86f91495 0x1bd4752c6f11399 0x2dea751cea31d4f 0x150c52a4ea982be) (w 0x3a847514eab943e 0x3a861d98c510ad6 0x1162756c4090ba9 0x15c4008800d11ba)) (q (w 0x150c2ac89ee91bb 0x29a652e8a689d5f 0x29a44dc830313cd 0x3ace652884a9d63) (w 0xecc1f38e950ae1 0x7cc54c4e959d42 0x64663892d1533 0x33142fe85f90c06)))))) (q (q (q (q (q (w 0x17644188ad10a86 0x217436786291bf6 0x3458c84571132 0xf9453f8b830022) (w 0x17e61d987fd087a 0x62314c5531425 0x17e47404eb5801a 0x17e674a8ea101b2)) (q (w 0x17e42b8835d0e1d 0x143a2fccea10766 0xb8a287c489098e 0x2f545214e958682) (w 0x26f418489a49d43 0x27443778a529d6f 0x2e265c4898c9d73 0x386c75dce730a45))) (q (q (w 0x21a2fcc5f91b26 0x2c6275ecbd3086e 0xf9c53f801118be 0xd743878d931d02) (w 0x36470d81451d7a 0x1bc44f145f98bf2 0x27b42a7895a98bf 0x150450f4ebf93fe)) (q (w 0xe8c1734ec193fa 0x3b1665a89d29d87 0x27b2763cec1141d 0x1bd452a4a85950a) (w 0x150c44c4ec993a2 0x440068dfb1d97 0x287a766ca590b2e 0x1b72767c9fd0a9a)))) (q (q (q (w 0x34ea768ca551d6e 0x15aa769c00d09ce 0x21aa75ecabd1d7a 0xa8430d4ed5865e) (w 0x23761d988dc9daf 0x3b5c46e89450ad5 0x295a3fec3b30ffa 0x39ec46ec9d50dde)) (q (w 0x3b5e3748a52928b 0x97c36e4ed994aa 0x263276dc9a504bf 0x218458a86f505aa) (w 0xc047648edb0dba 0x3ab63a68eac9dbb 0x15b276fce770bf1 0x344764ee19d76))) (q (q (w 0x2c62772c0111dc7 0x2a04773cda70dde 0x3b7c2fc8d931dd3 0x51c0348da89dd7) (w 0x352a776c8c50ae2 0x364c7758eed089e 0x352e06c85f90ffa 0x352c0068ebb1621)) (q (w 0x3642fc87fd1b26 0x1c841f94d4b9dbe 0x1c3c3838ee10816 0x1ff46c98edf1a96) (w 0x18821f9c5f901b2 0xfcc2fc83b3184e 0x1c96392861c8817 0x1c923fec30f0db9))))) (q (q (q (q (w 0x17e41f98de9049a 0xd743878b191b66 0x2af42b68085010e 0xfcc2fc80d91b1e) (w 0xb3c52847259b26 0x65a6a5c6e9184f 0x332c41c8d310ede 0x208431580a10bb2)) (q (w 0x21b42fe86030032 0x34441dd8b191dca 0x24b4383802d0fea 0x29bc30d88c50d9a) (w 0x16b42cc8b831112 0xf6439087290b52 0x17e406c843d07ca 0x1c9476f8ed306ae))) (q (q (w 0x2862058d9307e6 0x186c2778e331c09 0x36d20cbcd93118a 0x17e406c8197089e) (w 0xfcc3928edf1da6 0x286050840b1b26 0xe7c1ae8ce900dd 0xfcc050870f073a)) (q (w 0x36664982e68143 0x283450e854314a5 0x28dc2a48a1c832f 0x102e0078ee287e7) (w 0x1c965ed85f98022 0xb8a537c74b19f5 0x1bbc6d34ce98746 0x3b7e37789d09b67)))) (q (q (q (w 0x29045298ccf130d 0xddc4c74ee39376 0x30c4007437786fa 0x2c344e94c318496) (w 0x333639d8ccc9dcb 0x3bae2ae854312b9 0xb92776c1c70109 0xcb406d4eef8656)) (q (w 0x283a778c2e705c2 0x86c4ea4ef38dea 0x3bde1898cce9deb 0x188477cc4ab0d15) (w 0x3bee73b824d0c3a 0x1872736ce6d10c1 0x1b7277ec24d0cda 0x39046208eff9572))) (q (q (w 0x390e7218eb11e03 0x35366fd8d4d1a21 0x2ff62d6868117f9 0x295a781c60108a9) (w 0x28e2782ca511766 0x15544be4f079936 0x3c2e12686209e13 0x3602786c6d314b1)) (q (w 0x17f422a4d8187c2 0x3c462cb84f09e1f 0x3a02789c33f05c5 0x19845224f158d8a) (w 0x195451d4f17947a 0x314278bcf170cae 0x22c5e94f198e5e 0x3b8a78dc56b1dc2))))))) (q (q (q (q (q (q (w 0x26ec4f48313077a 0x3b8e4e98a53130e 0x51a734c5991cd1 0x16bc3924f1d801a) (w 0xafc35f4f1f8b5a 0x3c8e3ff8c509e43 0x27a2792c1d31345 0x15aa793c9d30782)) (q (w 0x35940944f29918a 0x262a46ac12d11aa 0x282a52eca5d1d62 0x155e51a89690aae) (w 0x25626b2c6f513a1 0xeca4aec95d0a9a 0x39ca78dc56b1e36 0x386c2918f2b830e))) (q (q (w 0x3c8e7918ea29e5b 0x3cbe2cc85a91ce1 0x39cc1734f319e52 0x3cd665480829e67) (w 0x15b47708685015a 0x1afc1478c529e6f 0xecc2918f370e36 0x19b430d861d094a)) (q (w 0x3cc430084891e46 0x1874007825698a7 0x33ec35f85af057e 0x122462987390e56) (w 0x19b40508a811e62 0xddc65f4c539e46 0x331c6d38cc51996 0x19ac30d4377801a)))) (q (q (q (w 0x15c2798c8c50c16 0x21279cc56b1e56 0x3cee0378257019a 0x1ba79ec1f315f1) (w 0x3cfe09b81411e6a 0x166c0588f350ea9 0x22479f856d0316 0x18823aaccdd094a)) (q (w 0x94430e4f358496 0x314e62989449e83 0x36d27a1c31d1cd5 0xecc30d4f45801e) (w 0x26fc1e389a69e8f 0xebc1388db89e93 0x114c291804502ca 0x225c387869f1e8e))) (q (q (w 0x3c8c7988c530cbe 0x31146e3861a98a7 0x130c794857119ba 0x314c781860100d6) (w 0x165c0074c539e46 0x13a45e94dc78b36 0x3d1e0ef82e09e47 0x15ac7a5c59914b1)) (q (w 0x9446d44f4d8766 0xecc036862119ba 0x177a7a7cc1b08b2 0x17ac79b4f519626) (w 0x181c7a784530a46 0x3d4e6288c530c1a 0x2e042ef831d07a1 0x3b244b98b89131a))))) (q (q (q (q (w 0x1ba5c0cec50436 0x35c2f588a71952 0x1b345c08523019e 0x1b4c229843d1ea6) (w 0x314c30686071e9e 0x61c78e4b8198a2 0x186c2b8806b0cfe 0x306c46284551e52)) (q (w 0x4ac4724ec58bf6 0x20c0ec81c7044e 0x2b40bd81830c32 0x148c7708f370d0a) (w 0x1b3c5a68453091a 0x2e047628c530c0a 0x89e628856d0ad6 0x20a5a6c6ef1395))) (q (q (w 0x91c30e4f1d8282 0x2243454f538d06 0x3d5e0ec81c69eab 0x36a2113c2271289) (w 0x15c46228da98026 0x11641d9806b00da 0x3c5d980189eb3 0x3d040424bb39632)) (q (w 0x3d7606988e49eb7 0xb525d9c00d1765 0x3d7e4db899f0612 0x3c7b0c1fd038d) (w 0x340c476825103b2 0x148c7ae806f11ca 0x89c2d78f5908a6 0x12142448bfd0d9e)))) (q (q (q (w 0x31445c08ec50c0a 0x23b2113ceb918a6 0x3d840424b81801e 0x39ec7824bfd848e) (w 0x8da7aec8611626 0x1bd44e54f6183b2 0x3d9637a89ce9ec7 0x25127b3cf630cae)) (q (w 0x5ec7704227844e 0x15b424483b30b9a 0x3da62cc8f290ad6 0x254e184831f12a5) (w 0x3dae2b58ee10765 0x18741238f3b0a45 0x3d127b6c67f1e82 0x18342298f6d001a))) (q (q (w 0x165c6298f4f1d8a 0x31441138f691ed6 0x186c14d86209e8b 0x18741238f3a9edf) (w 0x3cee7b784a51e82 0x5942ea84230ea5 0xbfc36c4f7182c2 0x1bc0ec80850156)) (q (w 0x1b7418082371ee2 0x3cec14f82951eba 0x3dbc2528ed90a46 0x1ba44e94f3b9c6a) (w 0x3cec1d94f5d8dea 0x122471a843d1ede 0x3d143028607091a 0x2847b585970b2a)))))) (q (q (q (q (q (w 0x314c62882271ed2 0x15b42448d269e77 0x89c79d859b1e52 0x3cee37c8a46844f) (w 0x1c1a7a2c6f11369 0x3c6c7518f6b8e36 0x1b342db4f71844e 0x3d3c7708f738da6)) (q (w 0x15aa7a7cf711836 0xe27acc3b31eb2 0x1c6c3ac40ab8156 0x114c3838ee11cbe) (w 0x314c7a786051eb2 0x25b27a7cf71044e 0x3a445054f598aa2 0x36a40a34e919436))) (q (q (w 0xecc035806d0ae2 0x331a6d4cf7108b2 0x346658cc5197e 0x165c1b78ec51eda) (w 0x148c79c84a5008a 0x1c3c7b88f4f1dc2 0x8da65fc2271b52 0x181c6dc894d1dba)) (q (w 0x9dc13d8271197e 0x23140378045091a 0x2cc79c8165094a 0x3b841b785970a46) (w 0x3d3c7b48da90e1e 0x32fe1138c531ee2 0x2e2c0fb80e70ee9 0x2a2c54785e50bc6)))) (q (q (q (w 0x279c16a87d90fa6 0x274451f8a1b1372 0xcdc12f88b51286 0x52c09581bb0602) (w 0x50466c86510106 0x3cdc303817b0306 0x16bc36686cf0ada 0xe9c022816918a6)) (q (w 0x1294387836f091a 0x148c059808b17a6 0x32fc66e83b3118a 0x349c2b6414b844e) (w 0x1c1c0a587590b36 0x231438783a70912 0x22c66e8bd3094a 0x52e1138c53197e))) (q (q (w 0x75a113cf3b13a1 0x16b439547ab8f56 0x3022629cbd31e46 0x30262128429068e) (w 0x27225d6cbad0ad5 0x5942c84cbf8dde 0x2e760af8b9c8b23 0x3409d8f5300dd)) (q (w 0x2f4c3368f3e9b53 0x22c6b7856d0986 0x1bbc4e24d6f8b5e 0x3b7609b806e9d8b) (w 0x30067488eeb1801 0x99634c82650d29 0x3a460258353046d 0x15b42b885ad17a5))))) (q (q (q (q (w 0x2534776868a9dd7 0x165c2b54eed8c3a 0x30f42b54f238956 0x15b4754853c9e6f) (w 0xcac1704ea98b2a 0x32b665689e48657 0x3d3e4d2831b13d5 0x3bb2086c4ab0219)) (q (w 0xadc1404f6984a2 0x2a6e2558a9a9edb 0x26fa7b8c0d30a45 0x32bc4ea4f75878e) (w 0x2be0578038995f 0x14f40d68b7b0ad9 0x122424285950b9a 0xe8c19d82e09eef))) (q (q (w 0x5560aa84069ef3 0x257467f855113dd 0x3dee35a842a99ff 0x2f8a7bec5950ad5) (w 0x150c4e24be383e6 0xd1406d4f7f9386 0x27fa7c0c2e705c2 0x18a664089ef0c52)) (q (w 0x26f2640c6c50295 0x29444c489eb1162 0x2e9a458c9d51486 0x39ca5d3cf6f1536) (w 0x386c5e98f838116 0x1b8c1724f859e72 0x3e2632b85e89f0f 0x295a640cc811289)))) (q (q (q (w 0x195c23948b19162 0x261c4f489bb1f17 0x148a7c6ca41149e 0x1b7c3834f8f9e72) (w 0x52e0a58c811f23 0x320630d8f6f0d15 0x3a7c9c66d1c61 0x16642b547ef8fde)) (q (w 0x50c2cd856e9f2b 0x3e667448db49f2f 0xecc5958d3b1f2a 0x1b3c2054f958296) (w 0x21404380831b6a 0x1b3c7a64f9b90da 0x34ec7cd8ca71d02 0x3e540a58b2b0766))) (q (q (w 0x3e7638d86be9f2b 0x3e7e00782090fdd 0x1fbc62c82910d7d 0x17ac15146bf801e) (w 0x3c105824f1f43 0x2c4c0e485de9f47 0x2cac3628f989f4b 0x52c1d98f951a76)) (q (w 0x36d42cc8ebc9f2b 0x1bc1b2824d0492 0x35c30284531926 0x9347404f99819e) (w 0x39a4649806f06ca 0x3e6406b848908a6 0xb7411b4fa78a46 0x93c0fe82bd06ca)))))))) (q (q (q (q (q (q (q (w 0x229216ec1db001e 0xb74436884d0a9a 0x3ca466e8f7d0b2e 0x3e9c462860b0096) (w 0x148c0678d311f32 0x20ac2a888a49f33 0xd9412486d310da 0x34c42298c9300de)) (q (w 0x3e6429180cf01ae 0x76c10087ee9057 0x33742cc85971b6a 0x20ac462860d1e52) (w 0x2cac7cc8523019e 0x20ae050814b1f2a 0x3c35982bf1a35 0x21b27d1c5971f46))) (q (q (w 0x3df42638fa319fe 0x231422a8f2919ba 0x2847cc882b0bea 0x35c698814b1656) (w 0x20ae7ca8523019e 0x3e6c6498dc900dd 0x21ba7ccc60508a6 0x92421fc86d087e)) (q (w 0x21be649806f06ca 0xb746538a7f1d01 0x12c3058cdd1f32 0x20ac43784c308a6) (w 0x34c429180d7019e 0x52c7ca80a11656 0x148c0678d31087e 0x17e216ec82b1f2a)))) (q (q (q (w 0x50c43680870da6 0xd941b38249048a 0x10fe2298c9300de 0x329c437c6cd1d01) (w 0x3e640438f729f33 0x10fc79488c519ba 0x52c59582dd019e 0x148c06b882b0142)) (q (w 0xe3c40042dd9f2a 0x1bc6e48db4887f 0x3a22415c4531926 0x20ac4628db51656) (w 0x284362814b1656 0xb7429180cf01ae 0x9541b642dd9f2a 0x31866308a1c9057))) (q (q (w 0x37264c389371345 0xa8a64cc62b1931 0x3c944c34e898452 0x88611082a29e4b) (w 0x21aa7b9c249038d 0x82c0074f958de2 0x165c52c47ef8fde 0x1b3476a87ef0b4e)) (q (w 0x34ec66e856b03ce 0x115c1d9806d0bf6 0x115e0a582dd08b2 0x9241b2839d1d01) (w 0x1834229806f1f33 0x3e827d1ce1b027a 0x3c3f7824f0452 0x3a027d0c2010b2e))))) (q (q (q (q (w 0x17ec7948fa11caa 0x5143668ed51f46 0x28422b8e1b0286 0x74c7a144578296) (w 0x21b441788211e87 0x74c2944fa1887a 0x291c4ce8981136a 0x1c3c1af85ec9f47)) (q (w 0x1b40f38fa110de 0x231422a8e1b1a76 0xb7422b85f50bee 0x34ec6da44578296) (w 0xc7464c86dc8bdb 0x20bc00c882110e6 0xd9a437cabd10da 0x934037852302ca))) (q (q (w 0x187426183b30ad2 0x10f443785eb0bda 0x1b340a582dd0142 0x23142f6486f88ae) (w 0x1b340a5886f0bf6 0x32661ce870e90df 0x1ba7d0c14b1bd2 0x379c30d839f0986)) (q (w 0x28443785eb0e1e 0x3cc2437c4570296 0xdb2798c5f50bee 0x21bc12a800f0286) (w 0x115c60d88811e62 0x278a22bc14b0142 0x1ba437c9b5078e 0x15ac2b684c3027a)))) (q (q (q (w 0x9240468e649e63 0x3e9e2b58f3117a6 0x166438d850f0d7d 0x52c6b78fa70b5a) (w 0x16a42cc8f1e8d7f 0x3af464a8d3b010a 0x34ec42e8f950296 0x35be0a58ebd192a)) (q (w 0xd941ce83911c85 0x10f479886d10492 0x8dc1808f009c87 0x114c03781d9056a) (w 0x7f409e843d1e9a 0x50c72185ad001e 0x114c52c4f019dd6 0xd94780839d00de))) (q (q (w 0x16b42cc800f049e 0x181424686cf1c86 0x115c16e80a10c0e 0x3bac09e81431ade) (w 0x2e6c35f4e438296 0x52c0508f310492 0x19e439c8f208d7f 0x398c3758fa29737)) (q (w 0xae415182091e03 0xd941b78b9b0772 0x10f478f8679049e 0x39a4775813d06ae) (w 0x122436786bf0ffe 0x115c16e80a10c16 0x1afe721814b1ade 0x93c0fe82bd0545)))))) (q (q (q (q (q (w 0x231453f800f0cf2 0x50c72186bf0c02 0x35bc0a580a11dd6 0x29fe7cc8f308d7f) (w 0x1b640fe8e891f3d 0x39542cb8595001e 0x3a04013860706be 0x29fc64a8cdd0ae2)) (q (w 0x52c22b8d6f0d7e 0x1afc740870f0142 0x37bc79285dc94ff 0x390464688611626) (w 0x9241b2839d0722 0x10f47948f310c02 0x52c6b782dd0142 0x1afc7404def94fe))) (q (q (w 0x39a67118a549c87 0x1bc44ce8b771301 0x391464688611626 0xe5403784531cd2) (w 0x182c387843d073a 0x4f422b86bf05ba 0x52c6f78c950ae2 0x7f415146bf9c86)) (q (w 0x3c2d38e7096ef 0x362434f86b316ee 0x1804387843506be 0x15c466e8e430d7e) (w 0x52c0508def192a 0x3232359ca7f1ade 0x21b441788210136 0x22a462c800e8137)))) (q (q (q (w 0x2af41c8827b0136 0x12ac050843d06ca 0x9342b681430ad6 0xb74359814b1bd2) (w 0x29a41e88bb28d7f 0x2a846628ccb0da2 0xe4413d8eed0286 0xd941268143157a)) (q (w 0x12ac12686bf1e06 0x15b46f48fa10986 0xb74050843d0ad6 0xf4635984570296) (w 0x16bc0a28aaf1da5 0x20be0c580b08d7f 0x29a62b8835f0c41 0x3b4a53fc56906cd))) (q (q (w 0x1bc0b28db5105e 0x20ac1b6824d04a6 0x17b2417ca690ad2 0x29fc30d4aa194fe) (w 0x2843878aa10cda 0x303c1e886b30296 0x35be359814b0142 0x59404d87551da5)) (q (w 0x94c30c806f0726 0x29a42b4836d049a 0x9341c9806e8eab 0x19b435f861d0136) (w 0x29a42618dd30eaa 0x15a4415409b887a 0x122404d4755994e 0x1d5422b82dd0c16))))) (q (q (q (q (w 0x2840a586b307a2 0x130c534409b9ade 0x1acc6b7809b1e06 0x29fc1e8409b8296) (w 0x3e6a53fc0a10296 0x186c2cc871f0e1a 0x2a6c53f8d3b1902 0x52c35983d10eaa)) (q (w 0x26e22b809b0142 0x20bc2cc86bf1f35 0x29a42618dd30eaa 0x52c05083d10136) (w 0x303c550409b8d66 0x26c36280a10296 0xf4442d8de887a3 0xf460a580a10e1e))) (q (q (w 0x375429181651a6d 0xb7426185690766 0x1d542f680a10296 0x26c36280a10296) (w 0xb7604d8f9107a2 0x52c6da87ef1ed1 0x1b142618f0f0956 0x37a47d0814304f6)) (q (w 0xb7455e856b0ada 0x3a0404d814b07a2 0x285c2a289648297 0x26c362814a85bb) (w 0x4204dc09b1f22 0x52e66e8a9b1ede 0x299c187831312e9 0x914110828087a3)))) (q (q (q (w 0x15542ac89f28443 0x26e41e389e688af 0xe441228f6c8bdb 0x10dc0a58e808d67) (w 0xad47ce47558136 0x113c228860b00de 0x143c3668a590cf2 0x166466e85ad0022)) (q (w 0x15c409e87550b52 0x2022287c09b086e 0x16a42878f4d089e 0x1ba287c09b0eaa) (w 0x15c409e850f1932 0x3a623aac09b086e 0x362472c8f070de2 0x52c3aa844d08a2))) (q (q (w 0x202604d84370a1e 0x20be38784511ba1 0x216e4c981d312ed 0x8cc2ae812d12b9) (w 0x171c2f582a30462 0x181430682050e0e 0x16540088eab1c8a 0x5406e8cdd0b2e)) (q (w 0xd7c4178e4d1656 0x4f422688090e1e 0x10dc0a587550ae2 0x395428780a10136) (w 0x882118c50f1012 0xe7415a870d0e3e 0x1814303844d00de 0x16b400886cd1b9a))))))) (q (q (q (q (q (q (w 0x143c66e80a10462 0x26c21b8571027a 0x2840a58c508143 0x27b2110c09b086e) (w 0x1c3a118c4571082 0x8842b88cdd0faa 0x26c21b80150142 0x37b435a85d08143)) (q (w 0x1f5479942218502 0x10dc050856a88af 0x15144ac40a18136 0x10dc0a58f148a1f) (w 0x311204dc0a10136 0xa3c21245c7973a 0x1ba47c645eb86ca 0xe3c19f85ea8c1b))) (q (q (w 0x28642a289668d6b 0x166c00847559412 0x3e4404d47d58b2e 0x1fb44dc409b8142) (w 0x20263a087068143 0x275454c8a9f17c5 0x262452589eb137a 0xe429e48419486)) (q (w 0x157c5184959807a 0x7f47ab495d93ea 0x27ce2828f1093db 0x3dfa533cc931f01) (w 0x29fe0cb8a698dde 0x173a54ccc49195d 0x77c7294a9f8dbe 0x28fc05089849543)))) (q (q (q (w 0x15ca050c8ff1286 0xee25cec0110286 0xa6412c4c4584f6 0x426b7c36706d6) (w 0x39dc60344a7894e 0x35663388d58980f 0x346fd854d1099 0x33126e8c00f0022)) (q (w 0xcf46f84cc5801a 0xe445fa8f729bdf 0x4f4250806e97eb 0x10ea6f8c56d0ad6) (w 0xa7c3454e4388d6 0x9540e384ab0c3a 0x50c0074e89994e 0x2da2755c36d0546))) (q (q (w 0x3a1c6c1f3071a 0x28725b4c3e307c2 0x2af2775c9fb08be 0x4f41dc4ed39da6) (w 0x17b62f68a549ddb 0x36da1c8c391150d 0x29044dd89e90cae 0xdaa543cdad0dd2)) (q (w 0x3c0e6ea85710c2e 0x3c3e4b98313134d 0x26b278ac0d70a4d 0x26aa78fc9930612) (w 0x285a790c9910612 0x29ac472422b8456 0x150c50a4f3394b2 0x28227b4ca051e9b))))) (q (q (q (q (w 0xe27b6ca190a86 0x165429e4f7381e2 0x3e562cd856c9f23 0x29145188c830d29) (w 0x27642a189da9907 0x3e6e37a89c29f33 0x27327cec0cf0a4d 0x253a330c9cb0cc2)) (q (w 0x270a4a7c323064a 0xf27cfc9c10ab2 0x56c0d84fa188d6 0x2cc16d4fa782f6) (w 0xb5a16dc5270e1e 0x252467bcdc519ee 0x2a2c58a893703da 0x2c4c2ee844310ce))) (q (q (w 0x74c18e86dd10c2 0x3ea61c084029b8b 0x1e144238dc30c6d 0x9ac7594847863a) (w 0x371433188470796 0x6c434876f162a 0x12f44338a8b15ea 0x218458985dd126e)) (q (w 0x6e0e9831d0dba 0x24dc0f68dc319ed 0x110c4338a8b162a 0x1b744308b130bba) (w 0xb5a0f6c1d3063a 0x18dc42487810182 0x30644e6426b863a 0x278c3a2826b039e)))) (q (q (q (w 0xb6c25e8a070036 0x21845898b150bba 0xc7431286dd0136 0x26744c0893703a6) (w 0x24ec47b88af1476 0x1a3c74086ff0de2 0x1d3c0d78e18839f 0xb6e265809a84d7)) (q (w 0x176231bc7431bb9 0x26a319c4490c66 0x377c423c51f0d4e 0x21242aa8a069093) (w 0x73c74086371462 0x1b5c4da41cf8de2 0x221613788849093 0x26a60cc5551461))) (q (q (w 0x133267bc43d171a 0x1d0c32f4dc5894a 0x244c18e8cee9bbb 0xd401985e69c33) (w 0x5146c787f49d67 0x246c1b78c0f06ce 0x2541dd83c1080e 0x18ec6e24fab812e)) (q (w 0x3ebe126806e9f5b 0x33ea5a1cb4300dd 0x14343a78b430c7a 0x3ec636b89a89687) (w 0x25c04a8fab0809 0x3eac6dd891e9f57 0x8640e481f3122e 0x36ee04b80930516)))))) (q (q (q (q (q (w 0xb9a25fc4bf0bb1 0xd9c12681e10d0a 0x3c9c6498365181e 0x69c5b34f278776) (w 0x19c45c38b191376 0x2d0c32886a30cde 0x2baa351c74f0746 0x174c3378671034e)) (q (w 0x14343a78b431c4e 0x3ec42a18e7e96cf 0x1b5c4dd4e2793b2 0x3ec63748e9e9f57) (w 0x10327d9c6d713b5 0x26c7d64fb59f56 0x1bd46894fad8c76 0x24ca7dbc5551a27))) (q (q (w 0x1b5c4d64fb98aaa 0x3ef644b89d89f77 0x333c4dd86d71d35 0x1ba400d89a31e4e) (w 0x14347d6860f0d1e 0x3acc4308b131646 0x1b741fc88671516 0x36ec70c4e9b97e2)) (q (w 0x3eba6ddc50d1f5a 0x38661b38365027a 0x2d0c4d1865103d9 0x3eb437489e90d46) (w 0x21845898b230a1a 0x1b744338a8b1d66 0x182c6dd8e9b17e2 0x1dbc4338af5039e)))) (q (q (q (w 0x26ea0f6c6dd10d2 0x3c9c1b28ccf07c2 0x2c644d182531926 0x183c73d86e90036) (w 0x3acc4308b131646 0xfe436e88671516 0x251a00dc68f17e2 0x2f342144ccf8dd2)) (q (w 0x2f3633882bf07aa 0x27a458c874f1baa 0x6c6ddce7b0dd2 0x7b42cd8597199e) (w 0x73c305850d1f5a 0x3eb45b38e268037 0x1a8c4d141ed8a1a 0x1ba42868fad13d2))) (q (q (w 0x7b60f688671516 0x7b42cd85971b75 0xc8c189831d064e 0x182c2868fad0036) (w 0x3ee4493401b839e 0x39bc00d8fb083db 0x1a8e022870e8037 0x2d9e70c8de71c75)) (q (w 0x18e425285090999 0x389e26885e29b77 0x212a71dc6390d45 0x25242ee8381097a) (w 0x21845898b1505a6 0x12f649b83230122 0x38ec4c9885b1f7a 0x1a3c7db89271136))))) (q (q (q (q (w 0x26c6dd86ff0c1e 0x331a425cddd0c72 0x3c244bb485b801a 0x182c00d8ddd1096) (w 0x327c4cd401b839e 0x18e43a186370e1a 0x212c2aa8a2e9097 0x6c4bf8a051c7a)) (q (w 0x25c202401b839e 0x114c266484b812a 0x252631d84a50a12 0x386264fc09b0a3d) (w 0x158c4b54e3b9926 0x12f274dca6b1cdf 0x27a474d89a31e4a 0x344c45c8947130e))) (q (q (w 0x6a25ec60f0dd2 0x5842914f09993e 0x148a7dcc5d51e4f 0x4f47814fbd81ae) (w 0x263449b89729e07 0x32345618cf69f7f 0x18947df8f03097a 0x1f247dc8fbd0436)) (q (w 0x1a3c78486a70d52 0x182c0e7801b1292 0x12f431c8c9e897b 0x390a00dc1cf0036) (w 0xf8466241cf895a 0xf5c66244bd87c6 0x198c6b94f0387aa 0x16ac129800c8cc7)))) (q (q (q (w 0x51455e8af306da 0x19bc38e861e9ae7 0xf8c1f08cc50956 0x22a4705886c8e3b) (w 0x3c266b68cc49c17 0xb5a7dcc01b1dad 0x2ab43f08b150a32 0x26e42f680a103e6)) (q (w 0x74c4f38a0b147e 0x2d9a050c9851912 0xd5c37f80a10e3a 0x26c6dd86a31342) (w 0x146600d8fb90c16 0x6341f0810f1989 0x268428c80a116ce 0x36ec37f83570d46))) (q (q (w 0x182c00d8fb90136 0x3ee444b801b1aca 0x1bc1ce89d08143 0x1c3c29381650dea) (w 0x6c3058dbb0142 0x6c7228fb90136 0x1466022870a8143 0x2847dc86391c89)) (q (w 0x3abc542401b8036 0x27ec2ac8a0c8143 0x17b600d86010dd2 0x188238ecd9100dd) (w 0x329a542c71d094a 0x58c2e84aad894a 0x1d3c0d38b2c9b23 0x2564063890c834f))))))))) (q (q (q (q (q (q (q (q (w 0x3ee625688ba9b77 0x3f061a381af0859 0x3f0e0ec824b0501 0x12b421d8b6f1141) (w 0x2cb63a78b2c9f8b 0x43c00786711e81 0x5e60bc878e9f8f 0x3d1a7e4c06503f1)) (q (w 0x3247094fcb872e 0x3eb62858fac9c27 0xcec3a783a30849 0x3b5a7e6cfad058e) (w 0x375470c45ed8bda 0x27ea7e7c3d31daf 0x33dc28f4fd18dd2 0x1f227eac8351fa7))) (q (q (w 0x147c04d88c5042e 0x17b62f6801b0c02 0x3f1625682171f89 0x39ea7ebcb5f1ef9) (w 0x12b410b45ed8bda 0x22a4705886d0f92 0x17b62f68e80842f 0x18046ee851f0461)) (q (w 0x17b400d86390136 0x3f6e059825e9fb3 0x1c1a7eec6391c8d 0x26c7ee8dc50d62) (w 0x1ac46e24fdd8c72 0x18e404d86a31b3e 0x3f647ee8d648d63 0x36241184fd98bda)))) (q (q (q (w 0x2d7c2b54fdd8c02 0x6c3008fdd1fbf 0x3f767ec8ea30bda 0x3f8611885950141) (w 0x18047f088471865 0x17b400d8fdd1d46 0x6e7ec8e451fb2 0x17b619d81df046d)) (q (w 0x10a27ecc01301b5 0x34427eecdd507aa 0x6bc6ed4d118022 0x57c70d85269bb7) (w 0x197c383889d17a2 0x1ba7f0c70b17a3 0x69c49481ad0bda 0xb1c7d68fcd165a))) (q (q (w 0x2cb61228364834f 0x1274266869d09e1 0x1a7614c836689e3 0x15c42738f0306cd) (w 0x2b9c48e4f03827a 0x364444e4fcd8bba 0x94c6be4d918d52 0x3f8e7e38e0310d6)) (q (w 0x3f1a7f2c24d06d5 0xdac0c2813d0f92 0x363c4358255181e 0x6c52b8e5b157a) (w 0x3f9e00d8a57182a 0x27f40e986011311 0x218458a855905a6 0x3fa64d28f4f0dba))))) (q (q (q (q (w 0x2af44358d6d1f8d 0x295c3758a4b1b1e 0x3fac13f8de89fd7 0x305452b86eb1496) (w 0x3f9e00d8a571fce 0x30ca7f5c5551471 0x29527f6cb2b0d4e 0x1a9c3874fef9936)) (q (w 0x3fce7f38ff18e16 0x27ac4d283711fd1 0x28e27f4ca0f13aa 0x327a7f7cfef1b12) (w 0x3f9c7f98dd30c86 0x190e7f3801b1fde 0x3f9c32186b11d45 0x33dc2938fe88d63))) (q (q (w 0x97c43080b31626 0x1ac44d28f4f0dba 0x3fcc321836f14aa 0x70c54246438036) (w 0x158c51c46b183c2 0x3fa62aa8a54950b 0x2ab27f7c55913f9 0xe547514ff38c76)) (q (w 0x3f9c44b86429feb 0x33dc28f8e688c87 0x295473e88611626 0x3d6273ec01b0c86) (w 0x165450f8b7f035e 0x6c305864314aa 0x6c7344f599cfa 0x158c4b64e698c86)))) (q (q (q (w 0x3fde51c843f1fcf 0x33242d385ab1fc5 0x219c04d8a8b1f8a 0x252436e86251baa) (w 0x2694111831d126e 0x39f47ac8e691fee 0x26243218a4314aa 0x295c60a860b0036)) (q (w 0x153452a42238036 0x18044fe8595143e 0x190e111801b0c86 0x27f4321855f1471) (w 0x6c52a82230c02 0x3fc44238bd08037 0x303a00dc01b1cd2 0xe5c0ef8e351d1a))) (q (q (w 0x37a47918db502f6 0x73c55e85cf0ada 0x2c4c67b8e4f0447 0x1ba450e464390c2) (w 0x190e2a18643108f 0x36d25e8c5070b95 0x77c0ed8df1157a 0xc045e88ca11cd3)) (q (w 0x190e5f886430dba 0x190a111c2231d01 0x3b6430386050ea6 0x2ff477c46438036) (w 0x31cc0098f351952 0x2ff60ef81cf1b76 0x39ea6ddc6f512a9 0x1c5417746438c86)))))) (q (q (q (q (q (w 0x3e4454389bb01be 0x268c22e831b0dae 0x36b43748b2113d2 0x217c5458ae3151e) (w 0x1b5c52e4e7d90ce 0x3b6473e86dd1df3 0x3cd62a188469cfb 0x2fc400d8ed91cfa)) (q (w 0x2fc2321ce3d0c86 0x3b6432185951e6a 0x39f613d8c068c87 0x147c06b84891a35) (w 0x3f4a7accd310a46 0x2ebc7e2c8611626 0x3d6437489e91346 0x1d4c76c86050c86))) (q (q (w 0x3b647d886438036 0x3540238cc09fa7 0x33dc74d4cc1908e 0x1ba451b88611626) (w 0x26ec660896a9d37 0x1ff42b185490602 0x28dc4f48e9b0dba 0x2ed429e4cc18dd2)) (q (w 0x16042068fb50e2a 0x1b5c2a48846881b 0x2c8422e840d150e 0x217c5458ae3151e) (w 0x268c18d8baf10ce 0x293c4f48a371982 0x190c7e98e3d0dd2 0x6c76c86050c0e)))) (q (q (q (w 0x2a1e12a81c68c87 0x3dda5dac30905dd 0x33067bc851f1cd2 0x1bd44e98e691059) (w 0x3dde2c08e9b8676 0x26ec5da81f702f1 0x14ac7c886d701be 0x251c48185bb0ace)) (q (w 0x17c413857e82f3 0x268c0bc8f348aff 0x2c7c22e84d71eee 0x217c5458a8f1642) (w 0x190c76c860710ce 0x6c5f886e9149e 0x209e0fe8e0e82f3 0x26ec1848e9b1345))) (q (q (w 0x1b7474e8bf18dae 0x190c76c860702f2 0x5e62c0801b0dd2 0x33044b58551108d) (w 0x147a707cb0f1a62 0x6bc244c5cd0912 0x383c4d1831f12d6 0x16040bc8fc50dba)) (q (w 0x190c76c86050c0e 0x37a20bcc01b0dd2 0x35cc6da82551eae 0x2832707c595039e) (w 0x383c42385431f8a 0x7a47278e7b0776 0x2b8c67b8b1f0e2e 0x219c42f8b131516))))) (q (q (q (q (w 0x383e527865710c2 0x37525f8c59517e1 0x3a6e15d8423161e 0x39ec1dd8f23153a) (w 0x3d40d787171c9e 0x3cd47ea887a9e6b 0x268c09583091376 0x25ac69881af008e)) (q (w 0x2fc44238e9d0aa2 0x5e470786dd0602 0x181c3748a4f0cae 0x190c00d8ed90c0a) (w 0x190e5878cc082f3 0x3ec20bcc1791c79 0x39bc51b4bf19a62 0x2fc65f88cc18dd2))) (q (q (w 0x2a3c590845d0819 0x1b74433885f1516 0x29044d189bb0612 0x329a206c6d70dd2) (w 0x2d446da86950c4a 0x12440e78d7309e6 0x11747278e7b0776 0x2b8c67b8b210e2e)) (q (w 0x217c5898bbf1516 0x195c023886110ce 0x36b420686e91482 0x181476c817917e2) (w 0x3eaa206c01b0c0e 0x268c20686dd0612 0x3b640bc8bf10dd2 0x28bc2b18962881b)))) (q (q (q (w 0x3b642068cc097e3 0x1ba41f9440d82f2 0x28bc2a48a149983 0x3b642068cc09ae7) (w 0x88c4ea417982f2 0x295c30387530dde 0x16540bc8b1319ee 0x3052111c01b0c0a)) (q (w 0x181c111833b105a 0x29445898aff0392 0x88e00d817914ae 0x12ec0ac851b1049) (w 0x3d3c1c1808f04be 0x269445e894b13d6 0x9541dd8bc4881b 0x37c05582ef04be))) (q (q (w 0x4ac4de8eb70166 0x6bc02386d7025a 0x15b228dc9a5068e 0x25b42ae8a0f0b82) (w 0x103474081cf0a36 0x269437781d513aa 0x181c2b385950446 0x16ec3158ed90c0a)) (q (w 0x3c1442f8a8f10e2 0x295c00d8a5115fe 0x5e44308b1319ee 0x287c2a18d388447) (w 0x21845898cf70446 0x287a111c1791db2 0x283c36b840d8a86 0x3d3c3fe8f59137a))))))) (q (q (q (q (q (q (w 0x146e36e89eb0ea6 0x388c60a8e691a1d 0x146c52b86071a62 0x181476c81790446) (w 0x165432145c18036 0x15442ae8a1f141e 0x146c30385c112da 0x181476c81790446)) (q (w 0x3a6c70145c18036 0x3a0460a8f2307a6 0x287c07a8543141e 0x6bc02386d70256) (w 0x2694768831f12da 0x1b74180851b0b82 0x3b6430386050446 0x88e0bc8a570036))) (q (q (w 0x3b642aa8d31141d 0x3f9c0bc82231472 0x5e41118a391db2 0x97c26d8a0e8a37) (w 0x21c467b808f0aee 0x2ebc1c188611626 0x27ac28d89a51e9e 0x294452b862b1db2)) (q (w 0x5e41118a390036 0x3f9c21f8c148a37 0x295c76c8555141e 0x51470945c19472) (w 0xbb41dd86488c87 0x17944de8eb70ca2 0x9540e381e903fe 0x190c0e7886a8ea7)))) (q (q (q (w 0x209645d8de88c87 0x3a043a986431991 0x33dc37781c913aa 0x2c4c5458a8f15fe) (w 0x283c430886710be 0x181428d85c10aaa 0x290c1118a390c0e 0x6c76c8a5114ae)) (q (w 0x1b5c664464382f2 0x146c2e086431da2 0x28e47f381790446 0x5e676c81790446) (w 0x1145fe86851d29 0x16542b68f7d094a 0x77c03742238682 0x4f417084c50a37))) (q (q (w 0x88c751839b1656 0x16542b68f7d0682 0x28242ae89668447 0xb9c0ed89588b83) (w 0x190444786850276 0x73c25280450d46 0x73e2ca856d1efa 0x2a2c22e8b211475)) (q (w 0x24e44338f910de2 0x17040e786d71d1e 0x15b47be83b30446 0x1b5c49c41cf8b2a) (w 0x34c428f84851f22 0x73e2ca856d039e 0x6d45668f390259 0x16ac5f4839b008a))))) (q (q (q (q (w 0x367c1f887070e16 0x18143038341008e 0x88e0bc801b0eb2 0x1bc4689856312c9) (w 0x1d646cf8223090b 0x181c0e781790036 0x73e0bc801b0c0a 0x2cac74a80d1111d)) (q (w 0x141c6e242238736 0x367c02287050b83 0x3440d58bea8c87 0x190c3874bc58682) (w 0x3da2321c88f0136 0x2b442488f6d1922 0x176c03788310a0e 0x37ac5fec1c903be))) (q (q (w 0x1c3c31282e103be 0x1274250847c9923 0x2ff479c890c8943 0x124425084cd0c4a) (w 0x141c1cd8bc5008e 0x324402282db008a 0xb6e1a08047178a 0x9542cb859b1b55)) (q (w 0x2d9c38e8de90532 0x243603586a300d2 0x394c00981451a49 0x32461cd8ea297fb) (w 0x181430382db1801 0x73e0bc81cf0036 0xcac41b88671d1d 0x1c1432581df19ee)))) (q (q (q (w 0x35c04d84530c86 0x34c47ac85230a3e 0x6c3028607039e 0x324438541cf82f2) (w 0x6c0e787591b3e 0x219438e41cf82f2 0x12b40f842db827a 0x190416d80cb1e72)) (q (w 0xe94387863f111e 0x32e19d81db1676 0xcec06583a505c1 0x5e40e7801b0c0e) (w 0x124429a856a8197 0x1bc26484cb098a 0x132c799453583be 0x14d2432c1df00de))) (q (q (w 0x8b619d82e1045a 0x8b4432882d1d45 0x32c116c70f17d2 0x73c1d2833b1abe) (w 0x5e400d86050c0e 0x1d645e286428197 0x3d1c32541cf9b3e 0x359229acf7d098a)) (q (w 0x367c3ac8643121a 0x32c00d81790c0a 0x3592321c0cb1c8a 0x1904447863f05b6) (w 0x190c72283a50e1e 0x270a065c1790196 0x1c3a321c9c90aaa 0x34c7b64865911e)))))) (q (q (q (q (q (w 0x4f46f481670b2a 0x21947b281ab00d2 0x32461b8825e921b 0x2ea454e83e11c31) (w 0x33dc43b4cc18256 0x2a2c7b488778cae 0x1b7443088671626 0x1c2c2e18cc10602)) (q (w 0x16542cb859b01a6 0x11c09e8de902ce 0x170e0d5806900d6 0x330634a84f310ed) (w 0x219c5898bbf1516 0x26526d5c65710c2 0x3e626f5c9930a86 0x1b7477c8deb175e))) (q (q (w 0x11c0658dab1bd7 0x383e00d86050c0e 0x170c709cf631ee2 0x2434432870f0c4a) (w 0x5e400d86050c0e 0x24361e38bb48b87 0x170c71ec7590e15 0x3d922e1c1790036)) (q (w 0x3d92727c5c11ba6 0x393e7278e69911a 0x393c3ac8e690e0d 0x1b744308b1319ee) (w 0x18144f2899f0636 0x170c06581790036 0xf1c5528bb49c9f 0x27144d3866308c6)))) (q (q (q (w 0xcdc37a89bf131a 0x7a422e82371d52 0x2c8c6788b1f1642 0x2c4c5df8a8b151e) (w 0x9ec430886710be 0x2a966f5865704ee 0x26fc4c6890d134d 0x1b7442f8a8f0dea)) (q (w 0xc0419b80df121b 0x6ac0b2812d024a 0x147c7b18aa5075e 0x5e404d85c11ba6) (w 0x170c30380470196 0x2a9600d86051c9e 0x1894447888d1c25 0x170c0bc8aa51bd7))) (q (q (w 0x9dc11b4aa59c9e 0x1c1c0bc4e1384f6 0x6c5528e698eb2 0x5e42e18e4f1bd6) (w 0x2a9638781788b87 0x166c662825306d5 0x37ae09e8de90b2e 0x20d441f8bbf1981)) (q (w 0x3592660c87b10fa 0x2a9444786411bd6 0x170c0bc8e3d02f2 0x374c6b24deb8036) (w 0x393e04d85c11c7b 0x393e727888d1ac9 0x1d646b2888d0e0d 0x18142e18deb1c9e))))) (q (q (q (q (w 0x8da2e1c1790036 0x9f413c8deb83fe 0xc0452e864b1daa 0x147c36e8453089e) (w 0x11c7078dab1a06 0x181c06585c31d0a 0x2976312801b0c0a 0x393e2e18aa51cba)) (q (w 0x39be4ec855513bd 0x273274dcdab175d 0x21dc37a85071ba6 0x21844338b131516) (w 0x189c4f1899d175e 0x297404d851f1c1e 0x170c742804702f2 0x181472786070196))) (q (q (w 0x39a42e18e5d0036 0x3a6c62f48778036 0x11c43b86251966 0x181406585c31d0a) (w 0x170c72e801b0c0e 0x2a722e1c5c31c8a 0x165c2cd8ba907b6 0x6bc59f85cf19d6)) (q (w 0xf6e1a380470e8e 0x34c43bc5551411 0x1c3c44781a9025a 0xf6c5198347008e) (w 0x33ae27e8c8094bb 0x184252809b099a 0x3a1452e8e0f874e 0x181c30281790b86)))) (q (q (q (w 0xecc59b4a5d8036 0x2bcc28985710ada 0x34c0ae8a5915e7 0x223c0d4812d0256) (w 0xd1c0238aa50c7e 0x18140bc85c307b6 0x170c707801b0c0e 0x2a9600d860502f2)) (q (w 0x216259bc6f11461 0x3fd43874e0f8aaa 0x393e0bc85c3154a 0x9f45688ce5046d) (w 0x33dc32588310582 0x155442c851f08a6 0xf6c1a38047166e 0x170c52e8aa51c9e))) (q (q (w 0x6c303860502f2 0x3ce45bd812894bb 0xe9c1d484a50ae2 0xd1c023870f072a) (w 0x34c0ae8af28753 0x223c0d4812d0256 0xd1c02383a90c7e 0x39741ed8d7307b6)) (q (w 0x18140bc85c314ba 0x39121d4c01b0c0e 0x39e21d4c3a9154a 0x157450445c38dea) (w 0x2a961268d7c94bb 0x2bce4cc856312a1 0x170a5bdc7590e0d 0x170e28f870f1ba6)))))))) (q (q (q (q (q (q (w 0x170c2528ceb1b89 0x18140bc83a90136 0x1bc44b245c38036 0x158c2ae8a0299cb) (w 0x33942ae885899d7 0x25862aa896099cb 0x256a672c51f19c9 0x33924b0cceb12c2)) (q (w 0x33961d4809b0b86 0x1b72651c4d11945 0x263c6d58ceb864a 0x264c28f800b091a) (w 0x267c4a88af30aba 0x33dc28f8a5c9ae7 0xc7c36e88611626 0x12dc6514a5d92ce))) (q (q (w 0x33c434a8b2103aa 0x2a2c59185db0bb2 0x21844338b13177e 0x2c4ab4ca38cae) (w 0x328c36e8baf063e 0x35cc23f85bb14ba 0x3394312888f029a 0x18140bc80cb0752)) (q (w 0x158c5194a5d8036 0x297400d83a912ce 0x112c29f84669b57 0x17c218880b1026) (w 0x13dc59081d509ea 0x176c2ec8cf10d2a 0x2c4c5df8a8b1646 0x195c43088671946)))) (q (q (q (w 0x23c436b895289eb 0x29746d584f50dba 0x1894447814d1ae6 0x5e406583a919ca) (w 0x13d600d860508fe 0x3e1227bccd91c35 0x204e291851f0f8e 0xac418783c51779)) (q (w 0x1e143e881f908ce 0x205440d8791101a 0xa1426880430862 0x3acc5908b1f039a) (w 0x176c2ec86970d2a 0x164027805500b6 0x2c4c5df8a8b151e 0x2184433885f1946))) (q (q (w 0x1b5c4098c0080ab 0x254c18f89570e8e 0x3a1402a86dd175e 0x32cc31282110b76) (w 0x11fc67284f51e2e 0x5e406583a90c0e 0x148a02ac01b0c0a 0x13dc28f42b199b2)) (q (w 0x13d402a89610a46 0x20aa02ac0cb0752 0x165430b81c905f2 0x15c47b185df1046) (w 0x33421e844f0ada 0x2814291851f19b2 0x218458986250aba 0x266c4b1831f0dba))))) (q (q (q (q (w 0x32c1d48bf1111e 0x15400d8ce50c0a 0x15602a8e5d02f2 0x26c2e08e3d0e1d) (w 0x5e402a801b0c0a 0x16546f48d6485f3 0x27441dd882a89eb 0x33042c086f50e2e)) (q (w 0x1234227856d10da 0x148c28f8cd9019a 0x223c32084f51802 0x5e430282f90c4a) (w 0x293432b80cb0752 0x32e02a8a3f0036 0xbe62ed80210bb1 0xea672f84a51e71))) (q (q (w 0x359427ac88d0e15 0x3c0c6f444f78eb2 0x190427b80611aca 0x5e406585c3111e) (w 0x15472280550036 0x26c2e08e4680ab 0x131479c85268197 0x1c1c1cd80450996)) (q (w 0x1f1c45f44f78e16 0x177e0b6819c8b87 0x1b5c4de8b4f1716 0x1dec3d28543143e) (w 0x3b6c05d82f90c5a 0x27541b8837b1b86 0x22f44a581090196 0x147c50785bb120e)))) (q (q (q (w 0x218458a8b131e9e 0x21a43b7885f151e 0x170435189a5175e 0x1f4652889eb0136) (w 0x204e4ea83711db5 0x1f444b680cb017e 0x283c35189a51e9e 0x27ac04d851f0b82)) (q (w 0x25b42ae8a0e8197 0x223c30381cf1f7a 0x181402a8a550196 0x1bf20e7c1790036) (w 0x2ec02f825f06e2 0x147c50782f90892 0x7545898cf70bb2 0x3d3c5d7876910c2))) (q (q (w 0x223c0a681cf134a 0x159c30780cb0c4a 0x252c0bc86ff0c0a 0x6c52a8907117a) (w 0x3a8a065c05513d6 0x2d4c23341cf9656 0x1e44406878503f2 0x17062688043102a)) (q (w 0x2a3c34b8b9f0552 0x11242218bbf1516 0x34ac433885f039a 0x2ebc3b48b5715f2) (w 0x283c0e789a51e9e 0x252c23f809b0a3e 0x189c4f585bb120e 0x10320e7ca4b0ca6)))))) (q (q (q (q (q (w 0x2ff229ac3410a6a 0x25b419287690392 0x292c313839b0a6a 0x3a8c5078be914a2) (w 0x2d5a29ac9eb14aa 0x34c421e896d064a 0x294452a85350a3e 0x170229aca4b13d6)) (q (w 0x1a5c5cf82a90862 0x12dc5df8a8b151e 0x34ac433885f039a 0x2ebc3b48b5715f2) (w 0x73c29a89a51e9e 0x32c52586270ca6 0x11fc303821113d6 0x241c4a581790c0a))) (q (q (w 0x290c00d8a5114aa 0x287a065c5bb00aa 0x1d1c4b68a950aa2 0x181430380cb07b6) (w 0x15400d8a5502f2 0x73e7f58d388197 0x73a010c0bb0041 0x2ebc4308b1319ee)) (q (w 0x73e4f58d9f134a 0xf6e52a84f71935 0x2d5c21e85551a71 0x73c52583db1e9e) (w 0x294452a81790eb2 0x1540658a390036 0x2a94549886a839f 0x3c1c52a43db849a)))) (q (q (q (w 0xea227bc0cb00aa 0x26c27b85271caa 0x73c06581790036 0x179414286968753) (w 0xa165458bbf0cb6 0x15545078f711fcd 0x29540bc83a9111e 0xea602a80cb1472)) (q (w 0x18141d2833b0459 0x181c06581cf0752 0x283a0bcc1790036 0x32c51c8fe9193e) (w 0xf4c1c8422d80aa 0x132c7c28e750c96 0x8b4291851f087a 0x3fa45078179134a))) (q (q (w 0x32c51c81cf0752 0x6e00d805514aa 0x15b479f836107d9 0x39dc30e84ad00ab) (w 0x1664368872b1b4a 0x172a065c7370cda 0x8d40d341798d52 0x2d0c2f8860b05c2)) (q (w 0x187406583d90746 0x1cac0bc810f1cee 0x19b42cc87371f5a 0x3cc01c40cb8036) (w 0x1c9c3688054834f 0x6c0658ab480ab 0x73e2d7872a8197 0x1b3c799422d87be))))) (q (q (q (w 0x26c28f80ca846b 0xea47de87c88753 0x3bf400d40cb8196 0x15b479f83768753) (w 0x1c6c0878ee31b1e 0x37b4123866d0da2 0x19b465481e300da 0x78e00d83a90762)) (q (w 0x12b402a81cf06ed 0x43c30e8f531dc6 0x19b403686d1175a 0x15600d83a903c6) (w 0x19b46dc827110e9 0x15600d805500d2 0x15b412a85af1d99 0x19b4367861d1ab2))) (q (q (w 0x15400d8f93027a 0x1b3c53f40558196 0x6c3ff80550036 0x12941c98e1880ab) (w 0xf641d4861b1f26 0x3b9a0e7c01b0cda 0x8b467d85031ea6 0x1caa0f1c66d0e72)) (w 0x1b3c30e8da11e96 0x1ce4336822d1f8e 0x1540e7889703c6 0x2ac01b0c16)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14942159955973048942596),(3,1153060607526346949),(4,136905372475561),(5,139103993340097),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,1144050660432199899),(14,136901613830197),(16,210470662604424519480112185350),(18,8892389116999288537254),(19,1144046262788374758),(20,1139513522209980564),(21,11806208974138999431207),(22,106663500726279),(27,106663500726409),(28,106663500767378),(29,76473302905768810835624082),(30,109414427410578),(32,89464679944441726964629529),(33,12396644407632502292552),(34,139101912670389),(36,11275534473),(37,13423018121),(38,13423149193),(42,41210956514425603644410726046349197433),(47,15089778950057228369924),(48,1139541013624791229),(49,70124486750212318741995656),(50,11363464596172608692259),(51,76473450290568017609162921),(55,13691617436),(61,14942214005766452543494),(62,1744917),(63,2555858464789129534723152861593606),(64,195720317820963),(65,106663500832914),(66,106664373272722),(67,113812473921682),(71,14020088505352482988085),(72,206716306726953),(77,129758010237125),(78,140204712665269),(79,140202766680216),(80,117661972889721),(84,1878015339741216787),(85,106663500767381),(87,106663500800151),(94,8892375602350102462600),(97,10182981046451145187346),(101,74962293205224557809197237),(108,918837140468826260),(109,954848893111279762),(110,954862087519248530),(117,10256632915856673923090),(118,10256777031044749778962),(125,968380583385489559),(127,819742003801809042),(128,963877533245440151),(129,963870386017198226),(130,1004420376862851223),(131,963870386419851410),(134,1062978719642771663),(135,1085497268340744399),(136,1035945575865442501),(165,1062978719374196931),(169,11806208975238511067165),(170,96717496956335008839499805),(188,9445818463557252817118),(201,140204713017569),(203,1135043459902242940),(206,10625756950164884652056),(211,968380583385440407),(216,864779649745649816),(217,1008894837821505688),(218,1008911880453079196),(219,1008911880453079192),(220,15033917536),(223,1342130966160039973),(232,11216124833512066236456),(235,10773132750418941878306),(240,94569275629730),(242,98967590576290),(243,98967590600869),(246,123159530381329),(248,9334926305739763105938),(252,10846928735012546469922),(253,10847144907794660253730),(259,1616823056242884630),(262,1035927981531660455),(263,1035927981531652258),(267,5030634340744307041609283630415992),(269,1144037462735388731),(272,40047780598635121040988910812470214816),(273,9335110950025950470297),(275,136355146842232),(277,1053959974776938602),(278,9445881514500852031647),(280,123159531028601),(282,1148554259455312053),(296,1058459173606678686),(303,544968544019193876),(306,1657386792661942317),(309,8892344075503443386521),(322,1914091971288031279),(323,14093884489945752018975),(324,1117024664621080744),(325,1333096278779002897),(339,896282853212880934),(341,195717969240100),(344,117110069223576),(345,11216124826914795126824),(356,864788446912544936),(357,1080961229026328744),(358,594281343638898662748470952072),(359,5152301546758361939615233331830842),(365,586854611093765351191451369629),(366,1053959970750283861),(378,11437553315291882373142),(380,881445952104505549421138804742),(405,846777347407683748),(407,1053948976305422463),(409,7859218298442515480729),(444,96718530190178667869995049),(445,11363577187812761837597),(450,96718677764131257546375213),(452,11363757330148387692569),(453,1121528811856863416),(454,38387342839902749646577705),(456,1067459227311104173),(465,112163139592373),(467,139101912703165),(472,1135012671898730676),(473,14228742341),(479,96717644530287048760139807),(486,1657439569421647980),(487,14093884491595489140783),(488,864791195288543289),(493,5152316418058539410215648904888446),(503,1144019871287689398),(504,140754468716763),(505,1135030265761988729),(517,67707742032730969016090745),(518,1144031961552986197),(537,1878041731241902147),(538,1153060606049755323),(543,959372836052836505),(549,11953868503918762827842),(554,112163609419970),(555,6863004037123065208978),(556,116561924366530),(557,128107333427397),(563,12027664488512367419458),(569,4685968447310448222249),(571,963883583378350274),(572,1035945575462789314),(573,1035945575865450695),(574,1035945575865442498),(577,732884986698327732906499579940),(578,1053965468308594809),(580,8597196170324895932576),(585,8560212598639050645640),(592,8486488679886291034311),(595,986399931912011934),(606,9150512907099087233144),(607,195719311499332),(617,1657386792527847503),(618,12396711969873451384904),(621,14295793685),(623,963885232645791938),(624,1044957722989633672),(632,4888637661641823158758130237096132),(634,1153060608734486715),(636,117269973957713831009583108),(637,9187383865151929393302),(647,900803494196977736),(648,1080978823360118984),(649,1080987069898670284),(652,140754468569269),(653,918833841128644764),(660,544968543952085028),(668,954869236425367636),(683,1117015867118518392),(688,136354475868312),(698,981901275388715101),(703,2515256503451195987853398637674500),(706,1144037465285902431),(712,9445602264932790018197),(737,1153060607526346945),(739,633892704849857214972859474066),(751,10625756950164750401559),(757,77378373754336014912389295),(758,58337349310489194053025928),(760,102266259726501),(761,1148531167496462499),(764,8265105228603512307833),(774,76171182108810498217934975),(788,123159665344712),(792,13577366650333440778285),(793,195721459048525),(794,1711436584052072493),(795,139104395993269),(801,1008922877246775354),(803,138554573168874),(804,1071985916682657962),(815,140754468872427),(816,8634112156673470488634),(817,1612358492499927119),(820,1071986469458370723),(834,112161730027669),(835,11437553330685716389913),(846,846779546028302490),(849,139104060276917),(856,584378731015118026148848926885),(857,8707732500335073534116),(858,77380439803184168775884975),(863,9408897946114548261011),(904,1139543212715417788),(910,8080592741425252499626),(914,5172628534898735639404987251277982),(922,1139543212647997621),(937,3992255382879719201501507852915831866611671143),(938,1080981572541415536),(941,14351864145614343290884),(942,1603350194404630601),(943,14499438098204019703812),(944,1541621601013594069809542570573828),(945,14647012050793696116740),(946,14794631044877875544068),(947,15089787958356128956422),(948,66527701696548),(949,25569361956),(950,33249260383967549006995494),(951,3547457),(952,25703579684),(953,8302003213204337139848),(954,2089303612203088261587729672962052),(955,18776927656597554358921924727409786884),(956,14315015698961427202052),(957,14499483139698522718212),(958,14610163604140780027908),(959,14794640053176776130566),(960,14942204997467551956996),(961,15975263202939601338387),(962,14351918195407746891782),(963,1582216129875072045039775274549252),(964,14610172612439680614406),(965,3514711),(966,3416379),(967,1947346557762028715567063146561542),(968,3186983),(969,3186987),(970,2367765),(973,139653681234011),(974,3186971),(980,3219749),(981,1541591888941272553707278082113540),(983,3219805),(985,3252519),(987,38387564200831634094071849),(988,15347943297296510533668),(989,3449129),(990,19932323896),(991,3547433),(992,3285297),(995,140754468479163),(996,132507057873052),(997,1153054010859135136),(998,3318087),(1002,1013432526403297454),(1003,3449141),(1005,9187564030580252770440),(1006,3547445),(1007,20871847992),(1009,3449143),(1011,3547447),(1012,3383611),(1013,1080969476370210990),(1014,2515273827054778924394453972156422),(1015,8523323606392395554974),(1016,139104932864188),(1017,1013431975708008608),(1018,106663500726289),(1022,206716306726967),(1023,140204713058540),(1024,959372836119945369),(1025,981891382267494490),(1026,3219781),(1027,9445818464106941358256),(1028,139104932954305),(1030,3187015),(1031,3252551),(1032,873800593164091450),(1033,5152192607428449456281044767907860),(1038,3416405),(1040,873790697559441448),(1042,8781708647058667815099),(1043,58337459986447837324140680),(1044,3187039),(1045,1058450378587398298),(1046,869297544769216676),(1047,76473265913203121821540508),(1049,1117024664621342920),(1050,3449189),(1051,3481957),(1053,3023207),(1055,3449191),(1056,5152311464786228860986334154571889),(1059,138552827437142),(1060,128657289723958),(1061,1441187619047669777),(1062,900826588974825544),(1068,128657088569428),(1069,927837192025522216),(1070,1053948976305422442),(1073,3449209),(1074,139103993036956),(1077,1144020968852832382),(1078,1116999371088609400),(1079,8633941017688607113279),(1080,3416445),(1081,1135013769598091388),(1082,1148557009375559868),(1083,1080980466922553441),(1084,1153060608599883932),(1087,873798394140835894),(1088,1062978720179380399),(1089,131954281685163),(1090,11476992165),(1091,981897982089142466),(1092,927847088032825408),(1093,130305551278274),(1094,1139541013624758459),(1095,139104127639708),(1096,1071985916615409820),(1098,130305752391836),(1099,16980517057),(1100,954869784503271508),(1102,139104396091548),(1104,1085498367852232860),(1106,963876983758012502),(1107,76775054691294352141205650),(1108,1071985916682657955),(1109,569483248557709473859642834972),(1110,8892402629444485013660),(1112,5152356033651359663286203113078910),(1113,8892402629445357707420),(1115,140754468823233),(1117,130857655943341),(1120,11437553318590417379366),(1121,1058466322244468931),(1122,13624737989),(1124,1387144423317872681),(1126,12080996517),(1128,8670956120073295003800),(1130,4340963073255496175081492915060872),(1132,9298240007917838893258),(1134,139654889685118),(1136,1117015867252965428),(1138,136354475983000),(1140,76171182144862936817508547),(1142,8265105222005637136505),(1144,123159664853113),(1146,1071986469458288813),(1148,119859250700378),(1150,14631256189),(1152,8043600154838470156311),(1154,1004420376862843026),(1156,7859249836836194402440),(1158,475425196851623666408200011798),(1160,959366237774971033),(1162,810737553594581141),(1164,93696436957034982704324649),(1166,11363487116369903132708),(1168,11363757335096324431908),(1170,113261375971486),(1172,113262516822174),(1174,1035941175671111782),(1176,981897980142665818),(1178,1044948926493917320),(1179,66527701671977),(1180,100065961246871),(1182,102266125508775),(1184,869295345141883030),(1186,17047716026),(1188,8892389109851255054537),(1190,131405465313438),(1191,756688308402659385),(1193,819738703185780789),(1196,999917327796682898),(1198,1053965471529771114),(1200,123159530635385),(1270,788225053955530915),(1273,72846562295390820097409222),(1324,136354475983060),(1325,123159665344633),(1327,864791196093849657),(1328,963880283634868278),(1329,123159665246329),(1330,6715371514092491055158),(1331,616558220159672806966648078482),(1332,963886880973103225),(1333,117111143178393),(1334,6752269527285920612488),(1335,75264524673640661775818925),(1336,15033172059),(1337,14462598659850004201478),(1338,188573156950054),(1339,2089281327771555914135819929124868),(1340,986402131136774339),(1341,11437445230550160171049),(1342,1148524020402397338),(1344,140203504918735),(1345,72845197051658138817970329),(1346,1144037459111125017),(1347,1058448727910678691),(1348,111063829340231),(1349,3481959),(1350,9445872500154368991384),(1351,3383607),(1352,1697891148137685030),(1355,1724175665335251888982071854546948),(1356,9371810782839703068731),(1357,129758144454863),(1358,113261375897751),(1359,1121524415421202592),(1360,64080005230593712703373458),(1361,11437373172956122243097),(1362,8670956106328527184019),(1363,122608164495519),(1364,8855491124149307170868),(1365,215420307399721715249061240852),(1366,8707921669113622519971),(1367,1148547110146531482),(1368,586854610503392973041473765539),(1369,1085496718316355754),(1370,140204377374932),(1371,17114595540),(1372,25300926532),(1373,869298094726176922),(1374,122060489056403),(1375,139104395993276),(1376,986391685037809818),(1377,3088741),(1378,23892369444),(1379,1071985917487964323),(1380,130306826412186),(1381,3136275288292529184809),(1382,140754468577483),(1383,1153060607727722701),(1384,3383655),(1385,70125113957525223174865049),(1386,195724143730801),(1387,9408852905719489896608),(1388,8560244123836442230920),(1389,3088681),(1390,25300598820),(1391,36574175502958527894716457),(1392,3088743),(1393,3383679),(1394,3137913),(1395,2924853),(1396,138554371817629),(1397,927837191354384408),(1398,544966344794472468),(1399,633898146196650613419950809241),(1400,14295867587),(1401,1008905282779029556),(1402,3481897),(1403,1914090321684652073),(1404,544996034964029478),(1405,1139515171880214682),(1406,77380144655278989221634208),(1407,195721459277860),(1408,9371950397727291392174),(1409,28253823032),(1410,3088705),(1411,544992184458739750),(1412,486421748796268585),(1413,574473699359205628662618013832),(1414,139650460000314),(1415,14295867593),(1416,14698537114),(1417,3416421),(1418,3416373),(1419,1445688469493293076),(1420,1135020367473262716),(1421,138553095848043),(1422,2924841),(1423,1612358493171146790),(1424,1612358493171146822),(1426,14093884491595690663998),(1427,138553095847995),(1428,986392784549527699),(1429,139104060137653),(1430,855787295844196525),(1431,1612349146651091017),(1432,495455339551440964),(1433,314474552120465857517694918681),(1434,70124486727690471777525896),(1435,128657893875808),(1436,28455149624),(1437,1139516820946329748),(1438,7416419872882147139734),(1439,8301904120816382165128),(1440,8043739782374401204373),(1442,486424497843773481),(1443,1603343596932210761),(1444,9298023808193998979221),(1445,11363739320698083385380),(1446,126456320467046),(1447,11806208973589176557600),(1448,131956429430987),(1450,11806208971939237896224),(1451,544997684500004920),(1452,195720318197837),(1453,1612345296145539113),(1454,16980082797),(1455,14295851208),(1456,139104396083425),(1457,11437274092115052650518),(1458,93694961046369001632358425),(1459,9335110967619680190651),(1460,927846539149631651),(1461,1080987070771192017),(1462,23891640325),(1463,196828622020711),(1464,13577312605488510672937),(1465,131956026089584),(1466,1387139475112796180),(1467,71938096822548198619160739),(1468,195726290624553),(1469,76776124715054914449703104),(1470,1612349146650828835),(1471,1085491218744877216),(1472,554661822732132098179815587961),(1473,927841590474686518),(1474,38387453520383135225143337),(1475,1612349146650828841),(1476,837768498012176421),(1477,11437274092114985525270),(1478,23892697156),(1479,4058770141606545367113),(1480,139650057347124),(1481,586854611093760847591421329563),(1482,195720317935657),(1483,74961259993875254596665493),(1484,959370086870974611),(1485,9408924974858399916207),(1486,67103463590368790980288686),(1488,1058450378587496602),(1489,1004412131129745566),(1490,139654889635892),(1491,76775645045663053291151562),(1492,64684320570944889677881480),(1493,11437445227251558064150),(1495,206716306726965),(1496,1711436585461579836),(1497,881489479153191480934312165444),(1498,11437526295343385714710),(1499,4169459615445604016169),(1500,13577312604387119996969),(1501,23892369573),(1503,3481969),(1504,959370087072440473),(1505,139104932995307),(1506,8301940156211544694937),(1507,1657393389933281360),(1508,70126220762172394527023240),(1509,1387144423116546093),(1510,5192893616666457123424463413010607),(1511,1153054010859307209),(1512,1153045214564819145),(1513,128656686538949),(1514,4058770141606545268804),(1515,486421748863377449),(1516,17113743446),(1517,9408956492909703970936),(1518,77380661380308926557708457),(1519,128657491050555),(1520,11437274092115052650534),(1521,11437445232199628939305),(1522,923343489412317364),(1523,1153060607526346938),(1524,131957302050973),(1525,7416419872882147139732),(1526,139654889898068),(1527,1396176911138742319),(1529,1071986469458632909),(1530,7121298999197035692195),(1531,119860995547220),(1532,11437373172956055117849),(1533,129207516225743),(1535,138554170310740),(1536,136353804877976),(1537,557140121141952939102823506070),(1538,8301940162808614428822),(1539,1062978717293699247),(1540,633893007081312119729128022171),(1541,8560226109437932544153),(1542,119860995530836),(1543,1058450378654703779),(1544,128657088274516),(1545,1044945623596015687),(1546,17047175293),(1547,116560313409685),(1548,1053965466228047957),(1549,1062978720179642575),(1550,1153058407294894249),(1551,9150548947441380761753),(1552,1071986469458632911),(1553,1067481766225600674),(1554,1153060609002922172),(1555,5152326320066331323638861588832314),(1556,9298082356639026282652),(1557,1153060608734486709),(1558,96717644530288698228908057),(1559,7637875394953573073032),(1560,71335294313361752313847966),(1561,140754468872379),(1562,1121502422638174372),(1563,1139547610761666747),(1564,1153058407294771353),(1565,981873240057274514),(1566,76775645059171102991573206),(1567,108208232837426736717086790),(1568,138554573144173),(1569,869298094457921700),(1570,9298023808193998921884),(1571,1144042956669296749),(1572,864791192536604731),(1573,15705260157),(1574,1035950524204638402),(1575,122609439637699),(1576,16913350842),(1577,77380661348776582005170366),(1578,139650191564854),(1579,136901614280841),(1580,131403384914083),(1581,819747501359702073),(1582,959372835851509917),(1583,128655746392128),(1584,138554170327126),(1585,2292152470062705267505270049783812),(1586,873787398823288983),(1587,8781713157803979694253),(1588,14631256191),(1589,819754099503210553),(1590,1693453527530406009),(1591,864790095776915513),(1592,1153060606586699971),(1593,1067465274222354596),(1594,139652607492155),(1595,17047437371),(1596,9445877019141320032320),(1597,11437553315291949621270),(1598,1153058409375342745),(1599,96718234826099056934559785),(1600,76775645045663053291045066),(1601,911196413097301902847384584298),(1602,13577312605486631624745),(1603,1878118146360385572),(1604,1116998264529788969),(1605,1878118146360385577),(1606,1693459025088544889),(1607,1607815856853909524),(1608,4464404832252842123284),(1609,112162871140533),(1610,128657827389637),(1611,1603340845535633449),(1612,139104060137645),(1613,1144030862041358433),(1614,1657386792662081613),(1615,129758010237141),(1616,918837140670292132),(1618,11363577191111296720925),(1619,1062978718233223331),(1620,1071986469458256035),(1621,8855491103255029473344),(1622,8855473088856519991360),(1623,9371810782839703584831),(1624,139654687866966),(1625,128654941085748),(1626,139654889177147),(1627,17181941821),(1628,8855473082259450224692),(1629,14124629654013445671652665942165471236),(1630,139650056806452),(1631,123157785583712),(1633,16710549511),(1634,1117005968963780728),(1635,7600842277073078861864),(1636,1144050659828088958),(1637,927840490963058740),(1638,9408852909567780593817),(1639,16912474129),(1640,7859159740101682217107),(1641,1387190602604912681),(1642,1697917539570991142),(1643,9482765964655509110838),(1644,98966449619093),(1645,10920724722354997215240),(1646,14698496159),(1647,2256065416017525220485614090073118354050607751473861279748),(1648,1053954476615459010),(1649,1053947873505157184),(1651,12281626641),(1652,918840439205175444),(1653,206716306726937),(1654,113945870671121725149085725),(1655,1333096279584350225),(1656,202317723713553),(1657,8744621485983115149468),(1658,1153045214564720793),(1660,954870333856481429),(1662,1744965),(1663,1117010368755073145),(1664,1139515171880214698),(1665,14295441555),(1666,1693492015000420408),(1667,8560194582591139291289),(1668,11363464596172608577555),(1669,1121513417821560985),(1670,88255385108873683681992741),(1671,869297544567750809),(1672,1008919577906888800),(1673,15033426016),(1674,15033409632),(1675,1148521271623344298),(1676,14295736477),(1677,9445746390017544257688),(1678,77380144857966264442167465),(1679,981897980142665855),(1680,13171484235866900537385),(1681,23892500588),(1682,8744810636617775857818),(1683,1013431975908991131),(1684,24764162104),(1686,195720317935661),(1687,70126184003807081819349128),(1688,14295670937),(1689,8855310942778535420013),(1690,104466155413658),(1691,76169411041232688092774554),(1693,120410080764051),(1694,18740564065547416613601300),(1695,1067456478330593434),(1696,1139543212849717450),(1697,67706930276891641863372936),(1698,102266661724212),(1699,3984802995485806985236),(1700,89464679908407982143356964),(1701,628946083992472085405134463034),(1702,5030592243528346397237098403053714),(1703,544994932298260521),(1704,77379554359468630516039833),(1705,11363757335096391540756),(1706,11437553318590484504614),(1707,981891382267494525),(1708,1085497268340482223),(1709,139104932602043),(1710,128654940790836),(1711,139103321989308),(1712,911217564834510601242796285999),(1713,14093884491595019575358),(1714,136351925133432),(1715,1139516821349032106),(1716,544996034964021289),(1717,11806208975238511042597),(1718,122060489056415),(1719,8633923006041897058458),(1720,9372022455321329320094),(1722,9408848390571903041657),(1723,6715425557287482589209),(1724,96725429056287803458363437),(1725,195721459228708),(1726,986391685037899923),(1727,4169459615448154292292),(1728,579413671530262612657850040474),(1729,96723400684556881358159920),(1730,792358093870198121375482757176),(1731,140204712927420),(1732,139104395993275),(1733,68010305569566946797797503),(1734,139100771754093),(1735,129207516225731),(1736,633901773564603450791548403901),(1737,14698406047),(1738,139650057068596),(1739,139653681676340),(1740,8670983144969795371167),(1741,7637866384454172639403),(1742,139104932946113),(1743,140754468823221),(1745,3456780219553411529659257967432839583640895492),(1747,927843789497942074),(1748,5172598827662191161713734290989203),(1750,139654890127472),(1751,16913219711),(1752,17047716058),(1753,927843789497942141),(1754,1144052856837652626),(1755,14093884489946221781047),(1756,1139541563380416668),(1757,102264782970904),(1758,1067456477927940244),(1759,103915929772194),(1760,9335137999664885350570),(1761,1603450795893104685),(1763,1013432526403125411),(1764,9297969753449839927404),(1765,614082641869839596455638401188),(1766,140204713058491),(1767,128657222492246),(1768,7896134315033767428217),(1769,139101912670395),(1770,112163139592379),(1771,11806641322452408827960),(1772,13872915412714007478337),(1773,557135889237524022544242639009),(1774,139104396075233),(1775,140754468872373),(1776,1121499673456353443),(1777,14631256171),(1778,864791194214801465),(1779,1139539911093215405),(1780,1058467972921122988),(1781,55617340003330373889319048),(1783,918840439003775129),(1784,999919526887252140),(1785,56826302738952798155849876),(1786,999917328669417622),(1787,1080961229026295973),(1788,72543851211623300177567893),(1789,963883581633183830),(1790,864795043109781656),(1791,633898146676441610717519790248),(1792,131406606360739),(1793,1144027566728003710),(1794,1144045711958466686),(1795,77380107905914827313840288),(1796,96718677547956825762471968),(1797,5030626912499608419520319648317560),(1798,7010591510957521100953),(1799,1053958869561057377),(1800,7010591510958125162646),(1801,6973698017312745242760),(1802,140204713058485),(1803,6936804533563641110676),(1804,8670956115124821655739),(1805,128657558904986),(1806,72846303896839356083912840),(1807,1153045213423902880),(1808,9371959421970586910846),(1809,9371950412572107194489),(1810,24093073464),(1811,1612349146651041871),(1812,117659959255191),(1813,9371810785588482990238),(1814,102815747006615),(1815,72846562340426815028764842),(1816,8892402629446632571036),(1817,1135020367473262719),(1818,1144052857643057310),(1819,421967250374600801396880600072947041959940),(1820,986391134141128853),(1821,8670956115124821647541),(1823,138555109081195),(1824,138555110015096),(1825,968384984049549507),(1827,139104060276923),(1828,123159665344664),(1829,136355146342520),(1830,139653681938516),(1832,139654890078332),(1833,64080005230591513344573586),(1834,76776124715054914449703099),(1835,139654620708971),(1836,139654621642872),(1837,17047568509),(1838,128658296528998),(1839,139104060276929),(1840,1144037465017450622),(1841,623991299749885082857206480954),(1842,77077507286426321207722147),(1843,1121499673456353444),(1845,66525017341988),(1846,13909898972857128427588),(1847,1008922877649428544),(1848,136354475983048),(1849,102265185853589),(1851,129758144225455),(1853,139654889685119),(1854,8707921651519423094949),(1855,13872915419314231648342),(1856,17047716074),(1857,4868357730335843371835618782863444),(1858,131957099847792),(1859,628946084140091075087777603652),(1860,5152326321881675633140641572356259),(1861,628948502213280389916307472452),(1862,860290344910356643),(1863,1693459025222631545),(1864,41210124826677110246101892497390469272),(1865,1135024767264325753),(1866,846776247090618516),(1867,4612172442925030350889),(1868,1053958874460004458),(1870,1135024768069632121),(1871,1135030265627771001),(1872,628943057840675982739585441860),(1873,17047568570),(1874,128655343738938),(1875,15704998015),(1877,4827755765672994872631162500858019),(1878,9187491972985677930685),(1879,117661166936149),(1880,9150449851756030926901),(1881,24025817095),(1882,72543150109230114912059504),(1883,9371765743541136859193),(1884,138555109621880),(1885,117110471901339),(1886,8634076146023091626146),(1887,963886881912848468),(1888,1144031966519083093),(1889,918840439003709588),(1890,117660227444822),(1891,1144031967324995710),(1892,139654621249656),(1893,7822293274650800496727),(1895,1144031966519083129),(1896,13873095594086592053374),(1897,986391134409572499),(1898,1144042961233002642),(1899,8670956115125022998715),(1900,139654890193016),(1902,986400480124199067),(1903,136351925117048),(1904,999919528095203486),(1905,623996741687014832859635843196),(1906,139654889685050),(1907,1135020368278700190),(1908,77078319217912080940515486),(1909,9298122893429356421191),(1910,623987975572856566946932818075),(1911,824258248953856148),(1912,64080005239605309669081234),(1913,139652204494907),(1914,9371954898027645567102),(1915,544992183921860649),(1917,5152326321881675633140641840980141),(1919,66527701794872),(1920,41875712484232013946346454274229633082),(1923,1144037464882528377),(1924,74961592156877316515283064),(1925,1062978718233223341),(1926,136354945827028),(1927,6863008542919232012345),(1928,71939388288306286689861830),(1929,1121502422705283220),(1930,117111143178397),(1931,1080992568865448047),(1932,1157565308141912250),(1933,1053964373293834426),(1934,986394981894971547),(1935,7822239241349198676025),(1936,7379517383580169338937),(1937,129207717552335),(1938,1135006073419169829),(1939,14295507101),(1940,122060489162949),(1941,122608030015637),(1942,8634080649623792820410),(1943,1148554259388391624),(1944,999919527021469868),(1945,1117015867253096629),(1947,628946084324729675706699268298),(1948,120410080755861),(1949,136355146301499),(1950,4464607518425329623081),(1951,589330793994154389098380648603),(1952,8781713157804248031390),(1953,66525017317417),(1954,128655075303478),(1955,846777897163530409),(1956,7084387493899240202298),(1958,1035945570160394325),(1959,9371810779537410564153),(1960,229255422705700),(1961,1148547663123570861),(1962,9372026984762097385631),(1963,779216205366214819),(1965,589330793994095836804391616658),(1966,16912957567),(1967,762643606464396684379516534804),(1968,55617081735402543207702664),(1969,126456320483430),(1970,131953878622320),(1971,1080990366889402479),(1973,140204713017567),(1974,1080981572541161584),(1975,129758144315567),(1976,14295474329),(1977,873798943896707223),(1978,7084387463658375430199),(1980,918840439003750564),(1981,633898146491870578942523408544),(1982,123709756727498),(1983,963886880973070394),(1984,75263454537274165730443410),(1985,113811936993429),(1986,1053962722549907605),(1987,1121524412467937428),(1988,13208440776058034765862),(1989,4685981958109330333737),(1990,623994323835375601401323315324),(1991,120410819084474),(1992,1013430327111630998),(1994,123709756268698),(1995,1013430326239125663),(1996,963886881375723584),(1997,116560715833428),(1998,117111143178387),(1999,954873084648562746),(2000,968384434159239314),(2001,74962034712087604405026876),(2002,229259248238660),(2003,105563922063512),(2004,96716463925153882997784605),(2006,8892389117548641870029),(2007,1058458075168858268),(2009,105565397893184),(2011,123153826127957),(2012,1071985918628880557),(2013,118211727753270),(2014,14295670941),(2015,6862999535719977680954),(2016,77379554359467530467483801),(2017,71335294173751263377039523),(2019,8892393622247377756318),(2020,6247710084803767866956607194988583),(2021,842274297536159913),(2022,2509049960989318357028),(2023,8670956115125022974135),(2024,138551887913032),(2027,1013430327111753928),(2028,954852741670437013),(2029,671102868958674997),(2030,77378779596215884910551200),(2031,122060489269448),(2032,1153060609002791125),(2034,1058449279075852442),(2035,1143997876692525153),(2036,1144050653250461781),(2037,1144037459111125077),(2038,1139543212513779893),(2039,1144024264971591765),(2041,8892389109850718036131)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2176902 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x73e00d86cf0141 0x269a02ac0550c02 0x12b40a541e38dde 0x15b473985268297) (w 0x15664f805486ef 0xea62b681371dc1 0x3efc37786d11dc5 0xea42cc8e710c02)) (q (w 0x1b3c31c86250196 0xea602a87c90036 0xea61d48ab50035 0x6c1d4859902f1) (w 0x2120bcc0550d4e 0x331a1d4c3e71152 0x39c418d86011a9e 0x12b41d488891996))) (q (q (w 0x2a042b885af0d7e 0x18f431280cb1bd2 0x4f400d866d0d9e 0x32e02a87c902f2) (w 0x5e406585991bd1 0x32e02a863d0036 0x8b439583dd1dd1 0xfb61a3842a82f3)) (q (w 0x2964215c5910a45 0x5e42d68ee707ba 0x5e600d822d0d9e 0x8b62cc81ad0ba1) (w 0x8b40bc83d91dad 0x18e43e4863b0196 0x15435386ab0d52 0x8d202ac01b0cda)))) (q (q (q (w 0x32e353809b0e6e 0x5e602a8f190035 0x2ad2116c05518a1 0x6c0bc822d1fc2) (w 0x13de2cc83f0846b 0x6c0bc822d046a 0x8b6367801a82f3 0x39c211ac6eb1d25)) (q (w 0x1bac0cb4535845a 0x8d439b895c832f 0x6c39780550d9e 0x278c1c18fa2846b) (w 0x24da2c8ca49133a 0x26ec4c38b870c22 0x2a2c3758a411346 0x16442e0cc8d10ce))) (q (q (w 0x8d430085918da2 0x32c00d80550e5e 0x16647ef40cb8036 0x164211ac01b0a6a) (w 0x6c0658fe100aa 0x73c11ac2350c02 0x14d66e6801a839f 0x14d411586d10b81)) (q (w 0x5e402a81cf0c02 0x73e11a801b0d9e 0x8d65188549142d 0x14d600d86cf00aa) (w 0x73c3678d3111e1 0x77c11045918036 0x1cac649806f06c2 0x174435486a10982))))) (q (q (q (q (w 0x50c09e860b0362 0x15b45e78d310ad6 0x5e400d85910b32 0x8aa065c1cf0196) (w 0x6c06586cf00aa 0x32c36781968443 0x6c0bc81cf1fda 0x15344fa40cb8442)) (q (w 0x14d42cc8bcf02f3 0x1ce43678055142e 0xfca0e7c01b0196 0x1ce47f086cf0dd6) (w 0x73e065801b039e 0x73c2cc8bcf1fbd 0x73e00d80cb0e72 0x15444b81970455))) (q (q (w 0x73c00d80cb0d9e 0x32e3e4810e80ab 0x392a087c37d1611 0x3ae20cbc72b0cda) (w 0x18e43ff41cf80aa 0x1540e7801b044e 0x8862558824839f 0xfa46628a811c95)) (q (w 0x6c0e78a5307ce 0x382c725436180aa 0x2af40cb86a70d3e 0x6c0e78a5306c2) (w 0x1afc10b419780aa 0x85e5ed867907ce 0x35643e4813d155d 0x73c0cb8bdb1c82)))) (q (q (q (w 0x73c6e680550036 0x2af404140558036 0x19e41ee872a832f 0x28342a28a1c839f) (w 0x14d65a68a4086c3 0x32fc37785491389 0xb0421145918d9e 0xfcc2c8801a8b83)) (q (w 0x12222c8c01b0d9e 0x16442b68ee102f6 0x33a2244c0550c0a 0x3c69945918676) (w 0x624095460b801a 0x9c41da461182fe 0x1b3c53443b59122 0x222234fc01b0912))) (q (q (w 0x3a72350cb830ffa 0x1a7c00d84890d9e 0x1a7e25588d88913 0x15aa353c1ab0b99) (w 0x1a0461046a99b32 0x6763d2819c8d57 0x1a2604580890d11 0x4dc252888f1e7d)) (q (w 0x15b47708d8f0ad6 0xcae0ef832a8d7f 0x6c24486bf1569 0x12ee25d84be8dfb) (w 0x22da25fcbf30d45 0x1c646cf47a58e66 0x122438c83f08fa3 0xfc237ec01b0dfa)))))) (q (q (q (q (q (w 0x6c37e87ff8e62 0x57c03746fd8912 0x3c6c28f8ab49047 0x26d237ec6fd0036) (w 0x260a412c9e3061e 0x22fe4f289b717c6 0x6c24487ff0df9 0x2ad237eceb90913)) (q (w 0x1bf400d86bf0ffe 0x39c05d8d3c8d7f 0x86060802091e3 0x12244e886bf1e75) (w 0x179456887f68d7f 0x1fde15481f70802 0x175c3be84330ec5 0x20f458a891d06f6))) (q (q (w 0x23c43fb87750bc6 0x3ac41de851f1416 0x21b40dd86d11372 0x15b42b581410936) (w 0x250c47f88b51b1e 0x1a0466281690ca2 0x26c316862f0d06 0x279c4d083710c4a)) (q (w 0x29341168a1b13a2 0x1afc00d8a3f00aa 0x3c742b644338912 0x1f44219449b9b1e) (w 0x10ce37e86bf0036 0x1d8c58a837b0ef9 0x178c2218449107a 0x282c47887751662)))) (q (q (q (w 0x96c28f83bd0fee 0x1bc04d89b91d62 0x129430981bb0da2 0x15b42b5849b026e) (w 0x19444a188ff116a 0x1a0c3408cc502d2 0x286c4f389a106e2 0x1544e88a4d045a)) (q (w 0x122435f801b147e 0x1afc00d87d10866 0x6ee24482270dfa 0x6ec00d87a50df9) (w 0x26820ddc489044e 0x1b1473d4227860a 0x6247bd422d8376 0x6bc09585d31752))) (q (q (w 0x17f42ff804d0696 0x321c41e44338e92 0x3541a288d48913 0x1b1411688dc8d7f) (w 0x3d8c521422d8376 0x2dc441d8b868dfb 0x1f46252856a8efb 0x27f23fbc6c90375)) (q (w 0x3ad241dca0f088e 0x1b2c0dd486d801e 0x3c5c3298a4a91ab 0x287c2a2896c91bb) (w 0x43a48eca0f11e3 0xd844b5410f8c56 0x258e0458f5486c3 0x260e527865714ad))))) (q (q (q (q (w 0x287252ec29d041d 0x294253fc9fb0a82 0x1b144a24a939eca 0x2ad639e8dde952b) (w 0x32b462485871709 0x27ac4ed89a912ea 0x2c8e37a89bc9613 0x1f945458b1f1cc1)) (q (w 0x2c8e59181f317c6 0x2c2459186f51311 0x26cc7c589de9613 0x2c24591ca3912fa) (w 0x269c7c589be9613 0x2c2658489d512e6 0x367439f8a930d96 0x8b455a87f71b3e))) (q (q (w 0x189c5b84b438376 0x2d0e5a18ea2969b 0x1c1c02284c50ad5 0x1bf25a9c73f0e16) (w 0x1fdc3144b439686 0x6ec5a98b430c06 0x364438347f7845a 0x182439e8629157e)) (q (w 0x2a4a304c22d0376 0x2a4e0dd86090bfa 0x27225a1c73f07e1 0x272a5a9c9c50a7e) (w 0x22dc7514b858436 0x36745844b9f8e82 0x17f45498b851d46 0x1fdc11681bb0c12)))) (q (q (q (w 0x180c314460991aa 0x6ec36481bb0c12 0x1c2c56783a68c13 0xebc0b185ce91ab) (w 0x1c2c383827f11aa 0x8b43fb86090e7e 0x6ee0dd86c50376 0x3e12304c6271339)) (q (w 0x147c0ae809b111e 0x8b40dd85230ada 0x8b659b8a388377 0x36e056815d01b5) (w 0x57651b86e91471 0x11f23fbc749179d 0xecc247843909ca 0x2a4e1868b6491ab))) (q (q (w 0x11c27d85c90931 0x15ac2b683b31c52 0x2c263a68c7c959f 0x17c67b785f10c41) (w 0x1b9a59bc34d0dcd 0xc1c5554b65868a 0x2d4c4e140bf817e 0x2f0c3628ea29557)) (q (w 0x3a0c5074b53952a 0x287c29f8a38970b 0x2ef62728496975b 0x23525e1c4c50c95) (w 0x6ec46ac56b16a2 0x2d0c364862916a6 0x7dc2f24a95952a 0xf2433287169687))))))) (q (q (q (q (q (q (w 0x2d4e54a8a588ccb 0x17925f1c65914e5 0x101a5f8c65b0056 0x2b4a5f9c095012e) (w 0x10dc4434ad3868e 0x221e0bd8c3a886f 0x366a394c7291c09 0x167c7104bfd811a)) (q (w 0x30ee36d8cfe9843 0x3ac2194c3291675 0x16643ff4c4985a2 0x73e39c81ce98fb) (w 0x237254cc3571531 0xb042f648dd8bc2 0xea634183a88bdb 0x182a35ac3d50d69))) (q (q (w 0x954558460b8022 0x32363a58bce9563 0x147a5c9c6171725 0xf542f54ca39e5a) (w 0xe3618b838c8bd7 0x376a219c4331611 0x1aac6d44cad8b8a 0xb6e16d806e8d57)) (q (w 0x337a5d9c0111765 0x39c71b4b6d96da 0x237265fc2ef01d2 0x1cfc54648dd8d1e) (w 0x2b7e1918ade951b 0x353a0a0c1410d55 0x18bc69646ab862e 0x331e54a8eb89983)))) (q (q (q (w 0x295266fc1a50b9d 0x331c54a8d6518fa 0x17fc35d4b5396a6 0x33962648512998f) (w 0x2262674c6c51de5 0x36142ec4cf7801e 0x213267dcb130ede 0x21360068011001e)) (q (w 0x2eb267fc6cb135d 0x60427d4d2b8dea 0x180c27085b70316 0x1b146954d2d808e) (w 0x33da555caab19d2 0x32d2674c00d0022 0xd2c1c54cb58dde 0x3d746ce8ea499ef))) (q (q (w 0xaf46634d2b93aa 0x34ce3158a50998f 0x34ba69cc01d0dcd 0x14340048d3d8092) (w 0x32d62cc8cb49a9f 0x3a8a6b2cb531556 0x1cfc3838d738c72 0x1b9c365834e9b23)) (q (w 0x26243018d38869f 0x189437a89eb168a 0x58c6c88e070e7e 0x9fc1688be5075e) (w 0x364639f87070e16 0x15c423e80150b8d 0x10543738603195a 0x10562cb85d51d5a))))) (q (q (q (q (w 0x165c6b28b9f1b21 0x171e5a98aab0b32 0x330433182871975 0x20d441f8ae30bb2) (w 0x195c34a885710a6 0x1f2c2ea89cf09e6 0x275448d889311ae 0x2702429c6250e7e)) (q (w 0x5340b188530a82 0x1c1c385827f075e 0xb444df8f5d0e7e 0x214e14189d51386) (w 0x132c26484151381 0x9fc1d38b8f1786 0x225c6af86610c4a 0x1d347ae8d9d1012))) (q (q (w 0x270c4ea8da710a6 0x165c2cd85c7138a 0x1bf45a98aab0b32 0x10565a98aab0b32) (w 0x30722e3c13b02cd 0xcdc70843498692 0x202637a88b08cc3 0x2962429c847143d)) (q (w 0xa4410749c19556 0x32f2148c241047a 0x2a52555ca950b32 0x367c7514b53996a) (w 0x16645a98b8f8e7e 0x34ba555caab152a 0x1d2428686e718ae 0x16645c78ee496a7)))) (q (q (q (w 0x2a56555898d152a 0x109a555c6e91375 0x26f25c7c42d0526 0x1ba47304b9f8d96) (w 0x14fc5064c1d8d8a 0x307660e8a1d146e 0x270460e873d1865 0xea42568622983b)) (q (w 0x2e721d4c68304a6 0x16bc0cb8b9d895a 0x65e0a1882b0112 0xea61d48145155d) (w 0x1a5a557c3e9032d 0x1b2c4d64cb58552 0x32fa6b2cdb71977 0x32ec6c8c3c70606))) (q (q (w 0x20fc590866308c6 0x226c6b2887b0fc6 0x195c2c389d9124e 0x34845ca4cbb9412) (w 0x280c65d8a0e9a43 0x307436289ff140a 0x235669688d49977 0x27040dc853f1975)) (q (w 0x35963788a169a5b 0x27bc30188d51c91 0x25e42398cfe91ab 0x1b1450f865711aa) (w 0x30746968a19142a 0x32ec6968a130aa6 0x276c29f89de91ab 0x266246accbb11aa)))))) (q (q (q (q (q (w 0x23544ca89930a7e 0x277e23185e291ab 0x284e1e182a90809 0x21aa12ccd3504b1) (w 0x4f46b74c1d9a76 0xb6a65dcc9300de 0xb6e0ef8b2b0c7e 0x78413e8efb1bcd)) (q (w 0x1b8417042db85b6 0xe6c6cf82db19ff 0x34b62568ba685b7 0x33746cdcc4f0b6d) (w 0x34b432784cb1b1e 0x2b243274d2d895a 0x2a9c2528c929b43 0x37a408685b71902))) (q (q (w 0x34b46da81451b42 0xd926d2c9c103be 0x221413e827b1df6 0x36964e08da503c2) (w 0x36842b9810d1901 0x12946968db5028a 0xfd2086cc93072e 0xdac1b382531b26)) (q (w 0xb84173834501b6 0x1b2c16d8da5021a 0x1ac2086c9c111aa 0x4f44478f811df6) (w 0xe6c6808de106d6 0x295a696c2550026 0x15dc5074da59f1a 0x36943b586e90e06)))) (q (q (q (w 0x50c6b88c0f06de 0x13145638c3d0ade 0x1b2c358871d0c4a 0x9540e481db03ba) (w 0x23540868d2d02ba 0x30f46f4456f9382 0x399c1cb83991122 0xa7c32443979382)) (q (w 0xe5c365820d053a 0x43412a856f038e 0x65a086c9c111aa 0x65e1d4800f0be6) (w 0x38ea086c6c50219 0x441fa80cb00d6 0x235408689c119ba 0x94c7174397895a))) (q (q (w 0xe5c6da456f8ce2 0x4342b786cb156a 0x2c21cbc9c111aa 0x3b4c72480c701de) (w 0x4342b78397028a 0x324a1cbc9c111aa 0x3c0a1836b1fe6 0x9542b78e2f0cde)) (q (w 0x15dc36283968aef 0x4364e088d5021a 0x50c2b58d9b114d 0x35bc59584cb098a) (w 0xe6c73381df1976 0x3c5c38b43979382 0x28bc5918a328aef 0x1b2c5c2853f0d63))))) (q (q (q (q (w 0xe5e46a810d072e 0x34941378cff0e11 0xe5c0a28d7d1ade 0x270446a839b021a) (w 0x1c0e2c38576872f 0xe5e08683971d01 0x34041dd87710e05 0x2fa47c081c90386)) (q (w 0x4340098b2b0c4a 0xe6c6f086cb0d62 0x70e1cb88d51382 0x26f44c488dd0ef9) (w 0x189452189eb14a2 0x37843658b2b0386 0x4344e088d50736 0x1b140868e81072e))) (q (q (w 0x2ad40868e808387 0x43636288d50386 0x2ad416d8ab51a59 0x287c46a89c1108e) (w 0x43450f8d65021a 0x12ac2b8410d8d8a 0x2fb429f815c8387 0xb6e362810d1b3a)) (q (w 0x8b416d853f1c99 0x3592116c6c505b6 0x287c08688471b3a 0x1c1a086c6c5045a) (w 0x9fc1dc422d89ea 0xa5614a823e85b7 0x21ba086c6c90219 0xbba1cbc5770de2)))) (q (q (q (w 0x18244cf44f58606 0x26dc5db89708aef 0x18264c589b51352 0x1ac6181830b12dd) (w 0x1bc451d84731301 0x25fa304cf170c12 0x317a381ca3d169a 0x1c0c51d46098c12)) (q (w 0x20fc5df85e313c2 0x3c5c1cb887b10fa 0x1c7649282cc8e07 0x3d9c37a8f490e2d) (w 0xbbc63d8f748ed7 0x25cc23989a68ee3 0x131c2894473937e 0x25aa437c497092a))) (q (q (w 0x111c73148a78dd2 0x26ea223ca0d13f6 0x268c4f489871232 0x1a741b548d59482) (w 0x8fa48cc13d0d3b 0x83c11f49718406 0x23dc49d878692ff 0x22be3758787915e)) (q (w 0x26a603580690c9d 0x1c1c6e984c90b95 0x2e724dbc73f0e16 0x20a4e0c0890116) (w 0x27040a18abd1056 0x28be55589bc9383 0x36d2519c1431f29 0x9ec7444a3d9b1e)))))))) (q (q (q (q (q (q (q (w 0x28f40078ab1180e 0x2af42b58f231bd2 0x4344db8d6d1d02 0xd2c0d78126947b) (w 0x2ad639f822c9563 0x2fb453f86e91d81 0x2c8e0868ab514ff 0x1d545a3850f13dd)) (q (w 0xb7675f883505ba 0xb7616e887b072d 0x2ddc37382330251 0x3b540078609069a) (w 0x15c41ae835f004e 0x241406e82dd18e2 0xe6c6e984c51a76 0x1cfc3858707073e))) (q (q (w 0x4342cb847b0b36 0x16045918ec70d96 0x3765918e81147a 0x8ce1a581af1751) (w 0x3743a687c714fd 0xadc7ee40dd821a 0xb7620a8a94856f 0x37608686db01ba)) (q (w 0x2e0c5758b331995 0x2c646fd8ce91c06 0x37c404243979112 0x17447d3856c882b) (w 0x143e14986c088f7 0x28344d180bf12d5 0x1d5655586e9143a 0x37a200ec01d1349)))) (q (q (q (w 0x28cc08649058c7a 0x28f616d836493df 0x27bc1cb850508f5 0x17fc59b86cb1b12) (w 0x11ee08680dd0e92 0x11ec4f7c3430dcd 0x43406e87490bfe 0x8ec09e8c4488f7)) (q (w 0xa6c4a6836d06ca 0x2cb253fc089011a 0x2a5609e806f05b6 0x29fc66388070ada) (w 0x3a02591c2bd0bfe 0x36245914b2d8ce2 0x1d242ff8b370096 0x2c8e06e847b021a))) (q (q (w 0x8ec13e8de90c99 0x35c47158cc7100e 0x12c3658d891646 0x4343a485ff166e) (w 0x37423d82bd0112 0x77c55e84149647 0xd0c11f824103fa 0x12c23d82bd1646)) (q (w 0x3743a485ff166e 0x94c5744415821a 0x201c54a8d3706da 0xaf42ff8a7f198e) (w 0x29fe13e81e488f7 0x11ee6c4874908f5 0xdac1b787551239 0x8ec13e806f027a))))) (q (q (q (q (w 0x38ac14c8cc7100e 0x12c23d83bb1ae2 0x165c2cd8e35057a 0x1b2c2ff8b37082a) (w 0x3740868d890e92 0x4343a485ff13de 0xe3442e441581ba 0x22c4e0868c871b)) (q (w 0x21342ad8ce888f7 0x166c71a455b95d6 0x11e44f9468d8b2e 0x24b41c68b828eab) (w 0xe3642d88890022 0x26241c186b11595 0x27f44f589bd134a 0xe3466549ef941e))) (q (q (w 0x111c37489ee93e7 0x362420a83570d96 0x174a20ac10d01ba 0x9f4533444782fe) (w 0x299e3a485ca93df 0x3c7018e3b065d 0x28cc1fa800d0022 0x1a34533850b0a0a)) (q (w 0x37420a86cb1b12 0x4f416d432f821a 0x1f2409e836c8d1b 0x28f65748a3c94cf) (w 0x3a041298a670c39 0x1922533c10d1b12 0x22147c04a9584a6 0xd9c1b2813d028a)))) (q (q (q (w 0x36242b78e809597 0x43406e8415065e 0x165c2cd855a865f 0x141448286b8882b) (w 0x15be20a89c10ab6 0x19346f8849d0ea9 0x141436086b9058a 0x15bc0818c030ab6)) (q (w 0x2c243658415157a 0x40e0868d890e92 0x8ca162cfad1dad 0x1ba219c4330b36) (w 0x174423c81ad09e2 0x1d24537809b1be2 0xb1474044798a0a 0x4346c4832f0206))) (q (q (w 0x19bc740410381ba 0x10cc20a847b0ab6 0x40c004804d0d96 0x3740868d89065e) (w 0x2cb406e8a670207 0x3740868d890206 0x1b0420885d08207 0x241423c85050b2e)) (q (w 0x156c20a8e810cde 0xf54004804d0866 0x1d2408183d707a6 0xcbc06e810d1b12) (w 0x37608686db05ba 0x346a081c59b1381 0x1c2c1cf8dd30a0e 0x341c642c58e7e)))))) (q (q (q (q (q (w 0x166c6658e03001e 0x26dc1168c390b2e 0x371c107432f8e7e 0x2cdc1a682cd159e) (w 0xe360868603008e 0xe34208cd4b1b49 0xd5c06e810d065e 0x165c6c7432f8d96)) (q (w 0x1a34653438d821a 0xe346da8c0f1056 0x38d42cb84ab157a 0x37419782c50206) (w 0x129c788438d821a 0x3a0220ac50108d2 0x37419782c5071a 0x1ac45eb432f821a))) (q (q (w 0x27ac4de89a51312 0x30e41b786250c12 0x1cfc3858707045a 0xe36365810d01ba) (w 0xd3469785c91751 0x10ce3018047166e 0x374086838d0822 0x22404686cb06ae)) (q (w 0x1ba41b0432f865e 0x43406e832f058a 0x11e62a288a6871b 0xb145f6838d11e1) (w 0xcbe197810d01ba 0x27a44d18d21130d 0x310478b86e9149e 0xfd40468432871b)))) (q (q (q (w 0x11ee023834d0c22 0x2fa24ec54512d5 0x26f44d2896d0706 0x13c65078a1f13d6) (w 0x261c4c18af70fc9 0x290452b89bb11aa 0xd8437484f08ab7 0xeec06e810d058a)) (q (w 0x1042162c6cb065e 0xb1423d8357156a 0x43406e832f0d96 0x374c1ae8ac886c3) (w 0xd7639f870b0e0e 0xd742ad838d184d 0x1b2c162847b06c2 0xd5c06e810d065e))) (q (q (w 0x3c8c219849c858b 0x1b9c39f8a1d0206 0x1cfc74086030686 0xcbe30183430dce) (w 0x3c8c21986e911e1 0x1cfc5f6832f0206 0x43430183430dce 0x1b9c39f86cb1d02)) (q (w 0x43406e86030686 0x166c6f4432f858a 0xd7673b8efb07ea 0x193a1b0ca3307e9) (w 0x8e431181df094a 0xa84149829d0532 0xcbc740835d06c2 0x1b2c1a186e70e7e))))) (q (q (q (q (w 0xb1408680dd0c06 0x2ab40a58db4865f 0x1f521b0c4a51a76 0x22a44358d8f152a) (w 0x27ac4c4877d0ca2 0x18943748a4314a2 0x28bc2528d3b06c2 0xe6c6498e811b4a)) (q (w 0xcbc162810d1596 0xa64311432f8d96 0x12947cb8d7107ea 0x1a455289ee8533) (w 0xd7414c8c930c9e 0x1c2a14cc10d156a 0x3a0439f835d8736 0xb14365832f0532))) (q (q (w 0x19c43604299821a 0x17f461c822f072e 0xd3c09187ca858b 0x165c69782c5065f) (w 0x362428681030fee 0x17f43a486cb0dce 0xb1608680dd0532 0xd866b8850f07e9)) (q (w 0x143416287f70b36 0xa642fe87490d96 0x28f2162c10d01ba 0xe5c36086c30536) (w 0xcbc2fe8c39045e 0x1fdc2cb859b1a5e 0x1b2c3738d890a1a 0x37414c85fd0e92)))) (q (q (q (w 0x111a117c2c5021a 0x1fda14dc3610b36 0xa6c1178b530b2e 0x1d242fe850d0d96) (w 0x8be08680dd0532 0x8bc3a68bd11dad 0x211a14cc10d01ba 0x305c558891d08f2)) (q (w 0x94c594810706da 0x40c14c85971c6a 0x4346ad8bed0d96 0x105471a4103845e) (w 0x1bc5fa86b31b6a 0xd940a1813d119a 0x2af45e88dd50ada 0x356c0818647004e))) (q (q (w 0x8bc086874d01ba 0xadc48c806e8533 0xa6e28385c51baa 0x1d341a48b091a79) (w 0x17542508cac856f 0x1b8c2f58dd5099a 0x38d414d82b70136 0x191c14c85970b36)) (q (w 0x3741a48d5b0206 0x40e086822f0e9a 0xa662cb85010b95 0x40c1eb83d51c6a) (w 0x8bc3a687c701ba 0x36c1b54103821a 0x10b41718885035e 0xe3c19f86b51bee))))))) (q (q (q (q (q (q (w 0x3741a48103186a 0x40e086822f0e9a 0x17f46a785971919 0x374117810319ee) (w 0x43436d82dd021a 0xdb413b8eec81bb 0x372081ceab06ca 0x1b46f4410d8d92)) (q (w 0x1d242ff8b36845f 0x436362810c8537 0x15aa162cc5f13d5 0xb76046808b094e) (w 0xdaa197c6c70219 0x1ac61443618492 0x93431e861c871b 0x48e0918048872f))) (q (q (w 0x26ea12cc25906d9 0x188a208c9e9078e 0x15144aa44158cfe 0x2d6a219c9c51386) (w 0x7cc18880e3040e 0x1c28f420788be 0xc464628622800f 0x111e2d685af1dcd)) (q (w 0xa5638e894d0529 0x122223cc2b10ad9 0x6d223dcb5b03a6 0x4401b44899e4e) (w 0x1a04110449d801a 0x16bc00842218b5a 0x44443744a18b5a 0x13c62448ba8894f)))) (q (q (q (w 0x97a287c1990805 0x1cbc7f0456f8706 0x25cc355898c8b8b 0x3142304c6ef137e) (w 0x31bc12f468d8b8a 0x108c10f82808d57 0x10d4385421f8582 0x1ace3628f2e8503)) (q (w 0xd92361cbe919e5 0x17ce007824f0be6 0xb0c120827d0d79 0xba606a82e88eab) (w 0x1df636786c51ce1 0x1c3a3fbc73307e1 0x902435c35f112a 0x3c2246ac2c303be))) (q (q (w 0x73c1ec872b0cee 0x3a4a478c6c50e72 0x1bac359877d0ffe 0x24140bc8a16920b) (w 0x28742a8896a82f3 0x1b140bc8e40920b 0x1b3c359877d0ffe 0x24663208c9882f3)) (q (w 0x4dc44787191e7d 0x260e1cb8de8923b 0x1b444dd49b78cda 0xdde794837693df) (w 0x129409b87c91e7d 0x28f66c7856b0ada 0x5e454083a91ba1 0x3722533c77d1fae))))) (q (q (q (q (w 0x299c1bb46098c12 0x14442b68d270d66 0x2a04359856b094a 0xdda533c1790efa) (w 0x299c3368a3d1306 0x33121bbc6b302f2 0xea41108983955e 0x3b7c1bb81790d8a)) (q (w 0x1df435987ff14a6 0x147a0bcc6c506ee 0x17cc0424377889e 0x2c3c2588dd31a76) (w 0x16bc2d6817906ee 0x348a359cf6b0c8e 0x1df636e88611626 0x1acc62086d114be))) (q (q (w 0x105c20e8ba88d67 0x17cc1bb8084882f 0x5e42d685af1baa 0x29be587817894cf) (w 0x3754533814506cd 0x1ace1f386b314de 0x1b142d48d3111c9 0x102a359c6b314cf)) (q (w 0x16b42d486b30942 0x1c3c628440b8b5e 0x29be7c285228d67 0x36f2205c40b0a3e) (w 0x2182552c6a3008a 0x9fc3254ab19f4a 0x2b26383870b161e 0x17ca565c5e31481)))) (q (q (q (w 0x1c6c5644acf9926 0x1b1471f4ac982f2 0x1b142058a471592 0x267c1be89ce8817) (w 0x189455c437d949e 0x297c38786dd133f 0x10f458787f71ba6 0x2b260bc851f0da2)) (q (w 0x31046368ab11cc9 0x2ac460588e49563 0x1b3456486470136 0x23436784e50da2) (w 0x3af47988bd30492 0x5e4362851f087a 0x2ac6205856b16a2 0x32fa564c6cf11c9))) (q (q (w 0x20c45988a8f08c6 0xeec51f85d90ca6 0x286c36689b91892 0x133c36786d106ca) (w 0x10f45e9886b1ba6 0x147c2b58b0f027a 0x22d40bc856d0fee 0x291c52686271286)) (q (w 0x291c71f86c51342 0x102e20586c51562 0x1b14329cd311591 0xd1c59e440b8816) (w 0x147c2058a6e90d7 0x6c408e85228817 0x173424b873b02b6 0x22c28084e50b96)))))) (q (q (q (q (q (w 0x191c28f8bd30136 0x16642b687ff0ad6 0x2542205c1790816 0x3d6a4a9c9531aee) (w 0x1a446c864f095a 0x91c4f64a6f80d6 0x297c4d04247810a 0xea40a349ed9892)) (q (w 0x379457c4ab18112 0xd4c11c45358a6a 0x884557800c95d3 0x2c8e3628f3295ef) (w 0x1c7c2538f41006d 0x3dc444787070136 0x1b342d785ad0b52 0x23940bc840b089e))) (q (q (w 0x2ca636285a90a3e 0xea40cb88ed17b5 0x2ce2596c5ad0b52 0x176411b88370602) (w 0x3ae4476800f03fa 0x181c312827d04f2 0x16b42d4809b091a 0x1b345948b2d0b5e)) (q (w 0x1b14205843d089e 0x147c2298f7100de 0x267c636448d82f2 0x3c3688eb91ea6) (w 0x267e2538037008e 0x114c7b8806f091a 0x2cb42d785ad0b52 0x5e422786cd1652)))) (q (q (q (w 0x1b14205851f087a 0x1b142d488e4891b 0x24640a3448d891a 0x3dc423c414780de) (w 0x5e4229840b028e 0x2474246856d0a3e 0x113c20583f10ada 0x5e428f848d08a6)) (q (w 0xea40cb8d4c828f 0x11e40dd899e88f3 0x1b34227843d0816 0x1bc3628147091a) (w 0x5e428f84531ee2 0x27e367809f0d9e 0x3c9223ccb8d1951 0x2c4c2ee8b890dde))) (q (q (w 0x11c75c8c6d10c2 0x24760dd843d094e 0x24724cfcedd0ad9 0x123436686c50d9e) (w 0x27c3688147155e 0x2b2420581790a3e 0x102c2468bfb0d8a 0x15b204fc8e51a06)) (q (w 0x1b1404f41418282 0x1c6c6cf409f8d9e 0x6cc2148b96828f 0x31cc698824705ce) (w 0x9f4537871b0e4e 0x1b44327827904fe 0x1b1434180851e82 0x27c0a385af0b5a))))) (q (q (q (q (w 0x5e428f844f08a6 0x2e045ed41478816 0x147c22786c5028e 0x16bc2d685a902f2) (w 0x6dc2e3888e828f 0x1e9435180451a06 0x9f45cc41b3819e 0x1bc633824784fe)) (q (w 0x41405885690276 0x3434186d11a06 0x16b42d78147019e 0x147c229840b0b52) (w 0xd52082c09f02f2 0x1b4417382e303b6 0x34c4447803b01ae 0x1b143fb86a3008a))) (q (q (w 0x9f422b856c8077 0x1a0c0428f410c9e 0xec5fd80890752 0x102c0bc844f08a6) (w 0x33140078d74828f 0x399411284a686ab 0x77444882e1038e 0x1b3c0dd80690496)) (q (w 0xd545578083133e 0x114c5fd86cd0d8a 0x51c2058179089e 0x6ee28f809f020a) (w 0x102c2278bfb06a9 0x4140a386c502f2 0x3ae2112c51f013e 0x7a47bc89110a6a)))) (q (q (q (w 0x92c0ee81c71cca 0x2abc041899f0da2 0x51c0dd8651044a 0x113c2058bfb0076) (w 0x414366809f08a6 0xee36281790a3e 0x51e009849b0365 0x51c0a082470c9d)) (q (w 0x27c01d840b020a 0xee0bc851f08a6 0x2243418a6f1561 0x2ebc59f8888813f) (w 0x24dc57588671042 0x22945d98551106e 0x3c367860b006e 0x332c54e8cc51632))) (q (q (w 0x1a641be8f5e820b 0x19443098fc3054a 0x2c4c58a8bbf08f2 0x1b741a8886110ce) (w 0x2cc66c8a5f0256 0x1aa42b585230da2 0x13cc3628eb90306 0x173c39d83b10b9a)) (q (w 0x2a04557856d02f6 0xec2cc87ff0816 0x20c0bd85cd0916 0x1b1428f843d020a) (w 0x1ffc5408d8f013e 0xec2cc856d02f2 0x2b0c35041058816 0x38ec1ec83e51766))))))))) (q (q (q (q (q (q (q (q (w 0x27e04f8cc51ce6 0x189475c8ab91d1d 0x173c38c873b1e7e 0x27c557817b0da2) (w 0x34c428f8523087a 0x15b46c78a81020a 0x15ac25286c50ffe 0x27e205803b0b32)) (q (w 0x15b404f80ad0a45 0x243a01dc03b0b32 0xea04fc91319de 0x7f478041058d1a) (w 0x311408187ef0412 0x17cc09e824f06de 0x16b42e2835707ce 0xec33c843d0b5e))) (q (q (w 0x17146288e1b0d8a 0x5e422780850076 0xe447c741038a3e 0xf7402a86bb0c9a) (w 0x40c3668739057e 0x5e422985c50d8a 0xec33c851f192a 0x16b42d486c50e4a)) (q (w 0x16a459141038b5e 0x2b3c79641418206 0x5e4229844f010a 0x50408185ad0b5e) (w 0x16b42d486c50e4a 0x2e6c1c641038b5e 0xd9c2588509098a 0x5e40a28d3b07ce)))) (q (q (q (w 0x41400a803b0b8a 0x16b408185af001a 0x26120a0c1031f3a 0x26844e889e7168a) (w 0x1562fa8054828f 0x3e3a0d9c0470475 0x40c0a08c951a76 0x297c73686dc8207)) (q (w 0x125c0238e631c82 0x1b3428186cf11ca 0x1542b58bd309ca 0x10f4362803b0b8a) (w 0x1b441ab81790a3e 0x492082c1050206 0x50c2fc4141808e 0x314c33b85730d9e))) (q (q (w 0x73c47883d90e56 0x414628803b0e72 0x40c01d85c50a3e 0x1092081c6c50ca6) (w 0x23b2082c429023e 0xea40cb8af70942 0x1b1401d8103042e 0x33420cbc5ad0b52)) (q (w 0xae435d413b8276 0x51a0ddc7c900de 0x122c11f41478c12 0x51c5ee82bd03fa) (w 0x4ec0428fc70c4a 0x113c2d781b706a6 0x17140cb83b10a3e 0x15438d81bb0da2))))) (q (q (q (q (w 0x19b40bc89490d8a 0x6ec7b8803b0206 0x40c4a4866d0e36 0xec0bc86c500aa) (w 0xec2e284468277 0x218209dc13b032e 0x299c09d41479ea2 0xf7421581ba8277)) (q (w 0x5e44a4866d057e 0x4ec392803b0e72 0x40c2d485ad0b5e 0x1b140bc803b00aa) (w 0xea40448eba8277 0x65e09d856d0206 0x40c09d89b70075 0x28f42e28b191b66))) (q (q (w 0x65c09d803b0cda 0x2f3a081c1031502 0xec08185990e6e 0x1b0c383403b82f2) (w 0xec52c41038e16 0x100412e83588277 0x1ea40eb417986e6 0x6de1878a64832f)) (q (w 0x26b209dc6cf0275 0x4ea0ddc9d90ffa 0x150c473413b8d8a 0x7f63e687ac839f) (w 0x8260fb83c305d9 0x2b4c10bc1c1041d 0x91e2de8698844b 0xd6212ec65b1685)))) (q (q (q (w 0xc3c58342b986e2 0xd460d183ec857f 0x4ec398854317fd 0x4ec3988c610076) (w 0xdce010825e86ab 0x4ec39883551c81 0x2b843fe43558d9e 0x13dc09d437d8bc6)) (q (w 0x294c01d8e9c8787 0xd561aa86cf0786 0x8aa1f6cc7d0275 0xd54367803b0dd6) (w 0x255a1aac3551c96 0x2172205c975064e 0x10ae008800d001e 0x37ea223c4f31771))) (q (q (w 0x2abc67486cf0a86 0x3a7222bc03b0752 0x21b223cc6cf14d2 0xfb423c448b8022) (w 0xee1aa803b08ae 0xfb613c827f0851 0x10a631e88f50d75 0x4ec2cc8bfb0075)) (q (w 0xea44c1403b86aa 0x25a21d4c03b06aa 0xea476f430d861a 0x4ec39883a994a6) (w 0xf0c1d444578076 0x3ae21d4c03b08ae 0xec1d4822118fa 0xee362813b06aa)))))) (q (q (q (q (q (w 0x21a209dc2810a3d 0x20943fe886119f6 0x32ac32a83c7148e 0x36da110ce8b1e8a) (w 0x278c1aac7fd15ca 0x3d1411086f1148e 0x147c21e82219d16 0xec72885810076)) (q (w 0xf0e7428a508753 0xb521d4c03b0752 0x283c48389a50042 0x218458a86f103da) (w 0x395c52f86dd0ed2 0x26741b9852883db 0x24ec52389b5104a 0x8840f68a0711ee))) (q (q (w 0xe6c3ac870b06de 0x160438386250e16 0x3a8a0f6c03b0eb2 0x388a0f6c1ed0076) (w 0x8ac37882218076 0x39641d481ed0b2a 0xf0c01d8e510076 0x15544d641ed8076)) (q (w 0x2d5a1b9c9b30457 0x34c44b643a999fa 0xea475b831508af 0xea601d89bd1496) (w 0x8d636986f10469 0x1a1413e882d1965 0x328c70d8e550996 0x11e601d851f0a46)))) (q (q (q (w 0x294211ac2350751 0x8d4522803b0de2 0x1d1c2e142359e1a 0x1d1c3e38ea6891b) (w 0x7b424682210937 0x320c587864a8943 0x3954151862504e6 0x7a47518bbf07aa)) (q (w 0xc2436e8af910ce 0x11e2258c03b133a 0xaec25882d10676 0x285c2d585a70856) (w 0x28ec6b489810a92 0x9c3788a31136a 0xf0c1d48f170076 0x306450340278076))) (q (q (w 0x8d401382210de2 0xec72881ed0942 0xbba013c03b1cb2 0x2f3a0b7c16f02da) (w 0x9f403741ed8e86 0x8d61718ca101ae 0x721d4cbe7065d 0x1cfc38343c38686)) (q (w 0x128600a810688f3 0x201c437853b08fa 0xbf4107808d053e 0x249427e849685fb) (w 0x11c17e82050bde 0x6bc0d1841d0252 0x76c1718591008e 0x2fac1a382e5043a))))) (q (q (q (q (w 0x10645f5421d868e 0x11c171821d047e 0x7fc11e421d868e 0xbf601c810703b6) (w 0x131c1d18e1700dd 0x2fac24b84950352 0x108a20cc347008e 0x22415d823f1252)) (q (w 0xbdc107441d811a 0xbde20e823f0846 0x107610282bb047d 0x11f61d185c100dd) (w 0x34424b8495098e 0x68c0418beb08da 0x11c5e480ef0312 0x41a077c5fb068e))) (q (q (w 0x106406386d50da6 0x10740778a9d08e2 0x3be1a380470bf6 0xe8c03782c105ed) (w 0x2b6217bc0ab089a 0x2cd400782fd08de 0x25c217ec01703b6 0x2a7408384198576)) (q (w 0xbdc24a846908d6 0x34408982fd0156 0xd1c02380d5018e 0x1aca10ec21d01de) (w 0x1bc26483670be2 0x12540ef82df0872 0x62405582f70522 0x11c0458d2f0306)))) (q (q (q (w 0x34407b80ef01ea 0xd1c10e81a317d6 0xbdc00b8b0a85ef 0x22c07b81a30666) (w 0x8760778047043a 0xbde0ed83a51ca5 0x62c30187f314b1 0x214a17ec18908fa)) (q (w 0x2fb476c83338a86 0x2fac06882fc88fb 0xbf610e83470346 0x2ea2258c03b0035) (w 0xd1c02382fd183e 0xbf6698821d0c06 0x2faa279cc0d1419 0x8743018347183e))) (q (q (w 0x180c52c44f79a62 0x8a417d84228a6b 0x11f217dc3a51de2 0x44c17d86030da2) (w 0x3c469884f701a2 0x3c61a3821d05fa 0x12c417dc6cf1b61 0x3c410e860301de)) (q (w 0x130426e84b285fb 0x2faa22dc45b0876 0xd1c068847d8352 0xe42268c2e81a3) (w 0xdac126825500de 0x2a741fb846f071e 0x11342518e4287ef 0x17b40ed806f0072))))))) (q (q (q (q (q (q (w 0xfdc15d829d046e 0x3e41a380470d9e 0x180c25880d10292 0x3dc07980ef043a) (w 0x116c24840f981e2 0x1bc211844d01f2 0xb8408981df0452 0xbdc01c846b1676)) (q (w 0x3cc06882fd074a 0x180c25880f11a62 0xd1c02380ef043a 0x13f4672870e8073) (w 0x113424a84910c02 0x3bc550806e81df 0xbdc0f883a5167e 0x4a406380d501a2))) (q (q (w 0x3be02383470072 0x41439987410db1 0xaec235846d074a 0x68c23480111282) (w 0x35406882f703e2 0x11c1a38129018e 0x3a8a078c03910d6 0xf7420983d510f2)) (q (w 0x11a400883a501e2 0xbdc0f8886b0346 0x4a406380d501a2 0x3bc01c8047068e) (w 0x16cc01d85b681df 0xa44249851a81e3 0x1b3c36485b50036 0x5c00889410da6)))) (q (q (q (w 0x12c46ab401b81e2 0x21cc3698ad90c06 0xe409480c701aa 0x3ce0778047068e) (w 0x3e60ed8827001d 0x3c4068801b01e5 0x21ac0d180f9167e 0x3e8402383470072)) (q (w 0x31c59f80f101f2 0x68c02383470252 0x57200dc03910d6 0x41676c8bed0aaa) (w 0x180c08285b114b1 0x35459f801b09c2 0xe402383470252 0x2cfc52c401b81de))) (q (q (w 0x11c1a3812901aa 0x37844bf41058072 0x1b2c61c84170842 0xd1c02381050c06) (w 0x23401c886b0346 0x77c1608ad2820b 0x11c424b84fd00de 0x41406880470bf6)) (q (w 0x41600d80391bea 0x44e29e846b12b1 0xd8c264861f18a1 0x24a44a6829700de) (w 0xa4411f81df05be 0x444a082bb1a5e 0x11b421c856b110e 0x68c07c8113007a))))) (q (q (q (q (w 0x344077801b020a 0x11c1a38129018e 0x2cfc29a803910d6 0x41407c811301aa) (w 0x31c00d886b0346 0xe402383470252 0x131c46a806e81df 0x14d4697849510de)) (q (w 0x10740088ad883e3 0xd1c09480d50bf6 0xe443581a3008e 0x3bc0f880ef020a) (w 0x6c08280f90226 0x21ac06a80c70346 0x11c0948b3f01a2 0x8fa00dc039068e))) (q (q (w 0xe61a38047044a 0x3874569820103c9 0x11c00d82c7068e 0x9ec308821e81a3) (w 0x68c068827d04de 0xb1c70e8ad3124a 0x3460238347083a 0x8fc11e82c103c9)) (q (w 0x3e60c580f081df 0x2882082c59d1be9 0x84c3d5411394e2 0x176c34b808104c2) (w 0x7c6218846683cb 0x3ee2100c62d09f1 0x1ba10ec8c316de 0x31d44ea421f9e8e)))) (q (q (q (w 0x2892130cc69044b 0x272a137c6f10de6 0xd9a14bc9cf1642 0x2c5c5a742f79ba6) (w 0x354c52b42fd86e2 0x29aa1b1c9eb134a 0xd9a1fbcc9308a6 0x2772209cd351692)) (q (w 0x284220bc9b1078e 0x311c52b441d9202 0x32bc54c8f488843 0xd940c28d708863) (w 0x1bd44e3445b86d6 0x11c63748a2c88db 0x25aa259c6c51b61 0xcbc6d844f78a96))) (q (q (w 0x4aa29ac6c509f3 0x132c1d3453b8316 0x26f401d89b08ad3 0x24bc01d894a8b23) (w 0x16a636889b08b33 0x11ea2d6c14b1839 0x27f4521898908be 0x33dc3638009143e)) (q (w 0x1d341a4447b8d92 0x34bc27085ca8693 0x2c240d78a9e8b5f 0x16ce37989f08b63) (w 0x8da2dbcfbd1139 0x17422dec8cd1106 0x13dc50e45c1898e 0x2a0c10b824089ef)))))) (q (q (q (q (q (w 0x22c0448d2f0d6e 0x11c61c834d09e2 0xdf422e853c842f 0xbbc38b80df0b02) (w 0x107c38645c3878e 0xf1c6c1441f872a 0x8f4152841f1112 0xc240e988210476)) (q (w 0x24940068b2b1996 0x3c24e8cc50022 0x204471981c91706 0x17642ee86f50c4a) (w 0x21844348b130ede 0x44007800d087a 0x332c0798aea883f 0xc4c18483151042))) (q (q (w 0xf420f86dd0d42 0x44007800d1706 0x157c42640f3998a 0x380c66280f101e6) (w 0x2d9c71940f39a22 0xec70183bb00d6 0x186c31f8e34883f 0x93420f806f094a)) (q (w 0x107e01d83bb0c92 0x36e224ec7451849 0x125a2e2c069049a 0x3744476850d0bea) (w 0x44006803d006e 0x1b3c07945c7801e 0x143447689590dae 0xf401b8495092e)))) (q (q (q (w 0x33140078011001a 0x25646c58c2081e7 0x21342af8d111ba2 0x3cc008800f001a) (w 0x1bcc61040f3998a 0x342f7c9590bdb 0x216a2f9c00f0022 0x17cc6e886011e86)) (q (w 0x10f44988d311996 0x15442f78dfa8be7 0x4400685f315d6 0x12422f9c931001e) (w 0x17bc6e845f98a1a 0xf401b85f30bf2 0x24c40078011001a 0x256436785b48bdf))) (q (q (w 0x3425885ef11da 0x3cc6628011001e 0x3cc36985c681e7 0x17b449840f3998a) (w 0x34446fd8f9112b2 0x3cc44c85550a86 0x44006803d153a 0x23b2079ccc5001e)) (q (w 0x21fc09586d7035e 0x2a74193831315d6 0x3c008800d006e 0x2cfc57545b58602) (w 0x2a746fd88ed0aa2 0x44007800d006e 0x6c06a82308b8f 0x2bac6658129167e))))) (q (q (q (q (w 0x1b5c5c183150612 0x2a742da88210b8e 0x3c008800d006e 0x35476545b58602) (w 0x2bac36b81291bf6 0xc6c192887f1996 0xc042da8889061e 0x440068037153a)) (q (w 0x9f432545b5801e 0x1c3c11b8453111e 0xa9415788210a3e 0x3824202836f10e6) (w 0x1b74434876f0806 0x6ac06a83bb1996 0x4ac09482ff0322 0x6401b8a9d124a))) (q (q (w 0x23b46e885b501e6 0x4400685431132 0x37ec2a88aeb001e 0x2b1424a45ed998a) (w 0x218458981d30512 0xcb442d8ccb0dba 0xf401b85ed066e 0x346e885b501e6)) (q (w 0x1544575800f0022 0xa264448cc51bf6 0xfd44478c2306c9 0x21cc4088d870e1e) (w 0x97c2b7836f06e2 0x16d429180b301a6 0x342a1889911da 0x1544575800f0022)))) (q (q (q (w 0xa244448cc51bf6 0x49458a8cd28513 0x171c0d7886110b6 0x34c466582890dba) (w 0x150c2a8889915d6 0xdc54e8dfb11da 0x16d4007800d0022 0x107c38b4289998a)) (q (w 0x2b8c40888030856 0x217c37a86f30de2 0x44007800d0dba 0x1b3c701868b0cae) (w 0x25643698581125a 0x4407980190512 0x33142da800f001a 0x3ce28389088033))) (q (q (w 0xa266c3827f0325 0x2f220fc6f31c05 0x107c49840bd8bfa 0x64363810d0d8a) (w 0x16d67c58e02883f 0x3401b86030e39 0x2e0a2e3c011001e 0x216c36586c50b6a)) (q (w 0x24b434783f90b8e 0x347a2dac0190d8e 0x380c71a8741000e 0x107c2da88890d8a) (w 0x47c2e745b58032 0x1c2918a8d0b72 0x1b24370886f1c6a 0xf401b86e30d8a)))))))) (q (q (q (q (q (q (w 0x640078011001a 0x16d634785b5083e 0x381a2e3c6e10031 0x148c28f811f1c3e) (w 0x151c2a78d1115d6 0x107c2e386c91bf6 0x16d4426868f0032 0x20442de86488b8f)) (q (w 0x7cc21582fd1042 0xf1c181876d0de2 0x2cc44483f51996 0x4a411980d50322) (w 0x153c6888aeb0256 0x37ec22f86570a8e 0x2e0c4968e030d16 0x1b2c36386c50d92))) (q (q (w 0x3401b8a9d124a 0x6420f8011001e 0x171c2da884d0d1e 0x213405e8d108b6b) (w 0xf401b854f0a96 0x4400c86c91bf6 0x16d4245800d001e 0xa6c32f89f28b8f)) (q (w 0x58443981b50e86 0x4ac09480d50dd2 0x3401b8a9d0d8e 0x6420f8011001e) (w 0x171c57585b50916 0x1ba432f8872883f 0x122c3a486c713e6 0x3400780110b6a)))) (q (q (q (w 0x171c5758345069a 0x24b22f6c019083e 0x1fd401687ed0d8e 0x64008800f001a) (w 0x125421e86f50dd2 0x34442a3884d0bfa 0xd34665885b0bda 0xf401b841f068a)) (q (w 0x171c57585b50916 0x643648dfb1706 0xb6006800f0022 0x8cc42685471a21) (w 0x1b246fd803719ee 0x3400780110032 0x171c57585b50916 0xb43628e02806f))) (q (q (w 0x643658019006e 0x204448c8de88033 0x1bd443988030856 0x3437486f30de2) (w 0x16ec0788011001e 0x3636286c91c06 0x125a007c5f70049 0x2842012c50d0c02)) (q (w 0xb63798a010a7e 0xd141cd8bc11cc1 0xde364873f0e5a 0x21c04280830031) (w 0x1b240168036807b 0xe6c1a28bc1065e 0x1c2c39f80371a26 0x1b8411a402d8736))))) (q (q (q (q (w 0x2cac1ae839b00da 0x148c2658684806f 0x3ef444740838a3e 0x21e265851e810b) (w 0x1cf404282358c96 0xde01b835d1656 0x1c5c3798657144d 0x107e37989b0868b)) (q (w 0x288a215c6c91c91 0xdc215448b8de6 0xb61ae873f005a 0x28e401bc54b12d9) (w 0x14fe3798a108857 0x16d603780870e1d 0x1f8c5df8695117d 0x3c5c43d887d08e6))) (q (q (w 0x29422e3c5e10ed6 0x304c2e345ed9082 0x19042c285ed0e06 0x1c3c58886e50c4a) (w 0xb8419f85e10e16 0xf46f0804903ba 0x33c685802d06ee 0x171e29180d70b6a)) (q (w 0x144c62b86e31a5d 0x148c06b85b500da 0x1b7c69745ed8bc2 0x3d1c13e80490e12) (w 0x342c28985ed05c2 0x148c06b85b500da 0x39cc2e345138bc2 0xb429185130116)))) (q (q (q (w 0x2b9c2ec45138d8a 0x171e34884068b6b 0xcfc2f6c74d0dcd 0x17ce1a38afc8bdf) (w 0xc401982f111a5 0x27ac01d89dc8bf3 0x92304c6f50df6 0x2f9422a4025808e)) (q (w 0x6ce0d98ae88c17 0x19363a383a7084d 0x194e33a86730031 0x10e455982531829) (w 0x81400786d308ee 0x19567cb8db088ef 0x6431e801704ae 0x143431c8a5708ee))) (q (q (w 0x1aec30b86c10a0a 0x24f212bc66b0bee 0x1b4c26f46558caa 0x185c12b8655001e) (w 0x295c23b80190c7a 0x141435d850d0c72 0x3e2fb866b0d82 0x188c12bcd991b61)) (q (w 0x3c31c863d0cd6 0x143452b84770032 0x1aec36086390a0a 0x1752007c5f70cd6) (w 0x6863e486af0342 0x27f42a686d3143d 0x19ac0d086b90a1a 0x95e12b861a8343)))))) (q (q (q (q (q (w 0x3c2fb81a114a9 0x18ec28586b88343 0x37f47d3836688ef 0x165c6d844df8356) (w 0x1bbc4ea84df0ba2 0x141435c863914ae 0x1bc0d0801907ea 0xb1c16182bd08ee)) (q (w 0x1b542fb866b001e 0x6460d8db0801f 0xb0c3358257057a 0x25b20d0c7430d5a) (w 0x150c2a88a0f1ee2 0x1af43698a1f0f92 0x29540d0866b0bee 0x15344fe400f801e))) (q (q (w 0x1b4c50f800f0a1a 0x4dc2b8400f94aa 0x3c3698cc8826f 0x6862658526801f) (w 0xcec62e83a3043d 0x8a6114842c843f 0xd9212bc3d70031 0x9f40f042bd87ae)) (q (w 0x11de453896c83c3 0x173226fc9610aad 0x153c4fc450582fa 0x142e61d8a1b12d2) (w 0x82c128867f0545 0x154450c420b8032 0x22414a425192ce 0xf7400c4295859a)))) (q (q (q (w 0x9541b542a387be 0x155e0868db0859b 0x17de6c78abd0079 0x114c66c8dd506cd) (w 0xf230bc51f0a46 0x1bc451240cd819a 0xd940c283f48c77 0x36041b3418586d6)) (q (w 0x330431781e48c7b 0x18be3648e6083cb 0x31da32ac73f1a71 0x27543638515021a) (w 0x2c3c0224675805a 0x1b1c3658a430a26 0x1cfc39e8675141e 0x180c1a186e70d92))) (q (q (w 0x269432a862e8a27 0x19d628a86030a26 0x10aa33bc5130039 0x26943648a1f0caa) (w 0x147a215c6030a26 0x11c278808b094e 0x1d0433b86c70856 0x1b243658d390e7a)) (q (w 0x269432a8675141e 0x28e2215c6030a26 0x10ac50f89fd0a8e 0x13c61f08ba0894f) (w 0x144e57f8b1d1a91 0x1dea32ac9371311 0x1a5233ac75f0882 0x6233bc6591c4e))))) (q (q (q (q (w 0x34e2337c66f0ce2 0xcdc70646718e92 0x1a362d280188cf3 0x109c21682930595) (w 0x168e2d1868c8597 0x1752346c7470e19 0x1ba44c446a1835e 0x1ab637889808d53)) (q (w 0x1abe48d88d700f5 0x2732359c73d0e0d 0x28b235bcde317be 0x1ada35ec26f0f36) (w 0x1acc31c86b78076 0x30cc6b9873d1866 0xf2359c6b30e7a 0xf044e340b18162))) (q (q (w 0x1adc75146c193ba 0x1b0e31c861c8d6f 0x1b7e34086830031 0x36c2370cdbb12d9) (w 0xa7410646e58d66 0xa7636286bc841b 0x1c0e6258b1b1491 0x351a38dc007065d)) (q (w 0x294418b862703a6 0x1c766cb86f11312 0x74c2ee8317191d 0x1c766cb871d1302) (w 0x27d427d86cb020d 0x129c3788a170a8e 0x33640da871d0d92 0x2cc09e81450286)))) (q (w 0x147c291843d1c36 0x1cfc0dc832f0d66 0x356c162802d0e36 0xa7401d8e811d46) (w 0x20f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,14942159955973048942596),(3,140754468692181),(4,136905372475561),(5,139103993340097),(6,1121509568591151201),(7,76775940216086230847529086),(8,113262785314974),(12,13825851550),(13,905329640121639065),(14,1144051206966378622),(16,25692219556204164505796614),(18,8892344063958369771673),(19,74962256307227312466083964),(20,1139513522209980564),(21,11806208974138999431207),(22,139104932552885),(27,1143997876692328535),(28,4706088541220902511881684694409369),(29,2089179),(30,13020446866),(32,89464679944441726964629529),(33,12396644407632502292552),(34,139101912670389),(36,11275534473),(37,13423018121),(38,13423149193),(42,1117025214377189577),(47,15089778950057228369924),(48,1139541013624791229),(49,70124486750212318741995656),(50,11363464596172608692259),(51,76473450290568017609162921),(55,13691617436),(61,14942214005766452543494),(62,1744917),(63,2555858464789129534723152861593606),(64,195720317820963),(65,130306423488667),(66,1139541013624955061),(67,15906545869),(71,14020088505352482988085),(72,206716306726953),(77,129758010237125),(78,140204712665269),(79,1333164457022914577),(80,117661972889721),(84,1878015339741216787),(85,106663500767381),(87,106663500800151),(88,873787398487720084),(94,9187564039926101622920),(95,26297272802366881110859801),(97,10182981046451145187346),(101,1085496717511090332),(102,959373384130732181),(104,596757225156414555084433989785),(108,918837140468826260),(109,116558635663509),(110,9372067512210203263188),(117,10256632915856673923090),(118,10256777031044749778962),(119,574462515688425413388788842632),(120,1008928926440472734),(121,8301994212603360493704),(124,1008928926440472727),(125,968380583385489559),(127,819742003801809042),(128,963877533245440151),(129,77380587588830130530107572),(130,1013428127551529110),(131,2040042),(134,136904634491092),(135,4612194957624565211177),(136,1035945575865442501),(137,15034171488),(145,101716101177481),(155,120410080534685),(157,140754468643003),(160,7416352313939464470676),(163,207265190150180),(165,129758144454851),(169,11806208975238511067165),(170,96717496956335008839499805),(174,139654889996384),(183,1396146674501689375),(188,792376528217839109524144103450),(194,76773873942032803559751850),(201,140204713017569),(203,14499375053308271304738),(206,14462679717496471388184),(208,130306423758996),(211,968380583385440407),(216,864779649745649816),(217,41210773886070370195046334872392351908),(218,1008911880453079196),(219,819747499278868537),(220,15033917536),(221,13872906412115916431444),(223,1342130966160039973),(225,129207314800794),(231,117655865040903),(232,11216124833512066236456),(235,10773132750418941878306),(240,130303403532450),(241,102266796220470),(242,61151708623732727290889177053299605508),(243,98967590600869),(246,1139543211977195721),(248,12027664488512367419461),(252,10846928735012546469922),(253,10847144907794660253730),(254,2679077),(256,14315182367881767813124),(259,3800421132487614603289),(260,11437445232199427612719),(261,71032915225967506482290846),(262,1035932929870856359),(263,1035927981531652258),(267,2776770847971051752433198806892248154332536985),(269,1144037462735388731),(270,108207531811620038246768743),(271,959378883769442473),(272,1004423127654973561),(273,9335110950025950470297),(274,139652607983742),(275,9150395774467387613225),(276,633895727164397243246023319712),(277,954863184681639990),(278,140754468823227),(279,1058467972921270459),(280,123159531028601),(281,616562149537548458132774264968),(282,1080994218402029740),(291,111225344864155834132070433),(296,1080981568514629744),(299,927847638929727662),(300,8633932013241286017178),(302,1612350795918270511),(303,544968544019193876),(304,17047437498),(306,1657386792661942317),(309,8892344075503443386521),(311,15705260159),(320,140754468511931),(322,1914091971288031279),(323,14093884489945752018975),(324,140204712927405),(325,1333096278779002897),(328,574473698252265855907775398024),(330,4868370110340477774517897425895560),(331,108207716328594869120974906),(332,1153045214363508937),(333,1121528813467279513),(337,140201558548671),(339,896282853212880934),(341,195717969240100),(344,117110069223576),(345,11216124826914795126824),(347,5050894465009030978569448900337857),(348,94903075195733588503248922),(350,869298094726267039),(351,4464575975086600151078),(354,139653681774656),(356,864788446912544936),(357,633897842784581568847280406688),(358,1058449279075770522),(359,5152301546758361939615233331830842),(365,9298226471827102138524),(366,122060489220291),(372,7859159753297432445081),(378,11437553315291882373142),(379,1139522868662984858),(380,881445952104505549421138804742),(381,16913219799),(382,19647221536770241075609620),(390,9150269673678358126647),(392,1071985917353828522),(404,1139516820879220884),(405,846777347407716521),(407,16711901396),(409,1144052858179493973),(418,115461271192207011437330494),(420,1121520015763841193),(423,77380439978825653285093528),(424,77378373754329416634458265),(426,4686017990756586233911),(430,140754468430005),(432,846779545894019226),(433,762647840287363581533026189332),(441,1008922876978339894),(443,14295834819),(444,96718530190178667869995049),(445,11363577187812761837597),(446,4464607518426269229111),(450,96718677764131257546375213),(452,11363757330148387692569),(453,1121528811856863416),(454,1135019818925662388),(456,1067459227311104173),(459,1085498367852109997),(465,112163139592373),(467,139101912703165),(468,1153060609539662010),(472,1135012671898730676),(473,14228742341),(474,76171108344352201986490524),(479,96717644530287048760139807),(481,1144051206966288510),(486,1657439569421647980),(487,14093884491595489140783),(488,864791195288543289),(493,5152316418058539410215648904888446),(502,9445800424966601416864),(503,1144019871287689398),(504,140754468716763),(505,1135030265761988729),(507,7859218302841770123417),(517,7084306412612870471737),(518,1144031961552986197),(520,9298023804342151118911),(521,76169411041232688092758165),(522,1058472919582498986),(523,8043645207329901330495),(524,70124818809623892515430536),(526,8043744286523381202967),(527,119858982281270),(528,1144052859521712237),(532,9445818464107142906029),(533,9372085537052864880766),(536,1144019870952112191),(537,963886880973324346),(538,1153060606049755323),(539,119860593516741),(543,959372836052836505),(547,13577744952702005682217),(549,11953868503918762827842),(554,112163609419970),(555,1144031415488200728),(556,116561924366530),(557,76775607953990680858509482),(563,12027664488512367419458),(566,119859250716762),(568,139652607483994),(569,475425196851569623211933753402),(571,139654889406488),(572,139104932954337),(573,42208039782913869587211541002267844661),(574,60755643707602818621972628),(577,732884986698327732906499579940),(578,1053965468308594809),(580,1008923427405570206),(581,126458467967078),(582,1139534415481446593),(585,8560212598639050645640),(589,1139539363686260863),(590,1139543212648046780),(592,963877534856102039),(595,76776124719549716507205758),(600,136355080093915),(601,16913473754),(605,23891517517),(606,9150512907099087233144),(607,9335124487766491750581),(617,1657386792527847503),(618,12396711969873451384904),(621,14295793685),(623,136354475966616),(624,1044957722989633672),(632,1058448729051619482),(633,138553096568916),(634,11437274093764252966934),(635,1135024764043100257),(636,139654890201300),(642,1013431975908991127),(645,136353804779672),(647,96717644530288698296041501),(648,1080978823360118984),(649,37783101119882584924667940),(652,140754468569269),(653,918833841128644764),(660,544968543952085028),(666,16913473748),(668,954869236425367636),(669,8228076607177497976968),(671,119861129764950),(683,1144052860529197268),(685,5152356033651359663284003955605628),(688,136354475868312),(692,1139541011074654397),(695,4612230989720186167316),(698,981901275388715101),(699,1080992565509857332),(703,2515256503451195987853398637674500),(706,1144037465285902431),(712,100064014581814),(716,8456454161),(721,140202833862830),(724,140202363011126),(726,628944875251286556795171258494),(727,633895426298168050724741128328),(728,1121520017173127321),(729,119860190240840),(730,20737523780),(731,1139543212782428341),(734,594269254085536595229594140808),(736,9445746397714998403232),(737,63476924878059469701082011885139066935),(738,1139541563380555949),(739,792315781392715601670683688992),(751,10625756950164750401559),(757,9445602263834016809135),(758,1121523865665151160),(759,1121523865665151157),(760,1062978718233215141),(761,77380144655278988214927513),(763,1058467972921122978),(764,170436516577287),(772,12885426235),(773,60453559871700393809887412),(774,76171182108810498217934975),(776,860288694569083016),(779,64382716354895829030830232),(788,123159665344712),(791,1144051209583886462),(792,13577366650333440778285),(793,195721459048525),(794,1711436584052072493),(795,139104395993269),(797,128657491222618),(798,70729097265501268687995034),(801,1008922877246775354),(803,138554573168874),(804,1071985916682657962),(806,76472860044298904206246048),(809,132507192058014),(810,9371702663459204071477),(815,140754468872427),(816,7010587002960048496790),(817,1612358492499927119),(818,14093884486097931083823),(820,1071986469458370723),(823,132507192090782),(824,9187564043776002342965),(826,7971157823259966379557825250639876),(827,13578415989046484197455),(828,7010586999661312336025),(834,112161730027669),(835,11437553330685716389913),(836,1080995317913796767),(838,1139540463197888700),(846,103366643802266),(847,76171182144862937220243660),(848,1153045213625196697),(849,139104060276917),(851,1013431975908974745),(852,139649252040744),(853,58035080926039997703168020),(854,128654135779368),(855,14942700412120273895454),(856,810740296265965623),(857,16980582641),(858,9445854468161928601775),(859,1917114),(862,17047568602),(863,616558824954601489610138919048),(864,8043645209528924586047),(865,1139543212849717418),(879,140203773485214),(880,139650460221464),(882,139654688809178),(894,139653413290086),(897,16913350874),(904,1139543212715417788),(916,131406606360702),(922,1139543212647997621),(937,3992255382879719201501507852915831866611671143),(938,596759038582046463027678879880),(941,14351864145614343290884),(942,1603350194404630601),(944,1541621601013594069809542570573828),(945,14647012050793696116740),(946,14794631044877875544068),(947,15089787958356128956422),(948,66527701696548),(951,3547457),(952,93698835407597418945372182),(953,8302003213204337139848),(954,2089303612203088261587729672962052),(955,18776927656597554358921924727409786884),(956,14315015698961427202052),(957,14499483139698522718212),(958,117106109415480),(959,14794640053176776130566),(960,14942204997467551956996),(961,15975263202939601338387),(962,14351918195407746891782),(963,579387977797812130688010534940),(964,14610172612439680614406),(965,3514711),(966,3416379),(967,1947346557762028715567063146561542),(968,3186983),(969,3186987),(970,2367765),(973,139653681234011),(974,3186971),(978,140204713009345),(980,3219749),(981,1541591888941272553707278082113540),(983,3219805),(985,3252519),(987,38387564200831634094071849),(988,15347943297296510533668),(989,3449129),(990,19932323896),(991,3547433),(992,3285297),(995,140754468479163),(996,132507057873052),(997,1153054010859135136),(1000,129207516225741),(1002,1013432526403297454),(1003,3449141),(1005,9187564030580252770440),(1006,3547445),(1007,20871847992),(1009,3449143),(1011,3547447),(1012,3383611),(1013,1080969476370210990),(1016,139104932864188),(1017,1013431975708008608),(1022,206716306726967),(1024,959372836119945369),(1026,3219781),(1028,5152356033651359663286203113078843),(1030,3187015),(1031,3252551),(1033,5152192607428449456281044767907860),(1038,3416405),(1041,112162871017627),(1042,8633941017688204460089),(1044,3187039),(1045,1058450378587398298),(1046,869297544769216676),(1047,76473265913203121821540508),(1049,1117024664621342920),(1050,3449189),(1051,3481957),(1053,1144030867007455301),(1055,3449191),(1059,138552827437142),(1060,128657289723958),(1061,1441187619047669777),(1065,139654889914454),(1068,128657088569428),(1073,3449209),(1074,139103993036956),(1080,3416445),(1082,1148557009375559868),(1083,1080980466922553441),(1088,1062978720179380399),(1090,11476992165),(1093,130305551278274),(1094,1139541013624758459),(1095,139104127639708),(1096,1071985916615409820),(1098,130305752391836),(1099,16980517057),(1102,139104396091548),(1104,1085498367852232860),(1108,1071985916682657955),(1109,569483248557709473859642834972),(1110,8892402629444485013660),(1111,579393720195455300176590389276),(1112,5152356033651359663286203113078910),(1113,8892402629445357707420),(1115,140754468823233),(1117,130857655943341),(1120,11437553318590417379366),(1121,1058466322244468931),(1122,13624737989),(1124,1387144423317872681),(1126,12080996517),(1128,8670956120073295003800),(1130,72846340749793457857699976),(1132,9298240007917838893258),(1134,1144042955796766823),(1136,1117015867252965428),(1138,136354475983000),(1140,76171182144862936817508547),(1148,119859250700378),(1150,14631256189),(1154,1135024764043100281),(1158,475425196851623666408200011798),(1160,959366237774971033),(1162,810737553594581141),(1164,139103993028781),(1168,11363757335096324431908),(1172,113262516822174),(1176,981897980142665818),(1178,1044948926493917320),(1179,66527701671977),(1180,100065961246871),(1186,17047716026),(1188,8892389109851255054537),(1190,131405465313438),(1191,756688308402659385),(1193,819754098429468729),(1198,1053965471529771114),(1201,1144046262788341919),(1236,138554573168797),(1248,8670969634170040967327),(1263,1612349146651091011),(1270,1116998272919437369),(1271,140204644991030),(1289,96718234826095758131191840),(1303,139654889652278),(1305,123709756498079),(1324,136354475983060),(1325,123159665344633),(1326,1035932929870848162),(1327,864791196093849657),(1328,963880283634868278),(1329,123159665246329),(1333,117111143178393),(1334,6752269527285920612488),(1337,14462598659850004201478),(1338,188573156950054),(1339,2089281327771555914135819929124868),(1340,986402131136774339),(1341,11437445230550160171049),(1342,1148524020402397338),(1343,130304208838818),(1345,72845197051658138817970329),(1346,1144037459111125017),(1347,1058448727910678691),(1348,111063829340231),(1349,3481959),(1351,3383607),(1352,1697891148137685030),(1353,11437373174605591011353),(1354,1071985916682657967),(1355,1724175665335251888982071854546948),(1357,129758144454863),(1361,11437373172956122243097),(1362,1139522868058890388),(1363,122608164495519),(1364,8855491124149307170868),(1365,138550679953462),(1366,8707921669113622519971),(1370,1139547610694820027),(1371,17114595540),(1373,869298094726176922),(1375,139104395993276),(1376,986391685037809818),(1379,1071985917487964323),(1381,13209003790334295916614),(1382,140754468577483),(1384,3383655),(1385,70125113998057619821199513),(1386,195724143730801),(1387,9408852905719489896608),(1389,3088681),(1390,25300598820),(1391,4464621033075992174633),(1393,3383679),(1398,544966344794472468),(1399,633898146196650613419950809241),(1400,14295867587),(1401,1008905282779029556),(1402,3481897),(1404,544996034964029478),(1405,1139515171880214682),(1407,195721459277860),(1408,9371950397727291392174),(1409,28253823032),(1410,3088705),(1411,544992184458739750),(1414,139650460000314),(1415,14295867593),(1416,14698537114),(1417,3416421),(1418,3416373),(1423,1612358493171146790),(1424,1612358493171146822),(1426,14093884491595690663998),(1427,138553095847995),(1429,139104060137653),(1431,1612349146651091017),(1437,1139516820946329748),(1439,8301904120816382165128),(1440,8043739782374401204373),(1445,11363739320698083385380),(1446,13577312605488443564073),(1447,11806208973589176557600),(1450,11806208971939237896224),(1451,544997684500004920),(1452,195720318197837),(1454,16980082797),(1455,14295851208),(1456,139104396083425),(1457,11437274092115052650518),(1458,1153058409375244441),(1460,927846539149631651),(1461,1080987070771192017),(1462,2256099855298882340245098690839372538149239665133755695110),(1464,13577312605488510672937),(1465,131956026089584),(1466,1387139475112796180),(1468,195726290624553),(1469,76776124715054914449703104),(1470,1612349146650828835),(1471,1085491218744877216),(1475,1612349146650828841),(1477,11437274092114985525270),(1478,23892697156),(1479,9445602263833815408800),(1480,139650057347124),(1481,71637525768281353465749659),(1482,195720317935657),(1487,139654687866934),(1489,1004412131129745566),(1490,139654889635892),(1491,76775645045663053291151562),(1492,64684320570944889677881480),(1493,11437445227251558064150),(1494,1144037465016746069),(1495,206716306726965),(1496,1711436585461579836),(1498,11437526295343385714710),(1500,13577312604387119996969),(1501,23892369573),(1502,8560226112736803233928),(1503,3481969),(1504,959370087072440473),(1505,1080994218401947820),(1506,8301940156211544694937),(1507,1657393389933281360),(1509,1387144423116546093),(1510,5192893616666457123424463413010607),(1513,128656686538949),(1514,4058770141606545268804),(1516,17113743446),(1518,77380661380308926557708457),(1520,11437274092115052650534),(1521,970579147049783329211019296774),(1522,923343489412317364),(1523,1153060607526346938),(1524,131957302050973),(1525,7416419872882147139732),(1526,139654889898068),(1527,1396176911138742319),(1528,886461786363329514319882158127),(1529,1441187618913452049),(1531,119860995547220),(1532,11437373172956055117849),(1534,932356736383549611),(1536,136353804877976),(1538,8301940162808614428822),(1539,1062978717293699247),(1540,633893007081312119729128022171),(1543,1058450378654703779),(1544,128657088274516),(1546,17047175293),(1555,5152326320066331323638861588832314),(1557,1153060608734486709),(1558,96717644530288698228908057),(1560,71335294313361752313847966),(1562,1121502422638174372),(1563,1139547610761666747),(1564,1153058407294771353),(1565,117661167190137),(1566,76775645059171102991573206),(1567,108208232837426736717086790),(1569,869298094457921700),(1572,1116998272918429749),(1573,15705260157),(1574,1035950524204638402),(1575,122609439637699),(1578,139650191564854),(1580,131403384914083),(1581,819747501359702073),(1582,959372835851509917),(1585,2292152470062705267505270049783812),(1586,873787398823288983),(1588,14631256191),(1589,819754099503210553),(1591,864790095776915513),(1593,1067465274222354596),(1595,17047437371),(1596,9445877019141320032320),(1599,96718234826099056934559785),(1600,76775645045663053291045066),(1602,13577312605486631624745),(1603,1878118146360385572),(1604,1116998264529788969),(1605,1878118146360385577),(1608,4464404832252842123284),(1609,112162871140533),(1610,128657827389637),(1611,1603340845535633449),(1613,1144030862041358433),(1614,1657386792662081613),(1615,129758010237141),(1616,918837140670292132),(1618,11363577191111296720925),(1619,1062978718233223331),(1620,1071986469458256035),(1624,139654687866966),(1626,13577312605488510672943),(1627,17181941821),(1628,8855473082259450224692),(1629,70730241040197231972810914),(1630,139650056806452),(1632,195720653479981),(1633,16710549511),(1636,1144050659828088958),(1638,9408852909567780593817),(1639,16912474129),(1642,1697917539570991142),(1643,9482765964655509110838),(1644,98966449619093),(1645,10920724722354997215240),(1646,14698496159),(1647,1153045214564442265),(1648,1053954476615459010),(1649,1053947873505157184),(1651,12281626641),(1653,206716306726937),(1654,113945870671121725149085725),(1655,1333096279584350225),(1656,202317723713553),(1658,1153045214564720793),(1659,1121528811856863385),(1660,954870333856481429),(1662,1744965),(1664,1139515171880214698),(1666,1693492015000420408),(1667,8560194582591139291289),(1668,11363464596172608577555),(1670,88255385108873683681992741),(1671,869297544567750809),(1673,15033426016),(1674,15033409632),(1675,1148521271623344298),(1676,14295736477),(1677,9445746390017544257688),(1678,77380144857966264442167465),(1681,23892500588),(1684,24764162104),(1685,1144051207503298618),(1687,70126184003807081819349128),(1688,14295670937),(1689,1144046255204180077),(1690,104466155413658),(1692,1153058409374793781),(1695,1067456478330593434),(1696,1139543212849717450),(1697,67706930276891641863372936),(1698,102266661724212),(1704,77379554359468630516039833),(1706,11437553318590484504614),(1708,1085497268340482223),(1710,128654940790836),(1711,139103321989308),(1712,911217564834510601242796285999),(1713,14093884491595019575358),(1714,128657222787158),(1715,1139516821349032106),(1716,544996034964021289),(1717,11806208975238511042597),(1724,96725429056287803458363437),(1725,195721459228708),(1727,4169459615448154292292),(1730,792358093870198121375482757176),(1731,140204712927420),(1732,139104395993275),(1734,139100771754093),(1735,129207516225731),(1736,421971238565700394553513316454088336080900),(1737,14698406047),(1738,139650057068596),(1739,139653681676340),(1742,139104932946113),(1743,140754468823221),(1744,9298240007367009075354),(1745,3456780219553411529659257967432839583640895492),(1750,139654890127472),(1751,16913219711),(1752,17047716058),(1755,14093884489946221781047),(1756,1139541563380416668),(1759,103915929772194),(1760,9335137999664885350570),(1761,1603450795893104685),(1764,9297969753449839927404),(1765,614082641869839596455638401188),(1767,128657222492246),(1769,139101912670395),(1770,112163139592379),(1771,11806641322452408827960),(1772,13872915412714007478337),(1774,139104396075233),(1776,1121499673456353443),(1777,14631256171),(1778,864791194214801465),(1779,1139539911093215405),(1780,1058467972921122988),(1781,55617340003330373889319048),(1783,918840439003775129),(1785,56826302738952798155849876),(1787,1080961229026295973),(1788,72543851211623300177567893),(1791,633898146676441610717519790248),(1792,131406606360739),(1793,1144027566728003710),(1799,1053958869561057377),(1801,6973698017312745242760),(1802,140204713058485),(1804,8670956115124821655739),(1807,1153045213423902880),(1810,24093073464),(1812,117659959255191),(1814,102815747006615),(1816,8892402629446632571036),(1820,986391134141128853),(1821,8670956115124821647541),(1827,139104060276923),(1830,139653681938516),(1834,76776124715054914449703099),(1837,17047568509),(1838,128658296528998),(1839,139104060276929),(1845,66525017341988),(1847,1008922877649428544),(1848,136354475983048),(1851,129758144225455),(1854,8707921651519423094949),(1855,13872915419314231648342),(1856,17047716074),(1858,131957099847792),(1859,628946084140091075087777603652),(1862,860290344910356643),(1863,1693459025222631545),(1864,41210124826677110246101892497390469272),(1866,846776247090618516),(1867,4612172442925030350889),(1868,1053958874460004458),(1870,1135024768069632121),(1871,1135030265627771001),(1872,628943057840675982739585441860),(1873,17047568570),(1875,15704998015),(1879,117661166936149),(1881,24025817095),(1883,9371765743541136859193),(1889,918840439003709588),(1890,117660227444822),(1891,1144031967324995710),(1892,139654621249656),(1895,1144031966519083129),(1896,13873095594086592053374),(1899,8670956115125022998715),(1900,139654890193016),(1906,139654889685050),(1909,9298122893429356421191),(1911,824258248953856148),(1914,9371954898027645567102),(1915,544992183921860649),(1919,66527701794872),(1923,1144037464882528377),(1925,1062978718233223341),(1927,6863008542919232012345),(1929,1121502422705283220),(1930,117111143178397),(1931,1080992568865448047),(1935,7822239241349198676025),(1936,7379517383580169338937),(1937,129207717552335),(1938,1135006073419169829),(1939,14295507101),(1941,122608030015637),(1944,999919527021469868),(1947,628946084324729675706699268298),(1948,120410080755861),(1950,4464607518425329623081),(1952,8781713157804248031390),(1954,128655075303478),(1958,1035945570160394325),(1959,9371810779537410564153),(1963,779216205366214819),(1966,16912957567),(1968,55617081735402543207702664),(1970,131953878622320),(1974,1080981572541161584),(1975,129758144315567),(1976,14295474329),(1977,873798943896707223),(1982,123709756727498),(1983,963886880973070394),(1985,113811936993429),(1987,1121524412467937428),(1988,13208440776058034765862),(1991,120410819084474),(1992,1013430327111630998),(1995,1013430326239125663),(1996,963886881375723584),(1997,116560715833428),(1999,954873084648562746),(2003,105563922063512),(2004,96716463925153882997784605),(2007,1058458075168858268),(2009,105565397893184),(2011,123153826127957),(2012,1071985918628880557),(2013,118211727753270),(2014,14295670941),(2016,77379554359467530467483801),(2017,71335294173751263377039523),(2020,6247710084803767866956607194988583),(2021,842274297536159913),(2022,2509049960989318357028),(2023,8670956115125022974135),(2024,138551887913032),(2028,954852741670437013),(2029,671102868958674997),(2032,1153060609002791125),(2034,1058449279075852442),(2035,1143997876692525153),(2036,1144050653250461781),(2037,1144037459111125077),(2039,1144024264971591765)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2176902 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x59413d82df075d 0x1ac5f486a2853b 0x1c6e2a589c489f7 0x1c764c783c71349) (w 0x2ef227bc4f7146d 0x23145e984dd008e 0x1c9e0ec82408e4b 0x109a396c03b16e5)) (q (w 0x34c432473d87b2 0x4323a0c1070a46 0xfdc5e0475f9a62 0x1ad46fb842c87ef) (w 0x336a3b5c38f105a 0x322a3b6c1f3060a 0x222c30d47ad860a 0x36b23e6c8c511d2))) (q (q (w 0x1afa396ca4f0e5a 0x16c235fc04d0d92 0x8ce0d782330a76 0x8ca29dc36f10c9) (w 0x37da119c6c90696 0x6bc2e6434b8526 0x20ac7008ac68b63 0x10b41a584268fdb)) (q (w 0x1fbe32b8b868697 0x295a38ec71d1315 0x11c53644118822 0x3fe00980fe8feb) (w 0x522009c0130291 0x28c01e4015802a 0x2b6056803c8147 0xf20a2c1450079)))) (q (q (q (w 0x32401e40c7818e 0x316062803c8193 0xf207ec0fd0079 0x4e401e413f827e) (w 0xf6067803c8273 0x372067cd9d020d 0xc0c17e40dd8076 0xbf601d8ba68293)) (q (w 0x1aaa1edc03b07b5 0xec2d646ab85a2 0x85e67b82168b5b 0x24320f2c05d03c9) (w 0x73433a47f794be 0xa5a3ffc5db0bb2 0x2ec16b429788ba 0x201e01d88fc9007))) (q (q (w 0x274a408cc6913a9 0x1bcc4ea482191fa 0xc3c00589be904f 0x11240728b6c9083) (w 0x20478a89c3152e 0x1dc46aa8d6b087a 0x2efc547876f0bb2 0x219c42f88691626)) (q (w 0x53436e876910c2 0x197425f8625111e 0x26fc2188db70ca2 0x235c31b800b139e) (w 0x210417588931236 0x3d7463487131d46 0x24dc0fd44bf9392 0x1dbc6aa8d850102))))) (q (q (q (q (w 0x217c4348b13151e 0x195c1e386dd10c2 0x5b47d487fe909b 0x1ed43578d8501ca) (w 0x246c46b884d0f62 0x1dbc32e83c71126 0x21845898cc110d2 0x273c1e787f70dba)) (q (w 0x1c4c751884105d6 0x12fc4c689c91eba 0x37741e3871707f2 0x27247ae87131d46) (w 0xf3e72f8b7a82db 0x255425280d3111e 0x1b6c2b18f8f0a46 0x1bd43898ea30b76))) (q (q (w 0x1df225fcc691eba 0x223c7b88955064a 0x197600589bf0c4a 0x1294357c6a31319) (w 0x1ec60598f3904be 0x1ec4252831b0d5d 0x2c4df85231e72 0x272432e870f06de)) (q (w 0x3a8c6348f5d097e 0x170a25fc6f50e26 0x272c4d385c38cae 0x150c4e286d30dae) (w 0x1b7442f8ae3151e 0x1d0c4df89cf0636 0x11e44e889c30e8e 0x1bd47ae86a3131a)))) (q (q (q (w 0x2a2c28682968cbb 0x11c4338499092a 0x3bdc22c89730dba 0x272c25889a70862) (w 0x271436986d70fa2 0x15747cf854312aa 0x363c36d86f51386 0xfe463487131d46)) (q (w 0x1abe18d8efe852f 0x270a3d8c165111d 0x176421e80210a4e 0x1da412f88611626) (w 0x1b444e88a5f0dba 0x263448d88d70d8a 0x64c312888f02ca 0x274c385836f1b3e))) (q (q (w 0xcba3e8c03b11fa 0x1b144ea8c690a46 0x223c39f870b02ca 0x5b42c082968fef) (w 0x217c57185bb097e 0x1f444ea42978dba 0x210431c89bf052e 0xa5e3fb89d1134e)) (q (w 0x5dc269844916d9 0x5b43b88d6b1386 0x235c4ea8431097e 0x2efc3b489a71236) (w 0x217c5478ae310ce 0x2c4c2ec88690ede 0x273c4df86dd10c2 0x5b4398829682db)))))) (q (q (q (q (q (w 0x16ec312888f029a 0x1fdc4e888410c72 0x1b5c4e2416d934e 0x18e425f89c30a86) (w 0xa5e0b686d113aa 0xa5c4e8873f0751 0x5b436889d518d2 0xa5e383816d8016)) (q (w 0xea61688be50cb9 0x1a8c2528f7d1efd 0x12fc38783a9131a 0x11e44e882970e86) (w 0xa5e634816d0016 0xa5c4ea816d0325 0x274c403894482db 0xa5c0b686b6852f))) (q (q (w 0xea63008bdc82db 0x2312269c03b1a55 0x26c13b8241008e 0x3e3c447829d075e) (w 0x41c3a0851f0a46 0x3b9404dcf71069a 0xec086875f09a6 0xa5e359829684ef)) (q (w 0x134e08686c51021 0x147c38585690e0d 0x1c6c4aa45698e7e 0x272c23982770d92) (w 0x2f9c39f89c9019e 0x272c32b86cb09a6 0x2c344e98827138e 0x1b1414b89d5139e)))) (q (q (q (w 0xa5e06f853284ef 0x17b213bc6c704ed 0x1d3c2f94335866a 0xc2412f4473835e) (w 0x263413b89d1134e 0x17b62fd84b089a7 0x2be05781830029 0x2be05781830025)) (q (w 0x1caa0c1c03b0e05 0x60c74045f38b46 0x1c6e22985248cbb 0x1dc62d585a70031) (w 0x1f462ce85a10031 0x1bfc37481830841 0x11ac2278d068307 0x1fde06481288843))) (q (q (w 0x1b9a403c32d1781 0x1bd413b48278e92 0x213632d8be29083 0x263a404c80904ed) (w 0x1b4c4ca485b8122 0x216c42f8a8f1546 0x1c7477b899b12a2 0x265242dc98b0e26)) (q (w 0x25444c882070d92 0x81e4c5896f1336 0x179422e80bd1971 0x26643f28a8b0bce) (w 0x2654071854b05e6 0x1b1436489a50e3a 0x25444c786b1040e 0x262c4cd81f30092))))) (q (q (q (q (w 0x2692071c6c712de 0x1ac44cb803b10b6 0x26844b7898b131e 0x1b346ca420781c6) (w 0xec5c84207840e 0x262a179c6ed132e 0x8b4554485b9e7a 0x15744d0485d9b12)) (q (w 0x217468c83ae90d7 0x217639882891b0e 0x2bca436c6cf1329 0x216c435899310ba) (w 0x25444c5898f0d62 0x38c4d082071336 0x1ac617989a312de 0x266c358871d1ded))) (q (q (w 0x25bc07189a1040e 0xd2c17040e39316 0x50c5604207874a 0x15c427380188d63) (w 0x1c76358869d0ada 0x251242dc66b0c39 0x2374521485d8076 0x21be06380b090d7)) (q (w 0x1c2c23c84cb0089 0x40a23cc73f0a3e 0x1cfc2b4851f0502 0x1b1c36485ae8207) (w 0x14343a485fd0092 0x2342768dfe8ad3 0x48429144ed8222 0x1b9c28684ed017a)))) (q (q (q (w 0x17f436486c70ad2 0x4843ed44ed8e92 0x1b9c28684ed0a4a 0x4862b485fd0e92) (w 0x48609086b30a69 0x138436386c91a5d 0x1b9c2e585d50246 0xf8c1f080188247)) (q (w 0x2e4c00a44ed86ca 0x3a3445d8089015a 0xd9422d818506d6 0x9cc13f82e71012) (w 0x191c327806904fa 0xd3c3658519002b 0x141c09086c50d8e 0x1c086434f8246))) (q (q (w 0x146655a8106800f 0x1ba42ad45359082 0x1b14363801d0a6a 0xd3c373833916ca) (w 0x301c00c43398242 0x22c400e8c930d62 0x1a2a00ec6cb020e 0x183400e434f98b2)) (q (w 0x1b9c09086c50966 0xce409185010a0e 0xce438386cb0d8e 0x36c455a816c803b) (w 0x48e08386c518ee 0x187431084e9095d 0x12be2fe86708673 0x26f44c4810f14a2))))))) (q (q (q (q (q (q (w 0x1c63b44b384ee 0x9dc2598a570e7e 0xb4461344b38bc2 0x1464257853594ae) (w 0x26942f084b306ae 0x290c00e85ef066a 0x43c29a401d8d8e 0x2944363898914ae)) (q (w 0x41c00586cb137a 0x3a5a087c01d0bfa 0xc5c5288a570c56 0x89219ac98913d6) (w 0xcd40838ab5000e 0x1b1c00e85fd021e 0x89663b8276821f 0x141c2ab8d311a35))) (q (q (w 0x3e1c65082e102ca 0xc2c28981c90dc6 0x26f40f989eb1162 0x26243638a430d96) (w 0x26940838d9f14ae 0x742fe8a51021e 0x2d0414c8018895f 0xdac15e81af01b6)) (q (w 0xe3c3b588851e26 0x251419f8c350d6a 0x43c4d28d9f095e 0x7600e85fd020e) (w 0x93410681dd038d 0x113c0378e3b007a 0x3ef428f86cb08a6 0x25146d8810d0a46)))) (q (q (q (w 0x1d2419a8107134a 0x1b1c00e873f0e9a 0x19fc5978a42803b 0x2b4412983110ca2) (w 0x17647cb88310032 0x1b2421e88c5143e 0x36c41978f230a3e 0x1bfc08389fd182a)) (q (w 0x194433f8ea081b7 0x10f44fe82530622 0x836276845a821f 0x36e00e862b01b5) (w 0x96c0a782430571 0x1e8c3e283af0bbe 0x4943ad800502ca 0xffc06f80e70322))) (q (q (w 0x287c5c581eb03de 0x1b2c36489bd0862 0xaac020821512da 0x2bd454787e90ff2) (w 0x1f643e98b15106e 0xabc0e983171192 0x9dc4f5836f134a 0x2ad4005870b1b3e)) (q (w 0x241c06d8a570e7e 0x262402685bb117a 0x41c307801d13fa 0x1062a78a1e800b) (w 0x1452886b30aad 0x2c5449040db8d8e 0x8cc61f89eb107a 0x1044b686cb137a))))) (q (q (q (q (w 0x74c3648a1f08be 0x1acc52b804d134a 0x1452886c71486 0x1600e89fd1312) (w 0x25b4020c6c90081 0x36c00286cb0d7e 0x1ee2002c01d13fa 0x7cc18281d30f5a)) (q (w 0x1b240028bac803b 0x1b1c613404d941e 0x367452b8ef506ae 0x14365804d0d7e) (w 0x223c41740db820e 0x496291851f01a6 0xabc363801d1485 0x262452880db13d6))) (q (q (w 0x26f402686bf134a 0x33f47e640db8d96 0x74c23d89eb0706 0xc1406d86b314ae) (w 0x26f402686bf134a 0x27f206dc9890d96 0x10606d896d0082 0x25b450f854b1471)) (q (w 0x892002c00501b7 0x143af8db1005a 0x34e2002c6c70d92 0xb3a0a7c5fd0e96) (w 0x294436386ef0d96 0x10400289a5029e 0x53c6ce8a56829f 0x745cf414f820e)))) (q (q (q (w 0x144d28a51055e 0x1343638a431312 0x125200ec14f13d6 0x1db461f803f08ba) (w 0x1f6421e8af51516 0x74c4de89211f9a 0x1b2c1c18a431312 0x7435985fd14ae)) (q (w 0x2694363814f13d6 0x28aa002c041000a 0x594037401d8dd2 0x5c19c403f84f6) (w 0x4dc25680b08083 0x84507404d82ca 0x32dc16a80b30a4e 0x1da4430843d162a))) (q (q (w 0x241c18d86dd16ae 0x2692010c6271296 0x27ac528802106ba 0x8b2010c75914aa) (w 0x860108a4b0eb2 0x149c1e7843d1719 0xb54059870b17ca 0x1b744308b13162a)) (q (w 0x3d3c1b88fe9141e 0x1d6452a8a39134a 0x4de01089d513d6 0x1d640a7cd9f0d6d) (w 0x295a010c1370042 0x15ba09bc0211a66 0x29ac4d28f4f09b6 0x3d3c77f41eb93d6)))))) (q (q (q (q (q (w 0x283c0f5843d1a62 0x28e42b1855512da 0x8409b8a5714aa 0x3374078856a8043) (w 0x3dbc2528ed6826f 0x1b5c76841eb87aa 0x3324507896d1a62 0x295451c85550ac6)) (q (w 0x3243a98e5a83df 0x12c457f84210392 0x295436981291486 0x27543768a2d1626) (w 0x3ba10ac0470dde 0x2bfc25881c90ea6 0x290a112ca550bc2 0x7a474082250da6))) (q (q (w 0x3adc10a80df05e2 0x11c1a386d7137a 0x2c4c52a856312da 0x1bbc4ea86ed145a) (w 0x2694664865514ae 0x295c3158a551472 0x2a3c4338a8b10c2 0x294401081ef10be)) (q (w 0x28e42b1845683df 0x27f20f7c1ef14aa 0x28e40f782158abe 0x295451c8c9b14aa) (w 0x89636b89bc83df 0x12119c1431575 0x12c46a42438786 0xda12dc5ff1a62)))) (q (q (q (w 0x17fc3648a1f042e 0xde01d80051472 0x9ee51c854b1961 0x13e2155c6e91295) (w 0x10ac27c42b98d66 0xc161168be6859f 0x9540a18d9306d9 0x2a6c6ac80c9001a)) (q (w 0x25b47b887c90296 0x362918a3904f6 0x1f2403782c31f85 0x34c47b880c90762) (w 0x96a13dc0090d66 0x1b1c1a186cb006e 0x1b2c0a489bc806f 0x35c01b806e8293))) (q (q (w 0x25b40cd8149134a 0x3e3c25284ad04f6 0x148c059800d13aa 0x1400489eb1472) (w 0x1acc74086b31b62 0x1c9c037400d8572 0xd347b880470192 0xb043ab40378c06)) (q (w 0x3dc461c803700de 0x27f4227845301b6 0x1428f85230a8e 0x1b2450f862f1472) (w 0x1b2400284a7001a 0x36e65385ac801b 0x6450f810f0c4a 0x3c8c7c78cdd1efa))))) (q (q (q (q (w 0x3428f8107118a 0x17fc12186e6821f 0x52600680050e92 0x43e006810f0245) (w 0x43e08786c91d8d 0x1ba091c005059e 0x3f2c4a2419b961e 0xd0c0918fbd0336)) (q (w 0x14087842b134a 0x10f42da83628247 0xb44291851f0166 0x48c36589bd0606) (w 0x18ac006834913d6 0x10ac52b814914a2 0x12006c005021e 0x16087800d059e))) (q (q (w 0x1ba006c13d0e39 0x2c3c76b410f8582 0x28cc7918e0307aa 0x1bfc6d88e5b182a) (w 0x5264a48e188247 0x5241ea80391fcd 0x25240078dd51f9e 0x28e40f78601058e)) (q (w 0x30540028a550246 0x3e37f8db11cb6 0x12ac6ea82330031 0x48e0f580db094a) (w 0x10fc4b683270ef9 0x3c4c48937134a 0x48c312800514aa 0x305472d86ff1b62)))) (q (q (q (w 0x52619d882c801f 0x287c54a86131ef9 0x3c8c00c83d50a9a 0x396c60a81231466) (w 0x1452a86ff1b62 0x1c72007c00f13fa 0x1f24121c13d0726 0x14091800f03de)) (q (w 0x1bfc6d88e5b182a 0x8cc61883da801f 0x12946ea806f03d6 0x147f58a548247) (w 0x270212dc00f141e 0x36c213dc59b07ae 0x9cc6d042438486 0x368215cc14506d6))) (q (q (w 0x1ca42b542cf9fca 0xc462568fb90722 0xcbe12983d506c9 0xae41888de90faa) (w 0x305412d82430f92 0xae637f8db11cb6 0x8be6ea8221045d 0x396c60a800f0572)) (q (w 0x1452a86ff1b62 0xf547918e028573 0x1452a822f181e 0x36c413d800f0572) (w 0x1bfc60a8e5b04b6 0x3c09180da801f 0x305472d8db10486 0x171c48f400f8dfe)))))))) (q (q (q (q (q (q (q (w 0x36e04a836f074a 0x154449380d51215 0x36c17381238a86 0xa2c31581c9128e) (w 0x1dbc678869b013e 0x219c4348bbf15ea 0x248c2fa893f0dba 0x245c49583130a9a)) (q (w 0x1b1c36a86d31286 0x8be10880970132 0x90e36e8b0517e5 0x1212dc73f1b3d) (w 0x1ba42cc427b8dd2 0x1ef467742b98dda 0xcd64a1831d0623 0x130416483a70939))) (q (q (w 0x1aec35c8429051e 0x19ac31c861d0c36 0xcee36a89168593 0x21a43b78405078e) (w 0xc8c04b80950dba 0x1cbc3a2894b123e 0x84435989430592 0x36c387422f845e)) (q (w 0x1a6c678809f0c4a 0x21a45df8af50ede 0x25c04c86dd10ce 0x36e117893f0422) (w 0x36c117c3130675 0xb26363894281b7 0x2b6c14540db81b6 0xd2618e833b8dba)))) (q (q (q (w 0x242a155c6cd0555 0x15542b189271a62 0xd7638d83a2869b 0x36e06d82ab128d) (w 0x1cc0278071115d 0xaae028807500a6 0xdbc1d28243123d 0xaac4a382e70487)) (q (w 0x1b4c49542ab81b6 0x339a155c2ab0246 0x245c17283638246 0xaae15583010626) (w 0x36c15581071285 0xb9606d81068557 0xaae1558913066a 0x20e43df822f0515))) (q (q (w 0x72406d87871af6 0x13c17289430556 0x14c038807300ea 0xd8c19440db80a2) (w 0xc4c1918917123e 0x250c15581c90676 0x36e06d894705ca 0x72406d83491225)) (q (w 0x36e17289430556 0x2fca117c6f31295 0x7cc48b42ab8706 0x1bd448d42e58432) (w 0x247a19ac02d0653 0xc5c48d8625186e 0x244c04f86f5172a 0x1eec41a8211066a))))) (q (q (q (q (w 0x24fc32b8cf110ae 0x22ac15c89470d66 0x1d4027805301b6 0x27e038807300a2) (w 0x27e04f86c51295 0xb9215cc6d1122d 0x1b7443386d115ea 0x36c45580970126)) (q (w 0x14403a804f00a6 0x27c4a1807100e6 0xb9418982b885cb 0xae64a5809f1286) (w 0xb9604f83111285 0xb8419685631215 0x7cc48b828b0392 0x24c04f89430432))) (q (q (w 0x14c06d88ab012e 0x1cc0288075009e 0xb94489824300e2 0x250c3de809f1286) (w 0x18dc4994093813e 0x24e17289130126 0x86632b8d2919e1 0x22ac04f8943127e)) (q (w 0x1d4027805301b6 0xae4038807300a2 0x36c0498cce81b7 0x1b5c48b40938572) (w 0x27c4a180930626 0x26432b869881b7 0x201a121c8ab012e 0x48c493892306ba)))) (q (q (q (w 0x36c49585430a9a 0x244c48b891f1216 0xc741898323064e 0x24e04f89430126) (w 0x27e16081ff1ec1 0x114c227806f0156 0x36e1608f608157 0x4b406980ab0a3d)) (q (w 0x243c0238c05035e 0xc2448b80ab8126 0x249c491801b1226 0x15442a1854d1216) (w 0xa2e1808093121e 0x249c15ccb0f043d 0x243c18f855d1226 0x11c3b942e58126))) (q (q (w 0x24c48782e51216 0x242a172c28b1256 0xc2418a89130036 0x24c48782e5122e) (w 0xc24698891285cb 0x242c49386d7122e 0xb9449185650ab2 0x249a145c28b1256)) (q (w 0x24ac2a181230a46 0x245c48981238dae 0xa2c48f830f0636 0xa2c1a689328517) (w 0xc462a48ce685cb 0xb944898309122e 0x248a145c28b1266 0x153448589270156)))))) (q (q (q (q (q (w 0x1b5c49585510a86 0x243c19883111266 0xa2c36e40ab8126 0xc46139808285cb) (w 0x246c387836506ce 0xdbc1b883bb128e 0x1dbc5f984050556 0x25c04a82e510d2)) (q (w 0x247c09189130516 0x24ac2a189270156 0x1d1c3e340ab8dae 0x251a155cccf0247) (w 0x4e403742e58dda 0xc5e6e98d868273 0x249c4918b0f05ca 0x15242a1854d1266))) (q (q (w 0x252c2cc86cf1256 0x90a193c6e905cb 0x24ac43386d3177e 0x24cc49f85490dba) (w 0xc9c4a38123112e 0x1c4029804f00a2 0x247c145807500e6 0x2ac48b82e5078e)) (q (w 0x1ff4582884a8487 0xa2c17282ab123e 0x248a055c0ab122e 0x2ae05589330abe) (w 0x15244998d89199d 0x1b4c49586cd1296 0x247c72f89468557 0x1a6c20286250c56)))) (q (q (q (w 0x219c4348bbf0ede 0x150c4938b0f0dba 0xa2c04b80950132 0x1b4c49582ab127e) (w 0x86204cc2430156 0xa2c58140ab8516 0x247c44b8cce8433 0x24fc10c87fb080a)) (q (w 0x26445582e50156 0x25402780510486 0x1d4039807100a6 0x2a0a027c28b012e) (w 0x13c1944051868e 0x166437d891a80a7 0x142027c04f00a6 0x13c1644051858e))) (q (q (w 0x13c364894280a7 0x1ce362822e80e3 0x250c029810d125e 0x1cc4a14075809e) (w 0x152c4994073809e 0x1d408383050e7e 0x13c4a18073125e 0x322038c0711256)) (q (w 0x1c142918125155a 0x1d7c3a0809b1ba6 0x41c18280711216 0x1d4039892f019e) (w 0x13c4a18093121e 0x1cc2cc8ccf00a6 0x233453f861c809f 0x289c3598a2880a7))))) (q (q (q (q (w 0x1ce3008d1c80e3 0x22404584ed0309 0x4d4251806e80eb 0x22e12a824d027e) (w 0x24e37685e31445 0x5b404ac8fd164d 0x238c69888c6812f 0x26e2a185510133)) (q (w 0x2ebc46d873b19e9 0x14cc2c0858d120e 0x210c545878b10ce 0x154447788c70bce) (w 0x23ac04d88cf0a92 0xc401a86db0962 0x330a04dc5e10066 0xbe01788cb0eda))) (q (q (w 0x14ca055c54711bd 0x1cfc00388eb0b1a 0x1b1448386e91206 0xbc30180ab11de) (w 0x210c422878b0f7e 0xcc01880350bce 0xbe04d88ff0bc2 0x160c463875f11d5)) (q (w 0x178401885330a96 0xbc467809b11fe 0xcc2f388430f16 0x96c08340ab806a) (w 0x1b1448386e91206 0x26c47f80ab11de 0x12017c02f119e 0x240a04dc58d0d8a)))) (q (q (q (w 0xd429940ab8dd2 0x241c47785870062 0xd47c441858076 0x1acc05542198066) (w 0x207c545821911f6 0x61601d8907030a 0xa640b082b71a35 0x434291850d0f96)) (q (w 0x1cfc003410d8e92 0x17840c280ab000f 0x241a0b0c03b120e 0x8be01d81858dd2) (w 0x1d0c7f0854311c5 0x58447f822f1206 0x233c59588d68487 0x17645d786f50c4a))) (q (q (w 0x147c246843d11b6 0x2a2c4718b1310ce 0x195c2f481cf107a 0xcc01a824311f6) (w 0x240c01d89070a56 0x8be0b088ff045e 0x23fc117854911dd 0x1cdc35c416182c2)) (q (w 0x60c47d866d0a1a 0x240a0c1c6250c56 0x348c31281830326 0x1e2c299858d120e) (w 0x3acc41e88431626 0x15342a488df11de 0xc401a81cf11c6 0x584475802f0a56))))))) (q (q (q (q (q (q (w 0x26c53a8532805f 0xc401a802f11fe 0xbe0b088eb0066 0x26e44882550769) (w 0x58601786c911cd 0xd432b8cd50db9 0xd458341838066 0x58447f81cf8066)) (q (w 0xbc36b88e6845f 0x8bc18488d30487 0x3aca117c16111fe 0xafc469425b9516) (w 0xcc01a88db0486 0x240a01ac16111fe 0xd43a3873b030a 0x6162af88de806b))) (q (q (w 0x23bc2aa85630131 0x233c0b088ff006a 0x168466f4035845e 0x232c1c78aee8133) (w 0xc3c18988cf11b6 0x235c36e83010612 0x96c3f2886705ea 0x234c01a80330062)) (q (w 0x6c0c240358486 0xc4c46788db1196 0x23bc0e78309061e 0xd612188d3006a) (w 0xd44638315039d 0x238a01ac24311a6 0x235c46f843f0ab2 0x232c46382f50036)))) (q (q (q (w 0xc543f388cf11b6 0x2114184830f0626 0xd447d82190306 0xcc018824311a6) (w 0xc436789068063 0x23da018c02f11ce 0xc447f40338dee 0xbe01788e70d92)) (q (w 0xc601d86ed11d5 0xd601786c711e5 0x238c01a854311fd 0xbc36988f282c3) (w 0x23ca0b0c16111ce 0xeba0c1c02f0daa 0x34c428f8f71086a 0x61639882891b0e))) (q (q (w 0x234c18787df0bf1 0x60e01a88ff0306 0x73e3f388690ff9 0xa210cc6d311cd) (w 0x862014cd01110a 0x23fc01788f30a92 0xcc475402f806a 0xbc477848d0016)) (q (w 0xbe0b0818311b6 0xc448340338156 0xbe01789030066 0x2cec4b986ef130d) (w 0x6c19e80d5087e 0x1d1c5bf82068063 0xce0d7801b067a 0xd639d859f0b9d))))) (q (q (q (q (w 0x141c00c83a3171d 0x173c04c86a10b3a 0x1aa204cc1af067a 0x6bc0198987006a) (w 0x150c2aa897912fa 0xc600d803112ee 0x26ec01d86ed1361 0x315401883130066)) (q (w 0xc418980331376 0xe3c3778f0e806b 0xc4c1d289bb0036 0xec62a40ab8062) (w 0x3a0b0c6ed1362 0x200411541838dd2 0xc4c01a80ab1366 0x6bc5bf40318062))) (q (q (w 0xd941478422806b 0xe3c19740ab87aa 0x2c52b86f513a6 0x6401a8183004e) (w 0x9e36d85970b36 0x2fb201ac0ab1289 0x1fcc1d18d5f0666 0x36c40d780271a62)) (q (w 0x1c6c6f740278066 0x1bec4ea418381aa 0x9c0c18a5a840f 0xe844008a5a8307) (w 0x9ba013c0270306 0xd7440041839b3e 0xe3c39e421981aa 0xcf40d7873b012e)))) (q (q (q (w 0x25441040978076 0x86404b8a5a812b 0x9e013809d004e 0x1da204bc3a50e1d) (w 0xe9401882e10392 0xc604b833d0c4a 0x217404ec38f0bd5 0xc436d8751067a)) (q (w 0x8ae01387710076 0x125a117c03110b9 0x1b4c29e84b10232 0x8bc04e80188233) (w 0x8ac5b5811908de 0xc419e86db0ea2 0x2760d180270076 0x1a741b2824f0289))) (q (q (w 0x11ac237801907aa 0x474249422b871e 0x93c65d8df3028a 0x1a741b2824504a6) (w 0xe3c00d833d07aa 0x642818118845f 0x68c115822f0ee2 0x9c36d805510ba)) (q (w 0x123a04ec031013a 0x2ac11587711e62 0x142442e838f0466 0x9c19e86db00aa) (w 0x69c093405580da 0xe3c4a240c7818e 0x1b402a87510596 0x1b6c01d801b067a)))))) (q (q (q (q (q (w 0x8aa00dc09d0062 0xec01389450466 0x642818b6a80ab 0x2ae11980ab0ee2) (w 0x3de07b85ab0a79 0x116424780ab1289 0x154698833d002e 0xec04e801b0746)) (q (w 0xb72055c0270062 0xd400c41198b4e 0xcf405580c70232 0x6c1d1805501ee) (w 0x9c018803b013a 0x6c36984b08037 0x36c200dc0270db6 0x9c367801b0062))) (q (q (w 0x26439d8db08037 0xc6013801b0066 0x45424a83b31ef9 0xe8c02a8f9105c6) (w 0xc42ca84b10fe6 0xcc0d78d310db6 0x1b4c19e80270036 0x166c6d84027804e)) (q (w 0x1acc36281a50b9e 0x13bc2dc40318e92 0xa6c67b81208067 0xc6018866e806b) (w 0x1ba02ac6c504f5 0x41c25280999232 0x26ec3628005083e 0xbf204ec6cb00aa)))) (q (q (q (w 0x1acc3638107111e 0x1b14002809d083e 0x27636580551376 0x107c006c39f0019) (w 0x1b2c02a89bb013a 0x1442086c5000a 0x190404140558d8a 0x147c46282fd0ae2)) (q (w 0x1b1c06e86b3020e 0x12ac79b409d8d92 0xf541eb80190d3e 0x1b1436486c71dae) (w 0x149c53c80ac8157 0x30f427584cb158e 0x15c46f482fd026e 0x1b14055806d094a))) (q (q (w 0x2ae36486c701ba 0x151c7e840c7928a 0x5743648853000a 0x1c7204ec09d0d8a) (w 0xe5c718813d1a32 0x3de36486c701ba 0xcfc1c580cf0155 0x33c04e8107128a)) (q (w 0x2406341158d8a 0x2636280cf020e 0x2ac38e8cf719b1 0x86c13b8dd50a46) (w 0x1b1406781150012 0x37404e8b0f020e 0x104a004c6c90d8e 0x3dc33781431b26))))) (q (q (q (q (w 0x1b14359821b04ee 0x3742918009020e 0x262055c6c90d8e 0x1834006c841001a) (w 0x1b1400286cb0156 0x37404e8b0f020e 0x2ae00486c90d8e 0x85c063c6e909ed)) (q (w 0x2740558603000a 0x1b2c36486c501ba 0x152c23b40cf8d8e 0x5743ab88531872) (w 0x1b2404e86c5019e 0x1400680ab0012 0x27458781070d8a 0x2636486c701ba))) (q (q (w 0x31a006c0850d45 0x2c3c00680050ebe 0x27400486c5020e 0x2636486c701ba) (w 0x3ef466e866f1141 0x12405e88d1118a 0x37428f8f230222 0x22ca006c6c90d8e)) (q (w 0x347b880350062 0x1b2436380dd0a3e 0x4341a188d0801b 0x3414d85ff104e) (w 0x3636486c701ba 0x104c01f834f0159 0x301c0f5861d094a 0x1b140a582fd1cee)))) (q (q (q (w 0x94c0068523000e 0x3c8c06e8a330032 0x2362018c6c70d92 0xb3c70c8b930542) (w 0xc4265806f04fe 0x28cc00c82531c72 0x1b1400286f504ee 0x37428f8523000e)) (q (w 0x3436386c91e46 0xcfc00a40358012 0x1bc13f827d05c2 0x1b1436586c70996) (w 0x7741a78ca8802b 0xbf401e84a500de 0xd47de80150296 0x147c29180070d8a))) (q (q (w 0x1b1c3648f2301ba 0xed200ac009001a 0x76c6f08ca1069e 0xbf42f7803d094a) (w 0x1c3628c9f0296 0x3ef40068f230a46 0xd0c36486c701ba 0x132c28d8c72806b)) (q (w 0x147c7de8343006a 0xd636486c701ba 0xdc66c871d1eb9 0x148c00287cd11d2) (w 0x9fc3628015006a 0x147c265864f04f2 0x1b1c00386c901ba 0x3e3a01bc009001a))))))))) (q (q (q (q (q (q (q (q (w 0x1a2c30982a11c32 0x132c327827f006e 0x37428f80070d8a 0x3436386c91e46) (w 0xc442040078012 0x1400a8035000e 0x1e08380090d8a 0x1de2004c04f14ed)) (q (w 0x13c3bd400d809e 0xc6027805e802b 0x1d9201ac04f0f01 0x13c03d4037809e) (w 0x13c3bf4049805e 0x13c3b3405f805e 0xbc3c2407b805e 0x13c3c44085809e))) (q (q (w 0x13c539409d805e 0xbc3ad40ab805e 0x2f60178762815b 0x1dd2063c02f18c5) (w 0xbc5b640cf809e 0xbc3c740dd809e 0x13c6d140f7809e 0xbc17c410d805e)) (q (w 0x13c2bf4111809e 0xbc0278776822b 0x4860278d908233 0x1eaa093c04f0ec1) (w 0x13c54b415d809e 0xbc03f41dd805e 0xbc33a407f809e 0x13c10041eb809e)))) (q (q (q (w 0x79602781e48403 0x85e027802f0ffd 0xbe017804f1099 0x13e36280071b61) (w 0x1c1c38587b10205 0x40e291873f08f2 0x36c2115c08700dd 0x40e00386c50206)) (q (w 0x40a117cd0d0bb9 0x40e36280070dca 0x122a119c0850019 0x1c36280050d8e) (w 0x1c2a085b28487 0x40c5fb86c5000a 0x14fc3628005000e 0x1b2400386c5000a))) (q (q (w 0x36056800c848b 0x2b636286f30009 0x1b1400280070039 0x93c39f8182849f) (w 0x96e3628005000e 0x257c05f836f0fe1 0x265c3db897b1872 0x93c39f807104b6)) (q (w 0x2b44ee8a11082e 0x1436486cb0db6 0x91400380550d8a 0x40c0038bf70486) (w 0x41a038c6c5000a 0x13e038804f0016 0x2c82038c3810a1d 0x1f8c41f84f50a5e))))) (q (q (q (q (w 0x277420b8db710f6 0x265c51386571b3a 0x1bcc0168a231422 0x1b2c363810718d2) (w 0x13c2c28055000a 0x1acc36286c9000e 0x1e36280071b62 0xb65be80cf0bc5)) (q (w 0x26e2027c7330f8d 0x1566358985044e 0x28a056c1450ae1 0x260f48009150e) (w 0x290a05fc65b1969 0xee2081ca5515f2 0x34d41b38259009a 0x26d2026c1430112))) (q (q (w 0x226523899d0612 0x41e2a186d7142d 0x357a113c1ff1c25 0x3dc44474243874a) (w 0xf601e8522848b 0x2e8a127c1db1ddd 0x16dc3884259831a 0x2743d981f884b7)) (q (w 0x33b410b8d0c813b 0x199c3158769070a 0x2ac03d87a910a2 0x39c07481f713be) (w 0x1dbc17782ed021a 0x21a45898a8b151e 0x1ff4430886710be 0x28a45118a11061e)))) (q (q (q (w 0x36bc00386cd0d9e 0x27741dd88a30dd6 0x1bb41f289b107b2 0xfa41f38019099e) (w 0x85e37f8db111fa 0x288a13dc0071451 0x1b6c13d428b8da6 0xa3e2aa8a0084f7)) (q (w 0x85c14cca950be5 0x16a210bcdb10e06 0x1b5c4d8429b877a 0xade19b8bea8557) (w 0x1bc06482270e1d 0x1d64229844f113a 0xfc4291851f1ee2 0x3c2113c047066e))) (q (q (w 0x56c0cf856d1622 0x4aa0adc0d3056e 0x138407c80f10302 0x68c113884681e3) (w 0x3c401d8a1f14b2 0x239419b80470bda 0x6d2078ca630db6 0xcdc07880190832)) (q (w 0x2964472815b008e 0x3c636d8a630bda 0x80c11f82b50335 0x114c27e849881f3) (w 0x8f413a823e8303 0x7fc7b987f6833f 0x1bc49a844f033e 0x60602383370302)))))) (q (q (q (q (q (w 0x3c400c80f50fe9 0x56c2f680f90302 0x298c023833714b2 0x1252078c6db11ca) (w 0x2384227831b054e 0x68c06a80c913b6 0x4a450a81e903fe 0x3d436a86790256)) (q (w 0x11c19b8a590c22 0x56e36d88e514c6 0xcdc0c080f90031 0x3dc452c40f9808e) (w 0x3e20cfc6db11ca 0x29644728a6302b6 0x3dca07cc19f0db6 0xcdc0948d43013e))) (q (q (w 0xc6c5ab8a16813f 0x9b413c89db0082 0x7fc0ec823701b6 0x27c06a80c911c2) (w 0x10f4229844f00de 0x2394023833714b2 0x28640cf80f10db6 0x10653180f90c02)) (q (w 0x10436d851f14b1 0x3545ba88e08083 0x1b6c4728a590166 0x2444308b150646) (w 0x1b7464588608123 0x29644bc831d013f 0x238206dc6db0082 0x239453180db0432)))) (q (q (q (w 0x2de206dc6db14b2 0x238436e88611626 0x1b6c52c88e51a62 0x25e406d89db0646) (w 0x24429240f18082 0x276c36d8a5901e2 0x106020897901b6 0x21d2048c1d315d9)) (q (w 0x230450e8a1f0c8a 0x8ec4ed81e90706 0x2a3c16b81c915a6 0x218442f836f162a) (w 0x11c18486dd04be 0x1c3c50e40db8586 0x1764376862501e3 0x97c430836f1626))) (q (q (w 0x1b6c2f68a110dba 0x3c207cc43d0612 0x2c4c2ec86250c56 0x1b7412f886106de) (w 0x3c6184843d1432 0x36c094cf7100dd 0x26bc07c845301e2 0x36e28f85230166)) (q (w 0xc2406d809f12f1 0x2b7473f409f935e 0x1141738e950392 0x36e06a8525087a) (w 0x26bc4ed830f1cd5 0x72406c8ec481e3 0x114c06d8a1d01e2 0x6c06a8525087a))))) (q (q (q (q (w 0x298c020809f11c2 0x6e36d88e514b2 0x1060e481470db9 0x44a04fcd1507e5) (w 0x34ba06cc01b0a92 0xf3c065885b0d4a 0x223c1258ca90e0e 0x32e01d806900da)) (q (w 0x1c9409b84e10ad5 0x148c22780c90196 0x11c06c85ed0a3e 0x298c36d8a5911ca) (w 0x6c2a4897d013e 0x32e2298128813f 0x239206cc34708f9 0x1b6c52c809f0196))) (q (q (w 0x1b6c52c851f14c6 0x15246898cc8813f 0x44a065c6db0036 0x6c2a480cb0076) (w 0x24618e80908037 0x2d5c50b855112c9 0x10f477f40cb84a2 0x294206dc51f0c4a)) (q (w 0x1c3a078ca4b16ae 0x9fc11540db81b6 0x12941d340f982ca 0x44e7b88f8f10ca) (w 0x86a06cc0d301b1 0xe9a094c7a50016 0x4a406c8865161e 0x714419823881b3)))) (q (q (q (w 0x130c06486210be2 0x148c20d83a708a2 0x22dc6ce870f0a3e 0x86c2694129868e) (w 0xdbc05981290dae 0x367438785231caa 0x4a612287a50016 0x3643d281131021)) (q (w 0x1e940058d9d1caa 0x98206cc129048a 0x36473841138f4a 0x2c6ce88970ac2) (w 0x87c20780288253 0x223c31f8c5d01ae 0x367444b8e55116e 0xba2014c7a50016))) (q (q (w 0x25c0944137867a 0x51e06b8ec2812f 0x115400b821f03c1 0x18fc06b81470a4e) (w 0x25e0948097111e 0x32094c3df06a1 0x3432006c0bb0182 0x2ba0a3c5e50c62)) (q (w 0xf9445440af82be 0x10c018881a82b7 0x620afc1530063 0x4fc1b3419f8956) (w 0x69407a812a836b 0x4ae05282ee81eb 0x6720cfc19f0c3d 0xe1c0aa419d802a))))))) (q (q (q (q (q (q (w 0x1cdc336821682ab 0x71637f8db11896 0x2a3c1e2816f0805 0x766434876f10be) (w 0x2ac34a84d10125 0x10a049c5e1005e 0x1a6c04288150eba 0x5431882ad0cb2)) (q (w 0x228c2ba81d90126 0x2c4c500857b0af2 0x219c5df80bf1516 0x9ec51486dd10c2) (w 0xec4c440bf8c56 0x253c20541e192f6 0x85e3988c2a83ff 0x148c22980cd00dd))) (q (q (w 0x62c28240cd8a3e 0x258c274894c8433 0x284210dc6210c3a 0x1b5c500821f8a86) (w 0x26c44cb895f1a62 0x1b743fe831b064a 0x36c2113c27b1452 0x94637f824b8da2)) (q (w 0x7244bd834105c1 0x13545dc426d86de 0x5440b826d16e2 0x1554133862b0c66) (w 0x218458988a3070e 0x27743fe8867177e 0x15644f882eb004e 0x9ec514855d12be)))) (q (q (q (w 0x26c419682e084cf 0x28a42ae895f04ce 0x99e1b781c904f6 0x9b64f8802712bd) (w 0x9ec51485590aba 0x7160e288fc84eb 0x9ec51485bb0035 0xacc3e08798854f)) (q (w 0x84c01580a501da 0x2d8c6bc8401185a 0x1b444d883bd17c2 0xb5437a83bf145a) (w 0x2c54547876f1696 0x1a3c430885f10d2 0x28a44e383710636 0xc6c29586dd04f6))) (q (q (w 0x28b2109c27b1452 0x84c15342b38da2 0x1d0c32f86b68427 0x1bbc51582131442) (w 0x80434a4213938e 0x52063c0b7018e 0x1a6434b82690972 0xa9e3778a2a84d3)) (q (w 0xad613d8baf1451 0x84e51383570425 0x2d8c4af82b71361 0x2f44f880a5016a) (w 0x8042ec8441088a 0x1f143e18793006a 0x28a4059831b1146 0x11042ec403584f6))))) (q (q (q (q (w 0x1e7405e80370402 0x29c099879f0f42 0xd40df835902d6 0x5441b888a3039a) (w 0x25ec15486f90322 0x35e4201840118fe 0x2a3c3c68b130426 0xb54434876f10be)) (q (w 0x2c545a5831b06e2 0x9ec51482b510c2 0xde36b801a806b 0xd4360829b1459) (w 0x2aa01ac35707f2 0x9a434c85e309a2 0x29e2b1895e814b 0x28a405ac6cf0035))) (q (q (w 0x1ba451680bd84f6 0x2804400895e8267 0x9ec51485550ac6 0x6fe367841c82d7) (w 0xc540a4897b1756 0x28a44ee8c431362 0x28020a4c95f04f6 0x28b2109c2671a62)) (q (w 0x1b346d842678d9a 0x372134ca230dfe 0xc3c660856f02b2 0x217c54788611626) (w 0x2efc3158a8b0cee 0x15f20acc7fd10ce 0x145420381550b7e 0x5640a380bf0d26)))) (q (q (q (w 0x76404987a90f5e 0x2a2c5df830f0e02 0x219c14288690ede 0x9a42ec84b70bb6) (w 0x28a43fe88611626 0x2aa0a3c62b04f6 0x57400a8a7b078a 0x2ec431a808f070e)) (q (w 0xc3c45184b7028e 0xa1442f8a8f10e2 0x2efc54586770bb2 0x2c4c13485db10ce) (w 0x28a431587fd10c2 0xe1c0ae414784f6 0x5563158bb1011e 0x7640498159032d))) (q (q (w 0x21c418781550e02 0x219c1428a8b177e 0x1ff44308b130bb6 0x38404240938c56) (w 0x84c17787a712be 0x23c1fd899703ae 0xab404984bb1762 0x228c0a38bb90d36)) (q (w 0x217c5478871061e 0x2efc5458677050a 0x2c4c13485db10ce 0x28a431587fd10c2) (w 0x7343b4408f84f6 0x89a049c62b0636 0x244450040e190ce 0x28a4675851712be)))))) (q (q (q (q (q (w 0x24440df414784f6 0xbc417683fb017e 0x2a3c36889b1061e 0x1ba4516814710be) (w 0x24c4cb81c90bb2 0x1a6c41b85db0102 0x3845df8bb912f6 0x24e315827b1452)) (q (w 0xfec00a84b70d35 0x12042254147870e 0x2fc25d80930a2a 0xbc40281471762) (w 0x2a3c0e582ed078a 0x176c5be85e710e2 0x7d4430885f0bb2 0x20dc5df8a8b0006))) (q (q (w 0x384134808f0dba 0x28a418788a30c56 0x39c067402f84f6 0xc2412889b0811f) (w 0x24e4cb827b1452 0x277205fc6d108e1 0x2fc4d8830f04ea 0x33e049827b1452)) (q (w 0xc54070cd3112bd 0x9ec51486d11362 0x28a419280e0828f 0xb7c29140e184f6) (w 0x566578803c82ab 0x33c500814708e1 0x141c35040938126 0x9ec36e8a28819f)))) (q (q (q (w 0x5761218a2a828f 0x23f41c78d0f0291 0x1b345118aff0392 0x218442f8b13151e) (w 0x57404983f90dba 0x1bfc6d8827b1452 0x7140ae414982ba 0x28aa0a4c149144e)) (q (w 0x1024385415d838a 0xf742d1873b0ba2 0x13fc1d38d86832f 0x271c00c82a7032e) (w 0x65e1ec83df07ba 0x9820dfc3d504ad 0x1d1c0cb870b072a 0x43a0cbc1971b62))) (q (q (w 0xe9c3268425035a 0x2ff409c410f8e8e 0x9340458019093e 0x2a5447c408b84a6) (w 0x312c0cb873b0be6 0x28aa09cc6ff1b62 0x48c35b81390016 0x17ca091c1391456)) (q (w 0x4e63a7872b179a 0x5720cbc56512bd 0x13bc00c41cb912e 0x1742109c2a1031a) (w 0x19444338bbf079a 0x1d1c0e58a270246 0x89e31286e91456 0x89c0d6888f04dd))))) (q (q (q (q (w 0x257a0d6c6e91456 0x6b40a3831f19ea 0x265c3748a2b0e8e 0x1c1c13d8a290292) (w 0x3ebc19c41ad8e8e 0x760d6801c844f 0xe244af41ad84ce 0xa9409380190252)) (q (w 0x176425b86810d06 0x18ac5e38c4b0d2e 0x2c5432883f91146 0x2c4c6608867177e) (w 0x9ec51486dd10c2 0x2c344412992f6 0x94602786b68487 0x4a451582430dbe))) (q (q (w 0x1b444d8825d1ad2 0x219c545873b0ca2 0x289c0d68a230dba 0x28a40a489970396) (w 0x74516812304f6 0x4a418485a88253 0x9ec514801d145a 0x378a00ec149132e)) (q (w 0x4a63758a2b072a 0x2894094870b0e05 0x48c39d85a30d06 0x1f1c6d8401d803a) (w 0x36ba091c01d04c2 0x7451681230e8e 0x1b544b18032803b 0x2b8c6db89b10dae)))) (q (q (q (w 0x744ee814710be 0x1d0c51686510b02 0x257a019c71f1b62 0xc944bd89970446) (w 0x9bc01983230636 0x1c7c51682611b62 0x744ee827b1452 0xcc116863a8067)) (q (w 0x1ff44ee40339b5e 0x218c13d8a29003a 0xcc634412390f6 0x1c4c6c482608067) (w 0x265c01a89c68253 0xcc3918a2c828f 0x52636a8a228067 0x1b7442f8ae3068a))) (q (q (w 0x1a3c13d8a29145a 0x72e2a18a00835b 0x28a418d899701c2 0x6b400e89dd04f6) (w 0x35046d840e18b02 0x38451386f1144a 0x28b41fa8a1109ce 0x742d187d11262)) (q (w 0x3860c683bb0066 0x36ba0d6c3e108d9 0x28b40d683ef1b12 0x2842111c0e1003a) (w 0x28a4111859f0a9a 0x3bdc511424384f6 0x14341d486cd12f6 0xfac4d8824313e2)))))))) (q (q (q (q (q (q (w 0x9ec51482230e42 0x28aa111c0e10776 0xd44cb802f029e 0x53e00e89dd138e) (w 0x1c841f583e71362 0x90e1118a2701c2 0x48e09183450515 0x28b42dc81ad1362)) (q (w 0x38404682230486 0x2362c083bb031a 0x27741e385810245 0xaac2cf8a2d003a) (w 0x167c0c18a2c81c3 0x271a091c0e10e86 0x48c4cb80351b12 0x386070801d13ba))) (q (q (w 0x2be27680af06d9 0x167c51680e11b5d 0x22a46f380cc81c3 0x113c3788a2518d2) (w 0x28ac04680330a3e 0x15344f886e90396 0x9ec51480e11422 0x28040c2895e8067)) (q (w 0x9ec51485430aa2 0x3e4291408d803a 0x2842091cd870326 0xcc51680e1011a) (w 0x3860178a2a811b 0x27744d88a27011a 0xcc1594183803a 0x18dc0ae40338306)))) (q (q (q (w 0x7140468a2a8307 0xddc01e40338066 0x2360e28a26807b 0x27744d88185805e) (w 0x3c9c43241ad803a 0x1bc42018a2506de 0x28b443484170ede 0x172c0c887310dba)) (q (w 0xcc0d68a2b0b9a 0x744ee89b1061e 0x36a0e2c27b1452 0x28a400e89dd061e) (w 0x21920e5c36f04f6 0x1bd44e38dd3026a 0x14c0d94223831e 0x82c102867f007a))) (q (q (w 0x100415282231262 0x140401985c90396 0x28ac434876f0a0e 0x1bc451285e104d2) (w 0x105c4d8830f0dba 0x28a400e89dd038a 0x8b40a7405384f6 0x28ac3788a2500a6)) (q (w 0x143451385e104d2 0x265a029c9b1038a 0x2d8c27a89c715f6 0x105c02980df1c52) (w 0x217c54786cd145a 0x178413486dd1456 0x27744d8830f0da6 0x14e13d8a29003a))))) (q (q (q (q (w 0x1c3c2e68625088d 0xde4202836f0322 0x26c41878033082e 0x2774157827b1452) (w 0x2efc3b78267003a 0x289c36e886710d2 0x26c4187803303da 0x9ec514801d13ba)) (q (w 0x6440c28a2a8323 0x26c4500805312f6 0x28aa029c01d13ba 0x61601981ed035a) (w 0x3e40a782810a41 0x28ac5168d870e62 0x257a07cc5e104d2 0x3ef4122899717f2))) (q (q (w 0x3e43788a25111e 0x28ac1dd86d31422 0x217c54785e104d2 0x26c41878a270dba) (w 0x9ec514801d13ba 0xfd40bf87f281f3 0x289438788811ba6 0x64c51683ef0de2)) (q (w 0x17841348a2b0066 0x14c0c280f9003a 0x64451540539402 0x14c2fd897b04d2) (w 0x572029c6d50bc2 0x53e01980f983da 0x28b43778d17138d 0x8ac14486bc82bb)))) (q (q (q (w 0x51a0bfc64717d2 0x1a140b280d7059a 0x10f43578996830b 0x28a40c28521049e) (w 0xddc066418584f6 0x61456f897a819b 0x1b445168657019a 0x744ee863f111e)) (q (w 0x616312827b1452 0x6140c8c0bf1455 0x5720c2c17f144e 0x9fc1398a2b0dd2) (w 0x5760bf81850c82 0x2194351839d028d 0x1b403480bf1456 0x198205fc01d13ba))) (q (q (w 0x1a2c48a81e7015e 0x13a429081c716d2 0x329c22988910436 0x2cac6e9839f04aa) (w 0x28b438786f5138e 0x57405f8193019a 0x1af2057c1911446 0x57405787030326)) (q (w 0x14c5118a01029e 0x170c2988a10815f 0x195c1aa837d05de 0x217c5478ae3082e) (w 0x27744d8830f0dba 0x33205fc27b1452 0x51e4548649049a 0x744ee812301c1)))))) (q (q (q (w 0x744d880bf145a 0x38407c8a2681c3 0xcc0298a23015e 0x4a451540539402) (w 0x672057ca27011a 0x76425a810b02a2 0xdbc6e9840305aa 0x21a43b78861162a)) (q (w 0x38642f8a8f09ea 0x34c290812508a9 0x11d46fc40f980d6 0x170c291853d1446) (w 0x38443280f9083a 0x330427a89c701be 0xcc2dd88a3006a 0x2c4c34782eb00a6))) (q (w 0xbc5158a8f10c2 0x2b8c3788a251402 0x2bc18786dd10be 0x277413d8a29078e) (w 0x33803a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,17047691390),(3,249),(4,319897662477796611213955866735391352799236),(5,139103993340097),(6,210472778704296257388619669508),(7,139650929770621),(8,113262785314974),(9,981874339568910491),(10,1769956437951479812),(12,13825851550),(13,15034138745),(14,123709689438298),(16,9372063014108469395582),(18,8892344063958369771673),(19,7416460412427028340857),(20,9335110964320407085237),(21,11806208974138999431207),(22,7261375016048990631702390764617732),(23,8043343428219233116215),(24,237708971168674597677161480196),(25,68010120705745664778625077),(26,981834201152577589),(27,15033884793),(28,4706088541220902511881684694409369),(29,2089179),(30,117111478722722),(31,112162870960277),(32,743160466217926712),(33,12396644407632502292552),(34,139101912670389),(36,222656339492894),(37,13423018121),(38,5111709495892877889917420393717910),(39,140204712665275),(40,8892235973167320187033),(41,1013429776415408212),(42,1116992775226982457),(47,220457316237342),(48,1139541013624791229),(49,70124486750212318741995656),(50,11363464596172608692259),(51,76473450290568017609162921),(55,13691617436),(56,96717644530288698027581469),(57,77380144857966262361792681),(58,9371810783939551117471),(61,224855362748446),(62,1744917),(63,38085258972482823352860702),(64,195720317820963),(65,130306423488667),(66,213860246470686),(67,15906545869),(68,9150639002940380889145),(69,8670884048183659610267),(70,1013429771315314778),(71,2089303612203420357026451801956356),(72,66524010586132),(73,119855156772921),(74,16913219770),(75,1139539912636825793),(76,1139539912032739484),(77,76171108344352201986302108),(78,23576045938032805247467550),(79,123159664599080),(80,117661972889721),(81,13020446739),(82,500955129352617456356292358765730758623236),(83,981868289771446362),(84,1878015339741216787),(85,215509513912350),(86,986399382089195682),(87,1013429771449532506),(88,873787398487720084),(90,17114595449),(94,140202766712922),(95,65893541538446553243246682),(97,10182981046451145187346),(98,873787398689071253),(99,4326845482936625256570873406601127445030658052),(100,959373384130699413),(101,72544183216958137814253624),(102,117111478648994),(103,9445746388368881098905),(104,596757225156414555084433989785),(108,626470204098517402523754987673),(109,1139527816330551352),(110,33618507613225018087701479954114147099096174018588),(112,4204034867085150900623163064228904492385796100),(113,7084369478403971285044),(117,10256632915856673923090),(118,10256777031044749778962),(119,574462515688425413388788842632),(120,76775645036595923336593464),(121,8301994212603360493704),(122,8301863596116719902856),(123,29017724957496355705962526),(124,76473229019716623132762265),(125,968380583385489559),(126,968380584794800279),(127,819744752983539863),(128,963877533245440151),(129,76775940166486703441641510),(130,1013428127551529110),(131,1053942926239678549),(134,51510039263269477034498124829424017412),(135,76472860044298904206246057),(136,13134568215973757943826),(137,1139539912972312762),(138,307038147393944822736010575876),(140,279798025736176287515788148740),(144,51510160957727098944520668512461955076),(146,9335110964320541302937),(147,188186230592479744849797677060),(149,11437260579666835709971),(153,123159933067354),(155,7859182273494592553113),(156,5172611207969868761600161622753467),(157,140754468643003),(159,873801142920011931),(160,7416352313939464470676),(162,986394983572717723),(163,8781708642109657432251),(164,119859049185370),(165,129758144454851),(169,11806208975238511067165),(170,117110673416357),(172,117111747158178),(173,9408911463508352622755),(175,3568249913653813016475691937403954669386301444),(176,12214837302),(181,8043649714231687520346),(182,15101018170),(183,1396146674501689375),(188,792376528217839109524144103450),(192,574468561166168297214259200153),(193,1085491219885629530),(201,140204713017569),(203,981868289771389001),(205,117111478648988),(207,71939794188739547437023390),(208,130306423758996),(211,968380583385440407),(216,864779649745649816),(217,41210773886070370195046334872392351908),(218,7158192487895150117023),(219,819747499278868537),(220,15033917536),(221,13872906412115916431444),(223,113262651236539),(225,129207314800794),(231,170982178824247),(232,11216124833512066236456),(235,10773132750418941878306),(236,13909137798541888380959),(238,25692219515670119061798916),(240,92367433187368),(241,102266796220470),(242,911231467481445165681302798340),(245,118779507625996565514174468),(247,9372081032906099392638),(248,12027664488512367419461),(252,10846928735012546469922),(253,10847144907794660253730),(254,2679077),(255,864783497633407033),(256,1747458785141817348),(259,139650460008539),(260,11437445232199427612719),(262,76775608017043274732101802),(263,1035927981531652258),(265,16040845503),(266,1144024264971591777),(267,9408979018605496377525),(268,123709018071191),(270,108207531811620038246768743),(271,981902374631850069),(272,1004423127654973561),(274,139652406165558),(275,71335294308874646770376860),(276,633895727164397243246023319712),(278,140754468823227),(279,881501563356358177856818610215),(280,123159531028601),(281,23576857594774246886965252),(282,1080994218402029740),(290,1139541013624955033),(291,111225344864155834132070433),(293,16913219767),(296,140204713001153),(300,122608902725799),(301,9335137992516583260341),(302,1612350795918270511),(303,544968544019193876),(304,17047437498),(306,1657386792661942317),(309,8892344075503443386521),(310,539800194514652266603022450712),(315,16711630906),(317,16711893082),(320,140754468511931),(322,1914091971288031279),(323,14093884489945752018975),(324,140204712927405),(327,981901275120279642),(328,574473698252265855907775398024),(330,4868370110340477774517897425895560),(331,1540314091997552710),(332,77380661366799778084012219),(334,864795044787560597),(337,140201558548671),(341,119861196570678),(344,117110069223576),(348,959377234502000809),(350,869298094726267039),(354,139653681774656),(358,1058449279075770522),(365,9298226471827102138524),(377,12080619572),(379,1139522868662984858),(381,16913219799),(390,9150269673678358126647),(392,130306423480475),(395,1148557008301555899),(405,846777347407716521),(418,115461271192207011437330494),(421,633897842784581568847011946656),(423,76775645059171101783130275),(426,4686017990756586233911),(432,846779545894019226),(441,1008922876978339894),(445,11363577187812761837597),(446,4464607518426269229111),(454,1135019818925662388),(456,1067459227311104173),(459,1085498367852109997),(467,139101912703165),(473,14228742341),(488,864791195288543289),(502,9445800424966601416864),(505,1135030265761988729),(507,7859218301742057169049),(518,1144031961552986197),(520,9372081002115880681535),(521,76169411041232688092758165),(522,1058472919582498986),(528,70125630596977421876273305),(536,1144019870952112191),(537,963886880973324346),(539,119860593516741),(543,959372836052836505),(549,11953868503918762827842),(563,12027664488512367419458),(569,8892344059559786389657),(577,732884986698327732906499579940),(578,1053965468308594809),(580,1008923427405570206),(589,1139539363686260863),(592,963877534856102039),(600,136355080093915),(606,9150512907099087233144),(607,1080981021040566393),(623,136354475966616),(630,927844889882189994),(632,1058448729051619482),(633,138553096568916),(634,11437274093764252966934),(637,1139542662825025693),(645,136353804779672),(648,1080978823360118984),(660,544968543952085028),(668,954869236425367636),(669,139103992774717),(688,136354475868312),(699,1080992565509857332),(712,100064014581814),(721,140202833862830),(724,140202363011126),(728,1013431975909269657),(734,594269254085536595229594140808),(736,9445746397714998403232),(737,63476924878059469701095522684021178423),(738,1139541563380555949),(751,10625756950164750401559),(758,1117020815391006889),(763,1058467972921122978),(772,12885426235),(773,60453559871700393809887412),(779,64382716354895829030830232),(788,123159665344712),(795,139104395993269),(798,70729097265501268687995034),(801,1008922877246775354),(804,1071985916682657962),(809,132507192058014),(814,2064618),(816,7010587002960048496790),(817,1612358492499927119),(818,14093884486097931083823),(820,1071986469458370723),(823,132507192090782),(827,13578415989046484197455),(835,11437553330685716389913),(838,1139540463197888700),(846,103366643802266),(848,1153045213625196697),(849,139104060276917),(851,1013431975908974745),(853,7084306395566346510356),(854,128654135779368),(859,1917114),(862,17047568602),(865,1139543212849717418),(879,140203773485214),(880,139650460221464),(894,139653413290086),(910,120409141239962),(918,16913399920),(922,1139543212647997621),(938,596759038582046463027678879880),(948,66527701696548),(951,3547457),(961,15975263202939601338387),(965,3514711),(966,3416379),(968,3186983),(970,2367765),(973,139653681234011),(978,140204713009345),(980,3219749),(995,140754468479163),(996,132507057873052),(1000,123710025162926),(1002,1013432526403297454),(1003,3449141),(1006,3547445),(1007,20871847992),(1009,3449143),(1011,3547447),(1013,1080969476370210990),(1014,8670974128423617978522),(1015,13208440776058034642985),(1022,206716306726967),(1024,959372836119945369),(1025,11363577186163292930067),(1027,959370087005331609),(1030,3187015),(1031,3252551),(1033,5152192607428449456281044767907860),(1038,3416405),(1041,112162871017627),(1042,8633941017688204460089),(1044,3187039),(1045,1058450378587398298),(1047,76473265913203121821540508),(1050,3449189),(1053,1144030867007455301),(1055,3449191),(1060,128657289723958),(1068,128657088569428),(1073,3449209),(1074,139103993036956),(1077,9371999958209550753903),(1078,140199812841524),(1079,7158151941202637955222),(1083,1080980466922553441),(1088,1062978720179380399),(1093,130305551278274),(1094,1139541013624758459),(1095,139104127639708),(1098,130305752391836),(1099,16980517057),(1102,139104396091548),(1108,1071985916682657955),(1110,8892402629444485013660),(1115,140754468823233),(1121,1058466322244468931),(1122,13624737989),(1126,12080996517),(1134,1144042955796766823),(1138,136354475983000),(1154,1135024764043100281),(1162,810737553594581141),(1172,113262516822174),(1179,66527701671977),(1180,100065961246871),(1186,17047716026),(1190,131405465313438),(1193,819754098429468729),(1198,1053965471529771114),(1201,1144046262788341919),(1236,138554573168797),(1263,1612349146651091011),(1270,1116998272919437369),(1271,140204644991030),(1289,96718234826095758131191840),(1303,139654889652278),(1324,136354475983060),(1326,1035932929870848162),(1328,963880283634868278),(1341,11437445230550160171049),(1342,1148524020402397338),(1343,130304208838818),(1346,1144037459111125017),(1347,1058448727910678691),(1348,111063829340231),(1349,3481959),(1351,3383607),(1352,1697891148137685030),(1353,11437373174605591011353),(1357,129758144454863),(1361,11437373172956122243097),(1362,1139522868058890388),(1363,122608164495519),(1365,138550679953462),(1366,8707921669113622519971),(1371,17114595540),(1375,139104395993276),(1379,1071985917487964323),(1381,13209003790334295916614),(1382,140754468577483),(1386,195724143730801),(1387,9408852905719489896608),(1391,4464621033075992174633),(1393,3383679),(1402,3481897),(1404,544996034964029478),(1408,9371950397727291392174),(1411,544992184458739750),(1415,14295867593),(1417,3416421),(1418,3416373),(1423,1612358493171146790),(1424,1612358493171146822),(1426,14093884491595690663998),(1429,139104060137653),(1431,1612349146651091017),(1439,8301904120816382165128),(1446,13577312605488443564073),(1447,11806208973589176557600),(1450,11806208971939237896224),(1452,195720318197837),(1454,16980082797),(1455,14295851208),(1456,139104396083425),(1457,11437274092115052650518),(1460,927846539149631651),(1464,13577312605488510672937),(1470,1612349146650828835),(1475,1612349146650828841),(1481,71637525768281353465749659),(1490,139654889635892),(1492,64684320570944889677881480),(1495,206716306726965),(1498,11437526295343385714710),(1500,13577312604387119996969),(1501,23892369573),(1503,3481969),(1505,1080994218401947820),(1506,8301940156211544694937),(1509,1387144423116546093),(1513,128656686538949),(1514,4058770141606545268804),(1516,17113743446),(1520,11437274092115052650534),(1524,131957302050973),(1526,139654889898068),(1527,1396176911138742319),(1528,886461786363329514319882158127),(1536,136353804877976),(1540,633893007081312119729128022171),(1543,1058450378654703779),(1544,128657088274516),(1565,117661167190137),(1572,1116998272918429749),(1574,1035950524204638402),(1575,122609439637699),(1580,131403384914083),(1581,819747501359702073),(1586,873787398823288983),(1588,14631256191),(1591,864790095776915513),(1596,9445877019141320032320),(1600,76775645045663053291045066),(1602,13577312605486631624745),(1603,1878118146360385572),(1604,1116998264529788969),(1608,4464404832252842123284),(1609,112162871140533),(1610,128657827389637),(1611,1603340845535633449),(1613,1144030862041358433),(1614,1657386792662081613),(1618,11363577191111296720925),(1619,1062978718233223331),(1630,139650056806452),(1632,195720653479981),(1636,1144050659828088958),(1638,9408852909567780593817),(1643,9482765964655509110838),(1644,98966449619093),(1648,1053954476615459010),(1649,1053947873505157184),(1660,954870333856481429),(1662,1744965),(1666,1693492015000420408),(1668,11363464596172608577555),(1670,88255385108873683681992741),(1673,15033426016),(1677,9445746390017544257688),(1687,70126184003807081819349128),(1688,14295670937),(1695,1067456478330593434),(1698,102266661724212),(1704,77379554359468630516039833),(1710,128654940790836),(1712,911217564834510601242796285999),(1713,14093884491595019575358),(1714,128657222787158),(1715,1139516821349032106),(1716,544996034964021289),(1717,11806208975238511042597),(1727,4169459615448154292292),(1730,792358093870198121375482757176),(1731,140204712927420),(1732,139104395993275),(1734,139100771754093),(1735,129207516225731),(1738,139650057068596),(1739,139653681676340),(1743,140754468823221),(1751,16913219711),(1752,17047716058),(1755,14093884489946221781047),(1756,1139541563380416668),(1759,103915929772194),(1760,9335137999664885350570),(1761,1603450795893104685),(1764,9297969753449839927404),(1765,614082641869839596455638401188),(1767,128657222492246),(1769,139101912670395),(1770,112163139592379),(1771,11806641322452408827960),(1772,13872915412714007478337),(1774,139104396075233),(1777,14631256171),(1778,864791194214801465),(1779,1139539911093215405),(1781,55617340003330373889319048),(1792,131406606360739),(1799,1053958869561057377),(1802,140204713058485),(1807,1153045213423902880),(1810,24093073464),(1814,102815747006615),(1821,8670956115124821647541),(1827,139104060276923),(1830,139653681938516),(1834,76776124715054914449703099),(1838,128658296528998),(1847,1008922877649428544),(1848,136354475983048),(1851,129758144225455),(1854,8707921651519423094949),(1858,131957099847792),(1859,628946084140091075087777603652),(1862,860290344910356643),(1863,1693459025222631545),(1864,41210124826677110246101892497390469272),(1868,1053958874460004458),(1870,1135024768069632121),(1871,1135030265627771001),(1875,15704998015),(1879,117661166936149),(1883,9371765743541136859193),(1892,139654621249656),(1895,1144031966519083129),(1896,13873095594086592053374),(1900,139654890193016),(1909,9298122893429356421191),(1915,544992183921860649),(1919,66527701794872),(1923,1144037464882528377),(1925,1062978718233223341),(1931,1080992568865448047),(1935,7822239241349198676025),(1936,7379517383580169338937),(1937,129207717552335),(1938,1135006073419169829),(1941,122608030015637),(1952,8781713157804248031390),(1954,128655075303478),(1958,1035945570160394325),(1959,9371810779537410564153),(1963,779216205366214819),(1970,131953878622320),(1974,1080981572541161584),(1977,873798943896707223),(1982,123709756727498),(1985,113811936993429),(1996,963886881375723584),(1997,116560715833428),(1999,954873084648562746),(2003,105563922063512),(2009,105565397893184),(2011,123153826127957),(2012,1071985918628880557),(2013,118211727753270),(2014,14295670941),(2016,77379554359467530467483801),(2020,6247710084803767866956607194988583),(2021,842274297536159913),(2028,954852741670437013),(2029,671102868958674997),(2035,1143997876692525153),(2039,1144024264971591765)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2176902 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28040198fbd132d 0x223c5958c688217 0x289401989970216 0x2bc0178a2b0de2) (w 0x65a019c01d13ba 0x9ec514839b100e 0xcc4d8805313e2 0x1bd44e38a011456)) (q (w 0x74c2418bb8815f 0x2842085c2af192e 0x26c432b8b2f0dae 0x2a2c6c48a270066) (w 0x265c18d86dd10ce 0x277402989f1015e 0x271c13d8a29003a 0x26c40a48a2b0dea))) (q (q (w 0x16a2019c6e90066 0x744ee8a2b005e 0x1ada017c033145a 0x361c10b80538736) (w 0xbc04640af8326 0x28b4057802f9456 0x4ec4e341238066 0x744ee8731006a)) (q (w 0x265c5008033145a 0x28aa017c02f0246 0xd44e3808d1b12 0xce00e89dd144e) (w 0x289c0198183132d 0x9ec10f8a288067 0x236369802f805e 0x48e0e48d8d0bb5)))) (q (q (q (w 0xbac04680bf1445 0xaac516801d0066 0x7601786cf005e 0x28a4017c6d30035) (w 0x4da019c01d04f6 0x25ec4cb83a503b6 0xc4c18489dd12be 0x9ec514830f062a)) (q (w 0x2f600e80bc811b 0x2fe05e825504c1 0x20ac4b1839f0025 0x1a3c63488a9181e) (w 0x2341554129945a 0x28a400e86dd0036 0x10dc28f408d84f6 0x18e4310861d09d2))) (q (q (w 0xcc0948a27026f 0x25405fc0bf017a 0x119456a80088253 0x178c4ef8169144e) (w 0x194436f866d0bca 0x28444d881291152 0x5c45186cf0da2 0x219c54588611626)) (q (w 0x2fc51580930dba 0x9ec51480331446 0x14f2049c0bf1b62 0xa406c845d01fe) (w 0x1d64590858107ae 0x1b6409b8a27068a 0x28b404983bb003a 0x219c545822d04aa))))) (q (q (q (q (w 0x984046885f15c6 0xa613d80331446 0xf8c3ac866f0d85 0x954116802907a6) (w 0x9ec00e809304c2 0x9b2014c0bd1b62 0x9ec514855f0ac6 0x5aa046c01d1442)) (q (w 0x92c00e8a21074a 0x74099408d811a 0x1b7418482aa8127 0x9ec514808d132e) (w 0x24c0898a2a817f 0x1af207fcde3144a 0x24c51580ff009e 0x37c5da89b08227))) (q (q (w 0x160438a853d0dae 0x185a094c27b1452 0x2a3c09483450776 0x36405f885f15c6) (w 0x28b444b808d132e 0x28ac04b80ff009e 0x117400d81130126 0x9ec514801d0bc6)) (q (w 0x289c0278a2d0cae 0x24c51580ff112e 0x219c05f801a811b 0x28a400e808d1516) (w 0x49c052408d84f6 0x2884046828e814b 0x23613d8a29003a 0xce04680331445)))) (q (q (q (w 0x28a40198baf13b9 0x34c4053408d84f6 0x9ec514801d1442 0x176c5aa81dc814f) (w 0x2884053828e817f 0x29e13d8a29003a 0x24416981570401 0x2f2a048c1d3126e)) (q (w 0x5ec24440ff8636 0x3240d381410162 0x74c4bd86010842 0x8b40148759190e) (w 0x6c50089f112be 0x1af42aa855f0ac6 0x2344e38861017a 0x29c4cb80350636))) (q (q (w 0xcc4ee80931456 0x9ec514801d1442 0x160028a54803b 0x8ca014c27713a1) (w 0xc0c2038a1306fe 0x1bcc00e40338232 0x13bc27185cc806b 0x24e0f580aa811b)) (q (w 0x2f2053c2290695 0x14ec07841138076 0x2cc069843d04be 0x295c00285230a3e) (w 0x3adc4d2868f12da 0x25b400286d71a62 0x4a636e8004824f 0x2274099c36f0e1d)))))) (q (q (q (q (q (w 0x148c05980d305aa 0x26940948861162a 0x25b4002830f1a62 0x49c528889713d6) (w 0x344a093c22514ae 0x14542aa8e9d1efa 0x1c01d8a5714a6 0x157c22789fa826f)) (q (w 0x3df429b8a371186 0x52600384ad14a6 0xcdc31180ef0529 0x94c2f68203008e) (w 0x3c8c3ea89fb1b92 0x4041f9854d1a62 0x28340a48a1d0942 0x12b40a18a53026e))) (q (q (w 0x52c3e486250bee 0xec4a2813d028a 0x10f410e40ef800e 0x219c5898a8b0bb2) (w 0x12b42b8410190c2 0x25143f680ac8293 0x283a0a7c5730076 0x5760028157881a)) (q (w 0x18641b682130ad9 0x53e01d8945029e 0x268c529836f1fb5 0x1f7c27a416b800e) (w 0x1c52980b101be 0x3a34580856c82ff 0x60e01d89451056 0x60e0c181c90a51)))) (q (q (q (w 0x10444dd816b02fe 0x268c529836f0076 0x2da20b5c00713d2 0x5fe563882b0956) (w 0x294c7b980fd1209 0xec4a2814f02fe 0xf8c0cf40fd800e 0x59420982db06b6)) (q (w 0x13c40bf80fd0162 0x53c01d894502d6 0x129456380ac82d7 0x53c01d89451baa) (w 0x129404d80ac830b 0x5ac04dcc930732 0xec0c2814f128a 0x5fc07e886e815b))) (q (q (w 0xc3c4b589a31376 0x27a405683250636 0xec4a28a53030a 0x3a056c007029e) (w 0x9fc30e40fd8076 0x21a4768416b849a 0xdb41dd84f50fce 0x37c0c5801904a6)) (q (w 0x5ac03781650162 0x1ba44d289eb02c2 0x1c0e185f70076 0x6340c5804c82d7) (w 0x70c0b584f10032 0x1ba407e838d0bee 0xec4a2814f015a 0x5fc0c18160809b))))) (q (q (q (q (w 0x141b789a5009a 0x53c05686e901fa 0x3f404d803b128a 0xec4a280ad0dd2) (w 0xec4a2871d029e 0x147c110404d8292 0x26e037814b0996 0x1ba409b851f1419)) (q (w 0x52c2658ed90136 0x13409e806f095a 0x15ac003803b128a 0x1ba409b409b895a) (w 0xec76c822117da 0xc2451740ad800e 0x253471d82ff174a 0x1b47dc84ef0426))) (q (q (w 0x50c36e809b0602 0x294c00b85f701de 0x1c01d8945009a 0x94c20a8a4081df) (w 0x313c22e80111642 0x2a2c2ec843d0876 0x3bc43088671626 0x52c31287c90e5a)) (q (w 0x50c09e86e90bee 0x251402684ad002e 0x132c54440118076 0x404545806f0bc6) (w 0x3be31284ad10ce 0x3d3c4de827f0655 0x3bc36e87fd0136 0x290c3288adf03c2)))) (q (q (q (w 0x27ac12984150c46 0x1cb40f7800f0faa 0x4f40a586250f92 0x25140268a57095a) (w 0xec00880050ace 0x3b62007cd8f000e 0x39f462c4011800e 0x2ab454d806f0032)) (q (w 0x9fc04180ac8137 0x184c2b58e01181e 0x3c0a2813d0136 0x13401d89450286) (w 0x6fc5b483f48137 0x19243348b930956 0x51412a809b0c46 0x25140268143001e))) (q (q (w 0x7a4543400f8076 0x2a3c2ed82ed0392 0x1ff4430885f1626 0x27a418783bb0c4a) (w 0xf6400e86ed14a6 0x1c0078db1012a 0x56c4dd88a90cd2 0x7437680951b62)) (q (w 0x2a443fe404d801e 0x30241b3409b861e 0xf641c982c70272 0x1cdc14c40ad8e72) (w 0x27e04f8a5281df 0x1b3c003801d0dda 0x2546d880ef81de 0x39c04940fd801e))))))) (q (q (q (q (q (q (w 0x133c3678a1d01d2 0x3f41f383e90032 0x176c2ec82ef1ad6 0x7d45898a8f0ede) (w 0x218442f886903ee 0x27a418787fd0136 0x36c477b8987015a 0x53431288b9012a)) (q (w 0x294c52089bb0f92 0x1c007801d0dda 0x27e003809e8127 0xeec07740ad8d9e) (w 0x39e00780951b62 0x213c17881750091 0x13641468667151e 0x1b745838af910be))) (q (q (w 0x24c073831303e6 0x294c6d7860f1482 0x7437689bb0d1e 0x36c43668007001e) (w 0x3c6d886d1001e 0x5041c08dd68127 0x3743d380c91a1a 0x110404289fb141a)) (q (w 0x15344b5842f0886 0x22e4551810d01d2 0x218458985d90136 0x35ac4338bbf1ac2) (w 0x37c3b488690ede 0x1ff442f8a8f05de 0x294c77b8987061e 0x2b7c0fd40dd800e)))) (q (q (q (w 0x374024807f0f6a 0xbbc17d8a1d01d2 0x6f45df8a8f1ac2 0x1da404d886710be) (w 0x27a4267830f0ffa 0xf9c1f483d90032 0x36c46d7860f0776 0x294c396804d012a)) (q (w 0x1c007801d0dda 0x51c2a184f280ff 0x743768a53012a 0x15344fd8007001e) (w 0x24c4dd807f14a6 0x743768a1d0c4a 0x36c43678007001e 0x3c6d886d1001e))) (q (q (w 0x24e06280b080ff 0x1c00e86ed1a09 0x37c049896a8163 0x28740e782ef1546) (w 0x127c18782270d9e 0xf6400c89e90952 0x26ec52983bb07d2 0x743768db10da2)) (q (w 0x13430d808b04a6 0x1fc30e800f012a 0x51c74e404d800e 0x2874529854d13f6) (w 0x36c402686cf012a 0x1c007801d0dda 0x27a453e89a2809b 0x27203fc30f0612))))) (q (q (q (q (w 0x3bac23281b305d6 0x3c940e986cf143a 0xb4c0328acb17e2 0x7a458a8a8b0ede) (w 0x2be4430886710d2 0x268c6df831b175e 0x375464989e90fd6 0x1a0c328809506de)) (q (w 0x19b439686df02d2 0x36c433d8a4114a6 0x5c007801d0dda 0xd9400384a3009a) (w 0x25436f83e90c32 0x3760078db1009a 0x2c2073ce251595 0x19445658a8b10ce))) (q (q (w 0x1bb46d8804d0cf6 0x10ea074c00f003a 0x3be0748eeb089a 0x19ec5208a530612) (w 0x743768db1009a 0x290207ec007001e 0x36c4026867b01de 0x3be007801d0dda)) (q (w 0x2004013873b0c51 0xc544f4896b084e 0x268c0778301061e 0x1bc36889bb01fa) (w 0xd9c09a817b0d9e 0x25436f83e914a6 0x743768db1009a 0x294a07ec007001e)))) (q (q (q (w 0x2544f7800700fe 0x3c00e86ed1b62 0x7437689ee80ff 0x6a080c00f1b62) (w 0x13452986df0b4a 0x3c00e86ed1b62 0x3bc037410d800e 0x1b3c086818f02c6)) (q (w 0x25402686df07d2 0x10ea086c00f1b62 0x4de6ea873b0b82 0x13436f84c70431) (w 0x4e621d800f1b62 0x8e411d811b1d21 0x4e464988cd0366 0xbac10781370fd6))) (q (q (w 0x35a44c38683002e 0x1b7c06e818b02fa 0x2904328866d012a 0x294c6d8804d0cf6) (w 0x1c007801d0dda 0x4040868d69015a 0x3c2c07e835f00fe 0x25432880dd0c42)) (q (w 0x13433d8a4114a6 0x3c00e86ed1b62 0x974016407f800e 0x319407d8904815b) (w 0x294c36f8e2d04aa 0x743768db1009a 0x376003800f012a 0x22e450e8e250159)))))) (q (q (q (q (q (w 0x1cb436f81690ca2 0x19ec5208a530cda 0x743768db1009a 0x1b3c07dc007001e) (w 0x1b7c1f4882b0146 0x3c04a8db1009a 0x3a42478eea821b 0x89c21b84c10a7a)) (q (w 0x61c09f8135194e 0x1a0436f8101021a 0x36c4026867b1482 0x3c04a801d0dda) (w 0x268a06ec07f01ba 0xc3c18489e9071e 0x46e36889bb021b 0x1bb46d88a5301ba))) (q (q (w 0x1c0078095003a 0x37460781b481bb 0x13436f83e900fe 0x1fe0078db1012a) (w 0x109c39d88011d3d 0xc544f489a312d6 0x294c180830f0612 0x1b444dd80e9000e)) (q (w 0x1bb422e836702f6 0x13436f83e9003a 0x3760078db1012a 0x294c328845d01cd) (w 0x1bb46d8804d0cf6 0x46c003800f003a 0x36c4529809501ba 0x1c007801d0dda)))) (q (q (q (w 0x1c0868a5281bb 0x7437689ef01cf 0x4360078db1012a 0x34244b581a50281) (w 0x2e4054411b8166 0x80411781310896 0x1e9c021869504ca 0x1ec042880b1036)) (q (w 0x2b4047846508c6 0x1ee58981f703ea 0x7545df8a8b0149 0x14a443381f7016e) (w 0x3ec36e8af904be 0x37541c784b51346 0x294c45c809507f2 0x290436f81690ca2))) (q (q (w 0x19ec30382110e5a 0x434080836f0cda 0x1bb46d886cf009a 0x23e003800f003a) (w 0x97c08d80c70371 0x5a445c809501fe 0xdbc30386050dbe 0x29043288af903ee)) (q (w 0x218458a81010cf6 0x294c36e8867177e 0x19b4396801d0dda 0x4340078db1009a) (w 0x152403d40a5800e 0x2944d18c93096a 0x2efc545802d010a 0x218443381f708ca))))) (q (q (q (q (w 0x27a436e8af906fa 0x2543678a1d011e 0x1b7c0b486511172 0x1bb45208a530e5a) (w 0x19ec302847f003a 0x3c6d8804d0cda 0x37403f810d0202 0x173c04f402d800e)) (q (w 0x1bb46d886cf0e32 0x844026800f003a 0x1b7c0be818b0c0e 0x36c4026867b0cda) (w 0x1fc0168007001e 0x186407e402d81ba 0x1b7c1f48365049a 0x36c402680dd012a))) (q (q (w 0x303c0da802d001e 0x13436f83e9005a 0xb600780951b62 0x184c06e86cf01dd) (w 0x19b44d4827f00de 0xd9436889bb01ce 0x1b7c1f4802d0c2a 0x743768db1009a)) (q (w 0x2203dc00f012a 0x2a2c2ed85e50392 0x2c443088671626 0x3ec074800108ca) (w 0x39c03d853d143a 0xdb40c386d11376 0x189430a83651c5a 0x5a432888b9005a)))) (q (q (q (w 0x290404a86df07d2 0x1bb46d8804d0cf6 0x197406e800f003a 0x26e418689e68003) (w 0x181a004c0071bca 0x1c302400f800e 0x1360038a3e805b 0x268203dc00712d1)) (q (w 0x1c505407f800e 0x2560038a58811f 0x27e204fc0071435 0x1c52640a5800e) (w 0x2b600389b88153 0x291a058c00706a5 0x1c3ac40b7800e 0x31e00389e68173))) (q (q (w 0x28d206ec0071169 0x1c4c240e7800e 0x3be00388e481d3 0x322207dc0070ac1) (w 0x1c72a40fd800e 0x4060038e7081ff 0x3b22086c0071991 0x1c6e5411b800e)) (q (w 0x4d60038c008263 0x12c209bc0071891 0x1c25e4139800e 0x50600384de827f) (w 0x820a3c0070a15 0x1c0814021800e 0x15600380548207 0x2220a4c00713d9)))))))) (q (q (q (q (q (q (q (w 0x69c0494007800e 0x24e37a80288113 0x39720a5c6f1016d 0x720a7cf1715f2) (w 0x1b540a4415b8ae6 0x6c36b814882c3 0x5ae30489be82d3 0x720bac6d113d5)) (q (w 0x1bdc05e417b8ad6 0x4e401a403b8076 0x3dca01ac293047e 0x34c227819b1eae) (w 0x27642de85230a3e 0x3d3c01a82ff0a86 0x11c0b083010da2 0x255c36b89db0406))) (q (q (w 0x524637898f063e 0x2f66cf8000806b 0x1209cca610159 0x3adc002417d9e9e) (w 0x60e7cf802882ff 0x23a0c2c95d016d 0x3c8405241879e3e 0x63641280b68317)) (q (w 0x31a0c7c6430051 0x95404541919f32 0x8e01181dc8117 0x1d2068c5fb01a1) (w 0x7c0064075857a 0x7e7438004801b 0x120cbc1bb011d 0x15c0f2419d9d9e)))) (q (q (q (w 0x67e252801c80af 0x720d2c4ad0039 0x12ac00e41a78b4e 0x6ce2ca801c835b) (w 0x720dac5970039 0x16ac00e41b98b36 0x50e0a1801c8377 0x7209ec13d0039)) (q (w 0x15b400e4145828a 0x762b8801c8387 0x2a92009c5670025 0x16402b41c580da) (w 0x16f46e984ec80af 0x11c24885070a02 0x52436b819080b3 0x1bc412289e2838f))) (q (q (w 0xc5c6e989eb0e1e 0x3cc30489bf0002 0x31bc023816908ba 0x71c4c7831f12ae) (w 0x71e379817a81e7 0x139462681cb82ea 0x14ac280849108d2 0x23746bf89e2839f)) (q (w 0x5d20e9c113035a 0x72a0bac1d30de6 0x27844f281750b46 0x71c37981b48397) (w 0x27940ba81cb13d6 0x640e7843d13c2 0xd47d9804701ea 0x5840b4830101e6))))) (q (q (q (q (w 0xc7c4ab8c6f0292 0x15344ed4035931e 0x52401a89d70dae 0x3ce2958190806b) (w 0x313407986a70301 0x942868d2f08d2 0x15344eb8601008e 0xc7c4ab80350a56)) (q (w 0x5246378161131e 0xd60a48fb302d2 0x3ce34b84b90d31 0x6dc056830b01d1) (w 0xc046a8895282c3 0x1cec1ee82bb02eb 0x11cc02a418180aa 0x357408941b792a6))) (q (q (w 0x35140008731045a 0x152443641c78226 0x71e03f81c71332 0x2da0e5cce313c9) (w 0x65411941cf8076 0x1bc400241958332 0x74e0a580048333 0x32545e98f830385)) (q (w 0x5ec795801c83ab 0x6ec0d3801883bb 0x2dc0e7819883c3 0x79e1b8802883cb) (w 0x1ea0f5c43919c1 0x6d42e641ed860e 0x7ce37c802883df 0x70a0fbc62516c1)))) (q (q (q (w 0x391c25f41fb828a 0x82e09e801c840b 0x9ac012825900a1 0x254c02a8149036e) (w 0x2aac3a385d2804b 0xaec0bf823f090e 0x14dc00c89290546 0x2cfc0c48ba908de)) (q (w 0x11c1808149035e 0x1d1c05341b780aa 0x8fc11b803f1556 0xaec0bf8929007f) (w 0x141c28080190546 0x29e02a81490602 0xaec3a38e1f007d 0x16743e88aab1252))) (q (q (w 0x2b5c24885b102fe 0x6245d481b7014e 0x5240d7812d167e 0xfe1808055008e) (w 0x6bc55587470ba9 0x6042d18ccc814f 0x5fa0c0c9530292 0x254c0a48181014e)) (q (w 0x141c0878a2e814f 0x29c1808025007e 0x1c4c02a8149015a 0x5946ea83b68303) (w 0x1cec0ba84270582 0x141c0878181137a 0x94053812d007e 0x2b40a48301035e)))))) (q (q (q (q (q (w 0x1a012c055008e 0x5243d2803f8dee 0x61a053c0010226 0x68c329410f8aaa) (w 0x19c216807314ba 0x70434783f919ae 0x11c16386010482 0xd940f1406780a2)) (q (w 0x140c0688a5d1376 0x180412081c10eaa 0x19c0288047058e 0xe433980d080cf) (w 0x14430082c7053e 0x233453f80668073 0x9040e080631b7e 0x18040288047058e))) (q (q (w 0x2b44a980390602 0x1a01cc14900aa 0x9400d40518de2 0x26ca031c0ad12a6) (w 0x2b44a98025021e 0x9406c8f44804b 0x18c0a4817f145e 0xe405380ad12a6)) (q (w 0x4e43e885ce804b 0x1bec37a85908073 0x5241ca8063934e 0x157c4d940678002) (w 0x1ce05680250316 0x1d1c7e082bb0071 0x19c01280550002 0x254c0a48073035e)))) (q (q (q (w 0x4f40e14025815a 0x3140d2801c8073 0x15609e82cd02ce 0x32f2033c1c71b29) (w 0x1544c64073838e 0x1840d4806700e6 0x941848149111e 0x9418481c71b2e)) (q (w 0x6a402a40678002 0x2dc014888f00c2 0x4437886f50de6 0x460bf80670292) (w 0xf64039c6fb0051 0x223c03081a9084e 0x4408980010e66 0xfc03383010292))) (q (q (w 0x1fa008c0110226 0xfe012895303da 0xc2417940118022 0xe543874061804a) (w 0x1bd44c680611346 0x71c4d280110292 0x1ba012c0250612 0x186c1cb8061833e)) (q (w 0x186030861a80cf 0x31600887090001 0x52406283950125 0x94053817f0002) (w 0x52404b8050818b 0x1442a9818680a3 0x524062874701ce 0x5fc0008025014a))))) (q (q (q (q (w 0x141c1d34051814e 0x25e3a3868d0d42 0x1c386839503e5 0x5240088025116e) (w 0x25c07f811a800f 0xfc02880110e66 0x40128149000e 0x460d2861a800f)) (q (w 0x52400388970001 0x444568144800f 0x6b40bd403f827a 0x70c566882280a3) (w 0x1c1c385827f02f6 0x2e409d84be812f 0xbc78b40a78e26 0x1c5c25f813d10ca))) (q (q (w 0x3bfa017c6f30386 0x24e408b83f7004a 0x14f4291843d0dae 0x1bc425f8a170a3e) (w 0x31626281eb0c4a 0x314432813d097d 0x31638781c302f6 0x314068cb5f02f5)) (q (w 0x31637985810b0e 0xbda07fc6f10309 0x4f410584e7037e 0x43e38788650c7e) (w 0x45e00e889506d1 0x1c3c08b83111acd 0x6fc0d3801a825b 0x12fc0878be9025a)))) (q (q (q (w 0x29c38780c5005e 0xe5425f402f8de6 0x1c3a017c0a7005e 0x192c037852302ca) (w 0x30e09580c2814f 0x273459582d50aed 0x1894387836f0dea 0x79436e8861162a)) (q (w 0x130c28f40c583ee 0x4ae2918cd9003a 0x2caa096cd310011 0x77400e8fcb0106) (w 0xc84074851f118a 0xc0429180d500f6 0x4e600286f3018e 0x4e209dc3ab0655))) (q (q (w 0x11209cc12d0da2 0xb8c0a4c52708a6 0x59c06b819a82cf 0x4e409683010276) (w 0x3540a488068277 0x4ec074832100f6 0x356063812d0272 0x4e6025802d0481)) (q (w 0x35c03781df03fd 0x11440382e305c2 0x4ee06a812d0602 0xb840ff81db02b1) (w 0x3540968301100e 0x5560aa81498276 0x4e411e82030fd5 0x18dc36a804b005a))))))) (q (q (q (q (q (q (w 0x3540ff819b0292 0x1ac0368301025a 0x67209cc1550276 0x34c409c41498de6) (w 0x1b84192816a8273 0x2e206ac0d51a62 0xe6c595870b113a 0x35409d813900d6)) (q (w 0x3563378dc080d7 0x1ae09686d100d5 0x79431c8b2b0125 0x2f62096ce15000a) (w 0x2e4073807b0a96 0x34c409681e51b3e 0x258c0d8808c81cf 0x231430d86d3069e))) (q (q (w 0x772046c51f02b2 0xe6c02286f3033e 0x1429180d710ca 0x7946cf80e70e62) (w 0x4b605c870a81cf 0x219209cc6f30009 0x34c407d413b9f7a 0x8ec0f4814e82ab)) (q (w 0x9e43698131005a 0x1c3c04380a704fa 0x34c412d804b00d6 0x147c21e80f101ce) (w 0x39c035815504b6 0x21c6988146810f 0x21c4038146810f 0x402043c0870dae)))) (q (q (q (w 0x21c36780871b0e 0x1bcc3cd40878276 0x147c21e80ca8263 0x32e03580e71b12) (w 0x3e9c009850103dd 0x9241b0807509da 0x7740ea851e8277 0x32e06586b6829f)) (q (w 0x3ba0aac89d0e1d 0x55409640cb8196 0x24e40828bd2825b 0x53c09d836102f6) (w 0x147c587806f0366 0xd8403a8012820b 0x1bcc08240138492 0x147c01e843d01e2))) (q (q (w 0x32c073806b04b6 0x4b201ec0d7010e 0x70a01ec03d01ae 0x148a03ac01d192a) (w 0x2d201ecd31007a 0xf6073803d1b0e 0x149c21e804105cd 0x1c3c31280e700d6)) (q (w 0xf601e886501ae 0x1064ea8a93143d 0xf2035c14f0a45 0x1044de405380a6) (w 0x232020c9eb12da 0xe6c0a38523053a 0x3774022863f075a 0x114587803d00a6))))) (q (q (q (q (w 0x11458780fb007a 0x2c3c07d80af007a 0x3c201ec03d008a 0x34c401e40458de6) (w 0x6cc66c81c2807b 0x4ac6e940538a46 0x2365af820a810f 0x51a057c4bf0081)) (q (w 0x97a065c03d00a6 0x39e38780d786de 0x2622082cc9113a9 0x27ac4fe8a510216) (w 0xb414880e30de6 0x222c00b8a7f0da6 0x2c4003870f0c4a 0x5e01e851f0096))) (q (q (w 0xb414886ab01c5 0x59448a8dbf0da6 0x2efc57a801706de 0x3a3c43088671626) (w 0x2cc025803d0162 0x5e06581470a46 0x51c016c6f300a5 0x5e01e8017000a)) (q (w 0x12e6ee8d890d6d 0x336403a4017802e 0x4c403ac51f0a46 0x21c34e40b1807a) (w 0x6b40dc8019015e 0x148c66c801d0386 0x2be54780b1007a 0x219416680690199)))) (q (q (q (w 0xe7448a80cc80d3 0x1a666c806902ca 0x3a3c42f86f3015d 0x1040348522815f) (w 0x3a3c42f8a8f015e 0x1060588017007a 0x374c0538d3f0e1d 0x10f40038044815f)) (q (w 0x27aa022c03d0a3e 0x1a437989a5020a 0x148c02980b3008a 0x5c01e80070082) (w 0x1a40f382d48083 0x1bc405b85230166 0x1ec34387e1162a 0xb404f404580fe))) (q (q (w 0x31c0568005008a 0x5c01e80070082 0x17540b18abe805b 0xb43a1850d1a36) (w 0x3142ec4017802e 0x147c059843d0de2 0xb601e80070a46 0xb400fccfd003d)) (q (w 0x1c36e88611626 0x329c064402d807a 0x1bcc020c19f0a46 0x494432888f1ba6) (w 0x5c25f804581f2 0x1f412f4053805a 0x2c607c886506de 0x5442ef87950185)))))) (q (q (q (q (q (w 0x13d41b88b4f04be 0x26f4058843113aa 0x1dbc02989a513d6 0x1b7442f8869151e) (w 0xf400385bb0a2a 0xb601680170212 0xebc13888c50c41 0x52c022809280a7)) (q (w 0xb60168017000a 0x116432888f00a5 0x36a016c04b0059 0xb40038b0f1ba6) (w 0x1bcc0354053807a 0x223c102405380a6 0x14c2918b0f01a6 0x391a029c017005a))) (q (q (w 0x2192058cb0f048a 0x148c05980d301ae 0x1c02989a5003e 0x74c00fc017007a) (w 0x5c058809280a7 0x14c00f8005005a 0x6ac44e8706803f 0x7c3a1850d0baa)) (q (w 0x8d200bc017005a 0x7e00b81930512 0x2234016c6fb02d9 0x64c6c38113003e) (w 0xdaa00bc04b002e 0x7e03782730562 0x149c66c89150c79 0x7e00f806d0996)))) (q (q (q (w 0x2192029c31b0069 0x204a036c087011a 0x12fc4d289eb02fa 0x1c3c18884ec811b) (w 0x365c18d825e8187 0x1c142288041058a 0x6d4061836f1ba6 0x2cc01e80d1003a)) (q (w 0xa0400b88c50a46 0x3160a48c3b0a3e 0x114379817d01e1 0x10f446280c503ba) (w 0xf4291851f01a6 0x2fa400f40459876 0x1bcc043806d0e1e 0x1046e9401f800a))) (q (q (w 0x794379870f105e 0x13432b8bd50c4a 0x147c06986d5087a 0x14052801f0a46) (w 0x5c049809f0152 0x7e01e8045000a 0x114c0348cd9015d 0x37ac00740418a3e)) (q (w 0x7ac08f811d092e 0x14040da817b0b9a 0x30c009827d04f2 0x32436a80af014e) (w 0x1c3c02080b101a6 0x113c22985231ba6 0x2cc046400f8a3e 0x148c00b803d001e))))) (q (q (q (q (w 0xf4007811b003e 0x5c36b8017003e 0x3e00b86d10096 0x50c33740138202) (w 0x67c00e8017807e 0x7e00780fe803b 0x35431c819f1c8d 0x7c11682530172)) (q (w 0x4c06881bb03c2 0x2a14093401f801e 0x1bfc00f803f800a 0xfc3798013001e) (w 0x7e009800f0dfe 0x44387860b0a3d 0x6ec25f866f0c72 0x7c00980d10d6e))) (q (q (w 0x1bcc00f8093007a 0x1410a8a38803f 0x374a00fc00f003e 0x2e431c870f003a) (w 0x34c096403f845a 0x11658785231ba6 0x1d2025c00f0035 0x3c01e803f008a)) (q (w 0x43400fc6f3003e 0x158c093403f801e 0x3c51c86ff007e 0x263200fc01f000a) (w 0x12fc37a863901ce 0x7c03585230166 0x1bcc01e800f02d2 0xb5201fc01f0126)))) (q (q (q (w 0x4a44308b1500fa 0x26944ea89eb06e2 0x7c01f803d02fa 0xf61c08200803f) (w 0x12c07780b1039d 0x1b3c00f800f0026 0x1b3c025400f803e 0x44c0078073003e)) (q (w 0x3f640fd400f803e 0x13740bd401399f2 0x47c2e684c90a22 0xe6c387800f0026) (w 0x3c050401389f6 0xfe41d80f0803f 0x11600780a103a5 0x71413e801305c1))) (q (q (w 0x2cac0bd84c50c96 0x1bdc1cd80450366 0x1bc40be803e8027 0x3c74c8013001e) (w 0x6cc0bd401383a6 0x4e00986b6807f 0x70c0cf813d0131 0x1bcc0d98045807e)) (q (w 0x27dc2ac8a088097 0x4f41664069801e 0x6946e9806f03f6 0x152035c17b033e) (w 0x22046dc888d0356 0x1a1c00c895b04a6 0x171403581b9036a 0x19444ff86f31f36))))))))) (q (q (q (q (q (q (q (w 0x1565478657140a 0x1bcc036c1b300d5 0x3e6c32885c500eb 0x1563fe885f00aa) (w 0x6412983e10c91 0x171403581b9036a 0x186447806080fb 0x19444d686f300f9)) (q (w 0x5b202ac0551f36 0x3abc02a407d8dea 0x1560098069001e 0x80402181190d35) (w 0x1ff436b89aa80d3 0x12c03e40878ab2 0x1560098055011b 0x19f400c81430385))) (q (q (w 0x171403540998cfe 0x160402240a78132 0x3c7cd87170de6 0x218c3fe8fba808b) (w 0x3c00f804510f6 0xc60188698808b 0x374c447820d0cd1 0x694045813d028a)) (q (w 0xfc0e18051033e 0x1c5c379816d0b02 0x21c42f8ae30dea 0x154022800f0142) (w 0x6e400c40458026 0x15633f867d0132 0xeec00f8de700e9 0xf04009800f0306)))) (q (q (q (w 0x15644ec401f808a 0x7e00f89d7001e 0xe7c09e869d0031 0x29c03081b9036a) (w 0x3fbc50740458b8a 0x11602a804480c3 0x7e007801f00c1 0x15601f819f0d45)) (q (w 0x27a030c6f30089 0x7c04780a50a82 0x190403a4087801e 0xd941508f4080eb) (w 0x9340a18019028a 0x70c02881a5073a 0x1d401f806d0366 0x4c37986f50052))) (q (q (w 0x4e043801f000a 0x216200fc81500d1 0x55c0078d650a86 0x192014c1d3001e) (w 0x41c0c6403f87f6 0x2062034ca070dba 0x1b60f88043101e 0x1a5459086770892)) (q (w 0x2c4c5df8a8b0bb2 0x28ec034886110ce 0x16ec00786f1140e 0x3a140a5852b08fe) (w 0x4c01486d31e2e 0x212203acd8d00d3 0x3a143138a3b0b86 0x1b7442f8ae3151e))))) (q (q (q (q (w 0x7940e5857700a6 0xa403a86d300d2 0x75c0fe81f080d3 0x15c5a685e30cee) (w 0x6f45898bbf1516 0x3c4081886110ce 0x189c00286dd0ed2 0x290c528886b1496)) (q (w 0x1d4187822480eb 0x4c23f82d10da6 0x27ac00280290a56 0x19dc036407580d2) (w 0x21ac52186950bc6 0x11243698bbf1516 0x5f436e80f110ce 0x283c528862700ea))) (q (q (w 0x14ac03480051496 0x11fc2dd800f0052 0x62014c6b70026 0x1ac34e8aa7036a) (w 0x2cac4328641027a 0x1a601486f30736 0x2812035c00f1ed9 0x3762036c00f00c2)) (q (w 0x1147a640758a86 0x195c03686570de6 0x192036c06b0052 0x24404e8081007a) (w 0x218458a8b13010a 0x3cc0af403d8dba 0xf41e482a90d32 0x2be433189df0242)))) (q (q (q (w 0x1bcc1438045140a 0x2b8c547876f1982 0x21a45898bbf1516 0x1b74430886710be) (w 0x27fc034899300a6 0x11fc2dd800f1136 0x1b403580290026 0xf407b835480cb)) (q (w 0x164c4148200807b 0x2be401e8665050a 0x7e40018466807b 0xabc1008791101a) (w 0x2ed43c184050222 0x1c5c0b9817702e2 0x1dbc01e80770796 0xe57c8a8b0bc6))) (q (q (w 0x1a643c883fb1f91 0x8041aa8717190a 0x1e433b84d709a2 0x28542f18af90006) (w 0x14c3798ca5008a 0x2a3c2a1889f132a 0x2c545df8a8b15c6 0x219c42f88691626)) (q (w 0x11fc2dd807510c2 0x1b403580290026 0x3c0c8806900ca 0x195c030804c8007) (w 0xf601480030152 0x21400a820116b1 0x3cc01840538156 0x112431685d88063)))))) (q (q (q (q (q (w 0x20fc29685e280cb 0xaa4332803110ae 0x2c546608ca500a6 0x1772035c2871626) (w 0xabc21e809d037a 0x1a64283819f099a 0x534021888f00de 0x16ec660805300b6)) (q (w 0x1b6042881508fe 0x2dc434b803f0139 0x20e43ee8ca50402 0x1c5c1dd8de700da) (w 0xa1c37980850a5a 0x54c1bf8030807f 0xfc1e482a90056 0x178c58f89df0242))) (q (q (w 0x1f843fc883d10aa 0x13423f85bb00d6 0xae06e86f3008a 0x14741fd85d70d2d) (w 0x3ac40180bb05aa 0x329400a81150f2e 0x1514660853300ca 0x207458a878b10ae)) (q (w 0x20f4421883f1626 0x358c33184651b6e 0x16ec37f802b0b1e 0x114026828701ba) (w 0x14400c40158de6 0x1c5c101802b8b02 0x1a6415283fd046e 0x7e458f883f10ae)))) (q (q (q (w 0x10c16c81c9039a 0x205402d83810182 0x12404280530f6a 0xfe66083030602) (w 0xae141802b0cc9 0x1bcc5898b15007d 0x223c640403f850e 0xecc0bd820b036a)) (q (w 0x2c7c22e81e900b2 0x3c01f883d0bc6 0x3f4022847f0b76 0x4dc02380f50056) (w 0x4c01486f30602 0x19843c582968057 0x119409f80191086 0xac267858f0cc6))) (q (q (w 0x1ec074804701ea 0xc0418c813701fa 0x1bcc022804d002a 0x31c06e80290026) (w 0x1fc007808f0152 0xae0308028802b 0x11c02c8bbb046d 0xabc0748135066e)) (q (w 0x16ec6528031054a 0x1f5c007808f08fe 0x178c22e88351982 0x2b40548b1f03d2) (w 0x1fc3f186630242 0x20fc02689df018e 0x1882018c0dd013e 0x10f41d985d90c4a))))) (q (q (q (q (w 0x3a402380590b7a 0xc0418c80fd00f6 0xc403f80c7001e 0x11740f48121015a) (w 0x178c58f89df0cc6 0x20fc5df802b009a 0x21ec43e88350fc6 0xf4034807f002a)) (q (w 0x37406380a9013e 0xe01480130006 0x560048bc502c1 0x7a001c00300f9) (w 0x7e042805300ba 0xe007800302b9 0xae20281d10805 0xc6001804b0051))) (q (q (w 0xfe528803d80fa 0x2692021c6d30005 0x534652888f1656 0x1762022c00f141e) (w 0x7d407286910046 0x26c177840504c6 0x7c1e2816f03b2 0x11fc2dd8659008a)) (q (w 0x2efc4308b151626 0x21a43b7885f151e 0x26f412e8a0f117a 0x2a2c01f80431486) (w 0xa400786dd10ce 0x25b2011c0310026 0x48c17083410aba 0x3c5078b130736)))) (q (q (q (w 0x3409982d4808b 0x19dc23086250c5a 0x2df45df8861162a 0x1b744338a8b0bc6) (w 0x3945ae8110801b 0x7c1e282ef01c2 0x1144d28ca5001a 0x40c5c380571312)) (q (w 0x16ec4de825d0046 0x2c54589803f08fe 0x219c5458bbf10c2 0x4c36e885f151e) (w 0x290c0078a0f117a 0xc36b80310086 0x3432011c07d001b 0x2ac00f87a906f6))) (q (q (w 0x3941ba80be803f 0x176c00f816f03b2 0x4bc6c281790bb2 0x196437d81b30386) (w 0x2fbc3698a4303ea 0x2c4c01f847f0b76 0x2efc430878d162a 0x22f4434876f10ce)) (q (w 0x2f845b18431141e 0x3401189d5137a 0x3c36e885f151e 0x6ca00fc0130006) (w 0x178c22e853d0df6 0x37c00f86d31486 0x219c54589bd16c6 0xc36e885f151e))))))) (q (q (q (q (q (q (w 0x1b5c006802313aa 0x12c4df400d8006 0x27ac01480030dea 0x1bcc02a400d801a) (w 0x9400a801f911e 0xa40018013137a 0xc36b800d061e 0xf445e2801e802b)) (q (w 0x27ac36b80350012 0xa4001800d002a 0xf400240038026 0x266c480038006) (w 0x3c004807d02ad 0x1d0c0d980968013 0xc00486f3001b 0x4c6c482068027))) (q (q (w 0x260018009001a 0x240028d8900f9 0x1b4c00d80038006 0x15540078e4c8013) (w 0x3600180211a26 0x34001814b0041 0xcc08c8246801b 0x1dbc4c98c9d00e2)) (q (w 0x219c43480bd177e 0xd543fe8b250b16 0x4e44d83c7061e 0x3400180b90179) (w 0x1bd411689ce802b 0xc010800d0172 0x1bd411689ca803f 0x2405c801f0cae)))) (q (q (q (w 0x260018021001a 0x3eea00fc8771a25 0x217c571801b0026 0x7c2aa81690dba) (w 0x5468980b90012 0x3c0018021001a 0x26001800f1cde 0x3400180b90459)) (q (w 0x344a004c0090236 0x1f3c015400d8006 0x383a009c049032a 0x3c783800d001e) (w 0x4a00ac1d30006 0x28a009c5890b16 0x3b40ad82cd034a 0x12d42b187991ba6))) (q (q (w 0x161c2c5801300be 0x21a43b785810b12 0x19a404480668027 0x4c38b86510022) (w 0x8241778a7b1b86 0x2c4c58a8ae3151e 0x65c4c9886110be 0x226c50189ad140a)) (q (w 0x1b4c78381410d1e 0x18e400b800f012a 0x2400a873502d2 0x3c7838fb70006) (w 0xdcc78383c70006 0x63a008c00f0006 0x39bc00880138dea 0x46001800f1e0e))))) (q (q (q (q (w 0x6403781ad0415 0xd9c1b583e3049a 0x5c00e84f11ba6 0x3c7cd40198c72) (w 0x2400a80110032 0x442aa800c8023 0x36001800f1e0e 0x4631c80170385)) (q (w 0x4417b8e771601 0x540048639002e 0x2400a8639003a 0x4600680050126) (w 0x1400880190125 0x2600a8009001a 0xc00786f31e0d 0xe00481390012))) (q (q (w 0x2601687310459 0x3c60885431b9d 0xc36780030226 0x73c00181130012) (w 0xc08980090006 0xe001800f156e 0x2f0c1d381dd0341 0x2c383870b04fe)) (q (w 0x2600187470f8e 0xa006c00b0005 0x1bcc004400f8936 0x14040df83ec8023) (w 0x1a3406786a10c96 0xc1ca81af0e8e 0x28409a8ea7002b 0x46001800b0022)))) (q (q (q (w 0x3e008808d001d 0xfe400486f718f1 0x2600780030e8e 0x15644fe80150d6d) (w 0x24507855d12da 0x26001800b001e 0x2e087803910c9 0x3e00183950de6)) (q (w 0xa008c0410a45 0x4425f40158572 0x4600480fb002a 0x2e00183950015) (w 0x50200ac6f50865 0x1212008c0110012 0x12fc00bc009001e 0x1b4c3f786fc8033))) (q (q (w 0x219c54586f512e6 0x6400a8c5b0dba 0x5c0318011002e 0x20a008c0171eca) (w 0xeec5f481170722 0xe54004802f0e1e 0x155429c40158006 0x344c00186f3002a)) (q (w 0x2436e885f15c6 0x8c200ac00f000e 0x5400bc027087e 0x5600880090006) (w 0x1bc431289371339 0xc1ca86ad0e1e 0x240018015002e 0x12fc007c00f0022)))))) (q (q (q (w 0x3e004800f0026 0x4600183a51001 0x3c009c009006d 0x3c0048a84801f) (w 0x6a00ac00f12da 0x3c1c001800901b2 0x560078009002a 0x540788cfd1e0d)) (q (w 0x4c0078009000e 0x2451c8fe70022 0x2451c8c9b001e 0x2605a8007801e) (w 0x1c004800d04a1 0x2c08d40078006 0xec0cc40098de6 0x22005c0b7000e))) (q (w 0x1ca004c713000e 0x240028113009e 0x1c00580070006 0x1444b8002800b) (w 0x2 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h44 h50 h52 h58 h59 h61 h64 h110 h114 h123
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3620,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z928,Z4114,Z928,Z928⟩,(R Z1609 u64 64),Z2692⟩,⟨⟨(R u71 Z303 71),Z3897,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1105,Z1800,Z2846⟩,⟨⟨Z522,Z3974,Z522,Z522⟩,Z1375,Z2042,(R u61 Z3168 61)⟩,⟨⟨(R u71 Z721 71),Z4043,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1493,Z2382,Z3378⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3722,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z981,Z4132,Z981,Z981⟩,Z1633,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3920,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1156 71),Z1883,Z2891⟩,⟨⟨Z567,Z3990,Z567,Z567⟩,Z1392,(R (R (R Z2165 u105 105) u108 108) u110 110),Z3247⟩,⟨⟨Z769,Z4060,Z769,Z769⟩,Z1518,Z2415,Z3446⟩⟩,⟨⟨⟨Z161,Z3789,Z161,Z161⟩,⟨Z1003,Z4156,Z1003,Z1003⟩,(R u50 Z1699 50),Z2788⟩,⟨⟨Z440,Z3940,Z440,Z440⟩,Z1200,(R u70 Z1935 70),Z2910⟩,⟨⟨Z619,Z4008,Z619,Z619⟩,Z1415,(R u44 Z2225 44),Z3303⟩,⟨⟨(R u65 Z821 65),Z4078,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1538,(R u44 Z2453 44),Z3517⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3859,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1069 6),Z1758,Z2817⟩,⟨⟨Z480,Z3956,Z480,Z480⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z1993 71),(R u123 Z3085 123)⟩,⟨⟨(R u70 Z670 70),Z4024,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1468,(R u44 Z2241 44),Z3320⟩,⟨⟨(R Z894 u114 114),Z4096,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1571,Z2594,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,Z4119,Z935,Z935⟩,Z1616,(R Z2696 u114 114)⟩,⟨⟨(R u71 Z311 71),Z3902,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1127 7),Z1837,Z2855⟩,⟨⟨Z527,Z3978,Z527,Z527⟩,Z1379,Z2049,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u71 Z729 71),Z4047,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1500,Z2390,Z3385⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3750,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z990,Z4137,Z990,Z990⟩,Z1637,(R u50 Z2758 50)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3924,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1172,Z1890,Z2897⟩,⟨⟨(R Z577 u108 108),Z3994,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1402,(R (R (R Z2169 u108 108) u110 110) u122 122),Z3257⟩,⟨⟨Z777,Z4064,Z777,Z777⟩,Z1523,Z2420,Z3489⟩⟩,⟨⟨⟨Z188,Z3816,Z188,Z188⟩,⟨Z1035,Z4160,Z1035,Z1035⟩,(R u50 Z1710 50),(R Z2801 u114 114)⟩,⟨⟨Z451,Z3944,Z451,Z451⟩,Z1210,(R u70 Z1947 70),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R Z628 u69 69),Z4012,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1419,(R u44 Z2229 44),Z3307⟩,⟨⟨Z845,Z4082,Z845,Z845⟩,Z1543,Z2481,Z3546⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3864,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1076 6),Z1773,Z2832⟩,⟨⟨Z493,Z3960,Z493,Z493⟩,(R Z1321 u122 122),(R u71 Z2000 71),(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨Z686,Z4029,Z686,Z686⟩,(R Z1478 u125 125),Z2317,Z3331⟩,⟨⟨Z898,Z4100,Z898,Z898⟩,Z1576,(R (R Z2619 u52 52) u59 59),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3649,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z951,Z4123,Z951,Z951⟩,Z1621,(R u61 Z2702 61)⟩,⟨⟨Z315,Z3910,Z315,Z315⟩,(R u71 Z1142 71),(R Z1847 u108 108),Z2863⟩,⟨⟨Z548,Z3982,Z548,Z548⟩,Z1383,Z2060,(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z739,Z4051,Z739,Z739⟩,Z1509,Z2401,Z3403⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3775,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z995,Z4142,Z995,Z995⟩,(R u1 Z1644 1),Z2768⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3930,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1184,(R Z1901 u69 69),Z2902⟩,⟨⟨Z587,Z3998,Z587,Z587⟩,Z1406,Z2188,Z3293⟩,⟨⟨Z786,Z4068,Z786,Z786⟩,Z1529,Z2425,Z3500⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3825,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1043,Z4164,Z1043,Z1043⟩,Z1724,Z2806⟩,⟨⟨Z459,Z3948,Z459,Z459⟩,Z1269,(R u7 Z1965 7),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R u6 Z644 6),Z4016,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1423,(R u44 Z2233 44),Z3311⟩,⟨⟨(R u50 Z858 50),Z4087,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1558,(R Z2485 u110 110),Z3551⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3874,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1091 70),Z1778,Z2836⟩,⟨⟨Z503,Z3964,Z503,Z503⟩,(R (R Z1346 u25 25) u59 59),Z2005,(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨(R u7 Z695 7),Z4033,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1482,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3341⟩,⟨⟨Z905,Z4104,Z905,Z905⟩,Z1583,(R Z2643 u113 113),Z3603⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3691,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z976 u52 52),Z4128,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1627,Z2742⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3916,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1150 71),(R Z1851 u108 108),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z558,Z3986,Z558,Z558⟩,Z1387,(R u44 Z2132 44),(R u123 Z3242 123)⟩,⟨⟨Z755,Z4055,Z755,Z755⟩,Z1513,Z2411,Z3427⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3783,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z999,Z4146,Z999,Z999⟩,(R u65 Z1679 65),Z2781⟩,⟨⟨Z428,Z3935,Z428,Z428⟩,Z1193,(R u6 Z1921 6),Z2906⟩,⟨⟨Z612,Z4004,Z612,Z612⟩,Z1411,(R u123 Z2215 123),Z3299⟩,⟨⟨Z791,Z4074,Z791,Z791⟩,Z1533,Z2434,Z3509⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3829,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1053 u69 69),(R Z1744 u114 114),Z2812⟩,⟨⟨Z468,Z3952,Z468,Z468⟩,(R (R Z1294 u25 25) u58 58),(R u7 Z1977 7),(R u123 Z3050 123)⟩,⟨⟨(R u6 Z651 6),Z4020,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1449 u25 25),(R u44 Z2237 44),Z3315⟩,⟨⟨Z872,Z4091,Z872,Z872⟩,Z1564,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3568⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3881,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1099 70),Z1796,Z2841⟩,⟨⟨Z510,Z3970,Z510,Z510⟩,(R u123 Z1366 123),Z2028,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨(R u7 Z706 7),Z4038,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1486,Z2346,Z3372⟩,⟨⟨Z919,Z4110,Z919,Z919⟩,Z1587,Z2681,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3623,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z929,Z4115,Z929,Z929⟩,(R Z1610 u64 64),Z2693⟩,⟨⟨(R u71 Z308 71),Z3898,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1110,Z1812,Z2847⟩,⟨⟨Z524,Z3975,Z524,Z524⟩,Z1376,Z2043,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u71 Z723 71),Z4044,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1494,Z2383,Z3380⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3743,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z984,Z4134,Z984,Z984⟩,Z1634,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z368,Z3921,Z368,Z368⟩,Z1158,Z1884,Z2892⟩,⟨⟨Z570,Z3991,Z570,Z570⟩,Z1393,(R (R (R (R Z2166 u105 105) u108 108) u110 110) u122 122),(R u123 Z3254 123)⟩,⟨⟨Z771,Z4061,Z771,Z771⟩,Z1519,Z2416,Z3469⟩⟩,⟨⟨⟨Z163,Z3791,Z163,Z163⟩,⟨(R Z1027 u5 5),Z4157,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u50 Z1701 50),Z2793⟩,⟨⟨Z443,Z3941,Z443,Z443⟩,Z1202,(R u70 Z1938 70),Z2911⟩,⟨⟨Z622,Z4009,Z622,Z622⟩,Z1416,(R u44 Z2226 44),Z3304⟩,⟨⟨(R u65 Z824 65),Z4079,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1539,Z2469,Z3521⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3860,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1071 6),Z1760,Z2823⟩,⟨⟨Z484,Z3957,Z484,Z484⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z1994 71),(R u123 Z3087 123)⟩,⟨⟨(R u70 Z673 70),Z4026,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1475 u89 89),(R u44 Z2242 44),Z3321⟩,⟨⟨(R Z895 u114 114),Z4097,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1572,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z937,Z4120,Z937,Z937⟩,Z1617,(R Z2697 u114 114)⟩,⟨⟨(R u71 Z312 71),Z3904,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1129 7),Z1838,Z2857⟩,⟨⟨Z528,Z3979,Z528,Z528⟩,Z1380,Z2051,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨(R u71 Z730 71),Z4048,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1505,Z2392,Z3386⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3756,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z992,Z4138,Z992,Z992⟩,Z1638,(R u50 Z2764 50)⟩,⟨⟨(R u65 Z396 65),Z3927,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1174,Z1892,Z2898⟩,⟨⟨(R Z578 u108 108),Z3995,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1403,Z2170,(R Z3261 u125 125)⟩,⟨⟨Z778,Z4065,Z778,Z778⟩,Z1525,Z2421,Z3491⟩⟩,⟨⟨⟨Z189,Z3817,Z189,Z189⟩,⟨Z1037,Z4161,Z1037,Z1037⟩,Z1715,(R Z2802 u114 114)⟩,⟨⟨Z453,Z3945,Z453,Z453⟩,Z1212,(R u70 Z1950 70),(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨(R Z631 u69 69),Z4013,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1420,(R u44 Z2230 44),Z3308⟩,⟨⟨(R u50 Z852 50),Z4084,(R u50 Z852 50),(R u50 Z852 50)⟩,Z1544,(R (R Z2482 u108 108) u110 110),Z3547⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3866,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1077 6),Z1774,Z2833⟩,⟨⟨Z495,Z3961,Z495,Z495⟩,Z1322,(R u71 Z2002 71),(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨(R u7 Z688 7),Z4030,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1479 u89 89) u125 125),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3333⟩,⟨⟨Z900,Z4101,Z900,Z900⟩,Z1578,(R u123 Z2625 123),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3651,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z952,Z4124,Z952,Z952⟩,Z1623,Z2729⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3911,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1144 71),Z1848,Z2869⟩,⟨⟨Z554,Z3983,Z554,Z554⟩,Z1384,Z2061,Z3211⟩,⟨⟨Z745,Z4052,Z745,Z745⟩,Z1510,Z2404,Z3410⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3776,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z996,Z4143,Z996,Z996⟩,(R (R Z1661 u41 41) u49 49),(R u50 Z2770 50)⟩,⟨⟨Z421,Z3932,Z421,Z421⟩,Z1186,(R Z1902 u69 69),Z2903⟩,⟨⟨(R Z602 u5 5),Z3999,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1407,(R (R Z2196 u41 41) u59 59),Z3294⟩,⟨⟨Z787,Z4069,Z787,Z787⟩,Z1530,Z2430,Z3501⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3826,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1045,Z4165,Z1045,Z1045⟩,Z1730,Z2807⟩,⟨⟨Z460,Z3949,Z460,Z460⟩,(R (R Z1291 u25 25) u58 58),(R u7 Z1967 7),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u6 Z647 6),Z4017,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1424,(R u44 Z2234 44),Z3312⟩,⟨⟨(R u50 Z860 50),Z4088,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1561,(R Z2486 u108 108),Z3563⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3875,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1093 70),Z1780,Z2838⟩,⟨⟨Z504,Z3967,Z504,Z504⟩,(R Z1347 u59 59),Z2011,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨(R u7 Z701 7),Z4034,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1483,(R (R Z2328 u105 105) u125 125),Z3351⟩,⟨⟨Z907,Z4105,Z907,Z907⟩,Z1584,Z2678,Z3610⟩⟩⟩,⟨⟨⟨⟨Z35,Z3696,Z35,Z35⟩,⟨(R Z977 u52 52),Z4129,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1628,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3917,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1152 71),Z1852,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z561,Z3987,Z561,Z561⟩,Z1388,Z2135,(R u123 Z3243 123)⟩,⟨⟨Z758,Z4057,Z758,Z758⟩,Z1514,Z2412,Z3437⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3784,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1000,Z4153,Z1000,Z1000⟩,(R (R Z1687 u105 105) u113 113),Z2782⟩,⟨⟨Z431,Z3936,Z431,Z431⟩,Z1194,(R u6 Z1923 6),Z2907⟩,⟨⟨Z613,Z4005,Z613,Z613⟩,Z1412,(R u123 Z2216 123),Z3300⟩,⟨⟨Z792,Z4075,Z792,Z792⟩,Z1534,Z2435,Z3510⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3830,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1057,(R Z1745 u114 114),Z2813⟩,⟨⟨Z469,Z3953,Z469,Z469⟩,(R Z1295 u58 58),(R u7 Z1978 7),Z3052⟩,⟨⟨(R u70 Z661 70),Z4021,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1456,(R u44 Z2238 44),Z3317⟩,⟨⟨Z873,Z4092,Z873,Z873⟩,Z1565,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3569⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3883,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1100 70),Z1797,Z2843⟩,⟨⟨Z513,Z3971,Z513,Z513⟩,(R u123 Z1367 123),Z2033,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨(R u71 Z714 71),Z4039,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1487,Z2348,Z3373⟩,⟨⟨Z921,Z4111,Z921,Z921⟩,Z1589,Z2683,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3633,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z931,Z4117,Z931,Z931⟩,(R Z1612 u64 64),(R Z2694 u114 114)⟩,⟨⟨(R u71 Z309 71),Z3900,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1116 7),Z1828,Z2853⟩,⟨⟨Z525,Z3976,Z525,Z525⟩,Z1377,Z2045,Z3199⟩,⟨⟨(R u71 Z726 71),Z4045,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1496,Z2385,Z3382⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3746,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z985,Z4135,Z985,Z985⟩,Z1635,Z2753⟩,⟨⟨(R u1 Z370 1),Z3922,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1163,Z1886,Z2893⟩,⟨⟨(R Z575 u108 108),Z3992,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1394,(R (R (R Z2167 u105 105) u108 108) u122 122),(R u123 Z3255 123)⟩,⟨⟨Z772,Z4062,Z772,Z772⟩,Z1520,Z2418,Z3470⟩⟩,⟨⟨⟨Z164,Z3792,Z164,Z164⟩,⟨Z1032,Z4158,Z1032,Z1032⟩,(R u50 Z1705 50),Z2794⟩,⟨⟨Z448,Z3942,Z448,Z448⟩,Z1204,(R u70 Z1941 70),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z625,Z4010,Z625,Z625⟩,Z1417,(R u44 Z2227 44),Z3305⟩,⟨⟨(R u65 Z830 65),Z4080,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1540,Z2470,Z3524⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3861,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1073 6),Z1763,Z2824⟩,⟨⟨Z486,Z3958,Z486,Z486⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z1997 71),Z3096⟩,⟨⟨(R u70 Z676 70),Z4027,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1476 u89 89) u125 125),(R u44 Z2243 44),Z3325⟩,⟨⟨(R Z896 u114 114),Z4098,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1573,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z949,Z4121,Z949,Z949⟩,Z1618,(R Z2699 u114 114)⟩,⟨⟨(R u71 Z313 71),Z3906,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1130 7),Z1841,Z2858⟩,⟨⟨(R u44 Z534 44),Z3980,(R u44 Z534 44),(R u44 Z534 44)⟩,Z1381,Z2054,(R (R Z3208 u110 110) u125 125)⟩,⟨⟨(R u71 Z732 71),Z4049,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1506,Z2394,Z3388⟩⟩,⟨⟨⟨Z88,Z3757,Z88,Z88⟩,⟨Z993,Z4139,Z993,Z993⟩,Z1639,(R u50 Z2765 50)⟩,⟨⟨(R u65 Z399 65),Z3928,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1178,Z1895,Z2900⟩,⟨⟨(R Z579 u108 108),Z3996,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1404,(R u44 Z2175 44),Z3291⟩,⟨⟨Z781,Z4066,Z781,Z781⟩,Z1526,Z2422,Z3495⟩⟩,⟨⟨⟨Z190,Z3823,Z190,Z190⟩,⟨Z1039,Z4162,Z1039,Z1039⟩,Z1720,(R Z2804 u114 114)⟩,⟨⟨Z454,Z3946,Z454,Z454⟩,Z1213,(R Z1952 u110 110),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z633,Z4014,Z633,Z633⟩,Z1421,(R u44 Z2231 44),Z3309⟩,⟨⟨(R u50 Z854 50),Z4085,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1547,(R (R Z2483 u108 108) u110 110),Z3548⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3868,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1086 70),Z1775,Z2834⟩,⟨⟨Z496,Z3962,Z496,Z496⟩,(R (R Z1344 u25 25) u59 59),(R u71 Z2003 71),(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨(R u7 Z691 7),Z4031,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1480 u89 89) u125 125),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3335⟩,⟨⟨Z902,Z4102,Z902,Z902⟩,Z1581,(R u123 Z2629 123),Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3689,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z973 u52 52),Z4126,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1625,Z2730⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3912,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1146 71),(R Z1849 u108 108),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z555,Z3984,Z555,Z555⟩,Z1385,Z2117,(R u61 Z3227 61)⟩,⟨⟨Z749,Z4053,Z749,Z749⟩,Z1511,Z2409,Z3413⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3778,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z997,Z4144,Z997,Z997⟩,(R u65 Z1670 65),(R u50 Z2771 50)⟩,⟨⟨Z424,Z3933,Z424,Z424⟩,Z1190,Z1905,Z2904⟩,⟨⟨Z609,Z4000,Z609,Z609⟩,Z1408,(R u123 Z2213 123),Z3297⟩,⟨⟨Z789,Z4072,Z789,Z789⟩,Z1531,Z2432,Z3505⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3827,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1048,Z4166,Z1048,Z1048⟩,(R Z1742 u114 114),Z2808⟩,⟨⟨Z463,Z3950,Z463,Z463⟩,(R (R Z1292 u25 25) u58 58),(R u7 Z1968 7),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨(R u6 Z648 6),Z4018,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1426,(R u44 Z2235 44),Z3313⟩,⟨⟨(R u50 Z863 50),Z4089,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1562,(R (R Z2487 u108 108) u110 110),Z3564⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3876,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1095 70),Z1789,Z2839⟩,⟨⟨Z506,Z3968,Z506,Z506⟩,(R (R Z1348 u25 25) u59 59),Z2019,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨(R u7 Z703 7),Z4035,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1484,Z2332,Z3352⟩,⟨⟨Z913,Z4108,Z913,Z913⟩,Z1585,Z2679,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3708,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z978,Z4130,Z978,Z978⟩,Z1629,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3918,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1153 71),Z1880,Z2886⟩,⟨⟨Z564,Z3988,Z564,Z564⟩,Z1390,(R (R Z2142 u41 41) u58 58),(R u123 Z3244 123)⟩,⟨⟨Z761,Z4058,Z761,Z761⟩,Z1516,Z2413,Z3441⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3786,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1001,Z4154,Z1001,Z1001⟩,Z1693,Z2783⟩,⟨⟨Z433,Z3937,Z433,Z433⟩,Z1196,(R u6 Z1924 6),Z2908⟩,⟨⟨Z616,Z4006,Z616,Z616⟩,Z1413,(R (R Z2218 u105 105) u108 108),Z3301⟩,⟨⟨(R u1 Z795 1),Z4076,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1535,Z2444,Z3512⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3854,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1060 6),Z1746,Z2814⟩,⟨⟨Z472,Z3954,Z472,Z472⟩,Z1307,(R u71 Z1988 71),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z664 70),Z4022,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1457,(R u44 Z2239 44),Z3318⟩,⟨⟨Z876,Z4093,Z876,Z876⟩,Z1569,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3570⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3884,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1102 70),Z1798,Z2844⟩,⟨⟨Z516,Z3972,Z516,Z516⟩,(R u123 Z1368 123),Z2038,(R u61 Z3129 61)⟩,⟨⟨(R u71 Z717 71),Z4040,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1488,Z2351,Z3375⟩,⟨⟨Z925,Z4112,Z925,Z925⟩,Z1592,Z2690,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z933,Z4118,Z933,Z933⟩,(R Z1613 u64 64),(R Z2695 u114 114)⟩,⟨⟨(R u71 Z310 71),Z3901,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1120 7),Z1831,Z2854⟩,⟨⟨Z526,Z3977,Z526,Z526⟩,Z1378,Z2048,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨(R u71 Z727 71),Z4046,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1497,Z2388,Z3384⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3749,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z986,Z4136,Z986,Z986⟩,Z1636,(R u50 Z2754 50)⟩,⟨⟨(R u1 Z373 1),Z3923,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1168,Z1889,Z2896⟩,⟨⟨(R Z576 u108 108),Z3993,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1395,(R (R (R Z2168 u105 105) u110 110) u122 122),(R u123 Z3256 123)⟩,⟨⟨Z775,Z4063,Z775,Z775⟩,Z1522,Z2419,Z3488⟩⟩,⟨⟨⟨Z187,Z3810,Z187,Z187⟩,⟨Z1034,Z4159,Z1034,Z1034⟩,(R u50 Z1707 50),(R Z2800 u114 114)⟩,⟨⟨Z450,Z3943,Z450,Z450⟩,Z1207,(R u70 Z1944 70),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R Z627 u69 69),Z4011,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1418,(R u44 Z2228 44),Z3306⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4081,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1541,Z2471,Z3545⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3862,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1074 6),Z1768,Z2830⟩,⟨⟨Z490,Z3959,Z490,Z490⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z1999 71),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R Z682 u110 110),Z4028,(R Z682 u110 110),(R Z682 u110 110)⟩,(R (R Z1477 u89 89) u125 125),Z2276,Z3328⟩,⟨⟨(R Z897 u114 114),Z4099,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1575,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3645,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z950,Z4122,Z950,Z950⟩,Z1620,Z2700⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3908,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1139 71),(R Z1846 u108 108),Z2859⟩,⟨⟨(R u44 Z540 44),Z3981,(R u44 Z540 44),(R u44 Z540 44)⟩,Z1382,Z2059,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨Z735,Z4050,Z735,Z735⟩,Z1508,Z2399,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3763,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z994,Z4141,Z994,Z994⟩,Z1640,(R u50 Z2766 50)⟩,⟨⟨(R u65 Z405 65),Z3929,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1181,(R Z1900 u69 69),Z2901⟩,⟨⟨Z580,Z3997,Z580,Z580⟩,Z1405,(R u44 Z2179 44),Z3292⟩,⟨⟨Z784,Z4067,Z784,Z784⟩,Z1528,Z2424,Z3498⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3824,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1041,Z4163,Z1041,Z1041⟩,Z1721,(R Z2805 u114 114)⟩,⟨⟨Z457,Z3947,Z457,Z457⟩,Z1214,Z1958,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u6 Z635 6),Z4015,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1422,(R u44 Z2232 44),Z3310⟩,⟨⟨Z856,Z4086,Z856,Z856⟩,Z1552,(R (R Z2484 u108 108) u110 110),Z3550⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3872,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1089 70),Z1777,Z2835⟩,⟨⟨Z501,Z3963,Z501,Z501⟩,(R (R Z1345 u25 25) u59 59),(R u71 Z2004 71),(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨(R u7 Z694 7),Z4032,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1481,(R (R Z2326 u110 110) u125 125),Z3339⟩,⟨⟨Z903,Z4103,Z903,Z903⟩,Z1582,(R u123 Z2640 123),Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3690,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z975 u52 52),Z4127,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1626,Z2736⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3914,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1148 71),(R Z1850 u108 108),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z556,Z3985,Z556,Z556⟩,Z1386,(R u44 Z2128 44),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z751,Z4054,Z751,Z751⟩,Z1512,Z2410,Z3424⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3780,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z998,Z4145,Z998,Z998⟩,(R u65 Z1673 65),Z2777⟩,⟨⟨Z427,Z3934,Z427,Z427⟩,Z1191,(R u6 Z1918 6),Z2905⟩,⟨⟨Z610,Z4003,Z610,Z610⟩,Z1409,Z2214,Z3298⟩,⟨⟨Z790,Z4073,Z790,Z790⟩,Z1532,Z2433,Z3508⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3828,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z1051 u69 69),Z4167,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1743 u114 114),Z2811⟩,⟨⟨Z466,Z3951,Z466,Z466⟩,(R (R Z1293 u25 25) u58 58),(R u7 Z1976 7),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨(R u6 Z650 6),Z4019,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1428,(R u44 Z2236 44),Z3314⟩,⟨⟨Z866,Z4090,Z866,Z866⟩,Z1563,(R u50 Z2560 50),Z3566⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3880,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1097 70),Z1794,Z2840⟩,⟨⟨Z507,Z3969,Z507,Z507⟩,Z1365,Z2025,(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨(R u7 Z704 7),Z4037,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1485,Z2341,Z3353⟩,⟨⟨Z916,Z4109,Z916,Z916⟩,Z1586,Z2680,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3721,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z979,Z4131,Z979,Z979⟩,Z1631,(R Z2750 u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3919,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1155 71),Z1881,Z2890⟩,⟨⟨Z565,Z3989,Z565,Z565⟩,Z1391,(R (R (R (R Z2164 u105 105) u108 108) u110 110) u122 122),Z3245⟩,⟨⟨Z766,Z4059,Z766,Z766⟩,Z1517,Z2414,Z3445⟩⟩,⟨⟨⟨Z141,Z3787,Z141,Z141⟩,⟨Z1002,Z4155,Z1002,Z1002⟩,(R u50 Z1696 50),Z2787⟩,⟨⟨Z437,Z3938,Z437,Z437⟩,Z1198,(R u6 Z1925 6),Z2909⟩,⟨⟨Z618,Z4007,Z618,Z618⟩,Z1414,(R u44 Z2224 44),Z3302⟩,⟨⟨(R u1 Z798 1),Z4077,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1537,Z2450,Z3515⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3858,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1063 6),Z1754,Z2815⟩,⟨⟨Z474,Z3955,Z474,Z474⟩,Z1312,(R u71 Z1991 71),(R u123 Z3083 123)⟩,⟨⟨(R u70 Z667 70),Z4023,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1462,(R u44 Z2240 44),Z3319⟩,⟨⟨Z882,Z4094,Z882,Z882⟩,Z1570,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3572⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3896,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1103 70),Z1799,Z2845⟩,⟨⟨Z521,Z3973,Z521,Z521⟩,(R Z1369 u89 89),Z2039,Z3158⟩,⟨⟨(R u71 Z720 71),Z4042,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1492,Z2353,Z3376⟩,⟨⟨Z926,Z4113,Z926,Z926⟩,Z1608,Z2691,Z3619⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
