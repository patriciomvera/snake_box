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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 15436128358) (lf 548883) (lf 548883)) (lf 10994736874783114616866) (lf 56630151012419) (lf 140203907735783)) (node (node (lf 139273) (lf 16107044881) (lf 139273) (lf 139273)) (lf 132504104607913) (lf 14966989007) (lf 208915598770236)) (node (node (lf 101715631349909) (lf 116560715481146) (lf 101715631349909) (lf 101715631349909)) (lf 136902151184537) (lf 15101288605) (lf 3391763)) (node (node (lf 8264866511433774596240) (lf 136355146301546) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200686117051) (lf 16040927463) (lf 3342673))) (node (node (node (lf 565253) (lf 12214255623) (lf 565253) (lf 565253)) (lf 4094042157) (lf 128106595147973) (lf 62129856946225)) (node (node (lf 1220629) (lf 126454038577176) (lf 1220629) (lf 1220629)) (lf 1499191) (lf 132506252353743) (lf 141304359002337)) (node (node (lf 120409073901723) (lf 131954281152576) (lf 120409073901723) (lf 120409073901723)) (lf 104466155389082) (lf 1135030266031079580) (lf 3408169)) (node (lf 99517145063587) (lf 9371810785588483047582) (lf 1925227) (lf 3506535))) (node (node (node (lf 79791760605864921497911300) (lf 15435874311) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288719399) (lf 129207314784459) (lf 9445818464107209818288)) (node (node (lf 117110136348821) (lf 131952670539816) (lf 117110136348821) (lf 117110136348821)) (lf 66524279136309) (lf 1540282755446259734) (lf 9482770506747171700960)) (node (node (lf 1548445) (lf 128657088397396) (lf 1548445) (lf 1548445)) (lf 139101174472891) (lf 140202833862871) (lf 3506485)) (node (lf 96218610196643) (lf 141300197728433) (lf 7584194605) (lf 3539321))) (node (node (node (lf 1679517) (lf 12080783412) (lf 1679517) (lf 1679517)) (lf 1450033) (lf 14027432133) (lf 17249018089)) (node (node (lf 118208171548823) (lf 138550545711156) (lf 118208171548823) (lf 118208171548823)) (lf 101717107974297) (lf 8120967253) (lf 3383707)) (node (node (lf 14966579351) (lf 131956025983066) (lf 14966579351) (lf 14966579351)) (lf 9298023808193998979228) (lf 53332689952801) (lf 3375425)) (node (lf 97318121824421) (lf 1613893) (lf 1135039063399170220) (lf 11275378728)))) (node (node (node (node (lf 1597573) (lf 16644087928) (lf 1597573) (lf 1597573)) (lf 129204227498147) (lf 113812943986883) (lf 140203907735727)) (node (node (lf 1187977) (lf 16912621692) (lf 1187977) (lf 1187977)) (lf 8855301943827497287824) (lf 16040714443) (lf 140754468831420)) (node (node (lf 828750302635278484) (lf 126456320278586) (lf 828750302635278484) (lf 828750302635278484)) (lf 9150449853405433594008) (lf 16980336845) (lf 3162395)) (node (node (lf 11208532131) (lf 139654083887216) (lf 11208532131) (lf 11208532131)) (lf 140200686117039) (lf 136905372803303) (lf 3318163))) (node (node (node (lf 1613957) (lf 12885426183) (lf 1613957) (lf 1613957)) (lf 7315365933) (lf 128107132035269) (lf 1657386792527724592)) (node (node (lf 46732801122323) (lf 138548666662936) (lf 46732801122323) (lf 46732801122323)) (lf 11437260579666835849238) (lf 8265082710607389065360) (lf 141304358904001)) (node (node (lf 981886983952629915) (lf 116561655005256) (lf 981886983952629915) (lf 981886983952629915)) (lf 33539064504349) (lf 53332690034775) (lf 3162411)) (node (lf 810740302977712260) (lf 96716463925156082222497824) (lf 130307900137643) (lf 3285391))) (node (node (node (lf 7379454313395251101828) (lf 16107044871) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449600047) (lf 129207314768067) (lf 2040039)) (node (node (lf 1237015) (lf 100067638165556) (lf 1237015) (lf 1237015)) (lf 66524279136297) (lf 122060220711062) (lf 9482761497348356702400)) (node (node (lf 4228128799) (lf 139652204838996) (lf 4228128799) (lf 4228128799)) (lf 139100906021037) (lf 122610245099727) (lf 3424567)) (node (lf 127005338443943) (lf 9445602264933595545776) (lf 139104396091627) (lf 3416479))) (node (node (node (lf 385041) (lf 12885426193) (lf 385041) (lf 385041)) (lf 62126769446957) (lf 15906480325) (lf 140754200363192)) (node (node (lf 6715326495144419672198) (lf 109963377180726) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 136902151184567) (lf 8120967241) (lf 3178765)) (node (node (lf 53330676293663) (lf 126458870415456) (lf 53330676293663) (lf 53330676293663)) (lf 69823350956091) (lf 141302345375905) (lf 3547567)) (node (lf 128104984289445) (lf 5167980613) (lf 69826572574823) (lf 12483338298)))) (node (node (node (node (lf 1335443) (lf 17046741118) (lf 1335443) (lf 1335443)) (lf 129205167055019) (lf 127007486189767) (lf 140203773485231)) (node (node (lf 1204243) (lf 100065759117336) (lf 1204243) (lf 1204243)) (lf 1387139475112755220) (lf 8781650092566125297862) (lf 1720444884026638398)) (node (node (lf 50029725442067) (lf 138550948364346) (lf 50029725442067) (lf 50029725442067)) (lf 105016045559979) (lf 15101239453) (lf 3211553)) (node (lf 1351717) (lf 140200551866551) (lf 128108608430249) (lf 3391845))) (node (node (node (lf 581639) (lf 14227767303) (lf 581639) (lf 581639)) (lf 15906218155) (lf 936859236700815496) (lf 141303419347177)) (node (node (lf 86321931657363) (lf 102265856147496) (lf 86321931657363) (lf 86321931657363)) (lf 105015642742935) (lf 1744981) (lf 141304224751809)) (node (node (lf 4093878293) (lf 128656283091016) (lf 4093878293) (lf 4093878293)) (lf 68723839311925) (lf 69825498701855) (lf 3211569)) (node (lf 56627600613411) (lf 11806208974138999439392) (lf 1071986469458493610) (lf 3457393))) (node (node (node (lf 368645) (lf 16912449543) (lf 368645) (lf 368645)) (lf 16040468655) (lf 1679437) (lf 2089175)) (node (node (lf 30238650327059) (lf 116560312827956) (lf 30238650327059) (lf 30238650327059)) (lf 66524816023605) (lf 5839167513) (lf 3219847)) (node (node (lf 10805829787) (lf 128657222615126) (lf 10805829787) (lf 10805829787)) (lf 139101174472885) (lf 140202699612319) (lf 3359035)) (node (lf 8486322024707295297670) (lf 9445602263833815416992) (lf 139104127639725) (lf 3359103))) (node (node (node (lf 1695889) (lf 14362001425) (lf 1695889) (lf 1695889)) (lf 97318524526761) (lf 7449747535) (lf 1024059)) (node (node (lf 18143619768341) (lf 123157516910646) (lf 18143619768341) (lf 18143619768341)) (lf 106115288703145) (lf 1794139) (lf 3293453)) (node (node (lf 87046200935750735069642768) (lf 138553498501216) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 69823350956063) (lf 23891640356) (lf 3342661)) (node (lf 128105521225897) (lf 112713432342723) (lf 69826438324327) (lf 14228168788)))) (node (node (node (node (lf 1089541) (lf 11274616839) (lf 1089541) (lf 1089541)) (lf 1053944579064430763) (lf 8486466157489704943750) (lf 8855513644349823500462)) (node (node (lf 10134659219) (lf 116558433779736) (lf 10134659219) (lf 10134659219)) (lf 103366442524820) (lf 101553310987325458780586000) (lf 17114587327)) (node (node (lf 102814874558611) (lf 119859653066816) (lf 102814874558611) (lf 102814874558611)) (lf 104466222637226) (lf 16980287645) (lf 3309861)) (node (lf 3557105701) (lf 140200551833759) (lf 136904835670185) (lf 3359079))) (node (node (node (lf 1630343) (lf 14630469639) (lf 1630343) (lf 1630343)) (lf 12684992677) (lf 1044949476249731208) (lf 141303419117745)) (node (node (lf 117110136283283) (lf 119858042454056) (lf 117110136283283) (lf 117110136283283)) (lf 1515577) (lf 14295793812) (lf 141303956250849)) (node (node (lf 1286299) (lf 117661971955796) (lf 1286299) (lf 1286299)) (lf 95509714830349899919622172) (lf 123710025195727) (lf 3375413)) (node (lf 56628540137507) (lf 141300197744801) (lf 7584194667) (lf 3408249))) (node (node (node (lf 1286289) (lf 10200743953) (lf 1286289) (lf 1286289)) (lf 12819226791) (lf 14027432139) (lf 1761463)) (node (node (lf 87421443301523) (lf 126455917625396) (lf 87421443301523) (lf 87421443301523)) (lf 66524816023593) (lf 8120885321) (lf 3416479)) (node (node (lf 10671579287) (lf 139652339056726) (lf 10671579287) (lf 10671579287)) (lf 139100905971869) (lf 9371954918370892693662) (lf 3309885)) (node (lf 10920724719606218145828) (lf 13356277955) (lf 1135039063399415980) (lf 1089543))) (node (node (node (lf 1433759) (lf 15033171985) (lf 1433759) (lf 1433759)) (lf 132504104607919) (lf 7449731143) (lf 876635)) (node (node (lf 88520954929301) (lf 138550679928886) (lf 88520954929301) (lf 88520954929301)) (lf 136901614280873) (lf 122060489179290) (lf 3244303)) (node (node (lf 106113677893785) (lf 136354877866086) (lf 106113677893785) (lf 106113677893785)) (lf 96114251527134608856825886) (lf 196819964190790) (lf 3342667)) (node (lf 8560081976655523119240) (lf 954875284410613892) (lf 132507192090855) (lf 14630821978))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15704342533) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102816082665643) (lf 56630687883331) (lf 132507192058063)) (node (node (lf 270353) (lf 16643981329) (lf 270353) (lf 270353)) (lf 7084346957107568115856) (lf 16040730831) (lf 17249050861)) (node (node (lf 101715094446217) (lf 117660227125306) (lf 101715094446217) (lf 101715094446217)) (lf 136901614182553) (lf 14698586317) (lf 3227927)) (node (node (lf 8265006124671624773776) (lf 138554169589866) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115691372719) (lf 16040911015) (lf 3391829))) (node (node (node (lf 1122437) (lf 12214919222) (lf 1122437) (lf 1122437)) (lf 7315267629) (lf 128107132035271) (lf 1657386792662171728)) (node (node (lf 29138736029715) (lf 128653061865496) (lf 29138736029715) (lf 29138736029715)) (lf 1396149973103861798) (lf 123709085556937) (lf 141304359002305)) (node (node (lf 120409073868947) (lf 136352327729216) (lf 120409073868947) (lf 120409073868947)) (lf 1548349) (lf 1135026967093543068) (lf 3424553)) (node (lf 99517413499043) (lf 9371806279240076607646) (lf 7449976939) (lf 3539303))) (node (node (node (lf 110512261243017) (lf 15436144742) (lf 110512261243017) (lf 110512261243017)) (lf 7449485359) (lf 120410416439491) (lf 9445818464106941382832)) (node (node (lf 6641530511650192507012) (lf 136350717116456) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 35737953558569) (lf 14967038151) (lf 9482770506747171569856)) (node (node (lf 1302559) (lf 131955623329876) (lf 1302559) (lf 1302559)) (lf 103916399665325) (lf 123710025162911) (lf 3522869)) (node (lf 100616656707747) (lf 141300197728417) (lf 8389501005) (lf 3187075))) (node (node (node (lf 1679533) (lf 12214255633) (lf 1679533) (lf 1679533)) (lf 35737416622121) (lf 1712333) (lf 17249018041)) (node (node (lf 118209782161559) (lf 139650057355316) (lf 118209782161559) (lf 118209782161559)) (lf 136901614297269) (lf 6510256153) (lf 3178761)) (node (node (lf 14966841503) (lf 136354072559706) (lf 14966841503) (lf 14966841503)) (lf 1564735) (lf 15101321377) (lf 3408193)) (node (lf 101716168335525) (lf 4899512387) (lf 1957999) (lf 12080685108)))) (node (node (node (node (lf 1204359) (lf 16912449541) (lf 1204359) (lf 1204359)) (lf 129205167038635) (lf 118210990497987) (lf 140203773485287)) (node (node (lf 1319057) (lf 17046683665) (lf 1319057) (lf 1319057)) (lf 1482805) (lf 14966972615) (lf 2089087)) (node (node (lf 828746454143238280) (lf 128655343566906) (lf 828746454143238280) (lf 828746454143238280)) (lf 9150449853405433495704) (lf 16980336797) (lf 3244315)) (node (node (lf 11476967587) (lf 138555109113976) (lf 11476967587) (lf 11476967587)) (lf 140200686117023) (lf 132506789404873) (lf 3342687))) (node (node (node (lf 73735) (lf 12886007872) (lf 73735) (lf 73735)) (lf 11879686315) (lf 114912455598217) (lf 132507192107185)) (node (node (lf 29139004497941) (lf 139648178307096) (lf 29139004497941) (lf 29139004497941)) (lf 1396149973036613654) (lf 8855378520966094717072) (lf 141304358772929)) (node (node (lf 1286173) (lf 117661166649416) (lf 1286173) (lf 1286173)) (lf 68723570860085) (lf 69825498701915) (lf 3244331)) (node (lf 810742502000967812) (lf 11806208975238779568176) (lf 131407411765419) (lf 3342703))) (node (node (node (lf 237585) (lf 16107233392) (lf 237585) (lf 237585)) (lf 11879702699) (lf 981897982156300482) (lf 2040023)) (node (node (lf 30238247673875) (lf 102266661453876) (lf 30238247673875) (lf 30238247673875)) (lf 66524279136281) (lf 6510272597) (lf 3162371)) (node (node (lf 4228112407) (lf 119861129461846) (lf 4228112407) (lf 4228112407)) (lf 139100906021021) (lf 140202699612375) (lf 3473719)) (node (lf 127005875298467) (lf 9445602264933595545760) (lf 132507057873101) (lf 3441021))) (node (node (node (lf 647185) (lf 13422362641) (lf 647185) (lf 647185)) (lf 62126769446953) (lf 1941709) (lf 1040509)) (node (node (lf 7896026205551489900678) (lf 116560447045686) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 101717107875993) (lf 6510157849) (lf 3195149)) (node (node (lf 35736342732825) (lf 128657893703776) (lf 35736342732825) (lf 35736342732825)) (lf 35738356211759) (lf 1153045214564843680) (lf 3457347)) (node (lf 128105521160357) (lf 5704851525) (lf 62129856897103) (lf 12885991488)))) (node (node (node (node (lf 1597587) (lf 1187975) (lf 1597587) (lf 1597587)) (lf 129205167022243) (lf 118211393151171) (lf 140203773452495)) (node (node (lf 1543675923) (lf 102264782405656) (lf 1543675923) (lf 1543675923)) (lf 11363464596172608667668) (lf 1712209) (lf 17249067247)) (node (node (lf 10404368998033204142098) (lf 139650460008506) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916399583387) (lf 16980385997) (lf 3178789)) (node (lf 3020202019) (lf 140200551866543) (lf 136905372803273) (lf 3424613))) (node (node (node (lf 1122439) (lf 14228185172) (lf 1122439) (lf 1122439)) (lf 11879686309) (lf 8560226109437932765320) (lf 141303419314385)) (node (node (lf 99516071190675) (lf 105564391079976) (lf 99516071190675) (lf 99516071190675)) (lf 12819292311) (lf 5704818709) (lf 141304224686305)) (node (node (lf 10805813403) (lf 136352864600136) (lf 10805813403) (lf 10805813403)) (lf 68723839311917) (lf 69825364451415) (lf 3244337)) (node (lf 30239724216359) (lf 106115691421881) (lf 129758144315562) (lf 3482023))) (node (node (node (lf 368669) (lf 16912539772) (lf 368669) (lf 368669)) (lf 11745452199) (lf 5436448837) (lf 2089143)) (node (node (lf 47832446984211) (lf 117659824472116) (lf 47832446984211) (lf 47832446984211)) (lf 66524279119913) (lf 6510272585) (lf 3227907)) (node (node (lf 10805829783) (lf 131955757547606) (lf 10805829783) (lf 10805829783)) (lf 139101174472877) (lf 140202699579599) (lf 3391803)) (node (lf 1384489) (lf 1597507) (lf 139104396091597) (lf 3383707))) (node (node (node (lf 1302663) (lf 14362484822) (lf 1302663) (lf 1302663)) (lf 106114751783085) (lf 6375989323) (lf 1040491)) (node (node (lf 2214797335) (lf 128655075131446) (lf 2214797335) (lf 2214797335)) (lf 106115288703129) (lf 14967070923) (lf 3326221)) (node (node (lf 106113677910169) (lf 139653010145376) (lf 106113677910169) (lf 106113677910169)) (lf 34638576148527) (lf 23891312676) (lf 3162439)) (node (lf 128105521160329) (lf 117111478853827) (lf 69826438291535) (lf 14362001413)))) (node (node (node (node (lf 73733) (lf 11275395112) (lf 73733) (lf 73733)) (lf 1417261) (lf 1646665) (lf 9372026984762097385646)) (node (node (lf 10403094675) (lf 117657945423896) (lf 10403094675) (lf 10403094675)) (lf 101167217803412) (lf 114912858317001) (lf 1153061708313116862)) (node (node (lf 120409073885339) (lf 123158187999296) (lf 120409073885339) (lf 120409073885339)) (lf 104466222637210) (lf 1135030266031145164) (lf 3227943)) (node (lf 3557138469) (lf 7084410014100092207262) (lf 1117024664621465800) (lf 3408231))) (node (node (node (lf 1122313) (lf 14630838362) (lf 1122313) (lf 1122313)) (lf 15906218149) (lf 12175328519692063703115) (lf 9445818464107210014928)) (node (node (lf 99516339658901) (lf 123156577386536) (lf 99516339658901) (lf 99516339658901)) (lf 35737953558581) (lf 1761367) (lf 141303956250817)) (node (node (lf 1319069) (lf 119860995244116) (lf 1319069) (lf 1319069)) (lf 106115557187765) (lf 140202833862875) (lf 3391797)) (node (lf 56628540203047) (lf 106115557171377) (lf 8389501035) (lf 3424633))) (node (node (node (lf 1679505) (lf 10201735192) (lf 1679505) (lf 1679505)) (lf 16040452263) (lf 13758980293) (lf 1144050660230742198)) (node (node (lf 100615582834835) (lf 128654940913716) (lf 100615582834835) (lf 100615582834835)) (lf 66524816023577) (lf 5839069209) (lf 3449251)) (node (node (lf 12819095707) (lf 123159932829786) (lf 12819095707) (lf 12819095707)) (lf 7084401006900703232156) (lf 9371950412022486253726) (lf 3211583)) (node (lf 10920724715757726105608) (lf 13624713411) (lf 1080994218401956012) (lf 1089553))) (node (node (node (lf 1695903) (lf 15033573472) (lf 1695903) (lf 1695903)) (lf 106114751766697) (lf 7449862223) (lf 876603)) (node (node (lf 84122774184073) (lf 139650191573046) (lf 84122774184073) (lf 84122774184073)) (lf 136901614280857) (lf 15101288661) (lf 3260687)) (node (node (lf 123708011454621) (lf 138553901154406) (lf 123708011454621) (lf 123708011454621)) (lf 106115691405495) (lf 196819964190758) (lf 3178833)) (node (lf 8560118005452542083208) (lf 954875284611965060) (lf 140203907735787) (lf 15033171973))))) (node (node (node (node (node (lf 1204357) (lf 15704563818) (lf 1204357) (lf 1204357)) (lf 129204361732267) (lf 56630687948871) (lf 132507192058031)) (node (node (lf 401425) (lf 16644186232) (lf 401425) (lf 401425)) (lf 8855234388183685070992) (lf 13893198023) (lf 17249050813)) (node (node (lf 101715631349897) (lf 119859250413626) (lf 101715631349897) (lf 101715631349897)) (lf 7084382990303170461848) (lf 16980336853) (lf 3277079)) (node (node (lf 2617548835) (lf 139653681234026) (lf 2617548835) (lf 2617548835)) (lf 106115691372703) (lf 15503777959) (lf 3473751))) (node (node (node (lf 1220741) (lf 12482723847) (lf 1220741) (lf 1220741)) (lf 4094009381) (lf 114912455614601) (lf 1657386792662171696)) (node (node (lf 29139004465171) (lf 131951596797976) (lf 29139004465171) (lf 29139004465171)) (lf 1396149973103861782) (lf 132505178579145) (lf 141304358969537)) (node (node (lf 837756402579759250) (lf 138551351017536) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738222026805) (lf 1135030265628426396) (lf 3457321)) (node (lf 99517413531813) (lf 1581121) (lf 131407546245323) (lf 3178861))) (node (node (node (lf 6198790635083801870468) (lf 15704342535) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4228243495) (lf 129206509461699) (lf 9445818463007429755056)) (node (node (lf 7822122132367603810436) (lf 138549740404776) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 66524816023607) (lf 122609976533143) (lf 9482770506746634698944)) (node (node (lf 2214846491) (lf 136353669906516) (lf 2214846491) (lf 2214846491)) (lf 103916399665309) (lf 140202833862863) (lf 3359031)) (node (lf 127004935774371) (lf 141300197630113) (lf 8389500973) (lf 3219847))) (node (node (node (lf 918828892453732484) (lf 12215001142) (lf 918828892453732484) (lf 918828892453732484)) (lf 62126769446959) (lf 15906513101) (lf 16712016057)) (node (node (lf 118208171532435) (lf 102266795671606) (lf 118208171532435) (lf 118208171532435)) (lf 106115288719529) (lf 8120868937) (lf 3211529)) (node (node (lf 1318945) (lf 138553095848026) (lf 1318945) (lf 1318945)) (lf 35738356244535) (lf 123710025113761) (lf 3440961)) (node (lf 128104447402149) (lf 5167947843) (lf 62129856929895) (lf 12214902838)))) (node (node (node (node (lf 1335431) (lf 16912523388) (lf 1335431) (lf 1335431)) (lf 102816082649251) (lf 127007083520195) (lf 131407411994831)) (node (node (lf 1450129) (lf 17046839422) (lf 1450129) (lf 1450129)) (lf 1387141674337476644) (lf 16040714439) (lf 8523735103)) (node (node (lf 828750302635278472) (lf 131953878499386) (lf 828750302635278472) (lf 828750302635278472)) (lf 1531963) (lf 15101239501) (lf 3277083)) (node (node (lf 11476983971) (lf 139654620758136) (lf 11476983971) (lf 11476983971)) (lf 105015911309487) (lf 132506789404841) (lf 3514795))) (node (node (node (lf 188423) (lf 13422362631) (lf 188423) (lf 188423)) (lf 11611234469) (lf 128106595131529) (lf 141303419363561)) (node (node (lf 46732801155093) (lf 98967321215016) (lf 46732801155093) (lf 46732801155093)) (lf 105015777091735) (lf 8855446076609906966672) (lf 141304224751857)) (node (node (lf 2214830107) (lf 119860189937736) (lf 2214830107) (lf 2214830107)) (lf 35738221977645) (lf 69825498701911) (lf 3309867)) (node (lf 1368103) (lf 11806208975238779568160) (lf 130857723322570) (lf 3408241))) (node (node (node (lf 368657) (lf 16643981319) (lf 368657) (lf 368657)) (lf 11879702695) (lf 1053955576194228418) (lf 2039991)) (node (node (lf 30238650343447) (lf 105565196386356) (lf 30238650343447) (lf 30238650343447)) (lf 35737953542185) (lf 5839167561) (lf 3187075)) (node (node (lf 6375596055) (lf 123159664394326) (lf 6375596055) (lf 6375596055)) (lf 106115557138605) (lf 122610245099679) (lf 3506487)) (node (lf 8486285992611741450374) (lf 9445602264933595480224) (lf 132507057873069) (lf 3473789))) (node (node (node (lf 9961593105864873607174) (lf 14227767313) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 91880723694654925561987088) (lf 1695823) (lf 1024107)) (node (node (lf 7896026205551422750854) (lf 117659958689846) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136901614297257) (lf 8120967193) (lf 3244301)) (node (node (lf 53330676293661) (lf 131956428636256) (lf 53330676293661) (lf 53330676293661)) (lf 35738356211743) (lf 7315431461) (lf 3490115)) (node (lf 128104447385737) (lf 5704884293) (lf 62129856897071) (lf 13422862408)))) (node (node (node (node (lf 1597603) (lf 10200743943) (lf 1597603) (lf 1597603)) (lf 837765199746654370) (lf 8486430125394151096454) (lf 9372026984762366017742)) (node (node (lf 1812111379) (lf 105563317338136) (lf 1812111379) (lf 1812111379)) (lf 103915996881045) (lf 62128917192783) (lf 17114718431)) (node (node (lf 102815008792731) (lf 116561118134336) (lf 102815008792731) (lf 102815008792731)) (lf 105015911211163) (lf 16980385949) (lf 3195173)) (node (lf 3557072931) (lf 140200551866527) (lf 136905372803241) (lf 3457381))) (node (node (node (lf 1237127) (lf 14362001415) (lf 1237127) (lf 1237127)) (lf 12685025453) (lf 1044945627757707400) (lf 141303419314353)) (node (node (lf 117108257235091) (lf 116559507521576) (lf 117108257235091) (lf 117108257235091)) (lf 12282290327) (lf 186922681532436) (lf 141304224686273)) (node (node (lf 10537361557) (lf 138551887888456) (lf 10537361557) (lf 10537361557)) (lf 68723839311901) (lf 105784551419033653416149022) (lf 3260721)) (node (lf 56628003282983) (lf 106115691389089) (lf 130857655943338) (lf 3252619))) (node (node (node (lf 630829) (lf 17046683655) (lf 630829) (lf 630829)) (lf 12819226795) (lf 7315529805) (lf 1892567)) (node (node (lf 47832447049751) (lf 119858847760436) (lf 47832447049751) (lf 47832447049751)) (lf 66524279119897) (lf 8120967255) (lf 3293443)) (node (node (lf 12819112095) (lf 136353804124246) (lf 12819112095) (lf 12819112095)) (lf 139101174472861) (lf 8265145767599913156766) (lf 3178813)) (node (lf 26940786663461) (lf 4765294659) (lf 139104396091565) (lf 3441023))) (node (node (node (lf 1433735) (lf 14630469649) (lf 1433735) (lf 1433735)) (lf 132503030849709) (lf 7449731147) (lf 1040475)) (node (node (lf 2214797333) (lf 131953610063926) (lf 2214797333) (lf 2214797333)) (lf 136902151184565) (lf 14967070875) (lf 3162383)) (node (node (lf 123705863954585) (lf 128658296356966) (lf 123705863954585) (lf 123705863954585)) (lf 34638576148511) (lf 195720318058532) (lf 3227975)) (node (lf 6789194545579406164104) (lf 117111747322053) (lf 110621361578709332567638062) (lf 14362386518)))) (node (node (node (node (lf 172037) (lf 12080021511) (lf 172037) (lf 172037)) (lf 3020251173) (lf 40136939708425) (lf 9372022478413690945710)) (node (node (lf 10403111059) (lf 119856968712216) (lf 10403111059) (lf 10403111059)) (lf 103366241058964) (lf 123709085573321) (lf 141304359002361)) (node (node (lf 102815008776339) (lf 126456722931776) (lf 102815008776339) (lf 102815008776339)) (lf 855787295844155546) (lf 1008926177527169180) (lf 3309863)) (node (lf 88253503491431971867082756) (lf 9371810785588751548590) (lf 1117024664621465768) (lf 3424615))) (node (node (node (lf 40134926082057) (lf 15033171975) (lf 40134926082057) (lf 40134926082057)) (lf 15906349229) (lf 129206509478091) (lf 9445818464107210014896)) (node (node (lf 117108525703317) (lf 126455112319016) (lf 117108525703317) (lf 117108525703317)) (lf 31339772813353) (lf 5839052823) (lf 141303956119745)) (node (node (lf 12684861589) (lf 123159530176596) (lf 12684861589) (lf 12684861589)) (lf 106115557187757) (lf 123710025195679) (lf 3424565)) (node (lf 88858040197222780681601030) (lf 141300197728441) (lf 8389533805) (lf 3449251))) (node (node (node (lf 1286277) (lf 11274616849) (lf 1286277) (lf 1286277)) (lf 16040583343) (lf 1679563) (lf 2039929)) (node (node (lf 118207768879251) (lf 131953475846196) (lf 118207768879251) (lf 118207768879251)) (lf 66524279021593) (lf 8120885273) (lf 3482023)) (node (node (lf 14966579355) (lf 126458467762266) (lf 14966579355) (lf 14966579355)) (lf 9298023808194401632412) (lf 1843297) (lf 3277119)) (node (lf 10920724719606218145800) (lf 13624729795) (lf 9298240007368015970476) (lf 1187973))) (node (node (node (lf 1695919) (lf 15435874321) (lf 1695919) (lf 1695919)) (lf 132503030833321) (lf 14027448523) (lf 745531)) (node (node (lf 88520954929289) (lf 105565599039546) (lf 88520954929289) (lf 88520954929289)) (lf 106115288604825) (lf 15101288653) (lf 3293455)) (node (node (lf 123708011454617) (lf 139653412798566) (lf 123708011454617) (lf 123708011454617)) (lf 106115691405487) (lf 196819494158374) (lf 3211601)) (node (lf 8560118009301034123400) (lf 1630279) (lf 132507192090831) (lf 15033475168))))) (node (node (node (node (node (lf 1335429) (lf 16107217008) (lf 1335429) (lf 1335429)) (lf 102815948431523) (lf 98530627489893313900199942) (lf 140203907735759)) (node (node (lf 663569) (lf 16912449553) (lf 663569) (lf 663569)) (lf 8855301943827497320592) (lf 14966972619) (lf 16980484285)) (node (node (lf 720660063086346376) (lf 123157785346106) (lf 720660063086346376) (lf 720660063086346376)) (lf 9150449853405433594024) (lf 14698586269) (lf 3490073)) (node (node (lf 2885984291) (lf 138554572243056) (lf 2885984291) (lf 2885984291)) (lf 140200686117047) (lf 1071984270166769830) (lf 3490135))) (node (node (node (lf 1351813) (lf 12483354682) (lf 1351813) (lf 1351813)) (lf 7315234853) (lf 128106595147913) (lf 1657386792661942320)) (node (node (lf 46731190509587) (lf 136349643374616) (lf 46731190509587) (lf 46731190509587)) (lf 1396146674501730326) (lf 132506252353737) (lf 141304358904033)) (node (node (lf 981871590655615122) (lf 139650862661696) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723839311931) (lf 1826911) (lf 3522857)) (node (lf 774711505958748292) (lf 35738356260913) (lf 131407546245291) (lf 3342701))) (node (node (node (lf 7379382255801213173892) (lf 15704580202) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7449468967) (lf 129207314800843) (lf 2089209)) (node (node (lf 7822230220957683957892) (lf 139649252048936) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 31339772715033) (lf 14430036119) (lf 9482770504547611443392)) (node (node (lf 2214846487) (lf 138552693194836) (lf 2214846487) (lf 2214846487)) (lf 139100906021045) (lf 140202833862815) (lf 3408183)) (node (lf 100617059377319) (lf 7121298999747529801888) (lf 110016824881924623630434348) (lf 3391869))) (node (node (node (lf 253969) (lf 12482723857) (lf 253969) (lf 253969)) (lf 35737416605737) (lf 1679557) (lf 141303956185273)) (node (node (lf 118209782145171) (lf 105565330604086) (lf 118209782145171) (lf 118209782145171)) (lf 106115288719513) (lf 8120868889) (lf 3227913)) (node (node (lf 35736342749209) (lf 139652607492186) (lf 35736342749209) (lf 35736342749209)) (lf 35738356244511) (lf 17248821457) (lf 3522881)) (node (lf 101716168335497) (lf 5704818755) (lf 69826572574827) (lf 12482723845)))) (node (node (node (node (lf 1597575) (lf 17046683653) (lf 1597575) (lf 1597575)) (lf 129204361715875) (lf 118211393167559) (lf 140203773485263)) (node (node (lf 1712273) (lf 98966247473176) (lf 1712273) (lf 1712273)) (lf 1387141674337476628) (lf 16040845519) (lf 8523604031)) (node (node (lf 828750302635262088) (lf 136351925076026) (lf 828750302635262088) (lf 828750302635262088)) (lf 11584834534455803985946) (lf 16980386005) (lf 3178785)) (node (node (lf 93469629776035) (lf 139654889193596) (lf 93469629776035) (lf 93469629776035)) (lf 105015911309471) (lf 136904835915977) (lf 3375461))) (node (node (node (lf 319495) (lf 13422878792) (lf 319495) (lf 319495)) (lf 12684992683) (lf 1044949476249747652) (lf 132507192074417)) (node (node (lf 46732801187861) (lf 100066832859176) (lf 46732801187861) (lf 46732801187861)) (lf 12416639143) (lf 8855446076609772716176) (lf 141304224751841)) (node (node (lf 2214830101) (lf 123158724870216) (lf 2214830101) (lf 2214830101)) (lf 35738221977629) (lf 69825498701903) (lf 3178801)) (node (lf 30239321546787) (lf 11806208975238511067168) (lf 130857723322538) (lf 3441009))) (node (node (node (lf 630801) (lf 16644104312) (lf 630801) (lf 630801)) (lf 12819243183) (lf 1053962173398221003) (lf 2089191)) (node (node (lf 47832447000599) (lf 109963242962996) (lf 47832447000599) (lf 47832447000599)) (lf 35737953542169) (lf 8120885333) (lf 3195139)) (node (node (lf 6375858207) (lf 126458199326806) (lf 6375858207) (lf 6375858207)) (lf 106115557138589) (lf 140202699612367) (lf 3522871)) (node (lf 8486322024707362447494) (lf 9445602264933327044768) (lf 139104127639757) (lf 3506557))) (node (node (node (lf 1302673) (lf 14228267092) (lf 1302673) (lf 1302673)) (lf 91882494582086001678942224) (lf 5436465223) (lf 1024091)) (node (node (lf 1253401) (lf 119858981978166) (lf 1253401) (lf 1253401)) (lf 136901614297241) (lf 8120770585) (lf 3260685)) (node (node (lf 53330676293657) (lf 136354475212896) (lf 53330676293657) (lf 53330676293657)) (lf 69823350956087) (lf 23891640388) (lf 3293509)) (node (lf 101716705222793) (lf 97926090784102505085681668) (lf 69826572574799) (lf 14227767301)))) (node (node (node (node (lf 873787397950718084) (lf 10201653272) (lf 873787397950718084) (lf 873787397950718084)) (lf 1053937981860438178) (lf 8486466157489772093574) (lf 9372026984762366017710)) (node (node (lf 1234000593027235859) (lf 109961363914776) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 103366442524836) (lf 62128917192781) (lf 17114718399)) (node (node (lf 120407194837147) (lf 117660629778496) (lf 120407194837147) (lf 120407194837147)) (lf 855787295844155546) (lf 16980287693) (lf 3227941)) (node (lf 29140078370853) (lf 140200551833775) (lf 132506789159081) (lf 3539301))) (node (node (node (lf 1368199) (lf 14362402902) (lf 1368199) (lf 1368199)) (lf 15906250925) (lf 1044949476249747592) (lf 132506789224625)) (node (node (lf 99516339626131) (lf 117659019165736) (lf 99516339626131) (lf 99516339626131)) (lf 855785096552431766) (lf 14295802005) (lf 141304224555201)) (node (node (lf 12684861595) (lf 139651399532616) (lf 12684861595) (lf 12684861595)) (lf 68723570810909) (lf 123710025195735) (lf 3309873)) (node (lf 56628540153895) (lf 141300197744825) (lf 1941613) (lf 3375481))) (node (node (node (lf 9887797121271134814212) (lf 17046757502) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16040452267) (lf 7315497029) (lf 1892535)) (node (node (lf 84023517438318590189256710) (lf 123157382692916) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35737953443865) (lf 6510272537) (lf 3350935)) (node (node (lf 14966595743) (lf 138552827412566) (lf 14966595743) (lf 14966595743)) (lf 139100905971885) (lf 9371954918371161129118) (lf 3277117)) (node (lf 31339370061863) (lf 1450199766641705027) (lf 1135039063399416012) (lf 3473791))) (node (node (node (lf 1695879) (lf 14630920282) (lf 1695879) (lf 1695879)) (lf 106114751783081) (lf 6375989319) (lf 1040443)) (node (node (lf 84626873552489231146975240) (lf 136351656640566) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 101716973658265) (lf 14698504347) (lf 3211535)) (node (node (lf 123708011454623) (lf 131956831289446) (lf 123708011454623) (lf 123708011454623)) (lf 69823216705591) (lf 1892455) (lf 3293511)) (node (lf 8560118009301034123428) (lf 918844288368394372) (lf 110621361574202983892762670) (lf 14630469637)))) (node (node (node (node (lf 303109) (lf 12080701492) (lf 303109) (lf 303109)) (lf 3288703013) (lf 5436416069) (lf 1974385)) (node (node (lf 84672462880915) (lf 123155503644696) (lf 84672462880915) (lf 84672462880915)) (lf 846777897163456660) (lf 132505178595529) (lf 141304359002353)) (node (node (lf 120407194820755) (lf 128655746220096) (lf 120407194820755) (lf 120407194820755)) (lf 103366643761306) (lf 1135030266031145116) (lf 3375401)) (node (lf 95119098552483) (lf 9371810785588751548574) (lf 1117020816129196200) (lf 3457383))) (node (node (node (lf 79791760533807327459983364) (lf 15033491552) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8707709976289488486564) (lf 129206375243971) (lf 8892402629997261095088)) (node (node (lf 117110136316053) (lf 128654135607336) (lf 117110136316053) (lf 117110136316053)) (lf 31339772813337) (lf 52232641372183) (lf 141303419248833)) (node (node (lf 1286293) (lf 126458065109076) (lf 1286293) (lf 1286293)) (lf 106115557187741) (lf 123710025162959) (lf 3473717)) (node (lf 88859811084653856798556166) (lf 106115557105825) (lf 7584194637) (lf 3473785))) (node (node (node (lf 1417373) (lf 12080021521) (lf 1417373) (lf 1417373)) (lf 8781505959783715651750) (lf 15906480331) (lf 25233924152)) (node (node (lf 100615985504407) (lf 136351522422836) (lf 100615985504407) (lf 100615985504407)) (lf 106115288719541) (lf 6510256201) (lf 3547567)) (node (node (lf 12819095703) (lf 128657491050586) (lf 12819095703) (lf 12819095703)) (lf 9298010295745849426076) (lf 6510338129) (lf 3350935)) (node (lf 10920724719606218129416) (lf 111063963566275) (lf 1135037413930401964) (lf 10201636888))) (node (node (node (lf 927837191354318982) (lf 15704342545) (lf 927837191354318982) (lf 927837191354318982)) (lf 132504104607917) (lf 14027448519) (lf 2072701)) (node (node (lf 88520954912905) (lf 109963645616186) (lf 88520954912905) (lf 88520954912905)) (lf 136902151184553) (lf 16980386011) (lf 3326223)) (node (node (lf 7084274890716363292816) (lf 131957099724906) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115691405471) (lf 1612349146650951718) (lf 3244369)) (node (lf 8560118009301034107016) (lf 56630687899719) (lf 132507192090799) (lf 15435874309))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25144aa84cb12dd 0x1384267894c9323 0x24e426a893c9327 0x26464c889939326) (w 0x265616082c51199 0x265447382d11191 0x135426c892e932f 0x2534274892a9333)) (q (w 0xb4447349999332 0x267605f84b89337 0x16b24cfc2eb0219 0x19f448349a187b6) (w 0x269636d87ca9347 0x1bda4d3c6f700d9 0xc03686cf0f8a 0x26ae0dc81bb1353))) (q (q (w 0x26b6204844307bd 0x1924d7c33b0635 0xc624d8c5d10b9e 0x191c4b749b38462) (w 0x26de3e98744936b 0x1ba24dcc2a30f6e 0x26ee02b86cb0f86 0x11242d949bd8006)) (q (w 0x1b2e3658002937f 0x25c24e0c5e50af5 0x1b4437549c39362 0x1bdc4e2c0570dd7) (w 0x1844307807e938f 0xd2422080649393 0x19ac33a897112b6 0x16ba4e5c87b0ffa)))) (q (q (q (w 0x21ec41f807f0c22 0x27364ad867512e6 0xa340d68191031d 0x1b643cc873b0af6) (w 0x197c3db87b90dc2 0x182c4b489b505a2 0x47400b85af0bc6 0x235c21f843d139a)) (q (w 0xd241a3891b00ca 0x1ff419181370682 0x25cc2d9887b107e 0x256c33789710cea) (w 0x256c08d89b0936b 0x16cc335867512e2 0x1fc307848912e6 0x21ec41f87fd04ba))) (q (q (w 0xe4c4b949cd82b6 0x11144ad807f0cea 0x273e43d883f0892 0x63a4e8c139024d) (w 0x1fc11d89d384b2 0x274408d844700ca 0x16d422f89cf002e 0xc640ad89cd0b5e)) (q (w 0x273e3fe883f10f6 0x27344b889b10b5d 0x4644ad83190cde 0x21ec3fe89cf0246) (w 0x26d433789c2939b 0x4dc43d87fd12b6 0x117c03249b5939a 0x117e2d785b5047a))))) (q (q (q (q (w 0x272c4b889b10b65 0x117c4e489730cd6 0x273409b89b50242 0x26d643d883f0ffa) (w 0x16cc4d8834b063d 0x25c41a589ca9387 0x25c44e1831f0cd6 0x26d443d87fd0cd6)) (q (w 0x272e1a589b09387 0x25cc4da83950641 0xe4c19049cd9386 0x256c223807f139f) (w 0x1ff44e589710cde 0x27242da85af136a 0x21ec4e18973139a 0x26d64da831f107e))) (q (q (w 0xd2c4e1c50900c9 0x19ac33a897112b6 0x26d4105887b0ffa 0xc0cd89ba939b) (w 0x2a436780029377 0x145c37b893d0da2 0x100c0dd814300da 0x253447889c9080a)) (q (w 0x61432886530b5a 0x20f43fd857b0af2 0x1b4643d883f10f2 0xa3c36885e30b59) (w 0x1b643cc873b051a 0x197c3db87b90dc2 0x191c4b782d10646 0xa3a368c64f12d2)))) (q (q (q (w 0x235a37bc6d90e76 0x272c032891b0da2 0x1ff41a58341068e 0x25cc4da820b10f6) (w 0x153c03f46d1939a 0x256c27c87fb8aa2 0x25cc36889710cde 0x21ec41f8313139a)) (q (w 0x192189c9b50422 0x272e28486d18a16 0x1fec4b9866b12e2 0x1fee43d883f0ffa) (w 0x19d44b986990635 0x84410587fb12b6 0xc6a3fdc313136a 0x19d44b989c9072a))) (q (q (w 0xc4c3fd84f912b6 0x27362d6883f10f6 0x191c4eac6511321 0x27344d8851913af) (w 0x25cc33789710ffa 0x1fec27c895b0cea 0x26c42d647fb90f6 0x273643d87fd0272)) (q (w 0x2734349c6930d11 0x21ec3fe81391362 0x16b2189c7fb0626 0x272403289cd88d6) (w 0x19bc4ad81210236 0x20fc3fe831312e2 0x1fec4da820b10f6 0x256c08d89c28627)))))) (q (q (q (q (q (w 0x25cc335867512e2 0x21ec3fe87fb0626 0xa8a189c9b50416 0x33c15247fb836e) (w 0x1e5636e87949387 0xc6a4e4c7bf0ade 0x50418d49d986fe 0x1fc0328123072a)) (q (w 0x11242238441002e 0x19ac337897312b6 0x82c43d883f0ffa 0xc4c4da82110426) (w 0x12ec323899093b7 0x110436849dd8962 0x21ec3fe867512b6 0x25c418989b50416))) (q (q (w 0x146403246d193b6 0x82c43d87fd08ba 0x276c4b88313136a 0x19444ee894c8627) (w 0xc4c49e86d112e6 0x1b4618a84f88627 0x1d2c4dac7b30f3d 0x35406989aa93b7)) (q (w 0x277e3e487b893bb 0x275c4b949e18f22 0x19e44ad85050ce6 0xc4c4b5866d12e2) (w 0x278e101831c8627 0x7643cc87d30e3d 0x9ac0db81990af6 0x97403f471f8576)))) (q (q (q (w 0x279e10985b493cb 0x1924f2c48d13c9 0xfac2b949e9869a 0x27b63e9879893d7) (w 0x6dc148857d0e72 0xcac14649ef857a 0x27ce1a8868893e3 0x15aa4efc9df0e75)) (q (w 0x1dd24fac6ab0a82 0x1e442b947758f6a 0x1d46370875093ef 0x1efa38dc7b50e35) (w 0x1b644fb49f98f66 0x1eba4fdc7b913ef 0x189c4fec7bb0f7a 0x28064f687b693ff))) (q (q (w 0x1edc3e8c7d30fa1 0x28163ca873e9407 0x1f243c14a078ae6 0x1f2439d82908f07) (w 0x192505c7b91413 0x1b7c3a14a0d86a6 0x283e22484f88e87 0x1c92508c28107a1)) (q (w 0x1b643cd49f993f2 0x1ce2509c7910af6 0x1f243e34a15936e 0x152422384f88f8f) (w 0x2866300863c942f 0x15ea50dc6dd0e49 0x287e3df8a1d936a 0x15c2510c281079d))))) (q (q (q (q (w 0xd0418d4a238b7a 0x1b6c3dd865e944b 0x1eec3de8764944f 0x28ae3db865e9453) (w 0x1f0c3844a2d8dc2 0x1b6e36d87ba8e13 0x1d863a287d30ec1 0x192383c78d0e0d)) (q (w 0x1f243c84a2f8baa 0x28ce3e4873a9463 0xce2505ca0b0cbd 0xff42bc47558eaa) (w 0x28de12c807e946b 0x15ea51cca310e41 0xffc2be4a3b8bd2 0x28fe2f48578947b))) (q (q (w 0x28ba4d2c9a50e79 0x7c2b94a2f8ba6 0x14bc3484a418042 0x1c8e3de87228a5f) (w 0x15f2393c6df0e4d 0x1b8651586e10f32 0x1bfa3ccc12309f1 0x1e2c36bc06d0dae)) (q (w 0x1e2e19d82968dff 0xa72515c2f11421 0xffc2bc4a43896e 0x1bec3d4875c948b) (w 0x1d7613581de8df7 0x1e3a523c2390535 0x4fc4d84a498fa6 0x197a525c6890532)))) (q (q (q (w 0xa8a526c6d90f72 0x293439d4a4f835a 0x29360e081fa8e77 0x28ba528c2810791) (w 0x5f45084a538276 0x29563df865e9423 0xa6236ec7250dba 0x5f4086472586a2)) (q (w 0x127c3214a5785fa 0xd4c4e54a598c0e 0x17544e54a5b8d12 0x119c1fc4a5d94b6) (w 0x19428a85de94bf 0xd545064a6188d6 0x1a2428c8a2e941b 0x298c28b8a0c94c7))) (q (q (w 0x116c1fc4a658d6a 0x28142b84a6787b6 0x1b2e36686ca94d3 0x15a366c3eb0add) (w 0x16e436646e98dd2 0xb44192828c8d9b 0x29b619283ac94d7 0x1b3a4e3c9c700d9)) (q (w 0x16e42b746cf8f8a 0x29c61f6856e94df 0xa92539c1b70af9 0xb7c1e84a7586ca) (w 0x1b7e36f876694ef 0x13e23b3c69f0d11 0x1e442b84a79889a 0x15e236cc7b90db2))))))) (q (q (q (q (q (q (w 0x9ac3124a7b8bc6 0x29fe267888494fb 0xa42540c6471109 0xff42184a838332) (w 0xf840cc8572950b 0x2a263358888950f 0x22342ac855b09fe 0x2a2e038806f0c8e)) (q (w 0x29fa546c66b1119 0x29fe43788731516 0x432545c1b90af5 0x15ca547c0e305ce) (w 0x28144f54a918966 0x1e724f5c199051a 0x2a4e3ea879d8f7a 0x21da3a4c7bd0e91))) (q (q (w 0x29fc29b8a958cea 0x6dc2bd4a97911a 0x2a6e05682909533 0x221254ec5b70add) (w 0x21bc2708a9f8c96 0x2a5e53f8a9710f6 0x2a5c2a0854b0a39 0x29fe02d805914fe)) (q (w 0xa8c2b88a490e89 0x15c2524c1b70332 0xf8425c4a978332 0xc1c05f830a9543) (w 0x2a9605c829c9547 0x29ea550c0a11541 0xd8c1514a7b87fa 0x2aa62f28578954f)))) (q (q (q (w 0x155a555c1990519 0x1c403785050a1e 0x2ab64468a8914fe 0x143c2aa4aaf8ca2) (w 0x29fc038806f0a0a 0x135443d406f955e 0x1c633788770a76 0x2a0253fc1b7054d)) (q (w 0x2ab4037888900e2 0x16b2037caaf10e6 0x21da038c4f30d2a 0x197a34ac8890cde) (w 0x16f43404a8185a2 0x2abe2de856e955b 0x15c2558c0c90549 0x48c53c4ab38b72))) (q (q (w 0x19d44464ab58026 0x1ecc3cf8578956f 0x1be637c806c9573 0x277615289dd0545) (w 0x1ec255dc6a10ad5 0x191c4464abd8f66 0x26d43c24a95952a 0x19d4328888c957f)) (q (w 0x13544394ac190ee 0x21ec54a88851582 0x2ada34ac6950a1e 0x1a5428e85231576) (w 0x22c02c805b10ee 0xc6a02cc06f011e 0x1384437405b813a 0x16427f887b0a0a))))) (q (q (q (q (w 0x22243288a8c8d2b 0xbf41e346958d2a 0x2a362de86229113 0x2a56009809d14f1) (w 0x1d123a7c7690e9d 0x13ec4374769945a 0x1a544394a2d90f6 0x1e4a34ac873153e)) (q (w 0x9ac31447938f7a 0x13fc265887a90e7 0x1a5402c850510de 0x2ade196828c953f) (w 0xf6c2264197832e 0x2b06502828c9577 0x258a37ac7c30de9 0x19444aa4ac38cf2))) (q (q (w 0x213c03f4ac58c8e 0x6645608a96958f 0x9401484b89583 0x2b2e33e893a9593) (w 0xdc51b4acd9202 0x2b3e33e895e946f 0xb0c568c3650545 0x144c28a806495a7)) (q (w 0x146428b806495ab 0xe7c03c839c95af 0x18402f85da873b 0x2b663358948873f) (w 0x1ac43528adb928e 0x1cbc3e1877295bb 0x18c2ec472f880e 0x4dc22f45d78bae)))) (q (q (q (w 0x251a09bc3210632 0x1dce35a85d98cd6 0x2b7e35f84a70c85 0x31a570c44507bd) (w 0x24ea571c33b067e 0xd042ec4ae58cea 0x10c2574c3c915cf 0x1adc2ec4aeb8926)) (q (w 0x252432686591322 0x1dcc4a14aed8ca6 0xf2c571810e8ee7 0x36c021899102fa) (w 0xb9432686590fe2 0x137444c4aed95da 0x13644944aef9272 0x24e45778aed15e3))) (q (q (w 0x2bb632689450cb2 0x2264579c04314ad 0x251449c899109ba 0x2bb4326865915eb) (w 0x251432c893915e2 0x4cc0c04aed8c9a 0xff45754af182a2 0x2bde3588ada95d7)) (q (w 0x250257cc66f1275 0x194449c4afb8cf2 0x2bfe10589ca95fb 0x19cc33a89411276) (w 0xd0418c886f0fe2 0x2bf44a48ad9128e 0x2c06109831895fb 0xc6a581c9cb15c9)))))) (q (q (q (q (q (w 0x1bec1bc4b0595e2 0x1bee2f585ed00da 0x2642583c655127d 0x56418d4b098d56) (w 0xf061e0805b01da 0x2bf425d86a51611 0x2c2611683188d4b 0xf1c02d815301d9)) (q (w 0x264571405b8682 0x12ec02d85d895c7 0x25244198aed15fa 0x2bb441983c10d4a) (w 0x43202dcafd0976 0x63418c43c18086 0x12ec02d8af48d4b 0x6aa02dcafd15ba))) (q (q (w 0x2b8c1e54b0b8316 0x251a571c17d021e 0x19a2586c66b15aa 0x5f44c84b0f8b32) (w 0x2c4e1a086889623 0x2c562db85bd128e 0x1fc44c88ae315e9 0x2bf425d8b0f0086)) (q (w 0x16c5874ae380b6 0x16c26e894480b7 0x16e57e8ae31132 0x1cba571c3230631) (w 0x66c1ea826d092a 0x15c42b786250c46 0x2bd610883188e5f 0x16e44a08aff0631)))) (q (q (q (w 0x19d449d886f0fe2 0x6ec3978a3e95fb 0x1bac398472f9476 0x1dca375c26d00ae) (w 0x252432a893f0bd2 0x2bf439747318ca2 0x20c456d86b7127a 0x1f243c883a510da)) (q (w 0x1ecc3cf87b10f72 0x25244a2865f0f7e 0x24fc4a487310ee6 0x74c49c86550ca2) (w 0xbc446883bd0836 0xae417f8aed11d6 0xbf444c84dd00b6 0x1cc602d82ff128a))) (q (q (w 0x19443b9c4dd1271 0xfbc3c4876e95fb 0x188c13684530e6e 0x15c42b7819b0c4a) (w 0xe9443687ef162a 0x1cde58283cc84db 0x1762367c6cf0005 0xa042cb863d0b92)) (q (w 0x17c42f489411286 0x2bf44a48b070bc6 0x251417e88990e62 0xf323b7c05b05fe) (w 0x17641a08a2f02f6 0x9b257fc4a70c8a 0x2c540dd856f07aa 0x1ec43cf8a3f1476))))) (q (q (q (q (w 0x1efc3e487b30f22 0x2bf44a4865f0f72 0x226417888d10e62 0xae417f894505fa) (w 0x2bb4475841b00b6 0x1cda136c76f03a6 0x21bc3f88ae715fe 0x9b44a182810b2e)) (q (w 0x22643988afd1292 0x16c17f894505fa 0x137449c8b071272 0xbfc4a282fd1132) (w 0x4ec032405b80b6 0xf241e5823708d6 0x2b62136c3410d12 0x2b7413689470c8e))) (q (q (w 0x9b63f8886f05fe 0x1cc631e84650c85 0x1bc602b87890de1 0x1adc39bc4e91279) (w 0x1aac39b476f928e 0x9b44a2805b1252 0x16c494876f15b2 0x24e23b7c26d128a)) (q (w 0x13bc44c4add89b2 0xcdc1474ae785fa 0x91c15143378156 0x11042d642498492) (w 0x24a2576c5fb0b96 0x9b44a2805b09d2 0x24a43288adc95fb 0x2524136894500b6)))) (q (q (q (w 0x2c16118821695ff 0x2ba237ac6f500d9 0x2c323b7caff0ede 0x21bc3f8876f04f6) (w 0x1dbe57e893d15fe 0x1a22574c20b0631 0x2b9c3b74afd9362 0x9b44a2805b1252)) (q (w 0x172c2e6806480b7 0x1dbe529868884db 0xc6a529c6731281 0x4e418d4ae782ba) (w 0x1cf63de873c95ff 0x270a583c043021d 0xe0457b4b0d857e 0xe0456c4af780b6))) (q (q (w 0x111c2484ad980b6 0x2c5e0218436962b 0x25041e8813b1361 0x1ebc312867304c2) (w 0x191258cc86f0fe2 0xf4258dc63d0906 0x17243444b1d82f2 0x53406589aa963f)) (q (w 0x16b428589b08197 0x694032414d888e 0x1a243c5839f08d6 0x5321cfc3411496) (w 0x19d44a0893b0c1a 0x53643787f10ce6 0x292e02d838115b5 0xbfc2698b0f1251)))))))) (q (q (q (q (q (q (q (w 0x2bde57b864b1272 0x19d44a384ff1275 0x252457b893d0cd6 0xf4257bc05b0702) (w 0x2c0a3b7c3410ede 0x10c2581c86f0fe2 0x6945814b218936 0xe044a483b70f16)) (q (w 0x111c2d94b2380b6 0x250449d820b164b 0x19cc2db86751606 0x1e443d8879f0e5e) (w 0x1ee43df87c90f66 0x2c8c46882c10cbe 0x196c2f484bb09d2 0x74c4368831127e))) (q (q (w 0xdf41bf807f074a 0x23ac4a4883310de 0x1b044a2894306f6 0x16c1c08af70aba) (w 0x1fc2ae86c1029a 0x20cc437837d06fe 0x2bdc02d83811292 0x24f435b8a4a8e5f)) (q (w 0x1b6c58c472f8e5e 0x250c49f85e90cbe 0x2344160814d0b6e 0x251c1a0839f0d12) (w 0xdfc03f87f115b2 0x2524419886f06fa 0x16c1bd88eb0702 0x5363978af7128a)))) (q (q (q (w 0x1a4415283d50195 0x1d142b78a3f1476 0x1f4c3c8879f0faa 0x1edc3e487b30f7a) (w 0x197c3dc87bf0f76 0x1fbc418893f0bd2 0x32e4a1846d10da 0x16dc06586550ee5)) (q (w 0x226456c89470d12 0x53415c82fd0766 0xdfc03f83630e5e 0x2524419886f06fa) (w 0x16c1bd88eb0702 0x1dba065caf7128a 0x1fc456c89470d6a 0x536065828110de))) (q (q (w 0x2b644a38a5d15c9 0x1fc4065814d076e 0x16c1c0894910de 0x1494031836080b7) (w 0xb3c1d640cb8282 0x8ac143414d82de 0xe7e0148a66859f 0x2bc21d9c45b1575)) (q (w 0x9c0d4472f8116 0x69e01381a68353 0xfea0d5c0270355 0xa41fb43fb8052) (w 0xfe601483f887ef 0x7420e6c0370399 0x22c0c141d1806e 0xa1e04682868307))))) (q (q (q (q (w 0x73a076c03501d9 0xd407541cf806e 0x3a601a80e881d7 0x6023a2c03913c9) (w 0xcc02341818116 0x1160198044808f 0xa22045c08b02fd 0x234141417f811a)) (q (w 0xa1604682848507 0x312063c025018d 0x9406140c5804a 0xa2604784aa8187) (w 0x12a2255c08f0959 0x23c25744a9811e 0x1260198048811f 0x105a20ac0390829))) (q (q (w 0xe420c44178072 0x12b60148a5e8833 0x1e2a046c08d059d 0x1ac458942cf85ea) (w 0x1dbe1168b0a895f 0xfa020c01b0081 0x21c24c401b8036 0xfbe01083ee807f)) (q (w 0x6f2203c031080d 0xbc0df41bd805e 0x67600f819c837f 0x9ba0b8c08302e1) (w 0xb406b426f810a 0x126618183c081af 0x29723b9c303161d 0xbc4d547918d6a)))) (q (q (q (w 0x1bee2f486fa8f3f 0xa369c6d30005 0x1bbc02b40038daa 0x1bb637680568dab) (w 0x1b202bc6f300ad 0x1c0404b406d8dfa 0x1bbe3b683d6812f 0xf5e3d9876b07ad)) (q (w 0x1bba379c78d0f0d 0x1f243a946ef8f1a 0x25e3e480968dfb 0x1c52380c7c30e51) (w 0x1ed437347158f8a 0x1c0e3da87028dcf 0x1b4a38bc7b50e2d 0x1ea439a46d38f6a))) (q (q (w 0x1b563d486d48e53 0xa39ac7890eed 0x1e2403640038f12 0x15e3af805680db) (w 0x5a01ac035002d 0xcc00b407780ee 0xde01b80168067 0x5a01cc039002d)) (q (w 0x1d400b407380e6 0x1d4e409801680eb 0x5a3afc83b002d 0x206c00b476b904e) (w 0x1dde42180168edb 0x5a3c3c817002d 0x20bc00b4789903e 0x1ea642380168f1b)))))) (q (q (q (q (q (w 0x5a3d8c857002d 0x20fc00b47b3909e 0x1eee42980168f6b 0x5a3dec823002d) (w 0x20cc00b47c39056 0x1f2641b80168f8b 0x1fa00bc84b002d 0x3403f400b8016)) (q (w 0x3e007807e801b 0x6a020c02b0081 0x204020401b8056 0x6e040801a8057) (w 0x112020c023008d 0x8c02440458046 0x126125808c808f 0xca03fc0270edd))) (q (q (w 0x1f743a940338046 0x1d4e1bd8a24811b 0x1daa3afc7f90ebd 0x1f843b6476b8fd2) (w 0x1dbe40087768edb 0x1e223bbc7df0f0d 0x1fb43c647878fc6 0x1e3640287a88f13)) (q (w 0x1eca3d4c8110f61 0x1ff43da47b19012 0x1ed640687ba8f67 0x1f0a3ddc7e50f79) (w 0x1fc43e247bd8fd6 0x1f163fa87c88f87 0xeaa00bc807002d 0xb0c0db82a30ec2)))) (q (q (q (w 0x8c42da476186ca 0x11241ef47c98b5a 0x1f761668aaa8fa7 0xa6c14c8239034d) (w 0x1923fcc0b90fdb 0x201627985070f92 0x1782403c19913e1 0x237a406c5ad0f92)) (q (w 0x204e46b88d309aa 0x25bc4aa84d7114d 0x1fe600887f8902f 0x206e3d984d50f89) (w 0x207e26a84ed1135 0x2412411c22b0b5d 0x20ae33788278ce2 0x1be03785031009))) (q (q (w 0x227a402c13f0971 0x207e40f894d09ba 0x20be44e80cf11dd 0x11a403c8071191) (w 0x207c40b40478112 0x229c27589328113 0x13b444b44eb92de 0x13bc44f4817925e)) (q (w 0x13ae275881709d2 0x19c440bc66b1225 0x18b431885ac9067 0x9c012829a906f) (w 0x20fe03c85589077 0x23ea421c48f0c36 0x211e463897d14e6 0x212e2de85bb12fd))))) (q (q (q (q (w 0x2612427c5bb0add 0xddc47348538b76 0x19b44af485786d2 0x19b4485486f8cde) (w 0x1f2410a49ab8ce2 0x121e03e84870b6a 0x16ba4f2c26d0b59 0x63a4f8c21304da)) (q (w 0xa62512c25704b6 0x1e32525c0c1069e 0x12544e34a5d8cda 0x84c09b4495892e) (w 0x1204245843694bf 0x2aee10285b094cf 0x25cc4ac852912cd 0x14ac296894a8a53))) (q (q (w 0x256c299894c8a57 0x2412294c5290a56 0x1f72295c6770cea 0xb0445747dd864a) (w 0xb4c4644ad9915a 0x197c56ccad90592 0x22cc16988cc95e3 0xb6416888ac95ef)) (q (w 0x6dc50e4af795ee 0x2c0e33e8966943b 0x9ac3b04b0b8cee 0x2c006875e8ec3) (w 0x1a2243bc877001e 0x146428b89b1141a 0x2c6618086689627 0x2c8e13582cd0755)))) (q (q (q (w 0x2c9e26584d31251 0x2c9c49e84cd125d 0x15cc5508290964f 0x664550ca311466) (w 0x21f442089c69653 0x2cb657b865e9657 0x1e9e2e380570f4d 0xa32597c1990ae9)) (q (w 0x2cc60cc873b8e76 0x125e2df84970c45 0xde007800b006d 0x19dc4c785051291) (w 0x2bc1474b339616 0xc940b483ac966b 0x2cde10485ae82d3 0x76259cc5e91239))) (q (q (w 0x77a121c243048e 0x23ea123c081010a 0x296a59dc92706ca 0x256252dc50b1362) (w 0x26342658b3d8c96 0x2cce599867709c2 0x263a390c72103b1 0x19dc4b94b3f8cee)) (q (w 0x17a446c4b339666 0xb4c5984b4191ba 0x2ccc18688329663 0x2d0e071810a9667) (w 0x1ec25a2c4410951 0x343b64b47801a 0x2d2e26a89589693 0x2c007800d0f0d))))))) (q (q (q (q (q (q (w 0x1164254478790c2 0x6dc4dc865e90c3 0x2d3e32c8990969b 0x2d463df89b50afd) (w 0x2d4e47386b511e9 0x2d5609a809b0185 0xa925abc19903b5 0x5325acc0c90ed2)) (q (w 0x10841fb414d864a 0xc945914b5b87b2 0x125604384949647 0xa3a5aec65910e1) (w 0x24c06b49a5934a 0x2d862828b0a96bf 0xfda5b1c4e11291 0x15ea5b2c3db08b6))) (q (q (w 0x5bc1d741b18362 0xb344914b6785ae 0x16fc5974b6985a6 0x1b8c00d4b2f87da) (w 0xd4c56a46e38dea 0x5f45474b6b95fa 0x2db628787f0951f 0x189a5b7c199048d)) (q (w 0x2daa5b8c087010a 0x6645594b6b8a2a 0x14d637f85349567 0x80237fc0a90da5) (w 0xa3a0c3c187043a 0x13ec4b2421d93be 0x9fc32049df8a1e 0x2dd60be810e96e7)))) (q (q (q (w 0x2dde006800f0069 0x10d25bcc65f1315 0x292c4f44b7b8086 0x2df6051828e93d3) (w 0x2dfe1528245054d 0x1e2a5c0c15901d1 0x6544dd4b8385e6 0x3400587b29377)) (q (w 0xc4c483487b90f6 0x268a5c3c671170b 0xb8404449a38626 0xdb437a4b8985c6) (w 0x1eb25c5c2a516fe 0x2c125c6ca7d1462 0x2c1618d831f04aa 0x23ec55981b71425))) (q (q (w 0xc0c17788e3118e 0x197a509c5e505f6 0x2e463118b8f93fa 0x1bea3b0c3270ec1) (w 0x15ec15382a30296 0x1e3c19889ed136e 0x1bee54b8ac1036e 0x1f363ca87cd0d01)) (q (w 0x1a025c9c4d11291 0x12e44a44b958662 0x2e525cbc0a1015a 0x2e66147873d0f96) (w 0x1f342b783e1172e 0xc0c49388ab0662 0x19c437d88c705fe 0x25f415c888b10aa))))) (q (q (q (q (w 0x1f3632688fb0c92 0x2e6e18d822f0641 0x2e7625c8b5515ae 0x2e7e01d8435126d) (w 0x231a5d0c3fd07fe 0xcc449382ff0332 0x2e8e15c8291051e 0xc6c190822f06c1)) (q (w 0x249c1b28912974b 0x2d5446382ff174a 0x12e440281b706c6 0x26dc4a482a7054a) (w 0x263c5d1873909a2 0xa2c324897d0572 0x256432688fb019e 0x2e8e4558b970c96))) (q (q (w 0xa9437bc6f70e8d 0xc7a5d2c365064a 0x12e456b8b550462 0xc8c3448b9316ab) (w 0x22344088a33051e 0x2e9e4558b970516 0xa941b18b9d1725 0x2e944898ba70e8e)) (q (w 0x204445580cf172e 0x2e7a5cbc28b111a 0x211c26681db07fa 0x1e3c3cb89ed0e4e) (w 0x231c0db8199152e 0x2e762db88fb12fa 0xbfc1818b97124d 0x192c4ac86630572)))) (q (q (q (w 0x26125cbc64d11f6 0x2d5457e89891426 0x2e744a4880514c6 0x193415c888d1022) (w 0x25f432589590cc6 0x2e5c332828b0c92 0x284c1918ac09427 0x2e5c46382b90b6e)) (q (w 0x25cc26589489427 0x1a241a48ad515ae 0x198c44688111426 0x211a509c64b12b2) (w 0x286c4da81db1742 0x1a24191828d0e7e 0x6644be88fb036e 0x33c4554b55918e))) (q (q (w 0x249c4db8301054e 0x2b0454b83250f1e 0x284c4898b550b6e 0xae45cb88c7036e) (w 0x192c4ac86650cc6 0x193447d864912fa 0x9842f1863c9427 0x16f40ec857b1312)) (q (w 0x286c4da8ac10b6e 0x664198828d0e7e 0xc044638927036e 0x284c4c78ba30606) (w 0x25f433286630572 0x284e32688fb0c92 0x92406a80cf0dc5 0xa9c0ed83ff080a)))))) (q (q (q (q (q (w 0x26dc39388470af6 0x15cc3c7879713da 0x215446381b70332 0x1b8e4be88fb1116) (w 0x1ccc0b5826f0761 0xcc437286e7138a 0x2ac0b580f68dcf 0x10640f784368e67)) (q (w 0x252425383f30c8a 0x3dc0b784d112e6 0xa3207bc9590572 0xcc41f082b9140e) (w 0x10ea0b7c98f124e 0x130437784730cde 0x1bb43bc86d30806 0x1bcc2dd85c300ae))) (q (q (w 0x1f2c3c9856e8877 0x203c21d868108e7 0x10ee067888b10aa 0x11ec1eb87850981) (w 0x269c201857908ea 0xdb437689c50da6 0x1a045bf82a50b86 0x10ec3e7874d0f42)) (q (w 0x215440780ab0146 0x65406783311116 0x2e5449340ab8336 0xf8437182ff07af) (w 0x192432589591426 0x269a21dc2b90c9a 0x26244e280f708da 0x10ec2db85bd0b86)))) (q (q (q (w 0x222c42a880f0e66 0x1d0438386650cc6 0xdb45bf873d0f96 0xa3c39c89b7054a) (w 0xc0c45580cf0662 0xf8437182ff124e 0x192432589591426 0x3de32688fb0572)) (q (w 0x1f3221dc3d90831 0xac07b44758b7a 0xf8437181d30836 0x192432589591426) (w 0x24da015c2b90c9a 0x170c373802b09b6 0x66c0e9888b101e 0x26dc5bf8a330ec6))) (q (q (w 0x5bc055828f0e72 0x22ac067833112fa 0xbfc49388fb0606 0x256450983e10dc6) (w 0xae432686490c96 0x10da015c98f08ea 0xac2b740f7894e 0x2ac147873f0f2a)) (q (w 0x249c455833102de 0xae437182ff0606 0x19244be864b12b2 0x284c1f0864d11f6) (w 0xd2456b402b931e 0x5be33c89848157 0x2ac3448ad70ba2 0x14144b38b0b1226))))) (q (q (q (q (w 0x198c5c9888d1022 0xae015864b12b2 0x22ac18183e10dc5 0x256415c8a130056) (w 0xae324864d0c96 0x2ae1ab835900c9 0x11d620184051351 0x15f223dc5930871)) (q (w 0x2fc14c46e3957e 0x15c2377c2fb0dcf 0xccc34046f38336 0x19dc3f445c58b8a) (w 0x1cce33588108e0f 0x1d061f683e71379 0x1d7a38fc5e90e3d 0x17242d6474d8cea))) (q (q (w 0x42c0a981828ef3 0xcc45554785821e 0x940118b428f43 0x105603d84148f9b) (w 0x1ed23e7c26b03b1 0x1c1c40847e98cd6 0x58c0ae831c8e0f 0x1b6636c865e9353)) (q (w 0x5f41e749bd8332 0x284e32f87b0940f 0x1f7a555c36f0545 0x9401180f3020e) (w 0x1d7a079c1650192 0x8442d74abf8cde 0x2dfe25c87c296ab 0x1ed255bc19b156d)))) (q (q (q (w 0xe0c15b4b938cde 0x9243124b97838e 0x178c3484b9d84ca 0x14be2f7852e973f) (w 0x1f8a0b4c36702d1 0xd4414e43679076 0x197a2f7c025004e 0x6dc1648a1f943e)) (q (w 0x2e8e27087b09743 0x1c00284cf16fd 0x2dfe01480250012 0x1c00286470f62) (w 0x19443e24ba58012 0x1c0028ba5174f 0x2dfc3fa4ba58012 0x10142bc4b7f8ca2))) (q (q (w 0x2eae328881a9753 0x1c1a5d6c74f054d 0x8c5ba4707974a 0x13843f84b75804a) (w 0xc6c0ac81270a0a 0x1406482a506c6 0xd043f282c100ba 0xbf45ba87fd0e0e)) (q (w 0x294202ec7b7136e 0x1740854a518d6a 0x197c17e80250046 0x1d5a02ec7e50582) (w 0x1d325d7c3390daa 0x1ed427387c30a0a 0x1ddc00280070012 0x1c00287b500ba))))))))) (q (q (q (q (q (q (q (q (w 0x1765d288110012 0x1725bac2fd16e9 0x1765d288110cd6 0x1d6437884570ae5) (w 0x1f6c00c82290672 0xa441468131074a 0x1ee45188a33137a 0x19ac0cc82c10cbe)) (q (w 0x1402e876d061a 0x2e944088009000e 0x1fa202ec7070fca 0x1402e87e30bde) (w 0x2e944088009000e 0x1aec2c9866880bb 0x1c1e5d287328bdf 0x132c399c64b0f89))) (q (q (w 0x2400380050fe2 0xa401284b90ffa 0x1d32014c05d1012 0x1ed4014805d89fe) (w 0x145d288110e0e 0x2afa014c009000e 0x13443e1870789f6 0x243da864b0fea)) (q (w 0x2db23acc005000e 0x192c3fa875909a2 0x2e9632388108eb3 0x1ccc3ac84d70ff9) (w 0x1cce0048007000a 0x2e923accac90f85 0x13b43d84ac986de 0x1c00287331763)))) (q (q (q (w 0x143c5c94bb38012 0x1ff40048007000a 0x13ec3af4b939766 0x2400380051726) (w 0x1fc25c9cbb30ffa 0x1ccc3d88b9309ce 0x1cce00280070012 0x1ed20a9c15301d9)) (q (w 0x142588b6d0e0e 0x29b2383c009000e 0x2cd2536c2bb06ca 0x133c3d84b35865e) (w 0x1fc40048007000a 0x192440047078e0e 0x1402e4801836e 0x143f48009000e))) (q (q (w 0x1c1c5d28009000e 0x1c1e10889ce80bb 0x24003805d174d 0x9741d049cf800a) (w 0x172451f801696db 0xff41d683230d12 0x32408384c902ca 0x1b7c33982a50f1a)) (q (w 0x1edc3e089b5136e 0x1ec43b7865f0f7e 0x94011864b0caa 0x1c02e87c50576) (w 0x1ccc3ef80050012 0x1f944e7881106de 0x1dba399c0290fd6 0x132432a83fd147e))))) (q (q (q (q (w 0x3240048007000a 0x1edc4da89b7054a 0x1ec400b865f0f7e 0xaec39986af0d66) (w 0x24003805d0f8a 0x273c408836f000a 0x1cce01487eb0fca 0x204439985370e99)) (q (w 0x1c02e87c5139e 0x243f480050012 0x204202ec005000e 0xc8202ec05d139e) (w 0x145d147338422 0x1743fe8009000e 0x1c00287590c96 0x13543d8474d8012))) (q (q (w 0x1743fe86470fd3 0x24003874d0fea 0x87c1d549cf800a 0x2e8e196828d1727) (w 0x1d7c28284cb0fe1 0x1433587b50cea 0x273c4088009000e 0x1d343fa805d0ffa)) (q (w 0xbe4400876c80bb 0x1c00280270536 0x1f943a6c0250012 0xeb23f8c05d0fc6) (w 0x9c14e832301e6 0x1f8c01487eb004a 0x3ce3f282a500ba 0xa8c02e874d0fc5)))) (q (q (q (w 0x1d9436d8a130fca 0x24003800501e6 0xfb407a84b481e7 0x15ec23c89a7138a) (w 0x1f6c3ec80190afa 0x1fc4324876f0eb2 0x98c133816702d6 0x1db43bb83ad0756)) (q (w 0xa7417c82fb0646 0x1f0432f88090536 0x1d3c3c189b50eca 0x3cc3a3874b0e92) (w 0x240038005004e 0x1f8c01487eb004a 0xae441d401980ba 0x6600c805d0fc6))) (q (q (w 0x1f940148ac90fd5 0xdbc5bf8810804f 0x1ec43f280290fd6 0x1c0028019004e) (w 0xd1c14e40198012 0xa612083aa804f 0xa202ec1850519 0x2dd43ef4029848a)) (q (w 0x143fa881b09ba 0x16b2079c009000e 0x17f42d640f5891e 0x193400c4167888e) (w 0x1b82122c80902d7 0xf8c2b9426387fa 0xf8e0cc8a0884cf 0x1d62238c471007d)))))) (q (q (q (q (q (w 0x1d360048007000a 0x1ee45188a9107c5 0xbac3b681990cbe 0x6426787c50f9a) (w 0x1ec43a684e70fbe 0x24003800502d6 0x1f7c5a180f282d7 0xb4c16a87bd0fc2)) (q (w 0x24003800505a2 0xae400c80250046 0xd9c011c16b048a 0x1ddc2738758804b) (w 0x9417182e10f62 0x1c00280230fc6 0x19a2002c0190012 0x1adc5b540078b2a))) (q (q (w 0x6d4121857a8013 0xfb41f389ba8033 0x96339878c8047 0xa62004c0050011) (w 0xbe40d340f3827e 0x4fc0b5c299053a 0x26c41ac85d1036b 0x1eca121c005011a)) (q (w 0x146456a87c309c2 0x1ec404689b10ba2 0x94121c0050486 0xb8e160873a848b) (w 0x1a2412186790f19 0x1d7c35a835106b3 0xd9e002808d0f22 0x158c34d864f0c31)))) (q (q (q (w 0x2bf40c080250f52 0x1cc03a8077011a 0x4ec002836706a2 0xd441e483cd05e6) (w 0x142c1ac875e804b 0x19ec3b5418186a2 0x1a2412287a90702 0x60457e878d004a)) (q (w 0x960028351011a 0x90c11b846b0bb5 0x941b383510d12 0x236116829c804b) (w 0x1d7c28284e10f85 0x1ec435b87b30cea 0x9435187a90d62 0x60613d81f4804b))) (q (q (w 0xa1a121c22d0429 0x116c2254245846a 0xd6615e86fa850f 0x117a1b3c0051361) (w 0x1403243e3800a 0x116e00289ca80cb 0x283222fc0050f21 0x145324563800a)) (q (w 0x1bee0028a2e8bb7 0x298a39dc00514c1 0x14136474d800a 0x4de002813684db) (w 0x2b5a3acc00515a9 0x1401c4791800a 0x1de00280768073 0x1ca01ac0050069))))) (q (q (q (q (w 0x140374073800a 0x1ece00289e480df 0x297a03ac00500e9 0x144f847cd800a) (w 0xde00280368fb3 0x2c4a3edc00514b5 0x1457e47df800a 0x1f8e0028b768fc3)) (q (w 0x27a2055c0050155 0x9a44e34005800a 0x1fae3fd894e8fcb 0x1dda3f8c2bb0545) (w 0x216c006800f0016 0x2e406081268eef 0x197c4f08a6e8feb 0x8400f85748ffb))) (q (q (w 0x2c00787ba9003 0x1a22404c865001a 0x1d6437d88118692 0x4cc093483b8a2a) (w 0x11ac0a0806490b7 0x26c633588fa90cb 0x9ac32f89fd0c49 0xbe417d80449377)) (q (w 0x50411780649397 0x4da4e7c31b0642 0x274e2d2823b13a6 0x1924f0c6d70f55) (w 0xa5c1a2c343068a 0x27a610985b293cb 0xc624f8c0130189 0x29a43ee4a09868e)))) (q (q (q (w 0xd541b34a0d8332 0x28be140863c9427 0x26ba52dc2df0531 0x296e1bd8a5b026a) (w 0x297e21b843b0871 0x3b2530c67510ed 0x298e087810d0132 0xa3a532c2bd1581)) (q (w 0x16ec2b84a698662 0x13542678a2c94df 0xc7a02cc0590d2a 0x88c1d546958246) (w 0x2a4629b8a60945b 0x1d72544ca9f1511 0x1f9201ec03d05ae 0x7440fa42d784ca))) (q (q (w 0x7f40c481aa8ebb 0x1d3c55547e583fe 0xb0c0db857b0f46 0x2b262e086e8953f) (w 0x10da56ac2d90cbd 0x1b9a56bc47b0876 0x1644424afd85e6 0x17de4f085f680b3)) (q (w 0x222442c1850ae1 0x2c4e32889e18c8e 0x2c1a1acc5bd06b1 0x31a5b5c2f7017e) (w 0x1e5452a4b758022 0x2dde10985ae94ab 0x69a51aca350861 0x191c02c4b7f8316))))))) (q (q (q (q (q (q (w 0x2c6202cca89111a 0x2eb43d1488d8d76 0x89411081d89513 0x2e9e1b787f0974b) (w 0x2eb605f82f70535 0x2ece1b781b70fe1 0xcc45dac2bb0519 0x2ee61bb82a2976f)) (q (w 0x28da01bc00d006d 0x2d404f4a3780b2 0x2c00787bc9777 0x1dba3dec059001a) (w 0x164006800b001e 0x10d423f8438977b 0x2e0604e8b8088ff 0xaa121c18b0485))) (q (q (w 0xb945cb402b8c8e 0x121e2478486972f 0x2caa0cbc2cd032d 0xb4c4de47ff8ffe) (w 0x11d60188474937b 0x147a00fc01f0045 0x185a011c51b00c2 0x19228dc61500fa)) (q (w 0x2d3a28fc059026a 0x16401b46158962 0x7f230bc25b006f 0x10c0ff4b2b8086) (w 0x2efe0c88a22969f 0x10d421b846107f1 0x1ed25e1c4191783 0x164006800f0016)))) (q (q (q (w 0x1bde37b89c2978b 0x25925e3c67912c9 0x4f41b04bc98cfa 0x4e423385249797) (w 0x12aa5e6c39f09f2 0x14925e7c47d08b2 0x13e409c8bd188c6 0x2c3f14bd3979e)) (q (w 0x19bc4b047e380b2 0x2f5e04e812497ab 0x14925ecc5bd1219 0x4e40924bdb80be) (w 0x57c1cd4bdd89f2 0x201e40388ae97bf 0x29d2457c1991161 0x11742264be18576))) (q (q (w 0x2f9633688da97c7 0x11ec21b83d90959 0x17bc18082ff008a 0x2f9e02c8593094e) (w 0x238a5f4c66b11c1 0x17c454f4beb8cd6 0x1944e9807497db 0x1124220811b0246)) (q (w 0x122c51b49d380b2 0x2fbe5f588e08917 0x19025f8c1c503f5 0x1642b2817b04da) (w 0x2fd606c807297e7 0x2182155c3770555 0x7bc022437788fa 0x218656b81ef80b2))))) (q (q (q (q (w 0x1ca56bc15f013d 0x19cc46d4bf781ca 0x2fee13f83d097f3 0x15aa5fec5970c89) (w 0x2e7437a4bff82fa 0xcd43404c018dd2 0xeaa601c7b90f8e 0x672199c33304d2)) (q (w 0x232a602c1b70372 0x19e446d4c078cfa 0x302e16588c89813 0xc7a595c5971655) (w 0x19d44714c0d8236 0x304633988e2981f 0x85a5ebc15917ad 0x112a609c015088a))) (q (q (w 0x1a60ac48507ba 0x2fa2003c2ff0d76 0x143c4684be98d62 0x235c00488db0d9a) (w 0x28c433588e109a6 0x238c00388dd0f36 0x17a42bc80590c8e 0x238c00388dd07fe)) (q (w 0x2fa433446cd8c8e 0x234c36688cf0b32 0x238c32488d90c96 0x1f6a366c2ff0c8e) (w 0x1f823edc0590d62 0x3ce02c834701e6 0x142428580ab0fc1 0x13844b14be980b2)))) (q (q (q (w 0x13843238962982f 0x256c28c893b1616 0x19f45f487e10a2a 0x95410a4c1980b2) (w 0x2fa43238b0a9837 0x277616289dc983b 0x305a60fc6970b59 0x1d6449d895b183a)) (q (w 0x19f460c83570f22 0x1daa60bc05917d2 0x164006800b001e 0x13842658ac49833) (w 0x3076323890e958b 0x244c3c88ac51201 0x1d644838be90a56 0x305c344834706ae))) (q (q (w 0x2b144894c2180b2 0x2fa42958901120e 0xd9c28a8519182e 0x2632562c0591842) (w 0x275436c89630cea 0xae4109819102d6 0x2b14079831f053a 0x4e409f85190a2a)) (q (w 0x16dc34383670ba2 0x3ce02c8be91842 0x2b164c3866b1311 0x305e335867512c9) (w 0x305c4c7866f12cd 0x1ed433587a89843 0x30961b786909847 0x2a4e3488a930af5)))))) (q (q (q (q (q (w 0x164286851100c9 0x4c437a8754984f 0x11e40a58221074e 0x640ec828d0522) (w 0x15ec2be82a3054e 0x27b44db87270e86 0x6642b9878f0f2e 0x2b9a3a1c2bd036e)) (q (w 0x4e45eb475582c6 0x1640078b4895cf 0x1641b385ae9693 0x2ec17982989853) (w 0x8f411d829e9857 0x8e40a0835c985b 0x164373829b000a 0xd1602c8344800b))) (q (q (w 0xa262b584630511 0x30be47881b712d1 0x177602c87910bb9 0x1642a78551158d) (w 0x1640078b46958f 0x30c611d829c968f 0x30ce02c80ab0d12 0x1261ac2390355)) (q (w 0x140c0324005817e 0x16c261bc0590a0e 0x10442c34c398b92 0xa3261dc58b0c06) (w 0x30f60cd85710452 0x15cc09884570dd9 0x274261fc28d0522 0x274618f831902b6)))) (q (q (q (w 0xf8a1b3c05906cd 0x16403243e380b2 0x1d1602c874480cb 0x112020c0590081) (w 0x16422d404580b2 0x117e02c845e88b7 0x176a2b1c0590ac5 0x16437d45db80b2)) (q (w 0x1cee02c873a8df7 0x9b23a6c0590e99 0x16409b426d80b2 0x1d6602c8758826f) (w 0x3a3c8c0590f21 0x164005400f80b2 0x3602c800c8017 0x1f323d9c0590f65))) (q (q (w 0x1643ec47cd80b2 0x1f7e02c87de8fb3 0x2aa3f0c0590fc1 0x16400440ab80b2) (w 0x20ee02c883a8013 0x273a4f2c05913c9 0x1644e549cf80b2 0x219602c88649397)) (q (w 0x2a02cc0591425 0x236a509c5fd0bfe 0x8945c94c119822 0x8a61148a2c9727) (w 0xa7241dc6b31075 0x2542516c2971546 0x19bc4a54aa38cf2 0x310e33a89589883))))) (q (q (q (q (w 0x31161a5834900c9 0x311e19f833d00c9 0x312618f815b024d 0xeb2625c67d1205) (w 0x83c0064c4d82ca 0x174e2e980aa841f 0x2d9a627c1a1052d 0x16e44a84b6784d6)) (q (w 0x314e35887de98a3 0x2aa10cc22f0431 0x1d342e986890a2e 0x19ec33c89048ba7) (w 0xb6c16588e698ab 0x2254162889098af 0xd24574489598ae 0xbbc176804495d3))) (q (q (w 0xd3c1a6806485db 0x316605d829898af 0x11ac11b8aff00c9 0x4ec4d9806495ff) (w 0x11ac3588aff079a 0x316e0d3829e95ff 0xa1262ec40f0991 0x343e24c5f8466)) (q (w 0xe23e2c00f0016 0x1c5c3764c618016 0x18ec11b82828ddb 0x3c3d447178c86) (w 0x93c3204c638016 0x139c272889698cb 0x319e22485ac912f 0x7d2634c0df056d)))) (q (q (q (w 0x20140614c6b84ee 0x37404f40c38972 0x31be0d2829e98db 0x315a638c4a70ad5) (w 0x6845f84c7388ce 0x19462b8c5897e3 0x10cc22c83de98b3 0x1754344443387e2)) (q (w 0x16340fe435786ae 0x34631458d8502 0x31d62a1853f18c7 0xdce1b98375134d) (w 0x133c4b9853712b1 0x280432f437589c2 0x31e635f8bfe98ef 0x31ee0cc82cd03b5))) (q (q (w 0x31f60ac809d01d9 0x31fe0af81590641 0x9b4606c3451819 0x1eca640c5af0b96) (w 0x2f12641c0650882 0x321e6318c858cd6 0x1daa644c79f0545 0xd2c0324c8b8ce2)) (q (w 0x323e336898a991b 0x26543fe4c919302 0x237c46488dd11b6 0x2d9c36f879691bb) (w 0x24e4271889a96cf 0x134444f4c93929a 0x135c49e4c958996 0x324e6498c951132)))))))) (q (q (q (q (q (q (q (w 0x260264acab31169 0x294c4a44c978cda 0x326e33989829933 0xbdc0624c9d931e) (w 0x263264fc297053a 0x2632650c9810ce6 0x19ac5a5c9731696 0x9ec11f4ca3993a)) (q (w 0x19ac3368984994b 0x25242658958994f 0x134c4b84ca992e6 0x19cc4ba4cab92ae) (w 0x238c1ac88fa995b 0x222c42a88c712fa 0x25c2657c66b06b3 0x32c64c789570a5a))) (q (q (w 0x2382549c1b71525 0x25ec46288f90e86 0xa5a659c851110e 0x32ac49a4cb585f2) (w 0x313e17c8c4e9957 0x238a655cca71955 0x26344638853137a 0x19ac4bd4853931e)) (q (w 0x32e63398980996f 0x231265dc9fb0cbd 0x19ac64d4cbd8cd6 0x236c0cc88be9937) (w 0xa5a427c573109e 0x330662b8cbf85be 0x73a617cc2f1175 0x213a661c18f0ca6)))) (q (q (q (w 0x28f449b4cc59462 0x25ba51ec95912fa 0x2664499895509a6 0x33265998910998f) (w 0x205a665c1350249 0x260a664ccc91666 0x33364d589110cf6 0x16ba1bac3751291)) (q (w 0x224a667c25d04aa 0x224e487890109ce 0x334641986771221 0x334e4638ad5124d) (w 0x335645b8ad5122d 0x2a7a66bcca71939 0x250c49f88b50bce 0x33664a088eb122a))) (q (q (w 0x229a66dc67312fd 0x16e44c34cdd89a2 0x32425c84b1306 0x27da66fc393072a) (w 0xb043fe49f78322 0x24d426c895699c3 0x2b061988ac099c7 0xfea672c4cf1281)) (q (w 0x2312673c42908c2 0x244447089250fba 0x33ae267895699d3 0x13844b84ced928e) (w 0x26c6654cef928e 0x244c33d89849997 0x19dc339890a99e3 0x1ad43204cf199e2))))) (q (q (q (q (w 0x133c272892a99e7 0x266e4ca899a99eb 0x266c47b82bb1245 0x33de59a87a69337) (w 0x25324e0c1b71381 0x6a411f4cf989be 0x33ee17b82988353 0x238a67ec6711219)) (q (w 0x262a67fc8fb0582 0x232a680c90f0ce2 0x29745e248af915e 0x247a681c00f14bb) (w 0xab40874d058ce6 0x13344ac42ad820e 0x1fac45b4d07926e 0x2cfc48847eb91da))) (q (q (w 0x34266838948967f 0x263256ecadd1251 0x1f0a685c90f0cee 0x19b44c74d0d899e) (w 0x33fc32f4d0f930a 0x9742d64d11931a 0x244c338898e9a27 0x262a68bccd11a2b)) (q (w 0x346e4c68d198cd6 0x238c10ec21d0cbd 0x347e005881a9a3b 0x348660c86711789) (w 0x2622691c2c50cbd 0x349e3358d2586b2 0x492694c3450539 0x34b609c8d2b82b6)))) (q (q (q (w 0x251c4ab84cf1315 0x33ce13f8cf29a5f 0x34b427c869919e1 0x1a661cf84ad0026) (w 0x1ec0ad83b309f1 0x34ce69684f89a63 0x34d6354860716e5 0x34de4b884d512ad)) (q (w 0x3c69cc00d1a3d 0x34f62828ccc9a77 0x2f5c27c46998d32 0x9746324d3f8992) (w 0x350662b829898cb 0x141c27c80131a55 0x119c1fd8b6507ee 0x350e338890e9a57))) (q (q (w 0x25ec4c58b4d1189 0x1aa45b94d4591f2 0x12b40098d329a8f 0x2c546904d49873e) (w 0x352c3078d209a97 0xe5e1cc83971a97 0xe6c5ef809f00e5 0x2cdc60f8ccf09ee)) (q (w 0xcac19388cc8733 0x30dc34b8398864f 0x352a1cbc505072e 0x2d6c1cb838b0712) (w 0x141425b842908ce 0x1a646958d4907e6 0x824592800c872f 0xe5c2828d168733)))))) (q (q (q (q (q (w 0x121c00743979a92 0x3482243c4ad002a 0x332428281630a9e 0x58c243850509f6) (w 0x1a641cb84f31a26 0x121e247800e872f 0x2ffa34cc2e10535 0x133c44d4b258d56)) (q (w 0xedc2b5489b89ce 0x50414e43b5876a 0xb840624bff827e 0x2522695c29d052e) (w 0x1926a4c9010cee 0x2ccc4894d4d8a02 0x4c2248d329a9f 0x35461648b4c9a67))) (q (q (w 0x13cc2d6848f0c35 0x35560af87e29aa7 0x16bc2d984470c35 0x1ee26abcccf0416) (w 0x17ec2d74cc5998a 0x2226adc20b1ab3 0x165c1838d5d821e 0x35864e4865e9abf)) (q (w 0x266c6488d639096 0x1fa443d4d6591ba 0x183c00587e98f8a 0x359410583990b5e) (w 0xe041c883931abe 0x183c58a4d67872a 0x34a46b34b158a9e 0x31f40834d678ca2)))) (q (q (q (w 0x357c14c831f0616 0x193c2ce4d5f8b2e 0x35a40f58d5c9ad3 0x359c11c822d1abe) (w 0xf841fb842d0ca2 0x30dc28284b708ce 0x141c1ca81830722 0x12b427d83970702)) (q (w 0x57c0b184c883d7 0x1dda6aec6590742 0x111c509887b1762 0x82c1cc85b30b5e) (w 0xe3c0c182ad1946 0x1b0c6328d5d0cb6 0x12dc28384fb072e 0x7ac2568c370a0a))) (q (q (w 0x162c214842d16b6 0x1322156c46707ee 0x8b418f84f51702 0x30dc19e8d2915fa) (w 0x32846628af09427 0x82c1cc81a89703 0x6a61868cb31702 0x6a45098afd0111)) (q (w 0xdfc1bd833d04fe 0xfdc2c582ad06fa 0xe5c23383e116b6 0x13ec0f58c37096e) (w 0xe820d4c4ad0a0a 0xab632c8d5d082a 0x335c10585810b5d 0x7ac28281a90b3a))))) (q (q (q (q (w 0x6a61cb84ad186e 0xfda20ac1631a61 0x355c66b4a138b2e 0xfdc2c88505186e) (w 0x119c0d48a13072e 0x12420d4c4ad03d6 0xe54007854f0c0e 0x17f400741eb8726)) (q (w 0x58c66b8ccf1342 0xf6c1ec8ce703d6 0x3a5c0c3970352 0x26fc66b4bb18922) (w 0x7ac5c084f9062a 0x6a41ed83d919ce 0x2d8c4b94b81872e 0x331627088ba9947))) (q (q (w 0x1efc64c8d0515aa 0x341665185730f2a 0x25e447b8bed1245 0x34144c689811186) (w 0x93c1c6823f0322 0x35744c84bed84aa 0x117c1a481eb17da 0x6a41ec83db07c2)) (q (w 0xfec2cb858b19ce 0xe5c22d84ff08ce 0x82c2d941eb9702 0x2e0422d81eb17db) (w 0x7ae0d483db072e 0xfcc66b8651198d 0x7ac28281a909f6 0xe5c0f58c3717da)))) (q (q (q (w 0x3a0f5c1a907b6 0x2e0666b83930a9e 0xe4c00786970921 0xf641ed8b8119ae) (w 0xe5c0d4841519ce 0x153c30984908d2f 0x2642309c393001e 0x1b1c3444b818caa)) (q (w 0x341622d834909fe 0xdf400785490921 0x275428d89911a0a 0x105434b84ff1702) (w 0x6a41ec83db072e 0x121a34bcce703d6 0x268418a84f902c6 0xc561ed85b3199e))) (q (q (w 0x23c2cd861319ad 0x1a5c27d850507e6 0xf641ed846703d6 0xe5c0d48315082a) (w 0x6a62c983f6811f 0x7ae1a286650531 0x10563368b95123d 0xe04659847317ca)) (q (w 0x212c0f58cd70722 0x12dc28285990b1e 0xc341f083f907ee 0x119c04781a9072e) (w 0x15bc5b3877683d7 0x2d2400b81070b7a 0x21ec3f18bc50f7a 0x2c540c183990016))))))) (q (q (q (q (q (q (w 0xd8c1c98381072a 0x10a42cc858f1aae 0x12dc2828c37085a 0xfe41fb84fb0a0e) (w 0x6a41cb83e116b6 0x7ae0f58467011e 0x1a22239c45b19ad 0x1242243c3490cc2)) (q (w 0x121c66b46138a72 0xc54047864708e6 0xa62047c39703d6 0x17c44bf41eb85ea) (w 0x179c4ba431592ee 0x351218ac3150bd2 0x23e449282c906ca 0xe5e488898b118a))) (q (q (w 0x492239c4fb0959 0x9e432045e78016 0x1a5e28284ac8be3 0x664470497f999a) (w 0x24441b4892496cf 0x34c623383f69a0b 0x248c46f85bb1419 0x243c4c088c31316)) (q (w 0x1fe40a9810a941b 0x266c4644153821e 0x138c4a247f9932a 0x243a271c96f114e) (w 0x2cdc03949958cee 0x1e1c1938b309a8b 0x2c5a48c19168e 0x27c06c8088864f)))) (q (q (q (w 0x8bc14e832700e6 0x16bc27b8205045a 0x11cc25b869b106e 0x12b461b8b371426) (w 0x2c5404786510bf6 0x119c5ad83f70852 0x194c1cb806f12fe 0x193c2fd84ad1426)) (q (w 0x10a46a3897f08ce 0x119c2568c3707ee 0x2f124bfc97f0bf6 0x35140324327864e) (w 0x16ca08bc117023e 0xabc0e74b158412 0xabe0d1818f0536 0x345a107c20f0b5d))) (q (q (w 0xdbc472497f92fe 0x8bc6144b3191fa 0x1a5c4bf4d4586b6 0x351e117829c92ff) (w 0x23726aec4890765 0x69414b48dd9336 0x359e29d89909abf 0x2f642ba82d314a9)) (q (w 0x342c45888af1196 0x23252acb3f1666 0x29542c085af045e 0x12dc61b864f0b3a) (w 0x25fc1f0859d095a 0x1644698408d999a 0x295650f897a8b03 0x16ba59fc6711211))))) (q (q (q (q (w 0x33f25ecc611040a 0xbdc0444cfd955e 0x33f2698c1a50536 0x5cc5834cfd9462) (w 0x1ee432f82b91336 0x3404044881319fa 0x2f646a58d311a6e 0x12dc61b8d010ca6)) (q (w 0x10a421083e10ca2 0x2342c0859b179a 0x186a046c97f199a 0xbf40c1442180f2) (w 0x63a2c0c1070216 0x23468b497f833e 0x2aee3088aba811b 0x1c666680710119))) (q (q (w 0x7d2046c00d1035 0x19dc4844cfd833e 0x352e33b890c9a63 0x345a698cd310bd2) (w 0xb54448407180e2 0x95c2d948918582 0x19ac48842578b5a 0x11cc0384d698cee)) (q (w 0x35ae33d898080e3 0xd26b6c67311e5 0x33744a240998132 0x1a5c038495592aa) (w 0x33766b5890e80e3 0x1a6a376c6ed0339 0x35ae1d98d5d0a9e 0xf241e682fd0e5d)))) (q (q (q (w 0x35be33889068e5f 0x23b448b83650fd5 0x2f6403247eb9206 0x35ce33889029ae3) (w 0x226e4aa889b15dd 0x88e31382230c45 0x2556020830903e9 0x249a577cb391241)) (q (w 0x3d259cc8e305a2 0x9cc11f40f5888e 0x244a6bbc2051aeb 0x27401a4b3b9676) (w 0x315c17882969af3 0x18de31b83ce9af7 0x240a569c1b715a5 0x3126bec901099e))) (q (q (w 0x35fe14e829705f6 0x2c9c4958cf91271 0x1c63238070964f 0x231c493876111f5) (w 0x1d86489897d1312 0x345a2bfc5e90afd 0x1d844c7407180e2 0x33e62f48a9e8ec3)) (q (w 0x261c462892511f2 0x1f441f4d8192f6 0x1c634b8070907f 0x360e2d682570c35) (w 0x29726c2c5fb1905 0x194469c4a5d801a 0x1d403b80731846 0x14ec66b4d398f62)))))) (q (q (q (q (q (w 0x36262a58cd69b0f 0x34a26c5c33b15f9 0x30dc584c3451612 0x23c2568467096e) (w 0x84c1904d8d80e2 0x23144de88e09b1f 0x2d9e5b388c49b23 0x23ea0f2c1e504bd)) (q (w 0x215446388e30e86 0x81c0c74d939116 0x23cc0cc82e29b2b 0x22fe4c088db117e) (w 0x365e479836f123d 0x17c630486a90be1 0x3666659866d117d 0x15ca46ec8dd1ac5))) (q (q (w 0x1ee4518884f16ce 0x2632427cc91165a 0x79411f4d6386ea 0x139449741e58406) (w 0xdbc491492f89c2 0x80c6ba4d9b91ee 0x22d26cec33d1aeb 0x24a26cfc8d10332)) (q (w 0x335a39bc92f0e6e 0x35d4032492f84ae 0x92c1e44d75988e 0x19ac6c04da18632) (w 0xcec17a8da09b47 0x14e429e800e9b4b 0x15242a6800e9b4f 0x13d44e780709b53)))) (q (q (q (w 0x273a6d5c467011e 0x82c68b4dad89ea 0x154428289bf186e 0x13cc12b80f5001e) (w 0x369c6d489911b56 0x36be6d584f304ae 0x13d4233808f139d 0x36c66d78505199a)) (q (w 0x26426c3cdaf1b0d 0x36c46d78d871b12 0x36263a188f69b0f 0x278a6d9cb9b19e1) (w 0x278e6d48cf10692 0x361c27f8db11321 0x116c4f18daa9b53 0x152c04784f51b0e))) (q (q (w 0x33224f1cdaf1b52 0x30dc0d489bf0416 0x164c1fd84fb0a0a 0x141466b89e308ce) (w 0x278c233859307f6 0x1c20d4c9e30c8e 0x24bc6d34cc99736 0x1c2497c4f308e6)) (q (w 0x13cc4d085b10416 0x13d40478cc89343 0x210c4d08caa9993 0x30dc66483f30352) (w 0x210e4f18649125e 0xfec2c78d5319ad 0x119c497883f1086 0x36ca421c1a913c6))))) (q (q (q (q (w 0x20fc1fd858f1aa6 0x210c22d84ff0a0a 0x278c27a8467011e 0x6a64f186470352) (w 0x2b4a2c7cc470639 0x23ec48989c113b6 0x25f44638985124e 0x278c32581a8907f)) (q (w 0x210e11785b28353 0x2e6a1fdc59307f5 0x30dc2d9892f89ee 0x81c40d87b09343) (w 0x311c18d83190246 0x30dc233808f00e2 0x8bc39749e389f6 0x335c13f89bf106e))) (q (q (w 0xf6c1f984f90b3e 0x30dc0d4808f13c6 0x26824f1c50509f6 0x213c4d0cc370416) (w 0xf840388d8d1426 0x278c2828467011e 0x278e5f68d16909f 0x30dc4278cd707b6)) (q (w 0xd4264484f8a0a 0xc8c6cc4cab8072 0x32ac5f682070632 0xc344e7812309ee) (w 0xf840388d8d1426 0x19642828c37011e 0x284e42781a908ce 0x25aa5d8c2031761)))) (q (q (q (w 0x335a498c93109d2 0xf6c69f8cc997da 0x119c4278b5b1426 0x141461b85070352) (w 0x26864d08cd6909f 0x213c2cd83f300e2 0x273a427c505011e 0x284e61b8bed09ee)) (q (w 0x17c469a8d3b168d 0x60c08380888be3 0x48c0908c7d0be2 0xfdc4e7842d0852) (w 0x30dc25b850700e2 0x194c233865109f6 0x1242214c84f011e 0x10b6303869b0c66))) (q (q (w 0xfcc32884fb198d 0x3592214c84f0852 0x81c18c8c470ca6 0x284c5cd81231a72) (w 0x166c1f980711b1a 0x23c1f0884f0852 0x13ec2828c3708ce 0x14144f18c368853)) (q (w 0x335c214859316ca 0x23c4d045f18a0a 0x360c66b46338a0a 0xf6c27c812500f6) (w 0x141c31980710026 0x191c0d485f10a0a 0xd146bf40718852 0x17c63388d7c8853)))))))))) (q (q (q (q (w 0x215c59d46339a5e 0xa263308288909f 0x1404032839f1991 0x119c03881a9179a) (w 0x278e3198ca09343 0x15ac4f188371b05 0x49469f807b02a2 0x4c6738b5b1342)) (q (w 0x2f34280839f09f2 0x119c03883f90352 0x3c304869a906f 0x325a216c42d0d4e) (w 0x23763298d2f11ba 0xd144f1c1a5193d 0x226a46ec06511ba 0x10b42ce88dd164a))) (q (q (w 0x339c1f0812117da 0x1941cf84f90026 0x2d6c41b86510a02 0x1c41fc81a9179a) (w 0x3402216c08f08ce 0x19442168d2f0be2 0x33c2216c071106e 0x20de092807b1b06)) (q (w 0x6a45e684f90a02 0xfec1fc8013073e 0x26840388467085a 0xc62216c42d0c8e) (w 0x230a46ec62d1762 0x213444189791b12 0x23c46e86889343 0x116c1a48ce716b6)))) (q (q (w 0x6a421684f90242 0x1c41cf846707f2 0x3c13881e491bb 0x23742ce851b0922) (w 0x23c1a48bed0242 0x13e422d8ce716b6 0x119c1fc81a9085a 0x26420f2c071073e)) (w 0x142c5ad81e51a7e 0x119c0d4842d09fe 0x13fc4ea8071073e 0xf2c071085a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14942159955973048942596),(2,76170185867533629189955737),(3,136905372475561),(4,139103993340097),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,1080970574069645424),(12,108209781791902498289950756),(13,145140366901257),(15,210470662604424519479910858758),(17,138553499271380),(18,9334926305739763105938),(19,1139513522209980564),(20,11806208974138999431207),(21,136901613830197),(25,106663500726409),(26,106663500767378),(27,113261375971486),(28,109414427410578),(30,89464679944441726964629529),(31,12396644407632502292552),(32,13423018121),(34,11275534473),(35,13423149193),(36,131954281685163),(43,15089778950057228369924),(44,1139541013624791229),(45,954869236425367636),(46,11363464596172608692259),(50,13691617436),(54,14942214005766452543494),(55,1071985918897512661),(56,8707912667962621468869),(57,106663500832914),(58,106664373272722),(59,113812473921682),(63,12080996517),(68,136354475983000),(69,864779649745649816),(70,554661822732132098179815587961),(71,1062977619862528191),(75,1878015339741216787),(76,106663500767381),(85,139101912670389),(97,959374484850278546),(98,954848893111279762),(99,954862087519248530),(101,9298167936027264000180),(107,10256777031044749778962),(116,819742003801809042),(117,963870386419859607),(118,963870386419851410),(121,140754468823221),(122,1062978719642771663),(123,8892375602350102462600),(139,589330793994154389098380648603),(155,1071985916682657962),(166,96717644530288698228908057),(169,4340963073255496175081492915060872),(179,1085497268340744399),(180,96717644530287048760139807),(181,9187325324954648723604),(183,139653681234011),(184,10625756950164884652056),(191,1080969475564880040),(192,58337459977440638203625608),(193,1008911880453079196),(195,1342130966160039973),(203,1387144422915153961),(206,10773132750418941878306),(211,94569275629730),(212,1062977620131143877),(213,98967590576290),(216,1612349146650714147),(218,9187325324954648723613),(222,10846928735012546469922),(223,10847144907794660253730),(230,1035923583082487970),(231,1035927981531660455),(232,1035927981531652258),(242,9150648038180538507461),(245,1121502422705283220),(247,101716705083529),(263,8781713157804248031390),(268,1053946229137195179),(270,544968544019193876),(273,1657386792661942317),(276,11806407135271785529389),(289,102266259726501),(290,1080969476370210990),(291,1333096278779002897),(292,1396176911138742319),(299,129758144315567),(305,896282853212880934),(307,195717969240100),(310,132507057873052),(311,11216124826914795126824),(321,864788446912544936),(322,1080961229026328744),(323,981897982089142466),(324,616566683710492424974672396448),(341,11437553315291882373142),(342,628943061124601799112396365998),(343,569507128384858642279975641236),(359,1121502422638174372),(363,18776927656597554358921924727409786884),(369,544968543952085028),(374,136901614297225),(393,15033917536),(394,1080992568865448047),(403,5111781300646470593097262670610590),(409,96718677764131257546375213),(411,11363757330148387692569),(418,112162871140533),(427,1153060609002479789),(428,5152301546758361939615233331830842),(435,139104127639708),(441,118477608298068373619736582),(442,9371950412572107194489),(443,123159329726664),(459,623996741687014832859635843196),(460,71335294313361752313847966),(462,1144019871287689398),(463,14228742341),(473,128656686538949),(474,8302034746648737341625),(480,7416419872882147139734),(491,114857324674139622126485557),(497,1071985916615409820),(503,11953868503918762827842),(507,112163609419970),(508,116561924366530),(509,9187564044324886380741),(515,12027664488512367419458),(522,14020579443893569683509),(523,1035945575865450695),(524,1035945575865442498),(528,9372026984762097385631),(532,616558220159672806966648078482),(534,9298221990770214920389),(537,8560212598639050645640),(541,1035945575865442501),(557,16980336812),(559,139104395944129),(568,12396711969873451384904),(569,123709756580034),(570,2089303612203088261587729672962052),(573,9187564030580252770440),(575,1044948926493917320),(579,9335174027362258346157),(581,1004412131129745566),(586,2292152470062705267505270049783812),(587,1657386792662081613),(588,9187383865151929393302),(596,1008921229322191048),(597,1080987069898670284),(598,14228693186),(599,1139547610761666747),(625,1117015867118518392),(629,136354475868312),(653,1144046262788374758),(655,112161730027669),(660,1144037465285902431),(661,14631256191),(663,14093884491595690663998),(666,1947346557762028715567063146561542),(689,139101912703165),(703,13208440776058034765862),(704,554648220545602854194234163336),(710,72846303896839356083912840),(711,7527140881267734954138),(738,208915598417965),(745,1153060609002741941),(747,138554573168874),(748,138552693219412),(749,139104395894977),(750,8855504637149427892396),(755,7600896323567142273179),(759,1121528811856863416),(760,963886880973103225),(763,2555858464789129534723152861593606),(777,71939388288306286689861830),(778,136354475728981),(779,131405465313438),(793,9298276023519174672505),(795,633898146491870578942523408544),(841,1148557009241342140),(842,986391685037899923),(843,139102919368898),(844,824258248618221716),(850,855787295844130979),(869,14351864145614343290884),(870,1121502422168313908),(871,14499438098204019703812),(872,8191340768108928786603),(873,14647012050793696116740),(874,14794631044877875544068),(875,15089787958356128956422),(876,66527701696548),(877,3449209),(878,19932323896),(879,3547457),(880,544992184458739750),(881,188573156950054),(883,959370087072440473),(884,14315015698961427202052),(885,1541621601013594069809542570573828),(886,1541591888941272553707278082113540),(887,1121513417821560985),(888,14942204997467551956996),(889,195720317935661),(890,14351918195407746891782),(891,215420307399721715249061240852),(892,14610172612439680614406),(893,139104396091548),(894,3416379),(895,982950083301467676342885597188),(896,3186987),(897,3252503),(899,1148547110146531482),(900,3186971),(906,3219749),(907,633898146676441610717519790248),(909,3252519),(911,38387564200831634094071849),(912,15347943297296510533668),(913,3449129),(914,1139516820946329748),(915,3547433),(916,3285297),(919,633893007081312119729128022171),(920,9445818464106941358256),(921,1058450378587496602),(922,3318087),(923,123159531028601),(925,130307833209004),(926,3449141),(928,1724175665335251888982071854546948),(929,2515273827054778924394453972156422),(930,131404995747998),(932,3449143),(934,1153060609002741948),(935,3547447),(936,3383611),(937,1139516821147672730),(938,122608164495519),(940,16980385964),(942,4665409825786960047547858786992264),(943,981891382267494490),(944,5152356033651359663286203113078910),(947,1148557009375559868),(948,20871847992),(949,873800593164091450),(950,873790697559441448),(951,1035934577795940454),(953,1153058407294771353),(954,3252551),(955,927837191354384408),(956,1139543212849717450),(961,3416405),(962,67706930276891641863372936),(963,927840490963058740),(964,900826588974825544),(965,869297544769216676),(966,1053948976305422442),(968,16980287660),(969,3449189),(970,3481957),(972,999919527357014163),(974,3449191),(975,2089281327771555914135819929124868),(976,11363757335096391540777),(979,2515296122368746694291070814126084),(980,1144020968852832382),(984,1116999371088609400),(985,1085498367852232860),(986,1135013769598091388),(989,873798394140835894),(990,927847088032825408),(993,954869784503271508),(994,963883581633183830),(995,3416445),(996,130857655943341),(998,1071985916682657955),(999,89464679908407982143356964),(1000,3383679),(1001,1058466322244468931),(1004,8892402629444485013660),(1005,1139547610694770881),(1006,1387144423317872681),(1007,1153060608600088769),(1008,1153060608599883932),(1009,113261375897751),(1010,70124486750212318741995656),(1012,5030592243528346397237098403053714),(1013,6288116494234704843226664334442552),(1014,828761848514101396),(1016,11437274093764252966950),(1018,8043739782374401204373),(1020,9150449851756031451193),(1021,11437445230550160171049),(1022,544997684500004920),(1023,569483248557709473859642834972),(1024,23891640325),(1026,14295793821),(1027,762626076966171254961583095862),(1028,927841590474686518),(1030,9298240007917838893258),(1032,1153060608666984621),(1033,1117015867252965428),(1035,139650460000314),(1037,8265105222005637136505),(1039,123159664853113),(1041,1071986469458288813),(1043,119859250700378),(1045,14631256189),(1047,8043600154838470156311),(1049,17047175293),(1051,5152326321881491039580970888159378),(1053,139104395993275),(1055,5152311464786228860986334154571889),(1057,1062978718233239725),(1059,108208232837426736717086790),(1061,138554573144173),(1063,9371810782839703068731),(1065,76776087821563464737161342),(1067,864791192536604731),(1069,981873240057274514),(1072,338961285152716275350657272241308573245592),(1074,15906349228),(1079,15705260157),(1081,13577312604387119996969),(1083,981897980142665818),(1085,8265069193209423577184),(1090,195720317820963),(1092,58337681405927365620793497),(1094,1121528813937238169),(1096,819738703185780789),(1097,1117009268303921210),(1098,864791194214801465),(1099,109961364316245),(1101,136353804877976),(1111,837768498012176421),(1119,74962034712087604405026876),(1175,986399931576574125),(1176,1053965471529771114),(1194,41210124826677110246101892497390469272),(1215,779216205366214819),(1224,136354475983060),(1225,123159665344633),(1226,136351925133432),(1227,864791196093849657),(1228,123159665246329),(1229,9150449851756030926901),(1230,117111143178393),(1231,6752269527285920612488),(1232,5030607089136008997052094830034997),(1233,15033172059),(1234,1715904447135522836),(1235,14462598659850004201478),(1236,1004406083547381919),(1237,15704998013),(1238,986402131338100931),(1239,869299194237984922),(1240,139650191564854),(1241,1067457577909444781),(1242,3481959),(1243,3383607),(1244,1697891148137685030),(1245,36574175502958527894716457),(1246,66527701671977),(1247,1062978719374139562),(1248,13208377722364716572713),(1249,11437373172956122243097),(1250,14499483139698522718212),(1251,1582216129875072045039775274549252),(1252,25300926532),(1253,136901614280841),(1254,130857655967946),(1255,112162938249370),(1256,981888085410529426),(1257,586854611093760847591421329563),(1258,140204377374932),(1259,17114595540),(1260,869298094726176922),(1261,2941239),(1262,3456780219553411529659257967432839583640895492),(1263,123709353328730),(1264,140202766680216),(1265,64080005230593712703373458),(1266,918837140670292132),(1267,1071985917487964323),(1268,1062978718233223331),(1269,3136275288292529184809),(1270,3383655),(1271,31132422646974139901181972),(1272,954870333856481429),(1273,1153060608667033781),(1274,9408852905719489896608),(1275,27985748036),(1276,3088681),(1277,25300598820),(1278,3088753),(1279,1697919189308276784),(1280,3088743),(1281,3137913),(1282,2924853),(1283,77379554359468630516039833),(1284,1139515171880214698),(1285,544966344794472468),(1286,623996741834588785449178038392),(1287,1058467972921188506),(1288,633898146196650613419950809241),(1290,2548021),(1291,1058466323385409690),(1292,77380661380311127192035504),(1293,3481897),(1294,1914090321684652073),(1295,544996034964029478),(1296,77380144655278989221634208),(1297,195721459277860),(1298,131403384914083),(1299,28253823032),(1300,3088705),(1301,77380144655277889508679840),(1302,614082641869839596455638401188),(1303,77380144857966264442167465),(1304,3416421),(1305,3416373),(1306,108206535606375260678373479),(1307,113262516822174),(1308,2924841),(1309,1612358493171146790),(1310,108208232837444331050614822),(1311,1612358493171146822),(1312,2916357),(1313,959375035143200932),(1314,1612349146651091017),(1315,851281496790900884),(1316,32644797438128138798669865),(1317,959372835851509917),(1318,70124486727690471777525896),(1319,1396207697866981431),(1320,76473450290568017609162921),(1321,128657088569428),(1322,76170812696508426030088230),(1323,8301904120816382165128),(1324,77380661380308926490812592),(1325,7121289991998452179101),(1326,76170960639796321621098642),(1327,70126184003807081819349128),(1328,981897980142665855),(1329,64684320570944889677881480),(1330,486421748796268585),(1331,1044957722989633672),(1332,11363757335096391540756),(1333,11363739320698083385380),(1334,11806208973589176557600),(1335,195721459228708),(1336,195720318197837),(1337,1612345296145539113),(1338,11437274092115052650518),(1339,77378373745326066475860128),(1340,70730351788226115544826010),(1341,196828622020711),(1342,13577312605488510672937),(1343,11437445227251558064150),(1344,206716306726965),(1345,1387139475112796180),(1346,936859236566106183),(1347,195726290624553),(1348,1616823056242884630),(1349,1612349146650828835),(1350,1657393389933281360),(1351,8302003213204337139848),(1352,68010305569566946797797503),(1353,38387453520383135225143337),(1354,70730351788226115544473747),(1355,195720317935657),(1356,1612349146650828841),(1357,11363577186163292930073),(1358,23892697156),(1359,4685968447310448222249),(1360,1878118146360385572),(1361,128657222492246),(1362,959370086870974611),(1363,1396220891603853350),(1364,1612350796187099206),(1365,11437553318590484504614),(1366,208915598811196),(1367,195721459277892),(1368,1396198901773959223),(1369,1603343596931948585),(1370,70730351788226115544768659),(1371,1387144423116546093),(1372,233653603721286),(1373,9408902456310104449197),(1374,3481969),(1375,981891382267494525),(1376,4612172442925030350889),(1377,136354072559723),(1378,139654890127472),(1379,9408956492909703970936),(1380,117269973957713831009583108),(1381,119860995194939),(1382,119860996030548),(1383,128657491050555),(1384,11437274092115052650534),(1385,11437445232199628939305),(1386,206716306726953),(1387,860274950338150547),(1388,819754099503210553),(1389,139654889898068),(1390,963886881912594516),(1391,72846562326919315621159088),(1392,1058459725174702275),(1393,104466155388989),(1394,119860995547220),(1395,12483518615),(1396,1139539911093215405),(1397,905331286368460871),(1398,1148550411903000781),(1399,8855473088856519991360),(1400,1693453527530406009),(1401,8301940162808614428822),(1402,1058450378654703791),(1403,864790095776915513),(1404,119860995530836),(1405,128657088274516),(1406,959372836119945369),(1407,76473745636633229967982779),(1408,1058450378654703779),(1409,139652607492155),(1410,8744810636617775857818),(1411,7416419872882147139732),(1412,7527127368819182772372),(1413,17047437371),(1414,11437373172956055117849),(1415,1153058407294894249),(1416,9150548947441380761753),(1417,17114595480),(1418,1062978718233108643),(1419,8560226109437932544153),(1420,1153058409375342745),(1421,9445818463007429746864),(1422,77378373745326615895974041),(1423,1153060609002922172),(1424,7637875394953573073032),(1425,96718234826099056934559785),(1426,9408852909567780593817),(1427,123159665344712),(1428,1878118146360385577),(1429,72845197051658138817970329),(1430,1693459025088544889),(1431,13134590733973505613865),(1432,7084387493899240202298),(1433,17047486523),(1434,11363577191111296720925),(1435,1071986469458256035),(1436,9371810779537410564153),(1437,9371810782839703584831),(1438,139654687866966),(1439,126456320467046),(1440,8855473082259450224692),(1441,7932928714642126176392),(1442,71032657030107717078442184),(1443,9150512897751291936888),(1444,7600842277073078861864),(1445,1144050659828088958),(1446,4464575970687949660201),(1447,70125113957525223174865049),(1448,1697917539570991142),(1449,9482765964655509110838),(1450,1071986469458370735),(1451,10920724722354997215240),(1452,680110068347633719),(1454,12281626641),(1455,10256777031044749778965),(1456,139654957015099),(1457,1144030862041358433),(1459,1135006073419169829),(1460,1116998264529788969),(1461,7859218298442515480729),(1462,9372022455321329320094),(1463,1333096279584350225),(1464,202317723713553),(1465,77380144857966262831554733),(1466,954862087989067925),(1467,1071986469458370723),(1468,1693492015000420408),(1469,8560194582591139291289),(1470,11363464596172608577555),(1471,94569476980901),(1472,136354945827028),(1473,869297544567750809),(1474,15033172026),(1475,15033409632),(1476,1008923976691802293),(1477,7890624882221308542132586534797318),(1478,13171484235866900537385),(1479,24764162104),(1480,4464621033075992297528),(1481,11806208975238511042597),(1482,1711436585125814325),(1483,869295345141883030),(1484,37782916652444047859163156),(1485,104466155413658),(1486,911217564834510601242796285999),(1487,1720506457818644542),(1488,544996034964021289),(1489,96725429056287803458363437),(1490,10920747242002669969446),(1491,11437553318590417379366),(1492,1612349146651091023),(1493,9408848390571903041657),(1494,959366237774971033),(1495,2515206977083842388215272709423108),(1497,93696436957034982704324649),(1498,11363487116369903132708),(1499,11363757335096324431908),(1500,11437553315291949621286),(1501,959351393294139539),(1502,1035941175671111782),(1503,195724143730801),(1504,8560244123836442230920),(1505,574473699359205628662618013832),(1506,1135020367473262716),(1507,138553095848043),(1508,138553095847995),(1509,9298023808193998979221),(1510,9298167941526634266821),(1511,131956429430987),(1512,1135030265628467356),(1513,76171182081805395611517137),(1514,131956026089584),(1515,102265051635863),(1516,1148547663123570861),(1517,1135030265628426413),(1518,8191340768108593004690),(1519,7084410014100092207255),(1520,11437274092114985525270),(1521,128656686538946),(1522,128654941069364),(1523,9187564039926839845057),(1524,1153060608600137909),(1525,139650057347124),(1526,1062978718233223341),(1527,139654889635892),(1528,70126220762172394527023240),(1529,5192893617573520432040601749684385),(1530,873787398823288983),(1531,968380583385489559),(1532,128654941085748),(1533,77380144655277889710039200),(1534,77380144848943669944123561),(1535,12148048029),(1536,2256065416017525220485614090073118354050607751473861279748),(1537,1697925786243702813),(1538,88255385108873683681992741),(1539,102266661724212),(1540,128654940790836),(1541,6715425557287482589209),(1542,8080592741425252483229),(1543,139650057068596),(1544,139653681676340),(1545,7637866384454172639403),(1546,119860459299015),(1547,16913219711),(1548,927843789497942074),(1549,860289794953273506),(1550,140200215773242),(1551,1148547663123792063),(1552,17047716058),(1553,1144052856837652626),(1554,14093884489946221781047),(1555,15101239468),(1556,1139541563380416668),(1557,869298094323507353),(1558,1067454278904684692),(1559,8486511180289757937703),(1560,1067456477927940244),(1561,9445872488607349317780),(1562,103915929772194),(1563,14698586284),(1564,9335137999664885350570),(1565,1085494517682479270),(1566,1603450795893104685),(1567,65804007091776245198062173915598422020),(1568,119861129748566),(1569,139652338770006),(1570,139101912670395),(1571,112163139592379),(1572,65893504672012992762839186),(1573,117660227166294),(1574,11806641322452408827960),(1575,1121499673456353443),(1576,1053959968133062742),(1577,1139547610694721729),(1578,14631256171),(1579,112163139592373),(1580,7527140877968797434009),(1581,56826302738952798155849876),(1582,999917328669417622),(1583,1080961229026295973),(1584,7600954881358488158366),(1585,1144027566728003710),(1586,9445818463005819003055),(1587,1071986469458632899),(1588,7010591510957521100953),(1589,58337459986447837458366600),(1590,968358592548864147),(1591,6936804533563641110676),(1592,9445818456959444656288),(1593,108314848895157),(1594,9371959421970586910846),(1595,24093073464),(1596,8892344075503913148569),(1597,10920765254751643549704),(1598,117659959255191),(1599,102815747006615),(1600,72846562340426815028764842),(1601,8892402629446632571036),(1602,1135020367473262719),(1603,1144052857643057310),(1604,421967250374600801396880600072947041959940),(1605,873800593164091517),(1606,1139522868595876012),(1607,138555109081195),(1608,138555110015096),(1609,123159665344664),(1610,107602220121856116385284149),(1611,136355146342520),(1612,139653681938516),(1613,16913350783),(1614,139654890078332),(1615,64080005230591513344573586),(1616,139654621642872),(1617,1144037464882528377),(1618,71333744647247422305935524),(1619,17047568509),(1620,1144037465017450622),(1621,999917327796682898),(1622,128658296528998),(1623,628943059907026603956870455354),(1624,9372081019710214209631),(1625,623991299749885082857206480954),(1626,1121499673456353444),(1627,138553901178982),(1628,136355146358904),(1629,66525017341988),(1630,138549740429352),(1631,869298094457921700),(1632,918840439138066596),(1633,77077507286426321207722147),(1634,1008898683628593192),(1635,136354475983048),(1636,9372081026306479186093),(1637,102265185853589),(1638,16913350842),(1639,129758144225455),(1640,139654889685119),(1641,13873095563299326509177),(1642,13872915419314231648342),(1643,17047716074),(1644,4868357730335843371835618782863444),(1645,131957099847792),(1646,136355146842232),(1647,1148531167496462499),(1648,4464621031424040296501),(1649,1135024767264325753),(1650,1053958869158281303),(1651,128107333427397),(1652,93096586134132991183880316),(1653,1135024762164027477),(1654,1135024768069632121),(1655,1135030265627771001),(1656,17047568570),(1657,76473450493255290950525101),(1658,117661166936149),(1659,28135289317286803336224600120425972050815743033348),(1660,4685981958109330333737),(1661,846776247090618516),(1662,55617081735402543207702664),(1663,9371765743541136859193),(1664,138555109621880),(1665,76170960639785325699514514),(1666,9298023806541174374463),(1667,1144031966519083093),(1668,1144031967324995710),(1669,139654621249656),(1670,7822293274650800496727),(1671,139654890078334),(1672,13873095594086592053374),(1673,1062978718233256111),(1674,139654889685118),(1675,17047716026),(1676,138555109138552),(1677,139654890193016),(1678,76773430940915565561577492),(1679,554661822732132098180084121721),(1680,1135020368278700190),(1681,206716306726967),(1682,5152326320066331323638861588832314),(1683,628946083992472085405134463034),(1684,918837140468826260),(1685,64080005239605309669081234),(1686,105015843971218),(1687,1135043459902242940),(1688,1080990366889402479),(1689,8670969634170376544442),(1691,1135030265761988729),(1693,8265105228603512307833),(1694,128657559036090),(1695,67103463630901187827941532),(1696,918840439205175444),(1697,136351925117048),(1698,626469599635503999223128817820),(1699,815246651786821780),(1700,139652205330516),(1701,131953878622320),(1702,123709756637356),(1703,139653010636926),(1704,544992183921860649),(1705,628946084214071732561382170798),(1706,113262516879511),(1707,5152326321881675633140641840980141),(1708,1148550411970240682),(1709,9408924974860211806381),(1710,131407344656581),(1711,846777897163530409),(1712,66527701794872),(1713,9372063004762285179006),(1715,9408956492909704298708),(1716,16912957567),(1717,77380661348776582005170366),(1718,128655075303478),(1719,123157785583712),(1720,9408902456310238666908),(1721,117660227444822),(1722,71334150498142738969821340),(1723,71335294196275858717909156),(1724,106663500800151),(1725,918840439003750564),(1727,75263454537274165730443410),(1728,623994323835375601401323315324),(1729,76775645045663053291045066),(1730,9408924974309382127772),(1733,959372836052836505),(1735,1058450378587398298),(1736,9297969753449839927404),(1737,5152182703909684722291474061361210),(1738,842268249215500451),(1739,8633941017688607113279),(1741,9150449851752474673215),(1742,8707732500335073534116),(1743,954862088324022309),(1744,77378373754336014912389295),(1745,76171182108810498217934975),(1746,77380439803184168775884975),(1750,1004423127118627003)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2176902 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x794216848708b5 0x13e42858013106e 0x119c1fc83fb073e 0x10b40f281a900e2) (w 0x343a038c1e50c8e 0x14040328bed0cd6 0xe7c32a8bcd1a5e 0x6a623380710352)) (q (w 0x24bc0d48cc9186d 0x345c04781a9186e 0x13fc5c08070811f 0x13e2047c08f0a0a) (w 0x23a0d4c00f0242 0x1c432480710c9e 0x1ec46a8876c811f 0xd820f2c7bb0ede))) (q (q (w 0xb645a643fb8472 0x23144c5892511f2 0x2dcc032442d92f6 0xc7c12a8216890f) (w 0x18c5ed44918636 0x20de221800e8edf 0x30da46ec239186d 0xb74454492f9736)) (q (w 0x2d6e27e8d4c9427 0x2d5257acccf15e9 0x13643c44b558bfe 0x34007800b0f8a) (w 0x2e060058b4696cb 0x36525d8c2f318b1 0x1da352c33d0d4a 0x117429249ad935a)))) (q (q (q (w 0x30dc5ad81410a4b 0x48c5cd831b09f2 0x260c554898697b7 0x316620583de9553) (w 0x111c2d7825b0c35 0x33264f48213031e 0xf7c2d6848d1b05 0xe340064d358892)) (q (w 0xffc4ab4d39871e 0x35445a44d4d926a 0xe544048bbd168e 0xe4c00583630726) (w 0x26325a3c3950722 0xcf44d94b499b36 0x24942f48c249367 0x2b14335897b11f2))) (q (q (w 0x22c416488e49acb 0x234416088ea9afb 0x233c16088e89b0f 0x235c16088f091d3) (w 0x363609c84f89b13 0x222672cce512a1 0xd26ccc991133a 0x14dc2644d9b81b6)) (q (w 0x36a632c8cc69b4f 0x36ae48a84cf122d 0x24a26d7c6771201 0x225e44b889909de) (w 0xa4a494c40b0071 0xa42149c0af065e 0x65c37fcc3f0dfe 0x26d451989bd0362))))) (q (q (q (q (w 0x28c42b983e70f7e 0x664169865f0f72 0x1e9461e85c6987f 0x33da2e3c2d30dea) (w 0x17cc2e383710452 0x1f0436f8a33187e 0x1efc4da8a1b0032 0x28c42b989bd08ae)) (q (w 0x664169865f0f72 0x6c461e86fe8033 0x1efc4da8a33137a 0x1ee4518857307ce) (w 0x6c60cc82d30cbe 0x8a635f817d18e1 0xdc61f685c30add 0x25ac28284e11281))) (q (q (w 0x170e3398cd709fe 0x25aa2e3c22d16fd 0x2a7403846ff89c2 0x17345ad47a587c2) (w 0x217c1698b6e953b 0xc4017857c96ff 0xc641058b5a987f 0xec4433832319ef)) (q (w 0x214041836306d2 0x36ce10580649b63 0x315c1bd8a5b0632 0x2d6c2e68b7294b7) (w 0x239a6dac4a70d7e 0x36c41d74db78cb2 0x21a26d8c0850106 0x6dc4318db11982)))) (q (q (q (w 0x20412381dd0322 0x147c14e4cc1810a 0x2c0418d820b034e 0xd8c68283450632) (w 0x23e40bb8a768a3f 0x17f42ff8a99178a 0x315c6da85e30c5e 0x5dc3bb462f8d7e)) (q (w 0x31e42b585fd0bfe 0x29de25386bf1b6a 0x24546db84cf19a9 0x36c632c88f89a0b) (w 0x23c26dbc66b19dd 0x36c46584db98cb2 0x2e1633b8b849b77 0x19644754dbd89c2))) (q (q (w 0x370622f89149b7f 0x2d3447c865919d5 0x19ac00c88e10a3e 0x290427e85a10c3e) (w 0x26d461f87b91462 0x176432f83a50f7e 0x13f46608b7e8033 0xc6408d8db28a3f)) (q (w 0x6c2660c31b16ff 0x18bc6da88e10bc6 0x290427e866b124a 0x26d461f87b91462) (w 0x642ec865f0f7e 0x286c2e1859f0a3e 0x197c3e086df0f7e 0x6c633588868033)))))) (q (q (q (q (q (w 0x9e41be8bf30799 0x1afc623851f8bfe 0x33443358925178a 0x315c5bf89ae9483) (w 0x121e1368486935f 0x238253bca771a09 0x19ac27e89250c5e 0x18be53b87bf136a)) (q (w 0x18bc29e85391481 0xb6416482d305ba 0x170c2cf84fd0032 0x2d3447c40199b6e) (w 0x18be4d78a5b06c6 0x323200cc0191979 0xc7a4d7ccc115d2 0x11bc2bc4a4189ee))) (q (q (w 0x82c5208c3894b7 0x2ac079845b0c5a 0xcbc22b87a69483 0x28cc14681970ae6) (w 0xb6456a87b91462 0x367c6e08197937a 0x1fbc4808a4111a2 0x187c33b8dbd10da)) (q (w 0x13fc284867f0b42 0x290466288b49483 0x662e1801909fe 0x32dc27f84e112d1) (w 0xeba00cc019127e 0x3302520c083010a 0x13b44544a77868a 0x65a5bfc99d169b)))) (q (q (q (w 0x24945bf88e116ce 0x2e144058887118a 0x18ba0cbc5a10cd6 0x2eba317c99d1426) (w 0xa4414684570262 0x28c45198573187a 0xb4c4de865f0f72 0x231431788e116ce)) (q (w 0x19dc335880b110e 0x187c0cb83a519a2 0x6427d808f0a06 0x30da0cbccb70b86) (w 0x640cb862f8b9a 0x6600c85050b86 0x1ec20cbc44918b1 0x17cc5d445c38d2a))) (q (q (w 0x2c042208c468be7 0x8440054a1393d2 0x2f6c50b83210a9a 0x1b442d84ba98246) (w 0xe345c084470bfa 0x319c3d846d1871e 0x4844974baf8f9a 0x6468c4bf39702)) (q (w 0x2cdc4df85c29873 0x1a2422d862d0416 0x12cc14845c38156 0x6dc3f887471466) (w 0x25e447b8b491342 0x2da40cc8923128a 0x1b444d744b39186 0x237c186867f0966))))) (q (q (q (q (w 0x6461c85090b86 0xe340b38b808da3 0x1b4425989af02c6 0x19fc18685c311be) (w 0x265400c8c390a12 0x141461c845f0032 0x12ce00c8cb91872 0x12cc61c85c91971)) (q (w 0x33d456e40198032 0x24d427289468967 0x170e00c85970cd6 0x16ca368cc0d00c9) (w 0x2d540d447f18882 0x1b424bcc44902ce 0x2b5c00546d18fe2 0x4fc03247f197b6))) (q (q (w 0x27a256bc4411343 0x19c447f4add8882 0x1afc0bb8a2a9693 0x2da622487c882ef) (w 0x303617e817d07a1 0x30e60cf8209047d 0x36a447484e91b11 0x29ec3d94c678cbe)) (q (w 0x28aa646c44907be 0x17fc1074a2b8d7e 0x14d2662c167001a 0x30e43d8414f829e) (w 0x31b229ac20b0d2a 0x315c1e447b1816a 0x13f414082f10d7e 0x170e2e18d1898db)))) (q (q (q (w 0xdec675cc471981 0x3416335893499eb 0x170a6c4c0190b2e 0x141c64645c389f6) (w 0x19ac27489709b53 0x36e22e1c5c31b12 0x34626c4c8d70582 0x141439b45c38b86)) (q (w 0x170c00c859709fe 0x25e41a485349a33 0x8726dcc27d0b92 0x13cc5f64dbd8142) (w 0x36e422d4dc188b6 0x6468c85c3132a 0x26542e48dc08033 0x662e18d190032))) (q (q (w 0x6600c8d191971 0x170e17881a503e9 0x3466623837d0799 0x19243dc00f10f5) (w 0x5dc51b817b0b86 0xa0427e8c6d1456 0x28ae101831882ef 0x2ed2636c2550635)) (q (w 0x1ea2502c573140a 0x82c4bc8b370d2a 0x318c090831e976b 0x2ed410585fd0bfe) (w 0x14045ad826d176b 0x1ea410886949b73 0x14926e1ccc518c6 0x1ea404f84f9027e))))))) (q (q (q (q (q (q (w 0xc6c18f815f0426 0x82c18f45258242 0x14960908525186e 0x370c3d484470f31) (w 0x36e44bc8525198a 0x173461b8b628a4b 0x244c6dc89730a4a 0x263c4c68d0f0ce2)) (q (w 0x165c46345258032 0x139414689370332 0x2ce432f87b91466 0x1e643d44d0f91c6) (w 0x343c1a2845d13d2 0x26140a0826d12f2 0x25244c783230cda 0x2c543d44799931a))) (q (q (w 0x1ca58ac4f70246 0x318c3f881ad1b2a 0x19042f185ff143e 0x2c5427c84470952) (w 0x2840cc88c70b2e 0x13ec361821d051a 0x30dc2e6897900c6 0x28cc4c7866d130a)) (q (w 0x2ce44c6865f0f72 0x8e411a834311c6 0xc8c4c68799186e 0x25f44c785251066) (w 0x13844b945258032 0x141427f8ca28f33 0x25e600c898d0fe3 0x14145b145258a4a)))) (q (q (q (w 0x263c6dc8ca6962b 0x69c0c586d09a1f 0x263468787989b73 0x371627689729a1f) (w 0x343a6e3c4e11319 0x139449b4d0f8032 0xcf45ad87989b93 0x64292898d1a1e)) (q (w 0xcf42e68bb49a1f 0x343c4a48c37194e 0x2ed600c898f0a4a 0x1c22e5c5cb15b9) (w 0x2ed44194add985a 0x14925dac019131e 0x358a292cbb508be 0x1e844714bb589f6))) (q (q (w 0xdd427688ab133a 0x28cc3d28bb512e6 0x334c16c87b91462 0x263c292898d124e) (w 0x14923d0c019118e 0x358a5dac019176a 0x22aa616c5250032 0x25cc6c58d0f89da)) (q (w 0x15242a68dc29ac7 0x23c4da8da91696 0x197c2db8c470f7e 0x214c16989bd0a06) (w 0x2ed46168d6311c6 0x14944be898d0f42 0x263c4198019118e 0x13644c647a18032))))) (q (q (q (q (w 0x165c49b853712b2 0x14963d080190a4a 0x149429bc4e912e5 0x26343d08597126e) (w 0x327a00cc9790032 0xd140d2820b0d2a 0x149628084fd16b6 0x19ac4ab47a19936)) (q (w 0x25e60d28b5a90a7 0x1672292c52519ad 0x1e8666880190f42 0x23e4064868f0549) (w 0xb4432c8da71aca 0x28fc49288e107fa 0x1f444db8ac50cd6 0x2ed63df87b7136a))) (q (q (w 0x197c3fcc6590ff1 0x214a5dacd1b176a 0x346c5da8c2d899e 0x32dc3d085d90032) (w 0x346c6db87a189f6 0x2fc0218b42976b 0x1e945bf4b4390a6 0x19ac4b887b91462)) (q (w 0x23e45a188a896ff 0x348c27684d50572 0x25c44928b7f0cbe 0x2ac42644b438cd6) (w 0x149c6588dbb0d1e 0x196426a88529563 0x28fc1fe8ab11aca 0x1edc4da87d1136e)))) (q (q (q (w 0x23841688a810f7e 0x261c49289711686 0x1e845da8cb70cd6 0x6468d859b0b3a) (w 0x2d0e109818e8f43 0x7d25bfc2c10549 0x25e43c54bb580fe 0x25e617886771222)) (q (w 0x23e45bf81bb029d 0x12ec6d386590192 0x221c428855d09e2 0x11dc4bc88e1185a) (w 0x26dc51f8a3b07fa 0x16743df87b7136a 0x19ac4c387a11a36 0x31aa0a7c0190bb2))) (q (q (w 0x25e447041c18382 0x11de32c88f90582 0x16740a7865f19da 0x6433587a11a36) (w 0x25fc432414f89f6 0x308c1098b011426 0x251a2ecc1971752 0x176442984cf09f6)) (q (w 0x6b464d8cd106c6 0x1f443d28a3b0d22 0x1efc3db8a31136a 0x17664c385e90f72) (w 0x197c23b84fb19d9 0x1674335814f0bb2 0x1e8400c8d1b0b36 0x31cc57e414f996e)))))) (q (q (q (q (q (w 0x17666db8477933a 0x25e63358b4d12e1 0xff455845d98bb2 0x1edc4da89b7147e) (w 0x23e4160865f0f7e 0x1964335897b11c2 0x188c2db89e892ff 0x2ea42498bcf1846)) (q (w 0x33441b18431032e 0x28fc34883fd1936 0x2af44da87d10f4a 0x1ee43df87b71462) (w 0x19ac4bd85e90086 0x53c2ec8ac512fe 0x16742cd8d1b0f42 0xb046d8497f8032))) (q (q (w 0x19ac470897f0cbe 0x346c3d0814f0bb2 0x17660a78d1b12f2 0x30da3d0c66b1a6d) (w 0x25e605f899d15ba 0x25fe4b484d5129d 0x53c68d85d90f41 0x13ec2928912829f)) (q (w 0x53c4c7859d0ce2 0xf5c47145258032 0x84c1b18ae287af 0x32404c82a5043a) (w 0x43447d8cff0142 0x5f40218659021e 0x25222ecc8e305fa 0x22ac27387a189f6)))) (q (q (q (w 0xf5c66b81970bb2 0x167429286711226 0x1f1c2de8d1b0b36 0x644c487b7136e) (w 0x1ee451887a5131e 0x133c3d043d7829e 0xf5c3d0c9590bb3 0x25621ebc14f1a36)) (q (w 0x19643d04a13899e 0x346c1eb85251a22 0x25e44a443d7829e 0x346c2ce82f709c2) (w 0x53c1eb89730032 0xf5c4b98d1b1a1e 0x1f1c5ca4525829e 0x238c54087a18f72))) (q (q (w 0x16f468d89270a4a 0x53c00c8989131e 0x343c6c588328a4b 0x263c68d84e11292) (w 0x48c3d8497992e6 0xa8c1b181368f63 0x15ec47d8cff0bc6 0x84c0c781ad0386)) (q (w 0x1ec40cb87a89563 0x2b763e48c368f63 0x335c55887b11695 0x1e9433881911226) (w 0x28c44da89b71446 0x25243dc87bf0f6e 0x166c292897909c2 0x25f41eb89730b3a))))) (q (q (q (q (w 0x6468d8989131e 0x19645a547b1829e 0x14944bc87b11a22 0x318a292c14f07ae) (w 0x2ea450b837f06fa 0x1ec60cb87a90246 0xf5c4b985251a1d 0x1920a7cd1b029e)) (q (w 0x139c45243d7834a 0x12ac21845259286 0x6944f28cf0914b 0x167417b850908b6) (w 0x53c00c86c717d2 0x2e1427688a292f3 0x1b1c5f489790ce6 0x53c27f814f0032))) (q (q (w 0x2d3627f814e92f3 0xbc41a88d5f08b5 0x25e400c859d1753 0x13fc3634979829e) (w 0x32e400c814f17d2 0x642ce8ba912f2 0x122430d4979829e 0x1241388c290b66)) (q (w 0x138448042718ba2 0x30b633b8ba9920e 0x13fc363850b0fc1 0x30b2635c019029e) (w 0x116c27f8c6b0692 0x188a616c14f0a0a 0x27b43d6857915d6 0x17a42b8878f1462)))) (q (q (q (w 0x17a43d28a3498e7 0x26d43118493146b 0x1ee43df8a31157a 0x133c4694c9b8bd2) (w 0x2a046d54cb191a2 0x326c32f87f91962 0x166c2ce804312f2 0x138449f47f98032)) (q (w 0x8e411a81f49963 0x343e2858366996f 0x31ac4ca85091889 0x246a616c14f185a) (w 0x2a02635c91509c2 0x14145fc8c6b1936 0x1a242db804317f3 0x336c0a78b4d0d8e))) (q (q (w 0x16742cd8979185a 0x326e6168cad0032 0x19dc2518c451215 0x1efc51889b5146a) (w 0x247c46d8a810f72 0x53c27d87f90b72 0x25e46168cdb0086 0x642cd8c9b0b3a)) (q (w 0x242a3fccc2d195a 0x14245fc8c450b72 0x53c0218cdb0cee 0x16742cd8979185a) (w 0x32b400c87f91936 0x1fe66168cb9185a 0x14145fcc4e11285 0x158a616c4ff12da)))))))) (q (q (q (q (q (q (q (w 0x30b40a74c9b8a12 0x48c03b4c2d8032 0x120427c8d3f195b 0x28d41fe8bcf0956) (w 0x1efc51889b5147e 0x13846c444818f72 0x28d432c8d86946b 0x25e40cb84810cbe)) (q (w 0x166c0a784ff0086 0x264461680190b3a 0x174413d8c39011e 0x1414284845b0a16) (w 0x16740a787f909fe 0x53c3fc8c9b0032 0x30b6339896a946b 0x141464dc4e114a5))) (q (q (w 0x53c51a84ff185a 0x25a42828cb0946b 0x28d60a78a3509fe 0x158c13d85351329) (w 0x23c0cb850908b6 0x28d42ce814f0ff2 0x53c68780190b36 0x9ec69a8534932b)) (q (w 0x19dc487834108b6 0x16740a7808f0a6b 0x2f44c84cb18032 0x13fc17e8043021e) (w 0x5e400c859d0b36 0x28d44ca8cb106ce 0x7423fcc7f9029e 0x32e20c6c253031a)))) (q (q (q (w 0x1a223fcca350ff2 0x224a4cac509188a 0x1b1c4ca87f90cee 0x640a7850509fe) (w 0x15242798d829127 0x32c61058694946b 0x358e46b84ed111d 0xb5444886151131)) (q (w 0x1f8a30ac65f1ac6 0x34fc6bb80e5088e 0x120421381ed0992 0x32ac2928cb10c2a) (w 0x142c28287f912f2 0x166c047819709fe 0x167422d827b1872 0x142444985630032))) (q (q (w 0x65e00c8a35029e 0x2f3c25584830b59 0x13fc0cb881e83db 0x24fa0cbc7f9029e) (w 0x65c450850509ce 0x228a0cbc7f9029e 0x139c49e44278ce6 0x139c529448189da)) (q (w 0x138444f4427884e 0x53c28284268a4b 0x22620cbc1970ff2 0x109a240c4810a4a) (w 0x65c282845b0ba2 0x224a0cbc14f0ff2 0x640a7859d0a6a 0x15ba00cc197011e))))) (q (q (q (q (w 0x62213c571003e 0x65c65c814f1a1e 0x65e0a381708033 0x149645584e71291) (w 0x53a00fc0a9003d 0x2d344b9898d162a 0x26fc3d440198032 0x18920a7c20b1962)) (q (w 0x2af42f6857b0482 0x2cc44b4241936a 0x190414e8073094e 0x82c115822d0736) (w 0x11245ad822f166e 0x1a6c60f8ccf0b5e 0x1a9c2fd853b0ca6 0xa5c0f981768a6b))) (q (q (w 0x315c6da82430b3e 0x333c2d785350702 0x13f434d8a9d02ce 0x642fd853b0d4e) (w 0x7ce06e803482ef 0x1ed229acb491269 0x5dc4ea46159916 0x154434d41778032)) (q (w 0x2c30a47a98716 0x224e3288d988ff3 0x23c0bb801909f6 0x226611783e2912f) (w 0x225a44fc05f186d 0x7920bbc1770c5e 0x356c00c41e58016 0x129c41186408c5f)))) (q (q (q (w 0x1fe244bc5fb0d4e 0x225c3b747f9801e 0x1d9a44bc0190b3e 0x17c2fd8c29045e) (w 0x225e00c88971143 0x16b45a3845d1981 0x2d6c06585fb02ce 0x116c0bb88970032)) (q (w 0x194431940cb912e 0x225c22d80cb0032 0x110419f8cc08197 0xe0431785ad1b0a) (w 0x3482319c0190bf6 0x1ea45b9849f17b2 0x1a6a44bc5fb0d52 0x19442d78c1b1ace))) (q (q (w 0x1aa42fd87a9198a 0x32c319845f112e 0x12ca065c0190b3e 0x165c259c0190ca2) (w 0x19c447240cb8196 0x116a451c8f9112f 0x12a432048a19142 0x59c5a2497984fa)) (q (w 0x28d62fd869b183e 0x28d651a854f0951 0x18be065862f186d 0xe5c3f584d51add) (w 0x1a9c34f86530ca2 0x26dc57b862f0032 0x5dc2cb8b2d0f6e 0x13cc55d83268fd7)))))) (q (q (q (q (q (w 0xc9e2a8854f186e 0x30dc00c82051ab1 0x59c3fc4a9d8196 0x74406c895495ef) (w 0x25560508653013e 0x1fac29a84e91add 0x6434f86a70c5e 0x185408b89548a6b)) (q (w 0x29ac646828f0322 0x2444470832505a2 0x2bdc29a897b124a 0x30dc2818b37153a) (w 0x32c04785fb0a0e 0x28cc2cf869f0c6a 0x319c3df89b50f72 0x1fac0bb80190d4e))) (q (q (w 0x2eec40f45358c5e 0x13ec61b8b3700e6 0xe6c5ef8449022e 0x1a6c3298ccf183e) (w 0x2bb42fd86510196 0x25e21cdc0190a6a 0x141461b83270b2e 0x14ec2a78aed0bf6)) (q (w 0x5dc06585350736 0x7920bbc62f0032 0x1a6c1b183891a66 0x34820f2c7a90ca6) (w 0x127c0f284f31576 0x30dc2438a350b2e 0x33142ed84fb0a0e 0x1aa457685fb0f52)))) (q (q (q (w 0x18cc0bb80cb0032 0x2d6c4c840cb82ee 0x19442e6826d0a0e 0x1d2065c0190196) (w 0xf3a0bbc3930f9a 0x1a9c44941e585fa 0x3332193c631011e 0x3c53c439b8196)) (q (w 0x14144ea44878bce 0x13fc00c839b0a6b 0x194400c439b8736 0x18563368ce28b3f) (w 0x34ba2cfc59f198d 0x1a9c498462f8cda 0x1a7c06586510c2a 0xcc445f46158032))) (q (q (w 0x260c46d8633923e 0x2a642d189bc8c6b 0x25ec47088f9118a 0x2cb43df89b50cda) (w 0x18d632986350b47 0x32c34f86150b2e 0xc9e00c83270032 0x167a27ac4f5125d)) (q (w 0x32c31a459f89f6 0x167c2cb80190a0a 0x17541a487668b3f 0x167c259461588b6) (w 0x18d630a80188967 0x18d467286530b45 0xe6c06584b30b2e 0x12ce2cf80190ca2))))) (q (q (q (q (w 0x32c4b584d512a1 0x34a22cfc0190ca2 0x1c42348c370476 0x194440f8d99017e) (w 0x13ec00c839b0966 0xe6e1ab845a80e3 0x1c432880cb19c9 0x194431744698032)) (q (w 0xc9c259839b00e2 0x167a038c4690032 0x19b469b432789f6 0x6419385050ca2) (w 0x18bc672432789f6 0x1c432880cb08be 0x59a038c3270032 0xcac53240cb84da))) (q (q (w 0x1a6c2fd8c96864f 0x11a60388d008657 0x6466e85c91141 0x2b72234c07108d2) (w 0x363406544b3888e 0xe545c08c97088e 0x64234898b0726 0x2ebc64b459f80e2)) (q (w 0x2f6c19586310c5a 0x64234898b0b3e 0x46c383432b80e2 0x2b1c6488b5504da) (w 0x1c400c84690656 0x116c2ea881080e3 0x11a430a80708657 0x117427c40718032)))) (q (q (q (w 0x54409985e688d3 0xe545ed80728267 0x18241c4869a8b3f 0x251c26889568b47) (w 0x185659f897a8bcf 0x240a316c0431509 0x19446b7867109aa 0x18c613d83c68c5f)) (q (w 0x2eea317c62f0031 0x18bc69b463581b2 0x18be27d80190ca2 0x35023d4c4411399) (w 0x57c08647eb85e2 0x8bc1ae481182aa 0x19442f8422f87c6 0x1ef21aec0190c5e))) (q (q (w 0x33b240fc8091a46 0xd7400c862f0ca2 0x18be22387c886bb 0x27604e84691529) (w 0x18620b8c71102e1 0xd7230cc07b00f2 0xd7427f80190a6a 0x110c09284f886bb)) (q (w 0x2302221c07b0026 0x14d649088f515a6 0x2032388c4890899 0xd7468048938f52) (w 0x141427f89d486bb 0x7a1aec35d0032 0x2b9c27c401f815e 0x230615e88de9143))))))) (q (q (q (q (q (q (w 0x23d64ba866d12f5 0x247e1ae864719a1 0x15ac531815f0c6d 0x11c180817d021a) (w 0x18de35c85930b2a 0x245c46982cd13d5 0x2a843cd4921916e 0x2fc17d8152925f)) (q (w 0x191c48f8d1482a7 0x8d414e491f86ba 0x3ac04f49318466 0x2556326835c81d7) (w 0x25e618a85e51309 0x229601c80771149 0x27364c78b6718e5 0x22aa4eac6711225))) (q (q (w 0xc9a4f5c95909a2 0x11ac2f043278b7a 0x179e2f388a8946b 0x1d72210c07b0841) (w 0x81603f82050092 0x1d764c385e9131d 0x255a532c25903a1 0x262253cc935099a)) (q (w 0x191c68b4a859a96 0xe6e356839a952b 0x2bbc42b852d1525 0x249c48b88e71166) (w 0x2a4e33b88fa90af 0x1d2c4da8a3b1951 0x2a4e54981b715a6 0x215c5498677118d)))) (q (q (q (w 0x23c467c891a90af 0x215c549c9731176 0x239467c88fc90af 0x215e42b89131162) (w 0x2c9a54ec5b914f9 0x2a1255dc91f09fe 0x2a161ae8abb0b26 0x2ccc48184cb120d)) (q (w 0x2ccc4844add9a92 0x33c43ed885695cf 0x2aec2c98a8515ce 0x215e4aa891f06ba) (w 0xd7442b8599164d 0x247c27f835d0c96 0x2ac11d868890af 0x215a4aac50908b6))) (q (q (w 0x13e21aec35d0c8e 0xd72388c0130e22 0x19121aec91f0a0a 0x25ca42bc46b08c6) (w 0x4d4062491f985a 0x19ac4b940c58136 0x173430e4a8592e2 0x218455dc6450c86)) (q (w 0x2d6c045807b00f2 0x1ae4253856b0276 0x10dc1ec847290c3 0x31c4082847b07b3) (w 0x10e2573c6b9094e 0x2c621ecc56707b2 0x2b9c43045678d7a 0x27ba430c6b90cd2))))) (q (q (q (q (w 0x27be47c88c516ce 0x19a2573c3030cd1 0xafc37b4aed85f6 0x2c6c25440ad815a) (w 0x33644a444a98c8a 0x256426589728def 0x2bde242843695df 0x81421c839f0b65)) (q (w 0x1a0c1388c3903da 0x1424285845b0d0a 0x193402187730fb6 0x191c56e42058606) (w 0x2a5427f864b04e3 0x2a560dd857a873f 0x15ea56ec5eb134d 0xec258cc5ed0052))) (q (q (w 0x2d3a58dc083010a 0x8f44324b3f85fa 0xa1e1ed828690cb 0x304a42dc15110b5) (w 0x150463a4b4580fa 0xb7e16f87248a83 0x168a4cdc28b1335 0xc3442745a38d52)) (q (w 0x177623585dc909f 0x25e25a3c5d519e5 0x9ec2e149798aee 0x5de30881768b87) (w 0x3692584c0631611 0x18c6194b4986fa 0x16a62d489d2969b 0x3682343c68715fd)))) (q (q (q (w 0x18dc2b349d386fa 0x229601988a48c6f 0x3222400c8011801 0x2bfe15280d501a6) (w 0xd5e35983570eb1 0x30aa4bcc61f12f1 0x1a1c257434f869e 0x26ee16c89ba8d0f)) (q (w 0x1bca2c0c0430b01 0x129c58b46f38b82 0x24ac1928920962f 0x2d3e00687c29243) (w 0x2c007800d0f11 0x2dce32688ec8f13 0x15640b081570931 0x55e021859914ce))) (q (q (w 0x12663ee8a1515a5 0x2856005800f169d 0x26225a7c3010bdd 0xac3344baf8b7a) (w 0x2f7e0228a5e9777 0xc16334864d0609 0x2c3a600c4cd11fd 0x19dc3b042ff85fe)) (q (w 0x304e4298958961f 0x742138c2711321 0x9360ff81fb049a 0x23e257bcbcf15ed) (w 0x193447d4bcf8cd6 0x191c3358ca89837 0x25c42658946983f 0xcaa60fcc1f12ae)))))) (q (q (q (q (q (w 0xcae1388c1f0d5a 0x8440bb84490b69 0x11240d441778c22 0x1e42a8859f1857) (w 0x1c1a2cfc1211b1e 0x167a0bbc1770246 0x19344754707872a 0x2bfa619cc25185b)) (q (w 0x100c616836f0576 0x1d243ce8a3f0be6 0x21b43f78c330faa 0x250c2f4852d122a) (w 0x250e5c68a968be7 0x24fc49e85f31291 0x17ce19586471272 0x17ca102c5990409))) (q (q (w 0x24e613883130996 0x116a49ec67312a1 0xc0c0fd81fd0466 0x24ac2cc8c930086) (w 0x254c3ce8a3b035a 0x6a57fc94f12b2 0xa4c4e286e51536 0x6641358b2f03be)) (q (w 0x1bcc57f88b7059a 0x1fcc3c987230e7a 0x2dca00dc95310e2 0x253c4ac85e9184a) (w 0x314431141df92a6 0x77c649855f040a 0x253c4ac85e9129a 0x1f543d7892b12a6)))) (q (q (q (w 0x2a7c5b9401b8036 0x17cc60f801b116e 0x253c32389590bd2 0x137c195893912a6) (w 0x6e2f98939129a 0x6c48b84cb1235 0x132c46b401b8be6 0x6e00d88d311a2)) (q (w 0xeba0efc4030af1 0x1242102c36b04ca 0xa4e1a280650236 0x2ba2195c1a508b5) (w 0xcac0d3823b1aae 0xdac331829686d7 0x2f321b5c34717d2 0x112469a82571aa6))) (q (q (w 0x268414c4491946a 0x2f6c27c83110882 0x11041a2455f8246 0x3d42ac8d830eaa) (w 0x308c51a86d10abe 0x9c417c81a50922 0x8e46ab83188abf 0x157c0d385c70476)) (q (w 0x3d46c1455f84e2 0x308c0918a3509f2 0xd141a184410922 0x2dc3d4806481eb) (w 0x124403d80730c36 0xc6c10582110742 0xa7417d80c5063e 0xdac2af80f5052e))))) (q (q (q (q (w 0x2de138801b0c9a 0xd9c6bf8d571b71 0x2824627831f0236 0x3d61098011068e) (w 0x36e2248cd81131d 0x3d40d081a3146a 0x157e138801b016e 0x4da2f9c8651969)) (q (w 0x19340e7825904b6 0x157c664818f0be6 0x9c400d80b70426 0x3466f859e816f) (w 0x191c05b455f82ee 0x32c0308a76816f 0x324a065c00f0742 0x119c3e9841702ae))) (q (q (w 0x1ec0d48755068a 0x6c05b82710196 0x84464040cb8892 0x32c61141578bfe) (w 0x2dc0ab864d0736 0x27a065c2710036 0x59a20bc0b301b2 0xe84005831b10ca)) (q (w 0x105c64941678246 0x1934065812302ce 0x9c400d80b702ae 0x23c454f88ba8197) (w 0x132c65489691236 0x23ac54f88b482cf 0x59c49f89151292 0x69c5ff8c830bc6)))) (q (q (q (w 0x2dc326839b0ede 0xd12065c0cb0036 0x34090831f0b96 0x84c0ab8c810bfa) (w 0x55c32380ca82af 0x2de138801b016e 0x9c41a3832b1969 0x55e18a86908197)) (q (w 0x132c4b48a9312d9 0x2dc065864d0dee 0x191c05b8cd70036 0xe6c05b8cd68197) (w 0x340a05bc01b0196 0x191c05b40cb801a 0xdac1cd80f4816f 0x6c13888530736))) (q (q (w 0x256449e80b712b2 0x2a1200dc647016e 0x6c3ed8adb0996 0x132c64c40b78c8e) (w 0x191c05b891f016e 0x214c3ed893c816f 0x191c05b89590036 0x2de68789948037)) (q (w 0x6a07ac23d06c1 0x19cc6cb401b8c96 0xaec152415782ae 0xaec16188ac82cf) (w 0x25dc54e88bc84e3 0x2af42bc891d12ea 0x55c3ea87d70f3a 0x2f8c27c4157862a))))))))) (q (q (q (q (q (q (q (q (w 0x19dc59886908657 0x2a7c472436b9a62 0x12aa1cdc8fd1162 0x167e21b843508c2) (w 0xa0a2e5c66b1151 0x946322863b04a2 0x24944628bb311f1 0xc7a2f9c97b11c2)) (q (w 0x1b4608d864598da 0x246c4788ad31175 0x71c0fe46e5920e 0x1cf60e881fc8def) (w 0x200c422887f138d 0x1782401c66d0eab 0x30aa45ec06100be 0x1ca48ac07900f6))) (q (q (w 0x24540908bdb1b1e 0x24765e788fa9237 0x82c48fc865063d 0x21945f6492b9aae) (w 0x2da49cc44916b6 0x19ac68340b78d5e 0x6c27f8adb14f2 0xc040be8a62929b)) (q (w 0x25d61398d1892db 0x238a321c24f0c85 0x3d418f402b8056 0x8ec0d549778462) (w 0x2686335802a932b 0x3d2214c23b0851 0x84409b49c78236 0x48c2e38d7e94f3)))) (q (q (q (w 0x2a4e18d83190236 0x246a54dc4fd19d5 0x349c2484a9f8a7a 0x6c49c8cf68923) (w 0x363c4e389e89273 0x2f6c49c8c231602 0x2a7c6438539088e 0x184a49cc01b09fe)) (q (w 0x184e24e8409106e 0x6c27f893919ad 0x271e27f801a9273 0xc0c52f856914c5) (w 0x15a62cc804315ce 0x253400d89c70922 0x1e403e864d061a 0x19ac2f349399272))) (q (q (w 0x27ac00d893909fe 0x24e400d84ff15b6 0x23844a188c49273 0xc543358987124a) (w 0x1f42b449439096 0x10c18188110742 0x22ac19880ac8ad3 0x256449388fb11c6)) (q (w 0x28743a549c79292 0x23e42f988c50eba 0x271a2f9c97b131e 0x6c27f85e70cd6) (w 0x179e326893906c6 0x15a418680b70921 0x253449c864d0bce 0x250c69244918036))))) (q (q (q (q (w 0x15a424884ff0be6 0x6c49c864d0bce 0x29da248c30d129a 0x19a43578cd709fa) (w 0x253400d859905f2 0x355c5ad45698922 0x4844958b5a8bcf 0x11042f0475d8742)) (q (w 0x9540fb85b5034a 0x1d7412e824f04b2 0x1abc2b48cd70bce 0x166432682f90cd2) (w 0x956248801b129a 0x6c54984fd0689 0x10a212ac2550922 0xd142f0805f1962))) (q (q (w 0x6c05b85e709fa 0x2dc27f8cd6816f 0x2de00d849104aa 0x164c43084fd1b59) (w 0x95600d894d016e 0x14f45b686430741 0x1934253825510c2 0x253405b85930d72)) (q (w 0xf844e640b78036 0x349c4bd89871966 0x2a6c05b4255808a 0x184c64344298036) (w 0x1943528d9d1846 0xc64090811b00fe 0x2f6c27e8c47139e 0x1a1c21485d70a36)))) (q (q (q (w 0x10a605b801b129a 0x311c4ba86d100c9 0x2f7a248c4a30aca 0x159635e82ff0ace) (w 0x274c2b4c4fd188d 0x321c24885650cca 0x1a1c21485390a7a 0x6c05b86bd129a)) (q (w 0x16dc6ab884a8853 0x15ac5ad817d04aa 0xdf46438539093a 0xbfc186842906fe) (w 0x1af427f894d0c9a 0xc7a12ac01b016e 0xa642e3817d018a 0xbd45a48c5f07a2))) (q (q (w 0xbfc12a82cf0676 0x6c05b86bd129a 0x6c4a680b717ce 0x95632580b7873e) (w 0x95217fc485085d 0xe7e32482558c8e 0xc7a214c4691569 0x18344f34469840e)) (q (w 0x48c2144491888e 0x82c2e685ae8853 0x159608280448a73 0x179e492836f11f1) (w 0x110a309c4630955 0x2f72221c4f90272 0x2a2453946438892 0xffc0db82c7019e)))))) (q (q (q (q (q (w 0x219411d8a42858f 0x153c2a88d208d0f 0x1b4605a84b88d4b 0x1d765398199125d) (w 0xca430c13b0305 0x12ca495c00b001e 0xaec4d244b38c1e 0x3a497c331172a)) (q (w 0x167a49cc54f0aa2 0x218453149438876 0x25d61988b98929b 0x34a41a1822d063d) (w 0x5b60b683ac934b 0x1134195806117ad 0x201c472444d9142 0x2286198821c900f))) (q (q (w 0x16ee4c085bb1315 0x18ca444c1731111 0xe4c27a46338cda 0x23845b382e2938f) (w 0x22fe45f866d11f2 0x2692319c63317c9 0x26ac67449cd8172 0x78c11f49eb9466)) (q (w 0xcaa0f1c27b078e 0x337c18c4a1d823e 0x18fa521c00d041a 0x29de13e81ff0476) (w 0x331a14fc0bf053d 0x1a52549c6510c8e 0x11f431f822b046a 0x48c214871109f2)))) (q (q (q (w 0x9f40d281fe8d2b 0x1a6c3038bf28e23 0x191c35485a30702 0x255c26e88a89537) (w 0x2ad61918a42953f 0x2b9e2d8822b0c7d 0x30da57fc6a30fbd 0x23e2597c5fb0a72)) (q (w 0x90c6a34b738ca6 0x110c03b85b10172 0x90e59b807d088e 0x2e02221c4fb1525) (w 0x18c61b4a938e0e 0xef41e18a62971b 0x10c4021859c877b 0x10341ef4b99885e))) (q (q (w 0x271e4e38ccc9767 0x24e452e4bcd8a0a 0x14142a8854f179a 0x29744e3800a94bb) (w 0x271e282854f0aa2 0x272252ec57912f5 0x18b45544bcd8b6e 0x18b64258d9112f6)) (q (w 0x31da554c1911ae9 0x238447c862d0582 0x265c55485708c5b 0x1b6e3c986db0cbe) (w 0x1b6c3e58ae30d01 0xe4c42585d70c5a 0x1f42558c370406 0x110c28385030a0a))))) (q (q (q (q (w 0x2e42554c64f0ca6 0x18b447c84930582 0x260c2f288e11096 0x124e329898712f6) (w 0x13dc09081a90119 0xcac1ca8836811b 0x194404684f9139e 0x2e62046c503138e)) (q (w 0x1b220d4c48d0906 0x179634d8319067a 0x197c3dc87c70829 0x81c2f28381132e) (w 0x19440d489ad1026 0x124c4258c37011a 0x191c22189c70a0a 0x2d43278aa90ca6))) (q (q (w 0x194404441a98972 0x6a632381a9082b 0x261c4708ce111f1 0x2ad434044939306) (w 0x1b6c21487cb00ea 0x2322f2c07d00f2 0x2bc2046c9c70852 0x2bdc27c462d9392)) (q (w 0x18b4021858118fa 0x1794046807b0ca2 0x212c28185070926 0x12dc22183f307c2) (w 0x14140d485d7011e 0x191c3298415138e 0xe540908b9a811b 0x26042828c8e811f)))) (q (q (q (w 0x236323808d0353 0x28aa249c00f1149 0x26b468145e58726 0x179404785050886) (w 0x18b60468c370686 0x5fc0f781f108fd 0xc6411f89e50702 0x179410381a3001a)) (q (w 0x48c4e6417f8686 0x140c047817f0c5a 0x267428285d7186e 0x206a0bfc08d0886) (w 0x34a409181a31956 0xfd461b84b7134a 0x271c221817f07e6 0x23632381a9011a))) (q (q (w 0x34f20bfc2fd0781 0xf74195408d811a 0x13ec04641a9890a 0x2b1c49c8d1e811b) (w 0x23432381770abe 0x14142a8854f0a96 0x2244605888e83df 0x81e308806e83e3)) (q (w 0xf064cd899711bd 0x7bc04682070d49 0x106421741ef8a0a 0x185444a8a1e840f) (w 0x190c32884188a97 0x110c25c842f016a 0xc240fb454f86ba 0x5dc2a780c28613))))))) (q (q (q (q (q (q (w 0x153e046807d00f2 0x153c0098651040d 0x1f40bb84ab06ba 0x23432785030886) (w 0x157c3838492840f 0x124e04684430966 0x2bc43df8ab912fd 0x1f2415b85e31a02)) (q (w 0x542248d33039a 0x10c08183fd0832 0x12ac52f842f01f6 0x111c5ee41cd86ba) (w 0x19440e642b780f6 0x191c25c8493056e 0x14142818c370886 0x7bc103808d0c9e))) (q (q (w 0x1c1c00541cd8186 0x1b4404442078966 0x7363288647039a 0x19440e686471b31) (w 0x124e4328c30839b 0x34045ec8bcd15e1 0xcc021800d0ca6 0x157c3f4454f9286)) (q (w 0xd742a7455182ee 0xfcc1f0808d0aa2 0x19432385050c9e 0x110c0e683f50a0e) (w 0x153e32889e10ca2 0x15cc457867116cd 0x154657887b91462 0xf844a180431a02)))) (q (q (q (w 0x193c323865106ba 0x153c32985050e0e 0x10540468443039a 0x27dc3dc454f8c8e) (w 0x234259854e8abf 0xa9c40388f88a9f 0x1ee43db8a33136e 0x18566808ad90cbe)) (q (w 0x1efc32f82c11145 0x255a316c7a50f2a 0x13545188953155e 0x18545788c2f0f72) (w 0x204c3168a5f0086 0x81a30ac3e11a02 0x32430a420782ee 0x81c05a84f7013e))) (q (q (w 0x1f4255864f0a9e 0x1414323880d0ca6 0x734046861107ea 0x2f6461b46158886) (w 0x191c30a80888c5b 0x2c27b86348c2b 0xfd4046862f101a 0xfd428380650886)) (q (w 0x7342a789e10886 0x22230ac6150a0a 0x183c4a185510086 0x81c680835d0c2a) (w 0x110c282808d0a9e 0x191c0e6864f07c2 0x2a922a7c6510ca6 0x17822a8c23d0476))))) (q (q (q (q (w 0x184403a820f0d0e 0xfd428284b300f2 0x83e046844307e6 0x18565c0800d1755) (w 0x63c66181e71285 0x8240d183e3052e 0x30dc328835d00be 0x191c30a870700e6)) (q (w 0xfcc28284b30c9e 0x153c107808d0886 0x12cc30a435d839a 0x191c221808d07e6) (w 0x18560e6854f041e 0x35ec5d6854b1a01 0x68c0c78cc3035a 0x1cc61b86530412))) (q (q (w 0xd742f186150e0e 0x2342598505041e 0x193c2a783f507e6 0x83e3238443039a) (w 0x18b41aec5510bc1 0x153c107808d0a0a 0x12ce22181cd07ea 0x2c3078243186d)) (q (w 0x27c07280888487 0x12cc121811f082e 0x2e4282820706ba 0xfd42a781ef041e) (w 0x2342218647039a 0x2dbc42e408d89f6 0x1ee459640e590be 0x1b8447a41cd93d6)))) (q (q (q (w 0x1604183810883df 0x1c62c58070840f 0x7ba107c04303f1 0x22fc021843507fa) (w 0x266c4ba41ef932e 0x237c4c585bb1246 0x22425c80a103de 0x97c0d685e50646)) (q (w 0xe4c32982030ca2 0x110c03885050c9e 0x271c2d186090c8e 0x7be0468c3704ea) (w 0x10520e6c1cd1419 0x168c28281cd16f6 0x2f7428381250352 0x1c403c89c703de))) (q (q (w 0x4963238443011a 0x6a620a8183040d 0x4c04e832b1996 0x141c0f78653024a) (w 0x110c03e80790b46 0x276323808d138e 0x25ea092c49f05fd 0x73631988e113de)) (q (w 0xc1c05080ed0211 0xff420881cd0ca2 0x127c21c842f0086 0x273a065c1830196) (w 0x32a0e6c121072a 0x27432985070a0a 0x234221864700e2 0x48c09284f88197)))))) (q (q (q (q (q (w 0x73406541258852 0x2340388503024a 0x32e4e386470886 0x49604681250885) (w 0x271c09280cb0185 0x191c221808d00e2 0x24ac01c84348187 0xcf40478a43001e)) (q (w 0x49434d8607186e 0x1c406186a90702 0x271c3238443011a 0x121a04ecd3d013a) (w 0x25dc34a40c3943a 0x14143288c7d01da 0x7340d48653011a 0x194c2838c37096e))) (q (q (w 0x191c04689c700e2 0x34f4221809d07ea 0x49602181068197 0x13e432881211a75) (w 0xe0434d8d6b0c0e 0x23435485a31536 0x18ec13f85de8353 0x35741d9849f14b2)) (q (w 0x6a466641cd8d52 0x271c282809d0196 0x2744ce8b12813b 0xcc01a81068197) (w 0x68c09181830616 0x26940478299034a 0x191c1a286531a52 0x9d4215863e811f)))) (q (q (q (w 0x60c24381070926 0x12dc2818c370a0e 0xa720f7c3f3089a 0x2dac0d182af0432) (w 0x193c08f815100e6 0x1c419581ef00f2 0x12dc0478647011a 0x140c22180cb07e6)) (q (w 0x271c04e8507186e 0x124c498863e823f 0x234038811f093e 0x110c06584b70c8e) (w 0xe5a08fc09d186e 0x13e40998b6b1356 0x18046ae86090c0e 0x191c0468505023e))) (q (q (w 0x32c1f984b7011e 0x141c61b85030886 0x191c20a89c7013a 0x34b41e6408f8ca6) (w 0x9fc52c80c30266 0x73427c8507186e 0xfcc1fa81a918ae 0x23c2d186a90196)) (q (w 0x191c03889c7013a 0x23e04685050886 0x2761e681010791 0x140c283826d1ae1) (w 0x232061c08d011e 0x111c57340cb965e 0x2cdc3fc4101893e 0x30dc283826d0202))))) (q (q (q (q (w 0x30c06585050bf6 0x191c221808d00e2 0x18d404440c3811e 0x30c03981170ca2) (w 0x2cdc5b486470a06 0x23c2fd850704da 0x23627d8c37011a 0x25ac46b8ab31175)) (q (w 0x30e0468990811f 0x30a065c92111a5 0x20d2061c6470ca2 0x1cd438c4101899e) (w 0x47e1168216822f 0x2cfc099c18903a1 0x7362b086268353 0x8520f7c5ed1529))) (q (q (w 0x18bc2da82b70022 0x1b944b44207888e 0x85e192830e842b 0xcaa10cc2c50dc1) (w 0x2ffc6bf42438242 0x7960b981e484bf 0x9d62bc8a011a45 0x33b2157c4ff0185)) (q (w 0x1944157898b011a 0x2343368ce4856f 0xadc64b82b70ca2 0x2c006878c856f) (w 0x133c3e242ff801e 0x5dc3838a150ca2 0x17c4676432b811a 0x2da4656435d8ca2)))) (q (q (q (w 0x14ec4f38b5b09f2 0xe5e223860f0186 0xd72195c2af0655 0xadc046832b055e) (w 0x1734411863c811b 0x183c1cb82068657 0x30c29d808d00fa 0x5dc549408d856e)) (q (w 0x262c6a1808d056e 0x34020bbc08d055e 0x2340bb839709fe 0x23632380c3056e) (w 0x30e6918a031849 0x23aa0bbc08d06e9 0xabe478820789c2 0x250215bc08d1695))) (q (q (w 0x14140bb86730dfe 0x32840468c9d09fe 0x51c152435d811a 0x3ec26441478292) (w 0xdd617c802a8293 0x1abc34485130155 0x120c247856a872f 0x106400980ec8767)) (q (w 0x96c398859f098e 0xad615a81d100fa 0x161401b849b086d 0x42c02182b50392) (w 0x10c0be81730786 0x7840d082990fd6 0xbf458382fd0536 0x7f41df8b0683c3)))))))) (q (q (q (q (q (q (q (w 0xbf4021829903c2 0x6840e181fa83c3 0x19215ac03501da 0x11841dfcc5718de) (w 0x2c1c21b843502f2 0xf1a1e1c2fd0086 0x1e413b81fd146e 0xac40e8441580fa)) (q (w 0xac620a81fd078e 0x7260e4827703f9 0x105662b863100c9 0x2ec21b843508c2) (w 0x5cc0398b07081a 0x10c5f880d902be 0x3b206cc59105fa 0xf0c05986570caa))) (q (q (w 0x72406c87e30822 0x36617e80430b22 0x315c032827b0561 0x2f02158c09907e2) (w 0x293400682b5081e 0x1bda15ac0150342 0x102c3f180ed04ee 0x26415884350812)) (q (w 0x2cc05d80f9056a 0x36417e8043017e 0x118c03240ed83c2 0x1ec52f824d034a) (w 0x38406c80df0086 0x3b40b98b070176 0x545e141e185fa 0x3840b98b6b03c2)))) (q (q (q (w 0x36402180ed00f6 0x6841a88c9e81db 0x128c256843083c3 0x10542cc80151322) (w 0x128c4c842b182be 0xac404c83f10862 0xac60af84150b32 0x346c1e1c4cf1825)) (q (w 0x1d64592841795b6 0x18c15884231322 0x58458380bb082a 0xbf4021815f02e6) (w 0x62158c0ed0b32 0x31044ab4415811a 0xac45888a628853 0x3b42cc82fd0086))) (q (q (w 0x12e423387ea8563 0xac6158842b817e 0x2c1a221caf9128d 0x3b42cc82fd1622) (w 0x1024218444d8856 0x124e2cc8990890f 0x34ac0f482b3078d 0x194c20b42b386a2)) (q (w 0x2ec07c82b30b32 0xac406d842b089a 0x308206dc2fd01da 0x36420a82b18ca2) (w 0xace06d80ed0b32 0xf7c22c847d089d 0x5e4583441799ce 0x2c82215c2fd0176))))) (q (q (q (q (w 0x84c032803507e2 0x103c19d831f0416 0x31621d1c7e30746 0x19401a83f1087e) (w 0x9640fa85c30342 0x10c32883a304ee 0x10ac09380e305fa 0x3640768599082a)) (q (w 0x38e06d80e101ba 0x10c21d1c46b0a39 0xf1c1f880e3082e 0x3e40d281e900ca) (w 0xd42058725052e 0x10ac159835103c2 0x105406d847701ba 0x10c06c80ed0b32))) (q (q (w 0x118c218403585fa 0x278c03240d987e2 0x784012835101b2 0x42c05980bf0856) (w 0x36602182fd006a 0x27435186b10cb5 0x9dc205840d06a2 0x5cc204800f172e)) (q (w 0x2fc21581e1004a 0x10c17e810b0166 0x33c204ec03502fe 0xee41be80db8fc2) (w 0x3c1a8809d0712 0x940bf81730812 0x2cc05f842b03c2 0xd402182fd0216)))) (q (q (q (w 0x2342ac402581b2 0x10cc1eb409d8aaa 0x192c2ab8019049a 0x3c5cb86550ca2) (w 0x2afa00cc09d002a 0x19545e08599082a 0x42c05980bf0f6a 0x9402182fd006a)) (q (w 0x6840e0800c81b3 0x10ac00c80d881c7 0x5cc0718a57013a 0x10c17e803502fe) (w 0x295c04e80e31252 0x10c17e810b0166 0x6601a817f02e6 0x346c56d84e11509))) (q (q (w 0x3b42a9899081db 0x295c00c8a670b32 0x10c17e810b017e 0x264200cc025006a) (w 0xbf408580bf14ae 0x1cf2076c0350086 0x1dcc1de83c5189e 0x10c07685990c9a)) (q (w 0xd40bf817305fa 0x9ec59f40ed80fa 0x10dc24d8065034a 0x10ac02185910822) (w 0x6401a8c5d01da 0x13242058caa81db 0x10545e88a5e8383 0x16c466641e18036)))))) (q (q (q (q (q (w 0x94c032831708ca 0x69414a8a370c2e 0x9dc52f824d03fa 0x78442d800f172e) (w 0x70401c840d07ba 0x64076817301c6 0x295c21580bf004a 0x10c17e810b0166)) (q (w 0x295c249803502fe 0x3b407181c1017e 0x2cc00c817f02e6 0xd402182fd0216) (w 0x11843888064804b 0x124c52f84350b3e 0x7240078bc083c3 0xbf408580bf0b22))) (q (q (w 0xd40bf81730086 0x940f0802501da 0x6407680e30382 0x5fc05f80b302e6) (w 0x10c0858a570856 0x7f200cc03505fa 0x9617e80430352 0x163459f81c50355)) (q (w 0x10c00c828105fa 0x8e440881e2806b 0x5cc01a823b045a 0xa042c68b3f006e) (w 0xd602182fd0392 0x7f40fd827b0355 0x20442068c60806f 0x10c17e81c9086e)))) (q (q (q (w 0x3b633a898881c7 0x6a634483490eb1 0x256a0d5c53f18b9 0x75437641c19346) (w 0x15c43128885043e 0x78e1ea840683c3 0x2b2210fc5d10eb1 0x29ec5b442538b7e)) (q (w 0x357c03242958fa6 0xc5e58189128567 0x19d44af43bd8a56 0x28fc48443c58ce6) (w 0x263a1eac677121a 0xf5e49388e314d2 0x10361a283f51339 0x10465cd8bcb0635))) (q (q (w 0x246220bc84f0545 0x252a215c8ef06de 0x213c598444d905e 0x56c5b6444f9676) (w 0x2412230c31f0632 0x2b944a444658cee 0x124e33a889c88fb 0x3082259c66b12cd)) (q (w 0x135c45444c78c8e 0x152e1cf8c208a77 0x17c290454f8c8e 0x5860b0810c8a43) (w 0x23ba2a8c67511f5 0x222a2a9c8fb011a 0x23ba2aac875011a 0xffc3ae45598ca6))))) (q (q (q (q (w 0x256449b897d118e 0x192c5a78649000e 0xf6c42180648ac3 0xf6e432814108ce) (w 0x299c2b5813b0115 0xa22045ca5f00f6 0x5f431b896d00f6 0xa26325864d0ace)) (q (w 0xa745ff84b70a39 0x19d449b456788ce 0x163633a892c8b0b 0x38406e82b50071) (w 0x7d206ec04305ee 0x255a024c07f0092 0x17e429c40e18a76 0xad66108cd7186e))) (q (q (w 0x18e4595813303fd 0x253403d807914be 0x4ce02187730606 0x149c13a83fd0991) (w 0xdbc15286910192 0x1dac6e08c848607 0x19cc33b85b705fe 0xf843dc8a310ade)) (q (w 0x14ee007800d0016 0x1db43c380d90eed 0x207c16482c10596 0x202401c853b0cbe) (w 0x2e04007800d0016 0x364274878881b3 0x318c5c08557013a 0x26bc642409d90f6)))) (q (q (q (w 0x234631836300c2 0x16b42e78c8680c3 0x82c03080650882 0x1860468363026e) (w 0x30a206cc6b5163d 0x2f1229dc05f0416 0x162c21b45a38cde 0xcc5b2881b094e)) (q (w 0x34007800b0072 0x1964328809c8b77 0x10dc253881b1956 0x2c01c8033086a) (w 0x2765c0800d001e 0x2d946558a910a81 0x2c3c484e910f6 0x2e0404e800f001a))) (q (q (w 0x150633a8540813b 0x168e43b850f0b45 0x206c65586510aad 0x3400584150b46) (w 0x27604e8b81001e 0x2e0404e86550b75 0x32ac2a08876813b 0x133c43d87c51b4e)) (q (w 0x1f8c04e87c309c2 0x34007800b0072 0x5f440d40399702 0x1ddc3dd810d0cb2) (w 0xcc3f182dd0592 0xae4006800f0016 0x137452b8776813b 0xcc3f187c51036))))))) (q (q (q (w 0x1506007800d0016 0x295c00c80bf0e6d 0xb043bb87870216 0x150432c88090596) (w 0xcc3f1809d0eda 0xae4006800f0016 0x1f1405f8d0c813b 0x1e1c3bb86590216)) (q (w 0xb1416882db0f76 0x1f8c15c809d0f7a 0x34007800b0066 0x1f0c27d85a28067) (w 0x3c3e2881b099e 0x2765c0800d0016 0x1d7c17f80610d21 0x19d433987d10ed6))) (q (w 0x2c32f87b70cee 0x186c2f4800f001a 0x149c5de865118c6 0x5c04e8cab0caa) (w 0x34005800f0072 0x5cb810066 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14942159955973048942596),(2,76170185867533629189955737),(3,136905372475561),(4,139103993340097),(5,136353267695774),(7,113262785314974),(12,905329640121639065),(13,1121522766086627540),(15,25692219556204164505796614),(17,138553499271380),(18,4706088541220902511881684694409369),(19,1139513522209980564),(20,11806208974138999431207),(21,1144051206966378622),(26,596757225156414555084433989785),(27,574462515688425413388788842632),(30,89464679944441726964629529),(31,12396644407632502292552),(32,13423018121),(34,11275534473),(35,13423149193),(36,594269254085536595229594140808),(43,15089778950057228369924),(44,1139541013624791229),(45,954869236425367636),(46,11363464596172608692259),(50,13691617436),(54,14942214005766452543494),(55,1071985918897512661),(56,1117025214377189577),(57,106663500832914),(58,106664373272722),(59,113812473921682),(63,12080996517),(68,136354475983000),(69,42540001953665783165231753819929641096),(70,2089179),(71,107603032030833776471711840),(75,1878015339741216787),(76,106663500767381),(85,139101912670389),(86,26297272802366881110859801),(91,9372067512210203263188),(97,4686017990756586233911),(98,116558635663509),(99,954862087519248530),(101,4340930889232252548855429352398907),(107,10256777031044749778962),(108,1139543212648046780),(109,9445877019145481437340),(110,38551973120774677945466364261670527127),(112,1135024764043100257),(113,38552297629426327288967101697735540889),(114,1333164457022914577),(116,819742003801809042),(117,64684246675878904845205651),(118,139654083772507),(121,140754468823221),(122,9298226471827102138524),(123,8892375602350102462600),(128,117655865040903),(139,2679077),(143,1053937981793280162),(146,7416352313939464470676),(153,338961285152716278373193159683819884060825),(155,1071985916682657962),(163,1396146674501689375),(164,8191322751508845600905),(166,96717644530288698228908057),(167,5152316418058539410215648904888446),(169,616558824954601489610138919048),(171,4868357730335105457028974793965638),(176,8228076607177497976968),(179,11437274093764252966934),(180,96717644530287048760139807),(181,9187325324954648723604),(182,96717644530288698296041501),(183,139653681234011),(184,14462679717496471388184),(187,1004423127654973561),(191,7416460405278793474198),(192,58337459977440638203625608),(193,1008911880453079196),(195,1342130966160039973),(198,126456052408487),(203,10625756950164750401559),(206,10773132750418941878306),(211,94569275629730),(212,1153060608667295931),(213,1013428127551529110),(216,16912474129),(218,9187325324954648723613),(222,10846928735012546469922),(223,10847144907794660253730),(224,15034171488),(228,70126220802706440843501704),(230,111225344864155834132070433),(231,1035927981531660455),(232,1035927981531652258),(239,1612349146651091011),(240,500954797045618511639514452023077033345028),(241,12027664488512367419461),(242,77378373754329416634458265),(245,1121502422705283220),(246,8855500134100294574284),(247,1612350795918270511),(248,819754098429468729),(249,968380583385440407),(258,96718234826095758131191840),(259,954863184681639990),(263,70125113921492577663877273),(266,767592345856569750032133455968),(267,94903075195733588503248922),(268,4464575975086600151078),(270,544968544019193876),(271,139104127639777),(273,1657386792661942317),(276,8892344075503443386521),(279,76171108344352201986490524),(288,1914091971288031279),(289,70730351788226114873680031),(290,1080969476370210990),(291,1333096278779002897),(292,1396176911138742319),(294,574473698252265855907775398024),(296,633898146602654634422681567400),(297,14315182367881767813124),(298,136904634491092),(299,129758144315567),(303,9187433415194600308882),(305,896282853212880934),(307,195717969240100),(310,132507057873052),(311,11216124826914795126824),(312,810740296265965623),(314,4464607518426269229111),(321,864788446912544936),(322,1080961229026328744),(323,119860593516741),(324,75263934305752916815978632),(329,70730241040197231972810914),(330,108207531811620038246768743),(335,7859159753297432445081),(341,11437553315291882373142),(342,628943061124601799112396365998),(343,1008922876978339894),(344,16913219799),(345,7527118359970660556956),(346,9372081029057204625595),(347,1117015867588788350),(355,3800421132487614603289),(359,1121502422638174372),(363,18776927656597554358921924727409786884),(367,1139516820879220884),(369,544968543952085028),(374,136901614297225),(385,63476924878059469701082011885139066935),(386,77380439978825653285093528),(388,41210773863784427099555458809431621784),(393,15033917536),(394,1080992568865448047),(395,139652607983742),(403,4612194957624565211177),(405,9445818464107142906029),(409,96718677764131257546375213),(411,11363757330148387692569),(418,112162871140533),(423,106115020071065),(427,139104395993269),(428,5152301546758361939615233331830842),(430,1117021365415403644),(435,139104127639708),(437,945858734049574475075058393182),(440,195721459048525),(441,118477608298068373619736582),(442,1144051206966288510),(443,123159329726664),(459,1139547610761928885),(460,71335294313361752313847966),(461,475425196851569623211933753402),(462,1144019871287689398),(463,16711901396),(465,1067476271620587676),(473,1153052911347556512),(474,8302034746648737341625),(478,17047437498),(479,61662338072320388378099860),(480,1116998272919437369),(481,1144052858179493973),(482,15705260159),(490,13208949747142928359494),(491,762647840287363581533026189332),(492,9482671412710016098440),(493,129205838307517),(497,1071985916615409820),(503,11953868503918762827842),(507,112163609419970),(508,116561924366530),(509,9298023808193998921884),(515,12027664488512367419458),(518,7859218302841770123417),(520,76169411041232688092758165),(522,136355080093915),(523,767599598230850711266051678246),(524,1035945575865442498),(528,1144046262788341919),(531,881445952104505549421138804742),(532,138553096585302),(533,8043645207329901330495),(534,623996741687014830659672703038),(537,8560212598639050645640),(541,1035945575865442501),(545,138553096568916),(550,8043744286523381202967),(551,1144019870952112191),(557,16980336812),(559,139104395944129),(560,76775607953990680858509482),(562,119859250716762),(564,846779545894019226),(568,12396711969873451384904),(569,123709756580034),(570,2089303612203088261587729672962052),(571,117110941851801),(573,9187564030580252770440),(574,139652608196692),(575,1044948926493917320),(576,123159530635385),(579,7674777890300112691336),(581,1004412131129745566),(584,8671010166567828152483),(585,119856969015320),(586,2292152470062705267505270049783812),(587,1657386792662081613),(588,3800322045599231156265),(596,633898146602654643219580125360),(597,1080987069898670284),(598,14228693186),(599,1139547610761666747),(601,139652607483994),(611,16913473754),(625,1117015867118518392),(629,136354475868312),(634,1004423127722606779),(653,1144046262788374758),(655,5192893616666457123424463413010607),(656,1135030266031079597),(658,1144030863786229881),(660,1144037465285902431),(661,14631256191),(663,14093884491595690663998),(666,767595366990482119991082410043),(667,1144037459111125065),(668,1085498367852109997),(669,1139541563380555949),(677,139654890201300),(679,16913473748),(680,139650191286326),(681,100064014581814),(682,8456454161),(684,140202363011126),(687,25301393476),(688,42208039782913869587211541002267844661),(689,139101912703165),(690,101716101177481),(691,8265123238055159177380),(692,1013430325635162299),(703,13208440776058034765862),(704,554657892357997149697965473940),(706,139651399245896),(710,119860190240840),(711,7527140881267734954138),(719,72544109475047531433476232),(724,71637525768281353465749659),(738,208915598417965),(739,11476992165),(741,138548666687512),(745,1153060609002741941),(747,138554573168874),(748,9371959419765590532183),(749,139104395894977),(750,1080994218402029740),(755,9298023804342151118911),(759,1121528811856863416),(761,5152356033651359663284003955605628),(763,2555858464789129534723152861593606),(777,131956429430990),(780,1080995317913796767),(791,1071985918628978861),(792,58337681405931763935813792),(802,103366643802266),(835,1067470222897094829),(841,1148557009241342140),(843,139102919368898),(844,824258248618221716),(869,14351864145614343290884),(870,1121502422168313908),(871,14499438098204019703812),(873,14647012050793696116740),(874,14794631044877875544068),(875,15089787958356128956422),(876,66527701696548),(878,19932323896),(879,3547457),(880,544992184458739750),(881,188573156950054),(883,959370087072440473),(884,14315015698961427202052),(885,1541621601013594069809542570573828),(886,1541591888941272553707278082113540),(887,1121513417821560985),(888,14942204997467551956996),(889,195720653479981),(890,14351918195407746891782),(892,14610172612439680614406),(893,139104396091548),(894,3416379),(896,3186987),(897,3252503),(900,3186971),(904,72846340749793457857699976),(906,3219749),(907,633898146676441610717519790248),(909,3252519),(911,38387564200831634094071849),(912,15347943297296510533668),(913,3449129),(914,1139516820946329748),(915,3547433),(916,3285297),(919,633893007081312119729128022171),(921,1058450378587496602),(923,123159531028601),(925,130307833209004),(928,1724175665335251888982071854546948),(929,2515273827054778924394453972156422),(930,131404995747998),(932,3449143),(934,1153060609002741948),(935,3547447),(936,3383611),(937,1139516821147672730),(938,579387977797812130688010534940),(940,16980385964),(944,5152356033651359663286203113078910),(947,1148557009375559868),(948,20871847992),(951,138553499222189),(953,1153058407294771353),(954,3252551),(956,1139543212849717450),(961,3416405),(962,67706930276891641863372936),(965,869297544769216676),(968,16980287660),(969,3449189),(970,3481957),(972,1144037459111125077),(974,3449191),(975,2089281327771555914135819929124868),(976,1697925786243702837),(979,2515296122368746694291070814126084),(980,130857656082637),(984,345768760240449243311313895476676969906302),(985,1085498367852232860),(995,3416445),(996,130857655943341),(998,1071985916682657955),(999,89464679908407982143356964),(1000,3383679),(1001,1058466322244468931),(1004,8892402629444485013660),(1005,1139547610694770881),(1006,1387144423317872681),(1007,1153060608600088769),(1008,1153060608599883932),(1010,70124486750212318741995656),(1014,828761848514101396),(1016,1144053408270893177),(1018,8043739782374401204373),(1021,11437445230550160171049),(1022,544997684500004920),(1023,569483248557709473859642834972),(1024,2256099855298882340245098690839372538149239665133755695110),(1025,579393720195455300176590389276),(1026,14295793821),(1032,860288694569083016),(1033,1117015867252965428),(1035,139650460000314),(1043,119859250700378),(1045,14631256189),(1049,17047175293),(1053,139104395993275),(1055,5152311464786228860986334154571889),(1059,108208232837426736717086790),(1065,138552827437142),(1067,1153054011328929968),(1072,123158188531870),(1074,1941693),(1079,15705260157),(1081,13577312604387119996969),(1083,981897980142665818),(1092,58337681405927365620785305),(1094,1121528813937238169),(1097,9298240007917839016138),(1099,102266796220470),(1100,1071985916615434396),(1101,136353804877976),(1103,14698586269),(1104,4612230989720186167316),(1118,138554573168797),(1120,9150395774467387613225),(1134,120410818977957),(1140,7379517383580169338937),(1162,8670969634170376511647),(1165,76170997605355808047456415),(1166,139654889652278),(1167,130304678641818),(1175,4612172442924963242004),(1182,128657222787158),(1185,4868352778576129051264676372455560),(1190,554661822215578232517721006216),(1194,1153060607526084773),(1206,616562149537548458132774264968),(1212,1144042955796766823),(1224,136354475983060),(1225,123159665344633),(1226,130304208838818),(1228,123159665246329),(1230,117111143178393),(1231,6752269527285920612488),(1232,1144051206966378621),(1233,15033172059),(1234,7527113854721228750996),(1235,14462598659850004201478),(1236,1004406083547381919),(1240,139650191564854),(1241,1067459227311104173),(1242,3481959),(1243,3383607),(1244,1697891148137685030),(1245,4464621033075992174633),(1246,66527701671977),(1247,1062978719374139562),(1248,13208377722364716572713),(1249,11437373172956122243097),(1250,14499483139698522718212),(1253,136901614280841),(1256,981888085410529426),(1257,9445602263834016809135),(1258,139650460008573),(1259,17114595540),(1260,869298094726176922),(1261,2941239),(1262,3456780219553411529659257967432839583640895492),(1263,123709353328730),(1266,918837140670292132),(1267,1071985917487964323),(1268,1062978718233223331),(1270,3383655),(1272,954870333856481429),(1273,1153060608667033781),(1274,9408852905719489896608),(1276,3088681),(1277,25300598820),(1278,3088753),(1279,1697919189308276784),(1282,2509049960989318357028),(1283,77379554359468630516039833),(1284,1139515171880214698),(1285,544966344794472468),(1287,1058467972921188506),(1288,633898146196650613419950809241),(1289,1144031961552986197),(1291,1058466323385409690),(1292,77380661380311127192035504),(1293,3481897),(1295,544996034964029478),(1296,77380144655278989221634208),(1297,195721459277860),(1298,131403384914083),(1299,28253823032),(1300,3088705),(1302,614082641869839596455638401188),(1303,77380144857966264442167465),(1304,3416421),(1305,3416373),(1306,138554573168812),(1307,113262516822174),(1308,2924841),(1309,1612358493171146790),(1310,108208232837444331050614822),(1311,1612358493171146822),(1312,1441187619047669777),(1314,1612349146651091017),(1315,851281496790900884),(1316,32644797438128138798669865),(1317,959372835851509917),(1318,70124486727690471777525896),(1319,1396207697866981431),(1320,76473450290568017609162921),(1321,128657088569428),(1322,76170812696508426030088230),(1323,8301904120816382165128),(1325,1612349146651041871),(1326,13209003790334295916614),(1327,70126184003807081819349128),(1328,981897980142665855),(1329,64684320570944889677881480),(1330,1035932929870848162),(1331,1044957722989633672),(1333,11363739320698083385380),(1334,11806208973589176557600),(1335,195721459228708),(1336,195720318197837),(1337,1612345296145539113),(1338,11437274092115052650518),(1339,596759038582046463027678879880),(1340,1071985916682657967),(1342,13577312605488510672937),(1343,11437445227251558064150),(1344,206716306726965),(1345,1387139475112796180),(1346,139654889996384),(1347,195726290624553),(1348,1616823056242884630),(1349,1612349146650828835),(1350,1657393389933281360),(1351,8302003213204337139848),(1355,195720317935657),(1356,1612349146650828841),(1358,13577312605488443564073),(1359,1135024764043100281),(1360,1878118146360385572),(1361,128657222492246),(1363,1396220891603853350),(1365,11437553318590484504614),(1366,208915598811196),(1368,3992255382879719201501507852915831866611671143),(1371,1387144423116546093),(1373,42540448193913860576739585414705561773),(1374,3481969),(1376,4612172442925030350889),(1377,136354072559723),(1378,139654890127472),(1381,119860995194939),(1382,119860996030548),(1383,128657491050555),(1384,11437274092115052650534),(1385,11437445232199628939305),(1386,206716306726953),(1387,1058466322579816597),(1388,819754099503210553),(1389,139654889898068),(1390,970579147049783329211019296774),(1391,72846562326919315621159088),(1392,1058459725174702275),(1394,119860995547220),(1396,1139539911093215405),(1397,905331286368460871),(1398,1153058409375244441),(1399,1144037465016746069),(1400,1693453527530406009),(1401,8301940162808614428822),(1402,1062978717293699247),(1405,128657088274516),(1406,959372836119945369),(1407,1148557008972718273),(1408,1058450378654703779),(1410,8744810636617775857818),(1411,7416419872882147139732),(1412,855786745685713044),(1413,17047437371),(1414,11437373172956055117849),(1415,5152356033651359663286203113078843),(1418,9372085520555156906081),(1419,72846340934452039373889689),(1420,886461786363329514319882158127),(1421,1441187618913452049),(1422,77378373745326615895974041),(1425,96718234826099056934559785),(1426,9408852909567780593817),(1427,123159665344712),(1428,1878118146360385577),(1429,72845197051658138817970329),(1433,17047486523),(1434,11363577191111296720925),(1435,1071986469458256035),(1436,9371810779537410564153),(1438,139654687866966),(1439,70125113998057619821199513),(1440,8855473082259450224692),(1441,1058448727910678691),(1442,932356736383549611),(1443,9335137999663073337517),(1444,9445854468161928601775),(1445,1144050659828088958),(1446,1153060604975882388),(1447,1121528811856863385),(1448,1697917539570991142),(1449,9482765964655509110838),(1450,1085497268340482223),(1451,10920724722354997215240),(1452,680110068347633719),(1453,15101288620),(1454,12281626641),(1455,10256777031044749778965),(1456,139654957015099),(1457,1144030862041358433),(1459,1135006073419169829),(1460,1071985918628880557),(1462,9372022455321329320094),(1463,1333096279584350225),(1464,202317723713553),(1465,140204644991030),(1466,954862087989067925),(1467,1071986469458370723),(1468,1693492015000420408),(1469,8560194582591139291289),(1470,11363464596172608577555),(1471,11437526295343385714710),(1473,869297544567750809),(1474,15033426016),(1475,15033409632),(1476,1008923976691802293),(1477,7890624882221308542132586534797318),(1478,14698586317),(1479,24764162104),(1481,11806208975238511042597),(1482,1711436585125814325),(1485,104466155413658),(1486,911217564834510601242796285999),(1487,1720506457818644542),(1488,544996034964021289),(1489,96725429056287803458363437),(1490,10920747242002669969446),(1491,11437553318590417379366),(1492,1008922877246775354),(1494,959366237774971033),(1495,1144046255204180077),(1496,918840439003775129),(1497,1040442578087477443),(1498,55617229322867031479206024),(1499,11363757335096324431908),(1500,11437553315291949621286),(1501,1153058409374793781),(1503,195724143730801),(1504,8560244123836442230920),(1507,138553095848043),(1508,138553095847995),(1511,138550679953462),(1513,76171182081805395611517137),(1514,131956026089584),(1520,11437274092114985525270),(1525,139650057347124),(1526,1062978718233223341),(1527,139654889635892),(1530,873787398823288983),(1531,968380583385489559),(1532,1080980466922553441),(1533,77380144655277889710039200),(1534,77380144848943669944123561),(1535,12148048029),(1536,900822185894649914),(1537,1697925786243702813),(1538,88255385108873683681992741),(1539,102266661724212),(1540,128654940790836),(1542,77379554359467530467483801),(1543,139650057068596),(1544,139653681676340),(1545,139654889914454),(1546,119860459299015),(1547,16913219711),(1548,927843789497942074),(1549,139654687866934),(1550,140200215773242),(1552,17047716058),(1554,14093884489946221781047),(1555,15101239468),(1562,103915929772194),(1563,14698586284),(1564,71335294173751263377039523),(1565,1085494517682479270),(1566,1603450795893104685),(1567,24025817095),(1569,139652338770006),(1570,139101912670395),(1571,112163139592379),(1572,65893504672012992762839186),(1573,117660227166294),(1574,11806641322452408827960),(1575,1121499673456353443),(1577,1139547610694721729),(1578,14631256171),(1579,112163139592373),(1581,56826302738952798155849876),(1583,1080961229026295973),(1585,1144027566728003710),(1586,9445818463005819003055),(1588,7010591510957521100953),(1589,1008922877649428544),(1595,24093073464),(1596,8892344075503913148569),(1597,10920765254751643549704),(1598,117659959255191),(1599,102815747006615),(1603,1144052857643057310),(1609,123159665344664),(1610,107602220121856116385284149),(1612,139653681938516),(1613,1053958869561057377),(1617,1144037464882528377),(1618,71333744647247422305935524),(1619,17047568509),(1620,1144037465017450622),(1623,628943059907026603956870455354),(1627,6973698017312745242760),(1629,66525017341988),(1630,138549740429352),(1631,869298094457921700),(1632,8670956115124821655739),(1635,136354475983048),(1639,129758144225455),(1641,13873095563299326509177),(1642,13872915419314231648342),(1643,17047716074),(1645,131957099847792),(1653,8670956115125022998715),(1654,1135024768069632121),(1655,1135030265627771001),(1656,17047568570),(1658,8670956115125022974135),(1661,846776247090618516),(1662,55617081735402543207702664),(1663,9371765743541136859193),(1666,138551887913032),(1668,1144031967324995710),(1669,139654621249656),(1672,13873095594086592053374),(1673,1062978718233256111),(1675,17047716026),(1677,139654890193016),(1678,76773430940915565561577492),(1681,206716306726967),(1682,5152326320066331323638861588832314),(1684,918837140468826260),(1687,1135043459902242940),(1690,628946084214071732561113546947),(1691,1135030265761988729),(1692,927846539149631651),(1698,626469599635503999223128817820),(1702,9298122893429356421191),(1703,139653010636926),(1704,544992183921860649),(1706,113262516879511),(1711,846777897163530409),(1712,66527701794872),(1713,1008905282779029556),(1716,16912957567),(1718,128655075303478),(1721,117660227444822),(1724,106663500800151),(1726,6863008542919232012345),(1729,76775645045663053291045066),(1731,7822239241349198676025),(1733,959372836052836505),(1735,1058450378587398298),(1737,5152182703909684722291474061361210),(1738,842268249215500451),(1741,873798943896707223),(1743,954862088324022309),(1745,76171182108810498217934975),(1747,1013430327111630998),(1751,116560715833428),(1753,1058458075168858268),(1758,671102868958674997),(1759,118211727753270),(1762,1144037459111125017),(1763,1144050653250461781),(1764,1144024264971591765)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2176902 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3da006c67518c5 0x3443b40178b26 0x2c32482550c8e 0x321c2828a60801b) (w 0x2c006864718c6 0xa042cb8ade801b 0x129c2cb84368067 0x18610f81a88073)) (q (w 0x282204eca670b3d 0x132c4a540f79892 0xbfe33a893b043f 0xbec1a386e71951) (w 0x3da2a0c6af0d3a 0x192c2a040f7868e 0x1d4039800c8a83 0xbfc2a0407380ee))) (q (q (w 0xbec373839f0c96 0x1abc2a08b85068e 0x1d4235868880eb 0x2cc07b822d00ca) (w 0xa5c14c839f0176 0x1d61a382fb0dce 0x97c09f818b02d5 0x2744118879100ca)) (q (w 0x1de1a3868908d6 0x2d320b5c05f0369 0x1f840328b050136 0x1a24235801102d6) (w 0x14141cf41b5868e 0x1de0da807704bf 0x1a4433a85e912c1 0xbfe26b8492836b)))) (q (q (q (w 0x252a249c67511dd 0x192c64945419886 0x168e33a895c8b3f 0xbfe17f867512b5) (w 0x25cc2ddc4d71155 0x97c03a82ff0b87 0x1d603b86af0d3a 0x150217fc6751295)) (q (w 0x97c03b869d00ea 0x4a407540758c96 0x199c039894300f6 0x14641f98b4d0346) (w 0x141425c89cb0f22 0x1bbc03a8299053a 0x10d433380da80ef 0x36e1f980751396))) (q (q (w 0x11434486610869 0x36c14b8d5f0476 0x1bbc1f984090f22 0x3062bb80770182) (w 0x1d2455e86230a69 0xc543ea87d70736 0x262206dc57706d6 0x2bac06d40eb907e)) (q (w 0x16dc2e880eb02ae 0x198c34440db8aee 0x141425b852901b6 0x1140d1829705ea) (w 0x1d40608073189e 0x1dc3c880b90dde 0x199452f40778aee 0x1e4403184ab1396))))) (q (q (q (q (w 0x198452f40c18aee 0x357c11d80450d12 0x1bbc25580c1052e 0x1dc2bb879100c6) (w 0x14ac01540778c8e 0x36e28a87e08183 0x23fc075c67d1259 0x55e31083b08253)) (q (w 0xbd418ac6bd0cd1 0xe6e17e8a2086d7 0xb401782a71041 0x37620580dc8a6b) (w 0xc2201cc0430071 0x2344a54309841e 0x150633b867d12b2 0x173635b85630795))) (q (q (w 0x173e30286030019 0xbc45258c570565 0x177e32a889a8567 0x19428e827b1819) (w 0x7a60f483d08bc3 0xc622f2c37f0019 0x8ec0d345f186fe 0x172e2e588aa8c03)) (q (w 0x32240c48109c5 0xc7a271c38b0712 0x95461046058426 0x26cc09c80648c0f) (w 0x141c12a46098636 0x185633a897c8a0f 0x167a30bc67312bd 0x192c593459f8ee6)))) (q (q (q (w 0x322cfc59f0c5b 0x702319c3950726 0x1a74621839f0996 0x87c1cf80230b3e) (w 0x1a7423e839f0382 0x8e1cf80230b3e 0xe8210fc61314bd 0x11f618f831902b6)) (q (w 0x8a2c2c5851259 0x17040f040238c96 0x1abc5dd41e18de6 0x12c412a8b0a8b3f) (w 0x170603a89130c92 0x19344be868500ed 0x1ab42e089490c92 0xbe4334864b0d5e))) (q (q (w 0x170601580778b32 0x192c4ac859f0b85 0x170e2cc807711c6 0x10c4a6807b043d) (w 0x1ac42e086490b86 0x192c3268bbb0d5a 0x166403b88e30b3e 0x24dc269897280ef)) (q (w 0x31122cfc07712b2 0xe3439945c18a2e 0x288c51c87ce8b87 0x16bc24485b28c27) (w 0x18de1c78d168c6b 0x247a31cc9bd118d 0x169c2fe800d02b6 0x18fe2fd88330bfe)))))) (q (q (q (q (q (w 0xe72321c37f1ad1 0x18fc4c78643063e 0x340ad88650c6e 0x17fc2d385fd0bf6) (w 0x165c184439d8b92 0x1b3c1f289c48c6f 0x190e15e8a488c7f 0x19862f58a5b0c45)) (q (w 0x17f62fe85ff0019 0x31a22ffc6b91775 0x151c006466385d6 0xf4412782848a8f) (w 0x31414c42858796 0x15162a285468ccf 0x151e06d8865072d 0xa1a1d1c3a30d11))) (q (q (w 0x1a065f6853b0912 0x231a348c35317f5 0x1a443ac46958cea 0x1a7633e88b08d23) (w 0x182623588650c11 0x1a960be86bf07a1 0xc7c04d813501ed 0x6a013c347004e)) (q (w 0x19a200dc6490a0a 0x191c00d809b8182 0x13fc04d401b8d5a 0x1a240558c450036) (w 0x94200dc6470d5a 0xeec33440238046 0x145c23186ad0046 0x6c03188570a26)))) (q (q (q (w 0x242a00dc6ad0d12 0x259a011cc55159e 0x116c04dc3c502de 0x191c00d85c90baa) (w 0x4d604680228037 0x241204fc09f00e5 0x33c2128c91906d2 0x17043a64135826a)) (q (w 0x141412a43698d5a 0x1ac600d85890777 0x245a35ec67d12b9 0x2b2c07584cd0196) (w 0x240460089028197 0x6c2c985950196 0x20ec59340cb8d62 0x32c00d859301d7))) (q (q (w 0x134c28782148197 0x22e210ac7a30e9e 0x8541ff8a730d3a 0x162435880cb06d2) (w 0x23ba10ac01b0b2a 0x1ac410a88e50cfa 0x242210ac0cb06d2 0x162435882150d7a)) (q (w 0x85606583690036 0x23b445b8499129d 0x85448188d3122e 0xda400d85890b2a) (w 0x32c1b481290196 0x32e358801b0b26 0x31ec094c41d0ae5 0x28c40db8a730332))))) (q (q (q (q (w 0x1d2c4da8a1b0e8e 0x32e32580ca842b 0x66415e812903b5 0x22cc47381b714e6) (w 0x26d450d87471462 0x2459341298e96 0x32c35885930046 0x6c2c980eb0036)) (q (w 0x8e004802281d7 0x32e06585db01d5 0x2aaa075c5c90b5d 0x23540db82c3042a) (w 0x23bc4ae89671232 0x2aac6c941db9172 0x9c40db821515a6 0x16541f5867f0d2a))) (q (q (w 0x76c2a88c0f0036 0x6c2ca85890d62 0x4a420b8742842b 0x23341f581b7057a) (w 0x20a443488b311ce 0x6c2ca867f042a 0x162435881db0c2a 0x4a6326801b0b2a)) (q (w 0x192c1ab84b1164d 0x1614094801b0b26 0x191c00d85930d62 0x76e28985628253) (w 0x6c25885930c59 0x6c41d80228037 0x240a00dc6b10252 0x192c06540238a82)))) (q (q (q (w 0x6c3588acc8197 0x1ab42e980cb00ea 0xc8200dc64d0196 0x184400640cb822a) (w 0x9640e741298c1e 0x966323809a842b 0xda64378bc71305 0x964046825f19ad)) (q (w 0x23341b788e284b3 0x386070897087d7 0x2fc67d88dd0535 0x2345ea42f985f2) (w 0x10761c083ca882f 0x262433a850512c1 0x170428c87e08933 0x103620686e68963))) (q (q (w 0xf42076c64701d9 0xcec3c58b4918be 0x6dc15e8b568a83 0x161615e8b288aa3) (w 0x105e4c384171589 0x54e023864b02a5 0x12663238499082d 0x5f44b681610511)) (q (w 0x25820b0c64b0602 0x192424c825501da 0x93e1278c5e81db 0x11ac39d85dd0a39) (w 0x4fc4aa823b06ce 0x3da144c3510d12 0x1e4428280b9045a 0x93c1e540b9827e))))))) (q (q (q (q (q (q (w 0xfac46440f787a2 0x93e2f3898e845b 0x3a2180c043133d 0x4409340e98022) (w 0x49e00981268023 0x1ca009c013018d 0x48c03940918122 0x2ce0598072818f)) (q (w 0x1ca05ac0b500e5 0x39c03940b18162 0x47608e807281cf 0x962039c11900e5) (w 0x23405b41198fb6 0x48e15a8d16816f 0x53a15ac08d1a69 0x2343d8414f811a))) (q (q (w 0x4ce5a7813287d7 0x782156c08d0559 0x65431f41e180aa 0x20aa24cc5710ade) (w 0x14ac4894589811a 0x174e41589108b83 0x35a22eec6751225 0xc0a2f3c52b0a0a)) (q (w 0x226406d43038bd2 0x17ec30ac5150eb2 0x20ac30a89108c5b 0x13fc2954615811a) (w 0x1bd420086ca8d2b 0x109c58c814304a6 0x30640ca80a90af2 0x183c171821d1212)))) (q (q (q (w 0xc8c2f1860b0c22 0x1b7c59a80db0c2a 0x1f045188a33136a 0x209432f87b90f7e) (w 0x239415d87e710ce 0x23f407988cb0ca6 0x1a84004862d121a 0x143c48086951226)) (q (w 0x185634a8913183a 0x162648885891a2d 0x16262c486150269 0xb9e0be82e7079d) (w 0x141412a86470b81 0x205c48885dd120a 0xc522eec6490c8e 0x1afc1cd42e985d2))) (q (q (w 0x164420a431582fa 0x94c0cd85748737 0x56409345758dd2 0x56400846159af2) (w 0x2341b441598c2a 0x1a562a2869a8c2b 0x3230ac61519ad 0x12e21c1c383070a)) (q (w 0x1524006469d87ea 0x150c00645498a9a 0x129c5fe45438a7e 0x2dea2a6c6bf0502) (w 0x42a356c40b07e6 0xb8437346b1816a 0x684526800a8d7b 0x42c08680b302ea))))) (q (q (q (q (w 0x102c207804301ba 0x37633b85dc8017 0x2b72364c25d1aa9 0x2c3c2ee46d18bda) (w 0x1b964ed87fa8db7 0x233c163864b11a5 0x232445688d9111e 0xff400b8b40858f)) (q (w 0x1d2c4da857d0af6 0x33c26b82a911ae 0x192c471822d11a6 0x233413882c70c8e) (w 0x23640db8045111e 0x8b632488ad1192 0x19bc46a808d17d5 0xaa627388de84e3))) (q (q (w 0x358a163c65111a5 0x223c15488d10a1e 0x9c4470822d11be 0xd4407b8296845b) (w 0x18c40e38cb68553 0x16ba1c1c383001a 0x1abc03046318bf2 0x26d41ea88468ddf)) (q (w 0x23468b43d58f7e 0x1bfe4bc897c8def 0x22a383c0b3013d 0x22e02286490c96) (w 0x1c6625386b90b26 0x10ec03e848d0e2d 0x18ac11585b28877 0xecc2258abb0c3a)))) (q (q (q (w 0x1e42ad43b38e2e 0x309c2b583b300fa 0x10ec00b810509f6 0x129c32383f307ea) (w 0x192c32487190cd2 0x11ea00bc6b90b26 0x129c00b84b90206 0x1c642c986b90cd2)) (q (w 0x5c00d854e802f 0x19243258a5e802f 0x3082082ca670207 0xece323851309fa) (w 0x191c2f989a10cd1 0x13fc060443b802e 0x191c21d81a90183 0x272c17686490cd2))) (q (q (w 0x962082c669020a 0x40c242848d0f92 0x4ec0328565086e 0x19a41d981050ad6) (w 0x14543f082588207 0x32ba081c10310ca 0x40c2f986db061a 0x19a41778aed0c8e)) (q (w 0x22c324801701da 0x11cc22587c88117 0x127425185d7146a 0x3b428784ac81db) (w 0x18044f8829c81db 0x219400a83f302d6 0xfe43438a348207 0x40c076851b01b6)))))) (q (q (q (q (q (w 0x192443284a30c8e 0x1f2423086da81db 0x8c44f8850f0bae 0x5ac3008065053a) (w 0xf7400a88650c8e 0x192c07684350832 0x5c32483050c9a 0x114045849d0946)) (q (w 0xe3c1c6800c808b 0x1bbc12c408b8632 0x17ca06ec0dd01db 0x192401580dd0cd6) (w 0x19a41778aed0c8e 0x186a00bc017008a 0x13ec12a402b944a 0x37632484c7008b))) (q (q (w 0x3740d483970181 0x5e3238669002e 0x30842c486af0961 0x30612c86471616) (w 0x16bc2d984890895 0x40e2c985fe81bb 0x23ec46383271312 0xeec58541058bba)) (q (w 0x15dc2ee8105131e 0x263c1458d24820b 0xc34076810302d7 0xba44718577020a) (w 0x19244be801706d6 0x263c193816a802f 0x23ec4c48649118e 0x164c12c80090c9a)))) (q (q (q (w 0x16f456040ed802e 0x249c1668989131e 0xeec18b4103918e 0x3b408182590dde) (w 0x3b632480170b26 0x181a081cb0b0bb9 0x64433289e50a1a 0x249c3b082c30c26)) (q (w 0x25f432688fb036e 0x151c4c788c70c92 0x262407688e304b2 0x1fd2082c0170b26) (w 0x17c40be80c509f6 0x15042e381eb063e 0x345c17a82cf0676 0x3b44718547020a))) (q (q (w 0x5e00b859304b2 0x5c35780451841 0x13ec1cf40178c92 0x31633f8c21008b) (w 0x86c0968201042d 0x1c3c396835b032e 0x41c3658003027a 0xea406480d302ca)) (q (w 0x25645f081af0366 0x193432588fb089e 0x99c01e81d91156 0x286c4db87510ec6) (w 0x1cfc39c8a330f2a 0x9ac0cc82cd0fba 0x1774493832311c6 0x1bbc00480db0a8e))))) (q (q (q (q (w 0x2154062898f0d5e 0x231c023855d101e 0x9642d08017126e 0xf626d89588007) (w 0x181a062caf50c35 0x192400189890036 0x1e6c5198bb681db 0x23ec0b08847124e)) (q (w 0xffc01e88ab0c9a 0x238c0cc864b12b2 0x25f400d898f008e 0x231c00189890c92) (w 0xf2001c017126e 0x54c455803d8c96 0x24dc07680030c9a 0x16143904003802e))) (q (q (w 0x5e0db82bd0332 0x2524325800315dd 0x3b65f68c36808f 0x353c18686491a49) (w 0x11c0a98c53131e 0x41612c80030c9a 0x9ac324801712f9 0x231c4c48105124e)) (q (w 0x23ec023815311c6 0x6dc51e41058c9a 0x1cfc4da812312fa 0x6642b08927176e) (w 0xaf4082801b131e 0x23ec023815311c6 0x41632588c70c9a 0x414455803d126d)))) (q (q (q (w 0x256426b8972807b 0x1b9a001c0031156 0x95461b80bf148e 0x1d4081410585f6) (w 0x192c00181051842 0x1aec5dd40038c92 0x19341ac41038b26 0x40c4c486490ce2)) (q (w 0x40e01e800311c6 0x9640818c53131d 0x5c60d4103808e 0xc471898904d6) (w 0x11c324897d118e 0x10d200bc103124e 0x1544423803b07fa 0x1cfc1f08a1b136a))) (q (q (w 0x66447d8bb7140a 0xee198897d118e 0x6c2c9898f0c9a 0x19240818927002e) (w 0xe01e800311c6 0x19200bc66b12c9 0x37201ec239027a 0x2d425c4047802a)) (q (w 0x16843f8809a8207 0x12c45b1412d931a 0x4b44c289730d8e 0xf6c1fb412d931a) (w 0x2d844a441538972 0x4b448989731b8e 0x58629b898c825b 0x5ae0968baf131d)))))))) (q (q (q (q (q (q (q (w 0x238c59c87a10cbd 0x35820cbc927133a 0x103400241af9672 0xfd40d78d610572) (w 0x22ac4a4819707c2 0x26344b984ed09c2 0x58449b816b131e 0x27f43144005825a)) (q (w 0x95c2208cea825b 0x1964688416186fa 0x2d2c4a488ab08ee 0x26344b984e109da) (w 0x2d45588ca682d7 0x105451186ad0322 0x263432a810b12fa 0x244c33789671462))) (q (q (w 0xda0cbc0430ce2 0x288c20a81911562 0x25f201bc98d0aee 0x6b466b80370caa) (w 0x33fc0cb80c9054e 0x10c17e865911f6 0x28c44c684ed1156 0x19c4489866f12ce)) (q (w 0x238c5a58639131e 0x263c2de898d12e6 0x26dc3df89b50f72 0x2624002816b0f6e) (w 0x13b423b88aa806f 0x1401b898d12e6 0xdc2748936806f 0x25cc5b1898d12e6)))) (q (q (q (w 0x196447d4037931a 0x11245d982b482d7 0x6be09089d8832f 0x1c420d9c3750005) (w 0x7662ca82f90082 0x7f40d68a891479 0x22ac02082bf019e 0x28cc1eb404192b2)) (q (w 0x29140a9879b0142 0x14e410585e308c2 0xaec33689d5130a 0x238c020888d124e) (w 0x192c4ac81b303b2 0x263c2ca88fb126e 0x30dc13e85030036 0x2344be864d0006))) (q (q (w 0x256409985ba8083 0xc4b985950c96 0x10432684fb011a 0x2cf2020c39f0c92) (w 0x13ec455897309ae 0x87a067c08d073e 0x1664021802500fa 0x1f4269893680fb)) (q (w 0x25cc00184bb02a7 0x249c13d8b3d124e 0x30dc32687cb172a 0x14144c785bd09f6) (w 0x33c32482f911c6 0x1044c48003073e 0x54c4ac41b3811a 0x24bc493827b0c96))))) (q (q (q (q (w 0x15bc1f084b90142 0x192447181b30f26 0x25cc2de80cf05f2 0x141461b84fb131e) (w 0x23ec0208989073e 0x10604680030c9a 0x263425d85d9056e 0x2f02067c08d0082)) (q (w 0xbdc005824d002a 0xf5a005c043034a 0x26d44db8ab107d6 0x64400f83e11466) (w 0x1efc3db8833194e 0x344436c8d610f72 0x196400588e319fe 0x139c27288ab126e))) (q (q (w 0x13ec4c789490b7a 0x13c42aa8b5b09fe 0x1044c6841510aa 0x25f406789591312) (w 0x2c5401b400b811a 0x1044c6800b12e6 0x17c291400b811a 0x2194632401f80c6)) (q (w 0x1afc0be86a5079e 0x1adc3ef40cf84f2 0x6ce335888a82a7 0x76614086bf05cd) (w 0x308203bc0770a95 0x192c001859f0082 0x10406084fb0083 0x1043258d088083)))) (q (q (q (w 0x10403b80028403 0x9ec03240038402 0x311c0d7800c8083 0x5840768441088e) (w 0x227c136803680ef 0x308403b800309f6 0x1de4198ca70cfe 0x53a076c2f10f15)) (q (w 0x1940b081af0732 0x26320b0c441188e 0x1dc4a480030f32 0x14f41bf891a80ef) (w 0x53e19e814e8403 0x28d210bc5011841 0x86e063831f0462 0x25f410fcba1118d))) (q (q (w 0x23ec631860d0016 0x26cc67a85e306fa 0xc4c6806316d2 0x9b4100821b16b6) (w 0x329c4198077042e 0x1dc2b4867f1842 0x86e33f8c211066 0x25f400585e3043d)) (q (w 0x318c223849113ce 0x2c041bd837d11f6 0xc4c6826d0ad2 0x85c61082010436) (w 0x19fc4198ca700ee 0x27a40a78b5a8403 0x1dc10b820102c2 0x19fc4198ca71842)))))) (q (q (q (q (q (w 0x53e59b8b5a80ef 0xc8c1a8815710d1 0x2fc42c41578106 0x133c26e816190da) (w 0x221c0ab829d0403 0x39412385bd0322 0x286c36f8b710c52 0x197c3df87c1157a)) (q (w 0x1364435858b1102 0x220c43188710592 0x21c32486570caa 0x2c6a10bc1d3010a) (w 0x36a10dc65f1452 0x19ac001421f8d5e 0x19bc3358554849b 0x9ae36e8b6e84cf))) (q (q (w 0x36213cc88305a6 0x92c22c82830ac6 0x16b431e863b0656 0x92e2fc85c90b5e) (w 0xdbc141c65710c5 0x197c3e086df075e 0x21a416c80850106 0x92c34f86b51116)) (q (w 0x85c0e9801b1106 0xc2c0a780b28497 0xf7460a829d0d8e 0x11743278657052e) (w 0x6440d685ad0b0e 0x7742db85e30d12 0x18a45b880e5048e 0x1efc1918abd1436)))) (q (q (q (w 0xe9416c865f0436 0x74c0428081010e 0x19741258881042e 0xbcc28285de829f) (w 0x161c22e8297182a 0x55c0c881ad0b5a 0x91c0ee85b70bc6 0x1b7c3148b7101ca)) (q (w 0x1efc3e08abd1436 0x21404080870cbe 0x92c440821703a6 0x53e0a788690cba) (w 0x53c0abc2c90505 0x85e3248882829f 0x27e4123414f829e 0xa0e169824b8cbe))) (q (q (w 0x21620d9c64f0365 0x1384276886d08ee 0xade2868c56856b 0x53e0a781b3110d) (w 0x1a402580671005 0x6ce026806b009e 0xc8c1a8821b10d1 0x6cc443829d0437)) (q (w 0x13bc0b041b3829e 0x1954438416189ca 0x2d720d9c1b30402 0x218c14d82018402) (w 0x6ce0d982b90592 0x53c0d982591105 0xa6e0a782588367 0x6ce0d9885f04f2))))) (q (q (q (q (w 0x1e5c3938157048d 0x6440a7875514de 0x12c14d88830366 0x13c033806900d6) (w 0x80416f414f809a 0xb2416c886310d2 0x220c0d981910496 0x53e0a788870536)) (q (w 0x6440a7828310bd 0x53e14d88830366 0x2c6a0abc6751115 0x6dc43141b38662) (w 0x19dc433420183ba 0x21a213cc0750497 0xb3443385b7095e 0x217c0728677152e))) (q (q (w 0x1c8c3c981d304f2 0x22042f48b710f5e 0x1ffc13388870036 0x1ac025804f029e) (w 0x3960338069009a 0x39607286471115 0x218a133c45d0b59 0x286c10042798ca6)) (q (w 0x20432f87bf0ca6 0x13c0a787ff010a 0x1a4026806b0096 0x806072888300ce) (w 0x220c10082c904f1 0x220a100c88b01ca 0x2162135c0e504d6 0x64414b82e109da)))) (q (q (q (w 0x7740db8863048e 0x21404080e51106 0x12c027814f0ffe 0x19c034804d00d6) (w 0x220c135885f0436 0x39444186dd01ca 0x2041ab88788103 0x2dc2040c26b10be)) (q (w 0x86e2f481dd971e 0x1ffc07288831102 0x1ac025804f029e 0x8040338069009a) (w 0x53c04081b0829f 0x196443140818402 0x39444180810592 0x21c2f48626829f))) (q (q (w 0x1af2100c7ff010a 0x13544368879056e 0x21640a78871099e 0xb7442f886310d2) (w 0x20416982c905b2 0x33f2040c0e51106 0x264072c27b0386 0x53e1fa83f300ca)) (q (w 0x192123c27b19f9 0x2640e182470a1a 0xe0c24e84868133 0x37c0a78099184e) (w 0x43c16080bd10c6 0x10c0be8af310be 0x2164436886b0032 0x217426e84cf09b2))))))) (q (q (q (q (q (q (w 0xaca04cc2b90102 0x139c42f886d0a1a 0x53e040885d05aa 0x53c42c8043151d) (w 0x264438808110ba 0x217c00c8858829f 0x53c43182c10596 0xefa0a7c08110ba)) (q (w 0x217c0b085110a1a 0x21b432c88630582 0x21c40a7886b09ca 0xae4040885d0132) (w 0x2eb40d28c268133 0x133c0b0c86d029f 0x218c42f865910e2 0xb6c16282d110b2))) (q (q (w 0x20442e809910d2 0x9ae125888a8133 0x9e604c82b510f1 0x218c141c4d516b9) (w 0x9e442f82c10537 0xa6a13cc09910f2 0x21e413c8869058a 0x58443c40998132)) (q (w 0x196443884d5099e 0x2d720b0c08110ba 0x58413cc85909ba 0x197c2de812c82c3) (w 0x4b604c8085010e 0x9ae1bd838704d5 0x20442e81d904f1 0x9e6287888683b3)))) (q (q (q (w 0x21c4267886d025a 0x9ac0ec88810cb2 0x21e2096c28310f2 0x26432f41d98506) (w 0x1b7c0d9827884d7 0x217c04c826b0f82 0x764096886902c2 0x196443884cf10da)) (q (w 0x1adc30481a8825b 0x221a0d9c1b102c3 0x1cc03241d98cde 0x21b428781d880e7) (w 0x21c426a84cf10f2 0x76644585550ca2 0x2af4100426b8cd6 0x197c43887bf0caa))) (q (q (w 0x176c43c888109aa 0x134135888702c2 0x1a4033804f0096 0xdbc434809900d6) (w 0x806096886303b2 0x22042f489ff0cbd 0x216432a83150ffe 0x133c273887910e2)) (q (w 0x21c026886d09c2 0x1a4033804f0096 0x20442e808500d6 0x7641b788690132) (w 0x806100812d10c6 0x9ae6918a291481 0x9e61a086090d11 0x135443c883b0361))))) (q (q (q (q (w 0x1954438864f1116 0x19d42de89de8507 0x197c3df8abd0c52 0x1354267887910da) (w 0xa6e04c8085010e 0x222c43882831102 0x86a141c64f0caa 0x264513421b8132)) (q (w 0x13840d98878856b 0xad43b283af10d2 0x20c042809903b2 0x21b42ed81b08367) (w 0x1d941d788690366 0x76410d8881056a 0x13410082830ffe 0x19c02780830096))) (q (q (w 0x264042806b00d2 0x80617e8b2a8367 0x13a4276886b10b2 0xa0e040885d0502) (w 0x1534074899503ed 0x13bc43581ab0b2e 0x31e428688590566 0x21e429f84a1076a)) (q (w 0x86c44082810506 0xe04006888b0cb6 0x20442e837d06fe 0x1ffc0d9812d0cba) (w 0x134035804b009e 0x9aa141c06700d2 0x21a409688630132 0x6cc1b1828304d7)))) (q (q (q (w 0x30ec01a826a8507 0x21642c8829b1102 0x21c426c84dd10d6 0xa0c32786551116) (w 0x6cc1b1808110ba 0x130c63c826a8507 0x22042cb84a7162e 0x19443ff888b0436)) (q (w 0x21c443588590caa 0x133c27284e710f2 0x134141886d09c2 0x1a4033804f0096) (w 0xd8c040885d00d6 0x86e12581b38366 0x92e2aa867d10cd 0x8020d9c1b30436))) (q (q (w 0x2640ee42018502 0x20c1b783ae83bb 0x4b44318099010a 0x15dc0c685ae8107) (w 0x7742f181b3025a 0x218c52781b28437 0x222c3468099025a 0x21fc10d887d0c9e)) (q (w 0x77431485b70b72 0x1efc55e8085010e 0x26432f87b7136e 0xcc26c886a810b) (w 0x20c26a886910f2 0x193c32a888b10e2 0x1b7c2fc808110ba 0x220404c865f0f82)))))) (q (q (q (q (q (w 0xd0406c4033810a 0x1f3453c81d08103 0x1ffc50f85e3025a 0x2640d981ad0066) (w 0x19c034806b0096 0x218c553804d009e 0x4b432f87b7136e 0xce04c81b3035a)) (q (w 0xcc4338bb90495 0x6cc0d6812d10c6 0x26432f87b7136e 0x1d5433981d88067) (w 0x1a4035804b0066 0xce026804f00ce 0x12e04685150bc1 0x55a026c033042d))) (q (q (w 0x95443a804f8c8e 0x1360198883009a 0xce019804f1105 0x134019850510e9) (w 0xce01985550362 0x1360b98bf502fd 0x13e4b0801b12c5 0x13a033c597145d)) (q (w 0x243c30f845f0cfa 0x1ad4344801b0682 0x22c23e40698b92 0x192035c07900f6) (w 0x82c08e8115087e 0x20ac5e440838426 0xa043c589010b 0x214204cc5330c8e)))) (q (q (q (w 0xc42bf412d8cd6 0xeec0964157805e 0x5fe04688550aee 0x2340d8c66b10a9) (w 0x141426788308367 0x5fc42681b310a2 0x143c337885082ff 0x40441884d5107a)) (q (w 0x4060bf88390976 0x213404c86e30981 0xbc01680310202 0x8ba04cc17f1072) (w 0x20d2080c3e30426 0x197a0bfc0990c96 0xbc01885e916a2 0xbc01886e08367))) (q (q (w 0x7760bf884d03b3 0x85e04c86591069 0x21340ee82c11042 0x26d461f41dd82fe) (w 0x85c10c88208437 0x213401780311052 0x6c4428403182fe 0x6c601886b70d56)) (q (w 0x205210cc4e91059 0x1384276883108ee 0x5fc42681b1107a 0xc601881dd103a) (w 0x20a440c833b1421 0xb0416282c9103a 0xaac412865f0572 0xb410d874b0f7e))))) (q (q (q (q (w 0x85c4108031005e 0x206400c82188063 0xb14164881d1052 0xc441e81d90582) (w 0x762018c2171042 0x208401888150596 0x13944184031842e 0x64412882d1b16)) (q (w 0x20a440c88150556 0xb24165874f103a 0x6cc3d182c1058a 0x2084018884902ae) (w 0xb6017802d042e 0x20d4016865110a9 0x19e4422402d8132 0x192c016884c805f))) (q (q (w 0x20e2016c099106a 0x2102018c08d0cde 0x213204cc02d0c92 0x55e4188099099e) (w 0x20d401686551081 0x195c420415782ae 0x1da429a417f805a 0x21340bf8821058a)) (q (w 0x1f04691417f8132 0x195441a41b18e9e 0x2134016884109aa 0xbc41c402d8132) (w 0xb441e84ff02a6 0xb60ab817f1052 0xc442a402f825a 0xb60168851005e)))) (q (q (q (w 0x1c9445886711189 0x6417980bf1b16 0x1adc34882a8805f 0xc60be801905e6) (w 0x129c63c80cf0a85 0x22ec0188cbc8133 0x6401788b509c2 0x128c62b8284819f)) (q (w 0x2344fa86ab003e 0xbcc04c80cf118e 0xc40be84cf116e 0xbc45a84e11176) (w 0x7c142402f8032 0xf4411b8284803f 0x23433788ee819f 0xbc164803111f2))) (q (q (w 0xb2401888f91362 0x19c46be412d805e 0xd4447c80190676 0x26c20abc02f0592) (w 0x5fe33788ef011a 0x55c4788afd040d 0xbe01782c9025a 0x23ac270803111e1)) (q (w 0x23e2096c35115fa 0x2b6a096c12d02fe 0x308427d84ff0786 0x1a745d841578062) (w 0x19f448941b3817e 0x55c0d9899283b3 0xd3457e89928367 0xf120abc1570366))))))))) (q (q (q (q (q (q (q (q (w 0xd3c1d141b381e6 0x1a7462b41dd8d6a 0x1072103c0bf15fa 0x5f435580870676) (w 0x174a10bc08d05e6 0x85c4c94085810a 0x33a10bc157040e 0x7741d1868902f2)) (q (w 0xd4401880cf8d46 0x55c0468207042e 0x33a0abc01905e6 0x1672067c35105e6) (w 0x85e207842f0caa 0x85c32a8d830135 0x1474231846708ba 0xbcc32e87250176))) (q (q (w 0x640ab8477019e 0xa5c0c886d8819f 0xbcc2db8351005e 0xf5432f40cf819e) (w 0x11dc0ee80ce842f 0x344c1e340cf86a2 0xd9c22d84f304e6 0x19fc179835d0a92)) (q (w 0x2d6426441dd86a2 0xf1c05983630816 0xa5c22d82330346 0x2ec0ee835105e6) (w 0x55c096802f0cba 0x27205dc2f30e4a 0xc6410b409d8986 0xff414483b90b8e)))) (q (q (q (w 0x105404e84c9052e 0x1c9407f80f90caa 0x33c046845f0176 0x64179865d06a2) (w 0x274a017c157005e 0xbcc37b809d8676 0x234017865d0d82 0x1bda05dc1570a92)) (q (w 0x3f421b40cf805e 0x3e632a84c9082a 0x103c067809d0019 0x1b0405d8bd301f2) (w 0xbc23b82f30cba 0x2760b98157011a 0x191418c820d018d 0x102c207800d06fa))) (q (q (w 0x3fc21940bb8676 0x8341498c5b018e 0x191418c82030422 0xcec00c82f306fa) (w 0x3424f80f8819f 0x5cc05d80cf0a92 0x55c32e80710dee 0x10ba04ec02f013a)) (q (w 0xcec0d780bb08ce 0x197403884a50dee 0xcec68b407182ae 0x18c03886c1050a) (w 0x1974046801905e6 0x2ea038c09d005e 0x2340ab8d17035e 0x11dc3b78bb0813b))))) (q (q (q (q (w 0x3082038c02f00e2 0x55c3288071005e 0xbc0188086805f 0x64179801e80e3) (w 0x7e018817d08ee 0xcec00f86ab1841 0xbc04c803100e2 0x3da00fc2f302ae)) (q (w 0xa6414b80fb07b2 0x13f462b809d1b4e 0x6432e801f082a 0xbc04c803102fa) (w 0x55c32a82f302ae 0xe7406585fc8033 0x7e2d985b504da 0x2da018c6470499))) (q (q (w 0x192c32484930a0a 0xc447c86470006 0x134c68240318c9a 0x2a143258c130006) (w 0x31a038c25f0c8e 0xc7c11d81a3032e 0x7ac2e38c37096e 0xbd42f7833b059e)) (q (w 0x345c3258649016e 0x191c08c807104b2 0x192405b8b8d0566 0x1f545cf40878c96) (w 0x2c3400687490c5e 0x6bc660836306fa 0x172c33b85dd188e 0x14b461b827b00fa)))) (q (q (q (w 0x1c3668c13150a 0xc432380030c9a 0x2dc0388b8d04b2 0x21c08c864b0c92) (w 0x25ec32188c4800f 0x2fb45f785b70cd6 0xd8c0188003186e 0x33041be800d088e)) (q (w 0x2ccc2ee8c47035e 0x21c08c8647000e 0x192c32480b7171a 0x19ac070400784b2) (w 0x365404f80b500fb 0x13dc0e78c7f07f6 0x2d544df85fd08c2 0x19341368539003e))) (q (q (w 0x82c28380070006 0x191c2828b330bba 0x192405b8c3704b2 0x19342828da30c96) (w 0x192405b86470006 0x1f200fc0070c96 0x7c2cc80030266 0x1934325864700e2)) (q (w 0x135c2e540878c92 0x2a143628c130ee6 0x192c0388647010e 0x1e12f801f000e) (w 0x1414001810500f9 0x192405b80070c8e 0x1e7a003c0450c96 0xcc374401f8066)))))) (q (q (q (q (q (w 0x1c601989c4808b 0x1bc202bc03300ad 0xcc36a407d8066 0xb4019806c810f) (w 0xb401986d680db 0xcc01686f48133 0xb401986f8813b 0xb401989a6816f)) (q (w 0x32e01686ca8177 0x1b3a067c02d0da5 0xb424a40f9805a 0x3f6019847481f7) (w 0x3fe019802d1715 0x416019802d1001 0x466019802d0e85 0x4b6019802d06e5))) (q (q (w 0x4ce016803313b9 0x55e019802d084d 0x65e016803305ad 0x1baa0d7c0330f4d) (w 0xcc37641cf8066 0xb4019874083bb 0xcc01685f683d7 0xcc016863e8407)) (q (w 0x85e0198252841b 0x12620f0c03303c1 0x1b4210cc033005a 0x15d2016c02d0066) (w 0x1c61040338066 0x1c060421b8c8e 0x8be60285728183 0x168a125c09d0089)))) (q (q (q (w 0x1c32380030c92 0x1c266858c849b 0x30457286470006 0xbfc3238003000e) (w 0x192c00386470006 0x116065804484a7 0x32e32386750005 0x191c0018007002d)) (q (w 0x95435781b284ab 0x6ce3238003000e 0x2b4191821f04b1 0x1c7c45c8773113a) (w 0x1abc02781b311aa 0x24644a5842b04aa 0x192c326865d0196 0x1c01886470006))) (q (q (w 0x1c572824d04a6 0x13e32380030182 0x13c10d800904b1 0x2b6197816c809f) (w 0x13c5c284cb1275 0xc33a864b1296 0x28fa060c0070c8e 0x1d243ce8167097a)) (q (w 0x24642158c250faa 0x25842f480c118a6 0x1d44ae894b11aa 0x192412c852b0cea) (w 0x14a401880030c9a 0x191c3258007009e 0x191c0038c210036 0x2a2c07e85788037))))) (q (q (q (q (w 0x1a8c1c082788063 0x230c46088f6809f 0x2d0c048407595b2 0x13d200fc1ad003e) (w 0x1ec12180c182c6 0x18c433580048197 0x386046865b01c2 0x10b4335803b124d)) (q (w 0x7442108637045a 0x38432a82ad082a 0xd8c03c809f016a 0x8d411c84fb02be) (w 0xe3c00385050686 0xdfc03588650b5e 0x30dc105808d1736 0x25f201dc0cb0242))) (q (q (w 0x262a070c98d143e 0xae4070866b14aa 0x12a4264842503fe 0x196c01582151576) (w 0x63c0d68583082a 0x1b0c2d785e30076 0x140c03c807b000e 0x219427d838f02be)) (q (w 0x82c03582350472 0x2345cd837f0196 0x4840608505186e 0x41c0f38306800f) (w 0xb04479402b8212 0x26a201dc98111b6 0x30dc1058bed047a 0x335c00389150892)))) (q (q (q (w 0x158a003c505011a 0x1482035c6890a2e 0x26a42ab407980c6 0x32e37289c08183) (w 0x2da083c1630915 0x158c652416d8eea 0x2dc38d81bc831f 0x258c33e890e8367)) (q (w 0xe0418d41bd811a 0x1a8c3f08139037a 0x26040468ac2837b 0x86460241bd837a) (w 0x16f436c83331806 0x26438a87ab0bea 0x3540dd81df0176 0xa94151813301a6))) (q (q (w 0x28c44da89b70dbe 0x1ee43df87b70f82 0x25744a582c51a46 0x6c327865112c6) (w 0xd8c3fb866d182e 0xe4447783811232 0xe4c006846d0cde 0x19fc610882b072a)) (q (w 0x85600d896283cf 0x8661ee84131b05 0x24ea10ac65d0429 0x87e4b1821b89c2) (w 0x79c116ca790d29 0x15620f3cc2106d2 0x1964477423986ca 0x9361758b068487))))))) (q (q (q (q (q (q (w 0x25644c8850510a5 0x10e2129c65d011a 0x7f212ac3f50936 0x1ac2119c1fb0466) (w 0xfcc11981c31b36 0xbac12a806508fe 0x98c21a42558086 0x245c40983f305a2)) (q (w 0x70c0b980bf016a 0x434085894f035a 0x204406f86570cc6 0x266402182eb1322) (w 0x10e212cc65d0112 0x8cc03283f508c6 0xbac12a800d038e 0x19bc4ab41c78086))) (q (q (w 0x2f409d824c84ab 0x197404489991322 0x266412c81c684bf 0x97c32e89910112) (w 0x1e140728d9a838f 0x254212cc2eb0216 0x245c02382d10ffa 0x7d4123822b046e)) (q (w 0x2d440981c3033e 0xfcc0328259017e 0xbac4c883e107ea 0x94c32e80890086) (w 0x71c2cb895304be 0x11a409a422b9332 0x32dc0248237008e 0xbac0e1819f03ea)))) (q (q (q (w 0x305412b800c8093 0x17440f684310812 0x1246cd867912a2 0x19bc4ab85170f22) (w 0x10c0c1830102b2 0x312a024c0bf1296 0x5664a581270ea6 0x1e440ac80e50205)) (q (w 0x12412a804305d6 0x252c32e89910112 0x71c2cb825f04a6 0x264425c822b1332) (w 0x101a024c22b0cba 0x1b842f585ed02da 0x204c1e982d1143e 0x5cc05f80b5122e))) (q (q (w 0x43408581ad0386 0x50c40880df0cc6 0x16444a9894f0092 0xbac02181c70b2e) (w 0x106c32e80891322 0x2a0c40940499332 0x2244c880a1017e 0x1ee451982d90cba)) (q (w 0x2ca43dc40df95aa 0x22dc16980e58cbe 0x40e32e80491322 0x266408182071025) (w 0x40e32e89910112 0x5040d183f500c9 0x1b9c34c87ed0972 0x2a1a085cb89017e))))) (q (q (q (q (w 0x204c32f87b91462 0x26644c880890216 0x40c48b82d90cba 0x12e2085c049116e) (w 0x19744c8810b01be 0x12445b8103122e 0x240c29d8aa28093 0x1a4c3518917064a)) (q (w 0x252c191865b0d12 0x40e1058aa281bf 0x37e1cd859101bd 0x1e4406f85d11545) (w 0xe6c4a5866f12ae 0x28cc1488199116e 0x197432f821d0f72 0x12e405088ed0582))) (q (q (w 0x42e0cc8a0a81bf 0x17543b3410d916e 0xcc45d3895712b2 0x2cfc0fc8917035a) (w 0x28cc4db82910322 0x8743dc87b70646 0x9f402182c10cbe 0x118c03284ab02b3)) (q (w 0x201406f843908fe 0x12e4050810d0086 0x63a06fc8ed0582 0xca448b89030206) (w 0x1a040114103865e 0x19bc2db89570f22 0x25443dc8a310ade 0x254c4a587fd0cbe)))) (q (q (q (w 0xb0432e85970736 0x4b419c402387c2 0x21c15280ff0eae 0x40c064803300e2) (w 0x146425b87910b02 0x16f44ab85051296 0x15bc0c885b70b7e 0x28cc55089b7187a)) (q (w 0x8743dc87b71462 0x250c03d846d0cbe 0xfd41f087f312a6 0xb042bb80230086) (w 0x228417e89168067 0x146409d8957160e 0x564032807b817a 0xb0401183f50066))) (q (q (w 0x1e404681228067 0x256434f8a1880f3 0x175434b894b0cea 0x253c01183f300f2) (w 0x1ec032827d0066 0x1e61fa88ed0582 0x255c48186970d01 0x8dc48b88a1064a)) (q (w 0x10c0fd820f05fa 0x193c555895881ff 0x3242c0804d122e 0x6b40e2804d854e) (w 0x15cc0c884b701fe 0x1edc0328a31136e 0x1ec10e89510f72 0x1e44a987fd0cbe)))))) (q (q (q (q (q (w 0xb040118033129e 0xfcc1fa83e111da 0x1edc4db804c8047 0xb040d681c50cbe) (w 0x2e6c481403387e6 0x5540a88a6d009b 0x245c02f81650306 0x2f841b1804c80f3)) (q (w 0x4940648c7d02ce 0x1f044db86df00f2 0x23b4160865f0f6e 0x8cc17e804d922e) (w 0x10c476805f0066 0x30dc21440338b22 0xce019805f8f22 0x52c5af8703016d))) (q (q (w 0xa8c153824908f2 0x1efc4da857d143e 0xb0432f87b7136e 0x83c13e805e80f3) (w 0x6440118079035a 0x197c3dc8a310ae6 0xb040778033129e 0x17e2cb83e111da)) (q (w 0x60203dc0a10045 0x255c3c8804d05fa 0x1e42de8191035a 0xcc4a7856f0ae6) (w 0xf8402180ef0046 0x254c32f87b91462 0x23b4160807b00be 0x39445b402381be)))) (q (q (q (w 0x8e47682c10046 0x33ec0c889fb19a9 0x12e41f080ab053a 0xb1465d4033817e) (w 0x35ca026c8ed122e 0x255c02681911a52 0x12e41f083f50066 0x8c409802f017e)) (q (w 0x2244c889990092 0x2e1c69b40238cba 0x702017c02309aa 0x19744c8802f0a0a) (w 0x42a011c02309aa 0x824023402f85a6 0xce28b87910a0a 0x2622023c5190df5))) (q (q (w 0x2cca024c9850ffa 0x2b82026caff02a6 0x195410c405f8826 0x2bfc28285c080f3) (w 0x524218404d809a 0x17c25c81ed0182 0x42202fc3f30816 0x7cc18c83b9076e)) (q (w 0xcc105805f016a 0xd043c885170a0a 0x1a0c57f8153009a 0x1954062404d8fbe) (w 0x2fb429d80dd088a 0x13a4483405f8416 0x17c5998d0b11fe 0x1e4428b85050d0a))))) (q (q (q (q (w 0x54c6298683009a 0xef2026c7df15fe 0x134663405f95fe 0x54c62985db09d6) (w 0xedc05c872480f7 0x1e441058ae9004e 0xa7a044c7df0a0a 0x14141de40b785e6)) (q (w 0x3061c581e48173 0x11605480af0089 0x1e02054c3910f99 0x3202bc03f00ae) (w 0x70c5a140af888e 0x37e08e831a818b 0x1d62057c0af0b61 0xbf458e40e5968e))) (q (q (w 0x3fe038817081df 0x21bc35385fb03cd 0xeb2081c67f1842 0x1edc4db836d028e) (w 0x231a084c7c10dbe 0x252a085c8b9011a 0x196449d810d899e 0x23bc46a889d029e)) (q (w 0x197c69182d105b6 0x3082091c21512c6 0x4ee33f812d8ca6 0x64445c82f7052d) (w 0x11c443941498646 0x1c43be814914fa 0x138411285bd06e2 0x1ee451887f7066a)))) (q (q (q (w 0x246469187bf157a 0x139449682a10032 0x8544b184e7113a 0x23bc17082968293) (w 0x258c273889d0292 0x5261918191042a 0x52e49680191139 0x8544b184e509ce)) (q (w 0x40e081882a82a7 0x8544b1855d0045 0x9bc394870482b3 0x754014809301ae) (w 0x29d45d183ab029a 0x194c477836515a2 0xa3c33b816912ce 0x28cc4db86df14d6))) (q (q (w 0x187c3dc87b70f82 0x258c482832505a2 0xb4425d865f042a 0xa60ac821512c6) (w 0x259c359862d0269 0x2594014867712b6 0x188a014c9050ce2 0x35e05280fb042e)) (q (w 0x1894113845500e1 0x19c44b240fb8c4e 0x8545408962829b 0x2584186802882b3) (w 0x227412688ee8053 0x24b404980a314ea 0x15bc1f283e9019e 0x1cac380807d042e)))))))) (q (q (q (q (q (q (w 0x28416887f70e5a 0x15ba03ec21512c6 0x33c043821707ca 0x44c385870d0e12) (w 0x61c1878145012a 0xc943fb819500fa 0x99433d8165025e 0xeb41d58b231172)) (q (w 0x1bf451880291746 0x1f0436f87b7136e 0x29ac1688325051e 0x258c0ac87b91466) (w 0x19640114029842a 0x21e10a896300fb 0xa4128823912cd 0x2ea014c30d074a))) (q (q (w 0x3ec313857908de 0x256276889c8127 0x258c051c6510045 0x19ac4b380cf842a) (w 0x24ec57e889c81f7 0x8544b184e109da 0x29fc328844c8227 0x23bc16580ed1172)) (q (w 0x8544b18919197e 0x53c51640ed913a 0xe9419181491276 0x259a0a2c191042a) (w 0x193c61041498c9e 0x2ea0acc95d0cfe 0x77403887fb06da 0x2ab42e28b95066a)))) (q (q (q (w 0x1f1c16287f708a6 0x15bc12087b7136e 0x1efc55e89b50cc2 0x1ee451881590ae2) (w 0x8544b185bd1a46 0x2274066809c82cb 0x6740a282a50e26 0x2e5407d83a711aa)) (q (w 0x21cc3148269155a 0x1f1c16282a102ca 0x198412087b7136e 0x15c43df8abd136a) (w 0x348c3dc8a3102b2 0x33610a89630b7a 0x23bc45c8123010d 0x258c3df8d2315aa))) (q (q (w 0x114c3144087842a 0x2ab419a83a700e2 0x64c151836d005a 0x15c454587c7136e) (w 0x6e43dc87b70ade 0x197c3ca8abd136a 0x16f40438159019a 0x8544b182c50fee)) (q (w 0x21e06980fc805b 0x258c160813b11dd 0x212066c8d5042a 0xb2c48c889d1b16) (w 0x19fc09d88ef058a 0x87c10a80cd12c6 0x12ca07ec95b042a 0x54c48c41238ca6))))) (q (q (q (q (w 0x258c09188ef058a 0x22e209dc0cd042a 0xb2c164889d029e 0x8544b1865311de) (w 0x3f409d893b0966 0x8ec39d40cd819a 0x259435b800913e6 0x8c4013813481fb)) (q (w 0x1adc07e89f30eb2 0x3b2013c9650012 0x644415833b1706 0x26dc327895d1446) (w 0x197c3dc87b71462 0x258c01380cd074a 0x9c33f8c21042a 0x2584081802681db))) (q (q (w 0x40c4b2402781da 0x39625080e481db 0x13441a9804b1139 0x143c3ac85131276) (w 0x22e435586511296 0x257407289610196 0x534004864f12be 0xe244778905001a)) (q (w 0xd8c1c383810716 0x32e1be85e48097 0xf12072c3410779 0x12c4b380e501b6) (w 0x12e0258c210d6e 0x23bc1c3837b0779 0x9c46a804b0582 0x102025c21512c6)))) (q (q (q (w 0x158c2e683c902f6 0x2d1403940418d6e 0x82c041800d087a 0x29e441340738422) (w 0x21bc02586ab0d2a 0x2592041c67f1842 0x58409a80830012 0x12e025808312ca)) (q (w 0x1afc34d851f0d29 0x36e12e85428107 0x259428784e51275 0x39610a89630206) (w 0x5f411480db0799 0x139c267889d1296 0x1d6449d835304fe 0x24b435f804b0a1e))) (q (q (w 0x3b410a896301ca 0x58c247800c81b7 0xd9c30b40e584ba 0x3f633589650a2a) (w 0x1adc07e81a908c9 0x4ee6d980dc81fb 0x52400bc0fd002d 0x30419b889c81fb)) (q (w 0x184413081cf001a 0x18942b784530c1e 0x1fdc2de8a8d10de 0x2af451985e3074a) (w 0x1ee451886f30f7e 0x22e410a89630cbe 0x51600486188183 0x4a40a4c04f0269)))))) (q (q (q (q (w 0x2e840608965028a 0x178c32988ef03de 0x197c3df89b50d56 0x36c4b080fd12ba) (w 0x8544b1802711aa 0x12e00b89670096 0x259c02582c10ab1 0x235410a8963002e)) (q (w 0xd5c0764017804e 0x12e0818960804f 0x5c48c88ef005a 0x48c4ef402d93be) (w 0x12fc4a540c19276 0x30c13a82a50606 0x26dc3e8842b0bd2 0x23bc162865f0f6e))) (q (q (w 0x36e10a89631232 0x3b609b820b184d 0xb649d80c10059 0x1144078812f01fd) (w 0x31141d6828f0212 0x1b7c3dc8a330646 0x1edc4db81670f82 0x12c41d89648183)) (q (w 0x24644b08029120a 0x9c46a404b802e 0x258a013c9610096 0xb60168215021a) (w 0x6943ac404b8caa 0x3f6105875881e3 0xa8402580db12b9 0x90c4b38017004e)))) (q (q (w 0x5e0168651005a 0x8544b186550045 0x68405b4027802e 0x227445c88d506a2) (w 0xb2c16482c11232 0xb610a8963058a 0x42025c017019d 0x2c046c784210696)) (q (w 0x259c30f852b0f9a 0x8c01682428023 0x8544b180170cbe 0xce2e48032805b) (w 0x12c013801112c2 0x5bc0850023 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,17047691390),(2,9372063014108469395582),(3,120410818961567),(4,139103993340097),(5,1080990369104339070),(6,13825851550),(7,113262785314974),(8,76473229042241768296570970),(9,954870335467126933),(11,15101280346),(12,7416460412427028340857),(13,249),(15,319897662477796611213955866735391352799236),(17,15034138745),(18,4706088541220902511881684694409369),(19,15503933530),(20,981834201152577589),(21,5030513005693466223685751440326804),(22,13873091073996370501722),(23,66524010586132),(24,7261375016048990631702390764617732),(25,1139543212648210595),(26,596757225156414555084433989785),(27,9372081032906099392638),(28,8892344063958369771673),(29,9150639002940380889145),(30,112162870960277),(31,12396644407632502292552),(32,76472860044298904206246057),(34,210472778704296257388619669508),(35,139104396091605),(36,76775645036595923336593464),(37,17114546266),(38,76473413586244800112763033),(39,140204712665275),(43,237708971168674597677161480196),(44,1139541013624791229),(45,954869236425367636),(46,11363464596172608692259),(47,9335110967070528381114),(48,1153060608600187067),(50,13691617436),(51,77380144857966262361792681),(52,1139543212648046712),(53,1153060608667197633),(54,222656339492894),(55,1071985918897512661),(56,1769956437951479812),(57,8670884048183659610267),(58,1116992775226982457),(59,139650929770621),(60,76775645045663052284354755),(61,1139539912636825793),(62,15033884793),(63,12080996517),(64,1139543212648046779),(65,5172611207969868761600161622753467),(66,16913219770),(67,2089303612203420357026451801956356),(68,9335110964320407085237),(69,927844889882189994),(70,2089179),(71,107603032030833776471711840),(72,13020446739),(73,500955129352617456356292358765730758623236),(74,981868289771446362),(75,1878015339741216787),(76,224855362748446),(77,17047568602),(78,213860246470686),(79,873787398487720084),(81,17114595449),(84,9408911463508352622755),(85,139101912670389),(86,96717644530288698027581469),(87,71939794188739547437023390),(88,873787398689071253),(89,873797844385079445),(90,959373384130699413),(91,71032435642146788096630874),(92,139654957015226),(93,215509513912350),(96,4204034867085150900623163064228904492385796100),(97,4686017990756586233911),(98,8670811988390464225443),(99,986394983572717723),(101,113262651236539),(102,119855156772921),(107,4326845482936625256570873406601127445030658052),(108,1139543212648046780),(110,8707921668563799654570),(111,7158192487895150117023),(112,76775940166486703441641510),(113,38552297629426327288967101697735540889),(114,16040845503),(115,968380584794800279),(116,819744752983539863),(117,1139543212849717418),(118,8781708648707532505275),(119,77378373745322217379700889),(120,1139534412930949285),(121,140754468823221),(122,9298226471827102138524),(123,633897842784581568847011946656),(124,1769950939722170372),(125,123159933067354),(126,1139539913442025643),(128,76171108344352201986302108),(130,33618507613225018087701479954114147099096174018588),(131,122608902725799),(132,13909137798541888380959),(133,92367433187368),(137,8043649714231687520346),(139,2679077),(140,37480500743609352773345321),(142,873801142920011931),(143,1053937981793280162),(146,7416352313939464470676),(147,981891931754954907),(148,140203773485214),(150,16913219767),(153,51510039263269477034498124829424017412),(154,1917114),(155,1071985916682657962),(157,71335294308874646770376860),(163,1396146674501689375),(164,140204713001153),(165,539800194514652266603022450712),(171,13134568215973757943826),(179,11437274093764252966934),(181,139652406165558),(183,139653681234011),(187,1004423127654973561),(191,12214837302),(198,126456052408487),(203,279798025736176287515788148740),(206,10773132750418941878306),(211,94569275629730),(213,1013428127551529110),(215,307042983687591149205452980228),(216,170982178824247),(217,23576045938032805247467550),(218,115461271192207011437330494),(222,9408979024649991454840),(223,10847144907794660253730),(228,70126220802706440843501704),(230,111225344864155834132070433),(231,188186230592479744849797677060),(232,1035927981531652258),(236,139650460008539),(237,139103321989309),(239,1612349146651091011),(240,911231467481445165681302798340),(241,12027664488512367419461),(242,77378373754329416634458265),(244,633895727164397243246023319712),(245,25692219515670119061798916),(246,8855500134100294574284),(247,1612350795918270511),(248,819754098429468729),(249,968380583385440407),(256,8892235973167320187033),(257,38085258972482823352860702),(258,96718234826095758131191840),(262,118779507625996565514174468),(266,16711893082),(267,1747458785141817348),(269,981901275120279642),(270,544968544019193876),(273,1657386792661942317),(276,8892344075503443386521),(278,77380661366799778084012219),(279,881501563356358177856818610215),(289,119861196570678),(290,1080969476370210990),(293,23576857594774246886965252),(295,9372081002115880681535),(299,129758144315567),(307,130857723322573),(310,132507057873052),(312,12080619572),(314,4464607518426269229111),(316,1153060605781328059),(323,119860593516741),(330,108207531811620038246768743),(343,1008922876978339894),(344,16913219799),(355,140199812841524),(369,544968543952085028),(388,41210773886070370195046334872392351908),(393,15033917536),(394,8892344059559786389657),(418,112162871140533),(435,139104127639708),(443,123159329726664),(478,17047437498),(480,1116998272919437369),(493,129205838307517),(503,11953868503918762827842),(509,9298023808193998921884),(520,76169411041232688092758165),(522,136355080093915),(523,16913399920),(534,623996741687014830659672703038),(545,138553096568916),(574,76773873942032803559751850),(576,136354475966616),(584,8671010166567828152483),(587,1657386792662081613),(598,14228693186),(600,1153060608600088763),(625,140201558548671),(634,1004423127722606779),(658,1144030863786229881),(663,14093884491595690663998),(669,1139541563380555949),(674,140202833862830),(676,122610245099694),(681,100064014581814),(687,25301393476),(689,139101912703165),(691,8265123238055159177380),(708,15101018170),(711,7527140881267734954138),(724,71637525768281353465749659),(737,1058448729051619482),(739,11476992165),(743,132507192058014),(749,139104395894977),(750,16711630906),(755,14295711871),(766,132507192090782),(770,1058449279075770522),(778,2064618),(793,140201558532283),(794,129758144356522),(795,41210956427756803060080150397653926052),(802,103366643802266),(816,13578415989046484197455),(819,7822266265150013268120),(832,76473266012293858630000813),(840,77380587593328782422245536),(854,70125630596977421876273305),(868,131405465510039),(876,66527701696548),(879,3547457),(893,139104396091548),(895,9371999958209550753903),(899,7158151941202637955222),(914,1139516820946329748),(919,633893007081312119729128022171),(923,123159531028601),(930,131404995747998),(937,1139516821147672730),(940,16980385964),(947,1148557009375559868),(948,20871847992),(954,3252551),(956,1139543212849717450),(961,3416405),(968,16980287660),(970,3481957),(974,3449191),(980,130857656082637),(985,1085498367852232860),(998,1071985916682657955),(1000,3383679),(1001,1058466322244468931),(1004,8892402629444485013660),(1008,1153060608599883932),(1010,70124486750212318741995656),(1053,139104395993275),(1072,123158188531870),(1074,1941693),(1092,58337681405927365620785305),(1097,9298240007917839016138),(1099,102266796220470),(1101,136353804877976),(1118,138554573168797),(1140,7379517383580169338937),(1166,139654889652278),(1182,128657222787158),(1224,136354475983060),(1226,130304208838818),(1230,117111143178393),(1233,15033172059),(1234,7527113854721228750996),(1236,1004406083547381919),(1242,3481959),(1243,3383607),(1244,1697891148137685030),(1245,4464621033075992174633),(1246,66527701671977),(1249,11437373172956122243097),(1259,17114595540),(1267,1071985917487964323),(1268,1062978718233223331),(1270,3383655),(1283,77379554359468630516039833),(1287,1058467972921188506),(1289,1144031961552986197),(1291,1058466323385409690),(1293,3481897),(1295,544996034964029478),(1304,3416421),(1305,3416373),(1306,138554573168812),(1307,113262516822174),(1309,1612358493171146790),(1311,1612358493171146822),(1320,76473450290568017609162921),(1321,128657088569428),(1323,8301904120816382165128),(1326,13209003790334295916614),(1329,64684320570944889677881480),(1330,1035932929870848162),(1336,195720318197837),(1339,596759038582046463027678879880),(1344,206716306726965),(1349,1612349146650828835),(1356,1612349146650828841),(1358,13577312605488443564073),(1359,1135024764043100281),(1360,1878118146360385572),(1361,128657222492246),(1371,1387144423116546093),(1374,3481969),(1387,1058466322579816597),(1396,1139539911093215405),(1400,1693453527530406009),(1402,1062978717293699247),(1405,128657088274516),(1406,959372836119945369),(1407,1148557008972718273),(1408,1058450378654703779),(1412,855786745685713044),(1420,886461786363329514319882158127),(1426,9408852909567780593817),(1427,123159665344712),(1433,17047486523),(1434,11363577191111296720925),(1436,9371810779537410564153),(1441,1058448727910678691),(1445,1144050659828088958),(1449,9482765964655509110838),(1453,15101288620),(1459,1135006073419169829),(1460,1071985918628880557),(1462,9372022455321329320094),(1465,140204644991030),(1466,954862087989067925),(1467,1071986469458370723),(1468,1693492015000420408),(1470,11363464596172608577555),(1471,11437526295343385714710),(1473,869297544567750809),(1474,15033426016),(1481,11806208975238511042597),(1485,104466155413658),(1486,911217564834510601242796285999),(1490,10920747242002669969446),(1492,1008922877246775354),(1498,55617229322867031479206024),(1503,195724143730801),(1511,138550679953462),(1526,1062978718233223341),(1530,873787398823288983),(1531,968380583385489559),(1532,1080980466922553441),(1535,12148048029),(1538,88255385108873683681992741),(1539,102266661724212),(1540,128654940790836),(1542,77379554359467530467483801),(1543,139650057068596),(1544,139653681676340),(1547,16913219711),(1552,17047716058),(1562,103915929772194),(1563,14698586284),(1564,71335294173751263377039523),(1570,139101912670395),(1571,112163139592379),(1574,11806641322452408827960),(1578,14631256171),(1589,1008922877649428544),(1595,24093073464),(1599,102815747006615),(1610,107602220121856116385284149),(1612,139653681938516),(1613,1053958869561057377),(1617,1144037464882528377),(1632,8670956115124821655739),(1639,129758144225455),(1641,13873095563299326509177),(1645,131957099847792),(1654,1135024768069632121),(1655,1135030265627771001),(1661,846776247090618516),(1663,9371765743541136859193),(1669,139654621249656),(1675,17047716026),(1677,139654890193016),(1678,76773430940915565561577492),(1681,206716306726967),(1687,1135043459902242940),(1692,927846539149631651),(1698,626469599635503999223128817820),(1702,9298122893429356421191),(1704,544992183921860649),(1718,128655075303478),(1731,7822239241349198676025),(1733,959372836052836505),(1735,1058450378587398298),(1738,842268249215500451),(1741,873798943896707223),(1743,954862088324022309),(1751,116560715833428),(1758,671102868958674997),(1759,118211727753270),(1762,1144037459111125017),(1764,1144024264971591765)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2176902 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x25842028bbf003d 0x15ec2bc81df0286 0x1f342f181290bf6 0x194c4a588ef016e) (w 0x28c400a87f70ca2 0x197c3df89b50f72 0x25740088965019a 0x308410a8963004e)) (q (w 0x3a426440118022 0x149c1bf804d07fa 0x25840da86c7147e 0xd8c00b865b0066) (w 0x26d425889670022 0xb43db87d10f7e 0x854013895d077a 0x1b1c2fe80ea805b))) (q (q (w 0x12c4016837b071e 0x5c00883bd0426 0x460258c21042a 0x52a016c35101b1) (w 0x8544b184e909da 0x44a019c01712b6 0x4b400b895b06a2 0x5c07d40338066)) (q (w 0x197c1608242816f 0x8544b1803311aa 0x2dc02f8964819b 0x256c10d8c5512be) (w 0x17e10a8963002e 0x259402f804f0135 0x2dfc47740cf816e 0x1a3c26486590192)))) (q (q (q (w 0x36610a89630a4e 0x6d41b18ae90f21 0x1edc3e889b701b2 0x176c01988d5019a) (w 0x259402f804f12ce 0xff401180cf016e 0x8544b180170af2 0x258402789670bd2)) (q (w 0x2dc4b2805f0bb6 0x1efc06680228067 0x258c00b8033136a 0x73c0494033842a) (w 0x256c019821a80bf 0xce10a8963002e 0x9e019802712b9 0x31141a5845d0f65))) (q (q (w 0xce2fd85c90ece 0x24e18c820b0f21 0x2462066c0bf19f5 0x8544b180271502) (w 0x56c09380dc819f 0x2c244d2820b06ce 0x146402583bd0136 0x2dc4b287910a2e)) (q (w 0x36405f809481b3 0x8544b1801712b6 0x258c00b895b0436 0x9f411f4095842a) (w 0x3661688ab6817f 0x16bc23e84890115 0x2182045caf50b66 0x7cc092809f02a2))))) (q (q (q (q (w 0x22e42cb86ad016a 0x443638aa10332 0x24ec496889d0962 0x138427484ed0046) (w 0x24143dc804b0136 0x235401482d1019e 0x246405b8965012a 0x258c00b895b004e)) (q (w 0x82c05f4011842a 0xc4c640178692 0x9e2ee890e8007 0xec4102832d0495) (w 0xd82014c1970576 0x4a45b640958282 0x2fe10680ba816f 0x47a067c1e901ed))) (q (q (w 0x23402540db8316 0x14026809a81bb 0x22ac4c7850f0a0a 0x334a074c01b0c3e) (w 0x14141f085670abe 0xc4ce8347019a 0x26a066c83b0bb6 0x1e4428284b90d02)) (q (w 0x197c00140eb931e 0x262402380ea81ef 0x26a023c98f01d2 0x6442828791002e) (w 0xbc14886fb118e 0x28cc02380a1017a 0x33447180f70f72 0x249c4558003058a)))) (q (q (q (w 0x263c07489890bb6 0x6c697401782d6 0x107c2178934808f 0x1ebc2b7862307c2) (w 0x28ec3cd879d1462 0x1244241897b082a 0x36543a281ad146e 0x261c0328cc10476)) (q (w 0x17f42db846b10ca 0x84c4f385b30bc6 0x345c090811b131e 0x26e00d84f7011a) (w 0xae40eb81f71189 0x15ec32f8625035a 0x28c44f687bf0f5a 0x16dc2b7878f0f2a))) (q (q (w 0x1945f682370476 0x10543e983e108ce 0x46c306848d12f6 0x17f44c385e309ee) (w 0x26c063898b0242 0x2f600d808d1a2e 0x26d42b783e10529 0x3363dc87bf1462)) (q (w 0x95c23588651981 0x48405e800f04ba 0x345c04d80c709ee 0x1ecc449409b811a) (w 0x345c08d84f70136 0x974007409b811a 0x2fb411e831d1352 0x33ba007c48f0416)))))) (q (q (q (q (q (w 0x6c4c58b5b186e 0x2f40078b68817b 0x23468b8449141e 0xc7c11e85b2801f) (w 0x8c68d40e98416 0x39419082110a92 0x23468b80e916b6 0x2522074c4f90036)) (q (w 0x3de00180eb9426 0xac45440fb8cd6 0x6c4c5894709ce 0x3ec32a80e08057) (w 0x36540d6802b0cd6 0xf040468d1716ea 0x3474001402b8036 0x18dc21640fb811a))) (q (q (w 0x24d432a861b03a2 0x262c4a3804709ca 0x27c05080fb0cd6 0x2541fd82350056) (w 0x5541c783c10282 0xc8c1a2800d000e 0x333c1b180cb0d92 0x16ac2d28321063e)) (q (w 0x178c0748441088e 0x1e00d808d1a2e 0x23844c583231b79 0x1da40b3402b8036) (w 0x6c4c5809f0192 0x3a60a08100808f 0x93c47c802b008e 0x24944708007011a)))) (q (q (q (w 0x363c2238d388057 0x39c54f404793ce 0x1c023898b1b36 0x39e00d808d1a2e) (w 0x3d4188838f015d 0x39c04f813d0822 0x345c01585c3008e 0x2f2015c007011a)) (q (w 0x2be0468d17067a 0x345c01583430179 0x1c1a015c08d015e 0x238447c804701ce) (w 0xb6c16882c51152 0x262c05789250056 0x6c003808d1a2e 0x11e3d483448057))) (q (q (w 0x2be04680071a2e 0xc05780771671 0x2be046802b0cd6 0x5fa05ec08d00ed) (w 0x344db85c316fe 0x197c0648c7f0f6e 0x16c41b1809f088e 0x3ec1058b9b0142)) (q (w 0xc191809510ca 0x345c00380bd015e 0x234015866b11c6 0xac33580bd01d2) (w 0x23468b8047000e 0x2b5c04f4007800e 0xae0b1815f09f2 0xac0068a171321))))) (q (q (q (q (w 0x18141058b5b186e 0x1c322831b063e 0x1e00d808d1a2e 0x283c072806f02ed) (w 0x1c007866b0006 0x13d40bb402b811a 0x19ac0018a0f1a2e 0xac0468007001e)) (q (w 0xf7c2fe8078800f 0x119c23587a91322 0x46c0328b5b186e 0x23468b80070242) (w 0x334a007c01b0892 0x1954005897d019a 0x13ec4a484cf12b2 0x19ac001803700ee))) (q (q (w 0x11245f685b70136 0x4840078b690bfa 0x6c0468d17000e 0x42c16c80e08017) (w 0x31449381ad0396 0xc03b80b71686 0x28d43358b010476 0x31c278809b10ca)) (q (w 0x4842fe85e30016 0x6c0468d17000e 0xae00d8d1a801f 0x84c27b800f0b65) (w 0x345c003800b018e 0x34e41d0400f811a 0x2ddc2d484470196 0x84c00785b5026e)))) (q (q (q (w 0x1c090800b018e 0x2d0a003c08d1a2e 0x15c41518191035a 0x1ee43db8a31136e) (w 0xb141b185b71a46 0x44337898b124a 0x1c61080850702 0x23e43e68b770036)) (q (w 0x19bc0428c210152 0x348a005c0070022 0xc6a007c2c51372 0xcfc14080830e5e) (w 0x8b201bc6a90702 0x8c4c540478d4e 0x6c008866f00df 0x3084023c0470ca2))) (q (q (w 0x2fa03bc007010a 0x19444ab80d501a6 0xe4c1ca800d08da 0x15bc1528b9300ee) (w 0x28c44db86df0ae2 0x1edc3e081bb0372 0xb14691800f0f72 0x35444628037124a)) (q (w 0x16dc40580851842 0x25ec47c826d0256 0x1c008866f1316 0x6c03740378036) (w 0x30841b1804680df 0x193c01b8007010a 0x308432980071842 0xcbc6264037800e))))))) (q (q (q (q (q (q (w 0x1c4c05a8c05024a 0x27449a8947020a 0x22a41e983e707ca 0x270c09980d509b2) (w 0x28c42b7800f1016 0x1efc55e8b9d0f72 0x1b643e086df1726 0x1edc4db82a50192)) (q (w 0x354446282c51a46 0x6fa023c01b1316 0x1b4101871d1376 0xac44ab80d5008e) (w 0x2af44db8b9d054a 0x3c3df87b7030a 0x11b41628d230db2 0xe541c0800d124a))) (q (q (w 0x305c2d083630726 0x105c00580851842 0x1c008866f1316 0x133c22140478036) (w 0x19bc4c5808501da 0x1bc00d80070022 0x16dc01b88f9008e 0x1c008866f12ae)) (q (w 0x194c0038c210ca2 0x27a01bc0071842 0x19bc5bc40478162 0x22a2036c01b0022) (w 0xa944e180c9008e 0x4ec32889570362 0x2494222843d058a 0xd8c1ca8381001a)))) (q (q (q (w 0x308432988f91316 0x1cc10880110cde 0x1c042800b0b5a 0x2e00d80370b5e) (w 0x2144c580ed19d9 0x19bc610800b0ca2 0x8c00d80070022 0x19bc61086511316)) (q (w 0x2e00d80070022 0x101418482a10365 0x66432889571a9a 0x17452e8b1916ce) (w 0x28cc4da86df051a 0x1ee43df87c1035a 0x30d41688a81143e 0xd14492824511c2))) (q (q (w 0x178c0428323188e 0x105c09481430c22 0x182c4bd898b0bf6 0x1c008866f1842) (w 0x6c21f800b002a 0x4a41ca85ab0632 0x1c610800b010a 0xde63b8a5c802b)) (q (w 0x29744da87bf00d9 0x3084005860b0bc6 0x11e00380110cde 0x353402ec3f107bd) (w 0x262c160806f808e 0x3084005860b12f6 0x6c00380110cde 0x182c037897a80e7))))) (q (q (q (q (w 0x443378c210016 0x1aac593406f800e 0x22a41e58afd0032 0xae416282cb124a) (w 0x23e403988e100de 0x54432880650ca6 0xe544c5831b022a 0x308400580850252)) (q (w 0x6c00380110cde 0x443378b7280e7 0xf7a03bc0071842 0x2fb4039801507b6) (w 0x560038085002a 0x2a7a03cc1ef0061 0x31fc1098bf517ee 0x3084005898b0252))) (q (q (w 0x1c04280110cde 0x31dc03c40838036 0x50c2f1880b12ae 0x262c2fd84170252) (w 0x3084005860b12f6 0x6c00380110cde 0x363c04886510137 0x30840058129072a)) (q (w 0x3532048c007010a 0x11642648047085e 0x4544f4813b050e 0x1dc048815d023a) (w 0x182c4bd860f0252 0x443378c210016 0x540418007010a 0x249419d88e08123)))) (q (q (q (w 0x23e404fc2c50582 0x262c04880a98ca6 0x214008866f1842 0x37a048c01b000e) (w 0xe5400a80911602 0x3084042800b0252 0x2bf46774015800e 0x238445483cb0d56)) (q (w 0xb1416082cb124a 0x11c00d898b0572 0xc6c0a8865311f2 0xe54008866f07fa) (w 0x3084042800b0252 0xff401b4091800e 0x2c305898b0bc6 0x1c008866f1842))) (q (q (w 0x21404880a90036 0x443378c211316 0x262a01bc01b000e 0x2dcc048c01b013e) (w 0x308404280110cde 0x5d4092409f800e 0x2860508b7d1152 0x4441f780a7012d)) (q (w 0x188c1118217045e 0x1dc43c08713007e 0x10142018099013a 0x6ec0dc8079010e) (w 0x26d402f40799462 0x6ec052819b157a 0x287c10e82e30f7e 0x238404d805f8cbe)))))) (q (q (q (q (q (w 0xe94623833b08a2 0x178c4c5880b010a 0x105c4bd81290286 0x17ec305859d03a6) (w 0x2c04f80770646 0x443378c210ca2 0xc4a043c01b000e 0x36410e80a101ae)) (q (w 0x4a40a1880b010a 0x6ec191859d0b36 0x182c4bd85e3143e 0x2af43dc8a3300ee) (w 0x19bc4c5865f0f7e 0x2c2fd84170022 0x6c04f80071842 0x114426a8078812f))) (q (q (w 0x27404b88e1068a 0x101455e89b50062 0x9d43dc87bf0376 0x21c492865f143e) (w 0x202c042865112ae 0x105c09481430bc6 0x44337897b1316 0x17ec305859b0836)) (q (w 0x1dc0038c210016 0x6c01b8015013e 0x20c01b805c8063 0x1741a2809480bb) (w 0x31fc2d5820b0b36 0x182c2fd80850252 0x6c0038c210016 0x1d6c02f80f880bb)))) (q (q (q (w 0xcec1bc845111c2 0xa9402e83a5188e 0x1edc0dc81bb136e 0x20c1e9865f143e) (w 0x27c03b80310192 0x202c33e8c170646 0x21409481430bc6 0x19bc4bd898b082e)) (q (w 0x542ce81d30022 0x2c2fd860b006e 0x5600d80071842 0xc6410585ab00e5) (w 0xdc0428129072a 0x540038c210016 0xe5400a8b0101be 0x214610800b0252))) (q (q (w 0x19440374015800e 0x8f403285a5006e 0x23e404885fb117a 0x542d383190ca6) (w 0x30840058129072a 0x1c04280110cde 0x15ec0c8801e8063 0x1efc51889b50ae2)) (q (w 0x4202806d0f72 0x13244ab809b008e 0x194c47c80910062 0xc6463f832102ba) (w 0x202c00a85b70b4e 0x4a41ca81430bc6 0x2c305897b010a 0x1c008866f1842))))) (q (q (q (q (w 0x2aa000c615006e 0x1a7c2fd868904ce 0x5046a240078b92 0x1e00380330bf6) (w 0x1d9c00382670ac5 0x1e00085fb0b92 0x237a005c01b114d 0x6c4a240158036)) (q (w 0xc600d8932803f 0x23da019c01b1315 0x6c4c040378036 0x17600d86c6808f) (w 0x2d2a02fc01b12dd 0x6c685406d8036 0x1ce00d889a80df 0x1203bc01b0901))) (q (q (w 0x6c0de40058036 0x20e00d80e080f3 0xf0203ac01b00e9 0x6c01d40858036) (w 0xee33b80268037 0x212043c673008d 0x12a048c0230cb2 0x2025c08d0cf2)) (q (w 0x2ce4001408d81e6 0x25e67f8002812b 0xc200fcd87003d 0x2ea4013409991d2) (w 0x8601081ea8137 0x1a4201ac5910069 0x74022409f8d6e 0x1162c880e2803b)))) (q (q (q (w 0x42028c05103c1 0x112400840a18882 0x29e2238010814b 0x42054c4ff0021) (w 0x141400840af8a12 0x2d609080108163 0x4205bc11b0021 0x142c00840bd89ee)) (q (w 0x460638010817f 0x1aa062c4f10a39 0x14c028406b8d46 0x189422a862680a3) (w 0xae450381f080a7 0x1aac1c48277018f 0xc5403a40cd80ea 0x302406e40d383e2))) (q (q (w 0x301c00086a100c2 0x135416340d581ba 0x35600a80d511ae 0xa06bc04b008d) (w 0x21c00140d98ce6 0x1a24057856281bf 0xc7c32280da81c3 0x38e057806481b7)) (q (w 0xafc00540e5817e 0x39e33c80468017 0x8a401c81070401 0x7c403a808501a6) (w 0x2f3c35b856a8073 0x9dc04b81fd0846 0x13140068a3709c6 0x295c0af8a63081e)))))))) (q (q (q (q (q (q (q (w 0x10c15c808502fa 0x4c25640d380ea 0x10c218813f096e 0x2f3c35b80ce8027) (w 0x28dc0fe81f5007a 0x342718277012e 0x21415c84a3093a 0x57c069801300ea)) (q (w 0x2140be810f14ae 0x4e15c80750086 0xf61e786b7179d 0xf413d8759179d) (w 0x1514592403d82fa 0x3360f88085019a 0xae4066803d012d 0xe40098075010a))) (q (q (w 0x10448e403d83e2 0xae401c80130946 0x1d40428037007a 0x311c1af40cd8d16) (w 0x31c1e5827b027a 0x10406688fb0d56 0xf408780130946 0x21415c817d0072)) (q (w 0x4e03a8043006e 0x2bfc01cc6790035 0xf600080dd010a 0xf4020c4e1003d) (w 0x7c401b801311e2 0x5cc2e7403d806e 0x29441e8806714ca 0x62430f83a516a6)))) (q (q (q (w 0x10c140859703fe 0xc6444b40c78402 0x127c01a8a6511f2 0x165c0ff818914ee) (w 0x31c10080430502 0x943018034818f 0x8042cb828104b6 0x1fc4ca80c6804b)) (q (w 0x7fc0c487e5186a 0x165c10080430502 0xdc0f880250572 0x6a01ac08500ea) (w 0x4c011401b8ce6 0x23c203fc03703e2 0xdc0f880130082 0x4c0268d6c8027))) (q (q (w 0x1fc0428097123a 0xd401e803703e2 0xd633c80b08027 0x239433e86770aa5) (w 0xf600080850682 0x4c04c84e911e1 0x9ec3ac4013806e 0x4020c6b7181a)) (q (w 0x214009803d00ea 0x16b2009c03703e2 0xd540774037814e 0x2fc06a8c0e807b) (w 0x304400982c106ce 0x400982c101aa 0x11c05f836680ff 0x1fc01586730cea))))) (q (q (q (q (w 0x19f4013402b812e 0x5e41e58381004f 0x1a8c1b380590133 0x21401580dd0002) (w 0x37401c807f0572 0x2c00a402b8056 0xf2005c01303e2 0x5614086fb0d6a)) (q (w 0x9c2015c02b0015 0x235a01ec0130582 0x238c33a80a909c2 0x7c00982c101aa) (w 0x4c160803d11c2 0x96012806680b3 0x238403fc6750161 0xb0406a88e3007a))) (q (q (w 0x192009c0590026 0xda01ec5ad0142 0x4c01340378c1a 0x4042804f01ba) (w 0xac344800080b3 0x2841a0803a8143 0x16404b8001010a 0x1ec00d40a18026)) (q (w 0x137c00f407b810a 0x28435b805f00f6 0x40098031010a 0x163a00fc059012e) (w 0x82c5f680cb017a 0x16603f80968063 0x25a020c1db0081 0x9c042804f0cea)))) (q (q (q (w 0x2ed202fc0af0026 0x114444407b831a 0x72401b81ed001a 0xc201bc0430b22) (w 0x1bc03d80318c6a 0xae400d8c39006e 0x7c02080430026 0x1a2c2b1800b0056)) (q (w 0x17c05f806504f6 0x7e33a808500ea 0x37435180990189 0x25a01bc5630082) (w 0x4c15c8037003e 0x17c04280750016 0x2c03580588017 0x25a005c0850056))) (q (q (w 0x2c000401b8036 0x7e05285ac8017 0x4c00d80690001 0xe200dc0850016) (w 0x2c337803300d2 0x6a005c013010a 0x42005c00b01ba 0x4605b801f0fb2)) (q (w 0x5ba009c6750005 0x19d40ec401b8cea 0xae28780a2803f 0x1622019c83b0269) (w 0x2d42fe40378cfa 0x143c01140118022 0x143c03f806c8073 0x10427680168083)))))) (q (q (q (q (q (w 0xc28789730cfe 0x18ca00bc0b900fe 0x82c34180930c6a 0x35c25886850f22) (w 0x5c32880170072 0x9c01580168073 0x5e00b80dd0072 0x2a2015c6790151)) (q (w 0xd9c01e40398cea 0x10633b8588807b 0x85c01f81970c51 0x11602b86268087) (w 0x5c01c8dc91291 0x16601c800280af 0x3f4045405780ae 0x1dec021405f868e))) (q (q (w 0x24f42678a528087 0x37c00b80eb002e 0xfc3ba877e80d7 0x45c0f1403f83c6) (w 0x2a742bc8661033a 0x28c455e89b500a2 0x20c3dc87bf030a 0xc32f86d90092)) (q (w 0x262437f89850b72 0xb140b5406d92fa 0x106c145865500da 0xc03584bb00ae) (w 0xfa036c039124e 0x25f431185790cc2 0x195455e89b50dfe 0x197c02487bf07da)))) (q (q (q (w 0x26242dc806d012a 0xe400189851292 0x157400b806b0976 0x29c201fc0570836) (w 0x2ec04e8071042e 0x11602980448093 0x27402480550085 0x5c01c80f68087)) (q (w 0x14e01c89888093 0x238a02ac6550091 0x4ac59a836700be 0x15ba02fc0171292) (w 0x6e406886210042 0x3c15283af0442 0x10c1b681470212 0x106c2ae85eb00be))) (q (q (w 0x2af43dc8a331462 0x1f0436f87b7136e 0x23ec0f78949101e 0x26d4029805512fa) (w 0xfc00b865f0f7e 0x22aa007c03900ae 0xa5c17b805f89ce 0x5c4a4834701e2)) (q (w 0xa442b684b480d7 0x198420085bf003a 0x2af43dc8a330f06 0x1efc4da85791516) (w 0x8fc3ac401d8cbe 0x15cc2db82110322 0x6ac0108157001a 0xa9406080c901a2))))) (q (q (q (q (w 0x10c130814306da 0x238c59a801d008a 0x2a2c02888c700d6 0x7bc00780831532) (w 0x14c20d855d11f6 0x2af43dc8a331462 0x1edc4db87bf136a 0x252440780570cbe)) (q (w 0x25f401f8049002e 0x12432c803900aa 0x2a2007c041001b 0x3400789130cfa) (w 0x3e01c8926801b 0xe447d400d801a 0x12432c800d058a 0x762006c059001e))) (q (q (w 0x3405480391076 0x1a22007c023001b 0x1954007401d868e 0x138400b8c98801f) (w 0x860068005170a 0x8400680870009 0xa40cb81cc8043 0x1b7c4688497015a)) (q (w 0x1efc3e0808d157a 0x30c691852f0a62 0xa63f7836f058a 0x2fc05780ab0fc1) (w 0x3402e808c807f 0x2fc01e40418042 0x19dc486803d8a76 0x142f180210cea)))) (q (q (q (w 0xf44844043801a 0x10c2f486750cee 0x14010800f0bc6 0x2fe45c2400f801a) (w 0x8c0148dbe807b 0x24432f87b70fa2 0x174007803d09c2 0x140108041170a)) (q (w 0x5c6358017001a 0x1743f0400f801a 0x2fc6228021001a 0x19d4007806f015e) (w 0x2e12002c00d000a 0x5c64d400f801a 0x3400b8ca3001e 0x19dc04d402181be))) (q (q (w 0x82c05f80648053 0x2bc01ecc45063e 0x36ba020c5c90022 0x140108041002e) (w 0x104270800e8083 0x3e00680171946 0x142e480110079 0xc01d80af0042)) (q (w 0x19d46514005801e 0x4c002800d002e 0x4e406d4005800a 0xd1c00e86fb17fe) (w 0xdc3508060801b 0x2bec2678aa2801f 0x194400280dd002e 0x1406e800f000a))))))) (q (q (q (q (q (w 0x374007800501ae 0x1400b89d7000a 0x3e1bd8278800b 0x3252008c0090009) (w 0x5e4a088d100b6 0x2401c802b1309 0x82c0184009800a 0x2fc057836700ca)) (q (w 0x8633a801d800a 0xae03f800900ed 0x2ba418f83b70ccd 0x2fc05780650416) (w 0xc60028341007e 0x19d405884e100b5 0xde0048b85000a 0x6600c8d8b0e6d))) (q (q (w 0x23c03f84e1002d 0x1457887b91462 0x2400280370032 0x336a00bc0210056) (w 0x179c00bc0170042 0x5e00480170052 0x1d4c57480b701c5 0x6633a800506f6)) (q (w 0x5e00b800900f9 0x18c2d980c50149 0x862e380b3034e 0x22ac00b80091b89) (w 0x1340114029802e 0xa465180050012 0x2612014c0170012 0x240148ca3006a)))) (q (q (q (w 0x5e0518009802e 0x2400b80110291 0x7401d4009800a 0x5e00480030cea) (w 0x24001801900dd 0xc00b80868033 0x39a014c6510012 0x1ba015c0dd0022)) (q (w 0x39200ec675003a 0xa01ac0e10baa 0x194401c85250056 0x5f417e809e8057) (w 0x176c0154037800a 0xae0028029006e 0x1ad4070403780ee 0xdc33a8005002a))) (q (q (w 0x196401240398052 0xe439b8002807b 0x1ad401b8015007a 0xac0148651000a) (w 0x5601480050bb6 0x11c004804b01b1 0x1a2c004801c8053 0x3740278026803b)) (q (w 0x1400e8003004f 0xd4403c401d8012 0xa2015c009000a 0x294200ec009003a) (w 0x14172834106f6 0x19c1bb8778806f 0x1414086b50c82 0xd201cc0110b92))))) (q (q (q (q (w 0x7401ac0050d6a 0x17a020c675007b 0x25242fe838503ca 0x1a42ed80070072) (w 0x4d400282810d6a 0xde020801d006e 0x1cc2668025126d 0x176c00385c91292)) (q (w 0x9600286b5002a 0x74020803d02de 0x940028149006e 0x9600e8041006e) (w 0x256402780070269 0x1400e8015004a 0x6404340158082 0x6632980090006))) (q (q (w 0x20400f401d806a 0x1400c8007003a 0x6435a800f026a 0x4c40d74007800a) (w 0xb8c22b8a1b174a 0x6dc08c802f0f7e 0x2ccc32f89bd1b3e 0x1fbc46888b5127e)) (q (w 0x6c2d084e1055e 0x1c00580150cfe 0x268c00486510c3e 0x2401a80230caa) (w 0x1e00480050bb6 0x1a400b400b81be 0x9c00380050016 0x32003c007000a)))) (q (q (q (w 0x4d4002802d0d6a 0x140038009005a 0x11c02580df0017 0x1e4009400d8016) (w 0x1c005800506a2 0x68c0108724801f 0x39405f82f31706 0x3c01f80310d06)) (q (w 0x340038015000a 0xd4403c80030076 0x2e0058005000e 0x3e00285db0055) (w 0x2400180890075 0x3c002800d0bb6 0xcc001c0070016 0x140088002800b))) (q (w 0x140048028800b 0x80030022 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u46 := (R u110 Z2329 110)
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
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3928,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1027 u5 5),Z1758,Z2837⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4007,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1207,(R u71 Z1993 71),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z565,Z4079,Z565,Z565⟩,Z1420,(R u110 Z2359 110),Z3403⟩,⟨⟨Z787,Z4159,Z787,Z787⟩,Z1564,(R u123 Z2625 123),Z3696⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3949,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1071 6),Z1828,Z2863⟩,⟨⟨Z421,Z4026,Z421,Z421⟩,Z1322,Z2045,Z3293⟩,⟨⟨Z622,Z4098,Z622,Z622⟩,(R (R Z1480 u89 89) u125 125),(R u110 Z2379 110),Z3509⟩,⟨Z873,Z1585,Z2700,Z3791⟩⟩,⟨⟨⟨Z164,Z3967,Z164,Z164⟩,(R u7 Z1116 7),Z1886,Z2909⟩,⟨⟨Z466,Z4044,Z466,Z466⟩,Z1379,(R (R Z2196 u41 41) u59 59),Z3311⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z4118,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1511,Z2414,Z3569⟩,⟨Z925,Z1628,(R u50 Z2766 50),Z3864⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3984,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1163,(R u70 Z1944 70),(R u123 Z3083 123)⟩,⟨⟨Z507,Z4061,Z507,Z507⟩,Z1404,(R u44 Z2235 44),Z3341⟩,⟨⟨(R u71 Z730 71),Z4136,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1533,Z2444,Z3614⟩,⟨Z978,Z1693,(R Z2805 u114 114),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3934,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1037,Z1773,Z2841⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4012,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1214,(R u71 Z2000 71),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R Z576 u108 108),Z4084,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1424,(R u110 Z2363 110),Z3441⟩,⟨⟨(R u65 Z821 65),Z4164,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1569,Z2678,Z3756⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3953,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1077 6),Z1837,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z431,Z4030,Z431,Z431⟩,(R Z1347 u59 59),Z2059,Z3299⟩,⟨⟨(R Z630 u69 69),Z4102,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1487,Z2383,Z3517⟩,⟨(R Z895 u114 114),Z1608,Z2736,Z3823⟩⟩,⟨⟨⟨Z190,Z3971,Z190,Z190⟩,(R u7 Z1130 7),Z1895,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z474,Z4048,Z474,Z474⟩,Z1384,(R (R Z2218 u105 105) u108 108),Z3316⟩,⟨⟨(R u7 Z694 7),Z4122,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1516,Z2419,Z3575⟩,⟨Z931,Z1635,Z2781,Z3875⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3989,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1178,(R u70 Z1950 70),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z521,Z4065,Z521,Z521⟩,Z1408,(R u44 Z2240 44),Z3372⟩,⟨⟨Z749,Z4141,Z749,Z749⟩,Z1538,Z2481,Z3620⟩,⟨Z990,(R u50 Z1705 50),Z2811,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3938,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1045,Z1778,Z2847⟩,⟨⟨Z368,Z4017,Z368,Z368⟩,(R (R Z1293 u25 25) u58 58),Z2005,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z587,Z4088,Z587,Z587⟩,Z1456,(R u110 Z2368 110),Z3470⟩,⟨Z845,Z1573,Z2683,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3957,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1093 70),(R Z1847 u108 108),Z2896⟩,⟨⟨Z448,Z4034,Z448,Z448⟩,Z1365,Z2117,Z3303⟩,⟨⟨(R u6 Z650 6),Z4108,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1494,Z2392,Z3546⟩,⟨Z902,(R Z1613 u64 64),(R Z2750 u125 125),Z3829⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3975,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u71 Z1146 71),Z1905,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z486,Z4052,Z486,Z486⟩,Z1388,(R u44 Z2227 44),Z3320⟩,⟨⟨(R u71 Z714 71),Z4127,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1520,Z2424,Z3589⟩,⟨Z950,Z1639,Z2788,Z3880⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3995,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1190,(R u7 Z1968 7),(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨Z528,Z4069,Z528,Z528⟩,Z1412,Z2276,Z3378⟩,⟨⟨Z761,Z4145,Z761,Z761⟩,Z1544,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3641⟩,⟨Z995,Z1720,Z2817,Z3918⟩⟩⟩,⟨⟨⟨⟨Z35,Z3945,Z35,Z35⟩,(R Z1054 u69 69),Z1798,Z2855⟩,⟨⟨(R u65 Z396 65),Z4021,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1318 u89 89) u122 122),Z2033,(R u123 Z3256 123)⟩,⟨⟨Z612,Z4093,Z612,Z612⟩,(R (R Z1476 u89 89) u125 125),(R u110 Z2374 110),Z3495⟩,⟨(R u50 Z860 50),Z1579,Z2693,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3961,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1100 70),(R Z1851 u108 108),Z2905⟩,⟨⟨Z457,Z4039,Z457,Z457⟩,Z1375,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3307⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z4113,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1505,Z2410,Z3563⟩,⟨Z913,Z1623,(R u50 Z2754 50),Z3859⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3979,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1153 71),(R u70 Z1935 70),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z501,Z4057,Z501,Z501⟩,Z1393,(R u44 Z2231 44),Z3331⟩,⟨⟨(R u71 Z723 71),Z4131,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1526,Z2433,Z3603⟩,⟨(R Z973 u52 52),(R u65 Z1670 65),(R Z2801 u114 114),Z3897⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3999,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1198,(R u7 Z1977 7),(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨Z554,Z4075,Z554,Z554⟩,Z1416,(R (R Z2328 u105 105) u125 125),Z3385⟩,⟨⟨Z777,Z4155,Z777,Z777⟩,Z1558,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3670⟩,⟨Z1000,(R Z1744 u114 114),Z2833,Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3929,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1032,Z1760,Z2838⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4009,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1210,(R u71 Z1994 71),(R u110 Z3198 110)⟩,⟨⟨Z567,Z4080,Z567,Z567⟩,Z1421,(R u110 Z2360 110),Z3425⟩,⟨⟨Z789,Z4160,Z789,Z789⟩,Z1565,(R u123 Z2638 123),Z3708⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3950,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1073 6),Z1831,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z424,Z4027,Z424,Z424⟩,(R (R Z1344 u25 25) u59 59),Z2048,Z3294⟩,⟨⟨Z625,Z4099,Z625,Z625⟩,Z1481,(R u110 Z2380 110),Z3510⟩,⟨Z876,Z1586,(R u61 Z2702 61),Z3792⟩⟩,⟨⟨⟨Z187,Z3968,Z187,Z187⟩,(R u7 Z1120 7),Z1889,Z2910⟩,⟨⟨Z468,Z4045,Z468,Z468⟩,Z1380,(R u123 Z2213 123),Z3313⟩,⟨⟨Z686,Z4119,Z686,Z686⟩,Z1512,Z2415,Z3570⟩,⟨Z926,Z1629,(R u50 Z2770 50),Z3866⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3985,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1168,(R u110 (R u70 Z1946 70) 110),(R u123 Z3085 123)⟩,⟨⟨Z510,Z4062,Z510,Z510⟩,Z1405,(R u44 Z2236 44),Z3351⟩,⟨⟨(R u71 Z732 71),Z4137,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1534,(R u110 Z2465 110),Z3615⟩,⟨Z979,(R u50 Z1696 50),Z2806,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3935,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1039,Z1774,Z2843⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4013,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1269,(R u71 Z2002 71),Z3211⟩,⟨⟨(R Z577 u108 108),Z4085,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1426,(R u110 Z2365 110),Z3445⟩,⟨⟨(R u65 Z824 65),Z4165,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1570,Z2679,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3954,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1086 70),Z1838,Z2889⟩,⟨⟨Z433,Z4031,Z433,Z433⟩,(R (R Z1348 u25 25) u59 59),Z2060,Z3300⟩,⟨⟨Z633,Z4103,Z633,Z633⟩,Z1488,Z2385,Z3521⟩,⟨(R Z896 u114 114),(R Z1609 u64 64),Z2742,Z3825⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3972,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1139 71),(R Z1900 u69 69),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z477,Z4049,Z477,Z477⟩,Z1385,(R u44 Z2224 44),Z3317⟩,⟨⟨(R u7 Z703 7),Z4123,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1517,Z2420,Z3577⟩,⟨Z939,Z1636,Z2782,Z3876⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3991,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1181,(R u110 (R u70 Z1951 70) 110),(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨Z525,Z4066,Z525,Z525⟩,Z1409,(R u44 Z2241 44),Z3373⟩,⟨⟨Z751,Z4142,Z751,Z751⟩,Z1539,(R Z2486 u108 108),Z3627⟩,⟨Z992,(R u50 Z1707 50),Z2812,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3942,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1048,Z1783,Z2849⟩,⟨⟨(R u1 Z370 1),Z4018,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1295 u58 58),Z2011,(R u123 Z3242 123)⟩,⟨⟨(R Z602 u5 5),Z4089,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1462,(R u110 Z2369 110),Z3488⟩,⟨(R u50 Z852 50),Z1575,Z2690,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3958,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1095 70),Z1848,Z2902⟩,⟨⟨Z450,Z4035,Z450,Z450⟩,(R u123 Z1367 123),(R u44 Z2132 44),Z3304⟩,⟨⟨(R u70 Z661 70),Z4110,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1496,Z2394,Z3547⟩,⟨Z903,Z1614,(R (R Z2751 u113 113) u125 125),Z3830⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3976,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1148 71),(R u6 Z1918 6),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z490,Z4053,Z490,Z490⟩,Z1390,(R u44 Z2228 44),Z3321⟩,⟨⟨(R u71 Z717 71),Z4128,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1522,Z2425,Z3591⟩,⟨Z951,Z1640,Z2793,Z3881⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3996,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1191,(R u7 Z1973 7),(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨(R u44 Z534 44),Z4072,(R u44 Z534 44),(R u44 Z534 44)⟩,Z1413,(R u110 Z2304 110),Z3380⟩,⟨⟨Z771,Z4146,Z771,Z771⟩,Z1545,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3642⟩,⟨Z997,Z1721,Z2823,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3946,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1057,Z1799,Z2857⟩,⟨⟨(R u65 Z399 65),Z4022,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1319 u89 89) u122 122),Z2038,(R Z3261 u125 125)⟩,⟨⟨Z616,Z4094,Z616,Z616⟩,(R (R Z1477 u89 89) u125 125),(R u110 Z2376 110),Z3501⟩,⟨(R u50 Z863 50),Z1581,(R Z2694 u114 114),Z3786⟩⟩,⟨⟨⟨Z141,Z3962,Z141,Z141⟩,(R u70 Z1102 70),(R Z1876 u5 5),Z2906⟩,⟨⟨Z459,Z4040,Z459,Z459⟩,Z1376,Z2170,Z3308⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z4114,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1508,Z2411,Z3564⟩,⟨Z916,Z1624,(R u50 Z2758 50),Z3860⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3980,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1155 71),(R u70 Z1938 70),(R u123 Z3050 123)⟩,⟨⟨Z503,Z4058,Z503,Z503⟩,Z1394,(R u44 Z2232 44),Z3333⟩,⟨⟨(R u71 Z726 71),Z4132,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1528,Z2434,Z3608⟩,⟨(R Z975 u52 52),(R u65 Z1673 65),(R Z2802 u114 114),Z3901⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4000,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1200,(R u7 Z1978 7),(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z555,Z4076,Z555,Z555⟩,Z1417,(R u110 Z2356 110),Z3386⟩,⟨⟨Z781,Z4156,Z781,Z781⟩,Z1561,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3689⟩,⟨Z1001,(R Z1745 u114 114),Z2834,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3930,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1034,Z1763,Z2839⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4010,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1212,(R u71 Z1997 71),(R u110 Z3200 110)⟩,⟨⟨Z570,Z4081,Z570,Z570⟩,Z1422,(R u110 Z2361 110),Z3427⟩,⟨⟨(R u1 Z795 1),Z4161,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1566,(R u123 Z2640 123),Z3721⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3951,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1074 6),Z1832,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z427,Z4028,Z427,Z427⟩,(R (R Z1345 u25 25) u59 59),Z2049,Z3297⟩,⟨⟨(R Z627 u69 69),Z4100,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1482,(R u110 Z2381 110),Z3512⟩,⟨Z882,Z1587,Z2729,Z3810⟩⟩,⟨⟨⟨Z188,Z3969,Z188,Z188⟩,(R u7 Z1127 7),Z1890,Z2911⟩,⟨⟨Z469,Z4046,Z469,Z469⟩,Z1382,Z2214,Z3314⟩,⟨⟨(R u7 Z688 7),Z4120,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1513,Z2416,Z3572⟩,⟨Z928,Z1633,(R u50 Z2771 50),Z3868⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3986,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1172,(R u70 Z1947 70),(R u123 Z3087 123)⟩,⟨⟨Z513,Z4063,Z513,Z513⟩,Z1406,(R u44 Z2237 44),Z3352⟩,⟨⟨Z739,Z4138,Z739,Z739⟩,Z1535,Z2470,Z3616⟩,⟨Z981,(R u50 Z1699 50),Z2807,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3936,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1041,Z1775,Z2844⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4014,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1291 u25 25) u58 58),(R u71 Z2003 71),(R u61 Z3226 61)⟩,⟨⟨(R Z578 u108 108),Z4086,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1428,(R u110 Z2366 110),Z3446⟩,⟨⟨(R u65 Z830 65),Z4166,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1571,Z2680,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3955,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1089 70),Z1841,Z2890⟩,⟨⟨Z437,Z4032,Z437,Z437⟩,Z1354,Z2061,Z3301⟩,⟨⟨(R u6 Z635 6),Z4104,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1492,Z2388,Z3524⟩,⟨Z898,(R Z1610 u64 64),(R (R Z2747 u113 113) u125 125),Z3827⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3973,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1142 71),(R Z1901 u69 69),(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z480,Z4050,Z480,Z480⟩,Z1386,(R u44 Z2225 44),Z3318⟩,⟨⟨(R u7 Z704 7),Z4124,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1518,Z2421,Z3578⟩,⟨Z947,Z1637,Z2783,Z3877⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3993,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1184,Z1958,(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨Z526,Z4067,Z526,Z526⟩,Z1410,(R u44 Z2242 44),Z3375⟩,⟨⟨Z755,Z4143,Z755,Z755⟩,Z1540,(R u50 Z2560 50),Z3629⟩,⟨Z993,(R u50 Z1710 50),Z2813,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3943,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1051 u69 69),Z1795,Z2853⟩,⟨⟨(R u1 Z373 1),Z4019,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1312,Z2019,(R u123 Z3254 123)⟩,⟨⟨Z609,Z4091,Z609,Z609⟩,Z1468,(R u110 Z2371 110),Z3489⟩,⟨(R u50 Z854 50),Z1576,Z2691,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3959,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1097 70),(R Z1849 u108 108),Z2903⟩,⟨⟨Z451,Z4037,Z451,Z451⟩,(R u123 Z1368 123),(R (R (R Z2142 u41 41) u46 46) u58 58),Z3305⟩,⟨⟨(R u70 Z664 70),Z4111,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1497,Z2404,Z3548⟩,⟨Z905,Z1619,(R (R Z2752 u113 113) u125 125),Z3854⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3977,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1150 71),(R u6 Z1921 6),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z493,Z4054,Z493,Z493⟩,Z1391,(R u44 Z2229 44),Z3325⟩,⟨⟨(R u71 Z720 71),Z4129,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1523,Z2430,Z3598⟩,⟨Z952,(R u1 Z1644 1),Z2794,Z3883⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3997,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1193,(R u7 Z1974 7),(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨(R u44 Z540 44),Z4073,(R u44 Z540 44),(R u44 Z540 44)⟩,Z1414,(R u110 Z2306 110),Z3382⟩,⟨⟨Z772,Z4153,Z772,Z772⟩,Z1546,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3645⟩,⟨Z998,Z1730,Z2830,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3947,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1063 6),Z1803,Z2858⟩,⟨⟨(R u65 Z405 65),Z4023,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1320 u89 89) u122 122),Z2042,Z3291⟩,⟨⟨Z618,Z4096,Z618,Z618⟩,(R Z1478 u125 125),(R u110 Z2377 110),Z3505⟩,⟨Z866,Z1582,(R Z2695 u114 114),Z3787⟩⟩,⟨⟨⟨Z161,Z3963,Z161,Z161⟩,(R u70 Z1103 70),Z1881,Z2907⟩,⟨⟨Z460,Z4042,Z460,Z460⟩,Z1377,(R u44 Z2179 44),Z3309⟩,⟨⟨(R u70 Z676 70),Z4115,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1509,Z2412,Z3566⟩,⟨Z919,Z1626,(R u50 Z2764 50),Z3861⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3981,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1156 71),(R u110 (R u70 Z1940 70) 110),Z3052⟩,⟨⟨Z504,Z4059,Z504,Z504⟩,Z1395,(R u44 Z2233 44),Z3335⟩,⟨⟨(R u71 Z727 71),Z4134,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1531,Z2435,Z3610⟩,⟨(R Z976 u52 52),(R u65 Z1679 65),Z2803,Z3902⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4003,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1202,(R u71 Z1988 71),(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z558,Z4077,Z558,Z558⟩,Z1418,(R u110 Z2357 110),Z3388⟩,⟨⟨Z784,Z4157,Z784,Z784⟩,Z1562,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3690⟩,⟨Z1002,Z1746,Z2835,Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3932,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1035,Z1768,Z2840⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4011,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1213,(R u71 Z1999 71),(R u110 Z3204 110)⟩,⟨⟨(R Z575 u108 108),Z4082,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1423,(R u110 Z2362 110),Z3437⟩,⟨⟨(R u1 Z798 1),Z4163,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1567,(R Z2643 u113 113),Z3722⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3952,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1076 6),Z1835,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z428,Z4029,Z428,Z428⟩,(R (R Z1346 u25 25) u59 59),Z2054,Z3298⟩,⟨⟨(R Z628 u69 69),Z4101,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1485,Z2382,Z3515⟩,⟨(R Z894 u114 114),Z1589,Z2730,Z3817⟩⟩,⟨⟨⟨Z189,Z3970,Z189,Z189⟩,(R u7 Z1129 7),Z1892,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z472,Z4047,Z472,Z472⟩,Z1383,(R u123 Z2216 123),Z3315⟩,⟨⟨(R u7 Z691 7),Z4121,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1514,Z2418,Z3574⟩,⟨Z929,Z1634,Z2777,Z3874⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3987,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1174,(R u110 (R u70 Z1949 70) 110),Z3096⟩,⟨⟨Z516,Z4064,Z516,Z516⟩,Z1407,(R u44 Z2239 44),Z3353⟩,⟨⟨Z745,Z4139,Z745,Z745⟩,Z1537,(R u110 Z2475 110),Z3619⟩,⟨Z985,(R u50 Z1701 50),Z2808,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3937,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1043,Z1777,Z2846⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4016,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1292 u25 25) u58 58),(R u71 Z2004 71),(R u61 Z3227 61)⟩,⟨⟨(R Z579 u108 108),Z4087,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1449 u25 25),(R u110 Z2367 110),Z3469⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4167,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1572,Z2681,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3956,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1091 70),(R Z1846 u108 108),Z2892⟩,⟨⟨Z440,Z4033,Z440,Z440⟩,(R u123 Z1357 123),Z2063,Z3302⟩,⟨⟨(R u6 Z644 6),Z4105,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1493,Z2390,Z3545⟩,⟨Z900,(R Z1612 u64 64),(R (R Z2748 u113 113) u125 125),Z3828⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3974,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1144 71),(R Z1902 u69 69),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z484,Z4051,Z484,Z484⟩,Z1387,(R u44 Z2226 44),Z3319⟩,⟨⟨(R u7 Z706 7),Z4126,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1519,Z2422,Z3579⟩,⟨Z949,Z1638,Z2787,Z3878⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3994,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1186,(R u7 Z1965 7),(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨Z527,Z4068,Z527,Z527⟩,Z1411,(R u44 Z2243 44),Z3376⟩,⟨⟨Z758,Z4144,Z758,Z758⟩,Z1541,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3639⟩,⟨Z994,Z1715,Z2814,Z3917⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3944,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1053 u69 69),Z1797,Z2854⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z4020,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R (R Z1317 u89 89) u122 122),Z2025,(R u123 Z3255 123)⟩,⟨⟨Z610,Z4092,Z610,Z610⟩,(R Z1475 u89 89),(R u110 Z2372 110),Z3491⟩,⟨Z856,Z1578,Z2692,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3960,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1099 70),(R Z1850 u108 108),Z2904⟩,⟨⟨Z453,Z4038,Z453,Z453⟩,(R Z1369 u89 89),(R u110 Z2161 110),Z3306⟩,⟨⟨(R u70 Z667 70),Z4112,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1500,Z2409,Z3550⟩,⟨Z907,Z1620,Z2753,Z3858⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3978,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1152 71),(R u6 Z1924 6),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z496,Z4055,Z496,Z496⟩,Z1392,(R u44 Z2230 44),Z3328⟩,⟨⟨(R u71 Z721 71),Z4130,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1525,Z2432,Z3602⟩,⟨Z956,(R (R Z1661 u41 41) u49 49),(R Z2800 u114 114),Z3884⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3998,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1194,(R u7 Z1976 7),(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z548,Z4074,Z548,Z548⟩,Z1415,(R u110 Z2311 110),Z3384⟩,⟨⟨Z775,Z4154,Z775,Z775⟩,Z1547,Z2594,Z3649⟩,⟨Z999,(R Z1742 u114 114),Z2832,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3948,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1069 6),(R u44 Z1810 44),Z2859⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4024,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1321 u122 122),Z2043,Z3292⟩,⟨⟨Z619,Z4097,Z619,Z619⟩,(R (R Z1479 u89 89) u125 125),(R u110 Z2378 110),Z3508⟩,⟨Z872,Z1583,(R Z2697 u114 114),Z3789⟩⟩,⟨⟨⟨Z163,Z3964,Z163,Z163⟩,Z1105,Z1884,Z2908⟩,⟨⟨Z463,Z4043,Z463,Z463⟩,Z1378,Z2188,Z3310⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z4117,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1510,Z2413,Z3568⟩,⟨Z921,Z1627,(R u50 Z2765 50),Z3862⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3983,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1158,(R u70 Z1941 70),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z506,Z4060,Z506,Z506⟩,Z1402,(R u44 Z2234 44),Z3339⟩,⟨⟨(R u71 Z729 71),Z4135,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1532,(R u44 Z2440 44),Z3613⟩,⟨(R Z977 u52 52),(R (R Z1687 u105 105) u113 113),(R Z2804 u114 114),Z3904⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4005,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1204,(R u71 Z1991 71),Z3158⟩,⟨⟨Z564,Z4078,Z564,Z564⟩,Z1419,(R u110 Z2358 110),Z3390⟩,⟨⟨Z786,Z4158,Z786,Z786⟩,Z1563,(R (R Z2619 u52 52) u59 59),Z3691⟩,⟨Z1003,Z1754,Z2836,Z3927⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
