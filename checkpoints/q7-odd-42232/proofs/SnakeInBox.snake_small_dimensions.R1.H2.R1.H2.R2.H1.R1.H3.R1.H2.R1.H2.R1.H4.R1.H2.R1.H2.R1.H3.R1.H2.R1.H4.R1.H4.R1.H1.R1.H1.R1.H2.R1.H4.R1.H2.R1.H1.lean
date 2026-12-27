import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2466517 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1720444884026638398) (lf 286725) (lf 286725)) (node (lf 3557105701) (lf 16912621692) (lf 3557105701) (lf 3557105701)) (lf 1144019871287591070) (lf 53332555816989)) (node (node (lf 1433735) (lf 3522845) (lf 1433735) (lf 1433735)) (node (lf 7315267629) (lf 138551351017536) (lf 7315267629) (lf 7315267629)) (lf 127007486173379) (lf 53332690018337)) (node (node (lf 31338296188951) (lf 3424597) (lf 31338296188951) (lf 31338296188951)) (lf 29140480991253) (lf 5436465227) (lf 8121098281)) (node (node (lf 14832607389) (lf 12080021509) (lf 14832607389) (lf 14832607389)) (lf 11584834533905444192282) (lf 120960574849172) (lf 140203907735783))) (node (node (node (lf 873787397950718084) (lf 9482770506747171700960) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127004935774371) (lf 138548666662936) (lf 127004935774371) (lf 127004935774371)) (lf 141300197744801) (lf 139103322218715)) (node (node (lf 5570207763) (lf 3244331) (lf 5570207763) (lf 5570207763)) (node (lf 3288719403) (lf 131955623329876) (lf 3288719403) (lf 3288719403)) (lf 972891882211819716) (lf 123709622460577)) (node (node (lf 101715094446217) (lf 3375461) (lf 101715094446217) (lf 101715094446217)) (lf 1396149973103820838) (lf 8781650092566125297862) (lf 130307900137643)) (node (node (lf 14966595743) (lf 16643981317) (lf 14966595743) (lf 14966595743)) (lf 68723570860061) (lf 66526426767385) (lf 141303419347121))) (node (node (node (lf 1630343) (lf 3547567) (lf 1630343) (lf 1630343)) (node (lf 6789194545579406164104) (lf 102266661453876) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5033730115) (lf 9298167940976811344028)) (node (node (lf 46732801187861) (lf 3424567) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452267) (lf 136354072559706) (lf 16040452267) (lf 16040452267)) (lf 129206375243971) (lf 811077)) (node (node (lf 102815008792731) (lf 3391859) (lf 102815008792731) (lf 102815008792731)) (lf 35737953542185) (lf 132506252353737) (lf 7584194637)) (node (node (lf 106113677910173) (lf 16107044871) (lf 106113677910173) (lf 106113677910173)) (lf 139100906021037) (lf 119311307448473) (lf 2089191))) (node (node (node (lf 1679505) (lf 3326223) (lf 1679505) (lf 1679505)) (node (lf 129204361732267) (lf 123157785346106) (lf 129204361732267) (lf 129204361732267)) (lf 112713432342723) (lf 123710025195679)) (node (node (lf 1237015) (lf 3211591) (lf 1237015) (lf 1237015)) (node (lf 132503030833321) (lf 138554169589866) (lf 132503030833321) (lf 132503030833321)) (lf 6241755205) (lf 15503777959)) (node (node (lf 6241361947) (lf 3391869) (lf 6241361947) (lf 6241361947)) (lf 106115288604825) (lf 51133264076821) (lf 1135039063399170220)) (node (node (lf 2885984291) (lf 14227767313) (lf 2885984291) (lf 2885984291)) (lf 69823350956091) (lf 12765570287955625001034) (lf 1711436585126035516)))) (node (node (node (node (lf 286739) (lf 141304359002337) (lf 286739) (lf 286739)) (node (lf 99517145063587) (lf 98966247473176) (lf 99517145063587) (lf 99517145063587)) (lf 35738222010401) (lf 68725718605901)) (node (node (lf 927837191354318982) (lf 3277089) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879686315) (lf 123158724870216) (lf 11879686315) (lf 11879686315)) (lf 8486466154191170060422) (lf 12986944728738600452128)) (node (node (lf 48930482233365) (lf 3359067) (lf 48930482233365) (lf 48930482233365)) (lf 11363464596172608782356) (lf 6375989323) (lf 61030211084363)) (node (node (lf 2214846487) (lf 13422362629) (lf 2214846487) (lf 2214846487)) (lf 855787295844155546) (lf 14430036119) (lf 131407411994799))) (node (node (node (lf 565253) (lf 3162371) (lf 565253) (lf 565253)) (node (lf 1035923583015338118) (lf 105564391079976) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 106115557105825) (lf 121510733455517)) (node (node (lf 5570256915) (lf 3211569) (lf 5570256915) (lf 5570256915)) (node (lf 3154468903) (lf 14631485530) (lf 3154468903) (lf 3154468903)) (lf 972891882211819656) (lf 9445746397716005126304)) (node (node (lf 6789122479188201341064) (lf 3424615) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1396149972701069334) (lf 53331750395977) (lf 1071986469458493610)) (node (node (lf 12819095703) (lf 17046741118) (lf 12819095703) (lf 12819095703)) (lf 68723839311917) (lf 119311441764553) (lf 1153054011731837104))) (node (node (node (lf 110512261243017) (lf 3227913) (lf 110512261243017) (lf 110512261243017)) (node (lf 828759099802173576) (lf 14362771508) (lf 828759099802173576) (lf 828759099802173576)) (lf 97322144410151951708749891) (lf 1826911)) (node (node (lf 117108257235091) (lf 3391803) (lf 117108257235091) (lf 117108257235091)) (node (lf 8781505959783715651750) (lf 128657893703776) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129207314800843) (lf 6644342821)) (node (node (lf 120409073885339) (lf 3539315) (lf 120409073885339) (lf 120409073885339)) (lf 66524279119913) (lf 6107603027) (lf 8389500973)) (node (node (lf 123708011454623) (lf 16912449543) (lf 123708011454623) (lf 123708011454623)) (lf 139101174472885) (lf 136904298930329) (lf 2039929))) (node (node (node (lf 918828892453732484) (lf 3277077) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102816082649251) (lf 136351925076026) (lf 102816082649251) (lf 102816082649251)) (lf 918844288368394372) (lf 122610245099727)) (node (node (lf 87421443301523) (lf 3244363) (lf 87421443301523) (lf 87421443301523)) (node (lf 8855234388183685070992) (lf 139654083887216) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14027432139) (lf 843849)) (node (node (lf 6241361941) (lf 3506557) (lf 6241361941) (lf 6241361941)) (lf 864792845361676440) (lf 12544200349672429731860) (lf 69826572574799)) (node (node (lf 6644129827) (lf 14630469649) (lf 6644129827) (lf 6644129827)) (lf 69823350956063) (lf 122610379350219) (lf 140754468831452)))) (node (node (node (node (lf 1335429) (lf 141304224751809) (lf 1335429) (lf 1335429)) (node (lf 810742502000967812) (lf 116558433779736) (lf 810742502000967812) (lf 810742502000967812)) (lf 11806208975238779502624) (lf 53332555767837)) (node (node (lf 663569) (lf 3522851) (lf 663569) (lf 663569)) (node (lf 11879686309) (lf 136352864600136) (lf 11879686309) (lf 11879686309)) (lf 114912455614661) (lf 141302345490653)) (node (node (lf 84628054252200188107194376) (lf 3277149) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 103916265447573) (lf 14966989007) (lf 61030076801099)) (node (node (lf 4228112411) (lf 1753221) (lf 4228112411) (lf 4228112411)) (lf 35738222026805) (lf 66526963769429) (lf 9372022478413690945710))) (node (node (node (lf 1613957) (lf 3227907) (lf 1613957) (lf 1613957)) (node (lf 89462576903014139050622984) (lf 119858042454056) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 141300197630113) (lf 139103322218709)) (node (node (lf 84672462880915) (lf 3375413) (lf 84672462880915) (lf 84672462880915)) (node (lf 7449468967) (lf 16107880560) (lf 7449468967) (lf 7449468967)) (lf 58829979623499) (lf 876643)) (node (node (lf 7969822190145161560200) (lf 3457387) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3825639449) (lf 114912858317001) (lf 7584194667)) (node (node (lf 1318945) (lf 13422878792) (lf 1318945) (lf 1318945)) (lf 95507501207548606221221916) (lf 136904298930391) (lf 1153054011597390000))) (node (node (node (lf 237585) (lf 3260685) (lf 237585) (lf 237585)) (node (lf 58827831877675) (lf 128654940913716) (lf 58827831877675) (lf 58827831877675)) (lf 111063963566275) (lf 69825498701903)) (node (node (lf 99516339658901) (lf 3350935) (lf 99516339658901) (lf 99516339658901)) (node (lf 91882494582086001678942224) (lf 139653010145376) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1053962173398221003) (lf 7315431461)) (node (node (lf 120409073868947) (lf 3424633) (lf 120409073868947) (lf 120409073868947)) (lf 66524816023577) (lf 6107586579) (lf 139104127639757)) (node (node (lf 123708011454617) (lf 10201735192) (lf 123708011454617) (lf 123708011454617)) (lf 139100905971869) (lf 9150593986187843141784) (lf 16711884985))) (node (node (node (lf 253959) (lf 3227927) (lf 253959) (lf 253959)) (node (lf 1053937981860438178) (lf 116561118134336) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 43435608825923) (lf 8265145767599913156766)) (node (node (lf 711652314142883974) (lf 3178833) (lf 711652314142883974) (lf 711652314142883974)) (lf 3557187603) (lf 14027432133) (lf 6912811049)) (node (node (lf 10537361557) (lf 3408255) (lf 10537361557) (lf 10537361557)) (lf 1531963) (lf 121510599237829) (lf 69826438324271)) (node (node (lf 11476983971) (lf 15435874321) (lf 11476983971) (lf 11476983971)) (lf 8523341871) (lf 999920078253801626) (lf 1153060608667254972)))) (node (node (node (node (lf 1597575) (lf 141303956250849) (lf 1597575) (lf 1597575)) (node (lf 6912532515) (lf 126454038577176) (lf 6912532515) (lf 6912532515)) (lf 106115691421857) (lf 68725718556701)) (node (node (lf 1712273) (lf 3227943) (lf 1712273) (lf 1712273)) (node (lf 15906218149) (lf 119860995244116) (lf 15906218149) (lf 15906218149)) (lf 119310502125705) (lf 123710025113761)) (node (node (lf 119307280507029) (lf 3408225) (lf 119307280507029) (lf 119307280507029)) (lf 103366442524820) (lf 16040714443) (lf 13355929156955920744490)) (node (node (lf 86441664369572614550798358) (lf 15435874309) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 33539064504365) (lf 66526426865689) (lf 132507192107185))) (node (node (node (lf 581639) (lf 3416479) (lf 581639) (lf 581639)) (node (lf 101716168335497) (lf 131952670539816) (lf 101716168335497) (lf 101716168335497)) (lf 9445602264933595480224) (lf 139103053717709)) (node (node (lf 46732801122323) (lf 3506485) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819243183) (lf 123159932829786) (lf 12819243183) (lf 12819243183)) (lf 12175328513094859710530) (lf 6913024067)) (node (node (lf 50031738740763) (lf 3309935) (lf 50031738740763) (lf 50031738740763)) (lf 8120705081) (lf 132506252353743) (lf 7315742765)) (node (node (lf 53330676293661) (lf 14630469639) (lf 53330676293661) (lf 53330676293661)) (lf 139101174472891) (lf 123709622493385) (lf 203416228479026))) (node (node (node (lf 630813) (lf 3211535) (lf 630813) (lf 630813)) (node (lf 10994520702001000833058) (lf 105565599039546) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5704818755) (lf 12913153249393756454942)) (node (node (lf 6641530511650192507012) (lf 3522881) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751783081) (lf 138553901154406) (lf 106114751783081) (lf 106114751783081)) (lf 5167996997) (lf 13208364209366475784230)) (node (node (lf 1286173) (lf 3539321) (lf 1286173) (lf 1286173)) (lf 136902151184565) (lf 48933972369429) (lf 1135039063399416012)) (node (node (lf 8265006124671624741008) (lf 12483436602) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 9298023808193998979228) (lf 51133398278171) (lf 208915598770236))) (node (node (node (lf 9961593105864873607174) (lf 3162395) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4094009387) (lf 126456722931776) (lf 4094009387) (lf 4094009387)) (lf 127007083520195) (lf 9371950412022486253726)) (node (node (lf 1253401) (lf 3227987) (lf 1253401) (lf 1253401)) (lf 3959840803) (lf 15906480325) (lf 991305)) (node (node (lf 12684894365) (lf 3539327) (lf 12684894365) (lf 12684894365)) (lf 11584834534455804051498) (lf 120960776315076) (lf 132507192090855)) (node (node (lf 2751766563) (lf 16107315312) (lf 2751766563) (lf 2751766563)) (lf 140200686117051) (lf 1810525) (lf 210015244632126))))) (node (node (node (node (node (lf 155655) (lf 17249067231) (lf 155655) (lf 155655)) (node (lf 3557138469) (lf 17046683665) (lf 3557138469) (lf 3557138469)) (lf 1144019321196232862) (lf 51133398294605)) (node (node (lf 1433759) (lf 3522847) (lf 1433759) (lf 1433759)) (node (lf 4094009381) (lf 139650862661696) (lf 4094009381) (lf 4094009381)) (lf 127008023044291) (lf 53332555800609)) (node (node (lf 48930482233367) (lf 3490133) (lf 48930482233367) (lf 48930482233367)) (lf 33538930286613) (lf 6376005711) (lf 7583899689)) (node (node (lf 8117414157133615939732) (lf 12482723845) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399583387) (lf 122610110881991) (lf 132507192058063))) (node (node (node (lf 73733) (lf 9482770506747171569856) (lf 73733) (lf 73733)) (node (lf 127005338443943) (lf 139648178307096) (lf 127005338443943) (lf 127005338443943)) (lf 106115557171377) (lf 123709890977949)) (node (node (lf 1812127763) (lf 3260715) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 136353669906516) (lf 3288719399) (lf 3288719399)) (lf 7969930299079227113608) (lf 9445746397716005191888)) (node (node (lf 119307280490633) (lf 3391845) (lf 119307280490633) (lf 119307280490633)) (lf 1396149973103820822) (lf 1712209) (lf 131407411765419)) (node (node (lf 10671579287) (lf 16644087928) (lf 10671579287) (lf 10671579287)) (lf 35738221977645) (lf 12691792317210304249880) (lf 132507057660081))) (node (node (node (lf 40134926082057) (lf 3383707) (lf 40134926082057) (lf 40134926082057)) (node (lf 828759099802173604) (lf 105565196386356) (lf 828759099802173604) (lf 828759099802173604)) (lf 5033746499) (lf 9298167940976811278492)) (node (node (lf 83417800140907063963435012) (lf 3522871) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819226791) (lf 138553095848026) (lf 12819226791) (lf 12819226791)) (lf 129207314784459) (lf 811045)) (node (node (lf 120407194837147) (lf 3424627) (lf 120407194837147) (lf 120407194837147)) (lf 35737953542169) (lf 8265082710607389065360) (lf 68727060930637)) (node (node (lf 123705863954589) (lf 16107233392) (lf 123705863954589) (lf 123705863954589)) (lf 139100906021021) (lf 136903762026649) (lf 2089175))) (node (node (node (lf 1417373) (lf 3178773) (lf 1417373) (lf 1417373)) (node (lf 102815948431523) (lf 126456320278586) (lf 102815948431523) (lf 102815948431523)) (lf 117111478853827) (lf 123710025162959)) (node (node (lf 1677910035) (lf 3342663) (lf 1677910035) (lf 1677910035)) (node (lf 132504104607917) (lf 139653681234026) (lf 132504104607917) (lf 132504104607917)) (lf 7315497029) (lf 130857387475110)) (node (node (lf 4093911069) (lf 3416479) (lf 4093911069) (lf 4093911069)) (lf 136902151184553) (lf 48933972254741) (lf 1957999)) (node (node (lf 2886000675) (lf 14228267092) (lf 2886000675) (lf 2886000675)) (lf 4362592303) (lf 12765570287955625000986) (lf 141304224653533)))) (node (node (node (node (lf 548899) (lf 141304358904001) (lf 548899) (lf 548899)) (node (lf 99517413499043) (lf 102264782405656) (lf 99517413499043) (lf 99517413499043)) (lf 96716463925156082222497824) (lf 68725718605853)) (node (node (lf 139273) (lf 3391779) (lf 139273) (lf 139273)) (node (lf 11611234469) (lf 126457259802696) (lf 11611234469) (lf 11611234469)) (lf 8486466157489704943750) (lf 12986944728738332016672)) (node (node (lf 48932092846101) (lf 3391835) (lf 48932092846101) (lf 48932092846101)) (lf 11363446580124630417428) (lf 7449731147) (lf 61030211084331)) (node (node (lf 4228128799) (lf 13422862408) (lf 4228128799) (lf 4228128799)) (lf 103366643761306) (lf 999917878962077846) (lf 9372026984762366017742))) (node (node (node (lf 1122437) (lf 3187075) (lf 1122437) (lf 1122437)) (node (lf 1384489) (lf 109962437656616) (lf 1384489) (lf 1384489)) (lf 141300197728433) (lf 139103053766861)) (node (node (lf 10134659219) (lf 3244337) (lf 10134659219) (lf 10134659219)) (node (lf 4228243499) (lf 15034138720) (lf 4228243499) (lf 4228243499)) (lf 972891882211803272) (lf 9445746397715736690848)) (node (node (lf 7969714099905612644488) (lf 3359083) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1515577) (lf 62128917192781) (lf 129758144315562)) (node (node (lf 14966579351) (lf 139271) (lf 14966579351) (lf 14966579351)) (lf 68723839311901) (lf 136903762043093) (lf 1085498367919390896))) (node (node (node (lf 6198790635083801870468) (lf 3178765) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 828759099802157192) (lf 119858847760436) (lf 828759099802157192) (lf 828759099802157192)) (lf 13356277955) (lf 53332690034767)) (node (node (lf 99516339626131) (lf 3440955) (lf 99516339626131) (lf 99516339626131)) (node (lf 1450033) (lf 131956428636256) (lf 1450033) (lf 1450033)) (lf 129207314768067) (lf 892997)) (node (node (lf 102815008776339) (lf 3252619) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119897) (lf 5704933443) (lf 139104396091627)) (node (node (lf 106113677893785) (lf 17046683655) (lf 106113677893785) (lf 106113677893785)) (lf 139101174472877) (lf 136903761928345) (lf 206716306915384))) (node (node (node (lf 253969) (lf 3293461) (lf 253969) (lf 253969)) (node (lf 129205167055019) (lf 138550948364346) (lf 129205167055019) (lf 129205167055019)) (lf 954875284410613892) (lf 140202699612375)) (node (node (lf 118207768879251) (lf 3260747) (lf 118207768879251) (lf 118207768879251)) (node (lf 434227) (lf 138555109113976) (lf 434227) (lf 434227)) (lf 13758980293) (lf 843817)) (node (node (lf 6241624093) (lf 3539325) (lf 6241624093) (lf 6241624093)) (lf 1116998273120764072) (lf 12544182333624451366932) (lf 69826572574767)) (node (node (lf 87650737709102135901454371) (lf 14630920282) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 8523341883) (lf 122610379350171) (lf 140754468831420)))) (node (node (node (node (lf 1597573) (lf 141304224686305) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 14362542104) (lf 1368103) (lf 1368103)) (lf 11806208975238511067168) (lf 68725987057741)) (node (node (lf 1187977) (lf 3178789) (lf 1187977) (lf 1187977)) (node (lf 12685025453) (lf 138551887888456) (lf 12685025453) (lf 12685025453)) (lf 119310502125765) (lf 123710025179345)) (node (node (lf 88520954929301) (lf 3318163) (lf 88520954929301) (lf 88520954929301)) (lf 101716973625493) (lf 16040730831) (lf 61030076801067)) (node (node (lf 6375596059) (lf 14630469637) (lf 6375596059) (lf 6375596059)) (lf 35738222026797) (lf 53332287332377) (lf 1974385))) (node (node (node (lf 73735) (lf 3260675) (lf 73735) (lf 73735)) (node (lf 97318121824421) (lf 123156577386536) (lf 97318121824421) (lf 97318121824421)) (lf 7121298999747529801888) (lf 123709890928797)) (node (node (lf 1220629) (lf 3391797) (lf 1220629) (lf 1220629)) (node (lf 7449600047) (lf 16644751480) (lf 7449600047) (lf 7449600047)) (lf 58829979639883) (lf 811075)) (node (node (lf 1269787) (lf 3539307) (lf 1269787) (lf 1269787)) (lf 8120639541) (lf 132505178595533) (lf 68727060930667)) (node (node (lf 53328528793625) (lf 14227767303) (lf 53328528793625) (lf 53328528793625)) (lf 106115557187765) (lf 123709622509721) (lf 811091))) (node (node (node (lf 368657) (lf 3293453) (lf 368657) (lf 368657)) (node (lf 58827026554915) (lf 131953475846196) (lf 58827026554915) (lf 58827026554915)) (lf 1613893) (lf 69825498701855)) (node (node (lf 117108525703317) (lf 3375425) (lf 117108525703317) (lf 117108525703317)) (node (lf 91882494649641645491191824) (lf 128658296356966) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1053962173398212802) (lf 1603340847549022244)) (node (node (lf 837756402579759250) (lf 3449251) (lf 837756402579759250) (lf 837756402579759250)) (lf 94300641436780481642561560) (lf 12470404363979179180050) (lf 139104127639725)) (node (node (lf 7084274890716363292816) (lf 11274616849) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 7084401006900703232156) (lf 1794139) (lf 140754200232120))) (node (node (node (lf 385055) (lf 3277079) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 14362869824) (lf 1417261) (lf 1417261)) (lf 12027628456416746422278) (lf 9371954918371161194654)) (node (node (lf 963853893275631750) (lf 3211601) (lf 963853893275631750) (lf 963853893275631750)) (lf 483379) (lf 14832771277) (lf 991345)) (node (node (lf 12684861595) (lf 3441023) (lf 12684861595) (lf 12684861595)) (lf 33539064422427) (lf 121510599237781) (lf 69826438291535)) (node (node (lf 93469629776035) (lf 15436226662) (lf 93469629776035) (lf 93469629776035)) (lf 8523341855) (lf 122060556427418) (lf 2089087)))) (node (node (node (node (lf 1335443) (lf 141303956250817) (lf 1335443) (lf 1335443)) (node (lf 6912598055) (lf 128653061865496) (lf 6912598055) (lf 6912598055)) (lf 106115691389105) (lf 105180088500219139439820828)) (node (node (lf 1543675923) (lf 3457321) (lf 1543675923) (lf 1543675923)) (node (lf 15906349229) (lf 123159530176596) (lf 15906349229) (lf 15906349229)) (lf 119311039013061) (lf 141302345490593)) (node (node (lf 119307817394327) (lf 3440993) (lf 119307817394327) (lf 119307817394327)) (lf 101167217803412) (lf 14966972615) (lf 13355938164155175485482)) (node (node (lf 10805829787) (lf 15436128358) (lf 10805829787) (lf 10805829787)) (lf 33539064504349) (lf 66526963769417) (lf 141303419363537))) (node (node (node (lf 1122439) (lf 3449251) (lf 1122439) (lf 1122439)) (node (lf 101716705222821) (lf 136350717116456) (lf 101716705222821) (lf 101716705222821)) (lf 9445602264933327044768) (lf 139103053717661)) (node (node (lf 29139004497941) (lf 3522869) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040468655) (lf 126458467762266) (lf 16040468655) (lf 16040468655)) (lf 120410416455883) (lf 7181459523)) (node (node (lf 50031738707987) (lf 3342703) (lf 50031738707987) (lf 50031738707987)) (lf 3825541145) (lf 123709085556937) (lf 68726792478797)) (node (node (lf 53330676293657) (lf 15033171975) (lf 53330676293657) (lf 53330676293657)) (lf 103916399665325) (lf 136904298930389) (lf 2089209))) (node (node (node (lf 9887797121271134814212) (lf 3244303) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994736874783114616866) (lf 109963645616186) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5704851525) (lf 123710025195735)) (node (node (lf 7822122132367603810436) (lf 3547567) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132503030849705) (lf 139653412798566) (lf 132503030849705) (lf 132503030849705)) (lf 7315497035) (lf 16040911047)) (node (node (lf 2214830107) (lf 3187075) (lf 2214830107) (lf 2214830107)) (lf 101716973658265) (lf 51132995625029) (lf 1135039063399415980)) (node (node (lf 8265006124671490523280) (lf 12885426193) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1564735) (lf 51133398212635) (lf 208915598639164))) (node (node (node (lf 1302673) (lf 3195163) (lf 1302673) (lf 1302673)) (node (lf 7315234859) (lf 128655746220096) (lf 7315234859) (lf 7315234859)) (lf 118211393167559) (lf 1843297)) (node (node (lf 18143619768341) (lf 3277139) (lf 18143619768341) (lf 18143619768341)) (lf 3959840787) (lf 15906611405) (lf 991273)) (node (node (lf 14832378013) (lf 139269) (lf 14832378013) (lf 14832378013)) (lf 11584834534455804051482) (lf 990910679573102740) (lf 140203907735787)) (node (node (lf 3557072931) (lf 16643981329) (lf 3557072931) (lf 3557072931)) (lf 140200686117023) (lf 53332555817045) (lf 210015244501054))))) (node (node (node (node (node (lf 286727) (lf 141304359002361) (lf 286727) (lf 286727)) (node (lf 88253503491431971867082756) (lf 17046839422) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1581121) (lf 68725718605909)) (node (node (lf 1695903) (lf 3178785) (lf 1695903) (lf 1695903)) (node (lf 7315234853) (lf 116561655005256) (lf 7315234853) (lf 7315234853)) (lf 7896134315035445444742) (lf 12986944728738600517712)) (node (node (lf 48932092846103) (lf 3178841) (lf 48932092846103) (lf 48932092846103)) (lf 31339638464533) (lf 7449747535) (lf 8120770601)) (node (node (lf 1302559) (lf 12885426181) (lf 1302559) (lf 1302559)) (lf 104466222637226) (lf 14564384919) (lf 132507192058031))) (node (node (node (lf 172037) (lf 9482770506746634698944) (lf 172037) (lf 172037)) (node (lf 127005338427555) (lf 98967321215016) (lf 127005338427555) (lf 127005338427555)) (lf 106115557171361) (lf 121510733455565)) (node (node (lf 5570224147) (lf 3309867) (lf 5570224147) (lf 5570224147)) (node (lf 4228259887) (lf 138552693194836) (lf 4228259887) (lf 4228259887)) (lf 936859236700815496) (lf 8302034753247350751392)) (node (node (lf 119309428007061) (lf 3424613) (lf 119309428007061) (lf 119309428007061)) (lf 1396146674166186006) (lf 53331750412361) (lf 130857723322570)) (node (node (lf 12819095707) (lf 16912449541) (lf 12819095707) (lf 12819095707)) (lf 35738221977629) (lf 12691900403601361141784) (lf 141303419117745))) (node (node (node (lf 79791760533807327459983364) (lf 3178761) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 792726454291169416) (lf 109963242962996) (lf 792726454291169416) (lf 792726454291169416)) (lf 5570650179) (lf 9298154428528259072156)) (node (node (lf 83418980732527781374738436) (lf 3211577) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040452263) (lf 139652607492186) (lf 16040452263) (lf 16040452263)) (lf 120410416439491) (lf 7315677253)) (node (node (lf 102814874558611) (lf 3473779) (lf 102814874558611) (lf 102814874558611)) (lf 66524816023605) (lf 8855378520966094717072) (lf 68727060930605)) (node (node (lf 106113677910169) (lf 16643981319) (lf 106113677910169) (lf 106113677910169)) (lf 106115557138605) (lf 136904298930377) (lf 1892567))) (node (node (node (lf 1679517) (lf 3195157) (lf 1679517) (lf 1679517)) (node (lf 129204227498147) (lf 128655343566906) (lf 129204227498147) (lf 129204227498147)) (lf 117111747289283) (lf 140202833862871)) (node (node (lf 2080579607) (lf 3162443) (lf 2080579607) (lf 2080579607)) (node (lf 132504104607913) (lf 136355548954736) (lf 132504104607913) (lf 132504104607913)) (lf 7315628109) (lf 925799)) (node (node (lf 6241394717) (lf 3441021) (lf 6241394717) (lf 6241394717)) (lf 136902151184537) (lf 51132995510293) (lf 69826572574827)) (node (node (lf 3422871587) (lf 1753105) (lf 3422871587) (lf 3422871587)) (lf 8523358271) (lf 12765570287955624935450) (lf 141304224522429)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304224751857) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413531813) (lf 105563317338136) (lf 99517413531813) (lf 99517413531813)) (lf 11806208975238779568176) (lf 53332555767885)) (node (node (lf 270353) (lf 3424547) (lf 270353) (lf 270353)) (node (lf 12684992683) (lf 128656283091016) (lf 12684992683) (lf 12684992683)) (lf 1646665) (lf 12986944727638820388896)) (node (node (lf 84628054252196339615170568) (lf 3440987) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 11363464594523139899412) (lf 7449862223) (lf 59930565173291)) (node (node (lf 6375612447) (lf 14227767301) (lf 6375612447) (lf 6375612447)) (lf 104466155389082) (lf 1777753) (lf 9372026984762366017710))) (node (node (node (lf 1220741) (lf 3195139) (lf 1220741) (lf 1220741)) (node (lf 26940786663461) (lf 116559507521576) (lf 26940786663461) (lf 26940786663461)) (lf 141300197728417) (lf 139103053766813)) (node (node (lf 10403094675) (lf 3260721) (lf 10403094675) (lf 10403094675)) (node (lf 7449468971) (lf 15436791910) (lf 7449468971) (lf 7449468971)) (lf 1663051) (lf 9445746396616225063072)) (node (node (lf 7969822186296669536392) (lf 3391851) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4362543157) (lf 62128917192777) (lf 130857655943338)) (node (node (lf 14966841503) (lf 11274616839) (lf 14966841503) (lf 14966841503)) (lf 68723570810925) (lf 119311441764505) (lf 9445818464107209818288))) (node (node (node (lf 7379382255801213173892) (lf 3195149) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1400875) (lf 123157382692916) (lf 1400875) (lf 1400875)) (lf 13624713411) (lf 69825498701915)) (node (node (lf 117108525670547) (lf 3522875) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737416622121) (lf 136354475212896) (lf 35737416622121) (lf 35737416622121)) (lf 981897982156300482) (lf 892965)) (node (node (lf 120407194820755) (lf 3375481) (lf 120407194820755) (lf 120407194820755)) (lf 35737953443865) (lf 5704933395) (lf 132507057873101)) (node (node (lf 123705863938201) (lf 17046757502) (lf 123705863938201) (lf 123705863938201)) (lf 139101174472861) (lf 8265118743802991411352) (lf 17249018073))) (node (node (node (lf 385041) (lf 3162391) (lf 385041) (lf 385041)) (node (lf 129205167022243) (lf 139650460008506) (lf 129205167022243) (lf 129205167022243)) (lf 954875284611965060) (lf 122610245099679)) (node (node (lf 118208171548823) (lf 3342667) (lf 118208171548823) (lf 118208171548823)) (node (lf 3959857203) (lf 139654620758136) (lf 3959857203) (lf 3959857203)) (lf 14832738507) (lf 7584145449)) (node (node (lf 85837127663781805736280084) (lf 3359103) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1116998273120764056) (lf 12544200348022960848916) (lf 69826438324327)) (node (node (lf 11208532131) (lf 15033171985) (lf 11208532131) (lf 11208532131)) (lf 69823216705583) (lf 121510733373595) (lf 140754468700348)))) (node (node (node (node (lf 1204359) (lf 141304224686273) (lf 1204359) (lf 1204359)) (node (lf 2751782947) (lf 119856968712216) (lf 2751782947) (lf 2751782947)) (lf 11806208974138999439392) (lf 68725987057693)) (node (node (lf 1319057) (lf 3227941) (lf 1319057) (lf 1319057)) (node (lf 15906250925) (lf 139651399532616) (lf 15906250925) (lf 15906250925)) (lf 110514274869385) (lf 141302345490649)) (node (node (lf 84122774184073) (lf 3342687) (lf 84122774184073) (lf 84122774184073)) (lf 103915996881045) (lf 13893198023) (lf 13355938164705535475786)) (node (node (lf 6375596055) (lf 15033171973) (lf 6375596055) (lf 6375596055)) (lf 35738222026781) (lf 66526426865737) (lf 141303419363565))) (node (node (node (lf 188423) (lf 3326211) (lf 188423) (lf 188423)) (node (lf 101716168335525) (lf 126455112319016) (lf 101716168335525) (lf 101716168335525)) (lf 9445602264933595545776) (lf 139103322218701)) (node (node (lf 29138736029715) (lf 3424565) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702699) (lf 16913186940) (lf 11879702699) (lf 11879702699)) (lf 58829979607107) (lf 811043)) (node (node (lf 50029859676187) (lf 3211631) (lf 50029859676187) (lf 50029859676187)) (lf 4362543145) (lf 123709085573321) (lf 8389501035)) (node (node (lf 53330676293663) (lf 1753095) (lf 53330676293663) (lf 53330676293663)) (lf 106115557187757) (lf 136903762043081) (lf 811059))) (node (node (node (lf 630801) (lf 3326221) (lf 630801) (lf 630801)) (node (lf 58827831894059) (lf 136351522422836) (lf 58827831894059) (lf 58827831894059)) (lf 4899512387) (lf 69825364451407)) (node (node (lf 117110136316053) (lf 3408193) (lf 117110136316053) (lf 117110136316053)) (node (lf 106114751783085) (lf 131956831289446) (lf 106114751783085) (lf 106114751783085)) (lf 1679437) (lf 1892455)) (node (node (lf 981871590655615122) (lf 3473785) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288703145) (lf 1744981) (lf 139104396091597)) (node (node (lf 8264866511433774596240) (lf 11275477032) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9298023808194401632412) (lf 52233044189211) (lf 2072701))) (node (node (node (lf 647199) (lf 3424537) (lf 647199) (lf 647199)) (node (lf 3288703019) (lf 119859653066816) (lf 3288703019) (lf 3288703019)) (lf 113812943986883) (lf 9371954918371161129118)) (node (node (lf 963857191877664902) (lf 3244369) (lf 963857191877664902) (lf 963857191877664902)) (lf 417827) (lf 15906513101) (lf 925769)) (node (node (lf 14832345243) (lf 3473791) (lf 14832345243) (lf 14832345243)) (lf 32439015923739) (lf 119311307415701) (lf 69826438291503)) (node (node (lf 1351717) (lf 15704662122) (lf 1351717) (lf 1351717)) (lf 106115691405487) (lf 120960977551514) (lf 69826438225983)))) (node (node (node (node (lf 1597587) (lf 141303956119745) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 131951596797976) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691389089) (lf 123709890978005)) (node (node (lf 1812111379) (lf 3162411) (lf 1812111379) (lf 1812111379)) (node (lf 8707709976289488486564) (lf 126458065109076) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 114912455598217) (lf 123709890961617)) (node (node (lf 101715094462601) (lf 3490145) (lf 101715094462601) (lf 101715094462601)) (lf 103366241058964) (lf 16040714439) (lf 131407546245323)) (node (node (lf 10805829783) (lf 16107044869) (lf 10805829783) (lf 10805829783)) (lf 68723570860085) (lf 53332287234073) (lf 141303419363505))) (node (node (node (lf 1237127) (lf 3482023) (lf 1237127) (lf 1237127)) (node (lf 97318121808009) (lf 138549740404776) (lf 97318121808009) (lf 97318121808009)) (lf 9445602263833815416992) (lf 9298167940976811344076)) (node (node (lf 46731190542357) (lf 3359031) (lf 46731190542357) (lf 46731190542357)) (node (lf 11745452199) (lf 128657491050586) (lf 11745452199) (lf 11745452199)) (lf 129206509478091) (lf 7181459491)) (node (node (lf 10404224882845128286226) (lf 3482023) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8120639529) (lf 132505178579145) (lf 68726792478765)) (node (node (lf 87045020344130017658339344) (lf 15435874311) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 103916399665309) (lf 123709622493337) (lf 2040039))) (node (node (node (lf 1286289) (lf 3260687) (lf 1286289) (lf 1286289)) (node (lf 10994736881380318609451) (lf 116560715481146) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 5704884293) (lf 123710025195727)) (node (node (lf 7822230220957683957892) (lf 3424579) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132504104607919) (lf 131957099724906) (lf 132504104607919) (lf 132504104607919)) (lf 5436448837) (lf 16040911015)) (node (node (lf 1946378261) (lf 3219847) (lf 1946378261) (lf 1946378261)) (lf 136901614280873) (lf 51132995624981) (lf 1080994218401956012)) (node (node (lf 1335331) (lf 12886089792) (lf 1335331) (lf 1335331)) (lf 4362592315) (lf 52232909905947) (lf 1711436585126035516))) (node (node (node (lf 1695889) (lf 3244315) (lf 1695889) (lf 1695889)) (node (lf 3288703013) (lf 131954281152576) (lf 3288703013) (lf 3288703013)) (lf 127007486189767) (lf 53332690051161)) (node (node (lf 31337759301653) (lf 3375445) (lf 31337759301653) (lf 31337759301653)) (lf 1482805) (lf 8707854109071898132676) (lf 598057)) (node (node (lf 12684861589) (lf 11274616837) (lf 12684861589) (lf 12684861589)) (lf 11584834534455803985946) (lf 120960776315028) (lf 132507192090831)) (node (node (lf 29140078370853) (lf 16644186232) (lf 29140078370853) (lf 29140078370853)) (lf 1144019871287689390) (lf 53332555817037) (lf 1720444884026638398))))) (node (node (node (node (node (lf 548871) (lf 141304359002353) (lf 548871) (lf 548871)) (node (lf 95119098552483) (lf 92369177608216) (lf 95119098552483) (lf 95119098552483)) (lf 35738356228129) (lf 51133398294557)) (node (node (lf 1695919) (lf 3211553) (lf 1695919) (lf 1695919)) (node (lf 7315365933) (lf 14362935368) (lf 7315365933) (lf 7315365933)) (lf 8486430125394151096454) (lf 12986944728738600517664)) (node (node (lf 31338296188949) (lf 3227993) (lf 31338296188949) (lf 31338296188949)) (lf 11363464596172608782372) (lf 5302214727) (lf 1925227)) (node (node (lf 2214846491) (lf 12885991488) (lf 2214846491) (lf 2214846491)) (lf 104466222637210) (lf 122609976533143) (lf 131407411994831))) (node (node (node (lf 303109) (lf 9482770504547611443392) (lf 303109) (lf 303109)) (node (lf 1035923583082487942) (lf 102265856147496) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 141300197728441) (lf 139103053766869)) (node (node (lf 3422773267) (lf 3178801) (lf 3422773267) (lf 3422773267)) (node (lf 7449485359) (lf 139652204838996) (lf 7449485359) (lf 7449485359)) (lf 972888033719779464) (lf 9445746397716005191840)) (node (node (lf 101715631349897) (lf 3457381) (lf 101715631349897) (lf 101715631349897)) (lf 1396149973103722518) (lf 62128917192783) (lf 130857723322538)) (node (node (lf 14966579355) (lf 17046683653) (lf 14966579355) (lf 14966579355)) (lf 68723839311925) (lf 123709622509781) (lf 1153054011731837136))) (node (node (node (lf 79791760605864921497911300) (lf 3211529) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 828755251310133384) (lf 116560312827956) (lf 828755251310133384) (lf 828755251310133384)) (lf 6644392003) (lf 9298167940976408625308)) (node (node (lf 99516071190675) (lf 3359035) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040583343) (lf 126458870415456) (lf 16040583343) (lf 16040583343)) (lf 129206509461699) (lf 7315677221)) (node (node (lf 120407060603027) (lf 3506547) (lf 120407060603027) (lf 120407060603027)) (lf 31339638497305) (lf 8855446076609906966672) (lf 8389501005)) (node (node (lf 123705863954585) (lf 16644104312) (lf 123705863954585) (lf 123705863954585)) (lf 106115557138589) (lf 123709622395033) (lf 139654621610198))) (node (node (node (lf 1679533) (lf 3227925) (lf 1679533) (lf 1679533)) (node (lf 129205167038635) (lf 131953878499386) (lf 129205167038635) (lf 129205167038635)) (lf 117111747322053) (lf 123710025162911)) (node (node (lf 10256524826167014998022) (lf 3195211) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 7084346957107568115856) (lf 138554572243056) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 100344827939109294114947140) (lf 991335)) (node (node (lf 4093878293) (lf 3473789) (lf 4093878293) (lf 4093878293)) (lf 136901614182553) (lf 12544200349672429731908) (lf 69826572574823)) (node (node (lf 6644097059) (lf 1753233) (lf 6644097059) (lf 6644097059)) (lf 69823350956079) (lf 12765570287405265141786) (lf 139104127525053)))) (node (node (node (node (lf 1204357) (lf 141304224751841) (lf 1204357) (lf 1204357)) (node (lf 774711505958748292) (lf 109961363914776) (lf 774711505958748292) (lf 774711505958748292)) (lf 11806208975238779568160) (lf 68725987057749)) (node (node (lf 401425) (lf 3457315) (lf 401425) (lf 401425)) (node (lf 15906218155) (lf 131954818023496) (lf 15906218155) (lf 15906218155)) (lf 5436416069) (lf 123710025212121)) (node (node (lf 84628054252200188107210760) (lf 3490139) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 11363464596172608667668) (lf 14027448523) (lf 59930564976683)) (node (node (lf 2080595991) (lf 1753093) (lf 2080595991) (lf 2080595991)) (lf 1548349) (lf 53332287332425) (lf 9372026984762097385646))) (node (node (node (lf 1351813) (lf 3219847) (lf 1351813) (lf 1351813)) (node (lf 3288670245) (lf 14362673192) (lf 3288670245) (lf 3288670245)) (lf 106115288670369) (lf 123709890928845)) (node (node (lf 10403111059) (lf 3309873) (lf 10403111059) (lf 10403111059)) (node (lf 4228243495) (lf 15705227370) (lf 4228243495) (lf 4228243495)) (lf 43435877294147) (lf 843875)) (node (node (lf 7969822190145161576584) (lf 3441003) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3825639465) (lf 101553901283135817486237712) (lf 1941613)) (node (node (lf 8191210140627843104918) (lf 12885426183) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570810909) (lf 123709622509769) (lf 1153054011731607728))) (node (node (node (lf 7379454313395251101828) (lf 3244301) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 32438613270563) (lf 126455917625396) (lf 32438613270563) (lf 32438613270563)) (lf 13624729795) (lf 53332690034719)) (node (node (lf 117110136283283) (lf 3277117) (lf 117110136283283) (lf 117110136283283)) (node (lf 62126769446953) (lf 138553498501216) (lf 62126769446953) (lf 62126769446953)) (lf 1053955576194228418) (lf 565285)) (node (node (lf 120409073901723) (lf 3408249) (lf 120409073901723) (lf 120409073901723)) (lf 66524816023593) (lf 6107586627) (lf 132507057873069)) (node (node (lf 123708011454621) (lf 10200743953) (lf 123708011454621) (lf 123708011454621)) (lf 139100905971885) (lf 9150562459341049888920) (lf 17249018041))) (node (node (node (lf 647185) (lf 3211543) (lf 647185) (lf 647185)) (node (lf 837765199746654370) (lf 109964048269376) (lf 837765199746654370) (lf 837765199746654370)) (lf 1630279) (lf 9371954918371161194702)) (node (node (lf 118208171532435) (lf 3391821) (lf 118208171532435) (lf 118208171532435)) (node (lf 3557187619) (lf 139654889193596) (lf 3557187619) (lf 3557187619)) (lf 15906480331) (lf 8121016361)) (node (node (lf 10805813403) (lf 3383707) (lf 10805813403) (lf 10805813403)) (lf 1116998273120665752) (lf 12544200349672429617172) (lf 69826438324303)) (node (node (lf 11476967587) (lf 15033573472) (lf 11476967587) (lf 11476967587)) (lf 69823216705567) (lf 122060556427466) (lf 139104060407996)))) (node (node (node (node (lf 1335431) (lf 141304224555201) (lf 1335431) (lf 1335431)) (node (lf 6912548903) (lf 123155503644696) (lf 6912548903) (lf 6912548903)) (lf 106115691421881) (lf 68725718556749)) (node (node (lf 1450129) (lf 3211559) (lf 1450129) (lf 1450129)) (node (lf 12684992677) (lf 14363033684) (lf 12684992677) (lf 12684992677)) (lf 119311039013063) (lf 141302345490641)) (node (node (lf 101715094462613) (lf 3375457) (lf 101715094462613) (lf 101715094462613)) (lf 103366442524836) (lf 14966972619) (lf 13355938164705535475754)) (node (node (lf 6375858207) (lf 15033475168) (lf 6375858207) (lf 6375858207)) (lf 68723839311931) (lf 48933972287513) (lf 132507192107217))) (node (node (node (lf 319495) (lf 3350935) (lf 319495) (lf 319495)) (node (lf 101716705222823) (lf 128654135607336) (lf 101716705222823) (lf 101716705222823)) (lf 9445602264933595545760) (lf 139103322218653)) (node (node (lf 46730922074131) (lf 3473717) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879702695) (lf 17047404670) (lf 11879702695) (lf 11879702695)) (lf 12175256455500821782594) (lf 7181492323)) (node (node (lf 50031738724379) (lf 3285391) (lf 50031738724379) (lf 50031738724379)) (lf 4362543129) (lf 132505178595529) (lf 7315742797)) (node (node (lf 35736342732825) (lf 1753223) (lf 35736342732825) (lf 35736342732825)) (lf 106115557187741) (lf 119311441666201) (lf 679987))) (node (node (node (lf 368669) (lf 3162383) (lf 368669) (lf 368669)) (node (lf 58827831861283) (lf 139650057355316) (lf 58827831861283) (lf 58827831861283)) (lf 46734412128323) (lf 69825364451359)) (node (node (lf 117110136348821) (lf 3440961) (lf 117110136348821) (lf 117110136348821)) (node (lf 132503030849709) (lf 136354877866086) (lf 132503030849709) (lf 132503030849709)) (lf 5436448843) (lf 7449927719)) (node (node (lf 981886983818403986) (lf 3506553) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115288703129) (lf 48933972369477) (lf 139104396091565)) (node (node (lf 8265006124671624773776) (lf 12080783412) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9298010295745849426076) (lf 51133398278219) (lf 208915598770268))) (node (node (node (lf 647215) (lf 3490073) (lf 647215) (lf 647215)) (node (lf 3020251173) (lf 123158187999296) (lf 3020251173) (lf 3020251173)) (lf 118210990497987) (lf 9371954918370892693662)) (node (node (lf 963857191810515078) (lf 3342673) (lf 963857191810515078) (lf 963857191810515078)) (lf 417811) (lf 14832738501) (lf 925737)) (node (node (lf 10805813397) (lf 3506559) (lf 10805813397) (lf 10805813397)) (lf 94902964506261946789871642) (lf 121510330671253) (lf 110620845065368920025317422)) (node (node (lf 29139809902627) (lf 16107044881) (lf 29139809902627) (lf 29139809902627)) (lf 106115691405471) (lf 122060489179290) (lf 210015244632158)))) (node (node (node (node (lf 1597603) (lf 141303419248833) (lf 1597603) (lf 1597603)) (node (lf 96218610196643) (lf 136349643374616) (lf 96218610196643) (lf 96218610196643)) (lf 141300197744825) (lf 123709890977997)) (node (node (lf 3422724115) (lf 3195179) (lf 3422724115) (lf 3422724115)) (node (lf 1433647) (lf 128657088397396) (lf 1433647) (lf 1433647)) (lf 119311039013001) (lf 141302345474257)) (node (node (lf 119307817394325) (lf 3514795) (lf 119307817394325) (lf 119307817394325)) (lf 846777897163456660) (lf 16040845519) (lf 131407546245291)) (node (node (lf 12819112095) (lf 16107217008) (lf 12819112095) (lf 12819112095)) (lf 68723570860077) (lf 66526963769369) (lf 141303419347153))) (node (node (node (lf 1368199) (lf 3514795) (lf 1368199) (lf 1368199)) (node (lf 101716705222793) (lf 139649252048936) (lf 101716705222793) (lf 101716705222793)) (lf 1597507) (lf 8265136760400524181660)) (node (node (lf 46732801155093) (lf 3408183) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226795) (lf 131956025983066) (lf 12819226795) (lf 12819226795)) (lf 120410282221763) (lf 893027)) (node (node (lf 10404368998033204142098) (lf 3359091) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8120639513) (lf 132506252353741) (lf 8389533805)) (node (node (lf 87046200935750735069642768) (lf 15436144742) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139100906021045) (lf 136903762026697) (lf 2040023))) (node (node (node (lf 1417361) (lf 3293455) (lf 1417361) (lf 1417361)) (node (lf 102816082665643) (lf 14362820666) (lf 102816082665643) (lf 102816082665643)) (lf 97926090784102505085681668) (lf 140202833862875)) (node (node (lf 7822230220957885309060) (lf 3178821) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106114751766697) (lf 136355146301546) (lf 106114751766697) (lf 106114751766697)) (lf 7315529805) (lf 131407143297191)) (node (node (lf 4093878299) (lf 3375485) (lf 4093878299) (lf 4093878299)) (lf 136901614280857) (lf 46734814781461) (lf 1135037413930401964)) (node (node (lf 2617548835) (lf 13422960712) (lf 2617548835) (lf 2617548835)) (lf 35738356244511) (lf 50033349713947) (lf 1711436585126035516))) (node (node (node (lf 1302663) (lf 3277083) (lf 1302663) (lf 1302663)) (node (lf 4094042157) (lf 136352327729216) (lf 4094042157) (lf 4094042157)) (lf 127008023060679) (lf 53332690051105)) (node (node (lf 48929945346069) (lf 3391829) (lf 48929945346069) (lf 48929945346069)) (lf 33538661834773) (lf 1695823) (lf 8121098313)) (node (node (lf 14832345237) (lf 11275378728) (lf 14832345237) (lf 14832345237)) (lf 11584825526706189451290) (lf 118761551593620) (lf 132507192090799)) (node (node (lf 3020234789) (lf 16912449553) (lf 3020234789) (lf 3020234789)) (lf 1144019871287689374) (lf 68725987057755) (lf 1720444884026638398))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c40a9807b00d1 0x2aaa578c02d015a 0x2bce5598a970b22 0x2bd637386f315a9) (w 0x2bde56b86e515c9 0xce45214af595ea 0xcac18b8af98666 0x2aac2cd8a8695f7)) (q (w 0x2bfe226872495fb 0x1e2580c83b12c9 0x257442c4b0390b2 0x2c160068079105a) (w 0x1142583c2190436 0xe9c3ec4b09898a 0x1fe2586c73f1617 0xecc1c34b0f87d6))) (q (q (w 0x1d4c3a880689623 0x23944ad88f09627 0x2c5e4b788bc962b 0x256c4254b19929a) (w 0x3458dc05b1052 0x2c7e265872a963b 0x2132414c8290019 0x2164417c05b105e)) (q (w 0x2c8e4028af49643 0x1cb414d84ef00d1 0xf0c5894b258e4e 0x2ca63158068964f) (w 0x2c6e00682031635 0x2cae3dd87c115e9 0x1fb43e0874b1645 0x13ec3924b238fde)))) (q (q (q (w 0x249e41e8926965b 0x17ca597c1510be5 0x15a2598c387035a 0x258c4a74b338166) (w 0x2cde2298450966b 0x1c6a59cc4ef0fd1 0x25bc4954b3b8d62 0x2c2c38a892b92be)) (q (w 0x1c5259ec6b10e6a 0x1cb259fc6b10e6a 0x9b43964b418ef2 0x23944ad88de9687) (w 0x103c07d832291bf 0x22c446988c10612 0x25b44b988431076 0x13b459c4b4585d6))) (q (q (w 0x2d1e27b80689673 0x2d26176839d060d 0x21fc451c9371145 0x2d361e487ea9697) (w 0x22ca5a7c3c90879 0x15242b54b35966a 0x2d4e4a9897296a3 0x2d5601380250615)) (q (w 0x210c4634b5785da 0x22625acc379118f 0x17fc3ed48999296 0x2d764b7896c96b7) (w 0x258c47f4b5f929a 0x240c48f88b896c3 0x240a5b2c30b16c7 0x2d7c3e5483f907e))))) (q (q (q (q (w 0x2d9e1e580689207 0x2da641c894f0f95 0x1b9c4cc4b6b91fe 0xb941244b6d8f8a) (w 0x22ea5b8c36316df 0x132c2fb48bb9082 0x2da65b488b296e7 0x25b43fc4b758616)) (q (w 0xb9421e4b779086 0x2dee32687fa96f3 0x22c25bec3f91621 0x945a84b7f962e) (w 0x2d744584b518052 0x2e0e4b189609703 0x18e43f44b85929e 0x21ec4ae886e970f))) (q (q (w 0x2e2e307856e9713 0x17da5c6c4650af1 0x1ea25c7c6690992 0x25bc49f4b918f02) (w 0x226a5c9c7b91162 0xe5c3ed483d907a 0x2e561df83869137 0x1fea5cbc2e50875)) (q (w 0x1fea5ccc84312da 0x22c25cdc7cb16be 0x257443d4b999732 0x1e409f885910f7) (w 0x1fec28687f8973b 0x2e860d68400973f 0x2e8e4a8895311ad 0x254243cc95b10f1)))) (q (q (q (w 0x25bc4694ba59076 0x119c2bc48bd917a 0x1b625d4c62f174f 0x2d4c3fc46d98eda) (w 0x21de48f887696a7 0x1d5c0344bab92ae 0x248e4b18922975b 0x1fda459c9631165)) (q (w 0x194434585058a0a 0x2ec645988d4975f 0x2225d9c83b1235 0x2d7448b4bb58586) (w 0x22d25dcc7f7176f 0x1d545d64bbb9602 0x2efe3aa87b0977b 0x263a5e0cbbb0fb5))) (q (q (w 0x1dcc3fb4bc38f7e 0x26845b6898e978b 0x2f1e1e487ec96db 0xc2a5e4c3bf0fdd) (w 0x1cfc3eb4bcb85d6 0xdec41d88ca979b 0x1edc2b5483b916a 0x23fc4b18918979f)) (q (w 0x2f461ce837a91ff 0x20de03c883710c1 0x10ca430cbc316d9 0xc5a5b6c35505ca) (w 0x945c54bd38766 0xd545bc4b8b8052 0x2f561aa8b9696f3 0x2dd2282c5030a09)))))) (q (q (q (q (q (w 0x2dd6013802505d6 0xc6a5ebc73f0fb1 0xd7c3e94bd9852e 0x2f761f287fa97b7) (w 0x257a5e1cbc31341 0x2f863eb8bdf96ba 0x91a5f1c3e50ff1 0xce43e54be5843e)) (q (w 0x1ec415d87a697cf 0x2fae16d87ae97d3 0x2eb60bd84fb1759 0xc625f6c6630d45) (w 0x171c3554bef8792 0xd840e8812e97e3 0x146428787ae97e7 0x2ca63168b2897eb))) (q (q (w 0x28aa5fbc64d1581 0x28d25fcc6e90dd6 0x2fee5fc8a8b0dfa 0x1fa43f583cb1651) (w 0x2ffe1e687ec97fb 0x1d5c3aa8b2900d2 0x1d7c3d84c0197fa 0x300e02f80610132)) (q (w 0x1eba602c6e51559 0x13dc2354c078f0a 0x1a431b875e9813 0xf345b34c0b89f6) (w 0x2b5c3bc8ade96cf 0x2ef2606c6af0d62 0x303e3f687eb0c76 0x303c5b38755170d)))) (q (q (q (w 0x13ac2354b87902a 0x256c4724c11889a 0x1ff61f087fc91cb 0x4ec25a84b11639) (w 0x95c2f185e1026e 0x244c49c4c1384a2 0x305603c877710be 0x1f6a60bc0bf0611)) (q (w 0x1bcc4fc4c19874e 0x307639a87d69837 0x307e1ed838f0871 0x15a2414c82b1051) (w 0xd2c3e5482b817e 0x212e425805a9843 0xc1a611c6490be5 0x30961a282ed0722))) (q (q (w 0x103a613c6e713e5 0x2ec1844c298722 0x1c5c26d84b69857 0xbac19144db8e36) (w 0x2c865908078985b 0x25744164c2f8372 0x30c63e289e6905b 0x2d4e1908b531181)) (q (w 0x27f2619c7350fb1 0xcac3e54c358df6 0x2c065808924986f 0x236261cc2f30645) (w 0x25e420788419082 0x30ee5b4830e91b3 0x27f261ec8070fd5 0x18843f64c3f8de6))))) (q (q (q (q (w 0x310e1c787ee9883 0x1fda622c3db0ff5 0x1d8c3d54c478eca 0x312e22d85669893) (w 0x1a1a626c7bb13f9 0x8041854c4f8376 0x314e1c787da98a3 0x1a1c4a8cbb312a1)) (q (w 0x2ece1a881bb0f96 0x191262ac38713b1 0x18402e86470cb6 0x16644e84c5793ce) (w 0xd443e54c598f96 0x2cc2b64c5b8b32 0x12ac2c384530256 0x1f2c2ca89df0952))) (q (q (w 0x23f404c80950126 0x2d3c4ee4c5d929a 0x25c04a832b0672 0x253462e8c58969f) (w 0xf6c1e4843898b3 0x25b45ee87fb13ba 0x25c04a8c591086 0x28142a48b4f0c92)) (q (w 0x1a443478c570bf2 0x279c32d89eb13c6 0x27d639289f4969f 0x1f9c3d689f90eca) (w 0xf6c1f089d9070e 0x1fec09984ad0ec6 0x25b42f185e10fee 0xd1462c88431212)))) (q (q (q (w 0x19242fc8099012e 0x1524348868f18ae 0x279c32d89eb13c6 0x1c443b189f493b3) (w 0x17843dc87f7095a 0x1c46484893f12da 0x1924388896f18b1 0x2dac2b447118a92)) (q (w 0x2dae2cc80bf13eb 0x27cc5f986ef13a9 0x24c254847f0b0e 0x1f2c2ca89df0132) (w 0x27741998b6b13a2 0x2d3c4eb868f13b2 0x279c32d89eb0a92 0x2dae2fc89e3140a))) (q (q (w 0x1c443f38c450871 0x19242fc8097012a 0x1a443478c5713c6 0x25b44f3865b13d6) (w 0xbac5b5894d1086 0x275c4ec89dd0666 0x159a347ca05169e 0x24a2388c977107e)) (q (w 0x27664b9892992a6 0x25cc460c9531181 0xf945ee832113d7 0x2dae3df89fc969f) (w 0x1a12347c9e70d1e 0xc2a62cc58f0a5a 0x164c6274c5d817e 0x11fc2da84a898bf))))))) (q (q (q (q (q (q (w 0x27422dac0990126 0x1f2c19f84a90b6e 0x27ca630c0990126 0x277c61f85b50dca) (w 0x31822dac9e70dea 0x1b9c4ef89f308fe 0x25345b585910df2 0x1eaa23fc96d1086)) (q (w 0x26404b87af0fc6 0x281423f87f70ec6 0x1a3c4f785b513f2 0x315c4f389e30c92) (w 0x1994335863e88ff 0x18402e89e708fe 0xdac06a836e80bb 0x11fe2cf8bb280c3))) (q (q (w 0x128a2dac2eb060d 0x4bc09885870aee 0x16a404c80950126 0x80418344a380ba) (w 0x189c31886748b0f 0x199602e807d00f6 0x1f6c335cb831231 0x2f7c3fb468f8d0e)) (q (w 0x1d8c4f9c7d713c7 0x27e63d887af0e5e 0x4c25d9cbdf0fb5 0x275c4e885ad01aa) (w 0x24c1958333067e 0xe3c21949d7812a 0x25843fd87db07b6 0x253c421883912da)))) (q (q (q (w 0x30fe04b8095129a 0x166c4e884a313bd 0x17e461f87cb0b3e 0x19945008a050c92) (w 0x128e02e89d70f86 0x25b43fd83eb18a9 0x2752421c94d1086 0x167c4e883610df6)) (q (w 0x107c21388430f96 0x1f2441189d70946 0x1994502805d0c92 0x1a4433a85eb13de) (w 0x128e3e1807d00f6 0x2daa33ac78f0e49 0x25c4fc44a38946 0x1efc4fe8c1b0132))) (q (q (w 0x280450286490bf2 0x128e25187c30cca 0x1ec33b861d0cf1 0x1996251805d00fa) (w 0x1ec31386310ce1 0x176251805d00fa 0x1f641c89610fad 0x1ebc3bd80971805)) (q (w 0x199402e8099012e 0x17660d86651006 0x3132251c39d0fb5 0x1c5a02ec66500ba) (w 0x247c48e46659256 0x200e5db86868ce3 0xc2241cc85b00f1 0x1fe2421c39105da))))) (q (q (q (q (w 0x1334395485b87c2 0x24ae3b187f8923b 0x27f24b6c7bf13cd 0x2746618896d184e) (w 0x230a4ebc3db0871 0x230419148c391b6 0xcb44fcc96513bf 0x28061f282eb1832)) (q (w 0x249243ac95310e9 0x254c480492592a6 0x28162fc889a9203 0x16025b5c2ed060d) (w 0x2ef2601c02d0062 0x133a60dc02d02fa 0x256c42b4c27889a 0x30c60b985f490af))) (q (q (w 0x30fe35786b115a5 0x31363dd87c31565 0x15f262ac6e9150d 0xa4c1e94c578b56) (w 0x163c2a48c4a98c3 0xb4018857e9897 0x2ed601f8bb498c7 0xc824a0c9410f71)) (q (w 0xcd4632c2f307ba 0x31a627a854298cf 0x31ae532839714f5 0xc6c18b817d01b5) (w 0x19403383d298db 0x31c6326847e98df 0x18dc0344c738bf6 0x18e40344c758c6a)))) (q (q (q (w 0xf842064c778c76 0x2b2c5688a61059e 0x58c3434c799466 0x259448d86150fb6) (w 0xffc04183fc98f7 0x5cc59c806887fb 0xffe2f985ef0536 0xdea63ec6270fda)) (q (w 0x1d6a63fc2f307d6 0x2c923acc75900ce 0x1d6e1c6838502e6 0x1c92640c6e71539) (w 0x15043d74c838e9a 0x1cfc5504c85903e 0x66c0b781d4990f 0x322e3b687f69913))) (q (q (w 0x25864b189610fb1 0x4ba646c5ff0fad 0xe12647c0490b96 0x1240944c9183e2) (w 0x32560f782109927 0x1faa64bc5cb0fa5 0x9ac1c24c998772 0xa9415183209937)) (q (w 0x20b6416800c993b 0x1eba64fc1a10875 0x1ec2650c7a909ea 0x17fc54c4ca38d42) (w 0x16c4898852994b 0x329e0b4830890a7 0x32a605d83af0611 0xfcc655c6530ff5)))))) (q (q (q (q (q (w 0xacc1588320995b 0xeb4309805a995f 0x32c63ec87d7075e 0x1854659c3af0fb5) (w 0x32de1478270996b 0x1e265cc4bd0e49 0x99c1c2485790ae 0x1d343a780689977)) (q (w 0x1fac5d687ec997b 0x32fe0d38386975b 0x2a8a4b0c961129d 0x1cec02d4cc18dce) (w 0x25744268cb10e7a 0x32d43b7807910b2 0x216637c8a84909b 0x24b2658c16f086d))) (q (q (w 0x1f1454b492d92c6 0x22d64a988b49987 0x1c842fa4cc5860e 0x33263df8a96998f) (w 0x4c2660ca9d1982 0x2e943e54ccb8092 0x330c6604ccd92ca 0x25864b087ca999f)) (q (w 0x12a2498c93d1261 0x144c3d84cd18092 0x14443d74cd38f52 0x72c21e4cd58a3e) (w 0x33663a587ea99af 0x336e1dc8bad0879 0x336a66ec049025d 0x19345cd4cdb902a)))) (q (q (q (w 0x6ec1a1840e9737 0x824106827099bf 0x30460188c1099c3 0x3222613c4eb184d) (w 0xbc1074c89812a 0x8460178210841f 0x11a2236c03108d9 0xc423544698062)) (q (w 0x8a601f822888d7 0x37a0ebc09503ad 0xf407b40df805a 0x89e01f822681ef) (w 0x3d2079c03d01e5 0xf407840f5807a 0x75604a81d481e3 0x76a026c03b0099))) (q (q (w 0xec02541db812a 0x76604a81d88097 0xb9a0e9c09503a5 0x25c17442e7812e) (w 0x37601680dc812f 0x36206dc02d01b5 0x2642a2402d805a 0xba604c854681b3)) (q (w 0x13a2a1c0990a85 0x104243404f8076 0x12260208488890f 0x122a242c0410909) (w 0xc4604448b8082 0x26604c8c688063 0x32622a2c35917a5 0xa2c64a45479022))))) (q (q (q (q (w 0x30e01280c29813 0x14ba023c023008d 0x8c022452f8122 0x117e014845e808b) (w 0x87201cc03908e5 0x9c102421d806e 0x31601280c4840b 0x6f20dfc08d037d)) (q (w 0x23c16841bd811a 0xb4e04782d285a3 0x2dd2073c03501cd 0xd9c64744738666) (w 0x31a61b38c9696eb 0x300236cc6b70db1 0x2545d64c01902a 0x2c1e01b8b06812b))) (q (q (w 0x325a2c3311689 0x20cc00648319062 0x3641a800c9067 0x16a41ac85100b5) (w 0x215402d484f909e 0x214642e807880b7 0x5b203cc85f00f1 0x220c0cc416d9102)) (q (w 0x215644881ea8333 0x7aa42ec88d03d5 0x223c0f5485f9116 0x112646e844883d7) (w 0x154a273c8ef09cd 0x23ec2a9488191f2 0x220e4a287b88aa7 0x1ee2445c93f0f71)))) (q (q (q (w 0x251c3dc488d9286 0x1ee64a487b8911f 0x243a0f5c93d03d5 0x236c4664891923e) (w 0x5b646d816c919b 0x21520ccc8db0331 0x25bc484485591b6 0x222e4b7888a91b7)) (q (w 0x242a464c9631191 0x258c42f48dd92c6 0x139e4b184e690bf 0x2172477c9631281) (w 0x254c224485d92a6 0x22364a9888c8893 0x2272436c95b10d9 0x2574432489d92b6))) (q (q (w 0x227e4ae889e90cb 0x2122473c95d11cd 0x252c43348499296 0x21c64a5887090cf) (w 0x241a44ac94b1129 0x252c41848f99296 0x22064a588809063 0x23aa456c9371159)) (q (w 0x24dc41948eb926e 0x20d649b88349067 0x21aa428c93710a1 0x244c03c486b9226) (w 0x36468800c80f3 0x8202dc8d100b5 0xec010403d807a 0xfe01f80208077)))))))) (q (q (q (q (q (q (q (w 0x82020c0410041 0x204010407f80fe 0x23464df80208103 0x8247dc9b10041) (w 0x271c0104907939a 0x242e4db80209213 0x222010c9c30041 0x5c0444015802a)) (q (w 0x6600c8088802f 0x112023c033008d 0x22c02340338066 0xce0458032808b) (w 0x12a023c02b0099 0xac027404b8056 0xbe0178c08809b 0x2342015c02b0075))) (q (q (w 0x262c47d403b9336 0x2264d48906809f 0x242a468c9a31211 0x267c01048fb9322) (w 0x1c94147872c8043 0xf7419a840c920f 0xbb41a085869213 0x17a423485788b0f)) (q (w 0x83a485c4cb0986 0x243e18d8319052e 0x17a4314890700d1 0x247e1008b489227) (w 0x24de39289070ec1 0x1cfc48f8bbb0fb1 0x119449b493d873a 0x167c509493f889a)))) (q (q (q (w 0x250e14487269283 0xe7452685ff1495 0x244a4a2cbcd0fb2 0x15e202ec05d0c4a) (w 0x2aaa489c57f02fe 0x1cfc4a249419282 0x136049804c928b 0x2a42049c9411565)) (q (w 0x25065668a1f0b3a 0x251e544859f141d 0x251c2cd85a1142d 0x21433749419282) (w 0x20c33b466f8ce6 0x251e28f878f0ce7 0x29624a4c3eb0ff5 0x69c0a9494b97ba))) (q (q (w 0x252e4a4894a92a7 0x1a224adc51b0915 0x6ac07a495d8376 0x1cb4483826e81eb) (w 0x1c924b1c0870a2e 0x32f4393496f997a 0x2524576498b84da 0xb140f9499f94d2)) (q (w 0x1bec51f49a98582 0x2b442ff8ac49363 0x35c1e38318936f 0x270e24d87aa937f) (w 0x2c824e3c6e71559 0x28ba293c52b0a4e 0x9b43ad49cd8df6 0x2f3637b8a7c975b))))) (q (q (q (q (w 0xe5c2064c099452 0x12a264ac3dd191f 0x2b0264bc5110a36 0xc82671cacd0bfe) (w 0x19345544ce585e6 0x161a673cab71556 0xccc51245878722 0xd245214ce9867a)) (q (w 0xd145124ceb9452 0x2c821a7cceb069e 0x33ae3438baf0c1a 0x1a1404e85011609) (w 0x178c2f086b30d6a 0x237447786710ad2 0x17ec4a7895716c2 0x10dc1e68bbc99db))) (q (q (w 0x1a1c29181b10f4e 0x1b042b34cef8d0a 0x33bc48d8901111a 0x1fdc3b186f31472) (w 0x33be2fd897f13aa 0x289a678c87b1605 0x2e642c34cf38df6 0x26c45764cf587c2)) (q (w 0x33e605f8c5099ef 0x2ab267dc9cd1565 0x33fe4778cfd8d5e 0x159a680c6fb1449) (w 0x212c3068d0388ba 0x30405c83991052 0xc2c5b586b30d6a 0xbb45b088b311de)))) (q (q (q (w 0x341e4b889489a0b 0x1abc684c7bd1559 0x341c17688ef1a17 0x2222683c549156e) (w 0x341a686c1bd106a 0x20e2683caa919ce 0xf345894d0f90e2 0x2a5a688c7e90fda)) (q (w 0x4f2683ca491a0e 0x6260c480a302b6 0x33ec3dd8d0714bd 0x341e37d8acc99f7) (w 0xbb44774d139466 0x345e37d8aa29a2b 0x1bec51a4d19945a 0x295268ecad71a37))) (q (q (w 0x34865128d1f8df6 0x1faa691c6fb14d1 0x18e4692cb1316ce 0x1a2a693cd110c76) (w 0x3022694c091011a 0x219c4274c098e96 0x34b66238a389a57 0x2232697c13b1639)) (q (w 0x29e2698c97305e6 0xd943e94d338f7a 0x34de3de8ada9a6b 0x1a1a698cd311291) (w 0x17f406280fb01fe 0x20c4414884f10c6 0xc2c10a839b0732 0xcbc190832316d6)))))) (q (q (q (q (q (w 0x19c42a8854f07d6 0x25dc45a88c1111a 0x2abc358894912e6 0x8041768a731a4e) (w 0x2aa45248aab19ea 0x263c4f389e5136a 0x264455b8ab5145e 0x2b7a4c8c55519ce)) (q (w 0x279e4d189fd1a4e 0x2c8269ccb8715c9 0x33ea69dc3ef07da 0x1fda4c8c3711322) (w 0x1adc3b688ef12e2 0x34f61f5832299f7 0x31469fc86710f9 0x2740c38d41827e))) (q (q (w 0xdec66f840f02b6 0xd042064d438612 0x27ac6724d45859e 0x35264608ce49a8f) (w 0xfac19782171a8d 0x21044bc4d479292 0x353641988729a97 0xc1a6a7c6710d09)) (q (w 0x1f2a6a8c39903fa 0x14a43424d538692 0xc226abc5fd1aab 0x6f43464d598722) (w 0x35762a788ee9ab7 0x1efc5764d5f8d76 0x2c824d8c9911362 0x29fa6b0c9f1137a)))) (q (q (q (w 0x16a463189fd1a72 0x1bdc67a86fd1522 0x2b02631c6fb0f7e 0x318c69cc64d0f7e) (w 0x1efc5754c638df6 0x26c44c88c630df6 0x1b9c3e28a349363 0x26444d887bf1476)) (q (w 0x318e2a888309363 0x347e51287bf1a3d 0x341a4d8c9911362 0x26444d88a330f7e) (w 0x20ae2c9882a9363 0x358e5d28ce90f95 0x33ba6b2c59112e6 0x25f44e98ced186e))) (q (q (w 0xf6c2c88549135a 0xf8451483ed07de 0x28ec6b2864d0ff6 0x28f45168a310f7e) (w 0x16743424c3785da 0x1534414452d8a5a 0x140425c4ced8a96 0x23b40de868909ae)) (q (w 0x1ad4416800d110e 0x4e42238cf50d62 0x178c2f081370276 0x1934446800d9056) (w 0x271456085490bf6 0xbb43df8aa31342 0x25c446e89731202 0x20aa476c9770ce2))))) (q (q (q (q (w 0x2d961a380bf16ca 0x33be1b887bf133d 0x2c3a5bfcb7f0b0d 0x34e46774d658ece) (w 0x19c400648ed91da 0x25dc480888d11ba 0x30da006c97312e2 0xbb46a84cef8df6)) (q (w 0x20ba6a8c3491a73 0x23b26b3c6110c1a 0x26c44c88c3719de 0x253c1008d0491db) (w 0x2bb41a485910f96 0x2a9c56285490f7e 0x269c4e58a03147e 0x23b64d8899111da))) (q (q (w 0x26424d8c8cd12f1 0x23b45198d070f7e 0x272e22d8a4491db 0x23b64c888ed1a3d) (w 0x11a4034844d1861 0x15f42c085bf09f2 0x264614d86271806 0x17d44a9c0ad12a5)) (q (w 0x26440be80691672 0x1fa414d8c0318fa 0xdea4c8c6270fda 0x145c6134c319362) (w 0x25b64b68990986f 0x2c4c3f54cef86e2 0x18ac3168d249a0f 0x2746a04d119a22)))) (q (q (q (w 0x1fb41ff87e89a3f 0x314433883887ff 0x103c04e815b059a 0xc241bd840d19be) (w 0x35061568b9c9a4b 0x350a677ccef1991 0x22d417683e10722 0x21044b888c912e6)) (q (w 0x1efc55a4d4392f2 0x33be4768cef1ad3 0x1f2c059858d0af9 0x35ae45a8ba50612) (w 0x349c6008d2d146d 0x19243fd83e11452 0x189c60189d507fe 0x17d44a985809a4f))) (q (q (w 0xf345b38b3909f2 0x349c4b98d6b069e 0xdc44ea8a3b07fe 0xe3c3f48c0305da) (w 0x2daa4a9c6270fda 0xe3c4b988b50402 0x309a693c6270fda 0x17d42c085171812)) (q (w 0xf4c1ff817302fa 0x1fa414d8c0313ba 0x2b92604c6270fda 0x27f44f38c01188e) (w 0x302437d86271806 0x254c1b887fb07c2 0x192461a8c7c93cf 0x1fa46018d2713ce))))))) (q (q (q (q (q (q (w 0x2b924f3c9530c4e 0x27f453f8c010dee 0x254c4f383490682 0x34924a9c6271806) (w 0x279e17683e10722 0x1c5a604c6fb1459 0x254c68c4c358e6e 0x21044f3495399ee)) (q (w 0x253c4ac88b31192 0x311e37d8aea93cf 0x96c1bf809d027d 0x28f263ec87b113e) (w 0x5741bd4c47988e 0x5401f4cf78612 0x68421c4d198032 0x33bc4a98c469a4b))) (q (q (w 0xa84678495391da 0xc24206809d027e 0xf841c8837b06f2 0x23244b988b505da) (w 0x33be4bc884112e2 0xe6c678c0c10611 0x344451b4d2785da 0x1d0429584e69a5b)) (q (w 0x1164168860d095e 0x21fc41888ad106a 0x2740f0813f10fa 0xde45b5830900ee) (w 0xe44677840d06f6 0x25c446482ed07c2 0x22d469389791082 0x1efc51744af92e6)))) (q (q (q (w 0xe440da840e89cf 0x28e43b28d2c8e83 0x22b64bf89d51802 0x2dac3a08203095d) (w 0x26b44be89d30ba6 0x25cc45a839107c2 0x1c9a257c9791082 0x34b65898cef84ca)) (q (w 0x337c5d8cbb10611 0x1aec4464d6b817e 0x2ef45e646bb8a96 0x2b526b6c62d130e) (w 0x1ef44cd4d6f8f7a 0x1bac6b78c011337 0x27446b68d718dee 0x35d610084e69ae7))) (q (q (w 0x1fac1c88d730fd9 0x25cc45a8b6b071e 0x35de3588aae9ae7 0x139c6ba8d73161d) (w 0x29ec3b28a7c9ae7 0x35e63df8ab09aeb 0x2d2e09f8b4b04b5 0x2dac4588b5d1295)) (q (w 0x35ee1b887eb071e 0xe3c1c88d6d0fd9 0x35d26b6c8b516d6 0x261e4c38bbd1626) (w 0x25cc6bac3711295 0x8046bd84e71ada 0x35e26bdc9d109ce 0x29ea6bec40d059e))))) (q (q (q (q (w 0x35f453e87650e4e 0xa3446a87a90ec6 0x2dac1e988b30526 0x1fac3f4838f0c5a) (w 0x2ef26bfc3710ec6 0xe443758d7d1336 0x17ca4cdc62d130e 0xe3c1bd8d7d8266)) (q (w 0x232c46b899b0fda 0x19243fa8d7f1ada 0x80417689d11af6 0x139a4cdc4e71ae6) (w 0x35ba6b6c9d11ae2 0x266a6b7c6eb0dee 0x266e273832f1ada 0xdec1bc80b91a81))) (q (q (w 0x22cc4648d270612 0x1fec4a786530ca2 0xe4425787cb0ff2 0x28ec514859107c2) (w 0xbb42e989d3135a 0x228c35d825a895f 0x35b643e887f1062 0xe44206822f16d5)) (q (w 0x22d44bc884107c2 0x16443e5422f92e6 0x2e941178a7f1ae3 0x1414342422f92e6) (w 0x221c42b8d670a0b 0x33e40de4887910a 0x349c69c8ceb110e 0x253c4ab88b30ce2)))) (q (q (q (w 0x26bc4c285910f96 0xfb41f08a7f13b6 0x8bc17687fb07de 0xdec6a08378910f) (w 0x343c0734ceb9192 0x22fa67cc323195e 0x27144fd8cf919d6 0xbb469383090172)) (q (w 0x33e4051837a99d7 0x22c458b88c70646 0xbb44e289fb19d6 0x266c10084ae99d7) (w 0x1a043e58cea9a1f 0x22cc4ac88d5081e 0x194c6878b6b1176 0x8bc3fc88870ca2))) (q (q (w 0x35ac2e9899b095e 0x221e17683e10722 0x115e2a584570acd 0x343e2a680b913e9) (w 0x12bc44386fb14fd 0x343c41844af9336 0x2c0c4258d6708ae 0xfb4443c8571072)) (q (w 0x1fdc3fc86530ca2 0x349c4a68b5d16c2 0x16443e5894f1166 0x359c22e856e9ae7) (w 0x35ee42b8b031096 0x80c0fd88ad1ae5 0x22b64d6897d13a6 0x157c369872f17f9)))))) (q (q (q (q (q (w 0x22b41858d050f66 0x1f2c4a789231166 0x25fc4d68a3b0b22 0xbb44e989d512fa) (w 0x253c5b088868abf 0x2c82443c5910f96 0x1f1456b48ad855a 0x2ff655986eb12ff)) (q (w 0x300456b876715c9 0x34164fe89a30f8a 0xdfa6b9c6b115bd 0x2124019424f849e) (w 0xe0409f870510fa 0xa9c15682b10462 0xcc16982308e0b 0xe04294852b03c6))) (q (q (w 0x359c0de813f0d1a 0x2214453884b10f6 0x221c42b8b03108a 0x1fec32986510e0a) (w 0x255441e88c90ff2 0x255c338894d16ba 0x2e469c8d2716aa 0x253c459830b017e)) (q (w 0xce17685910f96 0x12bc2af86fb17f9 0xb4e19782319336 0x28aa257c6f31471) (w 0x33a451d45298df2 0x8c64cd823105a6 0x2bb4169c7bf156d 0x157e51f86fb0a57)))) (q (q (q (w 0x157a382c3911ad5 0x8c64a988ed0462 0x272410083eb0065 0x309241ec9ff080a) (w 0x20f454088458402 0x16443e5894f1166 0x221e6b48aea907b 0xcbc2e98a3d107a)) (q (w 0x7c4137483d947a 0x152c2a6882c92ab 0x2ff66b3882b1337 0x254c118883d15dd) (w 0x1bdc565423191da 0x20f64f789971802 0x254e41b89150cb1 0x1fec0c982ad0a1a))) (q (q (w 0x2d741bd83790ff2 0xf8417688b1118e 0x1db456449978722 0x265e4cb858693df) (w 0x26ec2e9883d14ee 0x2b3c5688a3313da 0x20b2118c8ed0462 0x293a22bc84b08ae)) (q (w 0x294241ec6eb0f7a 0x20f452a48ed8d62 0x8c61188a251a02 0x115e42b84571605) (w 0x115c282c6510a09 0x34064da89e508af 0x25946b5c8b5123d 0x183c6c0c4a31aff))))) (q (q (q (q (w 0x7dc05c84569b07 0x34e418489c513f6 0xe746b88b6b1a4e 0x2d745d288b505da) (w 0x2e2c4b4867112be 0x183c25189651202 0x153405c856888af 0x361e0fb899a9b0b)) (q (w 0x4fc060830d0ad2 0x27ec581887b1b0a 0x2e2c22b8349138a 0x22d448082ed073a) (w 0x115e30784a312ca 0x349c18480b9027d 0x21ec1978d8985da 0x16444e289fb1606))) (q (q (w 0x22d42e9839d08ae 0x115e30784a312ca 0x115c51d8ce91ae1 0x183c2518965174a) (w 0x340222bc6510ca6 0x349c69c81f70f7e 0x1fe415688b516d6 0x24046c287fb0ca6)) (q (w 0x362e3df89b49a03 0x34026c6c0c10619 0x7844cd4d01865e 0x4fc060830d0ad2) (w 0x26b44288b0310fe 0x2e2c6c28d0113a6 0x259445a89010ba6 0xab41bd89690ce2)))) (q (q (q (w 0xe7417688c706f2 0x1fec32886530ff2 0x183c251895f16ba 0x228c389825a9717) (w 0x7dc2ac887f111a 0x2dac69c83091b12 0xcbc15688b505da 0x139c4b285d3073a)) (q (w 0xab432984571716 0xdec1bc87f90ff6 0x128c4af88c716ba 0x2e2e176839d0c1e) (w 0x22d44638d8906f5 0x3406176896512be 0x34e413d8b591161 0x185c30c884b16b3))) (q (q (w 0x21fc68084a30fb2 0xbb41ce885110ae 0x363e43c884a9a03 0x7f409f80b90619) (w 0x7a4389825b00ae 0x2234463837b06f2 0xbb44b2895f116a 0x344c3df8aaa80af)) (q (w 0xde46b588ca9b23 0x35ae176839d055a 0x8c41f58b8b1b21 0x28fc1978d829717) (w 0x2e2e1188b8b15a2 0x154a6a8cb691aa1 0x4fa005c0090016 0xc2441a809d10fe))))))))) (q (q (q (q (q (q (q (q (w 0x2c722a9c2ed1a72 0x360e5b58d3903ee 0x96a6c8c6fb13f5 0x170c509470d8e1a) (w 0x1db456b4d938b56 0x365e17187b09b2b 0x80418680b30af9 0x2c0658087d89b33)) (q (w 0x154a6aac6131aa9 0xdec3fd86130ca6 0x23245ae84a3196a 0x253c4a68b831166) (w 0x3126cdc2ed073a 0xbb45ac4d2b9a56 0x23242a9837a96b3 0x1fe44b98971116a))) (q (q (w 0x2d644178b031ad6 0xe7425187d90c26 0x3676328865305da 0xde43fc80b51a81) (w 0x231c5ae830906f6 0x36744b2895f116a 0x194432982ed073a 0x32d45dd8ca89b3f)) (q (w 0x22d44638cf69b43 0x33de65a896512be 0x27126d1ccc91a2d 0x19f46cd8d9d0f96) (w 0x10c2974d9b8946 0x2682021c68b021e 0x128c6cd867d08e6 0x154c0c783229b37)))) (q (q (q (w 0x23044648b5506f6 0x1fec4b98971116a 0x128c3098d911b36 0x36462e982ed073a) (w 0x27ec6cdc59f1841 0x223444080071b3e 0x228c062825b0e26 0x4fc43e887f10ce)) (q (w 0x7dc04e82ad0ca6 0xdec1bc87f90ff6 0x2d545b58d390612 0x22d45d288c716ba) (w 0xe746c8896512be 0x33da003c5d305da 0x2792440c2ed073a 0x23241bd4cf78f7e))) (q (q (w 0x21fc191813f117e 0x367441a8003006a 0x128c309888105da 0x194c1ce87d916b2) (w 0x36463e48bc319ee 0x31412d87330085 0x1cc03a818f030e 0x154c4798867114a)) (q (w 0x34a4417884f10a6 0x2cc04e857d0b1a 0xc241bd837903ee 0x23243388b5516d6) (w 0x25c44bb8875116a 0x2d646c887fb12e6 0x128c3ec85f90c26 0x10e44082ed073a))))) (q (q (q (q (w 0x174c44080071afe 0x5c4684d7f9b46 0x35fe1978d7e9b47 0xde43fc82851159) (w 0x22cc4648b5d16d6 0x22b6176894f129a 0x1f2c6d2c7bf1475 0x1f64309867d115a)) (q (w 0x25f44e9839d0946 0x19443298881135a 0x2746a04da7945e 0xc241bd83790ff2) (w 0x257c45a88c716ba 0x194c3288da712ca 0x26b44e982ed073a 0x1cc12d4da79102))) (q (q (w 0x229443f813f1866 0x2743098853106a 0xdec1bc827703c2 0x23245b583090946) (w 0x25cc4b888b51706 0xe744408da70ff6 0x369e4be89d305da 0x36965178ce91b49)) (q (w 0x369a6d4c331140d 0x8c41f58d7f1b4a 0x24426bfcb8b0ba6 0x232a30dc61b106a) (w 0xdec488c309116a 0x2d6430d816102d2 0xe7425187d909ca 0x64c5ce4b5985da)))) (q (q (q (w 0x2e7c0ae809d1ad6 0xc241bd87f90ff6 0x257c45a88c716ba 0xbb41ce8b5912ca) (w 0x2d664f689951376 0x35fc51983eb065e 0x157c5c585d30462 0x63c051813e9717)) (q (w 0x35c45fb87fa973b 0x25944af8ba516ba 0x1fea5fbc60f0946 0x17fc32684a317be) (w 0x369e0bd81309aff 0x2d744b58d9d0ff5 0x27a448f88b11176 0x22046bf89931372))) (q (q (w 0x36765c5823107d6 0xdec3fd85d50945 0x22ec4638b5d12d6 0x2ae41f5891f1162) (w 0xbb4118839d1b3a 0xfac6bf4d9d9716 0x36b65198a311b57 0x36765c582311b3a)) (q (w 0x3672652c60f1949 0x2e2c1188dad065e 0x28fc4db8d809b3b 0x2e2c6ce8a3f065e) (w 0x1f1452742318462 0x2e2e3df8a48936f 0x6ec2074d9d94aa 0x150a6d7c3971b5b)))))) (q (q (q (q (q (w 0x1d243ec4db189d2 0xe7c26f8b209b67 0x1f6c3eb86850a0a 0x36d63fd83ed07de) (w 0x1f2a6dbc2311a41 0xf846d74db98b3e 0x34f61798d3c9b77 0x8c61188b8b1b6d)) (q (w 0x2e2e1f783ed1605 0xe7c3ec827b06f1 0x36f63fa8b0e9b6f 0x35426adc5271ab5) (w 0x2cd46934d518692 0xca6dfc3490f96 0x354a019c3490402 0x1c9a4a8c68d12a2))) (q (q (w 0x1c045504dc1849a 0x93a6e1ca71102a 0x2d942f9899b0266 0x9cc1cc81fd1652) (w 0x361c18541fd85da 0x93e48088b51056 0x1a3408888751235 0x21d6048808d0116)) (q (w 0x253c5b2c8b318a1 0x164c1a382ed1842 0x20fc6bd4d87817e 0xbb4100830b1172) (w 0x164c05f88751342 0xde245cc9c5068e 0x5641cd8b131b82 0xbb43b28adf1172)))) (q (q (q (w 0x194458181fd0ec6 0x27f44e288cb0ca6 0x21d46c389a11346 0x19241a38593017e) (w 0x1c16176870483fb 0x22e6176839b1855 0xca4d1c9e71b85 0x354c4a788b3108a)) (q (w 0xdc19440338b22 0xfac0198035806a 0xde6a9894d162e 0x29fa422c2ed0b22) (w 0x2c3c67583911a0a 0x2bac55983eb065e 0x194432985d3108a 0x27ec2c88950908b))) (q (q (w 0x21164228091011a 0x33e4191809b18a1 0x345a4fec8b3162e 0x93c5814845908a) (w 0x2054572876b03fa 0xfac587870514fe 0x361c57589a1138a 0xbb42c980bf10ea)) (q (w 0x7f61a386510ca6 0x1d9409f825b0701 0x2c0c550887b113e 0x32bc40a80e3042a) (w 0x29c445c832319ca 0x279c45988c9162e 0xfac587894f129a 0x2a8c2cf8c211aa2))))) (q (q (q (q (w 0x7f455289e11366 0x174c1768845068e 0x266a0fec6510ca6 0x20ac581830b03be) (w 0x33e46728caf017e 0x25345b088b3162e 0xfac5878d0f129e 0x28b42c88ce90f96)) (q (w 0x274c4be89ad1476 0xbb4329865103fa 0xda0fec2311292 0x2b9201bc67d05da) (w 0x359c40a8b030ed6 0x33ac1c8839914fe 0x27141f5832f161e 0x194c01b8aeb1342))) (q (q (w 0x1c044fb40378ca2 0x210420989db102a 0xd246a983eb12b2 0xdc04789fb13fe) (w 0xde33e867f0ba6 0x2c0c127c89f04b5 0x32bc1c08765042a 0x2a841f58b0f19ca)) (q (w 0x2c5c5388133102a 0x25344f385f31192 0xd246a88d53129e 0x2a944f089b31546) (w 0x19242fc82ed006e 0xde33e86510ca6 0x359c1cc883b1a71 0x2054572876b1606)))) (q (q (q (w 0x36f43fc870514fe 0x26844e285f30266 0x17e41768d8715d6 0xd1c32886530c92) (w 0x4445d58d529077 0x2fc41d808b13f6 0x22e1a3867d0cfe 0x354a41dc4e5105d)) (q (w 0x27844d98aa31346 0xdc1a3808b154a 0xde33e86510ca6 0x9e41568d671605) (w 0x232a045c38106f6 0xfac3fc808b1ac6 0x274c33e86510ca6 0x17cc09989ad12fa))) (q (q (w 0x192401b8a3b145a 0x329a01bc5f905da 0xdc4a4408b8736 0x1a3201bc23103fa) (w 0x20540de8abf0a4e 0x214453a8d671112 0xfb41f08b8b0ce2 0x354c6df803312ae)) (q (w 0x2b042c88d871aa2 0x27a45188ac31532 0x194c32889931372 0x8c401b89490c9a) (w 0x2e40c98d408067 0xbb4184837b06f2 0x6f637d8a32806f 0x2b52019c0331a25))))))) (q (q (q (q (q (q (w 0x2ac467287c5042e 0x1d5c6ad8a3883fb 0xe6403488890fde 0x21441c783910736) (w 0x32bc63f80d309d6 0x232458b8671161e 0x25344ab857d0af2 0x281c3e585ad129e)) (q (w 0x25f44d68ce9145e 0x194c17686fb13aa 0x274a1cccc030ca2 0x246048808d12a2) (w 0x17cc2f781330731 0xe6604886490c4e 0x339410b87c515b1 0x354c4a68b1707d6))) (q (q (w 0xe6451e8ab50692 0xfac4fe8b0e8733 0xd246a9894f129a 0x2441cc89b91462) (w 0x1944329864d05da 0x22e176808a8123 0x1fbc0428b13099d 0x34c064838f02a6)) (q (w 0x232463f844d09d6 0x16b44a785790afa 0x33a45178a070f96 0x17bc601837113aa) (w 0x1bec32485f30266 0x2cc5b243998bf2 0xd246a9857d129e 0x339c5188a150b5a)))) (q (q (q (w 0x17e432682ed0732 0x1c4c3bb40918122 0x85c49c88ef0702 0xc8403c80a50146) (w 0x2c3c6578cf90646 0x25344648b1707d6 0xd246a98793129e 0x27244ff8a3d1042)) (q (w 0xcc17682310122 0x1fba048c6510ca6 0x1ec1c784cf1626 0x11342758309010a) (w 0x2cc0b880ad02a6 0x15e42be85f30bde 0x7f203dc6271806 0xe3c02f87ef177a))) (q (q (w 0x2c5c463837b15e2 0x22c409984eb02e2 0x17cc2f785790afa 0xdc4313807b1806) (w 0x1f1455d41fd85da 0x1c041f581fd19ce 0x7f632483490dde 0x2c3c1ccc6d70641)) (q (w 0x22c451a8b1707d6 0x33a4517807b0f8a 0xbb41b881fd1462 0x7f62c6864d0c92) (w 0x2ad43e286ef15b1 0x2440fe84cf947a 0x1bfc51c40918066 0xf840feca29102a))))) (q (q (q (q (w 0xdec1c881fc8a4f 0x16a40998a2b0a4e 0x28bc313807b0be6 0x8c41b886fb1462) (w 0x1934324803305da 0x1f2c4a788b31192 0x311c048834b0b3e 0x1f1410b8ad68123)) (q (w 0x1ec4588b170642 0x192450f832f0b5a 0x7f63268ac11566 0x337c1bd88c911a9) (w 0x25fa293c2ed0722 0x29fc40a8ae50ece 0xfac3fc81fd0a4e 0x2acc31385f30266))) (q (q (w 0x24451d8aeb1582 0x8c41b886490c9a 0xb2019c03305da 0x1c92048c171015a) (w 0x214444446ef895a 0x1c060d385f48dff 0x28a4389c815095d 0x1fec1f082310df6)) (q (w 0xcc4cf84cf0066 0x4dc2f1403386e2 0xce0198d12908b 0x28a440a87c515e9) (w 0x1bec5178ce91a86 0x28ea43ac5d30aaa 0x2054444cae50dee 0x2a424a8ca7f1273)))) (q (q (q (w 0xd046a147038e06 0x174c51d895112ff 0x8c401988750aaa 0x21ac4574875988e) (w 0x4ec15082d1018a 0x1034184827d026e 0xe44612837b06f2 0x2054514834f07c2)) (q (w 0x25cc45a82ed1472 0x25e442089711192 0x8c437d8a310de6 0x2e9443a8d9b0aaa) (w 0x133e267803312e6 0xf84435c39119bd 0x2116300884490eb 0x222440a8cf514fd))) (q (q (w 0x133c5758a3b0462 0x1ec2d487029113 0x7f440a834715ca 0x2acc4bf83eb14fe) (w 0x133c51d8aeb1582 0x155444486490c9a 0x22d4176823106e2 0xd3a03dc03312e6)) (q (w 0x28b42c887cb0e26 0x7f64b98ba50df6 0x28f455285911aa5 0x7f64b98ba503fa) (w 0x8ba1a7c7c51565 0x2bac51d8aa31272 0x8c4019807b03fa 0x8bc1a08950845f)))))) (q (q (q (q (q (w 0x1ec0fe8a3b15d6 0xce68980330462 0x22042aa83eb000d 0x184c456400787d6) (w 0x253c5c184a30fb2 0x352203dc881073a 0x128c51a89650dae 0x1ec3e5867d0f8a)) (q (w 0x1fec5cf8a2f0ca6 0x25f44e983eb0ff2 0x1ee01986fb135a 0x2e0c5a486cd0fb1) (w 0x1ec4b98971116a 0x1ee1998033073a 0x6f20fec2ad08ad 0x338c6c0407b80f6))) (q (q (w 0x1e5668a3b000e 0xde43fc81fd0ff5 0x257c4638b5d06f6 0x2a8c5fb860f0946) (w 0xe74176800707d6 0x219c0624007959a 0x28ec197800683fb 0x17ba003c03300f6)) (q (w 0xe3c18440338e02 0x1fec0998c2280f7 0x174c2aa897f0a4e 0x20344088bcd0c4e) (w 0x309a117c231000e 0x17c042807f1a5a 0x34c0648af102a6 0x15e4275844d0122)))) (q (q (q (w 0x364c2f785f30afa 0x189c60187fb0c92 0xc244c38c4280bf 0xcbc2be80b301a6) (w 0x22d44ee8a0d0b86 0x8bc02f897312fe 0x155417683710ec6 0x8c400388110ba6)) (q (w 0x25fc5e6405f8c4e 0x2044406805f0ff2 0x174c00385550462 0x17e0038d6907d6) (w 0x22e418480b5027d 0x235c42888b510fe 0xe4443a85270ed6 0x26e44f48a75157e))) (q (q (w 0x1fe45cf864d0ca6 0x20441f582ed0ff6 0x2f32117c347101a 0x8bc4bc884110ea) (w 0x8c4003880d1022 0x115e1f087fa845f 0xdc453a864d1295 0x133e11880071022)) (q (w 0x1fec293c7bf19cd 0x133e00384cf07c2 0x22744148d5f04b5 0x7dc380c0c510c6) (w 0x34e40dc82cd013a 0xc245b5837b06f2 0xe441a0840f081a 0x27044ce8a7d07c2))))) (q (q (q (q (w 0x1c0e46482ed157e 0x34ca389c6af1119 0x204453a864d1a8e 0xf841c88d449113) (w 0x21043818889115b 0x25cc4b88979116a 0x2044406822f099e 0x8be2aa80070462)) (q (w 0x2b62267c8db122d 0x206c57387bd0dda 0x1c02f822f0462 0x4ec16687008e07) (w 0x21d420681f7026e 0xc2469c837906f6 0x22d4464884116d6 0x1fec4b9897112f2))) (q (q (w 0x2a041f083910682 0x2694561864d0e06 0x155402f822f1392 0x1efc556405f85da) (w 0x1c063df8a72845f 0x2740ae81f71695 0xc245b5837b06f2 0x235445a88c91a72)) (q (w 0x10343b5876511ae 0xe441a082cf0ff2 0x35d4329870107c2 0x1c0e2e982ed1af2) (w 0x2740fb8d6d1b11 0xdec1bc8d39059a 0x1d04206830916d6 0x29f41f083910682)))) (q (q (q (w 0xbb455089c1133a 0x1f1453942cd916a 0x1c0245cca791113 0x232442082cd115a) (w 0x1c0c4b9897112f2 0x193467a42cd8ba6 0x35d2381cabf14fa 0x15242fd800d0c9a)) (q (w 0x29d44c289af0c9a 0x2c0a006c2ed14e2 0x1d944dc89e918fa 0x7dc0c9864d0ed6) (w 0x1fec3fc8b9f02ba 0xc245b58d3906f6 0x234c45a88c916ba 0xb3c20688d711aa))) (q (q (w 0x341f083910682 0x204440682cd0e06 0x8c402f8d6905da 0x3600384e7000e) (w 0x4b4097817703ad 0xb361a1870480bf 0x227412d87331561 0x34a42a9884b06fe)) (q (w 0xfb42be8c570b1a 0x2cc2fc861307de 0x128c02187d903ee 0x2d245aa83091a72) (w 0x22d45c188c90ce2 0x25244b9897112ee 0xe7417683471b42 0x8c440d8555001a)))))))) (q (q (q (q (q (q (q (w 0x3662167c5d3000e 0x1cfc1768a1d0b86 0x2e0c25187d90bf2 0x25244b98971116a) (w 0x206c006839d059e 0x2512167c0070462 0x2afa381c9711706 0x34167881b1b56)) (q (w 0x2522382c231000e 0x3416787050e06 0x35e41a3893c859f 0x9c18647039036) (w 0x2e245ce4705804a 0xc8c1bd809d01ce 0x22d446088c70612 0x3644440896512be))) (q (q (w 0xbb438183eb065e 0xb3c329864d073a 0xb3e003800d0462 0x1fec4b88b830085) (w 0x15541a383eb1afe 0x170c2fc8d988e07 0x22d45c18a0d0946 0x1fec4b9897112fe)) (q (w 0xbb438183eb1afe 0x367a381c555073a 0x1c146d789db135e 0x25944b588b51082) (w 0xd1c6d0864d073a 0x15541a3804305da 0x347c1bd47338c9a 0x257c45a88c70612)))) (q (q (q (w 0xcbc440804312ca 0x193432983eb0e66 0xbb42aa82cf0e06 0x10e006839d000e) (w 0x128c3ec860f190d 0x1c0e3e289b4859f 0x305a399cbbb0611 0x2eec251473f868e)) (q (w 0x25c45c182ce9103 0x3632167c39d0ff6 0x15344cd813f03ee 0x2c0c452887f00ae) (w 0x22d4382807910a2 0xde4156837b12ca 0x15e176895f118e 0x2d743fc803519ee))) (q (q (w 0x128c4b2895f1182 0x194c3288cc90c1e 0x35fc1ce82ed059e 0x23c48489da859f) (w 0x1fe40c9803500ae 0x21041bd87fb173e 0x25ac46088c716ba 0x183c251896512be)) (q (w 0x35fc167881b1992 0xbb4118804307d6 0x36006839d000e 0x3600684e7000d) (w 0xab45818765049d 0x2e7c3fc81f70326 0x2dac1bd83790ff6 0x22d44648b5d1a72))))) (q (q (q (q (w 0x31e446b88d511a6 0x2b2c1f083910682 0xdc4408880d14ee 0x28cc4f689bb05da) (w 0x10e1ce8bd6806b 0x244202bc8b50611 0x175462b837b0166 0x24f2047c2ed0bf2)) (q (w 0x7a438641f7865e 0x64c3028d0083d3 0x231c4b5837b0946 0xd1c39f88b11176) (w 0x2b2a127c39d05da 0xd45678a3303ee 0x7de0068231000e 0x128c4b288b50b0d))) (q (q (w 0x2d642e98ce7011e 0xf841ce855519ea 0x61c2a9408f8682 0xdec20786050c2e) (w 0x23244208d270946 0x25c44bc88b51706 0xd041ce82ed12e6 0x128c3028996859f)) (q (w 0x6fa2a9c9ed1376 0x103c0c985d58dfe 0x231c4208d2706f6 0x25944af896b116a) (w 0x1fe46b5824f0aa6 0x2a6c16787fb173e 0x29dc1f08341011e 0x2b3c1ce81f71036)))) (q (q (q (w 0x26544f68a33006a 0x8c4003800d1376 0x189c2be400785da 0xd62d6857c801b) (w 0x15e2047c09b01cd 0x15242b341f78b52 0x93e0dd80c48463 0x15f2167c849109d)) (q (w 0x19ac34445538bf2 0x1bfe003855e8cd7 0x1602382c3e11b59 0x1bfc690470d8122) (w 0x212627584688e7f 0x24262bc88ad889a 0x293a488c1bb0825 0x1d143ec49398dca))) (q (q (w 0xe843ed4745873e 0x36ea4a2c615127b 0x20f4512434d869a 0x2b9237fc6ff0e7e) (w 0x29fa39fc6f70df6 0x363241ec3490682 0x23ba1cdc2ed0736 0x18c42be49518d6e)) (q (w 0xfb43b587f892fb 0x1cfc2578a3a87db 0x113c28a8484895f 0x1dae30e857c8e7f) (w 0xc8a4bfcd6f095d 0xd0c60b498781ce 0x265e0e886a6932b 0x139a4cec83f111d)))))) (q (q (q (q (q (w 0x312257c4af12fe 0x25aa273c13b026e 0x182c69d497f919a 0x1ae4446499f8c12) (w 0x26960b0861a9347 0x26ce0f0827704b5 0x2fc6108b350611 0x2ac01649b98b32)) (q (w 0x27562a485e29393 0x1fda4eec53f0d59 0x168455949e78caa 0x27fe29c8bec93fb) (w 0xf2578c6551789 0x7da59ac0170032 0x1242534b5988ce 0x2d4178830896cb))) (q (q (w 0xc8c15783249713 0x2eee0d180f09757 0x2f3635a82ef11dd 0x2c6a5ebc3ad1b65) (w 0xbbc4464b1b83f6 0x136422f4bed8d6a 0x2fde0d081d288bf 0x2442f9890b0be9)) (q (w 0xc1a485c76b0c3a 0x27e45854c038f6a 0x32da4fcc3e505d6 0x305e1c3838b057e) (w 0xaa615481e304b1 0x308e1c3828d0719 0xe1c1c6828d07b1 0x2a0c1ee8a6c9857)))) (q (q (q (w 0x3146147838a9887 0x2b6c63cc6eb147d 0x321e47788be98fb 0x122a653c5410d59) (w 0x15042544cb78896 0x15242fd882a99bf 0xf0c27c806899d7 0x189c3f687e90782)) (q (w 0x321c19149919322 0xf445a34cf587ba 0x2d1e3f587e9079e 0x33de1e783d100d1) (w 0x340603280630ebd 0xd7c682c0d50631 0x344e2d3857c9a1f 0x1f863a483a90fc1))) (q (q (w 0x17d268bc1a103ad 0x222c4af4d1f8a2e 0x117422c8b1c9a43 0x23fe47f86869a5b) (w 0x75a699c74b0e49 0x676098812d033a 0x34e601086e50075 0x350635986b51051)) (q (w 0x224e67688930409 0x92a6a1c6e70075 0x1b442b74d4585ca 0x1b142b34d478616) (w 0xc2a362cb6111de 0x1b143eb45658aca 0xf9419046c59706 0x354613587269a93))))) (q (q (q (q (w 0x354e1f88caf0ff1 0x356e10183a3060d 0x32aa6b1c34b1371 0xf7c3a04d6787de) (w 0x1d061d9838487bf 0x25326b5c6e50041 0x350c4684d6d9116 0x20d446783b09a87)) (q (w 0x234437980208763 0x233e5c28d708043 0xe1a468c441096d 0x1fec2f183db0266) (w 0x1b0c1854d6f8c9a 0x15ac367830a9aeb 0x223c3dc883f1176 0xfcc07283229aff))) (q (q (w 0xc8c0ca87fa9b03 0x1dbc42b43f387e6 0x362639987d89b0f 0x30626c6c81b0fa5) (w 0x183c18488b512ca 0x254a6c8c3a7017e 0x20c26ccc7fb173e 0x1d943fc4d9f88b2)) (q (w 0xcb41ee8c289b43 0x1f2c5d1840e9853 0x33c61d28cf09747 0x8b46d9c3a70819) (w 0x36f61638400845b 0x1f2a6dfc26b0e59 0x1f146a14dc18b2a 0x446a1c8fb0f7e)))) (q (q (q (w 0x3062007c00f0026 0x16b42bf40118c1e 0x370e30784a28027 0xc1c13ec27d0819) (w 0x18142b44dc58746 0x18143ed4dc78a92 0x372e22c85669b93 0x14ba6e6c3bf0639)) (q (w 0x23ba281c68d0a06 0x10326e7c2f70a9a 0x77c18342a38546 0xabc15141df83ca) (w 0xa8e5c188d483cb 0x62e0c5818d0ff5 0x6362f7851f0e49 0x183c6c887b71055))) (q (q (w 0x36463b18726855f 0x1eaa6e8c5390f4d 0x1fe26e9c5230596 0x2ec1874dd58eda) (w 0x2f40b64dd7875e 0x80c187416d836e 0x1e5c35443a38746 0x1e263c48d509bb3)) (q (w 0x3632440c8811691 0xbbc1854ddb8b8a 0x7e458e4ddd83f6 0x1de437141f983fe) (w 0x117422c8b1a83ff 0x377e40487e89637 0x83a6f0c17f0631 0x378e18c831d06ba))))))) (q (q (q (q (q (q (w 0x5d40aa4de582fe 0x37a60bd81d49bcf 0x37ae1e4817b0fd9 0x9ba6f6c4fb0eb9) (w 0x204c3f44def8516 0x13ac2664df18c62 0x37d62e0812a9be7 0x13a6fbc4f908d1)) (q (w 0x112027c03b0dd2 0xe8c0888bfd108e 0x44605f81bb1bba 0x2c4a423c00f164d) (w 0x3c5924b13801e 0x1a60078068964b 0x3002593c00f1651 0x3c5b34b29801e))) (q (q (w 0x2e1e0078b8696cf 0x302a5dec00f1779 0x3c6074bfd801e 0x302e0078c6c9803) (w 0x1d6a607c00f1979 0x3c63a475b801e 0x31d60078c7698db 0x25263bc00f19b5)) (q (w 0x3c0204095801e 0xfe007803e8083 0x1fa01ec00f0079 0x3c02e407f801e) (w 0x25be007896e80bb 0x2eb2040c00f0101 0x3c4c54bad801e 0x32f60078d189317)))) (q (q (q (w 0xffa66dc00f1a21 0x3c68343ff801e 0x2cd60078b349a0f 0x264267bc00f19ed) (w 0x3c5a34991801e 0x2d1e0be802c801f 0x34460dc86110d0d 0x3466175832d0641)) (q (w 0x23ae25c88eb10fd 0x20c268fcd1f0be5 0x1ab26fccdcf05ea 0x2c0a6fdc541103e) (w 0x1fe45cf818b054e 0x1f2c340840e9bfb 0x25944b58ba51082 0x19fc33e8ba29bff))) (q (q (w 0x2e8e6ff87db0cfb 0x37fe40a82e50f61 0x1a1c29281631641 0x1a8a0b1cd550d0a) (w 0x1fb26aac5410b72 0x2ef2700cb1307a2 0x380e3f687e90786 0x31b45de83c10fd5)) (q (w 0x318a702ce030c6e 0x6040344c638a9e 0x22444bb4e0789f6 0x1b1c477489193aa) (w 0xd741af804a9c13 0x60414680689c17 0x212a706c387071a 0x1f5c3ed87430742))))) (q (q (q (q (w 0x1d0e14d80688743 0x383e1dd83bd00d1 0x5f43a14e11862e 0x1caa3a1c31b062e) (w 0x2bfc4244e1384da 0x2bfe1df83849093 0x12aa70ac2e50f51 0x91270bc4a9196e)) (q (w 0x3542be4e198442 0x4c405580f69c37 0x5442fa4131825e 0x387e151840e9c3b) (w 0x1fda710c8f30a5d 0xe2a711c5e10e12 0x2fc5e74e2582a2 0x302a4dcc34b1372))) (q (q (w 0x17ba5e7c31b0156 0x1d9442d4e278996 0x38ae1cb87d89c53 0x1f6a716c7750ff1) (w 0x38c61d58e2f8c32 0x20ba719c01b02a5 0xc2271ac60b0c12 0x38e61d38e3785d6)) (q (w 0x121a71dc74b0fd1 0x19345ee444f889e 0x9240f68210890f 0x2f842434e3d8496) (w 0xd0c1574e3f8bfe 0x390613f82d0855f 0x390e27284df0d19 0x1f5a722c44b08d5)))) (q (q (q (w 0x2ecc3fc4e478c1e 0x392e00e802c9c93 0x12aa087c0e5021d 0xa941684e4d88d6) (w 0x332a152c40f082a 0x393e1ad85c101aa 0xc7261cc3dd1871 0x9b43934e5181aa)) (q (w 0x39560f7820e9ca7 0x346272bc81b1a69 0xe743ec4e5987ca 0x3541ad831a9cb7) (w 0x2f163288bc49cbb 0x397e05f83310611 0x1f5a730c39d1b11 0xb2467c60f119e))) (q (q (w 0x17fc342402d8036 0x6d46174e638c9a 0x16d619685b4985f 0xfac6724e65874e) (w 0x39a61dc87ec9ccf 0x2ed265ec0171979 0x6401d4bb593a2 0xee4e88017002a)) (q (w 0x37ba5ddc0af1775 0x14542274def83de 0x145615e8954889f 0xb4a0f4c27b03d1) (w 0x110422f427b8f76 0x25562d3897c88bf 0x35824b1c51f12c5 0xcb44fc4d619332)))))) (q (q (q (q (q (w 0x1e3f9800693f3 0x7e258dc0271635 0x16644dc41f9804e 0x37e63da8df89373) (w 0x18f631e80650c81 0x19063c580870f19 0x1e2e4e8817100d1 0x28d2003c2fd000d)) (q (w 0x274465e478d8dee 0x922735c2c5197b 0x1241254e6d8092 0x39c63758a2e9cdf) (w 0x11aa166c2cd1441 0x39ce25384a909e2 0x1bac51e4e758916 0x39e62e284a09cef))) (q (q (w 0x20aa73dc17d07b1 0x23fe2c981bb11fe 0x17bc0ba84f70c8d 0xba273ecc110bee) (w 0x2a2a73fc50f09d2 0x2ae2740c6e50dea 0x32966528a9b0c0a 0x2cd64e880151669)) (q (w 0x2a3a49cc93914a5 0x36ba741c6e90dca 0x54a742c33707ba 0x18c3234e87815e) (w 0x3a2e1008a269d13 0x3a3653386e514c5 0x2902747cd210fad 0x1ba45224e9185e6)))) (q (q (q (w 0x12a422580309d27 0xd941b1804b0956 0x15042e28d8d0d46 0x142c60a4e9593a2) (w 0x1fec3fb85e10566 0x115a74bcb5d11b6 0x3a6e7158e9997be 0xe1274ec2dd0f51)) (q (w 0x146c5da4e9f852e 0x278e4f18c1c9d43 0x3a8e47789711001 0x8841234ea587d6) (w 0x216c5ef8e2a9d4f 0x73c60787ac9d53 0xb9a755c9d10d32 0x1b945294ead8512))) (q (q (w 0x1f5c5ef8bdc9d5f 0x3ace074807e9d63 0x3ad61f582f30651 0x36c275bc971161d) (w 0x3a4c527450f8a1e 0x3ae61b38cca9b63 0x12a75dc27505a1 0x385c75ec9d1047e)) (q (w 0x3be077807e9d7f 0x14fc6368b670fe1 0x27443d487a705c6 0x3b0e37c8a449d83) (w 0x293a762c1ad0d51 0x1bcc5294ec78dce 0x3b2e0e886aa9d93 0x3852766cec914a9))))) (q (q (q (q (w 0x1db45284ecf903e 0x3b4e0a4838a9da3 0x1f5a76ac1a50be5 0x6b476a4ed78c0a) (w 0x1a9c3cf86a49dab 0x3a1e0d18e869db3 0x1a431181430be5 0x9c276dc9d10986)) (q (w 0x363276ec01f098e 0x204466d4edf86c6 0x38043f44cdb93a2 0x33dc6834e0193a2) (w 0x3b864e8862b0c5a 0x21ba771c2bf04dd 0xb04137486590ca 0x17d2772c72b0e4a))) (q (q (w 0x18cc0344ee78c4a 0x11a2774c9d10c5e 0x3bae2be85810b72 0x11ac776c0670421) (w 0x32fa777c01d0036 0x2ac0784cbf835a 0x3a1e0ba8e8681e3 0x1c9a6ecc7951bb1)) (q (w 0x3072778c9d11626 0xa8c7154ef38c1e 0x6041ea4ef59b76 0x383a77cc2971def) (w 0x646d14e0f93a2 0xa6418e4da393a2 0x274467b87eb1df7 0x3bfe14b82109dfb)))) (q (q (q (w 0x2744314862500d1 0x3c0e3a587289e03 0x3c163c1847d0dc5 0x3c1e2a5854d160d) (w 0xe2c1c281a51bcd 0x3c2614383b09bcf 0x2c4a423c9d1108d 0x27445924b1393a2)) (q (w 0x1a64e88068964b 0x12a023c9d1008d 0x2744593404b93a2 0x2ca64e88b28964f) (w 0x2e1a5b3c9d116cd 0x27445de4b8793a2 0x2ff64e88bfc977b 0x306a600c9d11801))) (q (q (w 0x27446074c1b93a2 0x1d6e4e8875a981f 0x31d2636c9d118d9 0x274463b4c7593a2) (w 0x664e8801898ef 0x5a00ac9d10029 0x27444b7401793a2 0x2eb64e88bac92df)) (w 0xffa4c5c9d11315 0x274468343ff93a2 0x33de4e88cf69a0f 0x4c8c9d11321)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1008898684031033397),(5,1801489334609272867),(6,1139531116745236628),(7,9445872506200609169552),(8,14020088499304699273269),(9,968391031027605652),(10,113261375897747),(11,113261375938718),(12,113262785314974),(16,1117024662003662994),(21,106663500726409),(22,810737553594581141),(23,12080996517),(24,121510263562434),(25,120960977551519),(26,990910129816936596),(27,1925044882429983957060518835195988198909772343714011807750),(28,1468216364308684866),(29,1035941175671111782),(30,106663500767378),(31,106663836401810),(32,109414427410578),(33,1711436585461309493),(34,145140367032329),(35,13423018121),(37,11275534473),(38,13423149193),(39,1035937878478438546),(43,15532428756830967447572),(45,15089778950057228369924),(46,8781708647608557986005),(47,554662426678488026637833257096),(48,9150544432846100299925),(52,13691617436),(60,14942214005766452543494),(61,11364045560524539576340),(62,229256563884124),(63,106663500832914),(64,106664373272722),(68,1144020968852832382),(69,11363613216609780801565),(71,1252017190694215701),(72,98966449619093),(73,1117015867252736089),(74,1153060609002537121),(75,1080961229026328744),(76,1067476271016558792),(97,10182836931263069331474),(98,10182981046451145187346),(108,1080978823360118984),(109,954848893111279762),(110,954862087519248530),(111,954862087519273109),(115,1252017190694215698),(119,968380583385489559),(120,86871620378773),(121,117657945956498),(122,122609909039255),(123,117658348609682),(135,84628054252200188509888520),(136,2084424434117169740660388473114644036761573517908445806596),(152,65289890294403826093072520),(177,263409090149580398795993841135296989075763166640652292),(182,1072083882451229714027357880345),(196,1270046982970499095),(197,210015244001311),(198,8707921669664318021834),(204,130869688240410236721250326),(206,554662426678488025538321612936),(222,123156577591392),(223,10625756950164884652056),(233,864779649745649816),(234,1008894837821505688),(235,1008911880453079196),(236,1008911880453079192),(237,1008911880453062808),(239,11363464596172608692259),(242,11806208974138999431207),(244,1342132618984276011),(245,128451984121095870547787811),(251,990910129817329860),(252,188186834760201105790816354310),(254,14647093112288856678418),(255,1085496718316322982),(258,10773132750418941878306),(263,94569275629730),(264,98967590576290),(270,10847144907794660253730),(275,126455515512999),(276,126455515504802),(278,6490680577825688097965428208623653),(279,16711991398),(280,12544200351321898524740),(295,683372221236001323004608028690),(317,2039934),(318,96716463925156082222473253),(337,3121473),(338,6491123774564741343056225133461536),(340,1342104577746755623),(343,102763306790157804699557913),(358,5111543591372443161683787342372917),(359,9777116656828877504516),(360,11216124826914795126824),(361,17047691390),(371,864788446912544936),(372,1080987069898670284),(422,792320013149539043741066928153),(423,16644890744),(460,11437481281887570165810),(461,11363577187812560371741),(464,7870515798429806254981881165643780),(465,11363487114170745593876),(472,1541621604640814286542195166150660),(495,96717644530287048760139807),(502,1720444884227678255),(505,14094708658021329158175),(510,139650863194298),(511,1153060607727730907),(548,127243058445614023782727747),(551,126457461932231),(555,1720444882952659003),(559,1459212463790161989),(564,112163609419970),(565,116561924366530),(566,116561924391109),(569,66526359494661),(575,4464548966684787482649),(578,963883583378350274),(579,1720444883154198593),(580,1035945575462789314),(581,1035945575865442498),(593,1711436584052023349),(599,1966248),(615,2892123),(621,7343049350197241128486661276581930),(627,83419239239165634297397269),(641,58492846981491014125376546817803092000),(642,115465402853035462873514063),(647,123159329726664),(650,102266125508775),(659,1144051209583935583),(660,109962438058024),(661,17046683768),(662,106389641527148872808865817),(663,12396716465226540220488),(673,1008921229322191048),(674,1121502422638174372),(675,1139547610761666747),(681,118761551200349),(687,17047027838),(690,762599174861357561160967536676),(707,1387144423317872681),(730,1387144423384981540),(746,1947304454500553425822304321011718),(781,1947341606001797778061369811271684),(798,1135030266232520916),(800,1144046262788374758),(818,14056914439506498437162),(821,14056855885013754445856),(823,1144037465621479638),(824,3514721),(825,9371954918370892693679),(826,628946084214071732560241180846),(830,299610809463487925791524094008),(839,37782510954696409776357408),(861,1896074272699867186),(866,126035128795223068785655858),(876,13208440772759499882534),(887,130857723322443),(895,1144037462735388731),(896,16711680064),(897,1892359),(898,792320012116377257676477235225),(902,8117526766917053014168),(904,14130620340011451170884),(905,231454110531634),(921,14056689230934203318292),(927,117661368910023),(928,869299194237984938),(929,8744675526429528850576),(930,1711436585461309485),(940,138554573168874),(941,1071985916682657962),(949,1013430327178862740),(964,1062978720179380399),(965,112161730027669),(966,126455112409190),(988,237501088940082),(1008,1711436584052072493),(1022,14093884489946221781051),(1025,14130642861308592717856),(1044,14351864145614343290884),(1045,102762273749971679968665625),(1046,14499438098204019703812),(1047,14499483139698522718212),(1048,14647012050793696116740),(1049,14794586003383372529668),(1050,14794631044877875544068),(1051,15089787958356128956422),(1052,14610172612439680614406),(1053,118780983586204341577580548),(1054,1116998264529788969),(1055,3514709),(1056,3547457),(1057,11363487115820214427668),(1058,104575662488404121520398365),(1059,1139541013624758459),(1060,8781713157804047007941),(1061,14315015698961427202052),(1062,4237314471934653280185028529401894961879760900),(1063,14610163604140780027908),(1064,14794640053176776130566),(1065,14942204997467551956996),(1066,130869835760325128897200163),(1067,14351918195407746891782),(1068,116561655308372),(1069,1720444884026400827),(1070,127243058301481241373081635),(1071,126034132481866612198375459),(1072,5),(1074,2285845),(1075,3252501),(1077,96717644530288698228908057),(1078,3186967),(1080,3252503),(1082,96718751479049958145302553),(1083,3514649),(1084,3186971),(1085,3219739),(1088,4612100382032457539620),(1089,233103042428978),(1091,16912449656),(1092,15503720512),(1093,227055728476210),(1094,231453774987314),(1095,235302065684530),(1096,14130629349410131845146),(1097,1724210330074572507794143667339268),(1098,3252517),(1100,3252519),(1101,1711436584052072507),(1102,3186987),(1103,3219755),(1105,3285291),(1110,13624737989),(1113,3416373),(1114,3449141),(1116,12885737536),(1117,3547445),(1118,2629943),(1120,3449143),(1121,3547447),(1123,3383611),(1124,3416379),(1126,3547451),(1127,4612231013362437890104),(1128,12175256455500821782597),(1132,14130498728526183071776),(1133,3383643),(1134,3416411),(1135,2711877),(1138,3187019),(1139,3219787),(1141,10441334570166161858626),(1142,128654940856372),(1143,229254751731762),(1148,3252569),(1149,117660764618898),(1151,240188780772708477731258933273),(1152,3449173),(1153,210564597612600),(1155,130857655943341),(1156,990910679573160136),(1157,581899828622128851009372848280),(1159,828761848514101396),(1160,96717644530288698027540505),(1161,118761551593629),(1166,71335294308875746953150634),(1167,11363757331797856657449),(1169,3416421),(1170,3449189),(1171,3481957),(1172,3449191),(1173,210022760964158),(1174,3416427),(1176,3481963),(1179,9298240007917838893258),(1180,131956831846452),(1182,1711436584052023325),(1183,76171182144862936817508547),(1184,1117015866313211993),(1185,1071986469458288813),(1186,1711436584387567645),(1187,76775645059171102991573206),(1188,210015244501051),(1189,1720480623255085150),(1192,1878059875398467634),(1193,237713202851774099552966148102),(1194,1139534415213011092),(1197,1035950524204638402),(1198,106389051217826614904102937),(1200,4612231013361833705528),(1201,1058468521871622306),(1206,9445872513348911407290),(1207,1085498367852232860),(1214,1139534415280119956),(1215,3121467),(1219,767606846989047481374020403218),(1221,8892402629444485013660),(1224,9445872513348911407301),(1226,93090424349585941761245209),(1227,77379554490089514531823769),(1229,14499523693536048365572),(1230,187473309876274),(1231,172884213469760300553041749172905796747268),(1233,1896072073475285042),(1234,1947341606001797778061369744162820),(1236,131403384914083),(1240,3137851),(1241,1342130966160039973),(1243,118209580417076),(1244,102763159162152673310318617),(1247,959372835851509917),(1249,72846562344929316084162736),(1251,15436791929),(1252,810733705035440277),(1253,900818887225417780),(1254,14362673273),(1256,145),(1258,12765570287955625025562),(1259,9445602263833278414911),(1260,3137895),(1262,77380144799410672119685280),(1263,1896049531741945878),(1265,4686036005155968368732),(1267,1720444884026613839),(1269,3137847),(1271,8634085102639039438944),(1273,4686036005156035477596),(1274,36573400640615597048528916),(1276,4686036004053637832726),(1278,1117010361305341977),(1279,77380144799410672119767247),(1280,4686035995257544810518),(1282,1711489362824798267),(1400,1720444883556851791),(1401,1117015867253227609),(1402,16644964582),(1403,136355549855864),(1404,105565196853305),(1405,864794493554991161),(1406,1008923977697927257),(1407,1139515171880214698),(1408,196271215050812),(1409,14462598659850004201478),(1410,1582191371073917402547305542893572),(1411,255039224581416696507137130500),(1412,986402131136774339),(1413,1711436585125814325),(1414,1711436585461358645),(1415,210015244632123),(1416,869299194237984922),(1417,139104127639708),(1418,2761035),(1419,3383607),(1420,3088695),(1421,210470662604424519479910858758),(1422,1541626551262151142884897198227460),(1423,1062978719374139562),(1424,1582216129875072045039775274549252),(1425,1148557008972775612),(1426,1071985916615409820),(1427,139103053766828),(1428,139104395944129),(1429,2089200),(1430,1071985918763180234),(1431,999920078253678739),(1432,8117553784117240520858),(1433,12544457057050414456914),(1434,113261375897751),(1435,111063963557957),(1436,140754468577483),(1437,1630363545428901930),(1438,4612181473215237333045),(1439,1630371791967707210),(1440,1085496718316355754),(1441,1071985917487964323),(1442,14130498728526183047193),(1443,851279295821291666),(1444,11363757331797856657444),(1445,17614096474918247351157474233877225490),(1446,1153060608667033781),(1447,4685896368825085345830),(1448,1531273906991308805),(1449,4685968424769855832102),(1450,1387139475112869893),(1451,1387141124581662725),(1452,990910129817362633),(1453,1711436584387829820),(1454,3383679),(1455,3137913),(1456,3416405),(1457,2793781),(1458,7969898772232433639577),(1459,139101912703165),(1460,169882667384888),(1461,11363464597822077575204),(1462,72844901930781155104465056),(1463,8892199939422498898056),(1464,9187564022331767832712),(1465,1058467972921188506),(1466,9187383865151929393302),(1467,227057674862654),(1468,77380144655277889508679840),(1469,1720444883154198590),(1470,1148524020402397338),(1471,1400655222199984169),(1472,3137845),(1473,3416445),(1474,3121529),(1475,139104395894977),(1476,11363464596172608577555),(1477,118479416146543790858043398),(1478,990910679573176515),(1479,1058466323385409690),(1480,9445881516151260635312),(1481,169881123831858),(1482,1139515171880214682),(1483,77380144655278989221634208),(1484,169883070087230),(1485,38387859321729511548502072),(1486,1270064574820999191),(1487,210015244378174),(1488,1144036913785069742),(1489,309521583406484639259858272312),(1490,3449209),(1491,990910679573176521),(1492,1013428677710029001),(1493,1396146674166259734),(1494,1071985916682657955),(1495,115465402853035462605004832),(1496,11843079942089057124372),(1497,210564866080828),(1498,113262516822174),(1499,3137889),(1500,194072326029406),(1501,10403119255),(1502,139104396091548),(1503,9445872508950126633136),(1504,169882935853116),(1505,983045),(1506,1720444883556900943),(1507,1153060607593291957),(1508,1139540462862295221),(1509,1387139475112755220),(1510,229253677752355),(1511,7822248249101095469207),(1512,94905288805022433649508378),(1513,869297544769216676),(1514,77380144655278989020307616),(1515,208915598319661),(1516,851281496790900884),(1517,1153058408301502617),(1518,210015244501057),(1519,3137917),(1520,210564866211932),(1521,210015244632129),(1522,6789190041979644567688),(1523,206716306915393),(1524,1153054011597389999),(1525,9445818464105330499753),(1526,231452701007907),(1527,1139516820946329748),(1528,77379554490082916455153817),(1529,68010047216050380687458440),(1530,1153054009651191984),(1531,1004408280825692312),(1532,13423149159),(1533,15436677288),(1534,1067481769648562348),(1535,1153060607593291933),(1536,1153060609002741948),(1537,11363640238757300838436),(1538,15436791921),(1539,9445818460257039810735),(1540,116559507824724),(1541,7822248249101095469202),(1542,1117025214779031651),(1543,132507057873052),(1544,14228742341),(1545,470968576149796767899684002923542193684484),(1546,2271904730338006148787891343589382),(1547,8744810636617775857818),(1548,1711436584052072501),(1549,1139543212782231701),(1550,208915598762076),(1551,9445602257235134111805),(1552,1693419986250801177),(1553,104466155413658),(1554,11363739320698083385380),(1555,128656686538949),(1556,1441187618846318624),(1557,76169411041232688092774554),(1558,1396149973103845398),(1559,16118471665027722502496899308154044420),(1560,14130485216627722174490),(1561,208915598762044),(1562,13355938164155175510058),(1563,128657827389637),(1564,1396151622572638230),(1565,36573252940546272940818452),(1566,1148557009375559868),(1567,15705358435),(1568,1153060607929049276),(1569,1144019870951653439),(1570,210019539738718),(1571,138555109474428),(1572,1085497266528452719),(1573,12544222869869992517705),(1574,2089080),(1575,106389051217826615440973849),(1576,1067456478330593434),(1577,208919893876828),(1578,14362935399),(1579,1121517267924459668),(1580,106389641527148872808964169),(1581,1693419986049572889),(1582,93090424309049696622772249),(1583,106389051217826615239647257),(1584,7084401006900703273116),(1585,14647124667723489001476),(1586,1396151622572638246),(1587,1396151622572515366),(1588,1153058407294771353),(1589,8633941019887496151101),(1590,139103322218668),(1591,923343489412317364),(1592,38387859321730061505667097),(1593,38387859321729511347200025),(1594,139103053717676),(1595,9335137974922652352688),(1596,139649252048999),(1597,15495828025202067570717),(1598,139653413142654),(1599,1414200106009714714),(1600,126458065264724),(1601,1085498367852257482),(1602,8892402623947866644656),(1603,170980635459634),(1604,123156108107928),(1605,1720444883825385566),(1606,1711436585126076507),(1607,96718677547956825963823152),(1608,855787295844130979),(1609,60755311598650549368701076),(1610,11806479192865622130736),(1611,1004421478052601992),(1612,1153060608667033787),(1613,1058450378654703791),(1614,1396146674166276143),(1615,77379480572492335677833375),(1616,1153054011731583152),(1617,77380144848953016866701473),(1618,1008926177526521949),(1619,77380144799410672119652512),(1620,93091900048575593386844185),(1621,1720444883153960991),(1622,210015244525599),(1623,1396176911138701359),(1624,77378373754336014710841499),(1625,1711436584051974173),(1626,1711436584387518493),(1627,1035945575865442501),(1628,1071986469458534605),(1629,1058450378654703789),(1630,113261375971486),(1631,122608164495519),(1632,15436775508),(1633,15503884372),(1634,15532428756830967447588),(1635,8744815157811736830106),(1636,16711843924),(1637,65289410679062857581273236),(1638,209465085984824),(1639,1736788),(1640,7969930299079226892441),(1641,1153054011597381808),(1642,1153054010724966576),(1643,77378373745326615895974041),(1644,1153060609002922172),(1645,1139547610694770881),(1646,65289410679062857581273238),(1647,8892344072204908544136),(1648,8633891473697612832933),(1649,9150593986731625611357),(1650,1396149973305196582),(1651,1144037465285902431),(1652,98967321780281),(1653,12544222869319833788441),(1654,14351949740946371952644),(1655,1071986469458256035),(1656,93090424349583742737989661),(1657,102265856663610),(1658,29621708139352918277373974),(1659,139101912670389),(1660,421968579602586680978829017893690633486342),(1661,4685954936513512489010),(1662,15436791907),(1663,1878127502812659762),(1664,138554371817629),(1665,12544200349672429731917),(1666,959370087072440473),(1667,1153060608599883932),(1668,16711860326),(1669,16711860323),(1670,1541621599501957116888347532460036),(1671,1121513417821560985),(1672,106389051217824416216391709),(1673,1013430876867567764),(1674,1878054926186668085),(1675,1008928924963709084),(1676,1396151622773940262),(1677,126455112474726),(1678,136354878259302),(1679,120960977592474),(1680,209463542431794),(1681,136351924568105),(1682,77379480572492335946268831),(1683,11363577187812761837597),(1684,1585320401457315857),(1685,1703910586891928834940339568640004),(1686,1724175665335251888982071854546948),(1687,123875410563966681466545386598760192196612),(1688,572011035054719035),(1689,1139543212849717450),(1690,1153058408301600921),(1691,139654687866982),(1692,1080990367426560146),(1693,21103076649220553042591711637287256068),(1694,1396185707433099286),(1695,2318613),(1696,1751954682080706564),(1697,13020446866),(1698,8892199939422498881672),(1699,56498437072915586417976205945428394004),(1700,11437553318590484463654),(1701,3137857),(1702,10293580449398241935364),(1703,15827743316089871466576),(1704,1071986469458370735),(1705,14094708658021329158191),(1706,77380144799411771899814089),(1707,106389051217826065685258313),(1708,93089686452799196591702036),(1709,11363487114170745634861),(1710,1878054926790713394),(1711,1878059874593038386),(1712,569483248557709473859642834972),(1713,4464494904794943995929),(1714,1720444884228038715),(1715,1720444883153936415),(1716,16913473660),(1717,1080970574069645415),(1718,207264519176242),(1719,7748737179928536761279703933476946),(1720,1693419986855043128),(1721,136355146301539),(1722,11363640236558076231700),(1723,15705227363),(1724,16712073328),(1725,31057991499217333532818073915550196949525066727428),(1726,122060556427291),(1727,242662847204281874212022796308),(1728,11437553313642279329817),(1729,28134754036781940612997284530088870303296359809028),(1730,12544200349672429494291),(1731,963155738054457713162245505030),(1732,37782916629923850497703956),(1733,2039815),(1734,1121528812863496376),(1735,10441199443482421362692),(1736,129758144053359),(1737,136903762026520),(1738,9150620958301275152491),(1739,9445818463005819019437),(1740,7748194934382456952470509958856710),(1741,1693419986854780953),(1742,12080578612),(1743,119989023854011543407607812),(1744,1720444884228071486),(1745,9150512897751291936888),(1746,98967321255976),(1747,66801121355896757796634760),(1748,756688304107593768),(1749,4686035998008068759605),(1750,96717644530288698296041497),(1751,792319407653467451461401509913),(1752,126457260441652),(1753,96718677547956825762471984),(1754,285881050824717964453197402117884972673210799628533764),(1755,114859537981652103437107245),(1756,1693419986854805529),(1757,792320013149539043741067051033),(1758,1144045709878091934),(1759,1071985917487964335),(1760,1693419986049638456),(1761,14020088499304699224117),(1762,792374714829109685930913316909),(1763,12544348970109601751060),(1764,1711436583985127484),(1765,12544200349672429731907),(1766,1139513522209980564),(1767,229254751756307),(1768,9445818464107209957583),(1769,1085498367918350385),(1770,1720444883825385534),(1771,93091900048575592447320089),(1772,72846599242925462586622112),(1773,9187564039926101582008),(1774,1387139475112747028),(1775,1148557009039925468),(1776,995398884091404445),(1777,9187325324954648723604),(1778,75263786578667493039292573),(1779,8154442768665032343698),(1780,1008927823371681944),(1781,9445872482560035266717),(1782,1080994218402095276),(1783,102266259726501),(1784,1139543212715417813),(1785,981897982089142466),(1786,64382716206256697879199880),(1787,130305551278274),(1788,126045163792461872479911940),(1789,72846082657525255842046112),(1790,970660447901263577446470516742),(1791,9335137998563561709737),(1792,1153060608600146101),(1793,9445872508950931792016),(1794,9445872508951267336336),(1795,1067474620406661264),(1796,1878060973500547109),(1797,1121498024188706953),(1798,8154379719369760653456),(1799,112162871140533),(1800,7527113856371033145488),(1801,1062978718233223331),(1802,9445818464107209695401),(1803,69521204585165703364550792),(1804,8523188488507969790088),(1805,990910679572979865),(1806,990912328102273171),(1807,14056711752231344865312),(1808,14462751801482010001480),(1809,7748737161489540230007468514304082),(1810,986391685037899923),(1811,1058467972988494019),(1812,14093884491596361637947),(1813,1711436585125814331),(1814,1720444883556614191),(1815,1711436583582269469),(1816,1711436583582310429),(1817,837759151493054619),(1818,118781573882040539880226820),(1819,1387141674337476628),(1820,11363757335096391540756),(1821,1153060609002922204),(1822,6789212563826609037448),(1823,4686036004055785627713),(1824,11216124833512066236456),(1825,12986998773583127879712),(1826,116561924382917),(1827,1711436585126076501),(1828,4686036005154961473596),(1829,878300893853974677),(1830,65289816615538114453586056),(1831,7859218298442515480729),(1832,959370086870974617),(1833,1071986469458370723),(1834,94569476980901),(1835,1121528812863496345),(1836,1396185707835727910),(1837,1711436585125765173),(1838,959366237774971033),(1839,11363577188362316300313),(1840,37782916625420250870333460),(1841,106390158162085375443140688),(1842,1387177409069359140),(1843,1396185707433099302),(1844,1153060607593291963),(1845,131405465313438),(1846,7416419876731041923225),(1847,7416419876731041906841),(1848,14362673255),(1849,7969948313477736579208),(1850,569517707961695456360910045320),(1851,138549740404839),(1852,9187491972986214858948),(1853,9298023808193998979221),(1854,9298167941526634266821),(1855,131956429430987),(1856,15436677233),(1857,16107765863),(1858,11806479210458210852889),(1859,121508518387863),(1860,9298167940976408625325),(1861,837761893560393765),(1862,131956831895610),(1863,4612172461069388365874),(1864,102266661404723),(1865,109963243216948),(1866,633900564638729786918658711745),(1867,4605276765550311644441555680910001317462802438),(1868,1715941283325288507),(1869,4686036004055584088123),(1870,9445818464107209695407),(1871,855786745148817573),(1872,1004412131129745566),(1873,38387453497865138430525490),(1874,38387453497865138430500914),(1875,8523224517304988754056),(1876,4686036005156035239995),(1877,5192893617573520432040601749684385),(1878,864788446912536744),(1879,131953475772468),(1880,4686036004055584309313),(1881,873787398823288983),(1882,1396185707432951830),(1883,228706942304315),(1884,75263602169766953224446100),(1885,11216124826914795118632),(1886,101716705083529),(1887,4665489063622061604555984811204760),(1888,77380587593335932133843137),(1889,109963243364404),(1890,77379554481075716529324191),(1891,126455917781044),(1892,131953475919924),(1893,77379554490087314971697305),(1894,136355549446196),(1895,8892402629996791210153),(1896,8633886944255435137076),(1897,986391685037899933),(1898,120960977461407),(1899,1711436585126027349),(1900,72846525401904322818277536),(1901,71032693937112160736215199),(1902,7637866384454172639403),(1903,1121528812863496361),(1904,9445872505652464279733),(1905,860289794953273506),(1906,8707921659766498492578),(1907,986405430141468826),(1908,123709890928812),(1909,8302025742198999892116),(1910,112712022794402),(1911,954871434978828435),(1912,1139541563380416668),(1913,1711436585058967637),(1914,314474552895283151809292992537),(1915,9298154414233064259756),(1916,9298154414233064259749),(1917,1067456477927940244),(1918,9445872488607349317780),(1919,103915929772194),(1920,121510733455532),(1921,9335137999664885350570),(1922,1085494517682479270),(1923,255041340828965965948392701956),(1924,2210970833029067331860461986643972)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2466517,get4 s2466517 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2466517 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x380a007c9d1001d 0x27447024e0393a2 0x38464e88e109c0b 0x38323a1c9d10e85) (w 0x27447054e0d93a2 0x27464e88e069c17 0xe1268dc6e71a35 0x1a40d283c104c6)) (q (w 0x232463f4e0782aa 0x9f6141827c9e17 0x30563fc8b9f1829 0x1992786c6f31561) (w 0x19963588c330e6a 0xc72702c8131c09 0x31d2030c31700c2 0x1be45434f0f8782))) (q (q (w 0x2c862588b209e23 0xf0c789c3c100d1 0xedc1da80689e2b 0xe2c0d281549e2f) (w 0x3c6e361888c9e33 0x215c5818e350741 0x1d143fd8b9f0cae 0x2d741f6894f1706)) (q (w 0x215c1d04e35929a 0xe861f78745133e 0x38d41d0876913cd 0x25345c18b5d07da) (w 0x1abc5c943a1929e 0x1d5467b43ed8b0e 0x1da63f687e90e8b 0x303a4cfc209062d)))) (q (q (q (w 0x1bac5564e358c66 0xa646f64f1d945e 0xf2418b87eb178e 0x1fa431c8cf6978f) (w 0x30043a28ded8fd6 0x1ab45fb86a28e8b 0xcfc19c8a0c97ef 0x32ee1e08cba9e3f)) (q (w 0xa046fe81651075 0x36cc2078b0b1832 0xe9c46b896512e6 0x524261806882cb) (w 0x1a2140c5f30bde 0x30821e2c3c7078a 0x3445de483b8b32 0x30861df8bc90632))) (q (q (w 0x361a6fec0d10631 0x5ec0344d878ee2 0xd8c21a843705be 0x1a40ba83869e43) (w 0xe12791c4fb052a 0x5ec0348f25851e 0x13ec4088f230872 0x3c9e5dc86889e47)) (q (w 0xab40f186d70439 0x3ca616d87aa83c7 0x198476d4f2b8efe 0x3cb623d858a9db7) (w 0x3cbe2de8ee90af9 0x323204bc291012d 0x17e46be4f319706 0x23ea6bec89b06f6))))) (q (q (q (q (w 0x3cce00c8015002e 0xb9a772c4cb1dc9 0x3cd63d787a7052a 0x3cde00a80190111) (w 0x103a79cc2b90f59 0x16545074f3b874e 0x120c0204f3d8b32 0x3cfe16c82408907)) (q (w 0x1a4634a86910af1 0xe7472d897f06f5 0x14a637d85288d2b 0x12923a2c8070e89) (w 0x4dc6974f419822 0x4e06a80129a5f 0x33dc18fc20d063d 0x3542be84f718ea))) (q (q (w 0x386a7a1c5ad0026 0x15045f845ad8b5a 0x3a9e1048ea697e3 0x118425284e908a1) (w 0x3d1e2a48aa89e8b 0x21264b78c0f1091 0x2cc2c68b690611 0x17d25b4c5810af2)) (q (w 0x1faa68fcd1f184e 0x27727a4c3cf0eae 0x5c79b49dd903e 0x3b2e40f8eca9e6f) (w 0x2be0d180af01ed 0x3b4a0d1c2c30801 0x1d346078ed39c1e 0x130c4b74f4b8e4e)))) (q (q (q (w 0x1f147994f4d80d2 0x2b9e3798ae69e9f 0x284a7a8c60f14ed 0x3d4e5558a970b26) (w 0x2b627aacf0d1565 0xd744cf4e779cee 0x36566ca8ade9eaf 0x28621abc3571a09)) (q (w 0x298c53c8a4f10d6 0xbb45e84f59958e 0x3d7657e8ab29eb7 0x299a7afc17102a5) (w 0x6942f84f618dca 0x207c3d645f1835a 0xb1c15f87269ec7 0x2ac43b38aac9ecb))) (q (q (w 0x1bac5164f678ff2 0x3dae3798ae89ed3 0xb0c134c26903e5 0x12162c184849edb) (w 0x3d7a2c1c20b0539 0x3dac5764f5f815a 0x3dc640a87ac9edf 0x3dce57c832d14fd)) (q (w 0xc627bac58f1555 0x1db456c4f7786b6 0x231c5e84ae195c2 0xccc52b4bd185da) (w 0x3b467688a4e9ef3 0x2002745ce8b1481 0x2d5c4c14f7b8eda 0xbb41c8837a9307)))))) (q (q (q (q (q (w 0x2954176837a96af 0xf1418e4f7d94d2 0x1a5617686949eff 0x294c51286ed149d) (w 0x27664ec8dd48ddb 0x1fe27c0ce0f0639 0xb8c7b84b5f96be 0x3e0e04384029ee3)) (q (w 0xc6279cc2c71e71 0xe5c5214f85878a 0x16645094f87873a 0x107420f86aa9f13) (w 0x107e0428f82883b 0x3e0e0bf81810639 0x2a7c5538dd51539 0x3e3631180689f17))) (q (q (w 0x295c54188ff1445 0x29b27c7cad1154e 0x13243c74f918dfe 0x3d9413387270e56) (w 0x2eee5dd858a9f27 0x14827cac2670e55 0x1db456e4f978cba 0x1d945694add95aa)) (q (w 0x31aa56ecadd0ece 0xc2635c7db183a 0x189c0184f998c3a 0x29941f08a7a9f37) (w 0x3e7e3b6885a9f3b 0x3e8653583e11501 0x22b423484f70bdd 0x287c2c98aa29f47)))) (q (q (q (w 0x69c7af4fa5959a 0x3a461758e909f4f 0x3ea62f78fa70be9 0xde27d5c39d06fd) (w 0x7246fd4fad9362 0x3ec61f28a589f5f 0x309a7d9c28d0639 0x1b9453e4fb58a32)) (q (w 0xc5a7dcca791f6f 0x1b9c56c4fbb841a 0x5360a6807e9f7b 0x75a7dfc0830f1d) (w 0x3f066fa812d06c2 0xc227e1c20703e5 0x3f1e5298fc58666 0x29527e4c21f03e5))) (q (q (w 0x5c6b54fcb9cb6 0x298a6b5c0150076 0x25245334fcd9292 0x1caa7e7cfcd0ece) (w 0x2b1a7e8c7250582 0xdbc4874fd38c1e 0x2ae055803c9fab 0x10d421c83611911)) (q (w 0x2aac3078a969faf 0x3f6e69489ec9fb3 0x32c21b5c36b0251 0x2d544c04cb182e6) (w 0x3f7e1d38a589fbb 0x3f8652f8fd90945 0xdfc1bd82ab04b5 0x2acc7c48a969fc7))))) (q (q (q (q (w 0x3f960c8813e9f13 0x3f9e264865d0bdd 0xf5a7f4c9470bdd 0xd1454143d78526) (w 0xb5414e4feb94ae 0x636264818c9fdb 0x29e27f7c0d30af9 0x29727f8ca6307c2)) (q (w 0x29ae5358a610c1e 0x3fc27f9ce5b149d 0x3e763fd8f9d0eda 0x29ba7fac5bd1c35) (w 0x2a1a7fbca5b07c2 0x29da4feca1313fa 0x3e7e5638a611f3e 0x3e1e7c38fdf1481))) (q (q (w 0x216a633c21718cd 0x226a7fcc89b17be 0xd7c06d4e999d32 0x2b627fdc31d062e) (w 0x3f6455a4fd39fa6 0x2a1c7ba8a969ffb 0x3ffe1ee8a789eeb 0x28d453c8587149d)) (q (w 0x3f440c68674a003 0x400e0428f5e8ceb 0x40167d48d1f184e 0x297a339c0870ce5) (w 0x9a400b50078dfe 0x40263078a9e84d3 0x402e18e8125062d 0x29e2806c26d0719)))) (q (q (q (w 0x98c0f9500f87ca 0x9a41128016a023 0x404e1f28a7a84d3 0xcc0c68fd10031) (w 0x40565ee8a7a831b 0xcf619c833d1451 0x405e54886e915ad 0x29fa80cc5951511)) (q (w 0x97c7f6501b87ca 0xe1280ec3b51fdb 0x1194789501f9c1e 0x8045164f138fde) (w 0x3e743fb4a47948e 0x40865ae8ab71f3b 0x166e542859b1535 0x40563fb876d2029))) (q (q (w 0x1a2811cc89086d 0x10d27f6cf171fda 0xd64812c385056a 0x402456450278766) (w 0x19a43368018a013 0x40ae2e18e1aa053 0x40b654585951539 0x2b3c5308e9914ed)) (q (w 0x2a2c6338a6ea05f 0xe22818ca5b1456 0x13dc23650339e2e 0x10401e858aa06b) (w 0x3e04145901ea06f 0xdae026836aa03f 0x295281cc3eb1885 0x17da81dca7f074e))))))) (q (q (q (q (q (q (w 0x243a81ec019029e 0xa5c1ec490f86b2 0xe2c15f8270a07f 0x164480c5041870e) (w 0x19c744459b8b36 0x406626280189d13 0x15e42c080d50ba1 0x41161d687daa087)) (q (w 0x411e264877d0e49 0x3e32765c5b31d95 0x3d9464d4f8d8c3e 0x35463bf8d509937) (w 0x404200ac0151b45 0x191a648c3b51922 0x3c047c6818109da 0x2cbc61183870bee))) (q (q (w 0x12fc0344da382a2 0x41262f985ef0292 0x2aba5f0cbe10ff1 0x412e5ae8aad1baa) (w 0x4136542860f1511 0x3c9280dd01b15d9 0x2b743fc4f25876a 0x4146390838aa09f)) (q (w 0x414e1ce82ed06f1 0xde43fc824d1b21 0x29126c8c8cb12e6 0x24c44ba50558666) (w 0x415e33085f292eb 0x299282cc0cf0b01 0x2a12532ca630eda 0x168679e8a110b42)))) (q (q (q (w 0x1a8a542c4770081 0x74a79ec5410b5e 0x1fc282dc19b02de 0xee43f8505d9026) (w 0x207c0e88bf0a0bf 0x39561458e54a0c3 0x1a2717c3af1c5d 0xeac3ed506384ce)) (q (w 0x194c581882f0c2a 0xea43ec50658ca2 0x52483150678e92 0x34ea834c387070a) (w 0x33dc3f7506b928a 0x41be29e84fca0db 0x160a838ce0f20d1 0x3c04140458384ca))) (q (q (w 0x14bc0da8688a0e7 0x1fb283ac8f31606 0x83414e507799ee 0x41e61dd82e104ce) (w 0x17da769ced300d1 0x130c395507b8292 0x5fc034507d9da6 0x130c709507f8986)) (q (w 0x207c0e48b78a103 0x298c44d8a78a107 0x421e2658906a10b 0x42261b081d10879) (w 0x422e53084a31499 0x3b92846c81f16f1 0x2f5c4254ee5803e 0x1d241cf87d8a11f))))) (q (q (q (q (w 0x424e1dd8fbaa123 0x1f5a83cc74f20f1 0x10d284ac6130e8e 0xb941aa881f078a) (w 0x41ae848906aa12f 0x41a284cc3010ad5 0xbb4524509b9e2e 0xd14206509d94be)) (q (w 0x4cc5ab509f8722 0x428e0dd80c2a143 0x36a852c2a909b5 0xfd421c50a78036) (w 0x347c2c050a99e2e 0x1fa45de8c1b02e6 0x42ae3138c011c76 0x3aaa12fc25f0709))) (q (q (w 0x222a755c2dd0efe 0xafc1c350ad85da 0x34960d68d24a15f 0x41f610781ef20f9) (w 0x4232840c74d2101 0x170470d50b1839e 0x42d605080c4a167 0xe1a85bcc1b0fd1)) (q (w 0x42e61dc83f51fae 0x1a8a85dc6e51561 0xc6285ec61f0a76 0x30b285fc17702f2) (w 0xbc12050c18666 0x3cfe10f8f3e8483 0x430e563859f1431 0x3802862c20d00d1)))) (q (q (q (w 0x7346654ee19dc2 0x431e2e3835b01a2 0x331e0a48cc71da5 0xf841c882ed1b21) (w 0x432e2e08578a193 0x7c615e81f10451 0xaf6526859f1411 0x39fc17485130e49)) (q (w 0x433e306856ea19b 0x43462cf85991535 0x1fb2869c0911a3d 0x1edc6784847908e) (w 0x236646c8dd4a1ab 0x13e42778fa90b01 0x1fb43f483bf19ee 0x226c53050d78c4e))) (q (q (w 0x3ac01e50d994ee 0x29cc44d8a5ea1b7 0x437e0688f76a1bb 0x632845c6852115) (w 0x73c354418d8996 0x29c47798a76a1c3 0x29ac80487351c56 0x8044e94c6b98d6)) (q (w 0x40261a4891e93a7 0x411a871c2f311dd 0x319c56b5047981e 0x439e16f8432a1cb) (w 0x3e12596c4c31659 0x6a40974f8586aa 0xa341ea50e9833e 0x132449b43d5964a)))))) (q (q (q (q (q (w 0x241e2648906926f 0x2c967c68edb0bdd 0x2d2a5e8cbd112bd 0x103420782a1030e) (w 0x3b6e0b980689697 0x17da875c8cb06f5 0x2952743c5ef1d0e 0x3b4452b50ed865e)) (q (w 0x2adc3b68aae9da3 0x43c61f58a5ca1df 0x28ba879c1ed007d 0x22f463350f58dfa) (w 0x28bc5398a13069a 0xa4c18e434d9556 0x16ec2bc48bd8522 0x2147df50f78c3a))) (q (q (w 0x43e616182289f7f 0x3c2a87dc6e914b5 0x7ec5a54f0b8266 0x3d2459387689697) (w 0x1bac51350fd901a 0x20441ac8bc6a1ff 0x26742b34bc7a1fa 0x352e6a58874a203)) (q (w 0x17ca881c3911689 0xf1c6f0510582e6 0x14f424584a49bc3 0x303c32390471dca) (w 0x2fec2e5804b1bc2 0xd643df87d31cfa 0x3b963df90071d12 0x191c883c4f30f61)))) (q (q (q (w 0x5ec21e5109981e 0xd8c884910b8302 0x243a772cee505ca 0x2147af81530036) (w 0x1e9c3d882bb0f22 0x13ec27684f30bee 0x401c7728de10c8e 0x13ec88341538f7e)) (q (w 0x243c8858646921f 0x54e0a982e51bc3 0xd641b187bf200d 0xd3455b415382a6) (w 0x172c52f834d956a 0x2ab25fccaad17f2 0x116c8804ee598aa 0xcdc6d7445b8d5e))) (q (q (w 0x226c4b58a131082 0x36be55a83eb14e6 0x2aac55b8ee518d2 0x1efc5fc8a5f220f) (w 0x172c6d74bf98fa6 0xd32884cab71dca 0x2ab488386ff06be 0x54c5fc87bf14be)) (q (w 0x3e8416641538bf2 0x4422166caef1502 0xb9a1a6ca5f0bf2 0x1cac3c887ab047a) (w 0x20c0cd8def025e 0x3a1c2fb8f5f010a 0x191c27d84ed09e6 0x3bdc18c831702fe))))) (q (q (q (q (w 0x7c108423d9d12 0x14dc3d2848b0496 0x3b9402484ab094e 0x3a2473e823d0dfe) (w 0x1bfa11ec1531036 0x297c11e835f06ce 0x8f60a9881b069a 0x8f452f8daf156d)) (q (w 0x8f60a9881b0bf2 0xc621a6c6e914dd 0x8f2599c7b71666 0x64c4a9423d8f7e) (w 0x1dd446382f306f6 0xf847fc850d12be 0x29dc81790d9072e 0x26ec4f68a6115a2))) (q (q (w 0x174c117823d159e 0x54e0a9881b0bf2 0x47c7af81a5086d 0x5c406d423d8632) (w 0xaec3c840db815a 0x12ee25d87a70f62 0xf1426184ef0a7a 0x27b62e680db0632)) (q (w 0x130c27784e90975 0x17bc4f6823d078a 0xd643df87d30be6 0x2f44251423d9036) (w 0x2adc5248a5f07d6 0x17cc7fe8133156a 0x8f63df8153047a 0xe5c44d897f18fd)))) (q (q (q (w 0x4cc55b8a5f14e6 0x54e11e81530be6 0x14bc11ec07705a1 0x2ad47fe81528977) (w 0x1ba454441538f7e 0x27b602b816492ff 0x5925e8c343017e 0x54c85d4bf9911a)) (q (w 0x54e3dd822f0f7e 0x8be6db89a506f5 0x269619683311419 0x36be2d885c518a9) (w 0x16c455688190fa6 0x39f60a988190fa6 0xb0c3d786a10875 0x92c0f68229058a))) (q (q (w 0x328a161c2e50492 0x3bfc108843d0532 0xb94124824b03da 0x328e6d781528d43) (w 0x1ec43d7874f0f21 0x2140418ebf1b5f 0x1a8c0bd8f8d03a6 0x3afe40c85410d56)) (q (w 0x12ac254844b1f31 0x15045f886a3024e 0x1ba48184bf19032 0x31543dd8ebe9def) (w 0x2fc487a8a869f33 0x39f46518f9906ce 0x328e3df8aad02a6 0x328c74a836317f5)))))))) (q (q (q (q (q (q (q (w 0x54e0a988191cfa 0x54c602cc051561 0x20742e48d3482a7 0x28e63758a389947) (w 0x3afa0a9c7bf02a5 0x20642e287d317e2 0x60c0cf81d897e3 0x269419b8a0883b3)) (q (w 0x39f61b387d29a6b 0x39f25edc5c917b5 0x172c75c4e7d8b92 0x226c1518dba9d73) (w 0x36ee43c813e8547 0x284a1a6c34d14f1 0x25cc45a8309017e 0xcac5248ab70ff2))) (q (q (w 0x1d8c3c882c50486 0x1ea4669838f052e 0x2c9c5de82e10fd6 0x20341ff4f998c5a) (w 0x3e667cc8a9687ff 0x43f440683ff0dfe 0x1eec5948a5f2072 0x3e860a990fd1d22)) (q (w 0x40be3d88cd30a85 0x1bfa7d0c7bf1f41 0xa4c81750d998d2 0x18b45938bbd0fd6) (w 0x436452f51078c56 0x3e841ff91070f7e 0x54c87e880d0f76 0x1fa48828bbc87ff)))) (q (q (q (w 0x20341ff86211882 0x127c12543ff82a6 0x277c6c84c418fa6 0xac05880e1156e) (w 0x1f44253823903e6 0x1ec458f8c410656 0x40e439585ed0dfe 0x18b459480df14be)) (q (w 0x334c2458297071e 0x188488387bf0526 0x2c7c7cd90fd1d22 0x1d2c3f58b27051a) (w 0xaa06fc80d1c76 0x1cac0f985ed0162 0x1f4c253811d0242 0x37c63485cb044e))) (q (q (w 0x1ea43bf82971f36 0x1efc1498cd30916 0xa3458f8621220e 0x20343f58e3b164e) (w 0x54c1ff802b8e96 0xcdc38240df8f76 0x4765398aab1426 0x37e55680df2175)) (q (w 0xf8442d89b116ad 0x37e3df80de82a7 0x29bc5228875141d 0x2747f142399512) (w 0x21d63738a7887ff 0x2b4a4d8c6e714fd 0xb4420849df8dce 0x36463738a689883))))) (q (q (q (q (w 0x1ffa7d0c6e715b5 0x1a1a86cc3e70eea 0xd847375105836a 0x274614d89d09cdf) (w 0x2342226c44d1be5 0x21c76e44d989b2 0x121628d848491a3 0x15e26f9c2fd1ee5)) (q (w 0x101469a4edd8c4e 0x3dce1b890389a6b 0x39e2210c4211bd5 0xbb47d54deb8a82) (w 0x3dc63ab8f709cf3 0x3b02730c2ed1cc1 0x15dc8024ec1903e 0x4016033901e9f57))) (q (q (w 0x3aaa80fc3f5204d 0x19c77e469b8d36 0x3a5640d8e949d57 0x35aa3f3c7e71e45) (w 0xfd48124d6b8032 0x224e01388929dfb 0x55a791c621220d 0xb6485c4e079c0e)) (q (w 0x3f062e08fc0a04b 0x1a82663ccc700d1 0x34a40b146a1903e 0xde286803682c7) (w 0x36d2088c3430221 0x31b43b44d299a52 0x3d0a6dac8131e92 0x1f9c2a34f4386b6)))) (q (q (q (w 0x381e00d8e068fcf 0x21327a4c0491f81 0xe9c5e8484d8ee2 0x3f0606f8ab297a3) (w 0x409e06086110ad1 0x33425dfc53d177d 0x29ca668c5c70a82 0x1f547fe8ab71d32)) (q (w 0x297c32487bb2073 0xb361668acea173 0xe3c4bc88410239 0x3e6455b87ed1296) (w 0x1bfc4068f730056 0x47617682fd059a 0x1ebc165832d0819 0x17d428b87910132))) (q (q (w 0x1fb41c88bbd02e6 0x3c8c1a688d30fd2 0x31a47b9802b2042 0x1bfc08e8ab5101a) (w 0x192417e87bb0ce6 0x297c7e08a972172 0x2f7c4a4402b980a 0x2adc55a8fe1023b)) (q (w 0xb3659486490f76 0xd361b285cb1b19 0xac60282cd14bd 0x31a4545402b9f82) (w 0x1ebc04c87a8859b 0x19dc0d68c9e8133 0x206c1b182e519aa 0x2e0c464822e8ce7)))))) (q (q (q (q (q (w 0x3a6c22b84e512e2 0x2a941c88e9907c2 0x29c44f0898d154e 0xb6c3d4422f85da) (w 0x20642a08be8993f 0x213c0f0883097d3 0x15746db8379061a 0x2e0c464854d0a96)) (q (w 0x25cc4b888b5111a 0xe4430b861908ae 0x29cc55a8e9907c2 0x279455b898f136a) (w 0xbb433d85d3045e 0xd8c3508ede845f 0x36de76f8e708d43 0x1a8487a4f238b8a))) (q (q (w 0xbf47918a87008e 0x3e660258e169e47 0x3f862e285411dbe 0x42ec1178ca31e45) (w 0x3f82117c65f0c92 0x8bc0154f239946 0x1714653422f9f82 0xf4c0bc8c55194f)) (q (w 0x1fb417e87e90536 0x1f4a810c80f0c42 0x265450950b986d2 0x12bc4b98eb9116a) (w 0x2ac453987670ffa 0x43d654b82ed156e 0x1d9c4ca8b810ff9 0x2adc5398ab11426)))) (q (q (q (w 0x36435685c905da 0x5f48108a9721ea 0xbf463783d302f2 0x1fa43f6829b071e) (w 0x1f4a06cc80f0c42 0x3a0c2e286ad084a 0x3645948b6709ea 0x188440787e90fda)) (q (w 0x197c32e8649045e 0x2ab452f8fc10056 0x3661b187d28057 0x2acc015ccfd0055) (w 0x38ac7a887d6845f 0x192481c8ab4884b 0x1ff487e8a488ffb 0x2cca3fec0df0f76))) (q (q (w 0x2d845c188ef18a6 0x8bc3fe90ba9667 0x2f1a3fecaad14be 0x19cc7b44b8199b6) (w 0x1f6a5e3c7bb01be 0x2adc55a8ffd023a 0x6b40d08437071e 0x2e041ac80df0c92)) (q (w 0x391a08ec81b0f76 0x25c43d38b830e5e 0x2adc5558ab51292 0x2f1c40d8b810c92) (w 0x47433b851f0a22 0x43fa08ec0df0f76 0x1eec06f811d0ce6 0x8bc5568a492176))))) (q (q (q (q (w 0x8a208ecab30ffa 0x6861258247056e 0x1dfc64f8c67145d 0x25cc40c8aaf1182) (w 0x115c85d872f0e6a 0x29cc55a8f331d36 0x19743308649156e 0x42ea117c0df0cbe)) (q (w 0x2ab4524822f21fa 0x1f4c7058e16845f 0x144640c85c50a82 0x19745318f6121f6) (w 0x8be1178a4101be 0x197e5278f231d25 0x29142e280d90dd9 0x197432f8a530dea))) (q (q (w 0x8be06f822f103a 0x37c32e851118a9 0x1abc69840df955a 0x37e06f8c048cbf) (w 0x1bb6264907b208d 0x2fe23fec2eb1119 0x294e17583e5065a 0x1fdc1ed87631759)) (q (w 0x29467c4b818ff6 0x32b419187f9173e 0xbac1f2832d14a6 0x24044608b5d055e) (w 0x3064357896512be 0x2a5c5568aab14e6 0x263c4f289b51ffa 0x292455a87bb156e)))) (q (q (q (w 0x3c545de87ea855f 0x2034701862b0c5a 0xabe3e4811d055e 0x3012529c4cb2079) (w 0x308c13842af855e 0x2f243a88cc6978f 0x32ea5fcc20d164e 0x2fe410782991f26)) (q (w 0x2fe43e7831697f3 0x1a23e7c3bf1dc2 0x3e4c83e4b2d965a 0xe2c0a48b131ff6) (w 0x6c1df8aff1eae 0xa5c7124bf984da 0x288a629ce55041e 0x3d2a62aca830376))) (q (q (w 0x383a637c77f04d6 0x5c0a7838b2102 0x9b46378f4b0efa 0x32ee56e87fe98df) (w 0x20c2663ce831515 0x28e456a4e2585ee 0x2fe251cc78d0dca 0x1f3e87e87cf21fa)) (q (w 0x21040dc83ab1881 0x1e44b5882f115e 0x2f743ba90651606 0xf943fc8b9f195a) (w 0x97403980e697f3 0xca46a4885d066e 0x1edc2a588310432 0x310643888c107ca))))))) (q (q (q (q (q (q (w 0x15b444684591bf1 0x227405981f51882 0x213c4258de3062e 0x373c3ed8e31071e) (w 0x25cc4b889011706 0x1abc3a3874917f2 0xbd46cf4bf98dca 0x2404446856705ee)) (q (w 0x352419b80e69883 0x1edc2a68f070652 0x7d43694d9f87ca 0x20c402484590342) (w 0x310417b82f51ea6 0x20e44388d9f111a 0x23045ae87f90eea 0x257c3298651124a))) (q (q (w 0x391c7588a8712ca 0xd7483c8bf90dd2 0x27944c783710456 0x2a5c3838aab136a) (w 0x39c41f28aad0d5e 0x3ff455a90bb18de 0xabc3e4811d0f9e 0x1f3e55b8a73155a)) (q (w 0xabe15790fd1809 0x257c438cb5d17c5 0x43bc1578ab51de6 0x2a5c55b87cf155e) (w 0x1eec5398aab155a 0x1f3e3fe8972855f 0x32f42a18e6d03a9 0x53c6a887b1087a)))) (q (q (q (w 0x19c031874f076a 0x378437682810be6 0x206c17283630ce6 0x338472a43b59652) (w 0x2f8e4ce882a8ce7 0x39c2399c7330fb5 0x2ab43e4811d076a 0x266a5fcc2af180a)) (q (w 0xcc44158b031bba 0x1fe450982ab017e 0x24c45ae834d0e2e 0x19445438901116a) (w 0x25944b3895f0ca6 0x1cd477989e30dd2 0x263c5fc8aaf21de 0x1abc54b89b513ca))) (q (q (w 0x2ca455a8ffd155a 0x2aac55b82af180a 0x83c3a78b1e9057 0xed462988fb1caa) (w 0x2a1a1dac54518de 0xe2c37480db069a 0x407c18c83b50ce6 0x29242a283b306b2)) (q (w 0x474602881b1056 0x1eec55682af0f92 0xabe27c846c823b 0x404a1dac29b07b1) (w 0x32ec8078cbb1916 0x1a2c5db8c8a88db 0x1a2e1968c2c8ce7 0x1ffa088c5930221))))) (q (q (q (q (w 0x20ae7e789491f62 0x23ee1918d3d1f61 0x12a425384f105d1 0x2ca61758bd085d3) (w 0x40545dbd00f0ff5 0x2fe610881a097a3 0xb9a616c2db0491 0x314e3d887a70576)) (q (w 0x132c814877f1b7d 0x3386857838a9977 0x1efc08e4d9f8292 0x20443f38e68823b) (w 0x36fe11482488fcf 0x294a6f0c33118b9 0x1fa529c083010a 0x294c0a78da3201a))) (q (q (w 0x39c60a790569bf3 0x2872741c18b081d 0x397a749ca190dca 0x11c1254e5f85d6) (w 0x3b8645885b49d37 0x8ba16ac2d52151 0x17ca015c02b01be 0x1eba06fc6a920b6)) (q (w 0x70c615422f8572 0x38146d180f3035e 0x3c8e0a788191cfa 0x29cc5248b291425) (w 0x2ca64c789e5136a 0x9ec6d882eb16a5 0x1f4c122832b0426 0xe2c34e8763052e)))) (q (q (q (w 0xb841338daf0f52 0x39f402385f3164a 0xf6c0a780851032 0x36c608e8c051e46) (w 0x30146d8874f1649 0xed41c54b25823a 0x3e3417087a9051e 0x381440c8e710c46)) (q (w 0x2145928791029e 0xe12592cc05023a 0x334c1478db1876a 0x37c3118f8d05c2) (w 0x2c942008f330a72 0x301440c8e7d1c0a 0xb846d740df823a 0x53c2f98f8d0d3a))) (q (q (w 0x4124027469d810a 0x302c10682091f1a 0x1f4c34e84011b46 0x39f470280df06ba) (w 0x13e08e8c051032 0xe141228149207d 0x21c1608e6b071a 0x38342f940df8106)) (q (w 0x1a41da825e8d3b 0x328434e825f8292 0x381416d80df193e 0x47440c8e7d008e) (w 0x1d7a1dacc05009e 0x91414c8f8d0502 0x36f40d18c9f1942 0x39f40238e05076a)))))) (q (q (q (q (q (w 0xb6c041811d1032 0x41221dacc05009e 0x8346d180811f1a 0x92412581a3043e) (w 0x20c16d83b506ba 0x39f40238e05009e 0x13e08e8c051032 0x30ac1c6826b1a01)) (q (w 0x37c64f8ca104be 0x206702881905b6 0x2adc54b8b291569 0x3ccc023808107b6) (w 0x39f4027865d0cc2 0x301408e8e051032 0x1a4c16287ae8103 0x2041ae87d30492))) (q (q (w 0x19743308f3305b6 0x206473e8047009e 0xe12027cc05023a 0x20617382890526) (w 0x1d6a027c04f17f5 0x2f7c3ec40df84d6 0xb0c76f41a38ff6 0x11a12fc81906c6)) (q (w 0xb0e40c86a11cfa 0x301408e804f17f6 0xb2612682c8876b 0x36c1c5825f1ca9) (w 0xd6418c8ca3008e 0x13c1da85450766 0x1f24015811d180a 0x19846fc404f823a)))) (q (q (q (w 0x11d480c8f9684bf 0x122c25043b58a6a 0x1a8635b87168d27 0x8fc799877f0f5d) (w 0x187c2f58e0c964b 0x17ae85c8127194e 0x2fc432e8e17164a 0x1f4c702854104be)) (q (w 0x13c2e28c051032 0x8bc200425f823a 0x2fc4330822f9b7a 0x301440c854104be) (w 0x36c212fc11d009e 0x1ebc3d882c11a02 0x385c2f5823f1e66 0x15045f8865d0cc2))) (q (q (w 0x301440c87d31c0a 0x97c08e804f0b8a 0x19840cf86aa847f 0x197475f422f845e) (w 0x8bc11f851117b6 0x301440c85410fa6 0x8be08e804f0b8a 0x187c29d8fe71c2d)) (q (w 0x364651804b2136 0x13c117881d0b8a 0xed46b5423f823a 0x1a4648901d1a72) (w 0xe140a78149005e 0x368c85e8f170d3a 0x1f9c11f87590c82 0x47440e804f0b8a))))) (q (q (q (q (w 0x367c034423f845e 0x14ec34c8f1705aa 0x3646518f9884bf 0x97c160c81d0b8a) (w 0x8fc32e86611ad6 0x474117881d009e 0x14d420e87d2847f 0xfdc1fa8d6b0cba)) (q (w 0x207402785c5047e 0xe2a11fc11d045e 0xc6472a81d101b6 0xd6480f8097087a) (w 0x36411f85450766 0x8bc40e804f0b8a 0x197474a4097823a 0x8bc04b834d1fc2))) (q (q (w 0x1f24015811d009e 0x13e3df802b823a 0x39f204bc7631c91 0x1eec027422f9032) (w 0x8fe23584a0809f 0x1fe212fc8111cd1 0x1ac41dac71512ea 0xe2a20ec7650e62)) (q (w 0x1d3c393451184c6 0xc04446453b84ce 0x13a180c9250da6 0x2f1c1c645458f7a) (w 0x19061f28a808bd7 0x387234ccbb30fed 0x2304345469d9672 0x26445a385808ecb)))) (q (q (q (w 0x1f9e31390d70fda 0x298a4c8c9911db9 0xd748494b25a002 0x2d1e456872c9653) (w 0x1e325d9cfa90af9 0x5ec2be478d8dca 0x154a5e3c1d702ee 0x2f1c09845538166)) (q (w 0xeec145838a97bf 0x6e42074bf19f02 0x30ae11186e29817 0x2baa514c6fb1451) (w 0x29da648cadf0e6a 0x8d414e4c9f98ca 0x415269cc2df0866 0x3c7c3e54d6b8df2))) (q (q (w 0x10dc1eb843a9b3f 0x92c14c87aa87af 0x1be45454da385c2 0x38763e08db18dce) (w 0x912734c04d0251 0x148c6244e95808e 0x1b9c5f38a789d7f 0xb84106824a9e47)) (q (w 0x3d463748a909e97 0x9124cbc5bd132d 0xad43d54f61841a 0x22b4234872909e2) (w 0x3e363db837a9ed3 0x1fba7c9cfe506fd 0x3e5e31387530782 0x3eca386c70d0be5))))))))) (q (q (q (q (q (q (q (q (w 0x14ec8394def9bde 0x109c21681309f33 0x3ea62e0857a884f 0x1a127d9c47908a1) (w 0x1362270c4e109ba 0x1c3222fc45f11be 0xd8466e44d9a196 0xccc19f8a088e1b)) (q (w 0x37cc57c8a5491bf 0x33764e88efa95f3 0x3bee55987c1138d 0x29ca7e0c9c71565) (w 0x1241224fcf9c56 0x17045b24fe18446 0x3f961998ec696cb 0x3bea800c0491be9))) (q (q (w 0x10e277dc7bb0f86 0xad439350139bd2 0x1f0c4e347a18f42 0x2a3e37c8a8ea02b) (w 0x2982164c2cb0591 0x1be452d4c9f993e 0x1b9c19c8a78a033 0x2f9e5d28be6a03b)) (q (w 0xdda80fc6e7158d 0xdde1c9840d04ea 0x2ab21c9ce7f1e81 0x39fe37387c10f86) (w 0x35f2488c2d11221 0x16445304d7d872e 0x164480f4f4194ba 0x2a42814cc812043)))) (q (q (q (w 0x2b9237ac6f30dea 0x9c281cc6f5151e 0x7b4114503d8516 0xdfa824ce6f207f) (w 0x2a3a82ac13f03c2 0x3ffc7ac46f58dea 0x28442c88a16951f 0x34fc0614fffa1a2)) (q (w 0x3fee7c18ffa9a7f 0x429282bc72f12c1 0x2902474c8a111d2 0x1752505ca0b1cbe) (w 0x3f8a0adc18702b6 0x250c3d44187827e 0xcdc50f45d58e9e 0x41ce12c87189287))) (q (q (w 0x1bcc83dc7c51561 0x2bd2840caf520fb 0x5921a7d081069e 0x8b46a450a59182) (w 0x22d44608841060e 0xf9460c816512d6 0x1e543f7422d874e 0x20443f550a99802)) (q (w 0xae41c250af8792 0x2c7215cc2e7056a 0x1aaa58ec09f02ce 0x3d1285cc5130a3e) (w 0x71464950bb88f2 0x2dbc7b550bd81d2 0x16dc55b50cb95da 0x3cdc298847d0952))))) (q (q (q (q (w 0x42f47c290cb0446 0x3cde3de83610092 0x22423c8f451f09 0xd840248ea71e6e) (w 0x324c21482488113 0xd84024803d21e6 0x10ac6348af49e6f 0x432e1b0831905ca)) (q (w 0x4a466585851f81 0x16161b080491d72 0x1624245801d01ed 0x21c1628ca105d2) (w 0x14c425445898452 0x162411186e1197a 0xd3a08dc0490236 0x10b463486dd1942))) (q (q (w 0x3e1418d82330632 0x4b42db8fc106c2 0x7142168c690236 0xc647c2804903a2) (w 0xd8418d82330412 0x129427c89c28237 0x32f421d85311042 0x3d1479b90bd0806)) (q (w 0x1f0411186dd0dc2 0x3ae466585c70b0a 0x2fbc02482330236 0x82418c83b31f0a) (w 0x1a6208dc3610636 0x2acc6738ae7194a 0x1b8c3b1851f1d0e 0xf2119c47d0726)))) (q (q (q (w 0x8cc59a80e92176 0x3e145f787c10112 0xc6c10483b3071e 0x10ac63482d905ca) (w 0x16dc2e381291c9e 0x46c12484291996 0x432c1b083190092 0x1241b0811b0492)) (q (w 0xf1418f8068807b 0x129c0e584f10113 0xd840248ccb0952 0x9245da84328237) (w 0x36fc043808305b2 0x32942fd8ac28467 0x46608c803c869f 0x10a656c86e715d5))) (q (q (w 0x10b623e85310949 0xb6611182d90491 0x13c41e290e700d1 0x11e406884a9094e) (w 0x6a40e2807f1996 0x124753811901d2 0x1f1407b407f86c2 0x2cd423e811b018e)) (q (w 0xd8402482d900fe 0xb7c119407f8232 0x2ac23083c500d2 0x3dc23d8e7281d3) (w 0x7c1048be5002e 0x129c23b80f68237 0x44c08d80ab01d2 0x12406a80c701a2)))))) (q (q (q (q (q (w 0xf403f811906c2 0xc545b68c0481d3 0x1fc02481a90342 0x3a40e28ccb01da) (w 0x39d2089c11906c2 0x7147278113003e 0x124074808501da 0x15a203fc07f0232)) (q (w 0x332a074cf47069e 0xd8406881138396 0x83416f8e6e8233 0x19da16fc0690467) (w 0x3d14862434f9df6 0xd3c00f87c50342 0x4b406a8e728867 0x1616024836100fe))) (q (q (w 0x5e1048f3f002d 0x2fcc08c84330b09 0xd8403f870d038a 0xd3c00b8a850092) (w 0xd8409680c717e6 0x1fc38681c50092 0xfa219c049192e 0x39bc25481ed08ea)) (q (w 0x12417285370492 0x4b40638af506c2 0x161603f804906c2 0x109c2188f571b7d) (w 0xd84024858518d2 0x21c03f870d038a 0x12a429882de884f 0x109c08c804908fa)))) (q (q (q (w 0xb7e219807f1e5a 0x109e2c58477206d 0x834034853d1809 0x10423c8e170342) (w 0xb7c0e28017084e 0x4b406381190866 0x1fc386804906c2 0x13c47a580688343)) (q (w 0xba670b84a705d2 0x35416c80191ce5 0x7140248361025a 0x68416f807f0e1a) (w 0x5c21381a105d2 0x31c0e2843305be 0x4b45f981190e1a 0x5e03f83610092))) (q (q (w 0x39b42528461007d 0xd8402482e50a7a 0xd840248f4b00d2 0x12482482488033) (w 0x72c649403f86c2 0x46603f836101a2 0x5c2db85cb1f81 0x171c1c98fb28343)) (q (w 0x5c02481a10b82 0x3a9c00b85cb0042 0x72e0d083610092 0x8216fc4610041) (w 0x172c16f81cb08f2 0xd840248ea7002e 0x46411980690342 0x5c063803c802f))))) (q (q (q (q (w 0x1e0c27c87aa802f 0x43ca010c53d085a 0x4a4063801908f2 0x39bc0108cbd038a) (w 0x1a400b82e516de 0x68416c8ea70466 0xd84024807f0232 0x39bc1108210802f)) (q (w 0x5c172836116de 0x329484540198092 0x2a940748ace8043 0x24045c186710042) (w 0x1fec4b9897112ee 0xf6c76a8ab719ce 0x8632384a50a46 0x8436f84971b45))) (q (q (w 0x4a405980dd1dde 0x207c2c685c10b6e 0x6a41fb83fb102a 0xa5c69c843d21d2) (w 0x6403182990516 0x88465e81c51dda 0x5c1728b6f1cde 0x66024836105b2)) (q (w 0xd3a010c3331d91 0x27446f6403d8356 0x3761d389ec80ff 0x31b208cc6bd11dd) (w 0x4a63f587e90782 0x2a920d0c6631e59 0x32945618acf0bf6 0x8463748d368397)))) (q (q (q (w 0x84610886f915d9 0x1a2119c3431ab1 0x3ec43fc42df9f76 0x8cc7db42e9961e) (w 0x25cc45a8e91151e 0x3a4c41589791082 0x21047468a8f1d5e 0xe1a119c82b12f2)) (q (w 0x2ec461443939e2a 0x1d944b943fb8722 0x75a213cbdd07ca 0x1a8a218c1790336) (w 0xe1a219c65d0a6a 0x3622230cc231cf6 0xfea24bce611fbe 0x3dcc67243fb85d6))) (q (q (w 0x2a043028a70894b 0x2aac6278a728a63 0xf9453a45359426 0x16266728a5e8b0b) (w 0x191e6218f731f61 0x36f233bcf47152d 0x1af61c58385034a 0x68a36fcefb156d)) (q (w 0x29dc5688acf07ca 0x2b142c281a28ecb 0x230469e45858bfe 0x2d74243482192e6) (w 0x2ad42ff8aa89057 0x18c32149ed9556 0x2a3e2dd876a950b 0x25da321c4f70c85))))))) (q (q (q (q (q (q (w 0x27c3624ac39a9e 0xbfc6a088ee95cf 0x20d44348ae70186 0xa1c0b384e31096) (w 0x15246e487d70ace 0x424a17fcb8316c2 0x171406c44e386aa 0x147425440d9903a)) (q (w 0x1aac0bd81d295cf 0x385c0428c970d46 0x2ec64b98800966b 0x2fbe3db834b0611) (w 0x2fce553860f15dd 0x102614c3391ae1 0xd6c07680eb0236 0x2552020c5b70092))) (q (q (w 0x1912075cbbd01ae 0x40fc125411b8302 0x385c3d28e6d1887 0xd9c5ef80850106) (w 0x2f7e2e1804918d2 0x336200ac6e70029 0xd643e94c4f902a 0x328c40e80911927)) (q (w 0x543df8f32992f 0xc2a00acf4f0076 0xbac06e403b8ac6 0x38ea2b1c3e5065a) (w 0x171466f4cbd8c62 0x34de324894899b3 0x32121f6c2ed07d9 0x2c4c3f74d3985ca)))) (q (q (q (w 0x356614482449a9f 0x337a6d1c34502c9 0x13842b34cdf8b72 0x185c39d87d689c3) (w 0x1cf41d687d89b7b 0x393e1e787ea9b7f 0x35ba739c64d08ad 0x246448b88dd16ba)) (q (w 0x2d7446d8d6e9ceb 0xefc78c8afe91b7 0x5fc0f78de29adf 0xa3c63a80691ff6) (w 0x1fac3f684fb1bce 0x18c6f24de3877e 0x305c0568eaa9bcb 0x6c6f28d0700d2))) (q (q (w 0xefc3f587ed09f6 0x39ee31385449bcf 0xefc3f68de71bc6 0x15f427c878a9bc7) (w 0x35c5894de78af2 0x1ef43df8c049d0f 0x378e6f1880d1d1b 0x15e2749c0870801)) (q (w 0x38447d4eab89f2 0x29d42c38a3091f7 0x1fb431b8d068b0f 0x3ae617087b09d5f) (w 0x3b261ac881d0fa5 0x1fea5cbc361172d 0x1fb2159c7f70566 0x59c6954eed8c62))))) (q (q (q (q (w 0x7ec0048ddd060e 0x10623b80409a57 0x3a3a777cf012165 0x16f44be4f198a92) (w 0x29ba799c0d51e5b 0x23747114f378df2 0x388e4a68b5d129e 0x297a79fc0d700d1)) (q (w 0x240c4a44f4585e6 0x25cc685888c9e8f 0x1fcc67382eb1296 0x1dbc41c4d0b8cee) (w 0x15042e74f4f995e 0x527d8c6a90d4e 0x9223c2c7850f06 0x310e2e180471886))) (q (q (w 0x3ede78b83f70871 0x2ada7e0c6f91529 0x14fc3d34fdf8f8a 0x13a43924ffb8e9a) (w 0x40de3bc874d0f56 0x40fe0328cf721bd 0x3e144e884f90b01 0xb7a824c3550632)) (q (w 0xb7e1aa89bf078a 0x420e3de90830ba1 0x420c37ac6f51565 0x11c16c8481002a) (w 0xc5c10484510906 0x13ec2bc8319019e 0xd5468284ef1f66 0x350c3de82df09f2)))) (q (q (q (w 0xc6418b80cf0412 0x351437a508386aa 0x35418a80470f7a 0x3ecc22890490906) (w 0x13e427783551a86 0x90a6a2d08305be 0x1264371504985ca 0x15e43e286f5048e)) (q (w 0x41243ac871f0f7a 0x3514110820903e6 0x13e427d905906aa 0x3b1421b449985be) (w 0x410a37ac8170392 0xb6400a86f50f7a 0x114402384810906 0x34141048d431f66))) (q (q (w 0x416424c83c9062e 0x13e427784f509f6 0x29a2240c35505be 0xfdc00a44838de6) (w 0xafe77182bf0933 0x7ca277c3f70709 0x1a6455a44f58442 0x1f5c57746f5956e)) (q (w 0x2a8c2cb8a908eb3 0x34c22cbc5a1143e 0x12f400a45a18a92 0x3b167ff8fa49a8b) (w 0x15f2771c7c51f11 0x29a27d2c0d70c66 0x2bac5768a7f1ff2 0x3ffe23184a09ff3)))))) (q (q (q (q (q (w 0x35647e1505988f2 0x1ae46ae4d59840e 0x357640f90e08d73 0x752841c26d0715) (w 0x3a454b508ba17e 0x3a64808f751556 0x2a0c51f8c6714d9 0x2cbc6a1509395b6)) (q (w 0xbac6f04b2f9c4e 0x389e1dc83849bc3 0x350a85dcf17070d 0x18a402740cd819a) (w 0x27ce32689f2a17b 0x33ac62c82cd1431 0x25cc4bb89010ce2 0x2b6c56a864d0ff6))) (q (q (w 0xb365638abb149e 0x1abc52485490ff9 0x1fec55b47fd9bc6 0x339c3fe897315ab) (w 0x10f417282cd0f7e 0xfe41b1863f02f6 0x13ec1dc8f2107b6 0x378c40887bd0a8e)) (q (w 0x333c2a285f90c7a 0xb343df8aa8859b 0x151429342cd8a8a 0x2f3441845278f76) (w 0x37146c781888ffb 0xbac196842716a2 0x1a1c26b8a4907ca 0x17847ed8d110d0a)))) (q (q (q (w 0x2374338884113aa 0x25dc4bc8901116a 0x2aa4243897312e2 0x3dd43dd8a73156e) (w 0x1efc33b837118d2 0x18f46f182cd0a4e 0x62666485450bf2 0x292426bc8ff1425)) (q (w 0x18f46f18a730cee 0x1efc0c485f90a8a 0x2aac66482cd0a4e 0x140447541898f7e) (w 0x111c0f38d4c8a4f 0x2d3c051818f01ce 0x109c47789d50bc2 0x26d45398ab7065a))) (q (q (w 0xb342fc88dd131e 0x624402867719ce 0x79e17585450c7a 0x25c45398487156d) (w 0x201455580f903ce 0x151416681890c7a 0x79e54b85451552 0xe2c1c281a50801)) (q (w 0x378c0f38a48888f 0x1a1a0f3c5450c7a 0x290c408c1bb1cea 0x19dc5048a4d1496) (w 0x135c53948eb9ea6 0x284226bcce71556 0x29c454d8a991022 0x3d4c7c788eb09ae))))) (q (q (q (q (w 0x17e4673867703ce 0x1f9440282cd1bc6 0x1efc2a2863d0312 0x79e3de811c8313) (w 0xb3606981810af9 0x1bd226bc7cf17b9 0x339c3b28d690b0a 0xbac78c45858f7e)) (q (w 0x2b6c5628aa70d5e 0x2bb231ece4914ae 0x257c5ae87f91f42 0xf6c21487d90deb) (w 0xf1c1fe4429871e 0x72c31e43c7877a 0x16fc62190068c7b 0x105c3e9863d0f7e))) (q (q (w 0x35a41e385851e2e 0x37641c783db0852 0x1d8c39789d10be2 0x67c0d687990f2a) (w 0x25c45c18b0a878f 0x8461088a94882f 0x257a214c38b07f9 0x1cbc7f9458596ee)) (q (w 0xd6468e463d94c6 0x10f42c2863d16f2 0x1d8c1ed842907ee 0x67c0d287990f2a) (w 0x376406b81ca8c7b 0x6942fc81830be2 0x33922f8c19f035a 0x2f823b2c2f3190e)))) (q (q (q (w 0x1d8c39783db0be2 0x29a41b190fe8be3 0x396c51248058dce 0x3f2a408c6eb0e5e) (w 0x1cbc373881106c6 0x10f42f888050b0a 0x1e543b183db07ee 0x18f4214819f0f32)) (q (w 0x1d341e381a50e3e 0x1c743bf877d002a 0x1dec3bc874b181e 0x17c621e84288b0b) (w 0x1d3438e83c70715 0x1df400a81a5181e 0x1dfc38f87790ef6 0x1bd472d463d8e96))) (q (q (w 0x295c3758a3f06c6 0x29b41fe8adb07b6 0x1bd45bc8c788deb 0x2b6c2f8863d07fa) (w 0x1c7c3b1872f0b0a 0x67c0d287990f2a 0x1df400a874d078e 0x1d2c607871d0efe)) (q (w 0x2baa2c2c77b0ef2 0x1bac51e8fbd06c6 0x10a456c819f087a 0x540d283c70b0a) (w 0x1e543cc871d0ef6 0x1dfc38f877d0ef2 0x6963a68c0f0e96 0x521e3c0851d25)))))))) (q (q (q (q (q (q (q (w 0x1c9a214c77d0efe 0x37f22c2c44d0a32 0x147c1a745f186be 0x32e0658d428c7b) (w 0x369a37acc6d1bbd 0x203c73e471f81a2 0x201656184568ef7 0x1e9a408c63120b9)) (q (w 0x1d7a215c7ab0856 0x23ae27d8299181e 0x23fe0e8881f0879 0xade16282b70f51) (w 0x1ef440690ab0239 0x22d41848a48823b 0x9ec059880112e6 0x16fc3e9857f0656))) (q (q (w 0x40bc08e863f19ce 0x3a443dd86470f7e 0x47640687a90ec6 0x8a43c8801f1239) (w 0x8bc74a42b7856e 0x22d43898b24923b 0x230c77b4a3d9d22 0x247455686af0f72)) (q (w 0x18842a08677056e 0x1ea4669811d0c62 0xa5c1498e910f62 0x33dc5b38f15051a) (w 0x1fac0c0838f00d2 0x1ef43dd880d0fd2 0x6241e9411d8f7e 0x1732525c18118a6)))) (q (q (q (w 0x36146c14ac39cd2 0x279452f832f1a4e 0xa422c8a49145e 0x20048789101136a) (w 0x23bc41f88b112e2 0x1efc357888f1116 0x1ef4556858d1d22 0xb943e98c7d0f7e)) (q (w 0x17e452585470846 0x1eec67387bd071e 0x1e9c3b187bf0cee 0x3d143894423901a) (w 0x20044b986390cee 0x339c85786470ec6 0x20343f4862b0c6a 0x1efc3de8aad1bc6))) (q (q (w 0x1e9c211827b0f76 0x18d4315863909e6 0x47403384d5121e 0x47640687e90fd6) (w 0x40d401585410c7d 0x23ec6fa442389ee 0x25cc1b481d71182 0x1e4440082450106)) (q (w 0x1cac195827b093a 0x113415b87d3205e 0x15c4318857719ce 0x334c3b184232156) (w 0x3a4432387b10f52 0x3c5414682970526 0x3c27b806916ce 0x1eec3de87bf023a))))) (q (q (q (q (w 0x20343f487eb0302 0x2abc3b68b24801f 0x222c4b988b11002 0x38347488647147a) (w 0xda409580f70352 0x440454b411d987e 0xafc7a9838b1d22 0x292215bc439069a)) (q (w 0xadc08e81891a16 0x7c3e98de504f6 0x126c29b849d003a 0x17e422982af0062) (w 0x5fc0bd817513a2 0x1eec67387bd187e 0x4763df867717fa 0x2aba15bc35d0631))) (q (q (w 0x297c55683eb1ef6 0xadc748888d12e6 0x3dea15fc18904f6 0x2abc55b836987d6) (w 0x22344b98a5f155a 0x2af2211cc3f1d22 0x127653d8ac9090e 0x29e456384871575)) (q (w 0x1ef4400849d0eda 0x12763dd87bf19ce 0x151e3de82eb149d 0xbac5288ed10e2d) (w 0x25cc4b8888d125a 0x1ef461f87bb093a 0x93400a83f718fa 0xe1c1c58ce107b6)))) (q (q (q (w 0x1eec67387bd0846 0x129a2b8c7bf0cee 0x7c02587d10916 0x15c46f285f10632) (w 0x27443978537057e 0x30fc5de817f02ea 0x2ff43dd8ce70f7a 0x2c9c3df86770e96)) (q (w 0xafe007875718ea 0x1db440089750d41 0x18d63de8bfa894f 0x203408e82bf1dc9) (w 0x1d2c3de8bbd0eaa 0x1d5c63a8b270f7e 0xfac52f411d801e 0x223413d89731002))) (q (q (w 0x339c61f81891d22 0x1f4411f42bf8cee 0xf1c138843d003e 0x21c28e83870716) (w 0xafc31a85710846 0x5d44e887550e5e 0x339c3de8bbd02f6 0x19dc3a58bfd0f76)) (q (w 0x1d5c63a8b270f7e 0x4743d78763001e 0x1f44726423f901a 0xadc772801f0096) (w 0x8fc6f285f10632 0x1d543de87bf023a 0x5fc3ab8c7513a2 0x295a08ec00f177a)))))) (q (q (q (q (q (w 0x2f8a11fca6d05da 0x2a5c5558a131aee 0x129c55742bf9492 0xf6c126854718fa) (w 0x129e74883870716 0x3dc56185cb057d 0xfdc13887d30036 0xae4670838b0836)) (q (w 0x108c33b85f91c1a 0x3de6738677094e 0xb9c0438e171dc9 0xc6470583590fa2) (w 0x1cbc40687bd01ee 0x5ec0ba89d10eaa 0x4743d18bbd02fe 0x2ff459387bf18ea))) (q (q (w 0x3de007874b0eae 0x25cc15cc49d04f5 0xadc61f8e91111a 0x62432386770f7a) (w 0x27443df80f705ca 0x31d4593874b17fa 0x3c5de817f0eae 0x297207bc7bb023a)) (q (w 0x2dac4e5411d9416 0x265454f41898da6 0x23b43588a7b1436 0x3d3c44c81e2856f) (w 0x1aa404686491d46 0x247416587a30816 0xc8c5578213031e 0x230c46b822b0eca)))) (q (q (q (w 0x232c1bc837b0f72 0x26d40c481f5111a 0x220c4938ab7152e 0x3a44397811d056e) (w 0x5208ec64714e6 0x350a0c4c78517d6 0x7c5fc40b18162 0x1f442e180471bee)) (q (w 0x1ef42be85bf0b02 0x34d472f8a0c831f 0x127433b811d1492 0x5e41c78ab7152e) (w 0x25cc5de83cd0c8e 0x19dc3dc88bb111a 0x1ef461f87bf0056 0x1d5c3f68c1b031e))) (q (q (w 0x380c3dd87691d22 0x3c3a5880d01ee 0x4743bd82b8823b 0x25cc5de83cd0c8e) (w 0x1efc0158677111a 0x306c0c787bd187e 0x1da474887570fda 0x203407b8e030f76)) (q (w 0x127208ec00f0e96 0x25cc08e827b194e 0x63c0158677111a 0x1ef43df8647187e) (w 0x1d5c3a58e910f76 0x306c1e687691c06 0x203407b87ed02f2 0x2fea08ec00f177a))))) (q (q (q (q (w 0x230c849849d194e 0x19dc44687b912e6 0x1eec32387bf0056 0x63e74887bd187e) (w 0x63c2be85bf17f5 0x1da4701874b0f7a 0x1fb40bc8c1b079a 0x3c5de880d01ee)) (q (w 0x20c3c8400f823a 0x42dc4be40f7810a 0x2b6a08ecc010c62 0x29b45418a3f07da) (w 0x1524516418f94ae 0xf743b241e39462 0xae62598b20856f 0x322a15fc5fb1895))) (q (q (w 0x269452143ed8c9a 0x15244ce440b9a6a 0x5041c6441b99d6 0xbac1a0822c8847) (w 0x3c5434e87e6845b 0x15144c887ed0b86 0x1efc09843419cf6 0x53c12f814903ae)) (q (w 0x45408b8341101e 0x189c2bc8d1f0122 0x3a0208ac00d1bc6 0x1ef408a8a3916ea) (w 0x5240a7809103ae 0x3c2bc800d1a3e 0x203c313825f1bc6 0x4561a087cd0682)))) (q (q (q (w 0x1efc08a800f1561 0x3eac3e6800c822b 0xf4a08bc11512da 0x4c60be8297062a) (w 0x3b7408a87cd12d9 0x37a208ac545022e 0x45e21e8435033e 0x285a0ebc7850dc5)) (q (w 0x2f9400a425f8662 0x10f6103824a8683 0x2a3c87b861d21a5 0x310c0438098893b) (w 0x3b7c40d82e50b7e 0x27bc568409986c6 0xd9c1ae849c894f 0x16ec40c87d30a8a))) (q (q (w 0x2b1a24ece8d0a8a 0x1efc87744a7894e 0x3540ce45479df6 0x347c233878a833b) (w 0x15c678085790afa 0x5960b283a71989 0x3b822e5cbc1060d 0x17c617582011116)) (q (w 0x353a31ac20102c9 0x454313800d01a6 0x1d43bb469d8b86 0xf4418c471380e6) (w 0x1fb431d8d068ecb 0xcd417586348edb 0x1dee8528d188c6b 0x1e8e49f8df70e49))))))) (q (q (q (q (q (q (w 0x1e8a3e6c5ff13e5 0x18a42be47a3915a 0x16442b447d181a6 0xa2c6b747e78f6e) (w 0x5fc63a8627019e 0x6862d781a0901b 0xbac20584971569 0x51e0a38d42892f)) (q (w 0x22665638d9b1431 0x29c2461cbf315a1 0x10965358e2b084a 0x23b653a854914e1) (w 0x4412320c64115dd 0x6c435248fb8bf6 0x28c43028a2c923b 0x28546e48a2092db))) (q (q (w 0x6c0aa49759422 0x3ce00e80f28037 0x55a0aac01d02a9 0x2b46a1401d803a) (w 0x5460a88d42815b 0x350a063c0c71a85 0x52c6a140c98192 0x5160a28d428297)) (q (w 0x452067c0cf1a85 0x3bec015415799b6 0x25f63bc896e8057 0xfea15dc2bb0f41) (w 0x3bec33a43fb865a 0x1e863bf8f688ceb 0x31aa4cec0251639 0x1f5421249a58faa)))) (q (q (q (w 0x26d61a68bde884b 0xda3bdc32d0ef5 0x65c7be40379a4e 0x1b9c53141938326) (w 0x2d8417f8dc69397 0x194c0c5868685ff 0x27ce1f387f893df 0x282e30c80bd13e9)) (q (w 0x349421c82c70029 0x2ff46ae81cf0a3e 0x1ec43a58757177a 0x283617285411a72) (w 0x59c20483031e11 0x143415388568607 0x92c02488ac854f 0x2ecc09883d30526))) (q (q (w 0x1a743138edd001a 0x10262e187d106ce 0x380234ec7bf14bd 0x395a03fc76d00fe) (w 0x1a746914a1b8b86 0x1a742414a21944e 0x1b242b2448394ce 0x298c34e8d908acb)) (q (w 0x74440f8b968d93 0x195c1f487fa9473 0x29461f28da29497 0x38543d5881f0a1d) (w 0xbac1f94a6785ca 0x204c65e4a6b8666 0x1a1c26f8c2e94f7 0x14dc3d34abd8d0a))))) (q (q (q (q (w 0x2b1639a8aae9587 0x1eaa58ec5c71bf5 0x13cc2a14b218f0a 0x2c9e10490488a87) (w 0x5208cc2f50231 0x1e146e887851d3a 0x181417f4b4f903e 0x2dde39a8ad296a3)) (q (w 0x1e425e0c7bf1589 0x525efc7a919a6 0x1b8a5f2c66d0cd2 0x525f5c785176a) (w 0x2b125f9c6630cce 0x14dc00a4ac58f8a 0xfdc0a7838697f3 0xbac5c98e5e97fb))) (q (q (w 0x2b165628b769727 0x1ec25bbc60b1965 0x3ba46aa4c018a82 0x207c1728c009837) (w 0x2b163738ac4985f 0x312e23b846316c9 0x1f545628bc11921 0x2f0670f87da958b)) (q (w 0x3ffa62cc3e91d05 0x8241a04c6988ee 0x4b409780c7038e 0x11ec024858d0082) (w 0xfa4655434188ee 0x6761ad819c88f7 0x1eb620a82cb0f59 0x1f4c635cebd1669)))) (q (q (q (w 0x31e62a085c50f62 0x31f640c85bb0fa5 0xcbe197833b1411 0x356219dc1c90029) (w 0x17fc8224a098442 0x32ae3cd86e2990f 0xffe062800907fd 0x292c42b8d8713cd)) (q (w 0x2cc60a78b3093cf 0x17cc2fa85170029 0x2b6a598cb3119c2 0x2c2659c6e71fbe) (w 0x1de43934cbd8196 0x16ac0f38ca4998b 0x403c31a41e78b62 0x29e44de89f11332))) (q (q (w 0x16c66a58e728b57 0x1ec231ac0c70161 0x150440c8be90102 0x1ef43df8b348f63) (w 0x150440c85c50096 0x21c28e8f3493e3 0xa243954b35996e 0x13346d787910f32)) (q (w 0x19e25f4cf352172 0x1aac5f480870106 0x4840938a8f1e5e 0x118c2338b3519b2) (w 0x17143e985410f76 0x20643df87bd13e2 0x15fc09084aa966b 0x20643e98541166a)))))) (q (q (q (q (w 0x2ec2090c9f10b8a 0x383251ec647147a 0x1e4451e87b10e9a 0x6b40d38f350ec6) (w 0x9ec33b86790106 0x1eec3de87bf009e 0x1924356812117b6 0x12ac09386ab0a36)) (q (w 0x15042e287d313e2 0x28f23d8cdeb1032 0x32fc79a818f0ec6 0x192433b86790106) (w 0x33541e38080831f 0x63c00f8963010e 0x18c629846b1a02 0x46c32281cd0d56))) (q (q (w 0x1eec3de87bf009e 0x27c45ed8541001e 0x1ec409085c51032 0x49c7228cd88237) (w 0x20643e9811b194e 0x1ec409089f10b8a 0x19c27c8c528237 0x20642a087b10236)) (q (w 0x1ef43df8e168237 0x1e346bc41218b8a 0x63e3de811b024f 0x1e3a322c991009d) (w 0x1464266478d9352 0x2fda266c7270e56 0x7247db45198c5e 0x146629f85188f63)))) (q (q (w 0x3bbc06a8bd91a09 0x1caa4b1c35f009e 0x3fc2b645858b0a 0x171476440ff864e) (w 0x26a63de8c049323 0x27c614b817d00d1 0x15fa266c01f0999 0x18747384a3d8192)) (q (w 0x211e42387e8966b 0x1db64238f0f0ed9 0x211e35a82f91115 0x17ba47dc64f11f5) (w 0x5d8c033069e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1008898684031033397),(5,1801489334609272867),(6,1139531116745236628),(7,16980582641),(8,14020088499304699273269),(9,968391031027835033),(10,13825851550),(11,905329640121639065),(12,72846303955395498699202713),(13,981874339568910491),(14,981891933634003099),(16,131953475919929),(21,1121522765751042260),(22,810737553594581141),(23,12080996517),(24,121510263562434),(25,120960977551519),(26,990910129816936596),(27,28685404098480700806685067872293032377716230455302),(28,1468216364308684866),(29,762597965935537946531792830500),(30,1008928926440472727),(31,69520651088250305569431705),(32,532378297377640527027114287255),(33,1711436585461309493),(34,145140367032329),(35,13423018121),(37,11275534473),(38,13423149193),(39,136904634491092),(43,15532428756830967447572),(45,15089778950057228369924),(46,8781708647608557986005),(47,554662426678488026637833257096),(48,74961259993876903796998308),(52,13691617436),(60,14942214005766452543494),(61,11364045560524539576340),(62,229256563884124),(63,1153060608600088757),(64,7084405511049885106344),(68,61662338072320388378099860),(69,11363613216609780801565),(71,1252017190694215701),(72,98966449619093),(73,1117015867252736089),(74,1153060609002537121),(75,8818115693111492984892),(76,616566986126437288467179774121),(85,106663500767381),(86,106663500800149),(87,14362566807),(88,873787398487720084),(97,10182836931263069331474),(98,10182981046451145187346),(99,873797844385079445),(100,959373384130699413),(101,873797844385112213),(102,959373384130732181),(103,959373385405841557),(108,1121520015763841193),(109,116558635663509),(110,172884212901781024479055441938913173749764),(111,1071985916682657967),(115,1252017190694215698),(116,1042421683670049160505687867412),(117,76473450488745644479127733),(119,968380583385489559),(120,86871620378773),(121,117660831645847),(122,122609909039255),(123,1144045712696983711),(127,462835528463515038355910204440691402391577),(135,84628054252200188509888520),(136,31060344489174630292875169702822705561915982135300),(137,534850852614991881575043637396),(138,139104932937947),(139,633893008114343298656281952408),(140,229255355711523),(141,9187564039926101573800),(142,9445872508951267573973),(144,9187491972986550427784),(147,136905305669800),(148,1153060608667295931),(152,864795044787560597),(162,873801142919995547),(163,986394981894955163),(165,873801142920011931),(166,986394981894971547),(168,986394983572717723),(169,4685968426419324624922),(170,981891931754954907),(171,139104932815041),(173,237708063293524586463538315270),(177,32154429949899951024901591935461058236787495845892),(178,172884212901781024479055441947709266771972),(182,1072083882451229714027357880345),(195,28685292827509674815923575552947507181664432521234),(196,77380144826425672142758046),(197,210015244001311),(198,1062978719441445059),(199,1121520015763833000),(201,777501304935034428975435186207),(204,130869688240410236721250326),(206,4543794605697329718690700487499912),(208,1013428127551529110),(209,4686036004055584063548),(210,1085498917742534847),(222,123156577591392),(223,10625756950164884652056),(229,1135030266031145053),(233,864779649745649816),(234,1008894837821505688),(235,1085494517078212766),(236,4543804502870746586786549281783956),(237,1008911880453062808),(239,11363464596172608692259),(241,981901278274281512),(242,11806208974138999431207),(243,1121515618656297053),(244,1342132618984276011),(245,128451984121095870547787811),(248,15436439719),(251,990910129817329860),(252,188186834760201105790816354310),(254,14647093112288856678418),(255,1085496718316322982),(258,10773132750418941878306),(263,94569275629730),(264,17047289982),(270,10847144907794660253730),(275,126455515512999),(276,126455515504802),(278,2576175532481275655489400267128836),(279,1121528813467279513),(280,12544200351321898524740),(281,39881505382411488973503111955686866964),(284,6490925730759509727213542756122683),(286,11216124843407670870056),(287,1144016572014116915),(288,55617229322867031479206024),(295,683372221236001323004608028690),(303,1008889885857620021),(308,8523323606392395554974),(317,2039934),(318,11806208975238511042597),(320,8670969634721742938284),(337,314474552489432264189546004505),(338,6491123774564741343056225133461536),(339,117572131562575955409108998),(340,1342104577746755623),(343,130306356609221),(345,210015244501039),(347,3615931169354604281894),(348,17780270328602092265278209970992627716),(349,1157557611157397679),(350,8264952076525810425908),(351,1531277205727518793),(352,616563661100745935929900343489),(353,75264524615074074403963049),(356,8781505959233354866731),(358,972894630185246873),(359,9777116656828877504516),(360,11216124826914795126824),(361,17047691390),(362,77378779596215884843425952),(364,8523265057948710543496),(367,959378883769442473),(371,864788446912544936),(372,1720480623255085166),(383,69288544809297669871829915955108036612),(384,127243427452557489923858453),(385,2210970832122262282171002390708228),(399,6936804533563641110676),(407,98966247514153),(413,1013423178809458849),(414,105564391546937),(416,37388898624462876556630497087651520601),(422,1121528811856863385),(423,1008928926440472734),(427,959372836119945369),(436,14093884488297558556731),(437,5030532815756409343310322390450324),(443,6491148519160537985221788831162394),(457,1139522868662984858),(460,11437481281887570165810),(461,11363577187812560371741),(464,7646782895129759473395760938139652),(465,11363487114170745593876),(472,1541621604640814286542195166150660),(474,38387453542908282603651134),(482,112163139592373),(483,139651869835455),(490,76171108344352201986490524),(491,5192920838652308857113610638590108),(495,96717644530287048760139807),(502,14093884488297558581339),(505,14094708658021329158175),(509,292766414929133588),(510,139650863194298),(511,3501622658611193589859203467763243903359320085),(516,5132066190059984538305297040875673),(517,105565197107257),(523,1724947384007925813),(525,29622261658783013325389849),(526,572019282264277054),(527,139651869827258),(528,9334921801040624099485),(529,855786744947400861),(530,940902137525071708801393852509),(531,572008834085068822),(532,132507192090782),(533,8892402629995650359485),(534,8523328119890110873736),(536,1008911882332151963),(537,77379554481081765521383625),(542,6789194547778630738056),(547,9371810783939551150250),(548,127243058445614023782727747),(550,119860593516741),(551,126457461932231),(555,1720444882952659003),(557,31133234452349765762490418),(559,3320792278522405650501),(560,76169411041232688092758165),(564,112163609419970),(565,116561924366530),(566,115461271264321236297048158),(569,66526359494661),(573,1720444883153985567),(575,4464548966684787482649),(576,8744797139563191902377),(577,16107651130),(578,1004422027338637506),(579,1720444883154198593),(580,1035945575462789314),(581,1035945575865442498),(587,5111697116492337430621487546933268),(588,927847638929727662),(590,1121524965176991913),(593,1711436584052023349),(594,11438125345562350256166),(595,9371999958216127406176),(599,1966248),(605,6815642328223758437716130326216744),(614,8707921668563799457955),(615,2892123),(619,4685914399168258383925),(620,67103500542409781271888052),(621,7343049350197241128486661276581930),(624,7140250009032021575736528674111565),(625,869297544567824553),(627,83419239239165634297397269),(631,869298094726267039),(634,1040424983753687203),(641,58492846981491014125376546817803092000),(642,115465402853035462873514063),(647,123159329726664),(648,846779545894019226),(650,102266125508775),(652,5192893613643810487965164768559256),(659,10441334571815429300290),(660,13423149177),(661,17046683768),(662,106389641527148872808865817),(663,12396716465226540220488),(664,9298113881829974696000),(666,871577495398877371008102924376),(669,1085498367852109997),(673,1008927826593300680),(674,16711901396),(675,136904902041703),(681,118761550749717),(687,17047027838),(689,314474551308664978344769536004),(690,762600988545306953025147281458),(696,8634062633576015929516),(705,71335294173754012357468323),(706,1062978719307047082),(707,93095331755526077289029685),(708,11437945198278921879590),(715,1117009269243445337),(717,1008922878186299481),(720,4685914399168862527547),(725,69520318749591361011753001),(726,990910129817165977),(728,38386973850978080128409625),(730,1387144423384981540),(741,37782326334113491792052260),(746,1153054011731828909),(757,8633932013241286017178),(760,3615931169354671366185),(781,1947341606001797778061369811271684),(794,7158151941202637955222),(798,1076483471210889374),(800,1144052856703123519),(801,9298167940976811221148),(802,9445872513349649653976),(803,139650863153215),(815,572013783833788475),(818,563010433741979690),(821,14056855885013754445856),(823,1144037465621479638),(824,3514721),(825,314469112544627461185776255008),(826,72544257098552912425738442),(827,119861130461267),(830,299610809463487925791524094008),(837,1396151622773940246),(839,37782510954696409776357408),(840,1157548814259364036),(841,569517707961677441962400579778),(842,4612172441275964235802),(844,4686036005155095937084),(845,72846451614928575923609761),(846,16711630906),(848,13355938164705535516714),(860,1878057675569782834),(861,1896074272699867186),(862,9372022455321128034474),(866,126035128795223068785655858),(868,15436562490),(876,13208440772759499882534),(879,1753214),(886,8892389111500925165755),(887,130857723322443),(890,1148557009039925420),(895,1144037462735388731),(896,16711680064),(897,1892359),(898,792320012116377257676477235225),(902,65289410719595254227607702),(904,14130620340011451170884),(905,13503521126143666995231),(911,66801121355909952204644488),(921,37782326334113491792052244),(927,117661368910023),(928,869299194237984938),(929,1067465274222354596),(930,1148557009375371445),(940,14020669548871533035612),(941,1071985916682657962),(946,1139511872942481556),(948,1153060609002799285),(949,1013430327178862740),(950,1153060608600088763),(957,2576175524320915692624561813110788),(962,132507192058014),(964,1062978720179380399),(965,112161730027669),(966,76775645059171101783130275),(976,72846488553440075501289647),(977,76171182144862936817533125),(982,53174312725014208473401163096372215840),(984,77379554409009875885883551),(988,237501088940082),(998,4686036005156035502171),(999,210563054059573),(1000,986407079945412761),(1008,1711436584052072493),(1011,102763159216209064656003092),(1022,1032561981677167196013498253316),(1025,14130642861308592717856),(1026,314466089898014509988858830907),(1030,76472712510875412037148821),(1032,9335137998564702724284),(1040,1724948480231145494),(1044,14351864145614343290884),(1045,1860056471602683969),(1046,14499438098204019703812),(1047,14499483139698522718212),(1048,14647012050793696116740),(1049,14794586003383372529668),(1050,14794631044877875544068),(1051,15089787958356128956422),(1052,14610172612439680614406),(1053,1693419986049474585),(1054,1116998264529788969),(1055,3514709),(1056,3547457),(1057,11363487115820214427668),(1058,104575662488404121520398365),(1059,227054654545955),(1060,8892402629445357707420),(1061,14315015698961427202052),(1062,517250301749835605491336490396707723460612),(1063,14610163604140780027908),(1064,14794640053176776130566),(1065,14942204997467551956996),(1066,130869835760325128897200163),(1067,14351918195407746891782),(1068,116561655308372),(1069,1720444884026400827),(1070,127243058301481241373081635),(1071,126034132481866612198375459),(1072,5),(1074,2285845),(1075,3252501),(1077,96717644530288698228908057),(1078,3186967),(1080,227057674862657),(1082,126456723087424),(1083,3514649),(1084,3186971),(1085,3219739),(1088,4612100382032457539620),(1089,233103042428978),(1091,16912449656),(1092,15503720512),(1093,227055728476210),(1094,231453774987314),(1095,235302065684530),(1096,14130629349410131845146),(1097,210474893807931214330339803142),(1098,3252517),(1100,113647513554938936351834165),(1101,1711436584052072507),(1102,3186987),(1103,3219755),(1105,3285291),(1110,13624737989),(1113,3416373),(1114,3449141),(1116,12885737536),(1117,3547445),(1118,99517682000020),(1120,3449143),(1121,9372081019710080008285),(1123,3383611),(1124,3416379),(1126,3547451),(1127,4612231013362437890104),(1128,932356736383549611),(1132,314469112544483328403635109920),(1133,1022595298862900288690424864850),(1134,3416411),(1135,98966248038457),(1138,3187019),(1139,3219787),(1140,539067419000905798761328439263165797466151),(1141,9298244510966770606236),(1142,981901279884894272),(1143,229254751731762),(1148,3252569),(1149,106389051204313617334280223),(1151,72846082535912671599263897),(1152,3449173),(1153,210564597612600),(1155,1071985918628978861),(1156,990910679573160136),(1157,581899828622128851009372848280),(1159,1153054010590732464),(1160,435611942594511115660230510666111464570905),(1161,118761551593629),(1166,8302034753247350751265),(1167,11363757331797856657449),(1169,3416421),(1170,3449189),(1171,3481957),(1172,3449191),(1173,210022760964158),(1174,3416427),(1176,3481963),(1179,76171182144862937220243660),(1180,131956831846452),(1182,1711436584052023325),(1183,76171182144862936817508547),(1184,1117015866313211993),(1185,1116976278525190201),(1186,1711436584387567645),(1187,76775645059171102991573206),(1188,210015244501051),(1189,1720480623255085150),(1192,1878059875398467634),(1193,237713202851774099552966148102),(1194,1139534415213011092),(1197,1035950524204638402),(1198,106389051217826614904102937),(1200,4612231013361833705528),(1201,9187514497031665524889),(1206,8043735271625733152808),(1207,1085498367852232860),(1210,114857251004304198411452440),(1214,1085496718316355740),(1215,123158724927584),(1217,1387210943570026501),(1219,767606846989047481374020403218),(1221,8892402629444485013660),(1224,1121520015763841205),(1226,93090424349585941761245209),(1227,77379554490089514330497177),(1229,14499523693536048365572),(1230,1541626556400713137611967782060038),(1231,846777897163497635),(1233,1896072073475285042),(1234,114856586948539145317204093),(1236,16712073430),(1240,136352327589952),(1241,1342130966160039973),(1242,5050916747929701221928998108733593),(1243,118209580417076),(1244,102763159162152673310318617),(1247,959372835851509917),(1249,72846562344929316084162736),(1251,15436791929),(1252,810733705035440277),(1253,126456320434234),(1254,14362673273),(1256,15906611389),(1257,92362533806097),(1258,12765570287955625025562),(1259,9445602263833278414911),(1260,1616862092395864126),(1262,72846082657525256110481568),(1263,128658296479850),(1265,4686036005155968368732),(1267,7890803160397856611305057127890950),(1269,3137847),(1270,1135030266031161437),(1271,115465402853035462873514015),(1272,112162870960277),(1273,1720444884026400815),(1274,36573400640615597048528916),(1276,4686036004053637832726),(1278,1117010368755073113),(1279,77380144799410672119767247),(1280,4686035995257544810518),(1282,1711489362824798267),(1284,1040426633021120648),(1285,309521583074398219282258567193),(1286,633901773564549390001686151337),(1293,1121528812662169753),(1296,12483625018),(1300,105564391546944),(1308,8892344059559786389657),(1310,7969952814328316182681),(1315,954862088324022309),(1317,1720444882751332383),(1320,8518926508087076332433783249747972),(1321,8670969634170376511647),(1330,8634112156673470488634),(1331,72846562344921619435626665),(1333,14094708658025691258911),(1341,1139543212648308949),(1346,9298167940976811278509),(1351,1121520016971964564),(1374,32154251543938362779916461161019725520770653274116),(1377,9445818464107209810121),(1378,15704498285),(1386,1720514709994324030),(1390,1080992568865448047),(1392,9298212981914779746415),(1395,8818516559115780169864),(1400,1720444883556851791),(1401,1117015867253227609),(1402,16644964582),(1403,136355549855864),(1404,136352328220729),(1405,864794493554991161),(1406,1008923977697927257),(1407,1139515171880214698),(1408,196271215050812),(1409,14462598659850004201478),(1410,1582191371073917402547305542893572),(1411,255039224581416696507137130500),(1412,986402131136774339),(1413,1711436585125814325),(1414,1711436585461358645),(1415,210015244632123),(1416,869299194237984922),(1417,139104127639708),(1418,2761035),(1419,3383607),(1420,3088695),(1421,210470662604424519479910858758),(1422,72846082657517008967696537),(1423,1062978719374139562),(1424,8892393620047616409758),(1425,1148557008972775612),(1426,93095774477393747963609190),(1427,72844901903755708244213923),(1428,1121499123700572329),(1429,2089200),(1430,8781708646508911755420),(1431,8670969634721742938274),(1432,990912327162749082),(1433,8458220421365709051710911130804306),(1434,1013430326977323167),(1435,111063963557957),(1436,140754468577483),(1437,1630363545428901930),(1438,4612181473215237333045),(1439,1630371791967707210),(1440,1085496718316355754),(1441,1071985917487964323),(1442,14130498728526183047193),(1443,1071985917353828522),(1444,11363757331797856657444),(1445,239462111712264469002336358348481760792121526676840466),(1446,1153060608667033781),(1447,8892393620048757399710),(1448,8458074317238877317863678712791044),(1449,4685968424769855832102),(1450,1387139475112869893),(1451,11584848046354197815322),(1452,990910129817362633),(1453,1711436584387829820),(1454,3383679),(1455,207266465562686),(1456,3416405),(1457,2793781),(1458,7859218307790176329881),(1459,139101912703165),(1460,544757999817130445397331189810),(1461,11363464597822077575204),(1462,72844901930781155104465056),(1463,8892199939422498898056),(1464,9187564022331767832712),(1465,1058467972921188506),(1466,9187383865151929393302),(1467,1711436583984865309),(1468,77380144655277889508679840),(1469,1720444883154198590),(1470,1148524020402397338),(1471,1400655222199984169),(1472,14094370921041806483550),(1473,3416445),(1474,3121529),(1475,139104395894977),(1476,11363464596172608577555),(1477,118479416146543790858043398),(1478,990910679573176515),(1479,1058466323385409690),(1480,9445881516151260635312),(1481,3615944689499402313753),(1482,1139515171880214682),(1483,77380144655278988214927513),(1484,169883070087230),(1485,38387859321729511548502072),(1486,1270064574820999191),(1487,210015244378174),(1488,1144036913785069742),(1489,309521583406484639259858272312),(1490,3449209),(1491,990910679573176521),(1492,1013428677710029001),(1493,1396146674166259734),(1494,1071985916682657955),(1495,115465402853035462605004832),(1496,8265132257350786859210),(1497,8117553799512148492474),(1498,113262516822174),(1499,14094348405790032576606),(1500,194072326029406),(1501,8191327264457341755544),(1502,139104396091548),(1503,9445872508949925273776),(1504,37782326356634788933599264),(1505,983045),(1506,1720444883556900943),(1507,8265114239652265730206),(1508,1139540462862295221),(1509,1387139475112755220),(1510,229253677752355),(1511,7822248249101095469207),(1512,14094366441083625267294),(1513,869297544769216676),(1514,77380144655278989020307616),(1515,208915598319661),(1517,1153058408905482393),(1518,210015244501057),(1519,633902075796053851399305691310),(1520,4686036005156035461182),(1521,242665567545643949252132880409),(1522,122610245099694),(1523,231455318540353),(1525,8892371088304913244318),(1526,231452701007907),(1527,93091752596224042141425684),(1528,7527113854721228750996),(1529,123710025162926),(1530,1153054009651191984),(1531,633893310309008307953239031960),(1532,1085482422651699358),(1533,15436677288),(1534,986394433884217503),(1535,1153060607593291933),(1536,9445818463006959935664),(1537,11363640238757300838436),(1538,16108011734),(1539,9445818460257039810735),(1540,116559507824724),(1541,96717644530288698296041501),(1542,1117025214779031651),(1543,132507057873052),(1544,14228742341),(1545,470968576149796767899684002923542193684484),(1546,63473212942080005790860637184259653638),(1547,8744810636617775857818),(1548,1711436584052072501),(1549,77380144799411771429953708),(1550,208915598762076),(1551,9445602257235134111805),(1552,76473450412163558012264601),(1553,104466155413658),(1554,11363739320698083385380),(1555,128656686538949),(1556,1693419986855043137),(1557,1071983718196175017),(1558,8892159402078050238600),(1559,8892393616748611903657),(1560,14130485216627722174490),(1561,208915598762044),(1562,13355938164155175510058),(1563,128657827389637),(1564,1396151622572638230),(1565,36573252940546272940818452),(1566,1148557009375559868),(1567,15705358435),(1568,8539877397150623018251541989605380),(1569,5050889509319422138379444520599721),(1570,210019539738718),(1571,138555109474428),(1572,1085497266528452719),(1573,7933059328929743315097),(1574,2089080),(1575,1139543212648046780),(1576,1067456478330593434),(1578,9371810764144247578657),(1579,1121517267924459668),(1580,115464222261397151128420383),(1581,1693419986049572889),(1582,93090424309049696622772249),(1583,106389051217826615239647257),(1584,7084401006900703273116),(1585,14647124667723489001476),(1586,1396151622572638246),(1587,1396172513696243753),(1588,7969961830874359603395),(1589,348487363595996818521644812376416324034712),(1590,139103322218668),(1591,8892389109849510027427),(1592,38387859321730061505667097),(1593,38387859321729511347200025),(1594,139103053717676),(1595,9335137974922652352688),(1596,42540346781867051244283645901013516440),(1597,15495828025202067570717),(1598,1121528813467639992),(1599,1414200106009714714),(1600,126458065264724),(1601,1085498367852257482),(1602,8892402623947866644656),(1603,14020088499305101828141),(1604,123156108107928),(1605,1720444883825385566),(1606,1711436585126076507),(1607,96718677547956825963823152),(1608,1135043461243666541),(1609,1153058408301600949),(1610,11806479192865622130736),(1611,9187491977383724146837),(1612,1153060608667033787),(1613,1062978717293699247),(1614,1396146674166276143),(1615,93700016026272172398280742),(1616,1153054011731583152),(1617,136904298733721),(1619,77380440019376194557911200),(1620,93091900048575593386844185),(1621,9482711948404526203046),(1622,210015244525599),(1623,1396176911138701359),(1624,9445602264933326889115),(1625,17046683769),(1626,1711436584387518493),(1627,1035945575865442501),(1628,1071986469458534605),(1629,72846451605919179122172091),(1630,7158151941202839290006),(1632,15436775508),(1633,15503884372),(1634,1085497268340842666),(1635,131956832010312),(1636,16711843924),(1637,65289410679062857581273236),(1638,209465085984824),(1639,1736788),(1640,8892344063958369771673),(1642,1153054010724966576),(1643,77378373745326615895974041),(1644,9187564039926101622920),(1646,1067474619869798548),(1647,8892344070555641102472),(1648,103366643802266),(1649,9150593986731625611357),(1650,1396149973305196582),(1651,1144037465285902431),(1652,98967321780281),(1653,12544222869319833788441),(1654,14351949740946371952644),(1655,1071986469458256035),(1656,93090424349583742737989661),(1657,102265856663610),(1658,29621708139352918277373974),(1659,139101912670389),(1660,421968579602586680978829017893690633486342),(1661,4685954936513512489010),(1662,15436791907),(1663,1878127502812659762),(1664,138554371817629),(1665,12544200349672429731917),(1666,959370087072440473),(1668,16711860326),(1670,1541621599501957116888347532460036),(1671,1121513417821560985),(1672,106389051217824416216391709),(1673,1013430876867567764),(1674,1878054926186668085),(1675,1008928924963709084),(1676,1396151622773940262),(1677,15436415097),(1679,1053963273782206618),(1680,209463542431794),(1682,9445737374571684036767),(1683,11363577187812761837597),(1684,34897589212001704645165698500718380453272802607108),(1685,419241834482153723785581903619685368332292),(1686,1724175665335251888982071854546948),(1687,15121510078609214046209153087049875460),(1688,572011035054719035),(1689,1139543212849717450),(1691,210021687222331),(1692,8892402623947866644649),(1693,21103076649220553042591711637287256068),(1694,1396185707433099286),(1695,10441091348295003054098),(1696,1751954682080706564),(1698,1058458625998438558),(1699,56498437072915586417976205945428394004),(1700,11437553318590484463654),(1703,1139539913106489500),(1704,1085497268340482223),(1705,14094708658021329158191),(1706,77380144799411771899814089),(1707,106389051217826065685258313),(1708,779215655409049736),(1709,11363487114170745634861),(1710,72846082666534654589804701),(1711,1878059874593038386),(1712,569483248557709473859642834972),(1713,4464494904794943995929),(1714,1720444884228038715),(1715,1720444883153936415),(1716,16913473660),(1717,109963243364409),(1718,207264519176242),(1720,1693419986855043128),(1721,136355146301539),(1722,11363640236558076231700),(1723,15705227363),(1724,16712073328),(1725,31057991499217333532818073915550196949525066727428),(1726,7708093142835769205414487828946994),(1727,242662847204281874212022796308),(1728,11437553313642279329817),(1730,12544200349672429494291),(1731,117572721930475793989894150),(1732,37782916629923850497703956),(1733,2039815),(1734,1121528812863496376),(1737,136903762026520),(1738,9150639029325103300719),(1739,9445818463005819019437),(1740,7748194934382456952470509958856710),(1741,1693419986854780953),(1742,12080578612),(1743,1693459023209111640),(1744,1720444884228071486),(1746,98967321255976),(1748,756688304107593768),(1749,4686035998008068759605),(1750,96717644530288698296041497),(1752,15436677241),(1753,96718677547956825762471984),(1754,139104395993269),(1755,9187564034979171672167),(1756,1693419986854805529),(1757,14351972229807048187922),(1758,1711436585058869325),(1759,1711436585058607149),(1760,1693419986049638456),(1761,14020088499304699224117),(1762,792374714829109685930913316909),(1763,12544348970109601751060),(1764,1711436583985127484),(1765,12544200349672429731907),(1766,1139513522209980564),(1767,229254751756307),(1769,1085498367918350385),(1770,1720444883825385534),(1771,93091900048575592447320089),(1773,9187564039926101582008),(1774,1387139475112747028),(1776,1387155418031357977),(1779,8744747601617900372123),(1782,1153060608667197621),(1783,6863004042621630111892),(1784,1139543212715417813),(1785,136352327213109),(1787,130305551278274),(1788,76170997605355808047456415),(1789,72846082657525255842046112),(1791,9335137998563561709737),(1793,1153060609002799291),(1794,139104395993275),(1795,9335034398176925941915),(1796,1878060973500547109),(1799,112162871140533),(1800,918837140670292132),(1801,1062978718233223331),(1802,9445818464107209695401),(1803,69521204585165703364550792),(1804,8523188488507969790088),(1805,990910679572979865),(1806,17114398841),(1808,14462751801482010001480),(1809,933445177037821636662268747858),(1810,14647012060140618694660),(1811,1139516821349032106),(1812,14093884491596361637947),(1813,1711436585125814331),(1814,1720444883556614191),(1815,1711436583582212125),(1816,1711436583582310429),(1817,837759151493054619),(1818,8892398125847408255189),(1819,1387141674337476628),(1820,11363757335096391540756),(1821,1153060609002922204),(1822,6789212563826609037448),(1823,4686036004055785627713),(1824,11216124833512066236456),(1825,12986998773583127879712),(1827,1711436585126076501),(1828,4686036005154961473596),(1829,878300893853974677),(1831,1153060608666935469),(1832,959370086870974617),(1833,1071986469458370723),(1834,11476992165),(1836,1396185707835727910),(1837,1711436585125765173),(1838,959366237774971033),(1839,1387155418501259289),(1840,4612172439626495467540),(1841,106390158162085375443140688),(1842,1387177409069359140),(1843,1396185707433099302),(1845,131405465313438),(1846,7416419876731041923225),(1847,7416460409127688241305),(1849,14093884482799194873915),(1851,138553901514876),(1852,11585118260682169860122),(1853,139104932831451),(1855,2089081),(1858,11806479210458210852889),(1859,9335119983615631859861),(1860,1135030266232471725),(1861,837768498012176421),(1862,2040048),(1863,4612172461069388365874),(1864,12483723315),(1866,7379490355938111815832),(1867,4605276765550311644441555680910001317462802438),(1868,4686035996358868475963),(1869,7379526388583622803608),(1871,855786745148817573),(1872,1004412131129745566),(1873,38387453497865138430525490),(1874,38387453497865138430500914),(1875,8523224523902394065032),(1876,4686036005156035239995),(1877,1067474072463122637),(1878,864788446912536744),(1879,1153060608600187068),(1880,4686036004055584309313),(1881,873787398823288983),(1882,1396185707432951830),(1883,228706942304315),(1884,9445818463005818855593),(1885,11216124826914795118632),(1887,1085497264380436561),(1888,9335137999664952647873),(1889,109963243364404),(1890,1117015867118518361),(1891,126455917781044),(1892,1121520016770474165),(1893,72846082666531905810735257),(1894,136355549446196),(1895,8892402629996791210153),(1897,8080592741425252499626),(1898,120960977461407),(1899,1711436585126027349),(1900,72846525401904322818277536),(1901,112162871017627),(1903,1121528812863496361),(1905,1117019715409215577),(1906,15436792008),(1907,986405430141468826),(1908,123709890928812),(1909,8302025742198999892116),(1910,1153060607929000124),(1912,1139541563380416668),(1913,1711436585058967637),(1914,314474552895283151809292992537),(1916,9298154414233064259749),(1917,255),(1918,9445602263834016809135),(1919,103915929772194),(1920,121510733455532),(1921,9335137999664885350570),(1922,1085494517682479270),(1923,255041340828965965948392701956),(1924,2210970833029067331860461986643972),(1925,1878086265287966779),(1926,16107880569),(1928,14362935417),(1929,626468994619286449688080244892),(1930,139101912670395),(1931,112163139592379),(1932,37782916801080430097506354),(1933,231452700983333),(1934,15436791976),(1935,105563317805113),(1937,1693479916614393944),(1938,1067459227311104173),(1939,38387453493361539474391072),(1940,8892402629995650212009),(1941,8892393622246639657129),(1942,1139534415078301844),(1943,1013427025690697876),(1944,1878069771338784859),(1945,1139534415078531225),(1947,109964048670784),(1948,9445818463005819003055),(1949,96718677547956825762471968),(1950,77380144799411771899830473),(1951,959378882964062357),(1952,8265096210405583953978),(1953,9335020892327054221465),(1954,14362820659),(1955,4686017981960090509368),(1956,4543787174429467893747834472808596),(1957,8892159405376853581960),(1958,8892402629446632571036),(1960,136352864600167),(1962,16644964566),(1963,1121499673456353443),(1964,6490940593293536096501609198829630),(1965,11585118262331840045082),(1966,1117015867253129305),(1967,102265185853589),(1968,6678514083336373452936),(1969,72846562344933714600403120),(1970,129758144225455),(1971,14094393462682865885246),(1973,139654083887225),(1974,860290344910356643),(1975,139654621692030),(1976,9335137999663073337517),(1977,139650862145595),(1978,1008923978503880793),(1979,846776247090618516),(1980,1144013269855313977),(1982,777501304935034428973220593690),(1983,918840439003709588),(1984,918837140468826260),(1985,121508182917277),(1986,918840439003750548),(1987,864793395117137981),(1988,1117010369560379481),(1989,115461787773155301506318398),(1990,11584929111147557642266),(1992,9371954898027645567102),(1993,52177918696914427649436388845980712978),(1994,1062978718233223341),(1995,9335110967620284145837),(1996,72846562340428466443952315),(1997,1139532216458059970),(1998,115461049885357062149365854),(1999,945855711513664509613915856992),(2000,139653412798585),(2001,999919527222878402),(2002,1013428677709832349),(2003,122608030015637),(2004,8117526769666905809044),(2005,8634062631925674623125),(2006,14130485216627722174506),(2007,72846082657525255842046111),(2008,42540326499454122751438858546780045464),(2009,1040442578087477443),(2010,131407344656581),(2012,131956831944768),(2013,846777897163530409),(2014,138553901154425),(2015,1144046262788341919),(2016,139651399532665),(2017,779216205366214819),(2018,11363739317948901638164),(2019,762643606390343990755371401236),(2020,788223404620939427),(2022,14094348402491497693278),(2023,14020489371901022273595),(2024,129758144315567),(2025,9298194964216057405525),(2026,74960485181075215703277716),(2027,633893007081312119729128022171),(2028,1008923978503266397),(2030,1387207645035118597),(2031,17047543934),(2032,69822882466592219106410649),(2033,6369414459848786694579663816376346),(2034,126455917781049),(2035,1058469622255935695),(2036,5152326322788185503389830497353930),(2037,9371810779537410564153),(2038,71334150498142738969821340),(2039,990910679572783257),(2040,8486367067297953923135),(2042,1013430876733087897),(2043,7379562422875380580415),(2044,628949711434058755237789679708),(2045,9445818464107142848717),(2046,1135030265762709597),(2048,64382716246792943017574548),(2049,113811936993429),(2050,855786745685713044),(2051,9371954913421211107496),(2052,11363757365882918445097),(2053,977384485380456601),(2054,1058450378587398298),(2055,1035933475935141951),(2056,842268249215500451),(2057,5192851522472700311601660032172184),(2058,17114644601),(2059,136354878521464),(2060,109963646017594),(2061,1144050657679835199),(2062,126456723087417),(2063,126458870571104),(2064,1035951067718426709),(2065,633893007081312119729664778392),(2066,77380587516749996168175785),(2067,102762273731957281459183645),(2068,1035951073825595481),(2069,1121517267789979801),(2070,8486457146986680074329),(2072,93700237423233158507462728),(2073,7527140881267734954138),(2075,1085496718316380336),(2076,16644964552),(2077,9150449850652828827709),(2078,1053937981793280162),(2079,1139510222869733529),(2080,8633923006041897058458),(2081,614085967448978315447620894901),(2083,1085496717511090332),(2085,15238064573655093862462),(2086,8265096218102433816648),(2087,14094393464882962882622),(2088,8744815148463807750298),(2089,11585118262331840045098),(2090,427441509965115563361383630296997228150802),(2091,8744319707418108330040),(2092,8523368656685273522371),(2093,105563922063512),(2095,9445872506202152771771),(2096,8892344075503443386521),(2097,1058458075168858268),(2098,4237314471934369296733670045335721765226201092),(2099,208915598417965),(2100,8670956115124821655739),(2101,517250301749800934404749589343792422502404),(2102,1139540462862434485),(2103,72846488485888830205403332),(2104,8670956115124821647541),(2105,60153611234756722313895573175625154594),(2106,35810715198224682062466819711858944584239661842438),(2107,1153060607593382069),(2108,8892389092256921264297),(2109,16108019824),(2110,16108019833),(2111,8670965130571285889173),(2112,16644964473),(2113,1058449279075770522),(2114,114856439230457069416792156),(2115,1071985918628880557),(2116,77379554359467530467483801),(2117,8264970106869923430552),(2118,72846082535912671397879968),(2119,960756323050346804231322861572),(2120,208915598368813),(2122,208915598680141),(2123,72846082585455016682102953),(2124,841825826218405933860268695589),(2125,8670956115125022998715),(2126,117660227895347),(2127,96718529974004236287385648),(2128,11585253371970129977397),(2129,683372220534966501408489250834),(2131,954852741670437013),(2132,9335138000213634621628),(2134,1860040527677186101),(2136,72846082535912671397879965),(2137,990909029500231833),(2138,10182981076687983411221),(2141,918840439607877786),(2142,1121522765885300893),(2144,1396182409099517974),(2145,8486511163793929453657),(2146,918833841128644764),(2147,8301940156211544694937),(2148,126945918981154590035501109),(2150,8855500134100294574284),(2151,102762273731957281123762196),(2154,93090424430653484034334749),(2156,14093884486097931083823),(2157,968380583385440407),(2158,14020489371905116053596),(2159,846776247090651289),(2161,229254751731771),(2162,93700901641088210332770345),(2165,15495544278082228994074),(2166,1116991671687913513),(2171,1121520016971964612),(2172,126456656355490),(2176,29622077177831479294066738),(2177,14130498728526115938329)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2466517 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfd47e884c32135 0x2fa686d80b097b3 0xe2a629c7b70bc5 0x274479c4ca582a2) (w 0x207c0e888ff0876 0x1acc3fe443b85ba 0xbb447789ab12f6 0x4fc0f48e788ffb)) (q (w 0x23243fe887d1142 0x396c036806b00a2 0x1ff617688ef1706 0x1ff405c86c70619) (w 0x2e0c72d88b311de 0x1ff6176839d0c0a 0xbb43fe855d1f89 0x27ea3fec8b3073a))) (q (q (w 0x18144f487fd0a8a 0x1ff65c184a30aaa 0x35824bdc6cd1691 0xccc4bd49ab8dce) (w 0x25ee4598b831cb6 0x273a4f4c5d911dd 0x32fe65189cf8662 0x1c76f85c3139d)) (q (w 0x1e3dd8a03197e 0x27dc4e7cb830085 0x170c2df8e9a93ef 0x280e76f836305ca) (w 0x1c5a481f513a6 0x25ec4fd88b313ee 0x2792003c7fd13c2 0x2cc1fd49d398ae)))) (q (q (q (w 0x2e0c60c85f913a6 0x27844bd89fb011a 0x1e00389db0ffa 0x2365c18b0d1af1) (w 0x25d21fdc7071589 0x1f542c38ab9045e 0x161e4598b83073a 0x37242c38cc5009d)) (q (w 0xbb42aa8dc3132a 0x10144598b83073a 0x3d6437482388b0f 0x2cc19683088473) (w 0x1df422685810ffb 0x22cc1ce87270e56 0x9340468ac50bf2 0x1cbc46483e120a6))) (q (q (w 0xbb45c18c191616 0x16fc2e18238889b 0x1ff42be423986e2 0x25e433088410472) (w 0xbf439384570852 0xf84202839d05da 0x2343de88b30c92 0x17e43979053049a)) (q (w 0x11341768d7d1832 0x23245c18b0b158a 0x27a454c423987c2 0x8e454e804f0d5e) (w 0x23456285870f7a 0x1cbc8298f5b049a 0xbb458583e11832 0x2842046c8c91706))))) (q (q (q (q (w 0x25b46518b6b068e 0x72c0f38edf148e 0x22cc1ce87d505fa 0x2a8425185490cee) (w 0x128a11ccb830a92 0x1bac0f18edf03ce 0x19dc4768239157e 0xbb437286af11de)) (q (w 0x2aea0f1c08d1706 0xe740f18a9d1b92 0x78e2a287bd1706 0x26cc0f3c073027d) (w 0x2e0c0218d788473 0xcc44108948889b 0x414c05482388947 0x17cc32483eb1a62))) (q (q (w 0x229443f8fe30266 0x7ec3638853106a 0x1c46482ed004e 0x1c1c2728cb516b6) (w 0xe743ed85f917ae 0x2d1a11ccb831cb6 0xcc28f8e3304de 0x1940338bb11dce)) (q (w 0x11a445687a11f46 0x160462b857d0b7e 0x63411c830d0166 0x78c45982ed06e2) (w 0x1f6c2fc872f089a 0x2e0c72d8ac5073a 0xc3419883fe8473 0x22cc1ce82ed16d6)))) (q (q (q (w 0x28c22a2c5551192 0x15140fa82011406 0x214c41a88a510d2 0x2f5c11c899314ea) (w 0x11340f1808d000e 0x1f6c2728cb516b6 0x396c5628707073a 0x280c51942399706)) (q (w 0x97a2a2c1f50402 0x29dc2a28b6b1436 0x22cc1ce844d0472 0x36a211cc1e3011a) (w 0x1f7a12fc2fd065e 0x78469786090e8e 0xfac35c905304ee 0x26b451a8a3118fe))) (q (q (w 0x2d5400388c91706 0xe74176825f1692 0x2cc3b5891f1166 0x3b7c651825f0612) (w 0x16ec459839d05da 0x1c0411c81e30f7a 0x10c53e425f811a 0x10e12f808d1706)) (q (w 0x78c2dd832b0fa5 0x10e11c8043103a 0x1cbc562824d0b09 0x17e41f587df20a6) (w 0x23245c1857d0afe 0x10c18480b30ed6 0x16ec459839d05da 0x10e13d823903c6)))))) (q (q (q (q (q (w 0x176463181e11cf1 0x27144d08b04811b 0x2e0c1fd8e5a83c7 0x97e4d990528473) (w 0x2324176808d1c11 0x2e0c1ce87db1cb6 0x3d6c0f381e8811b 0x23bc09f819120a6)) (q (w 0x2324176855d0172 0x38bc1ce87db1cb6 0xffc7f186051706 0x214c43f8869114a) (w 0xbb45eb8bcd106a 0x139401280071192 0xe743ed81691cb6 0x22cc1ce830d1706))) (q (q (w 0x2e0c72d8ac50e0e 0x350484741e785da 0x79c1a580b5138a 0x2dac021800711de) (w 0x5a472d84e5004a 0xe741868b830fb6 0x20d205ac8b305da 0x1394003886917ae)) (q (w 0x2e0c1ce87db1cb6 0x79c19880c483cf 0x2dac05a855d0142 0x2e0c3ed8169004a) (w 0x22cc176839d061a 0x1e9c3be8ac4816b 0x207c5c18e5b0e5e 0x23442741e78a72)))) (q (q (q (w 0x139401380070c16 0x396c142839d0fb6 0x3f8a0f4c0b51706 0x7a42ec80050472) (w 0x22cc184855d0c36 0x214c452867b1192 0x139436388ef050a 0x2e0c1ce87db1cb6)) (q (w 0xbb400380b5004e 0x1f6c199808b0473 0x9ee4598b83073a 0x20c4477854f027d) (w 0x20d442786c710fe 0x39ac0c28747004e 0x38546178047048a 0x271440f81f50e5e))) (q (q (w 0x3baa197ca3b05ca 0x27140138831087e 0x32141118e9487f7 0x20041b4876315ae) (w 0x544d988c112e6 0x61403981931b02 0xfec43e88a1027e 0xbf41b884d50c12)) (q (w 0x2cc51d82e503ea 0x9dc19787df0bf2 0x31fc1f5905303c2 0xc2405f8aa31192) (w 0x22cc50f8ca91712 0x10c05a81e704f6 0x2e0c1ce82ed000e 0x176435988ee87f7))))) (q (q (q (q (w 0xfec427861b1062 0x78413b832f0fbe 0x2e0c63f83eb20a6 0x2d401380071192) (w 0x32a44e281e70cf6 0xbb418480bf1712 0x10c50f88b3073a 0x9ec50f833104f6)) (q (w 0x79e05a82010086 0x4fc5ce81930945 0xbf41b88c7f0152 0x20d443f80431192) (w 0x1f6c2728285000e 0x9c5c18e5b073a 0x32d436388ef016a 0x287c6718acd0ba6))) (q (q (w 0xe743ed80b505da 0x2e0c02181e71cb6 0x4fc5ae8d668327 0x366c0fd8fe3129a) (w 0x214c30d887f114a 0xbb41a58ca9106a 0x9c00388c91166 0x1f6c27280b5050a)) (q (w 0x9ee5c18e5b073a 0x229447783ff0142 0x20d442986c710d2 0x155419983090116) (w 0x1c46488b305da 0x139405a8285004e 0x174c0c9839d0fb6 0x2e0c72d8ac50e0e)))) (q (q (q (w 0xd2c5c4827a8143 0xcbe459839d1422 0xcbc30789b9142d 0x2b1438380a10da2) (w 0x1f6c72d80b516c2 0x64c5c1839d03ce 0x30cc13d40a18ba6 0x28541a5827b9712)) (q (w 0x1f6c0e585551166 0x72e5c1839d0faa 0x72c5ad89bb03d1 0xe740f381930142) (w 0x358c13d40a19706 0x270450e81e90696 0xe7417680a115ca 0x273c02188b31706))) (q (q (w 0x30cc1ff8fc68143 0x20d44298869114a 0x22cc1768dc3196a 0x3e401380071192) (w 0x139405a82850142 0x2e0c72d839d0fb6 0x3f1a0c9c9cf05fa 0x22cc176861b02d2)) (q (w 0x2d41428027000e 0x396c1ce87db09ca 0x5a64e782fd1706 0x38bc11c83051f8d) (w 0x7a40c98acb02d2 0x22cc17682fd1382 0x2e0c1ce80b5139e 0x4fc0388cec82d3))))))) (q (q (q (q (q (q (w 0x78405485d90c36 0x2e5c1ed90531eb6 0x1b1c11c88ef19d2 0xbf433d881f03a2) (w 0x5a405088c905da 0x1c41a887f1096 0xe743ed84e5050a 0x2d40138b831cb6)) (q (w 0x2d6c619818682d3 0xc03880051376 0x1cc0c8825e8007 0x30cc7f180a9027e) (w 0x20d443f88c905da 0x1c0138853114a 0xa141ce87db09ca 0x1605a8b831cb6))) (q (q (w 0xde41bf83ef027d 0x7a4002800903c2 0x5a436388ef0006 0x20d4429887f114a) (w 0x9c00388c905da 0x1f6c27280b5050a 0xe5c18e5b073a 0x1f6c00183330115)) (q (w 0xe4598b83073a 0x207c0e883db07ad 0x22c566837b0656 0xdc40ac861502c2) (w 0xe743ea82ed05fa 0x273c57288c91166 0x1447740718086 0x271417686c7011a)))) (q (q (q (w 0x9c003884f0086 0x1f6c27280b5050a 0x7845c18e5b073a 0x1f6c03883eb20a6) (w 0x2d44648b83073a 0x12001c0030142 0x414c7ad81e10bb2 0xe743ed80b51192)) (q (w 0x2482a40719706 0xf844d781e9000a 0x21fc477807107de 0x232417688350d8e) (w 0x2d41428027000e 0x396c1ce87db09ca 0x22a046cb830006 0x1f6c459808d1be6))) (q (q (w 0x2e0c1ce80430006 0x1f6c7bc808a8007 0x22cc5c1839d05fa 0x3bec001804315da) (w 0x2362dc8dfa8117 0x3e82050c4530af5 0x2a9c2dc8faf0f0a 0x1f7c51185f9017e)) (q (w 0x30bc69c872f1cde 0xbb41848fc105ca 0x2bb44e78ae91166 0x2e0c05a81f50086) (w 0x3de477d8003073a 0xc0218aed05fa 0x7847c940a99df6 0x23bc03880050012))))) (q (q (q (q (w 0x139441a86c710fe 0x2d6c72d87db050a 0x2e0c1ce82ed15a2 0x2d401380071192) (w 0x160458efb0006 0x140548feb0471 0xc57682fd0116 0x28fa002cefb0086)) (q (w 0xc57680052012 0xe45980431df6 0x162bf82cd0c85 0x124064843d00d1) (w 0x2cc2003c3670fa2 0x3ba45d340438292 0x16e45d4407180d2 0xeac3a388528117))) (q (q (w 0x214a054c7db0fae 0x2a6054860b0c12 0x2d61698cb315d9 0xe2a0b0c35517a5) (w 0xb4c7b7416984ce 0x2b442c88aa6830f 0x64e28186868323 0x313a0e5c28d18d9)) (q (w 0x13a417381e796ce 0x1ea43d385d5056a 0x1de43a587270e4a 0x8e6231857883d3) (w 0x35472e820d1e5d 0x9ee366830684bf 0x27920a2c14500d1 0x1544d542b58f8a)))) (q (q (q (w 0x1b4029806f00a2 0x39b2028c2b500d6 0x1d545b3405386c2 0x14a02acc2f141a) (w 0x18bc4ee405385ca 0x14e466a86a280d7 0x1f6460f87f880db 0x253c4a68b8316ba)) (q (w 0x1443df89fa80df 0xad62a98bc080a3 0x112028c05113c9 0x8e0288023059e) (w 0x7a2022c6171a05 0x1de440a874b1c2a 0x1bac6ff8a3a859b 0x3c29e82cd15ae))) (q (q (w 0x405a167cb670e96 0xb3c3f542e7801e 0x1d2c40a82cd05ce 0xb3e0418446859b) (w 0x52c0a084c100d1 0x2a5a0a0c26d04ce 0x2c2173ca870b2a 0xbd47124305828e)) (q (w 0x5dc1608bf6865f 0x16ec2a08ca70866 0x2064027861d151e 0x16ec40786448697) (w 0x1b9c4e2404f809e 0x1f4c63587ae86cf 0xd9e6c5836686ff 0xd9e1b387031379)))))) (q (q (q (q (q (w 0x28ba1ebcd250d55 0xfee68d83ef8f8a 0x2c721ffc7c51a35 0x5c1fd443383a2) (w 0x16444fa43fb8df6 0x2e7221ec5490bf6 0x11361bc838102be 0x2b5a251cf4507e5)) (q (w 0x13a65768a690cbe 0x29a2281cfcd15b5 0x3cfc775454585e6 0x1be454945859dd2) (w 0x109621287d68b0f 0x2c922cac81917b5 0x22d446090310dd2 0x1184323880112e6))) (q (q (w 0x6b40d581a70256 0x328c0e382d30c92 0x1363e385c9009a 0x293c51a85ab15b1) (w 0x8b453741ab8dd2 0x291454989891456 0x2ad22d5c05106ce 0x29245178a73045a)) (q (w 0x8b60288367131e 0x1a9c2fc81ab0b55 0x3c3dd82d31032 0x16ae30e802a8357) (w 0x71c2ca804d0355 0x1efc00787bb0ec6 0x63a026c5c91946 0xe120c7c22f069a)))) (q (q (q (w 0x6ae3dd84471eda 0x1363de804d0851 0x16042be85bf1159 0x1dfc2df8c428b2b) (w 0x26476f836305ca 0x69421184288133 0x696395872d181e 0x13f21b1cf9700d1)) (q (w 0x39ec021442388ce 0x13247f440438786 0xfd41fb8015126e 0x1eec3df87bd2136) (w 0x160458480ac8b87 0x251c28d84f91686 0x3b9c14086751762 0x1eec2e180670986))) (q (q (w 0x170e3df87bd0056 0x3b92321c0911661 0x2b1a322c7bf0f7a 0x5f42ca465f92fe) (w 0x3d340a485f51662 0xac7cc853b00ba 0x2ec202ec7bf0f7a 0xd646c64595984e)) (q (w 0x1a9e08a8d688d47 0xe3c7c386430af9 0x190e3eb87d90bf2 0x29cc1f285470ff1) (w 0x190c4af8b5d155a 0x2b142df87bb05a6 0x1ef401586450d4e 0x2b9c3d746438f7e))))) (q (q (q (q (w 0x75416a80150a6e 0x1bfc34e8f1717fa 0xb8c40d8edf0096 0x18c03387bb0c86) (w 0x1ef401585bf0ae2 0x7563228e8d0f7e 0x5443d582992021 0xb5629b84750a3a)) (q (w 0x5441318e9f2021 0x308c16a84a108c6 0x14dc1e382270102 0xac2df87bb010e) (w 0x15e2040c7bf0f7a 0x20411685f90b2a 0x26d41a686ff1442 0x4543dd82d303aa))) (q (q (w 0x191474685bf0ae2 0x2063df87bd0056 0x383c131820b0355 0x347c2318fab015a) (w 0x15c403385790afa 0x1efc3de802b0b7e 0xba42a38aac822b 0xe3c3ee895f16ba)) (q (w 0x3c741ae8b291f76 0x1eec16981150bf2 0x1a9c56285bf0ae2 0x1ef404087bf0056) (w 0x3a3404086a30c8a 0x1ef401586450b7e 0x363460240818f7e 0xac32285bf06b2)))) (q (q (q (w 0x2e9a08ac7bd0f7e 0x26460241ab8c4a 0x1efc3de802b0102 0x1cbc5f08e7683ab) (w 0x3c044838f950ec6 0x13241ed82d30bf2 0x2ff483483f5002a 0x75437f869d1e2e)) (q (w 0x6ac08a81570f76 0x1ef401586450b7e 0x242113c0810f7e 0x15f42e18b311436) (w 0x1bfc34e8f17044e 0x1eec0ab811503aa 0x19142df81ab0102 0x4563df87bd0056))) (q (q (w 0x10a40a78ed508c1 0x3c37f869d00ba 0x15f408a80810f76 0x1ef401586450b7e) (w 0x10c1b1405d8f7e 0x10e3df87bd0056 0x1efc3de805d1809 0xf6c7248ab480bb)) (q (w 0x1af42f4838f1bf2 0x14ec0d287630852 0x99c2fc811505a6 0x1eec31386ff0d3a) (w 0xac02e8f010102 0x1ef409387bf0f7a 0x158c0dd82b480bb 0x16fc3df898f1426)))))))) (q (q (q (q (q (q (q (w 0xe9c3dd82d307ca 0x1efc555805106ce 0x26d455a840b14e6 0x191408a805d1492) (w 0x30143de87bf0056 0x8ca0abc7bf0f7a 0x102404885f30c92 0x189c00680430166)) (q (w 0xb4c02e8157001e 0x16fc0d580810f76 0x1efc3de802b0c8a 0x3a1c0064043822a) (w 0x284a006c62720da 0xbcc5a98701066e 0x1a7432387630426 0x9946378cef1f86))) (q (q (w 0x35c0678069181e 0x258c2bc857d08c6 0x6ac006882505a6 0x1f4c3dd81150102) (w 0x19142df804306ba 0x1763df87bd0056 0x1e6c58f85770d25 0x8341ea828d0636)) (q (w 0x411c6078b291f76 0x209402e90bd1e02 0x4543dd835d0fa6 0x2040d58043001a) (w 0x1ef401586450b7e 0x1ef43df8f1d0f7e 0xcc214896e801b 0x336448588ad1f4a)))) (q (q (q (w 0x3f9c65b85bb0096 0x1ef401590f70b56 0x13442440338f7e 0x43dc01987d1031e) (w 0x1efc3de802b0b76 0xd2c1ae890a8067 0x16ec019822f18fa 0xce3df87bd0056)) (q (w 0x11844f8878d0159 0x326c5ec87270986 0x1eec0c686751eca 0x9ac0198a8f009e) (w 0x3f9c0158b35002a 0x10e3de87bf0b56 0x1360068033095d 0x3d5c708878d07a9))) (q (q (w 0x3b2406784c30412 0x13c3dd818d0cea 0xcc2d58fe7151e 0x1ef401585bb1f4a) (w 0x1d0a02ec35d0f7e 0xd7402e84f9218a 0xac2dd90f71f4a 0x125a02ec7bf0f7a)) (q (w 0x36400380911662 0x16ec2d587a3127e 0x17449c8a8f0166 0xa5414d872f009a) (w 0xac87b84f90ec2 0xcc3de804f0f7e 0x41a45d94007801a 0x1c3c7871d058e))))) (q (q (q (q (w 0x1eec27c87610536 0xac2dd90f7009e 0x1ef43df85ab1fce 0x15a003c00d0066) (w 0x3ee419690c90722 0x10c456869d01b2 0x24e417580070cea 0xb4c019804d00ba)) (q (w 0x2cc87b85ab0f76 0x1ef4015800d151e 0x127409340078f7e 0xce00387bd001a) (w 0xcc021c11b17f5 0x16ec5478c97093a 0x43dc2d580071a3e 0x1efc3de802b001a))) (q (q (w 0x3614c8742800f 0x304a015c051160d 0x2132019c36700a2 0x212a026c05106ce) (w 0x144417404f80a2 0x176028884e80af 0x214a02dc05100b5 0x14441a408180a2)) (q (w 0xd9c0288078822b 0xd9c028885080f3 0xd9c0288836824f 0x1441b3885682af) (w 0xd9c0288838831b 0xd9c0288b028357 0x89e1b3882883ab 0x20b2116c3671061)))) (q (q (q (w 0xd9c419423386ce 0xd9c0288cf8856b 0xc6e1b38d2885ab 0x34ea1a5c0510c35) (w 0x2e2a1b1c05106ce 0x35ea1eac36700a2 0xda204c05106ce 0x33b201bc05106ce)) (q (w 0xd9c4cd440b86ce 0xd9c0288b1a88c3 0xd9c02881f888eb 0x58e1b3816283f3) (w 0x3a5a24bc36718c5 0x3c1a24ec36700a2 0x144784454780a2 0x1441b383a08ae3))) (q (q (w 0xd9c0288d868743 0xd9c0288d2e8b2b 0x1441b38c148b57 0x1441b390648b87) (w 0x1441b389528c37 0xd9c02890748c87 0x1a4e1b388928ceb 0x4461b380510221)) (q (w 0x41aa1d8c0510761 0x3102351c05106ce 0x1440ad46a786ce 0x14406e415b86ce) (w 0x1442b140dd86ce 0x144696456386ce 0x1444ce46c786ce 0x14469546d186ce)))))) (q (q (q (q (q (w 0xd9c02882fe8e03 0x1441b3816485ff 0xd9c028877a82cb 0x1441b382a68e07) (w 0xc0e0288302854f 0xae602883670571 0x1cb61b3805113cd 0x1d0e1b380511579)) (q (w 0x1d861b380511b31 0x1dae1b3805116a1 0x1dee1b3805114a1 0x78a3c7c0511a19) (w 0x14405441e380a2 0x2a61b3832e80a3 0x263c55a85631491 0x2fea1b3c00f065f))) (q (q (w 0x29ca117c22f031e 0x2cc1b38aad1b6e 0xb4c3df87bd0afa 0xd9e74687bb0b76) (w 0x2f023cdc7bf1b6d 0xcbc50083a701f6 0xcc43cd8a7307ca 0x1efc55a8a491426)) (q (w 0x1e6e00787bb05a6 0x16ec74683670bf2 0x321428e812086cf 0x2ab2090c54119b2) (w 0x8bc3df87bd06ce 0x3a32117ce8d0f7a 0x31f2021c7bd0086 0x3b24021436786ba)))) (q (q (q (w 0x3a3411783670b76 0x8be0c6804e8087 0x26a21b3c7bf1a11 0x13a007c7bf001e) (w 0x63c63c45bb844e 0x1cbc1d389391032 0x1e861698be11c92 0x20642a0818f06fd)) (q (w 0x1e843b187671af2 0xb4c3df87bd0c0a 0xd9c32285c50f76 0x63e00787bf156a) (w 0x206408d835d0fa5 0x1b946bc411b8b8a 0xd9c322818f0236 0x29ca08dc7bf14e6))) (q (q (w 0xb4c3df811b07ca 0x1c3df8aa90f76 0x3282021c0431992 0x43e41149097058a) (w 0xb945b8824b03da 0x331a08dc359103a 0x11c08d818f8dd2 0x10c4c887bd0b92)) (q (w 0x46c76f818e8237 0x2ab402189910f7a 0x28ba08dc7bf0f7a 0x46c5fd418f8de2) (w 0x46e02189910f7a 0x1ef451782c31809 0x46e08d80430f7e 0x1efc08d80d9145d))))) (q (q (q (q (w 0x10bc35540d98086 0x336409082c10a36 0x171440e85411bb6 0x1efc3de804b180a) (w 0x328c06c822b0086 0x1bc454340438086 0x1efc1b380d90086 0x3661d28c0a8087)) (q (w 0x46e18a83110495 0x1c9a090c22d0355 0x2ee429642c19caa 0x86c5a942c38ece) (w 0x1f6c0b183f1195e 0x2e0c3388d81190e 0x25cc4b889771182 0x58e2ce833105d6))) (q (q (w 0x2ac42e68099031d 0x58c6458aaf0586 0x2ab44f68a13150e 0x2ad4673898f0f7a) (w 0x2aa40218aab001e 0x1eec16987bf000e 0x26476f818e8133 0x339c54382c31562)) (q (w 0x284c4f687bd155a 0x1c0218aab001e 0x2663dd82d30f7e 0x58e3df87bd1e39) (w 0x2dc4172849f0f5d 0x8a440d81631dbe 0x1d9c5c080df1562 0x1fdc1ed8aaf0ec6)))) (q (q (q (w 0x339c4b887fb1916 0x36ac34e87bd155a 0x10c555800f156a 0xb4c3df80071552) (w 0x1e6c60241638f76 0x2d846758a970b7e 0x2aa417e809902c6 0x1c4f687bd155a)) (q (w 0x284c00780431556 0x324c52440998f7e 0x58e40d87bf0132 0x19dc54b8cfd1665) (w 0x58c2c686450b7e 0x10c00389ed0f7a 0x29241ac800f156a 0xe1a0b1c7bf0132))) (q (q (w 0x1a741ed83b32046 0x58c4b889490ff6 0x29241ac8e8d1036 0x10c0038ce70132) (w 0x2663df87bb05a6 0x7144b78d4500d1 0x37c1c384371962 0x10aa0b1c75b04ce)) (q (w 0xedc3a6896f0a1e 0x206c1a681631e2e 0x2abc3b187671af2 0x322c3fb869d07b6) (w 0x339c4b889490ff6 0x10c00387bd155a 0xd943df87bb05a6 0x286c04c41638132))))))) (q (q (q (q (q (q (w 0x2a5c7ba82fe831f 0x2aa41a6818f131e 0x2ad4021800713da 0x26407c87bf001e) (w 0x1efc3de8c0502c6 0x3a45ba8e548133 0x100405981a9033e 0x33841c58319062e)) (q (w 0x1a741c78133070e 0x19dc44d87db0bc6 0xd7c46e89731552 0x25c45c18c191492) (w 0x27b467382d317ba 0x1c04c8a730086 0x1efc0078ab50f76 0x354002902a81d3))) (q (q (w 0x3e40748d931a1e 0x25c45c18c191492 0x27b467382d317ba 0x1c04c8a730086) (w 0x1efc0078ab50f76 0x14bc375823c800b 0x1d1c457805711e6 0x9fc1d587d700a2)) (q (w 0x16743c98413081e 0x3a3419b81bb12ba 0x21040028a130a6a 0x25dc4bc8b830ce2) (w 0x2ad41f28bdd12e2 0x2aa455689ed14e6 0xb4c3de898f1556 0x26400387bf19ce)))) (q (q (q (w 0x1602187bb001e 0x6e40da8dbb009d 0x33a48768a3a800f 0x125c300805c801f) (w 0x13a021c5e70bca 0x222a04cc73d0e76 0x2b143eb40e98a8a 0x63e7b0852882c7)) (q (w 0x58211ece0f19c1 0x396c52d427f8412 0x34c0c142c3948a 0x121c4f58d488307) (w 0xbfe47381d485a7 0x18e43aa846720dd 0x1fbc14e8c74866f 0x1f8c7f78b12869b))) (q (q (w 0xd76067857c86b3 0x1fba18fc35b063d 0x19c542435f9e2a 0xd9e10b82d286cb) (w 0x35463a87e5063d 0xe962d48c6886ff 0x12e2215c8e5009d 0x6b475042ff85fe)) (q (w 0x95412882b8885f 0x14b63ab8810893f 0x4aa075c0eb1021 0x1d922dfc1c71d66) (w 0x20c1a7417f82fe 0x1b9c55d45c5810e 0x14fc3d880148b93 0x9222e6cf630a72))))) (q (q (q (q (w 0x28f2123c2470522 0x1b9c55684791412 0x2d9425584f300d2 0x273402485791226) (w 0xe9c1b08a7289e7 0x5ec55a8ccb0e66 0x34c2be85f90c76 0x8841458ca48c8b)) (q (w 0xe740298e6f14be 0xcbc3998a73071e 0x2ad41b28efb156e 0x17e417082eb05fa) (w 0x6429b8dfe86cb 0x11f429b84a88cef 0x1eac36d84a88de3 0x1fac1098caa8e77))) (q (q (w 0xe3c61e8ab705a6 0x201c5c8473d85d6 0x22c45ae8487156e 0x1cec248873d0612) (w 0x3e6c554867714e6 0x12423183650eae 0xb843738aad1556 0xbac199864500d2)) (q (w 0x2824064436588ce 0x191403483650afa 0xccc024846308ce 0x3c343738aad05d6) (w 0x4ac0cd80b086cb 0x12437880151d66 0x118c78682230442 0x1eac24886e28c8b)))) (q (q (q (w 0x22d46128a5e8923 0x67c0cd89730712 0x3acc1f2812b0ff2 0x1d8c3c08785156e) (w 0xa2c1038eff0922 0xb8412281f50532 0xd8453986f31562 0x118c17e8645048e)) (q (w 0x1f0455b412b8092 0xd840708a731402 0x5ec55a8ccb2002 0x119c095806918ea) (w 0x4ae4e3857d0bf2 0x13cc09580b306c9 0x1c7c0ce412b939a 0x27340bdc04906b6))) (q (q (w 0x4ac5248e1b07f6 0x24c5798afd0b1a 0x1dfc393412b8f92 0x44a0cec22903e2) (w 0x994266411386c2 0x91e31c8c750c4e 0x189c78a8e070a21 0x2ef21b2c63918ea)) (q (w 0x3bb409543898c76 0x13363e490808923 0x13ce25780491c31 0x4ac24888131e19) (w 0x19161458c748923 0x4b2089c0d30225 0x90a33bc0c921b6 0x3042dd473b83e2)))))) (q (q (q (q (q (w 0x227c0ea473d8172 0x292c15981d48eb7 0x15a40ae85e28ecb 0x23744b989010c0e) (w 0x52c1c3476792e2 0x1dfe0bb81da8297 0x1e0632688031291 0x4f23cdc48714dd)) (q (w 0x520aec09d02ba 0x26c19142d985b2 0x1c0e1f287028647 0x42223d0c2f10279) (w 0x3dc463647a385ca 0x27ba3d8c5411bf6 0x255c338894d16ba 0x1ef61b08cd68f77))) (q (q (w 0x180e25886030bc1 0x2eaa3dfcc6f165d 0x1a0c20747c985d6 0x25e45d288410f96) (w 0x19f45ee468392e6 0x1f4619c83e50d06 0xf8e10d83e30641 0x1f4e551854912a1)) (q (w 0x15c23eacb7f21c9 0x1f5c3ed831b09be 0x25944b98c7b0d0a 0x67c3c2431b9236) (w 0xb9421a8b791c2a 0x5406485be8ae3 0x1241228fe10442 0x119c06680688fbb)))) (q (q (q (w 0x1eaa3fec5790afa 0x3c0426c48038ef2 0x172226cc64919ce 0x2aa40028ac10f8a) (w 0x201e45382d08b93 0x42ca407c2e511fd 0x5c0bdc5c102f6 0x1ac1e283569023)) (q (w 0x15f240cc1d10b7a 0x2e341ae4315862a 0x20763a380569037 0x10d617283550869) (w 0x51224cc3f50931 0x50400a84bd11a2 0x354a0a0c26b04ce 0x38c015414585d6))) (q (q (w 0x5225ecd3d1b02 0x1aa416381ad0a3e 0x2d9c31b81cf0872 0x1e6440f8755177a) (w 0x84c16446378f2e 0xe5c6328c9506f2 0x1a5c3d542c985e6 0xb6c39786978f52)) (q (w 0xd7611c835c8f2f 0x4aa11cc2390ff9 0x18ec1b247998f8a 0x1ff61e48c4e86cb) (w 0x83a410c595161d 0xecc18e831906aa 0x20a628787aa904b 0x2e0c5ae804d0fed))))) (q (q (q (q (w 0x1fda026c94f129a 0x752389c6530e26 0x8b2416c04d0ca2 0x99c63a482f85e2) (w 0x20ce3f78831870a 0x20d63f7838f16d1 0x1b4a41bc0d51eed 0x21a408a8283050e)) (q (w 0x15bc3d9854d0186 0xa1e5b089230ace 0x103413a80a3000d 0x30e41bc837b081e) (w 0x25644648b171082 0xbcc1ee894f129a 0x1a0c33e8456800f 0x153416a467d87c2))) (q (q (w 0x1a0e2c889f50fce 0x63404782b1064d 0x27c191408f90da 0x30c0b38c0a813f) (w 0x23e0478863013e 0xa72191c0571c41 0xd146ad429d85c2 0x2c40cd8bc6864f)) (q (w 0x312c06490db2002 0x1f9e63a8238868b 0x1dcc3b283d514b1 0x19345bd87f71fe2) (w 0x6ec0dc80c487ab 0x2a0c1c882a50612 0xad443483d514da 0x153c2a888ab0466)))) (q (q (q (w 0x253c4598549092e 0x2564420894d16ba 0x2b6c7f88b7a856b 0x2d7415a888b0d5e) (w 0x1e643e542b5929a 0x12d425885ba87ab 0x1a7634e8a689073 0x9e0128027061d)) (q (w 0x21260da83e9081d 0xbb409c888d21d5 0x213657887649097 0x52427ccb900d1) (w 0x21e402748518a42 0x6060c083d890a7 0x1ca21ecc45f0da5 0x29ca394c4fb09da))) (q (q (w 0x13ec755432f865e 0x147c28986a490af 0x147e43280e68a27 0x422a3adc75b04b1) (w 0x7bc81e411f823e 0x1c5c24f871483df 0x10c2fe85e4893f 0x1fc22fec5ab0087)) (q (w 0xbcc67a4117822e 0x1b9c1ea8ada90cb 0x144d843d58a56 0x3d0c7078ef890db) (w 0x4c27b88371cba 0x1f144368a7889ef 0x4ec09b883890db 0x144d08a6915be))))))))) (q (q (q (q (q (q (q (q (w 0x15a405e86c69127 0x1bb205ec5990ace 0x41fc05846ed97ca 0x23460d681a90bee) (w 0x24ea476d0871659 0x1462348ff82ae 0x1c9c0a08724920f 0x242e17888388283)) (q (w 0x247e168822d1155 0x3d4249bc0051565 0xbac67f4939800a 0x24e249dc94f0daa) (w 0x250c53f493f8dce 0x35b24a1c0051e3e 0x13dc2d6494785d6 0x254625685e489ef))) (q (q (w 0x15f42c085a91bed 0x258e37390c292a7 0x36e24b6c6e71431 0x214c09e435186a2) (w 0xeac0dc868e90a7 0x11ec159818c8d1f 0x137c365828692eb 0x1f5c3ed8c5f0d0a)) (q (w 0x25dc5c186711832 0x183c34789a112e2 0x14ac5ee80051546 0x294c46842879df6) (w 0x5426fcdf9029e 0x425430d829f0dda 0xea43df8c6f1d12 0x226c3ed8a550d3a)))) (q (q (q (w 0x2a8c30789a11832 0x1724324893715d6 0x2b3477d852b0c9a 0x234400a468f800a) (w 0x1bb65c78ce116e6 0x23460a488ed02a1 0x130c8388e0f0dd9 0x31bc74488d10bee)) (q (w 0x60437648ed8f7e 0x1bb659788d11d12 0x5241c589d10501 0x394c4c5826d0a76) (w 0x3a240c083868503 0xa0459788d10dda 0x2be401b418191da 0x2b34326840514aa))) (q (q (w 0xe5c77d852b07c2 0xde0028aeb14d2 0x544a183fd0591 0x32c18280ef21b6) (w 0x17cc2618e8900d2 0x10145c785f716e6 0x14ac53483e115d6 0x11640f140ef800a)) (q (w 0xbec17c82ad0ace 0x29a41bd837d0f6e 0x2742b44281800a 0xb2643d8461027e) (w 0x754156854506f1 0x77403481590592 0x17cc07784c31d12 0xdc14081330bee))))) (q (q (q (q (w 0x29a47fc83e1072e 0x230446388410302 0x257c4b58901116a 0x183c4d0868f12ca) (w 0x172432986510c92 0x24dc143852b0c9a 0x10145668aeb1546 0x40ea01bc0051df6)) (q (w 0x130c3918e891da6 0xf6c2fb85f31c92 0x10a47fc8df9029e 0x19342e480370ec6) (w 0x14ac20282870c92 0x2bac551860f1df6 0x137a01bc005159a 0x6043df84291d12))) (q (q (w 0x31c5f440ef98de 0x31bc0778cbb02a2 0x5441ed838c81df 0x32ec5c087fb04d6) (w 0x25a0acc64917ca 0x2d740ac81812036 0x3bc81d87db12be 0x2a8c3078efb0a56)) (q (w 0x25e0028acd15d6 0x29c09e81850801 0x13c4468ce110f2 0x42543578133070e) (w 0x38c42f1838f0752 0x25c45c188dd0fb6 0x183c4d0840512e6 0x14ac326854906e2)))) (q (q (q (w 0x17242958487000a 0x3b145758405012e 0xdc3e28ad71df6 0x1449b8aa3159a) (w 0x104475d8378812f 0x2104453854521ca 0x25ac0c688c1118e 0x1a04329896512be)) (q (w 0xe5c44d850d0eea 0x29a47fc8e9907c2 0xdc3e28ad7012e 0x2a8c295860f126e) (w 0x3bec3c98acd15d6 0x3d1a01bc005080a 0x8247e440978672 0x3be0028af4814f))) (q (q (w 0x1f1a0acc00515ad 0x1450f4181800a 0xa060028aa283bb 0x2bca143c0050b9d) (w 0x142e842c9800a 0xe360028a90860b 0x2b9226fc0051045 0x141b645cf800a)) (q (w 0x17460028ade86db 0x29fa347c005104d 0x1456646ed800a 0x1f1e0028a3a8f7f) (w 0x30321b7c00506dd 0x140494823800a 0x209e00289408127 0x3b3241ec0051079)))))) (q (q (q (q (q (w 0x147ae4879800a 0x23460028f54918f 0x3e22030c00500c1 0x147be48ed800a) (w 0x25ee0028af69283 0x410a4bfc0051be5 0x1481d4991800a 0x2656002901a9327)) (q (w 0x43921b5c00506d5 0x14648499b800a 0x26860028ec4933b 0x3b8a2cbc0050b2d) (w 0x144fe49a9800a 0x26b600290389357 0x3fe24d7c0051f61 0x146b949b1800a))) (q (q (w 0x13a600284e8936b 0x15120f1c00503c5 0x147ea4545800a 0x3a600280e89373) (w 0x2be2007c005001d 0x143e949bb800a 0x1f5600287d48fa7 0x3eb2002c0051b29)) (q (w 0x3e1410749bd8722 0x32e03480cb1efe 0x1b9c3e5833f1431 0x1b9c44c82bc9383) (w 0x35c4a942bd8f96 0x1b9637281589133 0x14aa2fbc5f70b91 0x3de429549c59fd6)))) (q (q (q (w 0x274e7a0869c939f 0x23aa4edcefb1fbd 0x18e45ac48eb977a 0x11ce2398bc293c3) (w 0x152044c3550111 0x1e0c5614055902e 0xcb61968e3893cb 0x24da089c5c10225)) (q (w 0x19c5f849cd939a 0xa601486c693cf 0xb3a181c0250605 0x9439e42cf89de) (w 0x180e2a4860289df 0x472038c5b900e1 0x1664505411d9026 0x19603285188d8f))) (q (q (w 0x1d9a1b3c33506cd 0x425435145198a92 0x15c61aa85708d47 0x1c020a2c3330289) (w 0xd6c1a040018002 0xd063c980ee8667 0x1722261c4c30b91 0x19a42e444cb8996)) (q (w 0x132626485c88cd3 0x172230ec61d0b91 0x18842e4461f8c3e 0x188e31185c88c43) (w 0x172232dc65b0b91 0x19842e4465d8cba 0x19b633685c88cc3 0x1722315c62b0b91))))) (q (q (q (q (w 0x189c2e444bf897e 0x53e0a785c88c4f 0x17220a4c1490b91 0x17b42e441438286) (w 0x18b631685c88bdb 0x1722314c6290b91 0x13142e446258c4a 0x17a62f485c8898b)) (q (w 0x17220a3c1470b91 0x5342e4415182a2 0x17ce2f985c8829b 0x17222f7c5ef0b91) (w 0x174c33745c98bea 0x134e2e984d28beb 0x552268c5d309a1 0x174c00d41558ba6))) (q (q (w 0x762e9801c8037 0x19e231fc5d30c7d 0x97c40845d38ba6 0x50672981408cdf) (w 0x159229ac0930a69 0xbbc00045658f6a 0x19e62de811c8003 0x1eac06485bf0f09)) (q (w 0xb843ee8299040e 0x11f4024854120b2 0xcd43e3420799a2 0x34846e443358672) (w 0x3acc00a47018a92 0x1d9e37389b68e7b 0x29223dac1b90325 0x1cc42e747dd8f8a)))) (q (q (q (w 0x16a42be49b78ba2 0x1a7417c889293d7 0x27b637587c69127 0xcc12b854f0b55) (w 0x232446e837916ae 0x25c473949ef85da 0x27be1f089ef13e3 0x1bb434e89f10f7d)) (q (w 0x176475149f78a56 0x23241bc8b570e16 0x367417689ef13ee 0x1cdc35887bf1786) (w 0x1bb434e83e10e72 0x11c422445d98a56 0x16ac24b81d508aa 0x1c3c12a82570272))) (q (q (w 0x15c358837906f6 0x112639b873900ba 0x232442281371f19 0x954168445591ba) (w 0x4dc11744718822 0x1dc438485e50272 0x153c2fe49ef8ede 0x27de38d85e104ae)) (q (w 0x177e3db85df0701 0x224e2f188931d45 0x4e42f387b70701 0x27bc300805703aa) (w 0x1dbc3b8870b0e12 0x179e46e88c90c9a 0x33dc1c684d3066d 0x7542ec844909fe))))))) (q (q (q (q (q (q (w 0x10fc09c837506e6 0x17f402187ef00ae 0x95412b85f90c02 0x1ac4397871b13ee) (w 0x23241b8899d136e 0x1ffc4b9892d11ba 0x174439b87390bce 0xf843df864d1786)) (q (w 0xdce626852b0dda 0x176c3f7838f06f9 0x1c3c2ef88930bf2 0x232446e85e706e6) (w 0x1cdc3588bc30e5e 0x19344ce85d10e72 0x1bb41f083710f7e 0x1bb44f88c4d0a56))) (q (q (w 0xdce3df8c4d0a56 0x141bac7c5126d 0xb421becc4d0a56 0x6d44248411107a) (w 0x367445781d507d2 0x2f240408057071e 0x2f0c2fc86010fde 0x6d411744498dda)) (q (w 0x3940cc422f8372 0x23e409a85a507d2 0x14bc47888f5031a 0x8bc79386e90646) (w 0x19c442084490e86 0x564645897712f2 0x1cc45e1872f06ea 0x26742e887390e6e)))) (q (q (q (w 0x3134295864d0dda 0xa041b9869d0f7e 0x3c541c5413586fa 0x4cc126893713c2) (w 0x24b41c685e50e36 0x3c9c4b8852511ba 0x1744259864d0fee 0x15440dc88528333)) (q (w 0x2f0c2f085e50332 0x237425980750d3a 0x174432687f712e2 0xc341a180c48333) (w 0x2417781e1060e 0x367443488a504b2 0x2f2408a8081071e 0x6642fc86010fde))) (q (q (w 0x25c445a892d0e36 0x4d425987f712e6 0x1cdc3588bc30e5e 0x193437685d10e72) (w 0x1a743df8c4d0a56 0xdf44ce828106e6 0x10c3d0888c8013 0x1cc38d8253092e)) (q (w 0x2fb4485888c8087 0x180435880430bae 0x45402e8d9d10fe 0x2f0c2fc86011792) (w 0x23744b9869d0ba2 0xf9c3ff8971125a 0x3272021c52b0c9a 0x103c209815f18a6))))) (q (q (q (q (w 0x1a1c2ce83231286 0x4d607c81bb12ba 0x1dc37687bf1786 0x36424b805c8333) (w 0x36744dd84d70002 0xc3632686ed1786 0xefc728864515fd 0x14ac1e3830d1792)) (q (w 0x1ac40cc81dd0502 0x25cc46088b50d3a 0x25e442089770ce2 0xf9c3ff897111ba) (w 0x1efc295864d0dda 0x31d414582ce8333 0xc345e483bf1ca2 0x1a742e886b103ba))) (q (q (w 0x25e44208973116a 0x1bb41f387ff0502 0xa7c00a852b0c9a 0x21040218199026a) (w 0x25e446088dd0ce2 0x1ffc4b9897112ee 0xdf4004807707ce 0x2f0c397864d06e6)) (q (w 0x1ce439b87310f7e 0xa042e88c4d0a56 0x562004c6ed133a 0x17142f940438dd2) (w 0x1f1402141358bd6 0x2784186c38d0333 0xdce2e08ba68687 0xdf66ce89bb1c6d)))) (q (q (q (w 0xd0c49b43c79732 0xd0e31387ef1e2a 0x41b44e1817318c1 0x13ac4568fb50be6) (w 0x400c2f943e9986e 0x1722224cc37184e 0x31fa292c5ef1f4e 0x169634e838f0266)) (q (w 0x6ec2088dd30ce5 0x1e441c685c103ba 0x21043df85c50086 0x17440ac8dd512f2) (w 0x19242c6852b07c2 0x10442d489388823 0x15e42d285f30a2e 0x23241c785250892))) (q (q (w 0x17440ac8dd512e2 0x14ac376869d07c2 0x145e021838c8823 0x4cc4a08cf708ce) (w 0x16042be83e90b92 0x37544b888c90822 0x1a741f0837502b2 0x189c3f7838f0686)) (q (w 0x26dc39786ed0012 0xa042e88c4d0a56 0x15147524009933a 0xa045c380088687) (w 0x1512004c9b7133a 0x20545a6441186e2 0x176610c88548b4b 0x176e358825703f6)))))) (q (q (q (q (q (w 0x102c02786cd0735 0x1cdc5e18d9d0bb6 0xfac75189790e72 0x1ac41b48973116a) (w 0x176612b85d88bb7 0xe540dc847106f1 0x118420588a9009e 0x1bb437586cd0bb2)) (q (w 0x232442085db0b4a 0xfac4b889791d46 0x2f0c0ac800506d2 0x104429586b10f7e) (w 0x26744db8c4d0012 0x174439887370e72 0x26f44a544718e5e 0x17661f583710dda))) (q (q (w 0x2d9a2edc6fd0719 0x177e3f587e90c56 0x19a400a45e7902a 0xdd423845eb8cda) (w 0x136c1ca842a88e3 0x95c0f1442b86f2 0x153421584db84aa 0x223435d88c9125a)) (q (w 0x146ea897312e2 0x1bb41f0837502b2 0x17443588bc30b4a 0x1944329864d0822) (w 0xde2215c52b0f7e 0x1aec464854d09b6 0xe444b98971111a 0x136e376885b07c2)))) (q (q (q (w 0x78c02b81fb0735 0x2f7a1cdcbc303aa 0xa7c37587c705ca 0x223435d854d0736) (w 0x1426d8159116a 0xe6e2e886b10a56 0xe6c4b983eb1ba9 0x56400284db102a)) (q (w 0x194432985d10d62 0x1f146ce87bf0a56 0x104423889370856 0x267439c87370e5e) (w 0x242e88c4d136e 0x104640a905e8737 0x1efc326854919f5 0x3fb41718bde8857))) (q (q (w 0x18b4315802f00d2 0x20545a684111c4e 0x174429581590856 0xbc1f286ec805f) (w 0x3754295869d07b6 0x1ac4397888d12e6 0xe6c00485d1136e 0x14ac1ba8159133a)) (q (w 0x2154499402f989a 0x55c25b82531676 0x238447188e708c2 0x1b6437486cd0072) (w 0x27642a587370d62 0x94e2158bc30a8e 0x16dc02485e700bd 0xcac1c687c703ba))))) (q (q (q (q (w 0x1ba437580e101ca 0x23040c283290642 0x1efc329880112e6 0x86411688e880bf) (w 0x20044b8892d00be 0x1efc5e182530ca6 0x1cbc358842b0e72 0x17e49b854b0a9a)) (q (w 0x2054172902517bd 0x1bb40dc8f2681cb 0xaa459d850101ca 0x8b402788a10c22) (w 0x85c10c87c70816 0x56434e85d11786 0x19442a5854d000a 0x162a129c52b0f7e))) (q (q (w 0x4bc5e4871f1a2e 0x250c4dd85b70092 0x11bc1c687c701ca 0x1ba437580e10656) (w 0x94c19483210db2 0x25c44608929125a 0x17c328880112e6 0x1ce439b87bf0e5e)) (q (w 0x1a742e889b7133a 0xdd400281590736 0xbc49b8c4d0a56 0x179c4ca402f8012) (w 0xdd40ac842b005e 0x313429589b70e5e 0xbe4ce80090ba2 0x17e04181ef059d)))) (q (q (q (w 0x11ec041cb9f03a9 0x94e365856c81cb 0x3944b984119202 0x31c14f843f0466) (w 0x2f0c145820b088e 0x1bb43db852b0f7e 0xbd418c80b3062e 0x33840f7442b85ee)) (q (w 0x6c06341ef8716 0x10ac034862b02aa 0x5fc02f81ef01b6 0x26542aa83170632) (w 0xefc6268009005e 0x26743978bc90bf2 0x2cda215c39b0d3a 0x1b44164856d08ee))) (q (q (w 0x1bf4207838d0326 0x25e448086711082 0x3940dc897312ee 0x2a411988f500ba) (w 0x18fc2f68151087e 0x1efc5e1820f00ce 0x5d42fc87b70aaa 0x11be17b82f50f8e)) (q (w 0x82c238c62b00d1 0x11ba26dc1750036 0x40141068401053e 0x121a237c6ed0a56) (w 0x1a4315864d1122 0x1bb429587bf08de 0x136c0ba81330bf2 0xefc189805f03de)))))))) (q (q (q (q (q (q (w 0xc4e195869d1b3a 0x3754237c37502b1 0x17e43db841112e6 0x3734059872f1792) (w 0x36745e4842b0626 0x265434e852b0e62 0x3134004839b005e 0x174439b8739133a)) (q (w 0x27b40ac40098e5e 0xbc17580088627 0x2440a8c988013 0x26744db839b0d3a) (w 0x12b42f740098e5e 0x93478a8384805f 0x104606d81ee8737 0x30d2215c62d08e1))) (q (q (w 0x1d6a1cdc4d50736 0xcd45a942ab8556 0x1fcc4ca82170dda 0x133c34342178f8e) (w 0x317c37644cf8bc2 0x37c44db44db8f7e 0x1696004872f133a 0x13c40086550319)) (q (w 0x4e409b870b04aa 0x26da12ac37b06f2 0x179e004899d1b6a 0x1bb41c889b50be1) (w 0x1f1c14085490d3a 0xa1439b82548be3 0x25c445888cb0b6a 0x26d468a90ad111a)))) (q (q (q (w 0x17445e187c10a56 0x36741c883dd0a8a 0x152434e86ed0bce 0x16d212ac5a50502) (w 0x1adc07488b10d9a 0x17442a4825502b2 0x36741c885a50502 0x3a634e86ed0bce)) (q (w 0x204c07486210fd1 0x26dc4ce80090e5e 0x25cc3858b0e81d3 0x31342954255911a) (w 0x2084295425584aa 0x4e41c7804f187a 0x9541c0837902be 0x1ce439b8bc30e5e))) (q (q (w 0x22344b987b9119a 0x30f41e586f482bf 0x57a12ac3eb0a56 0x177c39782550a92) (w 0xa042e8872f136a 0x207c2a2869d0b4a 0x3a60748009136e 0x3b2a0afc33103b9)) (q (w 0x267212ac3c50a7e 0xb5c22340e981d2 0x381400442858512 0x26dc0748ac5110e) (w 0x14e432e86a881d3 0x53c33085f28513 0xcc60e4878485af 0xf2e254851d1c2d))))) (q (q (q (q (w 0xf7630f862300d1 0x1a72254c3850d39 0x15043d345a59c0a 0x17f60a885f28bcf) (w 0x3692300c499070d 0x17221a4c2fd0692 0x2c8401f46458292 0x19b617280870a6e)) (q (w 0xb1401f87830031 0x3bc2162c05305ca 0x130c2f746738ec6 0x1aee32e85ee8d6f) (w 0x132439246d18992 0xf361e687bc8deb 0x1c2603180d31e5d 0x3b607685b70e19))) (q (q (w 0x25ea2dbc1430be5 0x1c36010870b86ea 0x1b962e787c50dc9 0x57e46f815f1b39) (w 0x12471e82990495 0x2ef440a83cc8e1f 0x1f140ac43cd85ca 0xe340cc89368e37)) (q (w 0x1c34172870f0333 0xcac4dd800f02be 0x1c2638480688e3f 0xb943878d6b0e3d) (w 0x3c4dd832b0e1a 0x3afc342471f82be 0xb1470a47318fee 0x436c0648f488e6f)))) (q (q (q (w 0x1d6e26180688e87 0x19b23d0c7250a76 0x35ac042c019010a 0x3f9438f815f1376) (w 0x1c92010c021001e 0x19242f7466d8eb6 0x1bd63c386f48eb7 0x19ae65a86150cd5)) (q (w 0x126400a8f170295 0x1c9426484cb0986 0x8b20a5c7891ca6 0x17223c3c4971346) (w 0x7c412047bd9e16 0x1ffe3e280ee8483 0x3ada076c1c501d9 0x1425481c58006))) (q (q (w 0x273c4438eff0e4e 0x87c87c880b102a 0x385401f8e6f03e2 0x57c04282c500a6) (w 0xb940108d9d0e3e 0x24e400789bb0e1a 0x3ce2007c02102b2 0x107c20187f10a86)) (q (w 0x3a042c8150832 0x132c392400f8f8a 0x1066533872482bf 0x3e010800f126d) (w 0x5240af898b02a1 0x150e0a08b108043 0x1caa386c6051e31 0x267c067471f8986)))))) (q (q (q (q (q (w 0x1c5c3b784b69003 0x208c39344b78e32 0x20f626485ee9043 0x3b6a424c8ad0b01) (w 0xa6c2f785f31672 0x1fea429c7e90fda 0x1a3c42988918c92 0x2aba449c6270fe6)) (q (w 0x413c3e28ab1083a 0x894371441d895a 0x16044a984931ece 0x5c40a38de7002a) (w 0x1324265871d0286 0x17bc20e8d4f0ea6 0x51e31387ef0be6 0x189c6a781711091))) (q (q (w 0x2ac46d08aae82e3 0x10763e2904e844b 0x17cc0a38171044a 0x2dec31386490bde) (w 0x5c62318fb2828f 0x8920a3c1470ff5 0x17bc2618add0f8a 0x2d9c3fd87f90c92)) (q (w 0x2dec3138893028e 0x42741bd8a5e828f 0x56402a89ec844b 0x27b2256c1591272) (w 0x1d5c40985411d72 0x4a238ec93918da 0x4a663687571026 0x1ea476082e10be1)))) (q (q (q (w 0x127a2f8c7571026 0x17c43b18785030a 0x2f0c17e800f1a4e 0x2234497869d01d2) (w 0x1c1c4da888b1162 0x127e14085490a8a 0x204c24f8e4f1b39 0x18843188c6d0eae)) (q (w 0x4a6094871d02b2 0x24e41b486491e79 0x1a721b4c1291026 0x5f43f743438686) (w 0x127e0348c750afa 0x1b9c54545f18eba 0x31604f80c48e3b 0x26446f684f920ed))) (q (q (w 0x189c79990b30d1e 0xcd419e86ec8ebb 0x24dc19c8a72866b 0x212619c8f36867b) (w 0x19be4a183350cde 0x26b218fc3cf063d 0x19bc49b48938e8a 0x19be4a183351e86)) (q (w 0x3ea237bc6f70b9d 0xc142be48cd88ce 0x23865de868e91bf 0xe9418648e78fda) (w 0x1fbc5de879f1132 0x7740dd840f071e 0x1da44bc88410b5a 0x1e7c6ea871a8f3f))))) (q (q (w 0x19bc3df83e50ba2 0x83c805479f8dda 0x16046fb801f207e 0x24da107c0d51c36) (w 0x8341a6479f8f3e 0x1a84375824d0f8e 0x17440748159000a 0x104c16587c5079e)) (w 0xf9433781dd0376 0x25c44968c750712 0x189c24389791082 0x226637687bf0f3e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,762596454446163486473525157912),(1,229256563482677),(2,1053968765165699183),(3,7646708608147936252796769535459332),(4,128657893818477),(5,1801489334609272867),(6,1067465274222354605),(7,1474617),(8,14020088499304699273269),(9,968391031027835033),(10,13825851550),(11,905329640121639065),(12,72846303955395498699202713),(13,734173611150237787),(14,878304192388882523),(16,72846562344939210748944474),(17,2804229382568962916361),(19,1387141674337476613),(20,3136257265096450080786),(21,31132717844411217835343876),(22,810737553594581141),(23,122060555370571),(24,121510263562434),(25,7017978670445036409790575547867140),(26,990910129816936596),(27,76171219024834237972807745),(28,1468216364308684866),(29,762597965935537946531792830500),(30,1008928926440472727),(31,69520651088250305569431705),(32,532378297377640527027114287255),(33,15436021833),(34,12544348968460132958285),(35,13423018121),(37,11275534473),(38,7646782895129538139507718124453892),(39,1747438439814627332),(40,122417759324477208761040900),(41,8892235973167320187033),(42,9335137992515777994921),(43,1769956437951479812),(45,1842014031989407748),(46,1783467236833591300),(47,9371999935123900637343),(48,7859177769894965215396),(50,633898146196754209956685152408),(52,13691617436),(53,72846082639509208333557920),(54,77380144799410672119701680),(55,7647102304213958635494433285324908),(56,1013427027637010588),(60,222656339492894),(61,11364045560524539576340),(62,229256563884124),(63,1153060608600088757),(64,1823999633479925764),(65,14463967798669093486622),(66,345768926515685266729089921058459346018462),(68,7527140876318724554900),(69,123709353992393),(70,72846082657523606574604448),(71,3568541200344887694725964917444954995088883733),(72,98966449619093),(73,123159664853081),(74,1153060609002537121),(75,4686017981960090558523),(76,14315236411082597957636),(79,1396149973103583251),(80,990910679572709445),(83,815247751231381667),(84,218257487716356),(85,106663500767381),(86,106663500800149),(87,14362566807),(88,873787398487720084),(90,2080894),(94,56494644220227626378174084296067923972),(97,10182836931263069331474),(98,767606243337821438198818209813),(99,873797844385079445),(100,959373384130699413),(101,7527145386516227129506),(102,959373384130732181),(103,959373385405841557),(108,96717644530288698027581469),(109,116558635663509),(110,2576175524320915706143609314246660),(111,1071985916682657967),(114,118488824206716456571224110),(115,1252017190694215698),(116,15704457325),(117,76473450434696951258120373),(118,7933005281334423445657),(119,1966310),(120,86871620378773),(121,117660831645847),(122,122609909039255),(123,1144045712696983711),(127,462835528463515038355910204440691402391577),(135,84628054252200188509888520),(136,462835199969628904653715635878186010746884),(137,7859218305039585222809),(138,1805985234970443780),(139,5192923327529594398855832997855384),(140,229255355711523),(141,6973684508163130433672),(142,1139543211977146581),(143,67707852614109071773253781),(144,23576488659887275137712132),(147,220457316237342),(148,9335137992517119574123),(149,123159664599129),(152,864795044787560597),(154,4746638510890906870621708316000346),(160,1071986469458370715),(161,87421711769690),(162,14094708658025691258927),(163,945862663427567234121858818110),(164,102814874558554),(165,71939794188746145781997658),(166,873787398823305306),(167,102815008776282),(168,873801142919979098),(169,4685968426419324624922),(170,878288799226093659),(171,224855362748446),(172,15436021862),(173,3542126168214151061528),(174,1270046982769172501),(175,1071986469458436186),(176,869297544567791780),(177,208922913775708),(178,2576175524320915706143609314377732),(180,1058449279075852442),(182,1072083882451229714027357880345),(184,1040448625468580035),(189,67707705116723724418359449),(191,1139532214109118621),(192,17047535830),(193,66498779238544706291056793),(195,17047617662),(196,77380144826425672142758046),(197,210015244001311),(198,213860246470686),(199,60452969494814794907189369),(200,9371954912317672464473),(201,7140240110045289796713630539513888),(204,1638520),(206,8892393622248115986594),(208,1013428127551529110),(209,4686036004055584063548),(210,1085496716370075818),(213,217708537167902),(222,123156577591392),(223,10625756950164884652056),(226,572025879535247413),(229,1139534415615467691),(233,864779649745649816),(234,215509513912350),(235,1085494517078212766),(236,4543804502870746586786549281783956),(237,1008911880453062808),(238,10201530392),(239,11363464596172608692259),(241,36270652577777240387076114),(242,11806208974138999431207),(243,1139543212648136897),(244,9445872508951938785448),(245,128451984121095870547787811),(247,1053945679448416410),(248,15436439719),(251,990910129817329860),(252,2804202359321729925138),(254,14647093112288856678418),(255,1085496718316322982),(258,10773132750418941878306),(259,4888632710788249723998257718567065),(263,42041642842532029891479579470201069721),(264,17047289982),(267,58034638019534097551777842),(270,10847144907794660253730),(274,94908572883980428801179674),(275,1751936541212688388),(276,126455515504802),(278,1787965338231652356),(279,240183944479044117070688296964),(280,12544200351321898524740),(281,1769950939722170372),(284,8117540287063193387170),(286,918837140468916378),(287,1144016572014116915),(288,69520023840405004087533704),(291,9335115480016541622435),(295,683372221236001323004608028690),(297,12544276913065118285844),(298,596755109204229364154937811097),(303,1013427026294808729),(308,8523323606392395554974),(317,11363685274753574543410),(318,11806208975238511042597),(319,869297544567791779),(320,14228062292),(322,76775681740966975696674989),(323,977398781112287384),(324,77380144799410671515336794),(334,72846488341756047795757220),(337,314474552489432264189546004505),(338,6491123774564741343056225133461536),(339,1751961284318208030),(340,1342104577746755623),(341,23576378033471526839533598),(343,130306356609221),(345,210015244501039),(346,2311193362001919169026574407485607442572327703016282275844),(347,3615931169354604281894),(348,264946674236686412472698241028),(349,1157557611157397679),(350,113647513554954331595153464),(351,1531277205727518793),(352,1071986469458215077),(353,114855332398787750544638024),(354,8892407114352817414297),(356,123159665344601),(358,1139543212648046712),(359,1144017671995867295),(360,11216124826914795126824),(361,38386973850978079927058470),(362,6287821823397080316824153332318226),(363,1013430874988077146),(364,69823067010599097669501064),(367,959378883769442473),(371,963886881912594521),(372,1720480623255085166),(383,32039412254177979615526942),(384,127243427452557489923858453),(385,32946032764349315794870293),(386,1008925627905540248),(390,14430044280),(393,15436415096),(394,8117540287062388154533),(397,69787045954242076830466700853819899908),(399,9334867747948685631636),(401,277323052425806766473933455364),(403,11363739320697680707629),(406,1387177409069359124),(407,9298122889035068203028),(408,8892407130847639511201),(409,4564074539119003485915158653640793),(410,12886278201),(411,9335137985918976737481),(413,1013423178809458849),(414,14362869817),(416,1884273),(417,56219736625567413851373650),(418,4543794606302567481833748679639193),(420,92367097372725),(421,237712598388891330329757057028),(422,76473265913198172744007844),(423,1008928926440472734),(424,1693419986854879257),(427,959372836119945369),(428,77682819030223540308320409),(430,8117540287063193460898),(431,1139540462862434491),(433,314460346836157933512206548996),(434,1139532216055324835),(435,38387195238942856461041705),(436,63475768845114565749352636001079320635),(437,495234050795078171404071518356),(438,105565532881048),(439,105565532782744),(441,990909029768831129),(442,1892472),(443,6491148519160537985221788831162394),(446,11364059139497638985748),(447,77682818958153849293316249),(452,1139543212782493909),(454,13422755912),(457,1139522868662984858),(460,11437481281887570165810),(461,896345060011310925942534979661),(464,113945944534685603877838852),(465,11363487114170745593876),(466,968391031833305283),(472,188186231035255650212670308356),(474,38387453542908282603651134),(482,112163139592373),(483,475423381433482162232843796500),(485,72241804197143180798926984),(486,9335137999112310694041),(490,1693493112901451832),(491,5192853996842175023676933530714271),(492,7220805243570483685901536854605860),(494,123709890592858),(495,96717644530287048760139807),(497,11437445232199427571759),(500,2821372339032808116344528797699917096947236954),(502,14093884488297558581339),(503,15503523880),(505,14094708658021329158175),(509,905329640121507961),(510,139650863194298),(511,14429782137),(516,462800137686987720918924717836829974495236),(517,1751946989861617668),(520,70729982713722604927254677),(523,1724947384007925813),(524,72846562344939211621671081),(525,29622261658783013325389849),(526,14094393464881956249662),(527,139651869827258),(528,9334921801040624099485),(529,71334740884036637108551881),(530,114856217959603480078295148),(531,572008834085068822),(532,132507192090782),(533,139103053381722),(534,8523328119890110873736),(535,122608902725799),(536,1008911882332151963),(537,8892344074403931758745),(538,77380144655278989490167977),(541,596755109167304350809791520921),(542,4464548965035050205204),(547,9371810783939551150250),(548,70730277929187277658038362),(550,777511577262194832877031866391),(551,126457461932231),(554,1032471312683530551535730122781),(555,1720444882952659003),(557,31133234452349765762490418),(559,3320792278522405650501),(560,1769961388371099652),(564,112163609419970),(565,116561924366530),(566,115461271264321236297048158),(567,983142),(568,1139532213303607386),(569,5906014213),(570,3136257270044453732370),(573,1720444883153985567),(575,4464548966684787482649),(576,8744797139563191902377),(577,16107651130),(578,1004422027338637506),(579,1720444883154198593),(580,1035945575462789314),(581,1035945575865442498),(584,9335016388727896219737),(587,1787979085415464964),(588,113262651236539),(590,68623971425746554798507030023783464990),(591,9335115469570644213932),(593,115463853718395369468395551),(594,11438125345562350256166),(595,9371999958216127406176),(596,855787294702895162),(598,9335137995266167677048),(599,1966248),(603,60154260318906063223797990903155015722),(605,6815642328223758437716130326216744),(606,421971238565678108005770425813074329149444),(607,112713566543962),(609,129206375243866),(610,113813078171738),(612,129206509461594),(613,129206240960602),(614,1966201),(615,240188780772735502628699062304),(616,1053955576194228315),(617,1053955576127045723),(619,4685914399168258383925),(620,5152286701150514705735107072065631),(621,871577494586896340705740496921),(623,1157564759124213952),(624,7140250009032021575736528674111565),(625,869297544567824553),(627,83419239239165634297397269),(628,9371981919621382651986),(631,25692477869176789232009237),(633,72544072477960097427120281),(634,1040424983753687203),(635,7933059323981001466009),(641,14094456513075769819230),(642,115465402853035462873514063),(647,123159329726664),(648,846779545894019226),(649,8818557098110100299936),(650,102266125508775),(651,15436677240),(652,14130629348860174704669),(655,1247513591066845202),(658,990902981179383898),(659,10441334571815429300290),(660,13423149177),(661,17046683768),(662,9335137992516583260333),(663,12396716465226540220488),(664,9298113881829974696000),(666,106393737231308272828137564),(669,1085498367852109997),(673,71939794188725254859743413),(674,12483231795),(675,31132976175410884515184644),(681,118761550749717),(687,17047027838),(689,4686035980413332258820),(690,93090940984534540164202549),(696,633898146602650122576448626857),(705,71335294173754012357468323),(706,8301994212053134778540),(707,138551887888505),(708,11437945198278921879590),(714,1751970081485447198),(715,116561655562329),(717,1008922878186299481),(720,4685914399168862527547),(722,1139543211976359994),(725,225328059175747842285173432324),(726,990910129817165977),(728,38386973850978080128409625),(730,1387144423384981540),(731,999920074226901082),(733,22972025741072761161400324),(735,557138306830746684840423358600),(737,945824577541351404649922805790),(738,123160269340847),(740,120959836307546),(741,37782326334113491792052260),(742,5192893617573557325512256091717806),(743,16107110512),(744,15704457322),(745,9371950409822925733979),(746,1153054011731828909),(748,475407362908000738531976036394),(749,13422755881),(751,1153060608667033690),(755,9445818464107209957577),(756,122610379219034),(757,122609976328282),(758,121509659238490),(759,122060556288090),(760,76473413581741750241296556),(761,122060555894874),(762,1144037465621446747),(763,122059347935322),(766,8191345267310241005658),(768,927847638728401050),(769,12765628835850292469837),(781,63140905975317497502769083460207607812),(782,123709890928730),(783,123709890863194),(784,139103322218586),(785,123709890469978),(786,121510330736730),(787,139103053717594),(788,121510330343514),(789,139103053652058),(790,139103053258842),(794,7158151941202637955222),(795,9335138000214775570625),(798,1076483471210889374),(799,8265136757101452034139),(800,1144052856703123519),(801,3542202753600092225566),(802,990902981246558298),(803,139650863153215),(813,123710025162842),(814,123710025097306),(815,126458871218272),(816,123710024704090),(818,563010433741979690),(820,122609976598618),(821,37782510954689810357551133),(822,8781713157801966272602),(823,1139527816599478329),(824,3514721),(825,1139539909750784111),(826,533621239635716111398738916394992837074990),(827,534855084593275339968483631240),(828,1139543211977121945),(830,314473343563617153160065802296),(833,31060366573502569854212510969555304217457899798548),(837,1396151622773940246),(839,1157564758318907584),(840,1157548814259364036),(841,25692736060538478311809058),(842,4612172441275964235802),(843,8892402629996791455920),(844,4686036005155095937084),(845,72846451614928575923609761),(846,12483231802),(848,13355938164705535516714),(849,940872817863784683876055998468),(851,1042465502581863161407658934276),(859,1058467972988379226),(860,1878057675569782834),(861,1013430876330606682),(862,9372022455321128034474),(866,126035128795223068785655858),(867,37783396357874051482624025),(868,15436562490),(872,1058469622255837274),(876,13208440772759499882534),(879,1753214),(882,16107888760),(886,12885884992),(887,130857723322443),(888,8892371093803075444872),(890,1062978720179544154),(891,16107110441),(895,1144037462735388731),(896,4612127421224354021426),(897,4686035980413332406276),(898,792320012116377257676477235225),(900,1013427027838337177),(901,1966200),(902,4612172461069321281586),(903,71636271232045709136306329),(904,14130620340011451170884),(905,945896811412502724753870299167),(909,14429388902),(910,126457259958344),(911,1062978718434410586),(916,1071985918763180202),(918,117582129842010983993188398),(920,63477776803668650371882496614585827416),(921,37782326334113491792052244),(923,77380144848939821116498073),(925,8486331033006330159268),(926,7600932352364429648023),(927,117661368910023),(928,869299194237984938),(929,37222745127465641966553276577310015641),(930,1148557009375371445),(940,14020669548871533035612),(941,120959835824218),(942,5152358509530848032815284848107610),(944,115457101678586854822494238),(946,118488824206714809048744001),(947,118209580572724),(948,1153060609002799285),(949,126035128790719469157810180),(950,1153060608600088763),(957,126941897095547263807561732),(959,1008911880453030037),(960,38386973855495975353147424),(962,132507192058014),(963,1042465502766326077650983075844),(964,1062978720179380399),(965,112161730027669),(966,76775645059171101783130275),(967,188186230407953749620159610884),(971,72846562295393016972910701),(972,127008626384985),(973,115459795335587523958890568),(975,42041724006836090882138222173596147832),(976,72846562344939210748952666),(977,77380144799395826833367193),(982,53174312725014208473401163096372215840),(984,626470506440697808269384097952),(986,58492846981491014014678061379698040861),(988,237501088940082),(989,13909417042062166655007),(990,126038634172014473423323195),(991,15033368672),(995,11275272232),(996,1396146674367586326),(998,4686036005156035502171),(999,210563054059573),(1000,4686017983609693544508),(1001,126038338654803130382508082),(1002,8486042741599765962793),(1006,15503622196),(1008,1711436584052072493),(1011,9335025395928023793826),(1022,1139543212648046773),(1023,1966295),(1024,64382458077957500022628501),(1025,8892393622248183431344),(1026,314466089898014509988858830907),(1027,14315177831297999798312),(1030,76472712510875412037148821),(1031,72846082535912671599206553),(1032,8265100722255575720089),(1036,8892344070555104092313),(1037,8117540287063461896354),(1038,14499703851815465615364),(1040,8892393622244089069667),(1041,132507191148643),(1042,7121285485099551572116),(1043,123158725328985),(1044,72846562344933164509102256),(1045,1860056471602683969),(1046,65139818576356007310426031131403206660),(1047,14647012061241271402500),(1048,76473229055752567178887355),(1049,76473266012291109381177531),(1050,5132034003921194591300463016452146),(1051,959370086871015577),(1052,264946674236677399775751061508),(1053,1693419986049474585),(1054,1058467972988395610),(1055,3514709),(1056,3547457),(1057,11363487115820214427668),(1058,104575662488404121520398365),(1059,227054654545955),(1060,109964048670777),(1061,242663753787876050948525039647),(1062,118488824206719757052502081),(1063,8781713157804315213980),(1064,71939277558298949392384158),(1065,1153060607727730778),(1066,130869835760325128897200163),(1067,130306625151181),(1068,116561655308372),(1069,1720444884026400827),(1070,127243058301481241373081635),(1071,126034132481866612198375459),(1072,5),(1074,3615931169354604281878),(1075,3252501),(1077,96717644530288698228908057),(1078,14429978688),(1080,227057674862657),(1082,126456723087424),(1083,3514649),(1084,16107601972),(1085,3219739),(1088,4612100382032457539620),(1089,233103042428978),(1091,16912449656),(1092,15503720512),(1093,227055728476210),(1094,231453774987314),(1095,235302065684530),(1096,210021687222334),(1097,1148557007496216757),(1098,3252517),(1100,344405803064001254995319041527814852436088),(1101,1711436584052072507),(1102,3186987),(1103,3219755),(1105,3285291),(1110,13624737989),(1113,3416373),(1114,3449141),(1116,12885737536),(1117,3547445),(1118,99517682000020),(1120,3449143),(1121,9372081019710080008285),(1123,123159665246297),(1124,3416379),(1126,8117526771866264608916),(1127,4612231013362437890104),(1128,1966294),(1132,314469112544483328403635109920),(1133,1022595298862900288690424864850),(1134,3416411),(1135,67707963429699097654919316),(1136,77682855995770381813678236),(1138,3187019),(1139,628950013259829423158079226012),(1141,1085497817156591772),(1142,117661972496473),(1143,229254751731762),(1149,106389051204313617334280223),(1151,201765618565150),(1152,3449173),(1153,210564597612600),(1155,16912810108),(1156,990910679573160136),(1159,1153054010590732464),(1160,435611942594511115660230510666111464570905),(1161,118761551593629),(1166,8302034753247350751265),(1167,2271793298505211346592743616036868),(1169,3416421),(1170,3449189),(1171,3481957),(1172,3449191),(1173,210022760964158),(1174,3416427),(1176,3481963),(1179,1753208),(1180,13422755943),(1181,1697974714175733813),(1182,1711436584052023325),(1183,1638503),(1184,94907539839257717953232922),(1185,12886147129),(1186,1711436584387567645),(1187,207264519176245),(1188,210015244501051),(1189,1720480623255085150),(1192,12766061181414587195418),(1194,1139534415213011092),(1197,1035950524204638402),(1198,106389051217826614904102937),(1200,4612231013361833705528),(1201,1035951069799063641),(1206,126454038732824),(1207,1085498367852232860),(1210,117582129842005486636482625),(1213,16108011640),(1214,1085496718316355740),(1215,12885368885),(1217,1387210943570026501),(1219,767606846989047481374020403218),(1225,864790092891226173),(1226,139650862612543),(1227,77379554490089514330497177),(1229,11438017219589277442089),(1232,123159530635353),(1234,114856586948539145317204093),(1236,127007821332569),(1237,117661167190105),(1238,1966280),(1239,5192893613644031880424195819307160),(1240,76776087569335493298339932),(1241,1342130966160039973),(1242,15704457315),(1244,7084364968206871494804),(1245,12886376505),(1247,959372835851509917),(1248,1693479913930039384),(1250,1144019870549000249),(1251,15436791929),(1252,810733705035440277),(1253,126456320434234),(1254,1753256),(1256,15906611389),(1257,1008922877246513210),(1258,12765570287955625025562),(1259,9445602263833278414911),(1261,1892478),(1262,72846082657525256110481568),(1263,128658296479850),(1264,1139528917520589001),(1265,4686036005155968368732),(1266,9445818463007362638025),(1267,842272647731691668),(1268,15385025961370646364187),(1269,990910129817329812),(1270,11275272295),(1273,1720444884026400815),(1274,36573400640615597048528916),(1276,4686036004053637832726),(1279,77380144799410672119767247),(1282,1711489362824798267),(1300,105564391546944),(1308,8892344059559786389657),(1317,1720444882751332383),(1330,8634112156673470488634),(1333,14094708658025691258911),(1341,1139543212648308949),(1378,15704498285),(1386,1720514709994324030),(1392,9298212981914779746415),(1400,1720444883556851791),(1405,864794493554991161),(1407,1139515171880214698),(1408,196271215050812),(1413,1711436585125814325),(1415,210015244632123),(1416,869299194237984922),(1417,139104127639708),(1418,2761035),(1419,3383607),(1420,3088695),(1425,1148557008972775612),(1427,72844901903755708244213923),(1429,2089200),(1438,4612181473215237333045),(1439,1630371791967707210),(1440,1085496718316355754),(1442,14130498728526183047193),(1443,1071985917353828522),(1445,239462111712264469002336358348481760792121526676840466),(1447,8892393620048757399710),(1449,4685968424769855832102),(1451,11584848046354197815322),(1452,990910129817362633),(1454,3383679),(1455,207266465562686),(1456,3416405),(1457,2793781),(1459,139101912703165),(1460,544757999817130445397331189810),(1461,11363464597822077575204),(1462,72844901930781155104465056),(1463,8892199939422498898056),(1467,1711436583984865309),(1468,77380144655277889508679840),(1469,1720444883154198590),(1470,1148524020402397338),(1473,3416445),(1474,3121529),(1475,139104395894977),(1481,3615944689499402313753),(1482,1139515171880214682),(1485,38387859321729511548502072),(1486,1270064574820999191),(1487,210015244378174),(1488,1144036913785069742),(1489,309521583406484639259858272312),(1490,3449209),(1494,1071985916682657955),(1495,115465402853035462605004832),(1498,113262516822174),(1499,14094348405790032576606),(1501,8191327264457341755544),(1502,139104396091548),(1503,9445872508949925273776),(1504,37782326356634788933599264),(1505,983045),(1506,1720444883556900943),(1508,1139540462862295221),(1509,1387139475112755220),(1510,229253677752355),(1511,7822248249101095469207),(1512,14094366441083625267294),(1513,869297544769216676),(1514,77380144655278989020307616),(1515,208915598319661),(1518,210015244501057),(1519,633902075796053851399305691310),(1520,4686036005156035461182),(1521,242665567545643949252132880409),(1523,231455318540353),(1525,8892371088304913244318),(1527,93091752596224042141425684),(1529,123710025162926),(1530,1153054009651191984),(1531,633893310309008307953239031960),(1532,1085482422651699358),(1535,1153060607593291933),(1536,9445818463006959935664),(1537,11363640238757300838436),(1539,9445818460257039810735),(1540,116559507824724),(1543,132507057873052),(1544,14228742341),(1547,8744810636617775857818),(1548,1711436584052072501),(1549,77380144799411771429953708),(1550,208915598762076),(1552,76473450412163558012264601),(1553,104466155413658),(1554,11363739320698083385380),(1555,128656686538949),(1556,1693419986855043137),(1557,1071983718196175017),(1558,8892159402078050238600),(1559,8892393616748611903657),(1560,14130485216627722174490),(1561,208915598762044),(1563,128657827389637),(1565,36573252940546272940818452),(1567,15705358435),(1570,210019539738718),(1572,1085497266528452719),(1573,7933059328929743315097),(1575,1139543212648046780),(1576,1067456478330593434),(1578,9371810764144247578657),(1580,115464222261397151128420383),(1581,1693419986049572889),(1582,93090424309049696622772249),(1584,7084401006900703273116),(1587,1396172513696243753),(1590,139103322218668),(1592,38387859321730061505667097),(1593,38387859321729511347200025),(1594,139103053717676),(1595,9335137974922652352688),(1599,1414200106009714714),(1600,126458065264724),(1601,1085498367852257482),(1602,8892402623947866644656),(1604,123156108107928),(1605,1720444883825385566),(1606,1711436585126076507),(1607,96718677547956825963823152),(1614,1396146674166276143),(1615,93700016026272172398280742),(1620,93091900048575593386844185),(1622,210015244525599),(1626,1711436584387518493),(1630,7158151941202839290006),(1632,15436775508),(1633,15503884372),(1634,1085497268340842666),(1638,209465085984824),(1639,1736788),(1640,8892344063958369771673),(1642,1153054010724966576),(1646,1067474619869798548),(1647,8892344070555641102472),(1648,103366643802266),(1650,1396149973305196582),(1656,93090424349583742737989661),(1657,102265856663610),(1659,139101912670389),(1664,138554371817629),(1666,959370087072440473),(1672,106389051217824416216391709),(1673,1013430876867567764),(1676,1396151622773940262),(1677,15436415097),(1688,572011035054719035),(1689,1139543212849717450),(1691,210021687222331),(1692,8892402623947866644649),(1694,1396185707433099286),(1695,10441091348295003054098),(1699,56498437072915586417976205945428394004),(1703,1139539913106489500),(1704,1085497268340482223),(1705,14094708658021329158191),(1706,77380144799411771899814089),(1707,106389051217826065685258313),(1708,779215655409049736),(1710,72846082666534654589804701),(1711,1878059874593038386),(1712,569483248557709473859642834972),(1713,4464494904794943995929),(1714,1720444884228038715),(1715,1720444883153936415),(1720,1693419986855043128),(1722,11363640236558076231700),(1723,15705227363),(1727,242662847204281874212022796308),(1728,11437553313642279329817),(1730,12544200349672429494291),(1732,37782916629923850497703956),(1739,9445818463005819019437),(1741,1693419986854780953),(1742,12080578612),(1743,1693459023209111640),(1744,1720444884228071486),(1750,96717644530288698296041497),(1752,15436677241),(1753,96718677547956825762471984),(1754,139104395993269),(1758,1711436585058869325),(1759,1711436585058607149),(1760,1693419986049638456),(1762,792374714829109685930913316909),(1763,12544348970109601751060),(1764,1711436583985127484),(1765,12544200349672429731907),(1766,1139513522209980564),(1767,229254751756307),(1770,1720444883825385534),(1771,93091900048575592447320089),(1774,1387139475112747028),(1776,1387155418031357977),(1783,6863004042621630111892),(1784,1139543212715417813),(1787,130305551278274),(1793,1153060609002799291),(1794,139104395993275),(1799,112162871140533),(1801,1062978718233223331),(1802,9445818464107209695401),(1805,990910679572979865),(1806,17114398841),(1809,933445177037821636662268747858),(1812,14093884491596361637947),(1813,1711436585125814331),(1814,1720444883556614191),(1815,1711436583582212125),(1816,1711436583582310429),(1817,837759151493054619),(1818,8892398125847408255189),(1821,1153060609002922204),(1822,6789212563826609037448),(1823,4686036004055785627713),(1824,11216124833512066236456),(1825,12986998773583127879712),(1827,1711436585126076501),(1829,878300893853974677),(1832,959370086870974617),(1833,1071986469458370723),(1834,11476992165),(1836,1396185707835727910),(1839,1387155418501259289),(1840,4612172439626495467540),(1841,106390158162085375443140688),(1842,1387177409069359140),(1843,1396185707433099302),(1845,131405465313438),(1846,7416419876731041923225),(1847,7416460409127688241305),(1849,14093884482799194873915),(1855,2089081),(1858,11806479210458210852889),(1861,837768498012176421),(1863,4612172461069388365874),(1864,12483723315),(1868,4686035996358868475963),(1875,8523224523902394065032),(1876,4686036005156035239995),(1878,864788446912536744),(1879,1153060608600187068),(1880,4686036004055584309313),(1882,1396185707432951830),(1889,109963243364404),(1891,126455917781044),(1895,8892402629996791210153),(1899,1711436585126027349),(1900,72846525401904322818277536),(1908,123709890928812),(1912,1139541563380416668),(1913,1711436585058967637),(1914,314474552895283151809292992537),(1917,255),(1918,9445602263834016809135),(1919,103915929772194),(1921,9335137999664885350570),(1922,1085494517682479270),(1926,16107880569),(1928,14362935417),(1929,626468994619286449688080244892),(1930,139101912670395),(1933,231452700983333),(1937,1693479916614393944),(1938,1067459227311104173),(1940,8892402629995650212009),(1941,8892393622246639657129),(1942,1139534415078301844),(1943,1013427025690697876),(1944,1878069771338784859),(1945,1139534415078531225),(1947,109964048670784),(1949,96718677547956825762471968),(1950,77380144799411771899830473),(1954,14362820659),(1955,4686017981960090509368),(1957,8892159405376853581960),(1967,102265185853589),(1969,72846562344933714600403120),(1970,129758144225455),(1973,139654083887225),(1977,139650862145595),(1979,846776247090618516),(1984,918837140468826260),(1985,121508182917277),(1987,864793395117137981),(1989,115461787773155301506318398),(1992,9371954898027645567102),(1998,115461049885357062149365854),(1999,945855711513664509613915856992),(2000,139653412798585),(2002,1013428677709832349),(2007,72846082657525255842046111),(2014,138553901154425),(2015,1144046262788341919),(2016,139651399532665),(2023,14020489371901022273595),(2025,9298194964216057405525),(2027,633893007081312119729128022171),(2028,1008923978503266397),(2030,1387207645035118597),(2031,17047543934),(2033,6369414459848786694579663816376346),(2042,1013430876733087897),(2043,7379562422875380580415),(2045,9445818464107142848717),(2046,1135030265762709597),(2051,9371954913421211107496),(2054,1058450378587398298),(2055,1035933475935141951),(2056,842268249215500451),(2057,5192851522472700311601660032172184),(2058,17114644601),(2060,109963646017594),(2062,126456723087417),(2063,126458870571104),(2064,1035951067718426709),(2067,102762273731957281459183645),(2068,1035951073825595481),(2070,8486457146986680074329),(2073,7527140881267734954138),(2075,1085496718316380336),(2080,8633923006041897058458),(2085,15238064573655093862462),(2086,8265096218102433816648),(2088,8744815148463807750298),(2091,8744319707418108330040),(2092,8523368656685273522371),(2093,105563922063512),(2096,8892344075503443386521),(2097,1058458075168858268),(2099,208915598417965),(2102,1139540462862434485),(2105,60153611234756722313895573175625154594),(2108,8892389092256921264297),(2109,16108019824),(2110,16108019833),(2113,1058449279075770522),(2114,114856439230457069416792156),(2118,72846082535912671397879968),(2120,208915598368813),(2122,208915598680141),(2123,72846082585455016682102953),(2124,841825826218405933860268695589),(2127,96718529974004236287385648),(2128,11585253371970129977397),(2129,683372220534966501408489250834),(2131,954852741670437013),(2132,9335138000213634621628),(2134,1860040527677186101),(2136,72846082535912671397879965),(2137,990909029500231833),(2138,10182981076687983411221),(2141,918840439607877786),(2144,1396182409099517974),(2146,918833841128644764),(2147,8301940156211544694937),(2150,8855500134100294574284),(2151,102762273731957281123762196),(2154,93090424430653484034334749),(2156,14093884486097931083823),(2158,14020489371905116053596),(2159,846776247090651289),(2161,229254751731771),(2172,126456656355490),(2176,29622077177831479294066738),(2177,14130498728526115938329)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2466517 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x114c36981f51ca1 0x26d407488990026 0x25cc4928c75079e 0x1e7c31386ed090e) (w 0x1c2c6da89370f7e 0x4c3e1852a8027 0x130c2e44013926e 0x2d741bd84870266)) (q (w 0x1c1446a88d31192 0x1fbc2a2869d071e 0x26e2382cbc920da 0x31d483c8061101a) (w 0x1d2c123807f0fca 0x154410c891e8f3f 0xb4c35c8c9d06ce 0x5643cf854509d2))) (q (q (w 0x230442084130f8a 0x9cc4b9897112f2 0x189c63a84870c9a 0x7740dd89370e0a) (w 0x1e4c3768bc30cde 0x4c53d87bf0e96 0xb4e3a289950a56 0xd606a8035126d)) (q (w 0x1af409989511e05 0x1821b3c26713ce 0x266c3bc8ef10516 0x230446e83670d3a) (w 0x19343e3897312e2 0x18ec3f2837f090e 0xd42fc862718ea 0x1efc29582d301aa)))) (q (q (q (w 0x1fc3768a7b0e8a 0x3bec34740358026 0xb4e01a801300fe 0x144a1b3c955126d) (w 0x1f143c68fbf03a6 0x15e440d88ad0e4a 0x130c29241d38b4e 0x4c40e9893686ff)) (q (w 0x353c58983bf19ee 0x18c401a836701ae 0x4c03f82d31012 0xc64104836e806b) (w 0x4c66a780d7063a 0x74e1e783d100e1 0xd42dc835d0262 0x3ccc00982d30c62))) (q (q (w 0x1a3c3f6401385a6 0x4c640d8068806b 0x2332169cdb51359 0x169c470436781aa) (w 0x144e2c0857901ae 0x1914326890317a1 0x3e745bd875a8e0b 0x191c3e5894d16ba)) (q (w 0x1f1480f8fa10e0a 0x1a3c2898bbd115a 0x209c33787ed0fde 0xba2289c0130b5a) (w 0x3f043238b7b094e 0x209c3e5894d16ba 0x1c1637c8a88894f 0x144e28980eb1359))))) (q (q (q (q (w 0x35c46f8757041d 0x1fbc3f6868f177a 0x2dec555420f8a26 0x2ac41f28da08a27) (w 0xb4c107478d955e 0x131626286ba841f 0x2abc5588e2914bd 0x1be47fb46bb94e6)) (q (w 0x3e723f2c9030a26 0x224c10748098c9a 0x1fbc3a589ac841f 0x20a4228420f841e) (w 0x18412286e10dba 0xd94142880d019e 0x9161c48c750c62 0x2d7436ec5131f81))) (q (q (w 0x191c414c7cb129a 0x193455b4899904e 0x197c29ac535119b 0x209c3e589570ce2) (w 0x15fc12288988cbf 0x197c4d68305008e 0x83c2fc86310c4e 0x26e232fc66f0026)) (q (w 0x237e7c08899841a 0x7c44cc8990639 0x31d432f857708d2 0x3e8200fc20f0c72) (w 0x7c40c744698c9a 0xa144068245069a 0x26b41c4804718ea 0x129a0f8c20f0026)))) (q (q (q (w 0x189c00f81f10f8a 0x19bc009820f0c62 0x31d41b288de803f 0x82c44c41f18c72) (w 0x31d400f8245863a 0x15dc122401f841e 0x7e1078c75003e 0x14a2142c7fb15a1)) (q (w 0x7c1a6c0d5063e 0x224c1078c750026 0x131c1308014803f 0xe26214896f1de2) (w 0x3cc1fe801d035d 0x1a3c1c481db0f3e 0x17d463a863b00fe 0x33c00ec6310c4e))) (q (q (w 0x3ce63a8753048e 0x2b1c5cf82f30979 0x2b4450b8a61193e 0x315434341db8c8e) (w 0x76c2348b7b0713 0x2d7458b867110c2 0x191c3e5894d12ae 0x4c337879f0f8a)) (q (w 0x1fc34786270bf2 0x33c21f8631104e 0x3cc63a8753048e 0x3f0200fc20f003e) (w 0x1f2c4a68b5d16f6 0x19bc0f886470e0a 0x18c441386270026 0x4c1a6820f003e)))))) (q (q (q (q (q (w 0x7e449820f18ea 0x3ce29284490af1 0x1c42968f0d0025 0x2f220edc01f01ae) (w 0x14dc26841f191ce 0x61a107d05902e2 0x2ef43f74147828e 0x7c45558647028e)) (q (w 0x51e4a68b5d01ae 0xd360c3878d14e5 0xd94067820f0301 0xd342b98639003e) (w 0x51c4a68b5d0c4e 0x144c1c4420f83b6 0x83c5558647119a 0x19c40a385f90c4e))) (q (q (w 0x24c4a6895716ba 0x24c0098d9f03b6 0x14d4555414783b6 0x1444167801a83b7) (w 0x3ac3ff401b84c6 0x23843f740eb828e 0x3e7c564420f8fda 0x35c107434d9012)) (q (w 0x1344228438981d6 0x33c23b83a50a6e 0x15dc31389e106ca 0x28641a88ac6887f) (w 0x25cc5d2886d0dce 0xc821a6c7c5069a 0x357c58b85510056 0x2534327864b11de)))) (q (q (q (w 0xf5423f82f3129e 0x2b8c5118a6d15b6 0xd3456889a71506 0x4c337843f0c8e) (w 0x189c3ff87c5187e 0x3ac0a383890bf2 0x16e42be40eb803e 0x30dc2f941478c62)) (q (w 0x51c01a434d8b92 0x8d43718180806b 0x124c18e831906de 0xd4854857d0b02) (w 0x2aaa01ac01f01d6 0xd211ac7f70c9a 0xd6075801f13d6 0x3ac01a824518e9))) (q (q (w 0xd4859801e806b 0xf6c57f864681d7 0x10fe48185128713 0xe241ff812b0abe) (w 0x394472a80eb0c4e 0xd406a8147106e 0xd600f80130cde 0xd601a87451655)) (q (w 0x1fc00f81470d1d 0x353c06b87ef0e96 0x2c8c01a40eb806a 0x31c450c40eb81d6) (w 0x2d43738a79158e 0x17e4009801d0f8a 0x91c06786270c62 0xd4075807f0fc6))))) (q (q (q (q (w 0x433482c80ee803b 0x15cc067801d0e8a 0x91c3188639003e 0xd4075807f0fc6) (w 0x760758c75048a 0x1f8c3478cc51a35 0x1fc00980eb0c62 0xd406a831d1caa)) (q (w 0x12ba00fc01d106e 0x7441b801f0e8a 0x740e982d2803b 0xd6079857c803f) (w 0x1f2c4a68b5d0dba 0x3ae4138647060a 0x3ac079c7c51b61 0xefc67b8639003e))) (q (q (w 0x3ae3378013003a 0x2aac5398dad1425 0x24c3e589591082 0x19bc00f80eb13c2) (w 0x191c67b838f0026 0x26b2075c01d077e 0xf3c03880eb14f6 0x26e20a3c01d07a2)) (q (w 0xc1471985eb1e56 0x16042be81a709e2 0x130c29285ef0b92 0x1d441df863907a2) (w 0x1fc347801d19ee 0x2ada0e9c14701d6 0x1f2c4a68b5d0a26 0xaa169c647048f)))) (q (q (q (w 0x31fc2e180a30d72 0x195c0f28d3d05e6 0x327c4308a7714c2 0x21045bd894b173e) (w 0x25644648b5d162e 0x191c6cf894f129a 0x19bc0e980b5104e 0x741df838f0026)) (q (w 0x51c34787930e0e 0x130a015c0eb00fe 0x278419b809305a6 0x1fc0a3868f0056) (w 0xefc009866f01d6 0xae77d801d19ee 0x18e401a837f0af9 0x269c0038a6c8127))) (q (q (w 0x25345ae82851296 0x17bc32487cb0c8e 0x24c2c0875507d2 0xefc1c7866f0eba) (w 0x7c46380d509aa 0xac1b380130b5a 0x20a400e8cf70c72 0x16b400f88c70cde)) (q (w 0x18e401583670026 0x741df864719ee 0x69c2148724800f 0x18e426185ef0b92) (w 0x1fc34782470ea2 0xefc3378647000e 0x4c2d6801f118e 0x33dc31c802b06ce))))))) (q (q (q (q (q (q (w 0xac1b38f37003a 0x7467b86390026 0x18e401583671126 0x8b2003c01d19ee) (w 0xe440d580e303be 0x5148608e591abe 0x29245398aaf14be 0x19244298a130cae)) (q (w 0x3f7455b87fb173e 0x25344598b5d162e 0x3a4400787cb129e 0x4e4d58647000e) (w 0x24da00ec5a70239 0x204c702801d0026 0x4e31889ad14f6 0x1f9a00ec0910699))) (q (q (w 0x7e6a7908300c6 0x5f41e0802d0fcd 0x15f400fc091003e 0x17c462887ee8057) (w 0x440c24140639e2a 0x18e4f08063083a 0xe445a28d650e35 0x244031801f0d3a)) (q (w 0x173c6ce893712aa 0x1bb44ca852b03ba 0x16e40038631099a 0x5dc2be401f8026) (w 0x204c2a08bf70d5a 0x18c400985b9003e 0x7e48485ee8027 0x22b439540638cb6)))) (q (q (q (w 0x26b433c801280ff 0x309c3ad846c8127 0x25340438b5d04d2 0x1f2c16784470036) (w 0x124414c828f0192 0x3c542f884630fde 0x3cb41b9857901a6 0x4c2de800f0c62)) (q (w 0x124200dc0070126 0x1f2c2be80b300f6 0x1aec4b988b5174a 0x18c443c801b1d22) (w 0x4c2de8007001e 0xdcc1ac835e8037 0x13cc077407b8eda 0x353c14b80c918c2))) (q (q (w 0x15e4069806908c6 0x18c40038f2d06e6 0x18c400d807b0b7a 0x3dac04980130b7a) (w 0x37c200dc7ff126e 0x150435681cd177a 0x16f4049801b1026 0x39fc009c6310026)) (q (w 0x4e00987c3126e 0x5cc2c088ad0b91 0x1774112401b82fa 0x35dc1c883e1215a) (w 0xc1203dca7314be 0xd342c0857901a6 0xd342bc40938292 0x1b8a051c3050122))))) (q (q (q (q (w 0x403c82540eb8442 0x32408ec0eb0dce 0x1e7427e873f097e 0x25342948e3d0f4a) (w 0x48c46389bb0f96 0x51e0518579024a 0x1f2c4a6811d0a51 0x18f428d88c71376)) (q (w 0x53c06485c5002a 0x22b41a68f130bde 0x380c00380a3028e 0x3c541e089ad177a) (w 0x28e0098093041e 0x2bc1b580eb17a1 0x1214324863d16ba 0x17bc218814f02a2))) (q (q (w 0xc14456834d1e26 0x83c051857d0b02 0x25344d68093177a 0x4c46389bb0f96) (w 0x1e6c5444093800e 0x1f2c4a68b5d0df2 0x4c00388c71376 0x24e49b8fc10126)) (q (w 0x86010814f0851 0x2142051c4c30b92 0x2d1c4be826b0912 0x15e40d788ad09e2) (w 0x1dfc0488e4b1392 0x130439240af860a 0x2eb406480ae823b 0x2c4290873c815f)))) (q (q (q (w 0x25f413583830912 0xc1445684f1168e 0x474057857d0b02 0x8d41ed8763175a) (w 0x25345ae80a30a26 0x2adc46389bb0f96 0x22c2057c0a30bea 0x326376837d1056)) (q (w 0x51e00987bf000e 0x1604456897d0085 0xe3429581470166 0x3c541e180a3015e) (w 0x24c3a587ef071e 0x24e4d68013000e 0x76a057cbdd14ed 0x26ec3e589570ce2))) (q (q (w 0x41194147918e 0x2aac54387651aae 0x142c7ee8a4914e6 0x17943db85510a9e) (w 0x3e41c381330bc6 0x19c43fa83db028e 0x8d428988b311ba 0x1f2c481894f12ae)) (q (w 0x231c00385551376 0xf0413985f90026 0x24dc049862718ea 0xbb441a40938422) (w 0x2ef43138a4914be 0x189c01a857501a6 0x252a0a3c0071376 0x22b42f781738c92)))))) (q (q (q (q (q (w 0x25345ae81470b02 0x231c00389bb0f96 0x189c01a8305135a 0x51e0cc80130126) (w 0x1a7452089bb1875 0x49412586ff1d16 0x15e405983050246 0xa3414b807f0b02)) (q (w 0xe3c00d83d318c2 0x231c003874b0fde 0x189c04989ad0026 0x6c0a382108037) (w 0x24dc4dd87e48037 0x24c00988c7000e 0x2f4200dcab70036 0x3cc00d40938f8a))) (q (q (w 0x147a00dc01b061a 0x210404d80c507be 0x25e421388c108aa 0x3242d8897312e2) (w 0xf846ce83911296 0x31632686ed0d3a 0xf0478a846709b1 0x19242f98149041e)) (q (w 0x3c52064c627000e 0x1a3c3a587ef0146 0xe1a079c6270eda 0x48e313820f0292) (w 0x1604048802d0269 0x3c541e1846706e6 0x3cc31380070246 0x3c54069820e805b)))) (q (q (q (w 0x2462e083730afa 0x25345ae8c450059 0x26ec09580c90f96 0xb6009801b000e) (w 0x760fb801d0af9 0x3cc048802d0b52 0x6c00980070c4e 0x3265ee8a72805b)) (q (w 0x2d7428982350fea 0x34e09587cb129a 0xb400980071376 0x4963e2901e8247) (w 0xaa09ac0130246 0xf6c04988310122 0x16a4009800716f6 0x6c09189e11e2a))) (q (q (w 0xae01681350c9a 0x16a404883650689 0x26ec00d8d1b057a 0x2e943e280070026) (w 0xae091802b12e6 0x24400e402d926e 0x762d480070c4e 0x1410c88390769)) (q (w 0x37142a887c502b2 0x3641758e5909ae 0x1bb45e1800f132a 0x19342e880e91b3a) (w 0x25e445a88c11082 0x743268bdd12e6 0x1efc00386ed136a 0x6c01680130056))))) (q (q (q (q (w 0x1fec1ed8832803b 0x22ac48881dc8123 0x8643e38497068a 0x396426b83e30dd6) (w 0x2f0c007899505d6 0x19342d48d9d0dda 0x9cc35787930f7e 0x25cc4bc88c11082)) (q (w 0x127c3f783650122 0x19343e2874b02b2 0x743b680f30d1e 0xb44f085a91e2a) (w 0x1c009802b0f7e 0xae55b801d8036 0x14ac01587c51f41 0xf84850401d803a))) (q (q (w 0x29245398a5f0be6 0x132c0b8402b8c92 0x189c015894a805b 0x744a68b5d1192) (w 0x26ec09587cb129e 0x297a015c0070026 0x8d453987f508ae 0x25345ae802b0a26)) (q (w 0x26ec00e812b0f96 0x2c3a015c0070026 0xe3c3b186c91862 0x83c74886471de2) (w 0x2b43c5814304ca 0x1f142f981331ebe 0xd44f080070026 0x118c2d4857d003a)))) (q (q (q (w 0x6c015862703ee 0x1b9c3e28a628123 0x743b388430127 0x36600389bb0166) (w 0x3ce37387c514f1 0x5cc4b988b501b2 0x16a4313857d003a 0x246048801b0056)) (q (w 0x2444a5864d0249 0x366009801d0056 0x22741138d5f1365 0x4ec15084e710c6) (w 0x427c184837903c2 0xf841c88c2516ae 0x260c1a8809305da 0x22d45d288c91082))) (q (q (w 0x3644b9897112f2 0x1d9c4dd8555024a 0x4c00e802b0122 0xae01580f3000e) (w 0x9943394091926e 0x2b43c5814302a6 0x27842f981331ebe 0x118c2d4857d006a)) (q (w 0xf1a01ac62703ee 0x15f405980350c92 0x1a741c883e10c4e 0xac6ce86ed003a) (w 0x6c04885a9000e 0xd400780c4806b 0x1c2aa802b0f7e 0xad2015c01d0026)))))))) (q (q (q (q (q (q (q (w 0x16a42be86270f8a 0x8ac56889a7156e 0xc9c0c387931f22 0x2cc2958c2503f6) (w 0xf544a788b30612 0x29b454183910026 0x1c11f89c514ae 0x3bec00d801d0056)) (q (w 0x4e5db8ada800f 0x305a00dc2ef105d 0x1dda00ed0a701b6 0x2c4c336402b91fe) (w 0x24619c84a2806b 0x2b600a814f0be5 0x2342062c6610029 0x390420740d98ffe))) (q (q (w 0x36d406c40f38826 0x4d670280d88247 0x29220a1c62110a5 0x204c0a1407b80f6) (w 0x3644a5807b0c92 0x253c464813516ba 0x3c17387cb129a 0x50e7e08123000e)) (q (w 0x1ab20a3c6e7201d 0x71c25584790062 0x1634476804919a2 0x19840c441538a82) (w 0x2ef40bc82890d52 0x204c31087ed0fd2 0x2d7403d894a82e7 0x1ee4a7894d1192)))) (q (q (q (w 0x11e43d3875508d5 0x12466887850956 0x204c2c688ed02a6 0x1ec0b941538a82) (w 0x150400381530f96 0x50c06c8123001e 0x24ea03dc9cd026a 0x292454b8aad0a92)) (q (w 0x2adc03d89c68287 0x1fc47fd8f1480f7 0x1d2c409853b18da 0x354c01541738ef2) (w 0x29cc748800f0122 0x2d7458b82e9173e 0x54c0f44091929a 0x54e40987cb05ce))) (q (q (w 0x191c0a9809113b5 0x1e4c00386d502e6 0x1ec6da800f0e0e 0xf2c3d3415381b2) (w 0x23b417385410092 0x5ce3e58d1b0b1a 0x5de40986211c75 0x3646da80070286)) (q (w 0x204c003815302e6 0x1ec6da800f0e96 0x50e3e2807b81b2 0xba42a490e314c9) (w 0x253c4a68b5d1f16 0x196c42941538c8e 0xb520b9c8130c42 0x195c18482e90172))))) (q (q (q (q (w 0x22fc4b888b10caa 0x23bc44584d70722 0x316c2a48ec70126 0x30fc32381531982) (w 0x48c43a8e91001e 0x1ec0b98135000e 0x50c7d0814301b2 0x48e6a985c28173)) (q (w 0x54e5ae8b171496 0x204c71d81cb1d5d 0x5e63a587790e4e 0x2c5c0a9839905d1) (w 0x300438e417d96ba 0x3b1c049909f0596 0x234c4a68cc11b82 0x191c748817d001e))) (q (q (w 0x204c3c980071c0a 0x36d4007874b0e0e 0x1ec0a181730172 0x3e840a1887501b2) (w 0x24e1ba807b8286 0x5cc3e9897106d1 0x4d434e8545126e 0x14ac06c809302b2)) (q (w 0x24e03d85d1000e 0x39c4d988a310e5 0x25041bc8b6b0276 0x212c46588bb0436) (w 0x1ee415b88651726 0xe440bb8549111a 0x5643578e050d3a 0x1c14086ed02f2)))) (q (q (q (w 0x3674175800f0e0e 0x1ec4ca80931b6a 0x4264369407b81b2 0x24e4918b6111de) (w 0x2e603d83bf03e1 0x25ca09ac3bf0fd5 0x164453b414397ce 0x26543fc417394e2)) (q (w 0x5e6239898082ef 0x1bb20c3d0d5204d 0x18ac35b418997ba 0x72e03d8aaa8333) (w 0x72a0e6c8711299 0x72e03d901f0f8a 0x2d846e780c30d05 0x6e40dd867f0187))) (q (q (w 0x2c5c42086fb01e6 0x35c44a7894d12b2 0x2a5c53980d90f26 0x218c3fa82fd000e) (w 0x194c3b88595114e 0xcf46b881cd0ca2 0x7360038a9714e6 0x19fc6c280e70d15)) (q (w 0x1be437d811101e6 0x165409388a710e6 0x19443c987710fea 0x29244c7812b0ca6) (w 0x2c5c4a788b316c2 0x21044ab8877129a 0x29cc4dd8d7112b2 0x6c22c80928223)))))) (q (q (q (q (q (w 0x13c19387390f6e 0xf9c0d5818d0736 0x216c3fc8a5f07b6 0x24b45ae81870222) (w 0x253c4a68b611166 0x7344dd8a491ae2 0x4ac329865101b2 0x1c54b807b14e6)) (q (w 0x72c5578d77131e 0x30c17582d48127 0x1f1404940c39b9e 0x6ec33f80c28127) (w 0x210437d80f30372 0x253c4a68959162e 0x218c45383391852 0x194c32887710b2a))) (q (q (w 0x30e61f89df0fea 0x30c0a38b5f1851 0x1c64080d90f26 0x24c43a81cb0126) (w 0x30e3e282c88127 0x2f744b98ba50f96 0x24c003807b0672 0x2d745e841119112)) (q (w 0x30a480f4127929a 0x1c6408127030f 0x21d4088809300f6 0x5744ea40938222) (w 0x2ada088c8dd0ad2 0x4312093c7c50126 0x308418b80d10c56 0x3461df835b1eee)))) (q (q (q (w 0x24e04981271f41 0x914238412786ea 0xe2c0a480db0172 0x1a841df80d1049a) (w 0x1f1c446892d0a8a 0x5dc375897312e2 0x2e629580d9000e 0x26d40938159000a)) (q (w 0x24c29580090ba2 0x1f3c0bb40db80f6 0x36c0e5cd9d0a56 0x14ac0938005136a) (w 0x118445440db8126 0x2d4c1f180f30432 0x2f0c0ee89430376 0xa20e6c7b70dda))) (q (q (w 0x1ba422e855b0f6a 0x1a4c23086d311e6 0x34434e825104ae 0x15345e1879305fa) (w 0x39c0da80f281a3 0x864230886f1152 0x3c3458d1907c6 0x73407c80d11b3a)) (q (w 0x24b433888410d42 0x25dc4bc89251182 0x85c375897312e2 0x3643c9899502ee) (w 0x1ec3df86ed1786 0xa042a687b70a56 0x140ac80db000e 0x1ec00489b5024e))))) (q (q (q (q (w 0x346049852b0ba2 0xaa205cc0b90395 0x1a2c68c80e707be 0x1a4c43788a112fe) (w 0x78413b8461045a 0x24b442086d30d42 0x15342ab89251182 0x25cc4b889790a96)) (q (w 0x26540bb80b90dd6 0x56400280d10b26 0x1efc3768bc3024e 0x1ec00380090502) (w 0x24c29585d1136a 0x275447d815c8173 0x2374338856910fa 0x25c44bb89010d4e))) (q (q (w 0x26543fd8d3112e6 0x14ac32686ed1786 0x1efc14085fb0a92 0x2e44da800700f6) (w 0x1dc438b40d18126 0xe2c119824d0cea 0x178409984b50966 0x19c41df860313aa)) (q (w 0x23744968dcf0232 0x25c44bb869d1b3a 0x26543fd8d3109ae 0x1bb45e180d90f26) (w 0x17ec2a4852b0c9a 0x1ec3df80070502 0x26d405c80d10b1e 0x1efc14080090ba2)))) (q (q (q (w 0x2603d80070126 0x24e54d848714e1 0x29c452e864d012d 0x17ec38840979536) (w 0x44205cc54916f6 0x1f2a068c54916c2 0x24644a78687080e 0x2134525887b01a2)) (q (w 0x36e2fd864d16f6 0x6ba088c60d09c1 0x5406380ab0efe 0xa2c13083fd063a) (w 0x17b401a87a104ca 0x33dc836862d0bd2 0x34cc0af87270986 0x1d2c03d87790dea))) (q (q (w 0x418a01ac0d90012 0x2f241c5862d0c56 0x2ae3a58021077e 0x194c5ae8b170245) (w 0xce41798f47129a 0x2a2093ca631852 0x49a0d7c7b71b96 0x407c38381278dce)) (q (w 0x240558cc10c8e 0x1c06c8793006a 0x72e01a887500f6 0xe1c5d0862d0bf9) (w 0x1e2472987a11e2a 0x1c94261815f0042 0x2406c874b0ef2 0x191c3e28090839b))))))) (q (q (q (q (q (q (w 0x1c1c3c986d5039a 0x26ec3e580d90012 0x18b43d040918396 0x19240af8e530bfa) (w 0x1d2c3fc87fb0ec6 0x1f2c4a68b5d028e 0x36404881cb1376 0x49c80f41478012)) (q (w 0x359c5e28546824f 0x29e43578321215a 0x49c53b8a4314b2 0x51c3238e911982) (w 0x25345ae8b170122 0x72c4dd81790f96 0x3643c9807b000e 0x103a048c0090e0e))) (q (q (w 0x2d2093c1b9072a 0x1f1466040918122 0x1ec00380910592 0x24416487c52042) (w 0x1a2048c07b000e 0x51e0cc85f30c5a 0x12920dcc62b0145 0x72e460888d0a8e)) (q (w 0x1b4c20490a31c85 0x22fc4d9892316c2 0x151c09f8e670702 0x13c22e91010a9a) (w 0x754431887b113e 0x216a09fc6af031a 0x25cc093813f0eea 0x72c46588d71236)))) (q (q (q (w 0x17e4316806904e6 0x1944329819920da 0x2f0c3a587070c92 0xa0403d87bf0dda) (w 0x151417e8995000e 0x1a7401a81590d5e 0x14ac06c80090156 0xddc12d41278122)) (q (w 0x21f4450844d173a 0xf8c6888219045a 0x19c442084a51a7a 0x152c2a688c11192) (w 0x25cc4b8897712f2 0x1c1c09387fb1a62 0x1ec3df86ed1786 0x15144ca80070502))) (q (q (w 0x1a7401a81590d5e 0x14ac06c80090156 0xb0418e41278122 0x160c0af80c7063e) (w 0x216c03482cb0ec6 0x235c4b9862d0826 0x6640e58cf720da 0x192434086510ca6)) (q (w 0x26543768bc30e96 0xd40ac86af0a8a 0x36400480ab0d3a 0xa0409389a10a56) (w 0x24403d87bf000e 0x4bc0d880f2827f 0x11841ad80491152 0xf8c10c80e10f8e))))) (q (q (q (q (w 0x21042528d3d18ce 0x34c44b989791182 0x163c1c6813f0ff6 0x1e4c093858d1342) (w 0x1ec3df86ed1786 0x15144ca80070502 0x1a7401a81590d5e 0x14ac06c80090156)) (q (w 0x1cec14e40e18122 0x18b403482e1041a 0x49e3a58cf720da 0x25c2097c6490331) (w 0xe3c09787fb0f7a 0x49c31584c30fde 0x1a74070832b066a 0x243a580350156))) (q (q (w 0x2444ca852b01b2 0x3c540b48146806b 0x201a055c74b0042 0x216c1568275054e) (w 0x235c4b98379081a 0x1f541c881cb1196 0x56435780ab0d3a 0x1944329812f0f8a)) (q (w 0x3643c98649126e 0x1efc3768bc30012 0x1c140852b00f6 0x3674175800f132a) (w 0x2e82070c091006a 0x8405583931eca 0x6e400480d90e96 0x2ae06c80090e96)))) (q (q (q (w 0x371463f8dcf1695 0x210441085b519e2 0x25e412688b51192 0x1fec2ec897312e2) (w 0x384055869d0722 0xd46ce800f05d6 0x243a58707132a 0xa0429586ed01b2)) (q (w 0x2aaa01ac091000e 0xd403d864d024a 0x240c0644091816a 0x1b9c00940ab8592) (w 0x4c81489028027 0x1ec00380ab0f8a 0x39b46d840138122 0x4744be819d0f3a))) (q (q (w 0x82431f80c709da 0x250c57d831902fe 0x1c009832b066a 0x2f241df803500f6) (w 0x364004874b026a 0x5d4394863e8027 0x3ddc72a838b0d7a 0x27d451180b31b9a)) (q (w 0x6442a4847f0672 0x4c5418aa715a2 0xefc5e485f90122 0x243a5807b000e) (w 0x2dea009c03501b2 0x274c52c8a610286 0x1c009864714da 0x34fa009c03500f6)))))) (q (q (q (q (q (w 0x14642b480d1013e 0x230448089710a92 0x11dc31a409192e6 0x2ae2c682c90b16) (w 0x244059832b0631 0x6140d480ab0ad2 0x420c6708ba10802 0xe3409981dd172a)) (q (w 0x19c415f85e309b6 0x25c44bb890111ba 0x152424383bf12e6 0x265434e864d0bf6) (w 0x1bb43df852b0502 0x1ec00382fd0026 0x54a009c0350012 0x253c4a688ef0d5e))) (q (q (w 0x1f140c3409187ca 0x2aac2a482eb0122 0x193453b8a9b149a 0x2ae00787070f26) (w 0x1b9c2fd87bb0939 0x2d7404980af0a92 0x3302049c7cb129a 0x2f744b98ba5030e)) (q (w 0x24c16481730f8a 0x3c38387930156 0x1bbc2f040ab816a 0x135c057c8dd1046) (w 0x19342fd854912e2 0x14ac1408d9d090e 0x2ae05586ed0f7e 0x152453b82f30121)))) (q (q (q (w 0x1f2c04980970c9a 0x5f44a6409186e2 0x1f141798cc1030e 0x1e4c04882c902e6) (w 0x34c2048c3710e0e 0x29dc32680b90d82 0xdc404b85490672 0xce40b940978122)) (q (w 0x3dcc05a8091012e 0x34c405789708123 0x19342fd8e730a92 0x1bb43df852b0502) (w 0x1c05580130122 0x364004874b00f6 0x142c2674007806a 0x1fdc06d84070056))) (q (q (w 0x15245258b7b0566 0x572004c5fb0c9a 0x23ec34284410a4e 0x15a42b385e113aa) (w 0x240446e86710222 0x244b9897112ee 0x262fd864d0a92 0x140425c8b150a5d)) (q (w 0x123c46e85e10882 0x201405c897109ba 0x17ec00483e11ce6 0xbfa004c5490c9a) (w 0x17841598af10882 0x127433881110ace 0x1eec5b088dd16ba 0x15244a7894d12ae))))) (q (q (q (q (w 0xd62fd80138c9a 0x7ba003cefb000d 0x4d45de8f8302ea 0x35d203dc769077e) (w 0x97442f409189de 0x152454b40978432 0x17cc2278bba8157 0x20f405640af8bde)) (q (w 0x2e62fc85f2815b 0x3462a485fb11b5 0x2f2a056c5eb0159 0x16e425540d983ea) (w 0x3860838e6681b7 0x20543bc874b1c29 0x126421c4107800e 0x2ef42158bfe823b))) (q (q (w 0x432093c5df0eae 0x80c23a802301c6 0x1834308856b1bc2 0x2f8c41f88771176) (w 0x2fc175888f0f72 0x774175841a821b 0x367414089b50f7e 0x1ebc6158bf8825f)) (q (w 0x36c425680068267 0x1f143ff800700aa 0x1f146d88516826b 0x20545df81e6827f) (w 0x4ba0a1c00705ca 0x1ffc09f8143026a 0x2b1c0868a18825f 0x8ac0078ec70dce)))) (q (q (q (w 0x1f1409a8549187e 0x26843e2812f1902 0x4fc0a1848d026a 0xb1c809412f8ffe) (w 0x38545ef87f101ee 0xb9440a8bbf16ce 0x433c02740f7800e 0x377414186cf0816)) (q (w 0x2d844598e5f0616 0x1fb20a3c2eb017e 0x2efc5b3812f0856 0x1d5c00382e5102a) (w 0x4d409f814301ee 0x3de3ff87c30f8a 0x20541e687370a2d 0x1f1407b80070ffe))) (q (q (w 0xf3439b87c51b62 0x1c3ff881501ee 0x3de00387ff170e 0x2de2097cb87000d) (w 0x1c40a83c9012a 0x24dc04ac7ff01ee 0x49a09ac4cd01ef 0x3da093c007102a)) (q (w 0x2d9c08b413f8dce 0xb9440a8bbf0e6e 0x41c5564117800e 0x41e09f8095026a) (w 0x67c5de81170109 0x2de421a842118ee 0xb9440a83c906aa 0x49c09a4085800e))))))))) (q (q (q (q (q (q (q (q (w 0x35dc4a38a48822f 0x45c5c380ab0f96 0x1c0958085001e 0x3dc3f98135012a) (w 0x3c4407b4085820e 0x2140038055012a 0x25436f4055826a 0x216257805580aa)) (q (w 0x346a04ac055200d 0x1540de40ab8f82 0x41e02a8d1a81ef 0x46404e84b50241) (w 0x10f44ea85e10f76 0x253c46e85fb0a92 0x2d743fb876f0566 0x302432687cb129a))) (q (q (w 0x276007817900aa 0x1e4c04e8035153d 0xd600787cb099a 0xd204ec7c5020d) (w 0x1c04a83b9189e 0x3dc04e812b099a 0x15405580550abe 0x1c5c384cd024e)) (q (w 0x1bac2374035899a 0xd601a80550f8e 0x1ea04ac2cd095d 0x1ee00387fd102a) (w 0x2764d083fb0b35 0x289c32686b10b41 0x28cc51f8a37145a 0x1ff409380550df6)))) (q (q (q (w 0x1c01a84cd00f6 0x7aa055c0550156 0x4e40f181f9042a 0x17842f184b50276) (w 0x243430188450066 0x223444187710ede 0x19342a2869d0686 0x49c03d85fb0a92)) (q (w 0x1543e38bc3006a 0x12bc05582810f7e 0x26d42e880550a56 0x1c04a8efb0156) (w 0x1332019c0ab00aa 0xca01ac007170e 0x1542578007170e 0x31b431b8d968067))) (q (q (w 0x205c21985410f62 0x1ee2e3800703a2 0x126400a81c9086d 0x166405f8d7e812b) (w 0x2ac03d8a068157 0xbac2a486f91456 0x28dc5128a2d0d62 0xcc02a800f0df6)) (q (w 0x10cc0ee407b824e 0x22c437e8c5d071a 0x169410082ed215a 0x1f1c00380330252) (w 0x3de2e8854900aa 0xd1c0ee84330bb5 0xcc003812901ee 0xa046ce80550f8e))))) (q (q (q (q (w 0x1ec4da81270ba2 0x1540f48d1a80f7 0x205c03d8007059a 0x1e04280070066) (w 0x4bc37b4035806a 0x15400380350f8e 0x1e04280331b6a 0x1b1c17782f10051)) (q (w 0x1c55a40338156 0x15ac2b28032806b 0x2d8405f8ddd0816 0x284c3e5894f1166) (w 0x2e0c0b18617009e 0x1f2c1d683af129e 0x2b14007896102f2 0x292454b88ed006a))) (q (q (w 0x357414480c48067 0xb7403483dd039e 0x15046428ffb0baa 0x3c4402ac81f0ef2) (w 0x1f2c4a78b611b8e 0x2fc19788ed001e 0x292401980351426 0xce54b89db000e)) (q (w 0x24da03dc3b70239 0x1c2c340338066 0x2ae37c8a0e810b 0x36f46ee854b0b75) (w 0x2e0c4598dcf11de 0x1f1401940f785d6 0x41e00389068067 0x58c2fc84331451)))) (q (q (q (w 0x25844a783a71706 0x29ca08bcac50f96 0x11f400c8961074e 0x2b14019811719a2) (w 0x29cc1b0880e822f 0x2b144b0838f074e 0x1f7401981170a52 0x1dac4a74117806a)) (q (w 0x4863e58179023b 0x45e00787c5022d 0x5141f2870d0ec1 0x23045ae82eb14d6) (w 0x29cc585896512be 0x28bc02486f10032 0x2adc6bb87350df6 0x19ec1738aaf156a))) (q (q (w 0x45c3e280070b1a 0x11aa00cc0330fba 0x12ac23c8c111906 0x1504083804919a2) (w 0x643bc80330b8e 0x29ca083c0070b0e 0x2d605a81178ef6 0x1f2c0908ba500aa)) (q (w 0xcc07c800f02f2 0x48608387dd0032 0x1e8c70a838f20ad 0x2e9408b881f0a52) (w 0xcc0bc8ab70f96 0x1f7400780190ef2 0xce3e28121020e 0x15842ac8f1b0b95)))))) (q (q (q (q (q (w 0xcbc17583a70ef6 0x1bec5178d3914e6 0xb9c55a8ab7131e 0x1f7400780190ef2) (w 0x333c3e280070066 0xec36940198f82 0xce44589211162 0x663e28019126d)) (q (w 0x1d8c21481c100dd 0xb9469c872f181e 0x3b1a01dc81f185e 0x1c7de406f8032) (w 0x1ab434d8bf2820f 0x45e2d785411e7a 0xec61f80f715a5 0x29e44a783ad075e))) (q (q (w 0xbac2b1883b1ac6 0x286456d8999017e 0x3c0838d1b0dce 0x28e201dc06f0032) (w 0x41846688053085e 0x271a07bc9bb0692 0x10cc53c41218032 0x12ac23b80310ef6)) (q (w 0x150451a804919a2 0x156418041278b8e 0x399419686cd0d86 0xc43e5843314f2) (w 0x11dc45a8ba508a6 0x2b6c4cc81270956 0x1b9c37d804919a2 0x3dc09081071a36)))) (q (q (q (w 0x642a0803b0b8e 0xee00c8db100de 0x1a942f9881f20b5 0x196c2d785411e7a) (w 0x524607802080df 0x320477d803a8043 0x304399403b8032 0x3672060c3af0c32)) (q (w 0x3cf207bc03b05d6 0x1c34747865b0bf2 0x48640f8c2f0e5e 0x4844c9827b0fb1) (w 0x221c445895f1162 0x48600382811b3a 0x37740cb85090555 0x24c44f18b3f0d42))) (q (q (w 0x25944b385d1116a 0x1f5c5f0874f1cc2 0x7742fc83dd017e 0x418479e872f0ec6) (w 0x221c40f8c2f1a72 0x1d82093c0070cb6 0x23045ae83f307c6 0x30644b2895f132a)) (q (w 0x14ac443867b0aba 0x158c00386ed0a92 0x4842a481270dda 0x36744438bc3126e) (w 0x1f1c29586af0502 0x48600381590dd6 0x49e17283610e1d 0x3dc01d80190241))))) (q (q (q (q (w 0x1b4c2ad87de8243 0x22d4493888b12ca 0x80c18388b71162 0x3dc0908749075a) (w 0x1abc1408d9d110e 0x1c00c803b02b2 0x56449c8efb001e 0x30ba00cc03b0032)) (q (w 0x2c04369403b824e 0x292207bc007110e 0x4a617581218ece 0x11635980450121) (w 0x52a048c7c50069 0x4d6397812f8ef2 0x297c2a487d702c6 0x1c5c188ef1ffa))) (q (q (w 0x1ecc35a80448273 0x1143e28138808b 0x4a4048800317ae 0x253c5b08b831166) (w 0x30c00c81210f96 0x3f4c2b340458032 0xbbc17880290dce 0x38bc5eb8b610f6e)) (q (w 0x1c3e5894f1706 0x2fc3c7868c8253 0x1eec2828d470646 0x3f4c56d88cf212a) (w 0x4a47ee86e7158e 0x19c40838bd71c5e 0x2d845c188b316ba 0x1f2c4a7894d12ae)))) (q (q (q (w 0x1e4c77d8007080a 0x48424680452042 0x2e9405a40458032 0x2443e587c5131e) (w 0x29e205ac0450242 0x41c3738ac70022 0x253c5c18121016a 0x3bec00c80450f96)) (q (w 0xb242c881248023 0x3c66780190022 0x11600385870023 0x58c3eb80130269) (w 0x183c7798a9514b6 0x11400187050df2 0x253c5c18ec30f26 0x64008859b0f96))) (q (q (w 0x183c60c8a6e808b 0x2e0c04287050df2 0x36c205ac7cb129e 0x166c76180b5008a) (w 0x4470e80190022 0x4442c4045801e 0x2d8c6ee4011808a 0xc841f881e30812)) (q (w 0x25c46c085050a8e 0xeb40a388bf1232 0x434399854d0a96 0x1efc3078bc3017e) (w 0xbac060852b0d5e 0x12a2022c007110e 0x43e40fa8eff1102 0xfc7378241043e))))))) (q (q (q (q (q (q (w 0x774024805306c2 0x1bac3e382e5008a 0x221c3df860f1b3a 0x1c1ba8159091a) (w 0x22d418540459df6 0x58c01989650ab2 0x9040fa872701d2 0x49c02483611cde)) (q (w 0x1bac3e382e5058a 0x183c3e281590d5e 0xb2417588870f7e 0x6414080451342) (w 0xce00380111b3a 0x10c022c01106e9 0xce0088033071a 0x14ac022800502ed))) (q (q (w 0x30644af8b5d006e 0x221c6ce82810c1e 0x4437680190f7e 0x3c0198efb000e) (w 0x3bc3e28f0d0023 0x25ec1ba80198022 0x52008c0110032 0x1e143788c8505ba)) (q (w 0x16e42198faf0096 0xfac1f981228033 0x14e40e7807a8067 0x2341988d388087) (w 0x1ee3909032808b 0x81c25584670e11 0x2d62dc85410092 0x3ba205fc54101b5)))) (q (q (q (w 0x207c00c85411b2e 0x36e37d83ee8183 0x292c396859513e5 0xa940db85a2821b) (w 0x4864538905009e 0x300c05980a10da5 0x9cc10183a31dd2 0x2b143bc8ece8143)) (q (w 0x303c54640b38e5e 0x1d8c2ca81cf1d9e 0x195424c87f70872 0x51453581d509fe) (w 0x26241618057009e 0x17e4304838f008a 0x207c05987d70fb2 0x41ec5bb801105ca))) (q (q (w 0x253458b8b5d0df2 0x4964a78b8317ae 0x32342ff872f0e61 0x25345ae894f1706) (w 0x2aac093c9570ce2 0x8d409585130fea 0x1f14172894d16ba 0x1f7406d907b024a)) (q (w 0x1dec45c41258122 0x2c2c53941298daa 0x4e63bd8a6e826b 0x4a4012832d1309) (w 0x143c39241299166 0x2e9409281288277 0x49604887dd129e 0xe3c02287a31355))))) (q (q (q (q (w 0x207c3eb87d90bf2 0x1fe40e489d68253 0x1143b1878513a2 0x207c1728d39185e) (w 0x4a44af8b5d150e 0x41f400880b30f8a 0x36c3cc87cb0df2 0x2ce09287cb0122)) (q (w 0x292c1f281450b85 0x4a636a8b5d162e 0x174178810903f9 0x10540138307061e) (w 0x257c46988b116ee 0x1b3440182cb0252 0x2b1439a87490e8e 0xe9c00885550e5e))) (q (q (w 0x49405987cb14e6 0x36ca09fc0910fba 0x39846ee82d10556 0x1c6408487710ede) (w 0x16425881bf167e 0x22144538121054a 0x259c49886b1021a 0x22d4013896b1082)) (q (w 0x2d7452583a712ca 0x4a4013cb0b12be 0x257c49288b50142 0xe9c09f8b0b12ca) (w 0x442aa854114e6 0x24406d822b0fba 0x4943e5858d0df2 0x1be4543867b0166)))) (q (q (q (w 0x249445a80a080b3 0x162013c02712ca 0x1f2c3cc907b0f8a 0x2b1202ccfdf024a) (w 0x3c42050c72f025e 0x443e2861d008a 0x2ce0fd82aa808b 0x1163e280451561)) (q (w 0x2aaa090c0a114bd 0x52403d4125808a 0x4bc3a68c0f0c8a 0x2e7c1ed8a5f155e) (w 0x32b40a2818d105a 0x49484a804f00ae 0x1f5c3ec85f9075e 0x2d7458b8bd70242))) (q (q (w 0x253c4a68b830006 0x11409587cb02f2 0x1ee77f8ce0808b 0x24483d87c50089) (w 0x11606d80590fba 0x1e2472980c50bf9 0x4863bc86f502be 0x179c3d582bb1d59)) (q (w 0x4963bc87270a82 0x1874352905b0be5 0x1cbc7958ac48253 0x198432e81a3002a) (w 0x150432381290c92 0x56a097c0b50b72 0x3cec5cf87710212 0x2a34730869510b6)))))) (q (q (q (q (q (w 0x1be452d8a6f1fee 0x257c4b58b5d1082 0x4fe56287d912c2 0x18742f788ad16d1) (w 0x68c3cb80148287 0x50c32486610cba 0x4fc3bc86471d22 0x443ee8f87025e)) (q (w 0x1254348412f8cf6 0x30ac603836d0492 0x197400a822305b6 0x2d42dc85410252) (w 0x4430e82d70f0a 0x2e9437c8138816b 0xb5209cc7cb02f2 0x2f743fc8b9f032a))) (q (q (w 0x26c4608b5d07ca 0x27e46c4896512be 0x3e453983a71616 0x4e43e289ab05d6) (w 0x2fac06f409b958a 0x1914264873f002a 0x26c09087c5181e 0x4bc16b8785016a)) (q (w 0x26e00887dd0c3a 0x253c5c18ac50269 0x2c205ac12b0f96 0x18a42f980cd007a) (w 0x27943d081411ca6 0x4142016c02d0ef2 0x18a43228149071e 0xb43978c0f12c2)))) (q (q (q (w 0x253c0018a5f016a 0xb63e2812b0f96 0x4e201ec13b0f4d 0x137c01687c50256) (w 0x1f7400880910136 0x1c06d804500b2 0x1f043798fdf20f6 0x1e140e483d6805b)) (q (w 0x3ba414d82950f5e 0x16e42a080190182 0x1160168d1a8033 0x13c41c889d20e5) (w 0x45c71a8c2e80b3 0xb47de409b903e 0x355405740b1800e 0x169c30e865b132e))) (q (q (w 0xbc43048058815f 0x23bc5eb816316ee 0x2e0c4968003179a 0xb45564059958a) (w 0x162060c6e7016b 0x1e4459f829f0bae 0x17e4642806d0ec6 0x2e0c49681631b62)) (q (w 0xae202ccc3f103e 0xbac6a98b3f1952 0x25944b388b51262 0x306c2fc8273183a) (w 0x1fdc32486571aaa 0x321401d87631432 0x16445f89711b62 0x114172881f0162))))) (q (q (q (q (w 0x266400880c10b4e 0xb45698adb149e 0x196c6aa8db080b3 0xb400880590c3a) (w 0x16637380c1103e 0x14746808e4b0915 0x30bc01d84a10af6 0x442dc85411a72)) (q (w 0x26c6d8403b800e 0x1140168011016a 0x399202cc6e700b2 0x2e0c58588b30d9a) (w 0x1b60168a4f14f2 0x2b1456980271615 0x16341d3867b0aaa 0x403c1758122804f))) (q (q (w 0x8ac00880270e0e 0x1f2c45f8793008a 0x293c1d3897118b2 0x253c37c8a7911aa) (w 0x1640588adb00da 0x6c479d4027805a 0x2ab432d86a5201e 0x16342a080270c3a)) (q (w 0x23544a787cb1b62 0x293c56d8a7900da 0x164058802d0022 0x405401680ef0dce) (w 0x154c1854027805a 0x23bc35f86c30fae 0x16a45c188b305d6 0x87c33b40459b62)))) (q (q (q (w 0x14c6258049007e 0x253c15e805386c2 0x36c417285a9008a 0x9c5278aad1a36) (w 0x49a022c011005a 0x125c0008d9b0b3e 0xe3c5f740018c9a 0x167c5d780fb070e)) (q (w 0x8419280a501ce 0x170c6b08ad307b6 0x21bc3db8793105a 0x2c5c531899900ae) (w 0x1664ab8671129a 0x1cd438c8445096d 0x1ec01f406d8f66 0xf6c15e900d1cde))) (q (q (w 0x1c4c01085c300b2 0x87412c806d15a6 0x15c49a8897125a 0x1bec02788e5113a) (w 0x2c0018a631b62 0x17468d82e50002 0x32d408a80451166 0x2f5c4cc8ac7212a)) (q (w 0x9c3c98a4f1706 0x60088555005a 0xfc6a98b190579 0xb943db8001053e) (w 0x9c0228db11a36 0x42d406c4001805a 0x2e9415e8d9b1cde 0x36c4172800112e6)))))))) (q (q (w 0x2f5c02e88671a36 0x2e0c4599095196a 0x9c5278999158e 0x1140088555005a) (w 0x39bc0f687428003 0x39b462580ed0226 0x346c1b08db105ca 0x2ab4000894f057a)) (q (w 0x9c016801115b6 0x13242fb40018162 0x338424c85eb0017 0x28a01fc021070e) (w 0x2022c6250e9a 0x1f4460c40018dce 0x1c56c83a71706 0xb3)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9372031463069601177656),(1,229256563482677),(2,1053968765165699183),(3,253),(4,21103948881978190247692430199849754681),(5,1058467972115546202),(6,1067465274222354605),(7,1474617),(8,1736884),(9,7646782891200492332270928926539861),(10,13825851550),(11,905329640121639065),(12,633898146418155671237577679016),(13,1787965339506991108),(14,586854308603983972906508157077),(15,8191345279406614052954),(16,1085496715363180634),(17,2804229382568962916361),(19,123707138711608),(20,3136257265096450080786),(21,33854018603831621241389086),(22,127005673594936),(23,122060555370571),(24,121510263562434),(25,7748648029806822358592914238930994),(26,1753212),(27,76171219024834237972807745),(28,1468216364308684866),(29,328071086296172735924354367151752649015465),(30,77380144857966264643748040),(31,72846451569876086640042074),(32,532378297377640527027114287255),(33,633898146196722673762969190557),(34,8892389106552183152730),(35,13423018121),(37,11275534473),(38,7646782895129538139507718124453892),(39,1747438439814627332),(40,122417759324477208761040900),(41,40047658862084515148731565673358368921),(42,72846451641951273736478810),(43,1769956437951479812),(44,1032511510684652976802156257333),(45,1842014031989407748),(46,1783467236833591300),(47,9371999935123900637343),(48,7859177769894965215396),(49,68010194893611054587773018),(50,633898146196754209956685152408),(52,13691617436),(53,72846082639509208333557920),(55,72846082657524706085896282),(56,1013427027637010588),(60,222656339492894),(62,229256563884124),(63,1062978718099087530),(64,1823999633479925764),(65,14463967798669093486622),(66,13422788729),(68,7527140876318724554900),(69,123709353992393),(70,72846082657523606574604448),(71,3568541200344887694725964917444954995088883733),(72,1892476),(73,304928229197586280779053398581945500893240),(74,633893309792395880102490472622),(75,567640503917158808429166993360460852789283),(76,14315236411082597957636),(77,596758131629458876166053568681),(78,8265096214257901445209),(79,1396149973103583251),(80,72846303896841002398097498),(81,72846488553451071154380890),(83,815247751231381667),(84,218257487716356),(85,109961364316184),(86,8670960624771561537626),(87,633898146381262184190475509850),(89,193137688850239280816465420318),(92,122056126210138),(94,56494644220227626378174084296067923972),(95,8892344070555641086088),(97,127008627130457),(98,1013432525530710106),(99,873797844385079445),(100,1720492718285643870),(101,7527145386516227129506),(103,959373385405841557),(104,124828527693225132896772181),(105,67707741969643737036054584),(109,15503523961),(110,2576175524320915706143609314246660),(112,93696436758861754216423445),(114,118488824206716456571224110),(116,15704457325),(117,1071983718196125859),(119,1966310),(120,86871620378773),(121,6491123774564741352063424522420256),(122,122609909039255),(123,4427705020330682056740),(127,462835528463515038355910204440691402391577),(131,15436054649),(134,14353287334229856444481),(135,84628054252200188509888520),(136,871612549930666694057675866189),(138,1805985234970443780),(140,229255355711523),(141,6973684508163130433672),(142,113945870594573177410748420),(143,67707852614109071773253781),(146,596758434229920725488645963944),(148,557140121031362556549053743194),(149,123159664599129),(152,66498890031610685111419036),(153,5192893617573372749987875980124318),(164,102814874558554),(166,873787398823305306),(167,102815008776282),(168,873801142919979098),(169,68623971425746554798493504379548008498),(170,878288799226093659),(171,224855362748446),(172,15436021862),(175,1071986469458436186),(176,869297544567791780),(177,208922913775708),(178,2576175524320915706143609314377732),(180,1058449279075852442),(182,1072083882451229714027357880345),(184,1040448625468580035),(189,67707705116723724418359449),(192,17047535830),(193,66498779238544706291056793),(196,1720480619295604830),(197,210015244001311),(198,213860246470686),(199,60452969494814794907189369),(200,9371954912317672464473),(201,7140240110045289796713630539513888),(208,1013428127551529110),(209,4686036004055584063548),(210,1085496716370075818),(213,217708537167902),(215,119998431797101618019065860),(226,572025879535247413),(234,215509513912350),(235,1085494517078212766),(236,4543804502870746586786549281783956),(238,10201530392),(241,36270652577777240387076114),(251,990910129817329860),(255,1085496718316322982),(258,10773132750418941878306),(275,1751936541212688388),(276,126455515504802),(279,240183944479044117070688296964),(280,12544200351321898524740),(284,8117540287063193387170),(286,918837140468916378),(295,683372221236001323004608028690),(297,12544276913065118285844),(298,596755109204229364154937811097),(303,1013427026294808729),(308,8523323606392395554974),(318,11806208975238511042597),(319,869297544567791779),(320,14228062292),(323,977398781112287384),(337,314474552489432264189546004505),(338,6491123774564741343056225133461536),(340,1342104577746755623),(343,130306356609221),(345,210015244501039),(362,6287821823397080316824153332318226),(363,1013430874988077146),(364,69823067010599097669501064),(367,959378883769442473),(371,963886881912594521),(372,1720480623255085166),(385,32946032764349315794870293),(386,1008925627905540248),(393,15436415096),(394,8117540287062388154533),(397,69787045954242076830466700853819899908),(401,277323052425806766473933455364),(408,8892407130847639511201),(409,4564074539119003485915158653640793),(413,1013423178809458849),(414,14362869817),(416,1884273),(417,56219736625567413851373650),(421,237712598388891330329757057028),(423,1008928926440472734),(427,959372836119945369),(430,8117540287063193460898),(433,314460346836157933512206548996),(435,8117526771866264838297),(439,105565532782744),(442,1892472),(454,13422755912),(464,113945944534685603877838852),(466,968391031833305283),(472,188186231035255650212670308356),(474,38387453542908282603651134),(482,112163139592373),(490,1693493112901451832),(492,7220805243570483685901536854605860),(494,123709890592858),(497,11437445232199427571759),(502,14093884488297558581339),(505,14094708658021329158175),(509,905329640121507961),(517,1751946989861617668),(520,70729982713722604927254677),(523,1724947384007925813),(524,72846562344939211621671081),(527,139651869827258),(529,71334740884036637108551881),(530,114856217959603480078295148),(532,132507192090782),(534,8523328119890110873736),(535,122608902725799),(538,77380144655278989490167977),(541,596755109167304350809791520921),(543,554661819817217726126477525048),(547,9371810783939551150250),(555,1720444882952659003),(557,31133234452349765762490418),(559,3320792278522405650501),(573,1720444883153985567),(576,8744797139563191902377),(579,1720444883154198593),(587,1787979085415464964),(588,113262651236539),(593,115463853718395369468395551),(605,6815642328223758437716130326216744),(607,112713566543962),(609,129206375243866),(610,1013430876330549338),(612,129206509461594),(613,129206240960602),(617,1053955576127045723),(623,1157564759124213952),(625,869297544567824553),(628,9371981919621382651986),(634,1040424983753687203),(635,7933059323981001466009),(641,14094456513075769819230),(642,115465402853035462873514063),(650,102266125508775),(660,13423149177),(661,17046683768),(664,9298113881829974696000),(669,1085498367852109997),(673,71939794188725254859743413),(674,12483231795),(687,17047027838),(696,633898146602650122576448626857),(706,8301994212053134778540),(708,11437945198278921879590),(714,1751970081485447198),(715,116561655562329),(717,1008922878186299481),(725,225328059175747842285173432324),(726,990910129817165977),(731,999920074226901082),(735,557138306830746684840423358600),(737,945824577541351404649922805790),(738,123160269340847),(740,120959836307546),(741,37782326334113491792052260),(742,5192893617573557325512256091717806),(744,15704457322),(745,9371950409822925733979),(746,1153054011731828909),(755,9445818464107209957577),(759,122060556288090),(761,122060555894874),(763,122059347935322),(768,927847638728401050),(781,63140905975317497502769083460207607812),(782,123709890928730),(783,123709890863194),(785,123709890469978),(786,121510330736730),(788,121510330343514),(800,1144052856703123519),(801,3542202753600092225566),(803,139650863153215),(813,123710025162842),(814,123710025097306),(816,123710024704090),(818,563010433741979690),(820,122609976598618),(821,37782510954689810357551133),(824,3514721),(830,314473343563617153160065802296),(833,31060366573502569854212510969555304217457899798548),(843,8892402629996791455920),(844,4686036005155095937084),(846,12483231802),(848,13355938164705535516714),(849,940872817863784683876055998468),(851,1042465502581863161407658934276),(860,1878057675569782834),(866,126035128795223068785655858),(872,1058469622255837274),(876,13208440772759499882534),(879,1753214),(882,16107888760),(886,12885884992),(888,8892371093803075444872),(890,1062978720179544154),(896,4612127421224354021426),(897,4686035980413332406276),(898,123158725075040),(901,1966200),(902,4612172461069321281586),(909,14429388902),(911,1062978718434410586),(921,37782326334113491792052244),(927,117661368910023),(928,869299194237984938),(940,14020669548871533035612),(949,126035128790719469157810180),(960,38386973855495975353147424),(962,132507192058014),(963,1042465502766326077650983075844),(972,127008626384985),(976,72846562344939210748952666),(977,77380144799395826833367193),(982,53174312725014208473401163096372215840),(989,13909417042062166655007),(991,15033368672),(995,11275272232),(996,1396146674367586326),(998,4686036005156035502171),(1008,1711436584052072493),(1024,64382458077957500022628501),(1025,8892393622248183431344),(1031,72846082535912671599206553),(1032,8265100722255575720089),(1036,8892344070555104092313),(1037,8117540287063461896354),(1038,14499703851815465615364),(1042,7121285485099551572116),(1043,123158725328985),(1052,264946674236677399775751061508),(1056,3547457),(1059,227054654545955),(1060,109964048670777),(1063,8781713157804315213980),(1066,130869835760325128897200163),(1067,130306625151181),(1068,116561655308372),(1069,1720444884026400827),(1070,127243058301481241373081635),(1072,5),(1077,96717644530288698228908057),(1082,126456723087424),(1083,3514649),(1091,16912449656),(1094,231453774987314),(1096,210021687222334),(1098,3252517),(1101,1711436584052072507),(1102,3186987),(1103,3219755),(1114,3449141),(1118,99517682000020),(1120,3449143),(1121,9372081019710080008285),(1124,3416379),(1127,4612231013362437890104),(1132,314469112544483328403635109920),(1133,1022595298862900288690424864850),(1134,3416411),(1141,1085497817156591772),(1143,229254751731762),(1152,3449173),(1159,1153054010590732464),(1161,118761551593629),(1166,8302034753247350751265),(1170,3449189),(1172,3449191),(1173,210022760964158),(1174,3416427),(1176,3481963),(1179,1753208),(1180,13422755943),(1182,1711436584052023325),(1183,1638503),(1185,12886147129),(1186,1711436584387567645),(1188,210015244501051),(1189,1720480623255085150),(1197,1035950524204638402),(1198,106389051217826614904102937),(1200,4612231013361833705528),(1201,1035951069799063641),(1206,126454038732824),(1210,117582129842005486636482625),(1219,767606846989047481374020403218),(1225,864790092891226173),(1226,139650862612543),(1232,123159530635353),(1234,114856586948539145317204093),(1236,127007821332569),(1237,117661167190105),(1238,1966280),(1239,5192893613644031880424195819307160),(1240,76776087569335493298339932),(1247,959372835851509917),(1248,1693479913930039384),(1251,15436791929),(1253,126456320434234),(1254,1753256),(1258,12765570287955625025562),(1261,1892478),(1262,72846082657525256110481568),(1265,4686036005155968368732),(1268,15385025961370646364187),(1270,11275272295),(1274,36573400640615597048528916),(1279,77380144799410672119767247),(1282,1711489362824798267),(1308,8892344059559786389657),(1378,15704498285),(1386,1720514709994324030),(1392,9298212981914779746415),(1413,1711436585125814325),(1415,210015244632123),(1416,869299194237984922),(1419,3383607),(1427,72844901903755708244213923),(1438,4612181473215237333045),(1439,1630371791967707210),(1440,1085496718316355754),(1443,1071985917353828522),(1447,8892393620048757399710),(1449,4685968424769855832102),(1452,990910129817362633),(1454,3383679),(1456,3416405),(1462,72844901930781155104465056),(1463,8892199939422498898056),(1467,1711436583984865309),(1468,77380144655277889508679840),(1470,1148524020402397338),(1473,3416445),(1474,3121529),(1485,38387859321729511548502072),(1487,210015244378174),(1488,1144036913785069742),(1489,309521583406484639259858272312),(1490,3449209),(1498,113262516822174),(1504,37782326356634788933599264),(1505,983045),(1506,1720444883556900943),(1511,7822248249101095469207),(1512,14094366441083625267294),(1513,869297544769216676),(1514,77380144655278989020307616),(1515,208915598319661),(1518,210015244501057),(1520,4686036005156035461182),(1530,1153054009651191984),(1531,633893310309008307953239031960),(1543,132507057873052),(1544,14228742341),(1549,77380144799411771429953708),(1553,104466155413658),(1558,8892159402078050238600),(1559,8892393616748611903657),(1561,208915598762044),(1572,1085497266528452719),(1593,38387859321729511347200025),(1600,126458065264724),(1602,8892402623947866644656),(1604,123156108107928),(1605,1720444883825385566),(1606,1711436585126076507),(1607,96718677547956825963823152),(1622,210015244525599),(1626,1711436584387518493),(1630,7158151941202839290006),(1633,15503884372),(1634,1085497268340842666),(1638,209465085984824),(1639,1736788),(1640,8892344063958369771673),(1642,1153054010724966576),(1646,1067474619869798548),(1647,8892344070555641102472),(1648,103366643802266),(1650,1396149973305196582),(1657,102265856663610),(1664,138554371817629),(1666,959370087072440473),(1673,1013430876867567764),(1677,15436415097),(1691,210021687222331),(1692,8892402623947866644649),(1694,1396185707433099286),(1704,1085497268340482223),(1705,14094708658021329158191),(1706,77380144799411771899814089),(1708,779215655409049736),(1715,1720444883153936415),(1720,1693419986855043128),(1742,12080578612),(1743,1693459023209111640),(1752,15436677241),(1759,1711436585058607149),(1763,12544348970109601751060),(1764,1711436583985127484),(1767,229254751756307),(1770,1720444883825385534),(1771,93091900048575592447320089),(1783,6863004042621630111892),(1787,130305551278274),(1799,112162871140533),(1801,1062978718233223331),(1802,9445818464107209695401),(1805,990910679572979865),(1809,933445177037821636662268747858),(1813,1711436585125814331),(1814,1720444883556614191),(1816,1711436583582310429),(1823,4686036004055785627713),(1827,1711436585126076501),(1832,959370086870974617),(1833,1071986469458370723),(1834,11476992165),(1841,106390158162085375443140688),(1843,1396185707433099302),(1845,131405465313438),(1858,11806479210458210852889),(1868,4686035996358868475963),(1875,8523224523902394065032),(1876,4686036005156035239995),(1880,4686036004055584309313),(1882,1396185707432951830),(1899,1711436585126027349),(1900,72846525401904322818277536),(1908,123709890928812),(1914,314474552895283151809292992537),(1917,255),(1918,9445602263834016809135),(1922,1085494517682479270),(1926,16107880569),(1928,14362935417),(1937,1693479916614393944),(1938,1067459227311104173),(1940,8892402629995650212009),(1941,8892393622246639657129),(1943,1013427025690697876),(1944,1878069771338784859),(1947,109964048670784),(1950,77380144799411771899830473),(1954,14362820659),(1957,8892159405376853581960),(1969,72846562344933714600403120),(1984,918837140468826260),(2000,139653412798585),(2002,1013428677709832349),(2016,139651399532665),(2023,14020489371901022273595),(2025,9298194964216057405525),(2027,633893007081312119729128022171),(2028,1008923978503266397),(2033,6369414459848786694579663816376346),(2042,1013430876733087897),(2055,1035933475935141951),(2056,842268249215500451),(2060,109963646017594),(2062,126456723087417),(2064,1035951067718426709),(2068,1035951073825595481),(2070,8486457146986680074329),(2075,1085496718316380336),(2080,8633923006041897058458),(2086,8265096218102433816648),(2092,8523368656685273522371),(2099,208915598417965),(2108,8892389092256921264297),(2110,16108019833),(2113,1058449279075770522),(2114,114856439230457069416792156),(2118,72846082535912671397879968),(2120,208915598368813),(2122,208915598680141),(2123,72846082585455016682102953),(2136,72846082535912671397879965),(2141,918840439607877786),(2147,8301940156211544694937),(2156,14093884486097931083823),(2158,14020489371905116053596),(2159,846776247090651289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2466517 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25c48078ba317b9 0x2b6c53c83a700b2 0x1b9c56c8ac7149e 0x1c013802d0002) (w 0x25a000c02d01de 0x20424b88a503f6 0x9e17586af00ba 0x14a000cefb0001)) (q (w 0x42ea016c5a905ca 0x2ba029c0450042 0x6c4774059903e 0x182402e84b50bae) (w 0x2ddc0b18dbf0e2a 0x6e5628b83125a 0xbb430a80bb0e65 0x1d2440e406d873a))) (q (q (w 0x1264334800a80f7 0x752005c0530042 0x14e5ae807b195a 0x2bba04bc0070ebd) (w 0x1c56740a5800e 0x2c60038aa4815f 0x221a05ac0071501 0x1c26f40bb800e)) (q (w 0x3360038d008183 0x2b8206cc0071fa5 0x1c29840df800e 0x3b6003875881cf) (w 0x190207dc0071361 0x1c4614113800e 0x1e0038036822f 0x359c1b18e2d03a9)))) (q (q (q (w 0x1b44b8807b178a 0xde3a387490006 0x754036c18b0d11 0x25cc5e282b30646) (w 0x245c03641219236 0xacc191805303aa 0x17fc3a38749178a 0x1a22029c07b0c9a)) (q (w 0x1b603a81b30646 0x398c34481030f91 0x1934036832303aa 0x2f0c3c980bb0bfe) (w 0xbac013888c80db 0x25dc338806d00ee 0x484460805312e2 0x1abc3c98cb500f6))) (q (q (w 0x2f0c01b87470e92 0x9e32680bb0bfe 0x22d45ae8dd700a5 0x2c013896512be) (w 0x2f0c36680370d3a 0x1c1c37487930176 0x71436b8e66804f 0x1a7401bc003117e)) (q (w 0x972029cd9d0176 0x7ec42e830704f2 0x7540718787113e 0xbac1f983250356) (w 0x1b5c45f8971116a 0x3cc44b287730eea 0xdc40058c8d0f9a 0x2f0c383802700a6))))) (q (q (q (q (w 0x7743578d9d0176 0x194c1f881d48017 0x9e5e28c8b1baa 0x1b6428384430071) (w 0x24b43508b3f0552 0x9c4b989711252 0x16c02b88a511c6 0x2f5c84a8cb50102)) (q (w 0x9e1b880bb1786 0x194c36982030165 0x2f146458dd508be 0x24c45ae86a1167e) (w 0x25944b3895f124a 0x14c3e68371004e 0x2c07485d1000a 0x1bac1c687c7005a))) (q (q (w 0x155436a86af0dd2 0x14ac3df8d9d0176 0x1b9400080110e36 0xbac2e5400b8002) (w 0x425465a8056804f 0x2c49b403997ae 0x21043d6400b8002 0xe4335896b0a46)) (q (w 0x8bc0ea8763009e 0x2f1486c87f712ea 0x1d1c3a4872f08f6 0x37404f82d480a7) (w 0x22fc46a850d10d6 0xc42d83e108ae 0x11ec05d8bc305da 0xf63bc803c8007)))) (q (q (q (w 0x842f985f9004d 0x1b3402986490c9a 0x1a7405d8bc301d2 0x24ac3d440278006) (w 0x1a461182e107b6 0x842f98629181e 0x624324864d008a 0x1bb4001869d0f8e)) (q (w 0x962029cd9d0f7e 0x1b4c44f820303f6 0x19941f3845f03aa 0x141f68dd5167a) (w 0x259449280530ba2 0x155400180271616 0x1abc05d89931b3a 0x5645e286eb0dd2))) (q (q (w 0xe37687bf08f6 0xc3c15282f1049d 0x1b344548869060e 0x32d43ec8039022a) (w 0x2e0c4208bd7212a 0x25cc4b88979116a 0x15540ac86eb0006 0x1bb43df8d9d1786)) (q (w 0xdd43c980bb1326 0x4295800b0182 0x3bec000870b0022 0x1ebc0218c0e8007) (w 0x1de440f82e51c2a 0x443e280588017 0x1a424c8f24804f 0xec0e7865d08ce)))))) (q (q (q (q (q (w 0x18740468d55185e 0x1732013c0270022 0x213a01cc0870efa 0x26c49b403b8a76) (w 0xf6c7928c1a8087 0x25c43fb8dd50c92 0x10c2e880270036 0x207c69c8c2f0ec6)) (q (w 0x1bac3e386af1786 0xc00886e9071a 0x14ac0ac80370d3a 0xe00080bb1b3a) (w 0x1b5c36684170ff1 0x1bb44ca870302ca 0x2ec5e182eb0006 0x40ac852b1b3a))) (q (q (w 0xc00083748007 0x18a403440039df6 0x17dc26486008023 0x13418d401b8042) (w 0x1eec28288610056 0x2e9432687f70566 0x255c338894d16ba 0x18243eb40278bfe)) (q (w 0x2472015c099009e 0x17e401740378bf2 0x2e0c49687d70e2a 0x10e1118c2c805f) (w 0x150433385af0d55 0x1f6a026c1c9103e 0x2c3c52f4053999a 0x3bc007800280db)))) (q (q (q (w 0xb5c36880148007 0x6007800080eb 0x32343eb86051535 0x1de0c5810e801f) (w 0x13c2d5889d1fc5 0xa043c6090c16 0x600089370f8a 0x167c013400385fa)) (q (w 0xe843738ac71432 0x18a43128088811b 0x26600080d50b5a 0xb7c04dc62516b1) (w 0x270204fc0011b62 0x2b1c50c808d0b3e 0xb4373899915b6 0x21d404f80ef1b62))) (q (q (w 0x19f4151402d9396 0x2b6c1cb8ac71432 0x46d888110dce 0x41c68d802d1396) (w 0x3bc0378db0805b 0x4016861d1fea 0x2e0c6198152811b 0x27a204fc94f129a)) (q (w 0x226c715837b0d7e 0x2ce1cb8b831192 0x235469e8103081d 0x27c3e580b3117e) (w 0xe5c3738a1905e6 0x3e841a08875013f 0x19c16f825f0c8e 0x2347d28db100e2))))) (q (q (q (q (w 0x401685a71396 0x3d8c7358242805b 0x215c18a81c913fe 0x10d45ea853f0c5e) (w 0xb941aa85a7212e 0x3ba4098408d8002 0x2ce000820d0412 0xb668d802d020d)) (q (w 0x102c15682b110a9 0x1a8c2b387f90f6e 0x1b2c36686bf03aa 0x141484a8057009e) (w 0x233c30789451ace 0x298c5638a9d2122 0x2e0c5b089590dce 0x19c44a68b5d129e))) (q (q (w 0x2f206ec7cb12ae 0x18146e38847016e 0x190a05bc5990a92 0x266406e40bd87e6) (w 0x2747d0802d0dce 0x2f2071c001005a 0x140c05ecd53173e 0xfac1798b5d162e)) (q (w 0xfec50c410394c6 0x454e902d0b32 0x424405b876a821f 0x25345b08b830206) (w 0x2a7408787cb129e 0xb4373899914c6 0x2de7d080e30cf6 0x2d7458b80bd1291)))) (q (q (q (w 0x37205ec3eb05e6 0x2a744cc8ac70b22 0x421401b840e81bb 0x196c05e895f11a6) (w 0xde33d8a79072e 0x14c05ec33319a1 0x150401b8605013e 0xd046d880dd0b5e)) (q (w 0x2a741cb80ef1a36 0xb44e586e714f2 0x408380b70c8e 0x186449e402d9f42) (w 0xb601689c6806f 0x27e00085b906b9 0x286205bc2fb044d 0xb206eca9d0b32))) (q (q (w 0x2e0c007402d9df6 0xe540b640e3929e 0x20a081c1370c0e 0x25141f58d5300ae) (w 0x3d148488d67212a 0x253c5c18ab71556 0x1f2c4a68b1716ba 0x1f144308a5f0256)) (q (w 0x1f140164083805a 0xb2c6478a72821f 0xb44d287790f52 0x256442086470182) (w 0x2e0c212872f14be 0x48609587cb129e 0x1f2a041cefb0105 0x120461740e381c6))))))) (q (q (q (q (q (q (w 0x297200cc0010032 0x18144d78aa71a6e 0x303c3eb81cf0bf2 0x1de402a85e70e5e) (w 0x1563e2881f0032 0x469c83312119 0x72433089ae8247 0x13e42164127903e)) (q (w 0xb741718069002a 0x1e145a78c85019a 0x2a9c2ca806c825f 0x18143048a9f009e) (w 0xe7c0978185024e 0xe3c091804b19e6 0x58c4b085f902d6 0x15443087c5158a))) (q (q (w 0x253c5c1894d16ba 0x207c00c89a90f96 0x4016808307f6 0x174a00cc02d0f82) (w 0x35545fb86ad0386 0x157a02ac5b90a82 0x3f3c52f406d97c2 0x1f2c4a7812f9706)) (q (w 0x4d63028a968263 0x22c0f982650b09 0x4de00082210412 0x3ba445e8cdd1005) (w 0x416409b809f019e 0x4de00085410b72 0x7cc170828f0d2d 0x2cc03882210f0a)))) (q (q (q (w 0x4a47d2809f0cc2 0x15042dc825f0c3a 0x3ca400a41298002 0x4bc4b841398f0a) (w 0xba455b412f8032 0x161424a8d588277 0x884075808b0af2 0x15042dc9059013e)) (q (w 0x13d4067408b8002 0xb843d5828f19ba 0x1d8c0458ee9041a 0x4dc562812f0276) (w 0x16e482c80190f8a 0x401680830a82 0x3e9460781248277 0x182092c0010b72))) (q (q (w 0x3cba09fc2930522 0x35600080d5117a 0x5061c781a30abd 0x1a432481a70306) (w 0x16e477483670d4a 0x39420a1c001038e 0x1a9410586490282 0x50600085b9013e)) (q (w 0x50c0a085f900d9 0x1eac3b18785038e 0x1612036c54101aa 0x42a085b920b2) (w 0x1eaa06ac001027e 0x337c23380d50db6 0x191c036804b017e 0x4ec0928ac50a82))))) (q (q (q (q (w 0x1b601680830032 0x4774836700d1 0xa6414d8e5081ab 0x25a06ac00101aa) (w 0xdbc05f8467001a 0x1b406680d50096 0x20c016813b024a 0x3312006c0010032)) (q (w 0xd6c0248ea704de 0x150440182e11e56 0x16dc034404b8002 0x1bd439281390986) (w 0x1b640182e10ef2 0x1b205fc13521b9 0x252c32480bf07ba 0x253c4a68b8316ba))) (q (q (w 0xb8402589a90f96 0xb43e289db1006 0x3400c80830a82 0x4e406385be8097) (w 0x334475386f108f2 0x15042e3835b0092 0x1f14098406d8002 0x64016800d1352)) (q (w 0x12c562806d019b 0x170a025c083005a 0x2c5c2c482b10946 0x4bc3e582e9129a) (w 0x276c60790c71352 0xb436a87070f8a 0x6432380830f26 0x4025872f001a)))) (q (q (q (w 0x12ac27c8096801b 0x171c1ad80491e96 0x33400cc0010a82 0x20c025872f001a) (w 0x343e289cc801b 0x41f401687c1005a 0x1f04016400d805a 0xce17980328097)) (q (w 0x43bc84810831 0x25e3bc84188107 0x32a066d0df0001 0x3a9c28a8b410996) (w 0x1d3c066804716de 0x40dc1e28097181e 0x34016835505ca 0x32e00685290002))) (q (q (w 0x33c1118def0a29 0x57c39f80eb03fe 0x1f143bc87250e4e 0x14540ff40cd8002) (w 0x16046fb8b470896 0x303c3a780d70c52 0x3360008779019a 0x534401869f0be5)) (q (w 0x145400a82e10baa 0x1cfc07581ff0446 0x1bd4392872702be 0xa1c76c40d58ef2) (w 0xe3c2f990df02de 0x1cbc60789610c46 0x2d744a5864901aa 0xb9c09087cb129a)))))) (q (q (q (q (q (w 0x344ed80cd0f8a 0x4065802d1df6 0x344d6800d0a52 0xb404185288197) (w 0x25c2944083801a 0x38a066c02d001a 0xb9c29480012162 0x1d3460783c50106)) (q (w 0x3408780cd0e5e 0x344d680010196 0x336095843e8107 0x2d7458b803314bd) (w 0x386a019c02d0daa 0x29cc4d58a5f140a 0x257c4a687cb0b1a 0x3401689db0066))) (q (q (w 0xce00087930e0e 0x182402780b7010d 0x20c01940878c16 0x2e0c05f4033821e) (w 0xcc17387cb129e 0x20c065800d021e 0x4062019c00d135a 0x2c5c7e0800d1cce)) (q (w 0x207c41387cb129a 0x12045b785710426 0x34023802d06aa 0x16b429480838002) (w 0x58c3ec85f9071e 0x40198ac5001a 0x46c30e8d12816f 0x2640238083104e)))) (q (q (q (w 0x2e943e5852905ca 0x400680b712ca 0xe3c1ab80828133 0x40198ac50fb2) (w 0x4ac40c89aa8107 0x333404140b78002 0x20e0068099016e 0x20e041800d0a51)) (q (w 0xe3c382881f0ae1 0x3f043e58961004e 0x2b1436a810f016e 0x20c20287930066) (w 0x4016800d0902 0xb62041c00d0a52 0x11c0e48099883e 0x2de407908d086a))) (q (q (w 0x26205fc6f92099 0x203c0938435008e 0x58c2fc80bf103e 0x25844a7838f1706) (w 0x3408782e70f96 0xd540418033158a 0x1ab204cc001005a 0x207c0e8853f121e)) (q (w 0x25842c6809d0b2e 0x276000838f078a 0x2da065c59b01c5 0xb41aa800d013a) (w 0x32c000881f05ca 0xcc562800d0132 0x20e00685290106 0x4ac4d5861d1fe9))))) (q (q (q (q (w 0xe5c79b40998002 0x97c4d5409da032 0x14a404e89610256 0xcc562800d021e) (w 0x1f6205bc0010106 0x2765628b83013a 0x1f2c065c7c505cd 0x20c05b809d129e)) (q (w 0x26b4019800d005a 0x2b52006c04b001a 0x244016403387b6 0x388c009400d801a) (w 0x164432685fb0f96 0x1dc43fc40138a92 0x12e1fd8db0805b 0x285a041c33f12d9))) (q (q (w 0x954407409d867e 0x10ec4ee40b78002 0x6b420183c50a7e 0x74451c880f016e) (w 0xb7a05bc0010b66 0x107c5da81c900d6 0x3e94059808d0486 0x4172881f0b4e)) (q (w 0x107c163833a80d7 0x41e29097211a 0x20c0258000811b 0x1974062404b801a) (w 0x31627b80008107 0x3206ac3391505 0xce405a40e3a03a 0x2f605e8000821f)))) (q (q (q (w 0x2c9a025c04b01c5 0x12a071c0010442 0x14cc3d5411b8f8a 0x32f400041218f06) (w 0x3419f8a12824b 0x49e000811b07f6 0x46e093811b1e21 0xcf2093c2df0001)) (q (w 0x46c025800d0f8a 0x1b46078018801b 0x200cc001218e 0xecc01f404b84be) (w 0x202c7eb403f8002 0xb941d98b7d07f2 0x1f14788406d8002 0x5c097cdb10237))) (q (q (w 0x257c76b41318002 0x276c04b88db0e5e 0x42a4800d0766 0x14a41fd8000826b) (w 0x192434c41318262 0x1e9c2fb85f90ec6 0x843a684c30146 0xe3c707853d001a)) (q (w 0x362051c001001a 0x1d3438f40d98dce 0x4e613690831c1e 0x3202061c0c32051) (w 0x4098817b1986 0x1c8409287a08277 0x17dc0d487230996 0x33841c38ba10802)))))))) (q (q (q (q (q (q (q (w 0x3401080a30716 0x400680210272 0x25945d28f228147 0x258209cc0d902c6) (w 0x9c4223838f067a 0x4e43e280431d4e 0x30c09d80a3158a 0x4c40bd80c1001a)) (q (w 0x41ad80491e96 0x6d42a689868087 0xe1c0c986c507b6 0x8443788f3035e) (w 0x1d1c03d805d071e 0x38c43f087db02c6 0x2e0c58b867101da 0x253c4a6895716c2))) (q (q (w 0x64456880d507aa 0x269c08b8aa71506 0x3e4246817b0086 0x400681310f26) (w 0x2b1442489608087 0x2641c78e0f008a 0x4c400680c51a0a 0x1f2061c00106b6)) (q (w 0x1f2c01e894f0e5e 0x30442480bf1b62 0x2e140b1403d8b36 0x212405f807d8f96) (w 0x30c01ec59b007a 0x271a021c1310086 0x400c825f017a 0x30e32d85ee817f)))) (q (q (q (w 0x3044061895b0bdd 0x3d2c255844b07ba 0x642e3854119a2 0x10c12f835b0092) (w 0x130c11e40438002 0xf7403ac5c900ea 0x30e00090790042 0x2e2021c043025d)) (q (w 0x23c06f86830042 0x1fe45cf87c50c92 0xd44208bdd195a 0x25645b08b5d162e) (w 0x44c6b8894f129a 0x3e40bd80b1021e 0x29409880b5001a 0x2140008003015e))) (q (q (w 0x23e00c8106806b 0xd60218035010a 0x193419c87070125 0x40845638a790272) (w 0x2453940438dce 0x1c1c095864d0126 0x25c406440098f26 0x19340048ac51e62)) (q (w 0x4ec02187c51556 0x4098817b0f26 0x35408e83d48013 0x244d38aa70322) (w 0xd409880f902f6 0x17fc02940098002 0x4ac1c788490e0a 0xd6c09880c51a0a))))) (q (q (q (q (w 0x4c46740538002 0x14c424870510b2 0x2401a81310f26 0x3c8a004c0091f82) (w 0x18141188b61129e 0x97c0988c81017e 0x12425584530032 0xd400085410b8e)) (q (w 0x43401540138012 0x412f80ca8033 0x253c012876a8057 0x181401587cb13ea) (w 0x36c442c88490a92 0x412f813101f2 0x2601a80090026 0x43c08985911735))) (q (q (w 0xd4098817b0162 0x400480af014a 0x23a009c009010a 0x2404280130012) (w 0x4e1f280cc8013 0x346a012c02100e9 0x26004802b81b6 0x961ee80250001)) (q (w 0x2004cefb0011 0xd54000403586b6 0x1d6104800080a7 0x2042c20d0001) (w 0xef4000408f8766 0x2961dd80008127 0x2057c3190001 0xc10240b1863a)))) (q (q (q (w 0x2e60018352816b 0x205fc3110001 0x35c00040c99622 0x3365bc80008197) (w 0x206acb6d0001 0x26fc00040d797a6 0x37e5e7800081b7 0x2076ce0f0001)) (q (w 0x184000410d862e 0x43e7c0800080c3 0x2089d08d0001 0xc1d84117a0f2) (w 0x47686380008007 0x2020c0410001 0x5c00040898112 0x4c62718000802f))) (q (q (w 0x209cc4810001 0x31c000413b9f4a 0x33e0678000818f 0x209fc1610001) (w 0x63c00041418e82 0x51613f80008287 0x20a3c5710001 0xd74000414b904a)) (q (w 0x54e4088000829b 0x20adc4350001 0x47c000415d9036 0x29e0538000823f) (w 0x20afc8010001 0x2407740018a86 0x31e70980c682c3 0x5843e280091e19)))))) (q (q (q (q (q (w 0x32c31481d88013 0x3b40938069070e 0x30c08b80450042 0x922061c00d0012) (w 0x11441148477008e 0x57c6a884650982 0xb940a281270296 0x45c004808f00a6)) (q (w 0x322406a4161801a 0x49c3a6816082cb 0xfd4135814082c3 0x73c60780388283) (w 0xe606682e5012a 0x6c06486490065 0xce006808f0042 0x534034826700fd))) (q (q (w 0x99c008407f82ba 0x3b4670838b015a 0x182008c0450042 0x84076838b1caa) (w 0x2406e4061808a 0x18e0378062812b 0x12640a580cb0075 0x629d80011ca6)) (q (w 0x126440f8165070d 0xb9409c8121028e 0x340478009024e 0x9a423c81508077) (w 0x2b60a78f0503ae 0x182019c03f0065 0x52030c00d0186 0x560a88223098a)))) (q (q (q (w 0x2c480880cb00e1 0x52c0658c0e8187 0x602000c53b0002 0x92066cefb02c2) (w 0xe206ec02102d2 0x207c0a0808f00a6 0x9405280dc8073 0xb61f3802c804b)) (q (w 0x17ba06ec0cb021d 0x2242090c625097e 0x3540908fa107b6 0x410402f8c8902aa) (w 0x25345ae813f011e 0x33c1d2812b1382 0x24093853d0296 0x4c40a2807100da))) (q (q (w 0x346d8805301b6 0x1b60778d1b019a 0x14f42bf83a5019d 0x492066c5a908ce) (w 0xe1c23184010352 0x1a40ba891319c2 0x3411c80cd01da 0x13b40fb40cd8b52)) (q (w 0x69422380ed08ce 0x45c066826d014e 0x346c0778181001a 0x367a066c06d1b62) (w 0x186a06dc00912c6 0x2f44016909520ce 0x2b6c5698ac714f2 0x2e0c5ae86e71332))))) (q (q (q (q (w 0xb606d894f129a 0x98c05280a7088d 0x19c08780cf001a 0x4ec1d280710166) (w 0x342d4802d0a82 0x1b46d88d1b01de 0xb677d89c7019a 0x2e0c11886cb001d)) (q (w 0xfc4e0894f16c2 0xe44d08c8101b2 0xb40068d1b01de 0x3e4e38009020e) (w 0x26840b18b851381 0xb4640800901b2 0x3c40574039820e 0x1340ad84990342))) (q (q (w 0x3bc0048039103e 0x14c006808f1b62 0x3e4e3800f1a36 0x3bc06080430145) (w 0xb464083411b62 0xe67d0800f020e 0x41c01686e70129 0x36401c81628087)) (q (w 0x253c5c1802d1902 0x3c80e81070f96 0x1b2c76b40398086 0x3401286050462) (w 0x1f2c4a78b8316c2 0x3b5c03789c6809b 0x17e46d88009158a 0x253c5c1804d02c6)))) (q (q (q (w 0xb4640803901de 0x41c007901d0f96 0xec007cefb0086 0xe1c5d085f2805b) (w 0x8dc099403999c2 0x1e1408680ad0dc2 0xee007800d029e 0x1a40a884bf02e1)) (q (w 0x32c01d808500ea 0x1eba01dc00f001a 0x2c42c0849b0476 0x1e1401d857d015e) (w 0x25841c78039029e 0x3409480c10256 0xb40048943001e 0x3ac17082708077))) (q (q (w 0xd3c28d8cd5088e 0x304182801f0b8a 0x53c3c287c50012 0x3401680610072) (w 0x88400a401f801e 0x135403482e10286 0x52400f867b0696 0xea401c8861029e)) (q (w 0x2644b0838f02d6 0x17e401d80471e6e 0x250c56287c50aaa 0x24006800f00c2) (w 0x4a44d54015805a 0x250c00a807d0256 0x3c00480610f8a 0x4dc0694015805a))))))) (q (q (q (q (q (q (w 0x24007894313b6 0x4c568401f805a 0x4e004894314e6 0x1e5421180dd00d1) (w 0x1e0c269901100aa 0x22c82c80750442 0x4c2dc8541013e 0x2400687c5003e)) (q (w 0x17fc2fc802d001e 0xe600a800f0236 0x7e00787c5003d 0x90a01dc799001d) (w 0x22c05f82210f3a 0x18bc059857b0472 0x294049846700ca 0x3c004800d01da))) (q (q (w 0x8840614043805a 0x3c006814d00ea 0x88480840558086 0x3ba405980b1019e) (w 0x416402180550c66 0x1f42c6803b0a82 0x240068943003e 0xe400a802d001e)) (q (w 0x7e00480aa802b 0x2aaa00ac015025d 0x3c667860f0f8a 0xce019800c805b) (w 0x2406b8411015d 0xcc01cc00d011e 0xb43eb895f16ba 0x48c02980150142)))) (q (q (q (w 0xb6006808f001e 0x1b543e580271555 0xc0c3eb4027801e 0x1a1c0888dc71b92) (w 0x193447e895f122e 0x1f14013809d01a2 0x24006837113b6 0x18142a48793001e)) (q (w 0x244d48123005a 0x54667808f080a 0x492013c00d001e 0x1c8407a842f08a2) (w 0x3241c58c0f055e 0xfc01080970036 0x11c5b780e3011e 0x24029800d001e))) (q (q (w 0x1c1200dc0530072 0x3c006800b026a 0xcfc00f400b8c0a 0x6c302800b00fa) (w 0x544d48ccf004e 0x28a005c009001e 0x276c012803d0182 0x2c00a800f001a)) (q (w 0x6e3e2800e801b 0x2e7c50980770cb1 0x245ae83e517ba 0x16c01189150dbe) (w 0x2a5c30b8a730752 0x218400d8fd90cf6 0x25344ab816b10ee 0x250c6cf807d12c2))))) (q (q (q (q (w 0x544d4822b091a 0x2b140058009001e 0x36007811b001a 0x284c639804d0025) (w 0x26a44a18a73152e 0x276c3e2800f0012 0x34005800f002a 0x2a9c00c8a9e8027)) (q (w 0xea45c18b5d131a 0x253430280e70c16 0x367c03e8961129e 0x2400789a91286) (w 0x2c0068013158a 0x3c3400787c1002a 0x244015800f0f8a 0x2e05d8009801e))) (q (q (w 0x56449c809b024d 0x27b400489370012 0x13a006c00902b2 0x2c43080372122) (w 0x64a007c00b212a 0x3f4080856f08ba 0x23043388e671d6a 0x3c4b289691202)) (q (w 0x1b5c0ab818d11ee 0x359c5e287f90eea 0x4e005860f07d6 0x15bc10c80e10325) (w 0x16c365840b11ee 0x391c84a9091001e 0x22345c18671006e 0x25c44bb89011182)))) (q (q (q (w 0x7744d0801312e6 0x183c357848d002e 0x2c43087bf0502 0x3449f89ed0012) (w 0x14ac3c9869d0a8a 0xf62006c00902b2 0x13fc4b989250dd2 0xf6c24c87fb076a)) (q (w 0x47c09080d50c92 0x1744074800500be 0x1894022815d02be 0x4fc09380af03ea) (w 0x1abc2958053028a 0x342aa808f02b2 0x240ac89ed0012 0xe1412686a0801f))) (q (q (w 0x37544b383db1262 0x1744074800502c6 0x4e004800b02b2 0x23c009803f126d) (w 0xfc0b140138012 0x4c4b88b83126e 0x3400782810c1e 0x24005852b0f7e)) (q (w 0x3402c8180801b 0x3cf430f808c801f 0x24e432d881f1a72 0x24dc004800d02b2) (w 0x240ac89ed0012 0x17bc30f80888027 0xe346178bf5003a 0x73c24c80830dd2)))))) (q (q (q (q (q (w 0x44c3d1815b1dfa 0x207c0ac805305ca 0x27b40048025011e 0x564006800f0026) (w 0x144f1400d8012 0x24005852b0ba2 0x4040828780801f 0x86467283290172)) (q (w 0x1ec02788c5044e 0x3cc484a89452122 0x25cc4b888c11706 0xfac4a485510a9e) (w 0x564115854509d2 0x17fc295864d080a 0x2434e800d0f7e 0x5644f6800b10c2))) (q (q (w 0x66c06a40138012 0x421483f70192 0x244f6808f028a 0xc0b382528003) (w 0x391c84a8dc90e92 0x152406888fd12be 0xdc404780010502 0x17fc326800f0026)) (q (w 0x101429581590f7e 0x2c4308009001a 0x27b4029806a8003 0x24dc004800102b2) (w 0x34e449c40038012 0x152435783430ec6 0x165c22d400f8012 0x4e0048281071a)))) (q (q (q (w 0x30bc79e84fb0119 0x3c32480131a72 0x207c2958545016e 0x14c14085490c0a) (w 0x56449b800b0012 0x2400680030002 0xe004815913da 0x2409880711271)) (q (w 0x3cf447580de801b 0x14c40f8c2f0342 0x3449f89370cc6 0x1e8c0ad81cf0932) (w 0x23c40f81590226 0x400189ed0012 0x24e2000c00902b2 0x392001c00902a6))) (q (q (w 0x23045ae805707c6 0x234c27287490c2a 0x3a1477a82a311ae 0x1a741f085451286) (w 0x2c43081dd0dda 0x14ac3df80030012 0x1475440038012 0x24005852b01d2)) (q (w 0x1c00189ec801b 0x1bb434e800d02b2 0x18a001c0090002 0x12c0c0861d0b4e) (w 0x1ae4043400f8006 0x2d4c4b882191192 0x1eac3b180fb05d2 0x1504038827305c2))))) (q (q (q (q (w 0x1bb434e83e1072e 0x218400585450a56 0x6dc5e040138012 0x250c0098938802b) (w 0x5642d3813b181e 0x34001804b0e0e 0x3c00086ed0d3a 0x3e00489370012)) (q (w 0x112c60880310bdd 0x150466880490956 0x1514380865b1272 0xe5c0ac86af0b66) (w 0xc00086ed0d3a 0x24005800f0502 0x9f2009c009126e 0x159c2b680b50216))) (q (q (w 0x225403d845901ee 0x40c0d581d503c6 0x1dd432b89011082 0x3a644b2896b0ee6) (w 0x372417d82f901f6 0x1abc38086050a92 0x1bb434e83e1072e 0x218400482810a56)) (q (w 0xb8462440178016 0x17e41ee80fb0e9e 0x24e4004854100de 0x3c0ee80170006) (w 0x1a7400681590456 0x2400080130dda 0x5644f68009126e 0x145f040038012)))) (q (q (q (w 0xa04003860f01d2 0x1bb42958995018a 0x2400587bf0002 0x36004815913da) (w 0x146ea802f12e1 0x196c01285d101d2 0x3e004800b02b2 0x303c60880c70259)) (q (w 0x474255804108ee 0x16cc2a08cd10092 0x3752009c0350096 0x4c3b585d112e2) (w 0x2654007893f017a 0x1abc295804b0502 0x3e4001800102b2 0x2c4308009001a))) (q (q (w 0x36004815913da 0x1c5c20982a101e5 0x2044968841115e 0xea44b889790c26) (w 0x23646ea8be102d6 0x5642e880e9000a 0x2400588610a56 0x4c00880068027)) (q (w 0x1abc3c98943132a 0x1efc0dd800302b2 0x4376800d03ba 0x12ea003c0090456) (w 0x104c45488f30b3a 0x210402b868712ba 0x1d243a383ab0ce2 0x38fc5e0897712f2))))))))) (q (q (q (q (w 0x19344a18995090e 0x1e4c11580070bfe 0x7743df81bb0a56 0x218400086ed001a) (w 0x2418980090016 0x14ac4ca800e800f 0xc00081590d5e 0x1fa007c009000e)) (q (w 0x303c03484eb1c26 0x169c774813b0af2 0x4f403980f28023 0x8c42b6887f0212) (w 0x27544578029022a 0x210417a80511c62 0x22345c188dd1b9e 0x25e43a487471202))) (q (q (w 0x2f74758897312e2 0x2c43086050a92 0x2c1d580148027 0x15b408480f2802b) (w 0x116448086a71082 0x3b5c054896512d6 0x754457807b0e1a 0x542a481ab00f2)) (q (w 0x5e00588610c0a 0x240446080ff0d4d 0x1d1c365897300ba 0x86c5f087f90e92) (w 0x195400a80170eea 0x250c4ca80130cae 0x14ac14085490c0a 0x7741b886ed0d5e)))) (q (q (q (w 0x2400588610456 0x4608b80108027 0x46417b90671071 0x182c2eb888d1706) (w 0x2f841da897312e2 0x174407480051baa 0x1e4c00989950022 0x1bb40ac86af0a56)) (q (w 0x1c00680030002 0x240058861001e 0x24dc004815913da 0x241ba8efb0012) (w 0x1f1400489368003 0xc00080ee8007 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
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
  intro h27 h43 h50 h52 h58 h59 h61 h64 h114 h123
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466517 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3237 u59 59) u61 61),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u50 Z860 50),Z4012,(R u50 Z860 50),(R u50 Z860 50)⟩,(R Z1585 u91 91),Z2333⟩,⟨⟨(R u71 Z309 71),Z3458,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1073 6),Z4100,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1784,Z2442⟩,⟨⟨Z533,Z3710,Z533,Z533⟩,Z1277,(R u7 Z1962 7),(R u52 Z2665 52)⟩,⟨⟨(R u70 Z679 70),Z3907,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1454 u61 61),(R (R Z2168 u105 105) u122 122),Z2837⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3311,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z928,Z4030,Z928,Z928⟩,Z1623,Z2358⟩,⟨⟨(R u1 Z377 1),Z3521,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1113 7),Z4119,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1846 u116 116),Z2479⟩,⟨⟨Z567,Z3775,Z567,Z567⟩,(R (R u27 Z1344 27) u59 59),Z2005,Z2736⟩,⟨⟨(R u71 Z721 71),Z3933,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1491,Z2243,Z2900⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3339,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z998,Z4049,Z998,Z998⟩,(R u1 Z1647 1),Z2378⟩,⟨⟨Z440,Z3575,Z440,Z440⟩,⟨(R u71 Z1152 71),Z4137,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1884,(R u52 (R u50 Z2544 50) 52)⟩,⟨⟨Z609,Z3835,Z609,Z609⟩,Z1386,Z2054,(R u50 Z2765 50)⟩,⟨⟨Z768,Z3971,Z768,Z768⟩,Z1516,Z2264,(R u123 (R u121 Z3036 121) 123)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3390,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1034,Z4082,Z1034,Z1034⟩,Z1720,Z2412⟩,⟨⟨Z474,Z3644,Z474,Z474⟩,⟨Z1202,Z4160,Z1202,Z1202⟩,(R u6 Z1923 6),(R u123 Z2640 123)⟩,⟨⟨(R u6 Z642 6),Z3874,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1418,Z2130,(R Z2805 u114 114)⟩,⟨⟨(R u1 Z798 1),Z3993,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1538,(R Z2297 u61 61),(R (R Z3184 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3293,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z873,Z4016,Z873,Z873⟩,Z1599,Z2337⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3472,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1086 70),Z4105,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1796,(R Z2459 u64 64)⟩,⟨⟨Z540,Z3733,Z540,Z540⟩,(R Z1292 u58 58),(R u7 Z1973 7),Z2703⟩,⟨⟨(R u7 Z691 7),Z3915,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1478 u125 125),(R u123 Z2216 123),Z2845⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3317,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z950 u91 91),Z4035,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1627,Z2362⟩,⟨⟨(R u1 Z386 1),Z3546,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1122 7),(R Z4123 u43 43),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1850 u116 116),Z2485⟩,⟨⟨Z574,Z3787,Z574,Z574⟩,(R (R u27 Z1348 27) u59 59),Z2022,(R Z2750 u125 125)⟩,⟨⟨(R u71 Z729 71),Z3938,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1496,Z2251,(R Z2907 u116 116)⟩⟩,⟨⟨⟨Z187,Z3353,Z187,Z187⟩,⟨(R Z1002 u116 116),(R Z4053 u43 43),(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1661,Z2382⟩,⟨⟨Z451,Z3591,Z451,Z451⟩,⟨Z1158,Z4142,Z1158,Z1158⟩,Z1892,(R u50 Z2551 50)⟩,⟨⟨Z616,Z3841,Z616,Z616⟩,Z1390,(R u57 Z2070 57),(R u50 Z2771 50)⟩,⟨⟨Z775,Z3975,Z775,Z775⟩,Z1520,Z2268,Z3052⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3417,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1041,Z4087,Z1041,Z1041⟩,(R Z1742 u114 114),Z2419⟩,⟨⟨Z501,Z3665,Z501,Z501⟩,⟨Z1212,Z4164,Z1212,Z1212⟩,(R u70 Z1935 70),(R u52 (R u50 Z2650 50) 52)⟩,⟨⟨(R u6 Z651 6),Z3878,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1422 u91 91),(R Z2140 u58 58),Z2814⟩,⟨⟨(R u1 Z811 1),Z3997,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1544,Z2304,(R (R Z3205 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3303,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z896 u114 114),Z4021,(R Z896 u114 114),(R Z896 u114 114)⟩,(R Z1611 u64 64),Z2342⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3486,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1095 70),Z4110,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1826,Z2464⟩,⟨⟨Z553,Z3746,Z553,Z553⟩,Z1307,(R u71 Z1993 71),Z2712⟩,⟨⟨(R u7 Z700 7),(R Z3920 u43 43),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1482,Z2235,Z2858⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3321,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z972,Z4039,Z972,Z972⟩,Z1633,Z2367⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3563,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1129 7),(R Z4128 u43 43),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1860,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z579,Z3806,Z579,Z579⟩,(R u27 Z1378 27),Z2038,(R u50 Z2754 50)⟩,⟨⟨Z739,Z3956,Z739,Z739⟩,Z1502,Z2255,(R Z2911 u116 116)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3376,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1013,Z4058,Z1013,Z1013⟩,(R (R Z1687 u105 105) u113 113),Z2390⟩,⟨⟨Z459,Z3613,Z459,Z459⟩,⟨Z1186,Z4146,Z1186,Z1186⟩,(R Z1902 u69 69),(R u50 Z2560 50)⟩,⟨⟨Z625,Z3860,Z625,Z625⟩,Z1394,(R u57 Z2083 57),Z2787⟩,⟨⟨Z784,Z3980,Z784,Z784⟩,Z1526,Z2274,(R u123 Z3088 123)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3425,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1053 u69 69),Z4091,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1747,Z2430⟩,⟨⟨(R Z521 u91 91),Z3689,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u57 Z1226 57),(R u70 Z1944 70),(R u52 Z2657 52)⟩,⟨⟨(R u70 Z664 70),Z3882,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1428,Z2154,Z2821⟩,⟨⟨(R u65 Z830 65),Z4003,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u27 Z1552 27),(R Z2324 u105 105),(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3307,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z913 27),Z4026,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1616,Z2348⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3501,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1102 70),Z4114,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1834,Z2470⟩,⟨⟨Z557,Z3759,Z557,Z557⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z2000 71),(R Z2725 u61 61)⟩,⟨⟨Z709,Z3927,Z709,Z709⟩,Z1486,Z2239,Z2889⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3331,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z985,Z4044,Z985,Z985⟩,Z1637,Z2372⟩,⟨⟨Z431,Z3569,Z431,Z431⟩,⟨(R u71 Z1144 71),Z4132,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1875 u5 5),(R u57 Z2502 57)⟩,⟨⟨Z596,Z3824,Z596,Z596⟩,(R u27 Z1382 27),Z2045,(R u50 Z2760 50)⟩,⟨⟨Z755,Z3961,Z755,Z755⟩,Z1511,Z2260,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3384,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1025 u5 5),Z4077,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u50 Z1701 50),(R Z2404 u43 43)⟩,⟨⟨Z468,Z3619,Z468,Z468⟩,⟨Z1194,Z4156,Z1194,Z1194⟩,(R u6 Z1912 6),(R Z2620 u59 59)⟩,⟨⟨Z633,Z3864,Z633,Z633⟩,Z1414,Z2121,(R Z2800 u114 114)⟩,⟨⟨Z790,Z3988,Z790,Z790⟩,Z1533,Z2283,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3441,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1065 6),Z4096,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1775,Z2434⟩,⟨⟨Z527,Z3701,Z527,Z527⟩,(R u57 Z1234 57),(R u70 Z1950 70),(R u52 (R u50 Z2661 50) 52)⟩,⟨⟨(R u70 Z673 70),Z3886,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1450 u61 61),(R (R Z2164 u105 105) u122 122),Z2833⟩,⟨⟨(R u50 Z849 50),Z4008,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1564,Z2329,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u123 Z3243 123),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u50 Z863 50),Z4013,(R u50 Z863 50),(R u50 Z863 50)⟩,(R Z1586 u91 91),Z2334⟩,⟨⟨(R u71 Z311 71),Z3467,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1074 6),Z4101,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1786,Z2448⟩,⟨⟨Z534,Z3713,Z534,Z534⟩,Z1281,(R u7 Z1967 7),(R u52 Z2666 52)⟩,⟨⟨Z682,Z3911,Z682,Z682⟩,Z1462,Z2201,Z2838⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3313,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z931,Z4031,Z931,Z931⟩,Z1624,Z2359⟩,⟨⟨(R u1 Z379 1),Z3522,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1116 7),Z4120,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1847,Z2482⟩,⟨⟨Z568,Z3776,Z568,Z568⟩,(R (R u27 Z1345 27) u59 59),Z2011,Z2742⟩,⟨⟨(R u71 Z723 71),Z3934,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1492,(R Z2245 u43 43),Z2901⟩⟩,⟨⟨⟨Z161,Z3341,Z161,Z161⟩,⟨(R Z999 u116 116),Z4050,(R Z999 u116 116),(R Z999 u116 116)⟩,(R u1 Z1653 1),Z2379⟩,⟨⟨Z442,Z3579,Z442,Z442⟩,⟨(R u71 Z1153 71),Z4138,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1886,(R u52 (R u50 Z2545 50) 52)⟩,⟨⟨Z610,Z3837,Z610,Z610⟩,Z1387,Z2059,Z2767⟩,⟨⟨Z769,Z3972,Z769,Z769⟩,Z1517,Z2265,(R u123 (R u121 Z3037 121) 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3412,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1035,Z4084,Z1035,Z1035⟩,Z1721,Z2413⟩,⟨⟨(R u27 Z477 27),Z3651,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1204,Z4161,Z1204,Z1204⟩,(R u6 Z1924 6),(R (R Z2643 u113 113) u116 116)⟩,⟨⟨(R u6 Z647 6),Z3875,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1419,Z2132,Z2806⟩,⟨⟨(R u1 Z804 1),Z3994,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u27 Z1539 27),(R Z2299 u61 61),Z3198⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3299,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z876,Z4018,Z876,Z876⟩,Z1608,Z2339⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3479,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1089 70),Z4107,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1798,(R Z2460 u64 64)⟩,⟨⟨Z543,Z3735,Z543,Z543⟩,(R Z1293 u58 58),(R u7 Z1974 7),Z2704⟩,⟨⟨(R u7 Z694 7),Z3916,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1479 u89 89) u125 125),(R Z2218 u105 105),Z2853⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3318,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z951,Z4036,Z951,Z951⟩,Z1628,Z2363⟩,⟨⟨(R u65 Z396 65),Z3547,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1124 7),(R Z4124 u43 43),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1851 u116 116),Z2486⟩,⟨⟨Z575,Z3801,Z575,Z575⟩,Z1375,Z2025,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 Z730 71),Z3939,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1497,Z2252,(R Z2908 u116 116)⟩⟩,⟨⟨⟨Z188,Z3372,Z188,Z188⟩,⟨(R Z1003 u116 116),Z4054,(R Z1003 u116 116),(R Z1003 u116 116)⟩,(R u65 Z1670 65),Z2384⟩,⟨⟨Z453,Z3593,Z453,Z453⟩,⟨Z1163,Z4143,Z1163,Z1163⟩,Z1895,(R u52 (R u50 Z2553 50) 52)⟩,⟨⟨Z618,Z3854,Z618,Z618⟩,Z1391,(R u57 Z2072 57),Z2781⟩,⟨⟨Z777,Z3977,Z777,Z777⟩,Z1522,Z2269,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3418,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1045,Z4088,Z1045,Z1045⟩,(R Z1744 u114 114),Z2420⟩,⟨⟨Z504,Z3666,Z504,Z504⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4165,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u70 Z1938 70),(R u52 (R u50 Z2651 50) 52)⟩,⟨⟨(R u6 Z653 6),Z3879,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1423 u91 91),(R Z2141 u58 58),Z2815⟩,⟨⟨Z814,Z3998,Z814,Z814⟩,(R u27 Z1547 27),Z2306,(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3304,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z898,(R Z4022 u43 43),Z898,Z898⟩,(R Z1612 u64 64),Z2343⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3488,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1097 70),Z4111,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1827,Z2466⟩,⟨⟨Z554,Z3756,Z554,Z554⟩,Z1309,(R u71 Z1994 71),Z2713⟩,⟨⟨(R u7 Z701 7),Z3921,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1483,Z2236,Z2859⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3323,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z978,Z4040,Z978,Z978⟩,Z1634,Z2368⟩,⟨⟨Z421,Z3564,Z421,Z421⟩,⟨(R u7 Z1130 7),(R Z4129 u43 43),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1866,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z580,Z3809,Z580,Z580⟩,(R u27 Z1379 27),Z2040,Z2755⟩,⟨⟨Z746,Z3957,Z746,Z746⟩,Z1508,Z2256,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3378,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1017,Z4059,Z1017,Z1017⟩,Z1693,Z2392⟩,⟨⟨Z460,Z3614,Z460,Z460⟩,⟨Z1187,Z4153,Z1187,Z1187⟩,(R Z1904 u69 69),(R (R u50 Z2566 50) u58 58)⟩,⟨⟨(R Z627 u69 69),Z3861,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1401,(R Z2086 u43 43),Z2788⟩,⟨⟨Z786,Z3981,Z786,Z786⟩,Z1528,Z2276,(R (R Z3104 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3427,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1057,(R Z4092 u43 43),Z1057,Z1057⟩,(R Z1768 u43 43),Z2431⟩,⟨⟨(R Z524 u91 91),Z3690,(R Z524 u91 91),(R Z524 u91 91)⟩,(R u57 (R u27 Z1229 27) 57),(R u70 Z1946 70),(R u52 (R u50 Z2658 50) 52)⟩,⟨⟨(R u70 Z667 70),Z3883,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1436,Z2156,Z2823⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4004,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u27 Z1553 27),(R (R Z2325 u105 105) u125 125),Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3308,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z916 27),Z4027,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1618,Z2351⟩,⟨⟨(R u1 Z370 1),Z3512,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1103 70),Z4115,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1836,Z2471⟩,⟨⟨Z560,Z3760,Z560,Z560⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z2002 71),(R Z2726 u61 61)⟩,⟨⟨(R u71 Z714 71),Z3928,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1487,Z2240,Z2893⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3333,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z988,Z4045,Z988,Z988⟩,Z1638,Z2374⟩,⟨⟨Z433,Z3570,Z433,Z433⟩,⟨(R u71 Z1146 71),Z4134,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1880,(R u57 Z2505 57)⟩,⟨⟨Z599,Z3825,Z599,Z599⟩,(R u27 Z1383 27),Z2048,Z2761⟩,⟨⟨Z758,Z3963,Z758,Z758⟩,Z1512,Z2261,(R u123 (R u121 Z3026 121) 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3385,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1027 u5 5),Z4078,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u50 Z1707 50),Z2409⟩,⟨⟨Z469,Z3620,Z469,Z469⟩,⟨Z1196,Z4157,Z1196,Z1196⟩,(R u6 Z1915 6),(R u123 Z2637 123)⟩,⟨⟨(R u6 Z635 6),Z3866,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1415,Z2122,(R Z2801 u114 114)⟩,⟨⟨Z791,Z3989,Z791,Z791⟩,Z1534,Z2285,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3443,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1067 6),Z4097,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1777,Z2435⟩,⟨⟨Z528,Z3703,Z528,Z528⟩,(R u57 Z1235 57),(R u70 Z1951 70),(R u52 (R u50 Z2662 50) 52)⟩,⟨⟨(R u70 Z674 70),Z3899,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1451 u61 61),(R Z2165 u105 105),Z2834⟩,⟨⟨(R u50 Z854 50),Z4009,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1570,Z2330,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3291,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z866,Z4014,Z866,Z866⟩,Z1587,Z2335⟩,⟨⟨(R u71 Z312 71),Z3469,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1076 6),Z4102,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1794,(R Z2456 u64 64)⟩,⟨⟨Z537,Z3725,Z537,Z537⟩,Z1283,(R u7 Z1968 7),(R u52 Z2667 52)⟩,⟨⟨Z686,Z3913,Z686,Z686⟩,(R (R Z1476 u89 89) u125 125),(R u123 Z2206 123),Z2839⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3314,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z937,Z4032,Z937,Z937⟩,Z1625,Z2360⟩,⟨⟨(R u1 Z383 1),Z3524,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1118 7),Z4121,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1848 u116 116),Z2483⟩,⟨⟨Z569,Z3778,Z569,Z569⟩,(R (R u27 Z1346 27) u59 59),Z2016,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u71 Z726 71),Z3935,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1493,(R Z2247 u43 43),Z2905⟩⟩,⟨⟨⟨Z163,Z3351,Z163,Z163⟩,⟨(R Z1000 u116 116),Z4051,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R u1 Z1658 1),Z2380⟩,⟨⟨Z443,Z3582,Z443,Z443⟩,⟨(R u71 Z1155 71),Z4139,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1889,(R u50 Z2547 50)⟩,⟨⟨Z612,Z3839,Z612,Z612⟩,Z1388,Z2060,Z2768⟩,⟨⟨Z771,Z3973,Z771,Z771⟩,Z1518,Z2266,(R u123 (R u121 Z3039 121) 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3413,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1037,Z4085,Z1037,Z1037⟩,Z1724,Z2414⟩,⟨⟨(R u27 Z480 27),Z3661,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1207,Z4162,Z1207,Z1207⟩,(R u6 Z1925 6),(R u52 (R u50 Z2648 50) 52)⟩,⟨⟨(R u6 Z648 6),Z3876,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1420,Z2135,Z2808⟩,⟨⟨(R u1 Z806 1),(R Z3995 u43 43),(R u1 Z806 1),(R u1 Z806 1)⟩,(R u27 Z1541 27),(R Z2300 u61 61),Z3200⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3301,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z882,Z4019,Z882,Z882⟩,(R Z1609 u64 64),Z2340⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3481,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1091 70),Z4108,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1799,(R Z2461 u64 64)⟩,⟨⟨Z551,Z3737,Z551,Z551⟩,(R Z1294 u58 58),(R u7 Z1978 7),Z2707⟩,⟨⟨(R u7 Z695 7),Z3917,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1480 u89 89) u125 125),Z2223,Z2854⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3319,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z952,Z4037,Z952,Z952⟩,Z1629,Z2365⟩,⟨⟨(R u65 Z399 65),Z3548,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1126 7),(R Z4126 u43 43),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1852,Z2487⟩,⟨⟨Z577,Z3803,Z577,Z577⟩,(R u27 Z1376 27),Z2028,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 Z732 71),Z3945,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1499,Z2253,Z2909⟩⟩,⟨⟨⟨Z189,Z3373,Z189,Z189⟩,⟨Z1004,Z4055,Z1004,Z1004⟩,(R u65 Z1673 65),Z2385⟩,⟨⟨Z454,Z3596,Z454,Z454⟩,⟨Z1168,Z4144,Z1168,Z1168⟩,(R Z1900 u69 69),(R u52 (R u50 Z2554 50) 52)⟩,⟨⟨Z619,Z3858,Z619,Z619⟩,Z1392,(R u57 Z2074 57),Z2782⟩,⟨⟨Z778,Z3978,Z778,Z778⟩,Z1523,Z2271,(R u123 Z3084 123)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3422,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1048,Z4089,Z1048,Z1048⟩,(R Z1745 u114 114),Z2421⟩,⟨⟨Z507,Z3670,Z507,Z507⟩,⟨(R u57 Z1223 57),Z4166,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1940 70),(R u52 Z2654 52)⟩,⟨⟨Z656,Z3880,Z656,Z656⟩,(R Z1424 u91 91),(R Z2142 u58 58),Z2817⟩,⟨⟨(R u65 Z821 65),Z3999,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1549,Z2311,(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3305,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z900 27),Z4023,(R u27 Z900 27),(R u27 Z900 27)⟩,(R Z1613 u64 64),Z2345⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3491,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1099 70),Z4112,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1829,Z2467⟩,⟨⟨Z555,Z3757,Z555,Z555⟩,Z1312,(R u71 Z1997 71),(R Z2721 u61 61)⟩,⟨⟨(R u7 Z704 7),Z3923,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1484,Z2237,Z2887⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3327,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z979,Z4042,Z979,Z979⟩,Z1635,Z2369⟩,⟨⟨Z424,Z3566,Z424,Z424⟩,⟨(R u71 Z1139 71),(R Z4130 u43 43),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1869,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z584,Z3820,Z584,Z584⟩,(R u27 Z1380 27),Z2042,(R u50 Z2758 50)⟩,⟨⟨Z749,(R Z3959 u43 43),Z749,Z749⟩,Z1509,Z2257,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3380,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1019,Z4060,Z1019,Z1019⟩,(R u50 Z1696 50),Z2396⟩,⟨⟨Z463,Z3615,Z463,Z463⟩,⟨Z1191,Z4154,Z1191,Z1191⟩,Z1905,Z2594⟩,⟨⟨(R Z628 u69 69),Z3862,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1412,Z2117,Z2793⟩,⟨⟨Z787,Z3982,Z787,Z787⟩,Z1531,Z2280,Z3158⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3434,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1060 6),Z4093,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1773,Z2432⟩,⟨⟨(R Z525 u91 91),Z3691,(R Z525 u91 91),(R Z525 u91 91)⟩,(R u57 (R u27 Z1231 27) 57),(R u70 Z1947 70),(R u52 (R u50 Z2659 50) 52)⟩,⟨⟨(R u70 Z668 70),Z3884,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1445,Z2158,Z2824⟩,⟨⟨Z845,Z4006,Z845,Z845⟩,Z1562,(R (R Z2327 u105 105) u125 125),Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3309,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z921,Z4028,Z921,Z921⟩,Z1619,Z2356⟩,⟨⟨(R u1 Z373 1),Z3517,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1105,Z4117,Z1105,Z1105⟩,Z1838,Z2472⟩,⟨⟨Z561,Z3762,Z561,Z561⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z2003 71),Z2729⟩,⟨⟨(R u71 Z717 71),Z3931,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1488,Z2241,Z2894⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3335,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z989,Z4046,Z989,Z989⟩,Z1639,Z2376⟩,⟨⟨Z434,Z3572,Z434,Z434⟩,⟨(R u71 Z1148 71),Z4135,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1881,(R u57 Z2506 57)⟩,⟨⟨(R Z601 u5 5),Z3830,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u27 Z1384 27),Z2049,Z2762⟩,⟨⟨Z760,Z3967,Z760,Z760⟩,Z1513,Z2262,(R u123 (R u121 Z3027 121) 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3386,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1028 u5 5),Z4079,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u50 Z1710 50),Z2410⟩,⟨⟨Z472,Z3625,Z472,Z472⟩,⟨Z1198,Z4158,Z1198,Z1198⟩,(R u6 Z1918 6),(R u123 Z2638 123)⟩,⟨⟨(R u6 Z638 6),Z3868,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1416,Z2124,(R Z2802 u114 114)⟩,⟨⟨Z792,Z3990,Z792,Z792⟩,(R u27 Z1535 27),Z2289,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3445,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1069 6),Z4098,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1778,Z2436⟩,⟨⟨Z530,Z3707,Z530,Z530⟩,Z1269,Z1952,(R u52 (R u50 Z2663 50) 52)⟩,⟨⟨(R u70 Z676 70),Z3905,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1452 u61 61),(R (R Z2166 u105 105) u122 122),Z2835⟩,⟨⟨Z856,Z4010,Z856,Z856⟩,(R Z1582 u91 91),Z2331,(R (R Z3235 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3292,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z872,Z4015,Z872,Z872⟩,Z1593,Z2336⟩,⟨⟨(R u71 Z313 71),Z3470,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1077 6),(R Z4103 u43 43),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1795,(R Z2458 u64 64)⟩,⟨⟨Z539,Z3727,Z539,Z539⟩,(R Z1291 u58 58),(R u7 Z1971 7),Z2700⟩,⟨⟨(R u7 Z688 7),Z3914,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1477 u89 89) u125 125),Z2214,Z2844⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3315,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z949 u91 91),Z4034,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1626,Z2361⟩,⟨⟨(R u1 Z385 1),Z3545,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1120 7),Z4122,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1849 u116 116),Z2484⟩,⟨⟨Z570,Z3780,Z570,Z570⟩,(R (R u27 Z1347 27) u59 59),Z2019,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z727 71),Z3937,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1494,Z2250,(R Z2906 u116 116)⟩⟩,⟨⟨⟨Z164,Z3352,Z164,Z164⟩,⟨(R Z1001 u116 116),Z4052,(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R u1 Z1659 1),Z2381⟩,⟨⟨Z450,Z3589,Z450,Z450⟩,⟨(R u71 Z1156 71),Z4141,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1890,(R u50 Z2548 50)⟩,⟨⟨Z613,Z3840,Z613,Z613⟩,Z1389,Z2061,(R u50 Z2770 50)⟩,⟨⟨Z772,Z3974,Z772,Z772⟩,Z1519,Z2267,(R u123 (R Z3050 u91 91) 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3415,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1039,Z4086,Z1039,Z1039⟩,Z1730,Z2415⟩,⟨⟨(R Z496 u43 43),Z3663,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨Z1210,Z4163,Z1210,Z1210⟩,Z1926,(R u52 (R u50 Z2649 50) 52)⟩,⟨⟨(R u6 Z650 6),Z3877,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1421,(R Z2138 u58 58),Z2811⟩,⟨⟨(R u1 Z808 1),(R Z3996 u43 43),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1543,(R Z2302 u61 61),Z3204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3302,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z894 u114 114),Z4020,(R Z894 u114 114),(R Z894 u114 114)⟩,(R Z1610 u64 64),Z2341⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3483,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1093 70),Z4109,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u52 Z1811 52),Z2462⟩,⟨⟨Z552,Z3739,Z552,Z552⟩,(R Z1295 u58 58),(R u71 Z1988 71),Z2710⟩,⟨⟨(R u7 Z697 7),(R Z3919 u43 43),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1481,Z2234,Z2857⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3320,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u52 Z964 52),(R Z4038 u43 43),(R u52 Z964 52),(R u52 Z964 52)⟩,Z1630,Z2366⟩,⟨⟨(R u65 Z405 65),Z3550,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1127 7),(R Z4127 u43 43),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1853,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z578,Z3805,Z578,Z578⟩,(R u27 Z1377 27),Z2034,Z2753⟩,⟨⟨Z735,Z3953,Z735,Z735⟩,Z1500,Z2254,(R Z2910 u116 116)⟩⟩,⟨⟨⟨Z190,Z3375,Z190,Z190⟩,⟨Z1009,Z4057,Z1009,Z1009⟩,(R u65 Z1679 65),Z2386⟩,⟨⟨Z457,Z3602,Z457,Z457⟩,⟨Z1181,Z4145,Z1181,Z1181⟩,(R Z1901 u69 69),(R u52 (R u50 Z2557 50) 52)⟩,⟨⟨Z622,Z3859,Z622,Z622⟩,Z1393,(R u57 Z2081 57),Z2783⟩,⟨⟨Z781,Z3979,Z781,Z781⟩,Z1525,Z2273,(R u123 Z3085 123)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3424,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1051 u69 69),Z4090,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1746,Z2429⟩,⟨⟨Z513,Z3672,Z513,Z513⟩,⟨(R u57 Z1225 57),Z4167,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1941 70),(R u52 Z2656 52)⟩,⟨⟨(R u70 Z661 70),Z3881,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1426 u91 91),(R Z2143 u58 58),Z2820⟩,⟨⟨(R u65 Z824 65),Z4000,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1550,(R (R Z2323 u105 105) u125 125),(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3306,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z907 27),Z4024,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1614,Z2346⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3500,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1100 70),(R Z4113 u43 43),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1830,Z2469⟩,⟨⟨Z556,Z3758,Z556,Z556⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z1999 71),(R Z2722 u61 61)⟩,⟨⟨(R u7 Z706 7),Z3924,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1485,Z2238,Z2888⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3328,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z982,Z4043,Z982,Z982⟩,Z1636,Z2371⟩,⟨⟨Z425,Z3568,Z425,Z425⟩,⟨(R u71 Z1142 71),(R Z4131 u43 43),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1874 u5 5),(R u57 Z2499 57)⟩,⟨⟨Z590,Z3823,Z590,Z590⟩,(R u27 Z1381 27),Z2043,(R u50 Z2759 50)⟩,⟨⟨Z751,(R Z3960 u43 43),Z751,Z751⟩,Z1510,Z2258,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3382,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1022,Z4062,Z1022,Z1022⟩,Z1698,Z2398⟩,⟨⟨Z466,Z3616,Z466,Z466⟩,⟨Z1193,Z4155,Z1193,Z1193⟩,(R u6 Z1909 6),(R u52 Z2601 52)⟩,⟨⟨(R Z631 u69 69),Z3863,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1413,Z2119,Z2794⟩,⟨⟨Z789,Z3984,Z789,Z789⟩,Z1532,Z2281,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3437,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1063 6),Z4094,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1774,Z2433⟩,⟨⟨(R Z526 u91 91),Z3696,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u57 (R u27 Z1232 27) 57),(R u70 Z1949 70),(R u52 (R u50 Z2660 50) 52)⟩,⟨⟨(R u70 Z670 70),Z3885,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1449,Z2161,Z2829⟩,⟨⟨Z847,Z4007,Z847,Z847⟩,Z1563,(R (R Z2328 u105 105) u125 125),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3310,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z925,Z4029,Z925,Z925⟩,Z1620,Z2357⟩,⟨⟨(R u1 Z376 1),Z3519,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1110,Z4118,Z1110,Z1110⟩,Z1843,Z2475⟩,⟨⟨Z566,Z3763,Z566,Z566⟩,(R Z1321 u122 122),(R u71 Z2004 71),Z2730⟩,⟨⟨(R u71 Z720 71),Z3932,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1490,Z2242,Z2899⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3337,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z994,Z4047,Z994,Z994⟩,Z1640,Z2377⟩,⟨⟨Z437,Z3574,Z437,Z437⟩,⟨(R u71 Z1150 71),Z4136,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1883,(R u52 (R u50 Z2542 50) 52)⟩,⟨⟨(R Z602 u5 5),Z3833,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u27 Z1385 27),Z2051,(R u50 Z2764 50)⟩,⟨⟨Z761,Z3968,Z761,Z761⟩,Z1514,Z2263,(R u123 (R u121 Z3028 121) 123)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3388,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1032,(R Z4080 u43 43),Z1032,Z1032⟩,Z1715,Z2411⟩,⟨⟨Z473,Z3632,Z473,Z473⟩,⟨Z1200,Z4159,Z1200,Z1200⟩,(R u6 Z1921 6),Z2639⟩,⟨⟨(R u6 Z641 6),Z3873,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1417,Z2126,(R Z2804 u114 114)⟩,⟨⟨(R u1 Z795 1),Z3992,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1537,Z2294,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3446,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1071 6),Z4099,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1780,Z2439⟩,⟨⟨Z531,Z3708,Z531,Z531⟩,Z1275,Z1958,(R u52 Z2664 52)⟩,⟨⟨(R u70 Z677 70),Z3906,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1453 u61 61),(R (R Z2167 u105 105) u122 122),Z2836⟩,⟨⟨(R u50 Z858 50),Z4011,(R u50 Z858 50),(R u50 Z858 50)⟩,(R Z1583 u91 91),Z2332,(R (R Z3236 u59 59) u64 64)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
