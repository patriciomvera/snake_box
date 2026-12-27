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
private def s2467373 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3440961) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 58827831894059) (lf 98531217785703672605851654) (lf 123710025179345)) (node (node (lf 1319057) (lf 3539325) (lf 1319057) (lf 1319057)) (lf 7084346957107568115856) (lf 15906611405) (lf 131407546245291)) (node (node (lf 7969714099905612644488) (lf 15436226662) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1531963) (lf 120960574849172) (lf 9445818464107209818288)) (node (node (lf 53330676293661) (lf 17047224384) (lf 53330676293661) (lf 53330676293661)) (lf 140200686117051) (lf 53332555767885) (lf 3219847))) (node (node (node (lf 1122437) (lf 3424597) (lf 1122437) (lf 1122437)) (lf 1053944579064430763) (lf 119311039013061) (lf 9445746397715736690848)) (node (node (lf 46732801122323) (lf 14227767301) (lf 46732801122323) (lf 46732801122323)) (lf 11363464596172608782356) (lf 16040714443) (lf 68727060930605)) (node (node (lf 120407194820755) (lf 126454038577176) (lf 120407194820755) (lf 120407194820755)) (lf 1548349) (lf 8120901705) (lf 141303956054201)) (node (node (lf 1335331) (lf 17047388244) (lf 1335331) (lf 1335331)) (lf 11806208974138999439392) (lf 139103053766861) (lf 3260685))) (node (node (node (lf 6198790635083801870468) (lf 3408225) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15906349229) (lf 12175328513094859710530) (lf 565285)) (node (node (lf 117110136348821) (lf 1187975) (lf 117110136348821) (lf 117110136348821)) (lf 4362543157) (lf 132505178595529) (lf 61030076833871)) (node (node (lf 10537361557) (lf 138549740404776) (lf 10537361557) (lf 10537361557)) (lf 106115557187757) (lf 136904298930377) (lf 17249067231)) (node (node (lf 99517145063587) (lf 17047535718) (lf 99517145063587) (lf 99517145063587)) (lf 7121298999747529801888) (lf 6510338139) (lf 3195163))) (node (node (node (lf 647199) (lf 3539315) (lf 647199) (lf 647199)) (lf 16040452263) (lf 5167996997) (lf 7584145449)) (node (node (lf 18143619768341) (lf 16643981319) (lf 18143619768341) (lf 18143619768341)) (lf 66524816023577) (lf 6107586579) (lf 9372026984762366017710)) (node (node (lf 4228112407) (lf 123157785346106) (lf 4228112407) (lf 4228112407)) (lf 9298023808194401697964) (lf 122610379350171) (lf 141304224751857)) (node (lf 1035923583015338118) (lf 1613893) (lf 1008928926708908190) (lf 3473717)))) (node (node (node (node (lf 1204359) (lf 3490115) (lf 1204359) (lf 1204359)) (lf 96218878664867) (lf 127007486173379) (lf 141302345490593)) (node (node (lf 1812111379) (lf 1187845) (lf 1812111379) (lf 1812111379)) (lf 3959857203) (lf 5436465223) (lf 1071986469458493610)) (node (node (lf 7969822190145161560200) (lf 16643981329) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11584834534455804051498) (lf 1540282755513466902) (lf 811059)) (node (node (lf 106113677910169) (lf 128656283091016) (lf 106113677910169) (lf 106113677910169)) (lf 140200551866527) (lf 68725987057693) (lf 3416479))) (node (node (node (lf 1105927) (lf 3408215) (lf 1105927) (lf 1105927)) (lf 3288703013) (lf 972891882211819716) (lf 811075)) (node (node (lf 46732801187861) (lf 15435874309) (lf 46732801187861) (lf 46732801187861)) (lf 103915996881045) (lf 8781650092566125297862) (lf 132507057873101)) (node (node (lf 981871590655615122) (lf 138548666662936) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723570860085) (lf 66526963769429) (lf 208915598770236)) (node (node (lf 87650737709102135901454371) (lf 138553095848026) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115691389089) (lf 123709890928797) (lf 3211535))) (node (node (node (lf 368657) (lf 3391845) (lf 368657) (lf 368657)) (lf 3288719399) (lf 129206375243971) (lf 7449927719)) (node (node (lf 1237015) (lf 12080701492) (lf 1237015) (lf 1237015)) (lf 4362543145) (lf 132506252353741) (lf 132507192090831)) (node (node (lf 12684894365) (lf 109963242962996) (lf 12684894365) (lf 12684894365)) (lf 103916399665309) (lf 1117015867454554312) (lf 140203773386943)) (node (node (lf 810742502000967812) (lf 17047568490) (lf 810742502000967812) (lf 810742502000967812)) (lf 9445602264933327044768) (lf 6510338079) (lf 3227941))) (node (node (node (lf 1302663) (lf 3424633) (lf 1302663) (lf 1302663)) (lf 62126769446957) (lf 7315497029) (lf 991345)) (node (node (lf 84628054252200188107210760) (lf 2080903) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 101716973658265) (lf 51133264076821) (lf 1974385)) (node (node (lf 12819112095) (lf 136351925076026) (lf 12819112095) (lf 12819112095)) (lf 9298023808193998979228) (lf 122060556427418) (lf 141304224686273)) (node (lf 101716705222823) (lf 112713432342723) (lf 1843297) (lf 3408183)))) (node (node (node (node (lf 1597587) (lf 3342667) (lf 1597587) (lf 1597587)) (lf 129204227498147) (lf 1646665) (lf 141302345441489)) (node (node (lf 3422740499) (lf 10201636888) (lf 3422740499) (lf 3422740499)) (lf 417827) (lf 7449731147) (lf 7584194667)) (node (node (lf 10404224882845128286226) (lf 92369177608216) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103916399583387) (lf 1777753) (lf 2040039)) (node (node (lf 123705863938201) (lf 17047289928) (lf 123705863938201) (lf 123705863938201)) (lf 1144019871287591070) (lf 105181121517887267174711324) (lf 3547567))) (node (node (node (lf 581639) (lf 3359067) (lf 581639) (lf 581639)) (lf 11611234469) (lf 972891882211819656) (lf 6913024035)) (node (node (lf 99516071190675) (lf 16107217008) (lf 99516071190675) (lf 99516071190675)) (lf 103366241058964) (lf 62128917192783) (lf 139104396091597)) (node (node (lf 6241361947) (lf 105564391079976) (lf 6241361947) (lf 6241361947)) (lf 35738221977629) (lf 66526963769417) (lf 141304224653533)) (node (node (lf 93469629776035) (lf 131956428636256) (lf 93469629776035) (lf 93469629776035)) (lf 106115557171377) (lf 139103053717661) (lf 3178773))) (node (node (node (lf 1679505) (lf 3457387) (lf 1679505) (lf 1679505)) (lf 11879702699) (lf 129207314800843) (lf 15503777959)) (node (node (lf 2080563219) (lf 14227767303) (lf 2080563219) (lf 2080563219)) (lf 8120639529) (lf 696403) (lf 132507192058031)) (node (node (lf 14832607389) (lf 128654940913716) (lf 14832607389) (lf 14832607389)) (lf 106115557138605) (lf 1117015867454455960) (lf 141304359002337)) (node (node (lf 6912598055) (lf 138555109113976) (lf 6912598055) (lf 6912598055)) (lf 5033730115) (lf 123710025195727) (lf 3260715))) (node (node (node (lf 1695903) (lf 3187075) (lf 1695903) (lf 1695903)) (lf 132503030849709) (lf 13758980293) (lf 991273)) (node (node (lf 101715094462601) (lf 12080783412) (lf 101715094462601) (lf 101715094462601)) (lf 136902151184553) (lf 12544182333624451366932) (lf 132507191877809)) (node (node (lf 14966579355) (lf 116561118134336) (lf 14966579355) (lf 14966579355)) (lf 35738356244511) (lf 53332555817045) (lf 141303956119745)) (node (lf 6789194545579406164104) (lf 918844288368394372) (lf 12986944728738600517712) (lf 3391803)))) (node (node (node (node (lf 73733) (lf 3244369) (lf 73733) (lf 73733)) (lf 129205167055019) (lf 110514274869385) (lf 9445746397716005191888)) (node (node (lf 84672462880915) (lf 12482723845) (lf 84672462880915) (lf 84672462880915)) (lf 1482805) (lf 14966989007) (lf 7315742765)) (node (node (lf 102814874558611) (lf 109961363914776) (lf 102814874558611) (lf 102814874558611)) (lf 104466222637210) (lf 5973385241) (lf 206716306915384)) (node (node (lf 8264866511433774596240) (lf 128657088397396) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738222010401) (lf 123709890977949) (lf 3227913))) (node (node (node (lf 1630343) (lf 3277149) (lf 1630343) (lf 1630343)) (lf 12685025453) (lf 58829979623499) (lf 7315677253)) (node (node (lf 117110136283283) (lf 2080773) (lf 117110136283283) (lf 117110136283283)) (lf 1396149973103820822) (lf 101553901283135817486237712) (lf 1080994218401956012)) (node (node (lf 4093878293) (lf 126455112319016) (lf 4093878293) (lf 4093878293)) (lf 68723570810925) (lf 123709622493337) (lf 140754468831420)) (node (node (lf 3557105701) (lf 128658296356966) (lf 3557105701) (lf 3557105701)) (lf 141300197728433) (lf 9298167940976811278492) (lf 3408153))) (node (node (node (lf 918828892453732484) (lf 3391859) (lf 918828892453732484) (lf 918828892453732484)) (lf 11745452199) (lf 1053962173398221003) (lf 843849)) (node (node (lf 83573018345606) (lf 15436144742) (lf 83573018345606) (lf 83573018345606)) (lf 66524816023605) (lf 745555) (lf 131407411994799)) (node (node (lf 2214846487) (lf 17047126068) (lf 2214846487) (lf 2214846487)) (lf 139101174472861) (lf 12765570287955625001034) (lf 141304358969537)) (node (lf 127005338443943) (lf 13356277955) (lf 140202833862815) (lf 3309873))) (node (node (node (lf 270353) (lf 3416479) (lf 270353) (lf 270353)) (lf 106114751766697) (lf 14832771277) (lf 1925227)) (node (node (lf 119309428007061) (lf 14228267092) (lf 119309428007061) (lf 119309428007061)) (lf 1116998273120764072) (lf 120960776315076) (lf 141303419117745)) (node (node (lf 8191210140627843104918) (lf 128655746220096) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4228341791) (lf 51133398294605) (lf 9482770504547611443392)) (node (lf 828759099802173576) (lf 6912811079) (lf 12986944728738332016672) (lf 3162431))))) (node (node (node (node (node (lf 1204357) (lf 3522881) (lf 1204357) (lf 1204357)) (lf 58827831861283) (lf 113812943986883) (lf 141302345490649)) (node (node (lf 1450129) (lf 3383707) (lf 1450129) (lf 1450129)) (lf 8855234388183685070992) (lf 8707854109071898132676) (lf 130307900137643)) (node (node (lf 7969822190145161576596) (lf 15704342545) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34638710399019) (lf 6376022039) (lf 1153054011731607728)) (node (node (lf 53330676293657) (lf 116561655005256) (lf 53330676293657) (lf 53330676293657)) (lf 140200686117039) (lf 68725987057749) (lf 3227907))) (node (node (node (lf 1220741) (lf 3490133) (lf 1220741) (lf 1220741)) (lf 1417261) (lf 114912455598217) (lf 9445746396616225063072)) (node (node (lf 29139004497941) (lf 14228168788) (lf 29139004497941) (lf 29139004497941)) (lf 11363446580124630417428) (lf 14966972615) (lf 8389501005)) (node (node (lf 120409073901723) (lf 128653061865496) (lf 120409073901723) (lf 120409073901723)) (lf 35738222026805) (lf 5973286937) (lf 140754200232120)) (node (node (lf 2617548835) (lf 123159932829786) (lf 2617548835) (lf 2617548835)) (lf 106115691421873) (lf 139103053766813) (lf 3293453))) (node (node (node (lf 7379382255801213173892) (lf 3440993) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8707709976289488486564) (lf 120410416455883) (lf 1603340847549022244)) (node (node (lf 6641530511650192507012) (lf 10200743943) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3825639465) (lf 132506252353743) (lf 61030076833839)) (node (node (lf 12684861595) (lf 17047027752) (lf 12684861595) (lf 12684861595)) (lf 106115557187741) (lf 123709622395033) (lf 17249067199)) (node (node (lf 99517413499043) (lf 131957099724906) (lf 99517413499043) (lf 99517413499043)) (lf 9445602264933595545776) (lf 53332690034767) (lf 3277083))) (node (node (node (lf 9961593105864873607174) (lf 3252619) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040583343) (lf 5436448837) (lf 8121016393)) (node (node (lf 84626873552489231146975240) (lf 16644104312) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 106115288703145) (lf 1744981) (lf 8855513644349823500462)) (node (node (lf 6375596055) (lf 126456320278586) (lf 6375596055) (lf 6375596055)) (lf 9298023808194401697948) (lf 121510733373595) (lf 141304224751841)) (node (lf 1384489) (lf 5704818755) (lf 1144037465621479582) (lf 3506485)))) (node (node (node (node (lf 1335431) (lf 3342663) (lf 1335431) (lf 1335431)) (lf 102816082665643) (lf 927851487757353094) (lf 123709890961617)) (node (node (lf 3422724115) (lf 1089553) (lf 3422724115) (lf 3422724115)) (lf 3557187619) (lf 6376005711) (lf 129758144315562)) (node (node (lf 1269787) (lf 16644186232) (lf 1269787) (lf 1269787)) (lf 11584834534455804051482) (lf 1540279456575832086) (lf 679987)) (node (node (lf 123705863954585) (lf 131954818023496) (lf 123705863954585) (lf 123705863954585)) (lf 864796144299262110) (lf 68725718556749) (lf 3449251))) (node (node (node (lf 73735) (lf 3424599) (lf 73735) (lf 73735)) (lf 4094009381) (lf 7969930299079227113608) (lf 811043)) (node (node (lf 83417800140907063963435012) (lf 15436128358) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 103366442524836) (lf 1712209) (lf 132507057873069)) (node (node (lf 981886983818403986) (lf 17046896664) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723570860077) (lf 53332287332377) (lf 208915598639164)) (node (node (lf 11208532131) (lf 17047437402) (lf 11208532131) (lf 11208532131)) (lf 141300197744825) (lf 139103322218701) (lf 3244303))) (node (node (node (lf 630801) (lf 3457381) (lf 630801) (lf 630801)) (lf 4228259887) (lf 129207314784459) (lf 6912794663)) (node (node (lf 1677910035) (lf 12483354682) (lf 1677910035) (lf 1677910035)) (lf 4362543129) (lf 132506252353737) (lf 132507192090799)) (node (node (lf 14832378013) (lf 116560312827956) (lf 14832378013) (lf 14832378013)) (lf 139100906021045) (lf 1008925627771322520) (lf 1153061708313116862)) (node (node (lf 1368103) (lf 136355548954736) (lf 1368103) (lf 1368103)) (lf 9445602263833815416992) (lf 6376087631) (lf 3211559))) (node (node (node (lf 1433735) (lf 3449251) (lf 1433735) (lf 1433735)) (lf 62126769446953) (lf 7315628109) (lf 925769)) (node (node (lf 119307280507029) (lf 10200743953) (lf 119307280507029) (lf 119307280507029)) (lf 136901614280873) (lf 51132995510293) (lf 141303419363565)) (node (node (lf 14966595743) (lf 138550948364346) (lf 14966595743) (lf 14966595743)) (lf 1564735) (lf 120960977551514) (lf 141304224555201)) (node (lf 97318121824393) (lf 117111478853827) (lf 53332690051105) (lf 3424567)))) (node (node (node (node (lf 1597603) (lf 3490125) (lf 1597603) (lf 1597603)) (lf 129205167038635) (lf 40136939708425) (lf 123709622460577)) (node (node (lf 10134659219) (lf 11275378728) (lf 10134659219) (lf 10134659219)) (lf 417811) (lf 6375989319) (lf 68727060930667)) (node (node (lf 10404368998033204142098) (lf 98966247473176) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015911211163) (lf 6510288981) (lf 2089191)) (node (node (lf 123708011454621) (lf 119860995244116) (lf 123708011454621) (lf 123708011454621)) (lf 1144019321196232862) (lf 123709890978005) (lf 3383707))) (node (node (node (lf 1122439) (lf 3391835) (lf 1122439) (lf 1122439)) (lf 12684992683) (lf 972891882211803272) (lf 7181459523)) (node (node (lf 117108257235091) (lf 16643981317) (lf 117108257235091) (lf 117108257235091)) (lf 846777897163456660) (lf 53331750395977) (lf 139104396091565)) (node (node (lf 2214830101) (lf 109962437656616) (lf 2214830101) (lf 2214830101)) (lf 68723839311925) (lf 66526963769369) (lf 141304224522429)) (node (node (lf 1351717) (lf 136354475212896) (lf 1351717) (lf 1351717)) (lf 106115557171361) (lf 9298167940976811344076) (lf 3277077))) (node (node (node (lf 1417373) (lf 3285391) (lf 1417373) (lf 1417373)) (lf 11879702695) (lf 129207314768067) (lf 130857387475110)) (node (node (lf 188435) (lf 14228185172) (lf 188435) (lf 188435)) (lf 8120639513) (lf 6107603027) (lf 140203907735759)) (node (node (lf 8117414157133615939732) (lf 131953475846196) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557138589) (lf 1794139) (lf 141304359002305)) (node (node (lf 88859811084653856798556166) (lf 17047683192) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 5033746499) (lf 140202833862875) (lf 3178801))) (node (node (node (lf 1695919) (lf 3219847) (lf 1695919) (lf 1695919)) (lf 106114751783081) (lf 14832738507) (lf 598057)) (node (node (lf 101715631349909) (lf 12886089792) (lf 101715631349909) (lf 101715631349909)) (lf 136902151184537) (lf 121510599237829) (lf 141303419347153)) (node (node (lf 12819095703) (lf 119859653066816) (lf 12819095703) (lf 12819095703)) (lf 4362592303) (lf 53332555817037) (lf 141303419248833)) (node (lf 828759099802173604) (lf 954875284410613892) (lf 106389051217826615441096736) (lf 3440955)))) (node (node (node (node (lf 172037) (lf 3342673) (lf 172037) (lf 172037)) (lf 129205167022243) (lf 119311039013063) (lf 8302034753247350751392)) (node (node (lf 1220629) (lf 12483338298) (lf 1220629) (lf 1220629)) (lf 33538661834789) (lf 16040730831) (lf 68726792478797)) (node (node (lf 120407060603027) (lf 116558433779736) (lf 120407060603027) (lf 120407060603027)) (lf 855787295844155546) (lf 6510288969) (lf 17249018073)) (node (node (lf 8265006124671624773776) (lf 131955623329876) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 11806208975238779568176) (lf 121510733455565) (lf 3178765))) (node (node (node (lf 1122313) (lf 3277151) (lf 1122313) (lf 1122313)) (lf 15906250925) (lf 58829979639883) (lf 6644342821)) (node (node (lf 99516339658901) (lf 2080901) (lf 99516339658901) (lf 99516339658901)) (lf 1396146674166186006) (lf 114912858317001) (lf 1135037413930401964)) (node (node (lf 6241361941) (lf 128654135607336) (lf 6241361941) (lf 6241361941)) (lf 68723570810909) (lf 136903762026697) (lf 140754468700348)) (node (node (lf 3557138469) (lf 131956831289446) (lf 3557138469) (lf 3557138469)) (lf 141300197728417) (lf 9298154428528259072156) (lf 3490073))) (node (node (node (lf 253969) (lf 3424627) (lf 253969) (lf 253969)) (lf 12819226795) (lf 1053962173398212802) (lf 843817)) (node (node (lf 86871620378758) (lf 15704580202) (lf 86871620378758) (lf 86871620378758)) (lf 66524279119913) (lf 680003) (lf 140203773485263)) (node (node (lf 4228128799) (lf 105565599039546) (lf 4228128799) (lf 4228128799)) (lf 139100905971885) (lf 12765570287955625000986) (lf 141304358904033)) (node (lf 127005338427555) (lf 13624713411) (lf 140202699612367) (lf 3375413))) (node (node (node (lf 401425) (lf 3441021) (lf 401425) (lf 401425)) (lf 132503030833321) (lf 15906513101) (lf 13355938164705535475786)) (node (node (lf 101715631349897) (lf 15033171985) (lf 101715631349897) (lf 101715631349897)) (lf 1116998273120764056) (lf 990910679573102740) (lf 1153054011731837136)) (node (node (lf 1318945) (lf 131954281152576) (lf 1318945) (lf 1318945)) (lf 11732417495893935505438) (lf 68725718605909) (lf 3162371)) (node (lf 828759099802157192) (lf 5302181955) (lf 12986944727638820388896) (lf 3350935))))) (node (node (node (node (node (lf 1335429) (lf 3547567) (lf 1335429) (lf 1335429)) (lf 10994520702001000833058) (lf 127007083520195) (lf 141302345490641)) (node (node (lf 1712273) (lf 1105925) (lf 1712273) (lf 1712273)) (lf 8855301943827497320592) (lf 1695823) (lf 130857723322570)) (node (node (lf 7969822186296669536392) (lf 16107044881) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33539064487979) (lf 5570617367) (lf 1153054011597390000)) (node (node (lf 87045020344130017658339344) (lf 123158724870216) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 140200686117023) (lf 53332555767837) (lf 3260675))) (node (node (node (lf 1351813) (lf 3539285) (lf 1351813) (lf 1351813)) (lf 4094009387) (lf 119310502109321) (lf 843875)) (node (node (lf 46731190542357) (lf 15033171973) (lf 46731190542357) (lf 46731190542357)) (lf 11363464594523139899412) (lf 16040714439) (lf 8389500973)) (node (node (lf 120409073868947) (lf 131951596797976) (lf 120409073868947) (lf 120409073868947)) (lf 68723839311931) (lf 8120901657) (lf 2072701)) (node (node (lf 2886000675) (lf 126458467762266) (lf 2886000675) (lf 2886000675)) (lf 106115691421857) (lf 123709890928845) (lf 3326221))) (node (node (node (lf 7379454313395251101828) (lf 3490145) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1433647) (lf 129206509478091) (lf 1892455)) (node (node (lf 7822122132367603810436) (lf 10201653272) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3825639449) (lf 123709085556937) (lf 132507192090855)) (node (node (lf 14832345243) (lf 102266661453876) (lf 14832345243) (lf 14832345243)) (lf 139101174472891) (lf 136904298930329) (lf 17114718399)) (node (node (lf 99517413531813) (lf 136355146301546) (lf 99517413531813) (lf 99517413531813)) (lf 9445602264933595545760) (lf 53332690034719) (lf 3277089))) (node (node (node (lf 1302673) (lf 3375481) (lf 1302673) (lf 1302673)) (lf 8781505959783715651750) (lf 6241787981) (lf 8121016361)) (node (node (lf 84628054252200188107210772) (lf 16912539772) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 106115288703129) (lf 51133264076883) (lf 9372026984762097385646)) (node (node (lf 10805829787) (lf 128655343566906) (lf 10805829787) (lf 10805829787)) (lf 9298023808194401632412) (lf 122060556427466) (lf 141304224751809)) (node (lf 97318121824421) (lf 5704851525) (lf 1144037465621381278) (lf 3522869)))) (node (node (node (node (lf 1597575) (lf 3162443) (lf 1597575) (lf 1597575)) (lf 129204361732267) (lf 1035941177416278150) (lf 141302345474257)) (node (node (lf 5570207763) (lf 1187973) (lf 5570207763) (lf 5570207763)) (lf 3557187603) (lf 5302214727) (lf 130857655943338)) (node (node (lf 50031738724379) (lf 2080785) (lf 50031738724379) (lf 50031738724379)) (lf 11584825526706189451290) (lf 1540282755513368598) (lf 203416228479026)) (node (node (lf 123708011454623) (lf 136352864600136) (lf 123708011454623) (lf 123708011454623)) (lf 1144019871287689390) (lf 68725718556701) (lf 3482023))) (node (node (node (lf 188423) (lf 3490135) (lf 188423) (lf 188423)) (lf 7315365933) (lf 936859236700815496) (lf 7181492323)) (node (node (lf 83418980732527781374738436) (lf 15704563818) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 103366442524820) (lf 53331750412365) (lf 139104127639757)) (node (node (lf 1286173) (lf 98967321215016) (lf 1286173) (lf 1286173)) (lf 68723570860061) (lf 66526426865737) (lf 1711436585126035516)) (node (node (lf 11476967587) (lf 126458870415456) (lf 11476967587) (lf 11476967587)) (lf 106115691323553) (lf 139103322218653) (lf 3260687))) (node (node (node (lf 9887797121271134814212) (lf 3359083) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4228243499) (lf 120410416439491) (lf 16040911015)) (node (node (lf 2080579607) (lf 12886007872) (lf 2080579607) (lf 2080579607)) (lf 8120705081) (lf 8265082710607389065360) (lf 140203907735783)) (node (node (lf 12684861589) (lf 123157382692916) (lf 12684861589) (lf 12684861589)) (lf 139100906021037) (lf 1117015867454554264) (lf 141304359002361)) (node (node (lf 6912548903) (lf 138554572243056) (lf 6912548903) (lf 6912548903)) (lf 1597507) (lf 6376087583) (lf 3309863))) (node (node (node (lf 1695879) (lf 3506553) (lf 1695879) (lf 1695879)) (lf 91882494582086001678942224) (lf 100344827939109294114947140) (lf 925737)) (node (node (lf 101715631349911) (lf 10201735192) (lf 101715631349911) (lf 101715631349911)) (lf 136901614280857) (lf 12544200349672429731908) (lf 141303419363537)) (node (node (lf 10671579287) (lf 17047175226) (lf 10671579287) (lf 10671579287)) (lf 4362592315) (lf 122060489179290) (lf 141303956250849)) (node (lf 101716705222821) (lf 117111747289283) (lf 53332690018337) (lf 3506487)))) (node (node (node (node (lf 873787397950718084) (lf 3178833) (lf 873787397950718084) (lf 873787397950718084)) (lf 102816082649251) (lf 114912455614661) (lf 141302345441441)) (node (node (lf 10403094675) (lf 12080021509) (lf 10403094675) (lf 10403094675)) (lf 3959840803) (lf 14027448523) (lf 8389501035)) (node (node (lf 102815008792731) (lf 102264782405656) (lf 102815008792731) (lf 102815008792731)) (lf 855787295844155546) (lf 5973385289) (lf 17047683302)) (node (node (lf 123708011454617) (lf 123159530176596) (lf 123708011454617) (lf 123708011454617)) (lf 1581121) (lf 123709890977997) (lf 3178761))) (node (node (node (lf 1237127) (lf 3440987) (lf 1237127) (lf 1237127)) (lf 15906218155) (lf 1663051) (lf 7181459491)) (node (node (lf 99516339626131) (lf 16644087928) (lf 99516339626131) (lf 99516339626131)) (lf 3825623063) (lf 62128917192781) (lf 1135039063399416012)) (node (node (lf 4093911069) (lf 116559507521576) (lf 4093911069) (lf 4093911069)) (lf 68723839311917) (lf 123709622493385) (lf 139104127525053)) (node (node (lf 29139809902627) (lf 138553498501216) (lf 29139809902627) (lf 29139809902627)) (lf 141300197728441) (lf 8265136760400524181660) (lf 3326229))) (node (node (node (lf 1679517) (lf 3482023) (lf 1679517) (lf 1679517)) (lf 12819243183) (lf 981897982156300482) (lf 925799)) (node (node (lf 253975) (lf 15033491552) (lf 253975) (lf 253975)) (lf 35737953542185) (lf 5704933443) (lf 140203907735727)) (node (node (lf 1302559) (lf 136351522422836) (lf 1302559) (lf 1302559)) (lf 139101174472885) (lf 52233044189267) (lf 141304358969585)) (node (node (lf 96218610196643) (lf 17047715964) (lf 96218610196643) (lf 96218610196643)) (lf 6644392003) (lf 123710025195679) (lf 3211569))) (node (node (node (lf 927837191354318982) (lf 3375485) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030849705) (lf 15906480331) (lf 8121098281)) (node (node (lf 119307817394325) (lf 13422960712) (lf 119307817394325) (lf 119307817394325)) (lf 136901614182553) (lf 121510599237781) (lf 141303419347121)) (node (node (lf 14966579351) (lf 123158187999296) (lf 14966579351) (lf 14966579351)) (lf 4362592287) (lf 68725987057755) (lf 9482770506747171700960)) (node (lf 792726454291169416) (lf 954875284611965060) (lf 12986944728738600517664) (lf 3522875)))) (node (node (node (node (lf 303109) (lf 3375445) (lf 303109) (lf 303109)) (lf 837765199746654370) (lf 114912455614601) (lf 9445746397716005191840)) (node (node (lf 29138736029715) (lf 12885991488) (lf 29138736029715) (lf 29138736029715)) (lf 33538661834773) (lf 13893198023) (lf 68726792478765)) (node (node (lf 120409073885339) (lf 119856968712216) (lf 120409073885339) (lf 120409073885339)) (lf 103366643761306) (lf 8120967257) (lf 17249018041)) (node (node (lf 8265006124671624741008) (lf 136353669906516) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 11806208975238779568160) (lf 139103053766869) (lf 3195149))) (node (node (node (lf 79791760605864921497911300) (lf 3318163) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12684992677) (lf 58829979607107) (lf 892997)) (node (node (lf 117108525703317) (lf 1187847) (lf 117108525703317) (lf 117108525703317)) (lf 1396149973103722518) (lf 132505178595533) (lf 1135039063399170220)) (node (node (lf 6241624093) (lf 131952670539816) (lf 6241624093) (lf 6241624093)) (lf 95507501207548606221221916) (lf 119311307448473) (lf 139104060407996)) (node (node (lf 88253503491431971867082756) (lf 136354877866086) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115288670369) (lf 9298167940976408625308) (lf 3522841))) (node (node (node (lf 385041) (lf 3473779) (lf 385041) (lf 385041)) (lf 16040452267) (lf 1679437) (lf 8121098343)) (node (node (lf 86871553228934) (lf 16107044871) (lf 86871553228934) (lf 86871553228934)) (lf 66524279119897) (lf 679955) (lf 140203773485231)) (node (node (lf 2080595991) (lf 109963645616186) (lf 2080595991) (lf 2080595991)) (lf 139100905971869) (lf 12765570287405265141786) (lf 141304358904001)) (node (lf 1035920284480454790) (lf 13624729795) (lf 140202699612319) (lf 3391797))) (node (node (node (lf 663569) (lf 3473789) (lf 663569) (lf 663569)) (lf 132504104607917) (lf 14832738501) (lf 13355938164705535475754)) (node (node (lf 119309428072601) (lf 15033573472) (lf 119309428072601) (lf 119309428072601)) (lf 1116994424494424216) (lf 120960776315028) (lf 1153054011731837104)) (node (node (lf 53330676293663) (lf 136352327729216) (lf 53330676293663) (lf 53330676293663)) (lf 106115691405487) (lf 51133398294557) (lf 3187075)) (node (lf 1400875) (lf 6912794691) (lf 123710025212121) (lf 3375425))))) (node (node (node (node (node (lf 1597573) (lf 3457347) (lf 1597573) (lf 1597573)) (lf 10994736874783114616866) (lf 127007486189767) (lf 123710025113761)) (node (node (lf 1543675923) (lf 1089543) (lf 1543675923) (lf 1543675923)) (lf 434227) (lf 5436465227) (lf 130857723322538)) (node (node (lf 7969822190145161576584) (lf 16107315312) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33539064487963) (lf 1540282755513466950) (lf 811091)) (node (node (lf 123705863954589) (lf 126457259802696) (lf 123705863954589) (lf 123705863954589)) (lf 140200551866543) (lf 68725987057741) (lf 3326211))) (node (node (node (lf 1613957) (lf 3359063) (lf 1613957) (lf 1613957)) (lf 7315234859) (lf 119311039013001) (lf 876643)) (node (node (lf 46732801155093) (lf 15033475168) (lf 46732801155093) (lf 46732801155093)) (lf 103916265447573) (lf 16040845519) (lf 139104396091627)) (node (node (lf 837756402579759250) (lf 136349643374616) (lf 837756402579759250) (lf 837756402579759250)) (lf 33539064504349) (lf 53332287332425) (lf 208915598770268)) (node (node (lf 3422871587) (lf 136354072559706) (lf 3422871587) (lf 3422871587)) (lf 106115691389105) (lf 139103322218709) (lf 3162383))) (node (node (node (lf 237585) (lf 3514795) (lf 237585) (lf 237585)) (lf 3288719403) (lf 120410282221763) (lf 7449927751)) (node (node (lf 7822230220957683957892) (lf 11275395112) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8120639541) (lf 132505178579145) (lf 140203907735787)) (node (node (lf 10805813397) (lf 105565196386356) (lf 10805813397) (lf 10805813397)) (lf 103916399665325) (lf 136903761928345) (lf 17114587327)) (node (node (lf 774711505958748292) (lf 138554169589866) (lf 774711505958748292) (lf 774711505958748292)) (lf 9445602264933595480224) (lf 6510338127) (lf 3391779))) (node (node (node (lf 1695889) (lf 3408249) (lf 1695889) (lf 1695889)) (lf 1450033) (lf 6241755205) (lf 6912811049)) (node (node (lf 84628054252196339615170568) (lf 2080775) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 136902151184565) (lf 48933972369429) (lf 9372022478413690945710)) (node (node (lf 10805829783) (lf 131953878499386) (lf 10805829783) (lf 10805829783)) (lf 9298010295745849426076) (lf 999920078253801626) (lf 141304224686305)) (node (lf 101716168335525) (lf 5704884293) (lf 1144036915530023070) (lf 3359031)))) (node (node (node (node (lf 1335443) (lf 3244363) (lf 1335443) (lf 1335443)) (lf 102815948431523) (lf 1035941177349128326) (lf 141302345474209)) (node (node (lf 1812127763) (lf 10200743941) (lf 1812127763) (lf 1812127763)) (lf 483379) (lf 6375989323) (lf 1941613)) (node (node (lf 50031738707987) (lf 2080913) (lf 50031738707987) (lf 50031738707987)) (lf 105016045559979) (lf 1540282755110715414) (lf 2089209)) (node (node (lf 106113677893785) (lf 138551887888456) (lf 106113677893785) (lf 106113677893785)) (lf 1144019871287689374) (lf 105180088500219139439820828) (lf 3514795))) (node (node (node (lf 319495) (lf 3539287) (lf 319495) (lf 319495)) (lf 11879686315) (lf 972888033719779464) (lf 6913024067)) (node (node (lf 83418980840616371454885892) (lf 16107044869) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 101167217803412) (lf 53331750412361) (lf 139104127639725)) (node (node (lf 1946378261) (lf 102265856147496) (lf 1946378261) (lf 1946378261)) (lf 35738221977645) (lf 66526426865689) (lf 1711436585126035516)) (node (node (lf 11476983971) (lf 128657893703776) (lf 11476983971) (lf 11476983971)) (lf 141300197744801) (lf 139103053717709) (lf 3293455))) (node (node (node (lf 1417361) (lf 3391851) (lf 1417361) (lf 1417361)) (lf 4228243495) (lf 129206509461699) (lf 131407143297191)) (node (node (lf 204823) (lf 13422878792) (lf 204823) (lf 204823)) (lf 3825541145) (lf 8855446076609906966672) (lf 132507192058063)) (node (node (lf 14832345237) (lf 126455917625396) (lf 14832345237) (lf 14832345237)) (lf 139100906021021) (lf 1117012018828214424) (lf 141304359002353)) (node (node (lf 6912532515) (lf 17047617648) (lf 6912532515) (lf 6912532515)) (lf 4765294659) (lf 12913153249393756454942) (lf 3162411))) (node (node (node (lf 1433759) (lf 3539321) (lf 1433759) (lf 1433759)) (lf 106114751783085) (lf 14027432139) (lf 991305)) (node (node (lf 119307817394327) (lf 11275477032) (lf 119307817394327) (lf 119307817394327)) (lf 106115288604825) (lf 12544200349672429731860) (lf 141303419363505)) (node (node (lf 12819095707) (lf 109964048269376) (lf 12819095707) (lf 12819095707)) (lf 35738356244527) (lf 1810525) (lf 141303956250817)) (node (lf 101716705222793) (lf 117111747322053) (lf 53332689952801) (lf 3522871)))) (node (node (node (node (lf 1089541) (lf 3211601) (lf 1089541) (lf 1089541)) (lf 129204361715875) (lf 119310502125765) (lf 141302345375905)) (node (node (lf 10403111059) (lf 12080685108) (lf 10403111059) (lf 10403111059)) (lf 3959840787) (lf 14027448519) (lf 7315742797)) (node (node (lf 120407194837147) (lf 105563317338136) (lf 120407194837147) (lf 120407194837147)) (lf 104466222637226) (lf 8120901717) (lf 2039929)) (node (node (lf 7084274890716363292816) (lf 126458065109076) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738356260897) (lf 139103322218715) (lf 3211529))) (node (node (node (lf 1368199) (lf 3490139) (lf 1368199) (lf 1368199)) (lf 11879686309) (lf 50032947060803) (lf 811045)) (node (node (lf 117108525670547) (lf 16912523388) (lf 117108525670547) (lf 117108525670547)) (lf 1396149973103820838) (lf 62128917192777) (lf 1135039063399415980)) (node (node (lf 6241394717) (lf 123156577386536) (lf 6241394717) (lf 6241394717)) (lf 68723839311901) (lf 136904298930389) (lf 140754468831452)) (node (node (lf 3557072931) (lf 17047486560) (lf 3557072931) (lf 3557072931)) (lf 106115557105825) (lf 9298167940976811344028) (lf 3375385))) (node (node (node (lf 1679533) (lf 3359091) (lf 1679533) (lf 1679533)) (lf 16040468655) (lf 1053955576194228418) (lf 991335)) (node (node (lf 87421443301523) (lf 15435874311) (lf 87421443301523) (lf 87421443301523)) (lf 35737953542169) (lf 5704933395) (lf 131407411994831)) (node (node (lf 2214846491) (lf 138550545711156) (lf 2214846491) (lf 2214846491)) (lf 139101174472877) (lf 52232909905947) (lf 141304358969569)) (node (lf 127004935774371) (lf 97322144410151951708749891) (lf 140202833862863) (lf 3244337))) (node (node (node (lf 139273) (lf 3391869) (lf 139273) (lf 139273)) (lf 132504104607919) (lf 14027432133) (lf 8120770601)) (node (node (lf 101715094446217) (lf 14227767313) (lf 101715094446217) (lf 101715094446217)) (lf 864792845361676440) (lf 121510330671253) (lf 132507057660081)) (node (node (lf 14966841503) (lf 126456722931776) (lf 14966841503) (lf 14966841503)) (lf 4228341807) (lf 53332555816989) (lf 9482770506747171569856)) (node (lf 828755251310133384) (lf 1630279) (lf 12986944728738600452128) (lf 3277117)))) (node (node (node (node (lf 565253) (lf 3391829) (lf 565253) (lf 565253)) (lf 1053937981860438178) (lf 119310502125705) (lf 9445746397716005126304)) (node (node (lf 46730922074131) (lf 13422862408) (lf 46730922074131) (lf 46730922074131)) (lf 11363464596172608782372) (lf 14966972619) (lf 8389533805)) (node (node (lf 102815008776339) (lf 123155503644696) (lf 102815008776339) (lf 102815008776339)) (lf 104466155389082) (lf 6510288921) (lf 16711884985)) (node (node (lf 8265006124671490523280) (lf 138552693194836) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 11806208975238511067168) (lf 121510733455517) (lf 3244301))) (node (node (node (lf 110512261243017) (lf 3375457) (lf 110512261243017) (lf 110512261243017)) (lf 15906218149) (lf 12175256455500821782594) (lf 892965)) (node (node (lf 117110136316053) (lf 1105937) (lf 117110136316053) (lf 117110136316053)) (lf 1515577) (lf 123709085573321) (lf 1957999)) (node (node (lf 10805813403) (lf 136350717116456) (lf 10805813403) (lf 10805813403)) (lf 106115557187765) (lf 136903762026649) (lf 1153060608667254972)) (node (node (lf 95119098552483) (lf 138553901154406) (lf 95119098552483) (lf 95119098552483)) (lf 141300197630113) (lf 1826911) (lf 3162395))) (node (node (node (lf 647185) (lf 3506547) (lf 647185) (lf 647185)) (lf 12819226791) (lf 5436448843) (lf 7584145481)) (node (node (lf 1253401) (lf 16107233392) (lf 1253401) (lf 1253401)) (lf 66524816023593) (lf 6107586627) (lf 9372026984762366017742)) (node (node (lf 6375596059) (lf 116560715481146) (lf 6375596059) (lf 6375596059)) (lf 7084401006900703232156) (lf 122610379350219) (lf 141304358772929)) (node (lf 1035923583082487942) (lf 111063963566275) (lf 1144037465621479630) (lf 3424565))) (node (node (node (lf 1187977) (lf 3506557) (lf 1187977) (lf 1187977)) (lf 132504104607913) (lf 15906480325) (lf 13355929156955920744490)) (node (node (lf 6789122479188201341064) (lf 15435874321) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1116998273120665752) (lf 118761551593620) (lf 1085498367919390896)) (node (node (lf 35736342732825) (lf 138551351017536) (lf 35736342732825) (lf 35736342732825)) (lf 106115691405471) (lf 68725718605901) (lf 3195139)) (node (lf 58827831877675) (lf 6912860231) (lf 141302345490653) (lf 3408193))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x275e4ce85131365 0x275c28b851d1329 0x195c33489ba93af 0x276e32a89ca93b3) (w 0x277e4ec89dd937a 0x278616382cd128d 0x278e28e85211309 0x27964cb865d1335)) (q (w 0x26c24f3c0bf09fd 0xb344bd49e98cd2 0x27b638c865d13d7 0x18a4f7c78b10f5) (w 0x21cc3d449f18f52 0x27ce00080630efe 0x1ca24fac1cf03a2 0x27e634f89f78666))) (q (q (w 0x15924fdc33f0631 0x27fe22889fd8bb6 0x280635786ad00b1 0x20563d388711029) (w 0x1e6a501c8830fcd 0x2816026877b10e2 0x114c3454a078002 0x282e3bd80009413)) (q (w 0x1343cec7810f39 0x277a3d4c7a9141b 0x11d402c4a0f8e9a 0x2846343868d0482) (w 0xc7a509c34f1401 0x168402c4a15870e 0x40dd8a04942f 0x28663c9881c940b)))) (q (q (q (w 0x286e4d886551359 0x28763c487dd0541 0x1c3c50fc71313bd 0x1c4c3538a0e9443) (w 0x1a12507c73d0e76 0x28644134a238902 0x289628484ef1433 0x33c15c4a27814e)) (q (w 0x1e363c6884a9453 0x13ba425c1250ad1 0x34c4fa4a2b8136 0xf841ef4a2d81aa) (w 0xc6a517c4ed07ee 0x11d439b4a318416 0x28d623a856a9467 0x213643a88831099))) (q (q (w 0x28de31386950cf5 0x251cc21b0d19 0x1e063c0877f0c52 0xa7a519c4731465) (w 0x1f4251dc2890652 0x141a3e8c7c310a6 0x13642e58a3d87fe 0x2906316870c947f)) (q (w 0xa2400e801b0545 0x29162ba872a9487 0x1f8a523c879103d 0x292e4118a49908e) (w 0x162526c78f1045 0x219c38c4a4f86ae 0x294e40f8a518f12 0x7e252ac6571151))))) (q (q (q (q (w 0x29661788a5784fe 0x1f723f2c7910fc9 0x296e1518a5194a2 0x1c6252ec27f0795) (w 0xadc3f3879310ca 0x29861c089fa94bf 0x1caa531ca030fb5 0x21da532c78910ee)) (q (w 0x29a64338a6790f2 0x13e2535c5af0e6d 0x1b3437e43ed87da 0x29be192872a94db) (w 0x1c02538c4d109e1 0x6c5384a738986 0x9fc1e44a75803e 0x1f0643987c094ef))) (q (q (w 0x200253cc1770721 0x1efa53dc86910d6 0x1e2c43447bf90e2 0x1f9c44187fc94fb) (w 0x2a061f784f894ff 0x211c3dd4a838b4a 0x162542c86d0f77 0x21e44244a878d66)) (q (w 0x1f7643c87dc9093 0x1e3c43f4a898ffe 0x210a545c8230e56 0x97c03a4a8d8f16) (w 0x2a464f78820951f 0x2a1a4f7c9ef0fbd 0x1ac43824a938d62 0x2a5e4f7872a952b)))) (q (q (q (w 0xc7a54cc3550e75 0xd2c39e4a9b824a 0x207c43c8840953b 0xb8c13f83c0953f) (w 0x2a8e19f82aa9543 0x29da52ec2e314b9 0xa1c52d4aa585c6 0x1ca252dc01d0036)) (q (w 0xbb43914aa78d3e 0x2aae38788b89553 0x141a556c883104d 0x21ac4154aaf9432) (w 0x2aae55588b29563 0x2ace3c988270a0d 0x1bea55ac2cd0e31 0x29d255bc70504ae))) (q (q (w 0xb6438c4ab98a2e 0x2af613f83c29577 0x2a1e0a58481150d 0x188255fc3550559) (w 0x6540834ac18a86 0x13043814ac385de 0x12543814ac58da6 0x168c50b4ac78942)) (q (w 0x196432d8932942f 0x261c33989389593 0x24f2566cac91597 0x285a567c98b0ce6) (w 0x2b4639b873906ae 0x164569c3590e75 0x2b4435986b1142e 0x21435d870495a3)))))) (q (q (q (q (q (w 0x1c0a027c04f00a2 0x19b44994ad58da2 0xfca567cacf0cd6 0x16b435d4ad788fa) (w 0x293a56cc48100b2 0x16c45494a4f86b2 0x29aa56dc73b0e72 0x1da456d8a4f0d62)) (q (w 0xd8c029836094d7 0xf6c23883f286c3 0x2036438880c86c7 0x43c21e8439140d) (w 0x80c2ad8559021a 0x29c15041ff83fe 0x2b7e199872a95bb 0x2b8643f8a4d09dd))) (q (q (w 0x1c9a483c669120d 0xfe42834ae38d2a 0x282e3be8a0a95cb 0x2b9e1fb83e10859) (w 0x1344574c0a709dd 0x2bb61c083c695d7 0x132577c2dd0e31 0xc8c14f479b8f36)) (q (w 0xe72578c2d90512 0x60c2fc4af38646 0x29c60538a7095eb 0x27da57bc0a30541) (w 0x8a41d04af98d2a 0x1ea4031422b8456 0x1dfe439877e8f53 0x104e285841301cd)))) (q (q (q (w 0x1ca2439c28f0e19 0x220c3db4afb8d2a 0x2bf607487e78fce 0x33c57fc36d0571) (w 0x2c0e34a872c9603 0x1c62582c4db1415 0xa3c15c4b07857e 0x13bc548872c9613)) (q (w 0x2402585c4d10b06 0x1e444014b0d8e22 0x200e3a787368f23 0x15b2587c74f0e71) (w 0x165c39d4b1188ae 0x2c5626884ee9627 0x17c258bcaad0fb5 0x13442764b198b82))) (q (q (w 0x2c761f284ec9637 0x142258bcb170541 0x2c7e0678793104e 0x10c447a4b21903a) (w 0x2c9606785089647 0x2192593ca531629 0x13445124b29955a 0x230404980dc944b)) (q (w 0x1fc2194b2b80ca 0xf9447a4b2d810a 0x13b41f08b2d165f 0x14244138793103a) (w 0x2cb606484d10a2e 0x242c06d82ed0211 0x1944608b2b165a 0x2c32595c08100fe))))) (q (q (q (q (w 0x10aa586c2bb039a 0x14541fb88f507e6 0x1e3c41685090a1e 0xbd44778b0d0fda) (w 0x440498109057e 0x14444680dd050e 0x20403f80651182 0x32447c84d1010a)) (q (w 0x1464513405191e2 0x324268805111da 0x15bc2df8b2b11e2 0x2c1c084405191f2) (w 0x29c3c988ed10ca 0x142451288270136 0x23c4028890b0a2e 0x15bc040807f1656))) (q (q (w 0x32447c84d10b7e 0x1e3e387890a80a3 0x17d247ac1830be9 0x28964138793107e) (w 0x289e06781830a12 0x2c52586c70f121d 0x2c8628c80a71642 0x1caa557caaf1629)) (q (w 0x2a344344b2b8642 0xb840c187190bea 0xafc04d8b26951b 0x2a3447681070202) (w 0x2c9e28b808100fe 0x141c1fb86771645 0x2c5440e8793104e 0x404177809b11de)))) (q (q (q (w 0x214040807f020e 0x2192477c51709a2 0xb4c38c8b1f963e 0x2c9c47988ef11da) (w 0x13442df856f11fa 0x2c34485851700a2 0x134458f4b2391f2 0xb4c38c4b1f8a2e)) (q (w 0x23bc4768b1f0a2e 0x242c02885bf0ade 0x23b2477c8f9161a 0x1fc15f82e1020e) (w 0x10ac5974b1f8102 0x141c27683f707c2 0x1e4c3c48827103e 0x2c7c38c886510ce))) (q (q (w 0x23bc48588f30a2e 0x1fc2fe8051161a 0x13442df856f010a 0x2b9c276405191f2) (w 0x1e24413881f0a0e 0x1fc43288670f26 0x17f628984d1010a 0xf942838a1909d9)) (q (w 0x2162477c4d107f2 0x1fb2573c82910f2 0x2aca3f6c82d108e 0x17f438c4ab387ee) (w 0xb1c28985bf0ade 0x28bc28345fd91e2 0x1e4c3c48827103e 0x28be268886510ce))))))) (q (q (q (q (q (q (w 0x17d22fec5fd1215 0x1df43d880ab0266 0x21c1e780010ef6 0x142428384ed162a) (w 0x1e2c413881f1086 0x219c43487930f12 0x134445e888910ca 0x21e14c80df0a26)) (q (w 0x2c1c1e48ab511e5 0x523bdc0830102 0x26c04380990342 0x207c2848b150192) (w 0x28bc3c98789104e 0x17f43bd886510ce 0x1d1c48585490a9a 0x157c2b0870f0e82))) (q (q (w 0x23f42f08b230a26 0x194460888d00a2 0x13442df856f00ce 0x13ba028c90f11f2) (w 0x21ac3f5408794a6 0x1dee25b85f08bfb 0x29c151477d8a4e 0x1e4e29588f48f17)) (q (w 0xbfa3f5c6571215 0x2a3240fc2f9017e 0x2e415848278a66 0x2226143829e90d3) (w 0x210245ec1b9053d 0x17d439588f394ce 0x242e372868491eb 0x6e444087e5053d)))) (q (q (q (w 0x164c2f34a2f8e56 0x14403380650bca 0x16742d385e094a7 0x146028806700ca) (w 0x1963c488770e4d 0x13a033caad107d 0x20c38186c70106 0x1d045298051010a)) (q (w 0x1caa027c90714a6 0x13c3c740518652 0x1364592404f94a6 0x1e3e426867c8f13) (w 0x213600881251621 0x2c92422c8471089 0x20ae421886b1056 0xada3d5c7ab00c5))) (q (q (w 0xae2483c2b9145a 0x29241504a2d8fda 0x146c3bd48239046 0x4404b8b108ef7) (w 0x1fbe40287ee9493 0xb0443d85fd0571 0x2082529c28715be 0xa2414f482190d6)) (q (w 0x2c1e389890e951b 0x2c7e01180270a01 0x2c8e3868ae70a0d 0x2c9e011814d1525) (w 0x1e9a596c3db08ad 0x2b9c59247a790e2 0x50c2b5487390e6 0x189431389b895cf))))) (q (q (q (q (w 0x2cc632c8982965f 0x2c72599c8e300e9 0x1c0a58ec52709a6 0x265a59ac2750daa) (w 0x2a3a59bc9830cb2 0x21643864a8f806e 0x2ce61b682b690b3 0x2cf61648b3b851e)) (q (w 0x25e259fc47b0999 0x3125a0c965064a 0x2d0e15782ab029a 0xd7a5a2c5131635) (w 0x1625a3c05500ae 0x1625a4c5ab0b5a 0x142a5a5c5b10b5e 0x17d25a6c0cf0a46))) (q (q (w 0x210c2c4872b026a 0x1bc1c64b4f90f6 0x28cc02c438d871e 0x15a42b282410286) (w 0x2d462ce873b071f 0x2d4e02a80530d71 0x1ad635a80570d6d 0xc7c18b81431421)) (q (w 0x2d5632b89968d6f 0x2d5e3b984cb0e05 0x260a5acc4d91325 0x19544cd4b5b8cc6) (w 0x2d7e190872896bb 0x2d860b2813f0331 0xa7a5b1cb551339 0x86c18b4b658366)))) (q (q (q (w 0x205640a806296cf 0x2d8418c4b698972 0x21e443b872896d7 0x2db601f843290ef) (w 0x41a5b7c5750e4d 0xc5a5b8c03f0a8e 0xfc07f4b73835e 0x2dde0d681c896eb)) (q (w 0x1ce25bcc5470e45 0x92415b4b7b868a 0x1e743ea4b7d8496 0x2dac1e3479d809a) (w 0x1dfe3bf800096d7 0x1cac5bfca671051 0x2e0e0b583c89703 0x2e1637e847b0e05))) (q (q (w 0x1c125c3c6130e09 0x264a5c4c56508ea 0x1a4c3944b8b8aea 0x13441e87a2971b) (w 0x2e3e0bd85fa8f47 0x1a125c8c235043d 0x1e9c0314b93888a 0x2e5610983168f4f)) (q (w 0x2e5e35486ab00b1 0x2a1e39c8a870e75 0x26725ccc1710631 0x26843ac8b9b8cd2) (w 0x21de43b88668eb3 0x26825cec6571339 0x1d663ac899b0eba 0x2e6a5cfc66f1305)))))) (q (q (q (q (q (w 0x2e863ac83c305e2 0x2e845b58b571335 0x1d641e182ef11f2 0x2e86388899696d7) (w 0x2e6c5d1c70f1341 0x2e965c28b9b9336 0x2e825d3c27f1735 0x2e863b7899b0caa)) (q (w 0x2d8a427c879109d 0x19a44cd4b639742 0x1f7a5d4c99d1743 0x1a0c2b547df90d6) (w 0x266c32a89969757 0x2daa5d7c27f175b 0x1d645d24b6b974e 0x23e4451834300b2))) (q (q (w 0x1d665d38b6b0682 0x265c388866f1339 0x1d645b5c9830cb2 0xbc45d783c28eb3) (w 0x2e965b18997173a 0x5ac03a86d51341 0x13644c98565094e 0x21ec435885b1482)) (q (w 0x1204354899915f6 0x131c1e4870508ea 0xbc432a899b04fe 0x2e7414388d311f2) (w 0xd044a5899f00b2 0xc8419f83450686 0x228c4cb8b63174a 0x42247cc75911f2)))) (q (q (q (w 0x1c4447c4a41807e 0x21ec53e871896c7 0x2d8e5b18ba8973b 0x1d645b186cd1341) (w 0x21dc38c475991f2 0x214642a885090ef 0x28a23acc75916d5 0xfc21848f9858a)) (q (w 0x114436b868496c7 0x1bf424d870496d7 0x129c24c8702974b 0x2ea60c783ca974f) (w 0x1ce25d7c4510d09 0x2a1c1e54bb18d4e 0xfc0834bb3868a 0x2ece3b48bb2976b))) (q (q (w 0x1d663ac83811341 0xe725dbc05706d1 0xa125dcc18305ae 0x14945924285845e) (w 0x7040e2821e9777 0xd8e0138362977b 0x2d82596c4711659 0x940e34b618102)) (q (w 0x72601281c8838f 0xfc21fac02707e9 0x9c1f943f1804e 0x78601b81e087e7) (w 0x66a0eec03703b9 0xd406e419b8102 0x77e01b81de81bb 0x36a06cc03501b1))))) (q (q (q (q (w 0x2040cc40db806a 0x10e01980428333 0x1020cfc081033d 0x2040ce40418066) (w 0x65e0408196833b 0xa0a140c0830501 0x8c06342838106 0x31601180c4818f)) (q (w 0x133a011c0230185 0x21426640c3810a 0x1160198044899b 0x102a206c0390819) (w 0xe4207440b8072 0x9e0138ad6881f 0xa12042c085167d 0xb9c55140838106))) (q (q (w 0x133e3b28b7a850b 0x2aa56bc23116ed 0x6401e40ab8036 0x12e603e84b8807b) (w 0x74a200c0310801 0x740de41d3805e 0x2be00d80ae837b 0x612056c01b0159)) (q (w 0x1ec136418580f2 0x2aee28e8aba84db 0x2dc252dc2c714b5 0xbd45bc4b3f85ea) (w 0x2b463b48ad096e3 0x27d2040c081150d 0x120402c402f805e 0x1e0e3c1800093eb)))) (q (q (q (w 0x23c2c7850001 0x1e8402640018f0e 0x1e7e3cf804c8f0f 0x18a026c7a50099) (w 0x1ebc03147a18f5a 0x6a63e381a880c7 0xf5a3d2c80907ad 0x204c23643d7900e)) (q (w 0x1eb642e870c88db 0x1c323d7c8570e19 0x217c38647c790b6 0x1c36430870c900f) (w 0x20b21ebc85507ad 0x211c41b4809908e 0x1e9642387a49027 0x1ef2236c84708d9))) (q (q (w 0x20143fa47bd900a 0x201644188308feb 0x1fc23d7c8830f5d 0x21e441947f190f2) (w 0x6a643c81a8905b 0x1f1a418c87910b1 0x21c43e747c790d6 0x1fe643887f88f9f)) (q (w 0x1f223ccc8630f31 0x218c3c147c990c6 0x1e1642987848f07 0x1e823c3c8530f0d) (w 0x20f403147a190a6 0x1ed63fd87b480c7 0x132000c7fb0001 0xd400a404d8ff6)))))))) (q (q (q (q (q (q (q (w 0x1b60368014806b 0x523fdc8850029 0xcc00a40298052 0xde01b80148067) (w 0x5201cc0390029 0x1ac00a406980d2 0x20ce45f801480d7 0x5241bc8c10029)) (q (w 0x231c00a483d9196 0x214e46c8014908f 0x5242ac8c50029 0x233c00a48579192) (w 0x216e46d801490b3 0x5242ec8e90029 0x235400a485f91c6 0x218e472801490c3))) (q (q (w 0x52435c8cd0029 0x237c00a487191a6 0x260048074802b 0x1d2005c00b00e9) (w 0xac01e400d801a 0x84021402b80ee 0x1060108040807b 0x20a021c0210089)) (q (w 0x9456b404584a2 0x5e00b87fa804b 0xca014c8870051 0x222c41940218042) (w 0x1d644688368067 0x211a03bc89b1079 0x22ac42940839126 0x20ce44888548ff7)))) (q (q (q (w 0x216241bc89710ad 0x22b442d483d913e 0x214e45d885c908f 0x218242ac8b510bd) (w 0x22dc4314857914e 0x216e44e886a90b3 0x5242ec8a310e1 0x145447740159162)) (q (w 0x21862898b0a90bf 0xadc431ca7f0735 0xa3c1b682c9039a 0x1a1411a868c90d7) (w 0x21e622983de90e3 0x220e1b682c90735 0xb5614482d51179 0xabc156823d038d))) (q (q (w 0x162443c0b9110b 0x222e2af859f10e2 0xaea446c1b91475 0x27bc39445058a0a) (w 0x2246194869f111a 0x224e4a6851d12a9 0x225e4d9851f124d 0x215a443c00f110d)) (q (w 0x2fc081489b8a3a 0x227e1178686913b 0x13e027859b1115 0x222e27f814f09f1) (w 0x228e28e8525123d 0x229e16482cb1221 0x372021c07f0085 0x228c44b407f82ea))))) (q (q (q (q (w 0x10ae1f7842a912f 0x228e03680690bc9 0x177e2f180710bbd 0x1b942f1c06f0bc9) (w 0x5c409348ab894e 0x22c634a89c8915b 0x36a45ac4a3081d 0x127c1ef48b782ea)) (q (w 0x2e5c34248bd8946 0x86c5cb8686917f 0x23160b581989183 0x26aa463c6711285) (w 0x2442464c9b70aea 0x1432465c2d305a2 0xd4c156450d819e 0x29a457d48cd8182))) (q (q (w 0x215442d8847156a 0x234e21086fe919f 0x12d625a84b10f51 0x2356338851d126d) (w 0xe6a46cc21b0d6d 0x10c246dc36d064a 0x269a46fc4990946 0x1a22471c9b30aea)) (q (w 0xa3c15b48e5841a 0x26dc2e089aa91d3 0xb5619182d491df 0x244616882c71259) (w 0xb6e49882db128d 0xb6c16f82d91259 0x28ee26c850885b7 0x26f2543c671125d)))) (q (q (q (w 0xf9c2764ad78cb6 0x202a5bbc5811617 0xc424684010002 0x1cec1ac8a008003) (w 0x18ac00044018e6e 0x19c44ce448d8c4a 0x19c449c480b926a 0x2804527873896f3)) (q (w 0x1f403c85f896f7 0x2f060878a06977f 0x2f0e388865b1381 0xbcc3914bc59286) (w 0x2f2638889c0978f 0x2f2e05687850f65 0x260a5e6c6271061 0x26125e7c5130a36))) (q (q (w 0x2f3e5e789950a2a 0x1fcc41a81ff0611 0x1c64559886483ff 0x2ace0bd83c6906b) (w 0x20c2259c4b30be1 0x1ea25e8c63309be 0x1e0a5e9c8ff11ae 0x14ac5744bd589c2)) (q (w 0x135426b8a0a95d3 0x121e243844089ab 0x2832531ca6305a9 0x2b9a5ebc5850b02) (w 0x11fc1f8805907b6 0x2c7c27e85010a76 0x22b2573c2410b3a 0x164519856b012a)))))) (q (q (q (q (q (w 0x2c7c5a88ae7029a 0x167439d87370482 0x2c7e24f8b2c95cf 0x2dea5a8ca010e71) (w 0x2dee20085a10b46 0xe3e39d838f0e6d 0xda5ecc51109f9 0xf1a5edc00d0012)) (q (w 0x2a41504bdd82d6 0x2f8626887c697bf 0x2f8e191817d0739 0x1a1a5f2c4d10a11) (w 0x2a241504be78422 0x44c3e882069513 0x2fa608585688fa3 0x1fca5f5c5290e31))) (q (q (w 0x189c4e24bed94fa 0x2fc6334893c97df 0x274a5f9c66f1265 0x6bc10e4bc39786) (w 0x1e063158780835f 0x2fd62b783210e75 0x2fde26b80a109dd 0x14225fcc7bf0f35)) (q (w 0x39a5fdc4dd011e 0x2ff600d8019019e 0x12ca5ffc27d0e09 0x2c42a44b38b0e) (w 0x300e00580829803 0x163e2c787871071 0x56e0b0815b01d1 0x5864a186711785)))) (q (q (q (w 0x2f0e0ae808f0225 0x2e2a602c14b0211 0x2c41b4b8b8b06 0x20de4788009001a) (w 0x23c619281830739 0x1ca2603c46f0999 0x2dc0a94c098d4a 0x1ca411383089817)) (q (w 0x7f434342278656 0xa241938af6981b 0x2bde33289be864f 0x8a607c7f10ffd) (w 0x1a12608c141012a 0x11942fa4c13886a 0x1e843e244658bf2 0x5c42b54185830a))) (q (q (w 0x305633889408f8b 0x2ee260bc1fd0611 0x1f3c1034c198646 0x1f163e28564840f) (w 0x25da60dc4970185 0x13442834c1d8caa 0x12d603e84b4983f 0x308602888f30be1)) (q (w 0xa82611c4db0a0d 0xca45534c2593de 0x22461618890954f 0x14443d87df05a9) (w 0x60409d85f4984f 0x30a626984ec8277 0x1e7a615c1830159 0x30442804c2d8f32))))) (q (q (q (q (w 0xf6c23883f0985f 0x1ca2619c4f91863 0x1caa350c32b0d42 0x13c2196c589065a) (w 0x19c44e54589814e 0x18b4418466d8cda 0xc4016850a986b 0x2d441ab8b48805b)) (q (w 0x169c27e4c378802 0x30ee31387c69873 0x100620085ad186d 0x19b63368bf1127d) (w 0x2b725f8c59309f9 0x29344034add85ae 0x30f63fa8880986f 0x30fe43a88050ab1))) (q (q (w 0x1c02620c51717c9 0x134c2ad4c4384fa 0x311e13e83c6988b 0x1bea624c4c90c45) (w 0x3401a4c4b8d1e 0xfc2174c4d8016 0xae412782ba989f 0x314e1728aa298a3)) (q (w 0x292e1508a4b09dd 0x20c262ac3290af6 0x302262bc62b0516 0x6dc5024c098672) (w 0x2c0048856940b 0x5ac0cb48fd91fa 0x31441ba87a698b3 0x96c5c84c5b8572)))) (q (q (q (w 0x26825c8c319063a 0x317604d80a709fe 0x1c4462fc6551381 0xc64119831e98c3) (w 0x13e46088b4b18c7 0x10bc4c84c6589fe 0x39c1fb83f90076 0x1f8c55687bb0a16)) (q (w 0x319e28c84d10fb6 0x260417881b91285 0xafc15182a10666 0x8cc1b44c69850e) (w 0x25b2635c319063e 0x31ac636c98106da 0xdac608894305e2 0xae427f888b039a))) (q (q (w 0x319c50189a10576 0xafc4ea8c690fb6 0xa1c14c87111382 0x1c7c4958c5d019e) (w 0xae450e87e898d3 0x2876143836d0646 0x2d2c60882350639 0x14645754c6f89fe)) (q (w 0x15bc63789a118e3 0xa8419087390e76 0x243c45d8a470fba 0x31be4958c5d0532) (w 0x319c07283970541 0xdac63289a10a32 0x31bc3dc87e90572 0x33c62e8a1d12da))))))) (q (q (q (q (q (q (w 0xa6448788bb1256 0x51418e4a1d850e 0x319632d894298bb 0x28744c04c679382) (w 0x1c7c15f82f105ea 0x287638889c10e3a 0x2b6c637c655139d 0x287650e8bc498e7)) (q (w 0x319263ac0cf1255 0x270450e8c6905ea 0x9b41d04a1d8e22 0x1e6450687d702fe) (w 0x38a3cbc3330f2e 0x10c20bfc0a302fe 0xfac382840f03de 0x14644db89a10996))) (q (q (w 0xafc07180e70306 0xf5c247850e8f33 0x1e6404e8a0b09b6 0x28343cd89f1090a) (w 0x26443cb802b02fe 0x192c0e78375139e 0x1a7c35286a30cb2 0xaec62882b90d1e)) (q (w 0x2ab43dd87ff0c86 0x1f8c3ee878d1406 0x22e414f87e10fb6 0xa1c15f890d11ce) (w 0x78c4e0862507c2 0x33c4ea89810666 0x1e5e41887e88f1b 0x143c3d2848f18b6)))) (q (q (q (w 0x1e6c3c184db07fa 0x202431286a30f3e 0x316c26d87968f4b 0x1f863cf879b0f06) (w 0x173a634c56f0e5d 0x143c28584370a3e 0xbc41d84db07ae 0x202406787e10f42)) (q (w 0x147c2e3850c87af 0x143e26c87c6886f 0x10dc4db8bf11356 0xae4325837507ae) (w 0x21f42fe82bb18a2 0x20243d28c6910f6 0x189448688e71172 0x18fc63443d7819e))) (q (q (w 0x268427e83d710fe 0x26c05380a3013a 0x6ec0db8333050e 0x173e265862287af) (w 0x1c7c6308c69139e 0xbc44c083330e3a 0x27c23d0c71118ce 0x273c5068799090a)) (q (w 0x1e84347869f0d46 0x38c0bd8183136e 0x243447388b902fe 0x1f8c3dd871d0e3e) (w 0xdd462887df10f6 0xa843ed8a030572 0x24ac06782870666 0x319c178898105ea))))) (q (q (q (q (w 0x38e15f8711143a 0x38a0bfc3d9081d 0x319c0f184110056 0x132c21847998e22) (w 0x121421b817f136e 0x1e6401d879518b6 0x1964325899101c6 0x2ab415d8c61139e)) (q (w 0xf5c15087db1406 0xccc067878d0376 0xbc417a89811256 0xafc48688e718ce) (w 0x1c444e0871d0e3e 0x275450e83e1050e 0x29c41184f081c7 0x15aa1ebc4d10a32))) (q (q (w 0x14642c44485823a 0xbc4633458989a2 0x11fc02c464b8e22 0x1cec39b834d069e) (w 0x1cda3c6cae70b3a 0x1e665a5805908fe 0x1e861b687970571 0x1e661a6834f0f31)) (q (w 0x13643d0896d18e6 0x243c45d878d1356 0xe5c072478d8c4a 0x209450187bd0572) (w 0x29c1eb84f1103a 0x1e344d084d10a32 0x260406783e1050e 0x270438e82bf0c96)))) (q (q (q (w 0x38e0718a1d0e22 0x38c49582f518cd 0xd7402c40e38e22 0xffc4f9478d86b6) (w 0x14c35d47a587fa 0x2fc15647e180aa 0x1a9419a872e904b 0x2ec11f89f49077)) (q (w 0xab415587390e76 0x27ce0b5819a921f 0x5bc1c549f581fe 0x2b9e24f856a943b) (w 0x13445928a1915d1 0x1ebc43a4bf18a26 0xf9c1f18a0698c3 0x17ec479872e98d3))) (q (q (w 0x17d2479c1830666 0x60c5758a9f953e 0x306c2194c738a26 0x19c3be4c1b885e) (w 0x66a3bec4d115ca 0x59e084810502ce 0x14640538b171649 0x19543fd4b1789a2)) (q (w 0x201c4048b4c98ef 0x9ae135888298f3 0x282a441cc770029 0x1fea63bc6290c56) (w 0x9fc0fd4c7b8cae 0x20c431c84ec98fb 0x19c40414639948e 0x13ae27582a298ff)))))) (q (q (q (q (q (w 0x18e653386390e4d 0xa7a640c2190d0d 0x21da641c1bb065e 0x17043bd4c858652) (w 0x4f409c8b148ef7 0x4dc0998b14990f 0x2f8a099cc87073a 0xcfc18b4be386e2)) (q (w 0x322632a8014990f 0x2152645c7af10c9 0xc387871318f6 0x3152001c007000a) (w 0x1fdc19e4005814e 0x19a400a40078f0e 0x14223fbc855067b 0x134c0024c5581aa))) (q (q (w 0x33c5168b24800b 0x31ee1e8843e945b 0x31fa646c69510ed 0x1fa45144c7f85c6) (w 0x145c38c4c8f9062 0xe00188ba9923 0xa8a45dc7691579 0x19041514abd8c6e)) (q (w 0x1c3452687e509e2 0x2ca42854c93900e 0x30943944c958e32 0x32663b78722992f) (w 0x2baa64dca03107d 0x208e05385191046 0x1f8c55687bb0825 0x29c1eb82a10fb6)))) (q (q (q (w 0x2eea1ebc4d10a32 0x33c52944138b82 0x2bae5348ab48fc7 0x197400a4c9d95be) (w 0x32861f18782993f 0x1f7c3e38637053d 0x328e1998adf10f6 0x2bce160836d15e5)) (q (w 0x29ee38c8a7b0739 0xae25efc33117bd 0xa1c160837501aa 0x285610c8a14994b) (w 0x2b7a653c2630721 0x160c0284ca98b06 0xcc40c08a7a9957 0x8a41cd4cad8a3a))) (q (q (w 0xc5a114c32f053e 0x15ec2774caf870e 0x15ec3954cb189a6 0x32d628c8b249967) (w 0x12e265bc3e309d9 0x20c2245c5fb0916 0xe6a26bc29309ae 0x68c14f42498492)) (q (w 0x93c12441a3834e 0x92653387fe834f 0x159465cc4a70d09 0x13642e085089977) (w 0x32fe26186fa997b 0x2f92660c4ab0859 0x3302066c0cd0b9a 0x12ac5c74cc187ee))))) (q (q (q (q (w 0x13642e08506971f 0x3202662c3f91987 0x33c0724cc78db2 0x6dc14582a281cb) (w 0x10063b584009993 0x124e28584930a11 0x1fec665c6c50ca5 0xc01b80390cae)) (q (w 0xf9c1f18a04999b 0x333e199872e940b 0x1002668c7510e6d 0xbac0e344018006) (w 0x53c669c2ad0562 0xd5404083ca99ab 0xaaa66bc0030ed2 0x335c13f827d038e))) (q (q (w 0x5140944cd786aa 0xb9c63f885499b3 0x52c0cc4c7f99ae 0x336e0a383c699af) (w 0xb8c42a86750105 0x52c39d467585ce 0x19d41e54cdd86aa 0x31fc00a835519ba)) (q (w 0x31fc33a801499bf 0x1ae411f82aa8ceb 0x2d4463f87390902 0xd5433a807519be) (w 0x19d61aa873b0006 0x53c5a5890f0189 0x1d415582ad046e 0x120435c40758006)))) (q (q (q (w 0xd5403a8a98921f 0x8ec39c40758cea 0x19d403a82e30506 0xc63f835500d6) (w 0x215463f833c80eb 0x87203ac0750eca 0x1d9c39b46758462 0x50c0934c7f8b4e)) (q (w 0xb840c18a7a99bf 0x3386238845494f7 0x8a671c53d0201 0x11fc1f84ce58a7a) (w 0x1fec32c883c99cf 0x284e0018a12907b 0x2842500c0031401 0xc02c4a118006))) (q (q (w 0x285e0018a1680b3 0x293a568c00315a1 0xc5354a4f8006 0x2a4e0018a9294d7) (w 0x2b6a56cc00315b1 0xc5a14adb8006 0x2e5e0018b969687 0x2d2235bc0030d6d)) (q (w 0xc5a54b498006 0x2ece0018bb29697 0xe2040c0030101 0xc01b40398006) (w 0x1b6001806c806f 0x1a201ac0030069 0xc02740698006 0x22fe00188be809f))))))))) (q (q (q (q (q (q (q (q (w 0x1aa451c0031145 0xc46c406b8006 0x230600188c091b3 0x2dea5edc00317b5) (w 0xc1c74b7b8006 0x2d460018b50871f 0x1e32626c0031899 0xc3cc478d8006)) (q (w 0xf3e1e78c228007 0x17d23ccc14d0045 0xada611c1810b0a 0x20ca674c2870582) (w 0x23b4005800d0012 0x23b657385689067 0x2b9e05c80c10251 0x33ae26b82910f05))) (q (q (w 0x33b626587730c45 0x17d425781350f51 0x186209ac4b30be2 0x1cea257c4cb0a6a) (w 0x2a4a259ca0106ba 0x33be39d8737069e 0x2d24549834d0e71 0x4a2678ccef0b5a)) (q (w 0x137c5ea4cf3827e 0x12040a8805897ab 0x152c020842c99eb 0xbac176804099ef) (w 0x544119805899f3 0x16267dc319063e 0xaac67ec3470692 0x340610d868a99ff)))) (q (q (q (w 0xc5a282c70b0a09 0x9fc37e4d038696 0x10c40bf84329a0b 0x342605f84fc9a0f) (w 0x41c084809301b9 0x342e0f081f48213 0xe72686c1250ad5 0x205c25c4d0f8492)) (q (w 0x344e19982a09a23 0x1cea68ac1250639 0x114c2b24d178ea2 0x346e06282b09a33) (w 0x1a1268ec3250e51 0x156439384350d1e 0x348628b8ab49a3f 0xcdc691c58d0e55))) (q (q (w 0xccc14382a09a4b 0x1e763ce826c9a4f 0x1cda09bc1370739 0x6ac0e44d298d4e) (w 0x2b8a695c1fb03f2 0xa1c47c4d2d8aea 0x34be14382ba91f3 0x2c1c4808b0d0fd5)) (q (w 0xe84125826c8fd7 0x2fc520424b873a 0x2c22480c2e90a7a 0x86c3434b0786da) (w 0x2c3629e84fc9613 0x2c92698c1ad038d 0xca439445058a0a 0x2fc17482ae9a67))))) (q (q (q (q (w 0x9ae192826a9a6b 0x8a69bc329192d 0xb044444d39801e 0x2d1269dc3331113) (w 0xa3c15d4d3d8b06 0x35062e385069a7f 0x2f6a6a1c3450e75 0x1fac5474bdb8016)) (q (w 0x35160598098951f 0x2c004800d10b5 0x343fd485b8fd6 0x1fee3f5800b0012) (w 0x351e21784970865 0x6ba33ac1ad0ce9 0x1c3c07141af84b2 0xf561ea848c81c7))) (q (q (w 0x332000c3d30001 0x22a45e940cd8a32 0x61603c818487a7 0x12246c2c5162d) (w 0xc43d240058512 0x281600e8a048f4b 0x16da58bc70919d5 0x1b822d9c5b300aa)) (q (w 0x1622dbc6df00e6 0x123236fc7eb0282 0x1fac5ed448d850e 0x7e25e9c2610dc3) (w 0xfc0fd4bdb807e 0x261c33589ba99d7 0x10c423b83f29a93 0x35362078d4b885e)))) (q (q (q (w 0x21626a7c65b1281 0x1fac005800d0012 0x354632a89cc90b3 0x26fa6a9c659131d) (w 0x1fbc4834d559aa2 0x2c8c38683ff07fa 0xda26abc4d10a26 0xfc0824d59829a)) (q (w 0x356e0cd819d028e 0x14ac0c18a9f15d1 0x51423e85bc953f 0x35761b1856d0aca) (w 0x357e24a846f0185 0x268a6b0c4790b79 0x2e2e5c589950af6 0x31363f580091899))) (q (q (w 0x358e32c86551315 0x3596165836d11e1 0x359e4a38913128a 0x16f26b4c097024d) (w 0x5140934d6b80a6 0x258a6b6c56d0aca 0x1c9a6b7c9670caa 0x35ce2688d7198c2)) (q (w 0x18946bac5830d3e 0x25dc4ba897b12e2 0x2c662898b189aef 0x25126bcc47308ad) (w 0xf640134d7b851e 0xbc402084330862 0x150464c861905e6 0x1bf26bec7eb0996)))))) (q (q (q (q (q (w 0x1f3c1024d7f84ee 0x128c54742058f36 0x360621a8a368f9f 0x1c026c1c1d703ed) (w 0x1fac3038193172e 0x361e06b80689b0b 0x29026c4c495180d 0x7bc0204d8b85ea)) (q (w 0x2626c6cd070fd6 0x5dc30f4d8f82e6 0x364e32b894e9b23 0x1e6c0d381a5040d) (w 0xc2423581310d26 0x347435088e90616 0x299c192828f14de 0x219450188670fe2))) (q (q (w 0x254a098c86f0f22 0x65431042078cd2 0xcdc09b872e88d7 0x21bc3c8886714ce) (w 0xcd4134839a9b2b 0x365e1478bcc84d3 0xc72103c20712a9 0x5bc2b44d99823a)) (q (w 0x36762bd87269b37 0x65a6cdc1771b35 0x1bcc30d4d9f828e 0x5b46b44da18c3a) (w 0x166408b85689ad3 0x368e3f5844b00b2 0x3696009844f043d 0x369e24e83dd08a9)))) (q (q (q (w 0x2dea6d4c2f11931 0x1cda6d5c7eb0eca 0x2d42259c7eb0966 0x1fac2d085a30f1a) (w 0x2400680769b5b 0x2b9203bc7eb0016 0x16a402c4daf8a36 0xfc26d8c7eb0b4a)) (q (w 0xfc627e85010a6a 0x3c1f980570391 0x5dc5cc43f38022 0x36ce0a28d689733) (w 0x300e3f5800d1805 0x36d63f58a010d0d 0x4c655a836d0261 0x34726dbc58315c5))) (q (q (w 0x1fac67e4db98492 0x176c2ee8b3299fb 0x346004b338fd6 0x8fc1584c018fd6) (w 0x1fac3c687391b77 0x36fe11e81c89b7b 0x1fac2cf859b00b1 0x2c01c86529b83)) (q (w 0x1fac3708009001a 0x1b3c20386529b87 0x13446458c909b8b 0xc5c0b78cd89917) (w 0x1fac5094cd9863a 0x28063f58a009427 0x162508c7eb1421 0x1fac01e40598fd6))))) (q (q (q (q (w 0x1063f58040807b 0x2b4250bc7eb142d 0x1fac5274ad18fd6 0x29ae3f58a6a949f) (w 0x2b62549c7eb1525 0x1fac56d4ad98fd6 0x2c9e3f58b2695b7 0x1ada5cbc7eb172d)) (q (w 0x1fac5a446b78fd6 0x2d2e3f58b4a9693 0x325d9c7eb1765 0x1fac004400d8fd6) (w 0x2e3f5800a8013 0x236245fc7eb117d 0x1fac46048d98fd6 0x2dee3f58b7a9183))) (q (q (w 0x2d421c7c7eb071d 0x1fac3c64b518fd6 0xe3f580028f1b 0x33ba200c7eb0801) (w 0x1fac6784cef8fd6 0x33de3f58cf699e3 0x33ea67fc7eb19fd 0x1fac67c4cfb8fd6)) (q (w 0x1fae3f58cf499f3 0x2c325bcc65716f1 0x83c18b4cf58166 0x4a402c816f069a) (w 0x248448089869b8f 0x37264a789971272 0x1e3a6e5c3f91645 0x1e3e3138afb0d2a)))) (q (q (q (w 0xac2678c76719e1 0x33ba40fc2ab103e 0xd345a54dcd8e9e 0x1ea621c87a89b9f) (w 0x37461a7834d00b1 0x374e1a1834100b1 0x375618e816f0251 0x2a6ebc5a719a1)) (q (w 0x1ac43c64dd9842e 0x377639d87371bb7 0x2e5a6efc1c10555 0x8fc4874de18b52) (w 0xd5415587391532 0x8861198220921f 0x1ce439b85af0f19 0x378e56d8ddb1533))) (q (q (w 0x31663118c590c31 0x379616982cd122d 0x2e5268bc5a71a2d 0x18bc4834b95869a) (w 0x1626f3c5fd0f8e 0x15a42b2811d0896 0xd4c1a880589bd3 0xab405d8a929bd7)) (q (w 0x37be1a58a9d1bdb 0x1626f6c7351bd9 0xf0c1e282790296 0x51418c4df185e2) (w 0x37ce240823b00b2 0x1646fac235062d 0x1d946f983c70296 0x9d437f4df38902))))))) (q (q (q (q (q (q (w 0x368e2ea8da29bef 0x37e602185490209 0x37ee29c8db109f9 0x2202141c2370505) (w 0x299c5b74dfd8f7a 0xc2c2b78be89bff 0x5240cb4be994de 0x1b343ae874a9c03)) (q (w 0x1f263e4879e9c07 0xa02702c4ab0e05 0x381e38186fb0476 0x129c0bb82630015) (w 0x2400688529c13 0x5dc25382631c17 0x383e12a87009c1b 0xe72704ce091c19))) (q (q (w 0x114c3424e0d8666 0x7c613981f09c23 0x17fe30185ff09f1 0x8e27f888b0045) (w 0x2fca301cc3d0615 0x1d3c6f1488b8ce2 0x384e1b1842c97e7 0xaca5e0c10d1781)) (q (w 0x14742834e15838a 0x2b0270bc4d90b82 0x7046c14ac18996 0x10b423783de9b07) (w 0x29441504e1987d2 0x140427c809b0a22 0x23b4596856a94a3 0x20a43f4850491db)))) (q (q (q (w 0xd6c35987388a0b 0x31263b98c489c37 0x27c2705c00b1c15 0x11aa1bbc37706f2) (w 0x15ec4d2446b8ee6 0x25c06e4e1d937e 0x97c1c84e1f82da 0x366667e8d989c43)) (q (w 0x388e34386a9172e 0x389602c844b117d 0x25d2713c6691399 0x146448f4e298b06) (w 0x147c4ca4e2b8a26 0x312715ce2b1236 0x38b615582b105d2 0x38be4db851d13a5))) (q (q (w 0x38c64db8d3d1341 0x38ce4db85131341 0x26444e7865f1381 0x353e6a789be9c6b) (w 0x377a71bc2eb0555 0xb944124ddf85d6 0x38ee268895e9c73 0x2bde4e88af71281)) (q (w 0x38f64cc862d132d 0x248271fc4d11335 0x258c4bb894f1832 0x51c0634e41935a) (w 0x6c2721c105020e 0x146c4d94e4583be 0x49a723c9e3131a 0x19544b34e498282))))) (q (q (q (q (w 0x393628b89a09c97 0x393e131825b0d0d 0x265c728c65b1269 0x395633489ce9ca7) (w 0x395e1c383890015 0x26fa72cc2150361 0xd9272dc98f0cc6 0x250272ec05500ae)) (q (w 0x25ac4ab897f05aa 0x264432c89c09283 0x392604a8e489cbf 0x1c02730ce5513a5) (w 0xb044be4e638ed2 0x2400a4e6593c2 0x399e17482ac802b 0x39a64b4866912cd))) (q (q (w 0x1b2735c2c712b1 0xe2a736cb2d07b6 0x290c44c4e6f80e6 0xa24191830a9487) (w 0x223e5fe888e9ce3 0xc2a5fec5151321 0x39ce4b489550512 0x268273acdeb0561)) (q (w 0x145c4c14bfd97fa 0x127c6864e778a42 0x39b42b24e798012 0x317c4e74e7b9096) (w 0x39f667e82b098bf 0x39fe0a2816f024d 0x398a740c28f1915 0x2cb42b64e6384fa)))) (q (q (q (w 0x26d2741c07102de 0x1cc1c94e858a3a 0x383e1318e0e9d0f 0x25f2744cdeb0559) (w 0x251a453c2db114e 0xc22745c329064a 0xeac3104c3d987a 0x1c474343a98752)) (q (w 0x53c0a882b08757 0x18b41448c369d0f 0x26f44aa84d11636 0x3a364ce8969138a) (w 0x162747c4d1133d 0x2a7c4954e918b32 0x26dc4d089591302 0x25a40288954953f))) (q (q (w 0x3a2c61e80509d27 0x1a1425386e4987b 0xc4c2b64e958abe 0x1a2c22886e48627) (w 0x3a5e72782130d0e 0x3a664ab88f91251 0x3a0a74dc6651275 0x17442544e8382ee)) (q (w 0x359e6b3894c9d3b 0x2d063958ae31681 0x49a74fc593004d 0x9dc3804ea18012) (w 0x3a962ce80269d47 0x3922753c5211231 0xa1c6bd417182e2 0x3aa672482b09af7)))))) (q (q (q (q (q (w 0x15aa755cbe700d1 0x1620b8c56502e2 0x3aae08b81211d56 0x3912756c2110d15) (w 0x37643434eaf8386 0x3ac60c68cec9bb3 0x2642759c4a11659 0x7141554eb58a42)) (q (w 0x3ae632b89be9d6f 0x258c4dd8aa7129d 0x1b741068686954f 0x414177819a9d77) (w 0x6fc0d84ebd99c6 0x3b0632b87fa9d7f 0x243fd800b1911 0x1a1412e868a9913))) (q (q (w 0x3b162c189ac9d87 0x25c2763c2ff1109 0x24c01a4ec986da 0x3b2e1b6897a8127) (w 0x1d2a0dec7c90379 0x1f265968eb30bb6 0xf0c1e382ef16c1 0x3b3e5df88fa9d9b)) (q (w 0x14c08d806b0439 0x336e0a68cda9da3 0x265c4ca8daf1305 0x3b4e1478b229b5f) (w 0x256a76ac6c70e95 0x3aec02c4ed78666 0x145c292891a9d77 0x267428c89269db3)))) (q (q (q (w 0x17442b24edb9db2 0x8e41b34edd88a2 0x256416c89809dbf 0x32e62288cb89dc3) (w 0x32ea771c26f0485 0x2f427e4cbb88a2 0x3b9e26889a09dcb 0x34722b3c16d0acd)) (q (w 0x159a774c97d0d26 0x160c4af456782ea 0xac2775c96b12c2 0x34221d8c2af0762) (w 0x14947534eed8a72 0x3a2c76b89449d4f 0x251456f895a9daf 0x2cf2777c72b1d16))) (q (q (w 0xbb40624b3d839a 0x26fa778c2b10556 0xdb44bb4ec59d8a 0x3b0c65d890a9de7) (w 0x2cb40388e489217 0x178a77ac17111da 0x3b0c37245e380e6 0x314c68d4ef78d0a)) (q (w 0x14844c34c53867e 0x396672c800a9a37 0xc7a77cc5831331 0x83c0d84efb8436) (w 0x39640ed800a9dfb 0x396608e805883b7 0x3bfe2b2856908e2 0x3a8e36a875d1d45))))) (q (q (q (q (w 0x39e2780c1d504c9 0x3c0e2ee8125142a 0xc462b583110d15 0x32782c2731e01) (w 0x3c1e3e28cbb1d86 0x3c2616682d11261 0x3c2e4c686591379 0x2612786c4d115c9)) (q (w 0x82c771452d8a5a 0x33f418b4ee38682 0x3b9c5fe8ae49e1f 0x3c4655689911382) (w 0x14c64c185311329 0x3aa2789c4d11339 0x189c4e34ea999be 0x3c5e13b83c69e2b))) (q (q (w 0x3c664c486731275 0xb9c18b82510785 0x3be44d74f1b867e 0x3c76107831e9df3) (w 0x25ba518c34d1461 0x25744998987167a 0x39f41188f0e9267 0x311e62380589e1f)) (q (w 0x3c7e4be833312a9 0x15b2790cae31371 0xda2791c00d0246 0x96c10f4f25847a) (w 0x14b2793c319063a 0x35aa296c5310a52 0x1134006453180ae 0x3ca611e8dc09ad7)))) (q (q (q (w 0x1542795cc631b81 0x3cb627c8501017e 0x1caa797c69d140d 0x1b243424f318672) (w 0x16547484f3388a2 0x32063658c809d23 0x3bf2600c0091801 0x13e25b9c34116e6)) (q (w 0x16f2672c50119ca 0x3704748815108e6 0x212c63183190ada 0x111c02c4f35824a) (w 0x3cde2b48565023a 0x1b9279ccdc10a01 0x6c4228868704c2 0x3bda79dcd010436))) (q (q (w 0x114c1ef8685094a 0x994091800a9e7b 0xd3450b4f3f863e 0x1c0636987009e83) (w 0x3d0e36a827704c9 0x3d164c185831309 0xda25bfcb7f15bd 0x3d144c74f47823a)) (q (w 0x3d266e08568931f 0x24826fac3411be9 0x30479c4f4b9dda 0x3d36163894a9e73) (w 0x15b27a7c2c71291 0x279c44b4f51828a 0x279a7a9c51113ae 0x17542b449e78a7a)))))))) (q (q (q (q (q (q (q (w 0x3d5e05c85009eab 0x15927acc44700d5 0x3606571856f1b02 0x2be64a78af912ed) (w 0x36064278a671b01 0x20c27adc593095d 0x4fc0cb4f5d850e 0x1d9c39f4f5f82ca)) (q (w 0x3d8e0ca8ac09ec3 0x123c63d4f658ee6 0x34c61188d30891f 0x37a2691c33b1a45) (w 0x4dc3954f67942e 0x1e444338a67066e 0x84c02c413790de 0x3da618c8317023a))) (q (q (w 0x9dc1be8d85078d 0x14a447d4f6b8d96 0x1cf247dcecf11ee 0x246014ecf8f1a) (w 0xfbc2cd84829edb 0x3dbe354844b098e 0x37a27b8ccfd1ed1 0xdfc6004f739b82)) (q (w 0x384442a4f7586fa 0x318c7a44e1191b2 0x90a7a4cc010246 0xd1c13d8213038a) (w 0x36666cc80589eef 0xaca7bcc11d0ad9 0xace02c8cfd029e 0x3dee6cc844b0d15)))) (q (q (q (w 0x363e79a8d8f0011 0x215e42e858310ad 0x34027bec14f00b1 0x29bc4bb4d018896) (w 0x114c4384f7f92c6 0xbbc0ca83ca9f03 0x6fc10882429f07 0x2584028894c9f0b)) (q (w 0x3e263b98a5c9f0f 0x3ccc00586cb1bb1 0x254419489649f17 0x3e3e1a38eb69f1b) (w 0x249a7bbc6ab1eed 0x374c7b44f9185d2 0x114c6e084849f27 0x384442a86ab172e))) (q (q (w 0xa244a6448591b2 0xb641cd485592c2 0xdf41e34e118646 0x1b2c4724f959ba6) (w 0x3447e48e5972e 0x50c476850091fb 0x34a439b8a93164e 0xc5a7cbc59d15b6)) (q (w 0x1b2c6c24f998416 0xa243d74d8584ee 0x3e7612d83189f37 0x2f727bacf750631) (w 0x86468a4bdd82ee 0x3e7e7c58e0b10a6 0x44a7d0cb971f15 0xc36184830d06e2))))) (q (q (q (q (w 0xdc60e381ad1ef5 0x812680c6a91a01 0x14f468442058d86 0x3e9659387369f47) (w 0x18627d3cecd0631 0x24a27d4c595098a 0x3eae48a891714de 0x3eb60a381490559)) (q (w 0x24820f8c1d503e1 0x26b27d7c9ad0a66 0x21c47b94fb18a3a 0x36b66d684b29f67) (w 0xba405d81911481 0x111c2074fb58a86 0x2eac6cc4fb78886 0xb644a74bab823a))) (q (q (w 0x14f427c4fb992ee 0x3ef6092806c9f77 0x1a127dfc2131a29 0x126e6af80c30936) (w 0x241a7e0cc1111d9 0x13e2483c2cd06ea 0x1cea7e0c4fd1f82 0x28042d18a139426)) (q (w 0x3f160b885009f87 0x214a7e3c0a11409 0x3f261098fbf1412 0x25827e5c0bd1619) (w 0x21727e6c97514de 0xe2472b800d0012 0xe142ee874a9f9f 0x3f4e05d8e669fa3)))) (q (q (q (w 0x3ce27a1c3831e85 0x8cc5874f3980a6 0x3f5602986c71b6a 0x200a783c4531e0d) (w 0x14027eacfd5142e 0x300a7ebc5691c92 0x1ca2601c0090ce2 0x23640354fd99d16)) (q (w 0xbbc1e44fdb870e 0x3f7e0c9861e9fbb 0x248c7f0c18301c9 0xc2a7f1c979135e) (w 0x345884fe5851e 0xe2c3a54b119d42 0x3f9e03880730da6 0x260c4a484d11f35))) (q (q (w 0x26d47f089289fd3 0x3be44e34feb92fe 0x3fb600884569df3 0x1e92795c5611e55) (w 0x3fbe148829301aa 0x30327f8c28f1061 0x1fc468e83090d1e 0x15aa606c32514ce)) (q (w 0x21ec5f44ff38ade 0xdac14787c70fe6 0x2e5c7994ff5864a 0x3f563538fd49fef) (w 0x27fa7d9c4511f65 0x3d462288ff71ea2 0xe1c2428f2b1e05 0x3922242cb330daa)))))) (q (q (q (q (q (w 0x3c0e2b4850102de 0x3fe641b832900ed 0x1627fdc4730ad9 0xc947f24ffd8886) (w 0x3a827f2c97712c6 0x187c7ffc165027e 0x3b147bf50018ad2 0x3cd40345003932e)) (q (w 0xe0c3a550058712 0x2cf44de50078daa 0x134414787aea013 0xf02805c96b133e) (w 0x112c511500d84f2 0x3fc671f8ff09447 0x41a744c2e31d11 0xd92083c16902e6))) (q (q (w 0x21c21b2ca110466 0x11cc2b4500f88a2 0x25e04b8a490ada 0x29267488da30ac9) (w 0x25725d7c6db175d 0x1b8a808c9630cc6 0x322a809c07100de 0xdb442d50158c4a)) (q (w 0x2dee3a98b7aa02f 0xe7412381570fa1 0x2fe45e141578736 0x165c3a8838e848f) (w 0x8f40a180588fa3 0x39be0388e6e9787 0x25844ad8fe11229 0x406e334897aa033)))) (q (q (q (w 0x24f280ec13f0335 0x115a80fc97b167a 0xdb430150218942 0x180e14783251a3a) (w 0x30026b9c5831ae5 0x3f1a811c383070a 0x36cc2b64fc78152 0xb0c4aa4db38aca)) (q (w 0x404e8098fd08587 0x36ca812ce912001 0x199c49b5027893a 0x40ae0d58036a053) (w 0x3dfa63cc28f18f1 0x2cf27bfcb1b1522 0x24f47f8897b0fd2 0x16542b2502d8caa))) (q (q (w 0x197c4c8502f8896 0x8dc11c82b08cbf 0x26841f28990a063 0x3eb67d683c4a067) (w 0x24aa00ac00b0029 0x1af281ac9a11046 0x195471f50378902 0x250c44889589c7f)) (q (w 0x19644c848919c96 0x40ee32c895ca073 0x33a26f3c5031bcd 0x376c39d486390c6) (w 0x386c50b8ddc99d3 0x196c49b4ddb8ec2 0x40fe32d892ea07b 0x376c3b282e7121d))))) (q (q (q (q (w 0x410661b84ec921f 0x15b2821c1430ad1 0x407a810c0112042 0x26ec4a9897b14c6) (w 0x261280fc93d12ce 0x103c2165029a052 0x411e23c8704a08b 0xf2a824cb970b7a)) (q (w 0x411a825c1510296 0x412c2de50478902 0x58413f85bda08e 0xa3c630504b8c96) (w 0x3b9c5378625209b 0x25b4827c9d51302 0x4102829c9c120a3 0x41564c8862507ca))) (q (q (w 0x413c4e050579dce 0x15bc8259052a0b3 0x414e32c8918a097 0x1dbc4b6856f20b1) (w 0x19644b7504ba096 0x1c2c51582aca0b3 0x39240b783c49457 0x31282dc2ad01ea)) (q (w 0x1b9a82ec0950282 0x110c37d870504ae 0x112c23a84c720bf 0x152c82e82ad1bd6) (w 0x11d4237905ea0c3 0x418482d8deb0896 0xb9c39185690aca 0x160c4d0505b8ede)))) (q (q (q (w 0x35ec82b89a0a0bf 0x2a3c11e81f2a0af 0xf240a1816f06ce 0x9fc5b08ac70796) (w 0x144482b81610a8e 0x275282bc76f0e46 0x159482b9061a0be 0x2704825905b0ad2)) (q (w 0x12e2325c64b136e 0x192c828504b9032 0x2f0a325c9d520be 0x417415682af1cba) (w 0x26dc32589c09787 0x2cf2325c9c118de 0x192a72ec28f0f2e 0x1894816464b8e1e))) (q (q (w 0x40ee81d8962a0a3 0xa843ed86591fd1 0x3a2c3129053014e 0xb0416289169d17) (w 0x1c3c4ac8e8b1fd3 0x1c8c2a285411af6 0x15bc8274e8b8eda 0x3a2c3878bc30ad2)) (q (w 0x3a2e3b687230a8a 0xc24315809f02ad 0x13c457d8fe5044e 0x1fc441888010b1a) (w 0x17f47bf8a4714ce 0x134451483e50fd2 0xc941b682cb051e 0x3a2c4bb8921130e))))))) (q (q (q (q (q (q (w 0x15042a28b370a22 0x154c325876d0e46 0x24ac1fc8c78813f 0xf2263ccee71322) (w 0x98412f87030c26 0x7e40fd81ab03c2 0xf4564861384fe 0x1db439185450a82)) (q (w 0xf43098acb0c96 0x1db439185450a82 0x8fc5c34acb8c96 0x6ac6df81c90796) (w 0x2e1e13f81f903f6 0x150481d8acb013d 0x27e325876d0e46 0x1fa2565c541166d))) (q (q (w 0x299648d8a2914ca 0x2992745c2f51ca1 0x2cdc26586190ade 0x1db4764828f1d16) (w 0x2b2c4b88325057e 0x2b22532c99712be 0x265c5328d7d05e2 0x18946474a658eda)) (q (w 0x18943878c789597 0x2cde32585410a8a 0x1c1438186ab0dcd 0x1c40378d8d1d17) (w 0x18640a58e91032e 0x36363b684cb0c42 0x31e6312870f18f2 0x10cc21883d91d3d)))) (q (q (q (w 0x2b0430c80fb1d3f 0x24ca7bfc76d0996 0x20c43f48f7f0cb2 0x31e417682f51af6) (w 0x24ce3128a6509a2 0x24ca63cc70f1b19 0x24ce325809f166e 0x24cc59bc70f1381)) (q (w 0x291c53889449267 0x2d34497882905d6 0x14641f283f90cce 0x25742a08c788a33) (w 0x14664b189150a32 0x3dfc497867312b9 0x38ec28c854505ea 0x192c04f8a651266))) (q (q (w 0x35f41788acc8a33 0x192c3b6809f0a32 0x273a28ccbad013f 0x21ec7ec86678d3e) (w 0x19ce2688d7b0f8e 0x10a41ee849d081d 0x15a42b6860d06c6 0x1c8c3ab86731786)) (q (w 0x192c2a08519013e 0x19ce38786728eaf 0x27c33982eb2059 0x18943ab86250a32) (w 0xa3c1658b008a33 0x1d5e43d85fd0ce7 0x248434f83250e52 0x27c28c89bb12ee))))) (q (q (q (q (w 0xbb432a901e8a33 0x150404f872305ea 0x10ca497c5190c96 0x150401f8b3f0c2e) (w 0x15942b483631c3e 0x185c3068e9e8c2f 0x24bc828803f0c2f 0x14643258541013e)) (q (w 0xfc30b8722925f 0x1504135893905ea 0x1a7c68e88810f22 0x146449789bb12ee) (w 0x358a135c09f0c96 0x9ac6a4826b013e 0x9ae04f8d6f013e 0x22443f2888d1279))) (q (q (w 0x1c3c71f89590e1a 0xafc17382f11af6 0x1dc404f85410e46 0x358c312864b04d6) (w 0x15145e3426b813e 0x9ac59b45198ee2 0x363204fc09f1ade 0x1db42a087231efe)) (q (w 0x35444df8d5304d7 0x27c4df864b0e1e 0x1dc46be8d508c2f 0x26fc32586171aa6) (w 0x29fc339409f813e 0x54c0b4819c8c2f 0x21ec2e38de68c97 0xa247778c2114a6)))) (q (q (q (w 0x19d4345488d8582 0xb2c48948919d86 0xbd4391492f9fd2 0x24f62a28aa89267) (w 0x362a2a2c5451265 0x13745824a658a8e 0x2aa682c897694e3 0x2c0615f903512b1)) (q (w 0x8f4373826103e6 0x1ce437e8ba50642 0x168c50b8a9304f6 0x1d841c74b058ade) (w 0x2d345828160969b 0x35ec3878ddb0ec2 0x1332582c09f1bb6 0x26b25e1c705174a))) (q (q (w 0x2dc40b04bc7a07a 0x1ce411c8bc29843 0x16842d18a171526 0x2c145a68c2118f3) (w 0x2c1604f87610e1e 0x2c4c39b90431525 0x27c3b08b050b2e 0x1c8c21381fa960b)) (q (w 0x15bc0b087051602 0x31e411c823d0642 0x285c6ed8d7b0b2e 0x1d8469486a70e72) (w 0x158c04c80209603 0x3c407b868b0362 0x151c0ef8723085e 0x8f47528b0116e2)))))) (q (q (q (q (q (w 0x2e9420786fd0d96 0x28242cb8c790472 0x1ce46948a170466 0x2c14078c6a70ec2) (w 0x19ca04fc70f013e 0x2604773828f0f2e 0x20c207bc96d1256 0x27c62f4b01965e)) (q (w 0x197c4e7409f8e1e 0x2c162cb838e8cbf 0x25da589cc611ddd 0x299c56f4b4d8cae) (w 0x24244708a049843 0xff42f585069a93 0x1e6c3ea8a0b0496 0xb540dd81b717ae))) (q (q (w 0x2845ef8a8d09a2 0x160414483230542 0x2f7c0508d491d1a 0x22cc37482a1151a) (w 0x1ff4191890911c2 0x20c44148f9b0fb6 0x18b44aa828909a2 0x255473289bd138a)) (q (w 0x195c4dc42d5813e 0x2f5e32b89c0951b 0x26fc5efc65d1399 0x354604f89de9a93) (w 0x354e2e4817d0be9 0x1e603c807b0741 0x14203dc2ef19d5 0x33ae144858318c2)))) (q (q (q (w 0x33823f5c2410fd5 0x59467943db87b6 0x1d263a48e0899c3 0x369263dc46118f5) (w 0xa647324cf380e6 0x1186230848e9b17 0x1f42247c59d09f1 0x1d7480347d18ba6)) (q (w 0x24be1ca892e9b4b 0x33726f3c30118d9 0x146c66243af875e 0x337673c884a998b) (w 0x3b42704c6b31cc5 0x1b747ed4e3b823a 0x145628a8f0c9cc7 0x3f2a472c05311c9))) (q (q (w 0xb646564e658b3e 0x34de1448d36995b 0x3bd258cc5711631 0x15c7874e7989ee) (w 0x3a7e1be8f1a9d1b 0x3d42752c74f1fcd 0x18246c24ed18bb6 0x361602b8dbc8c13)) (q (w 0x37ca6bec76f1af9 0x147453d47358e6a 0x32260068c8894f7 0x1df263cc59718f1) (w 0xb3409845278a4e 0x1df66e3812a8263 0x218a61ec2891879 0x14f475e48638582))))) (q (q (q (q (w 0x363e0928d8e9b7b 0x2e1a5d5cbab00b1 0x2efc09a4b878ee6 0x386c5a48ddc826b) (w 0x1cd42674bbf8ece 0x1df6007877c8e6b 0x36f261ec2991879 0x3f5416a4dbd807e)) (q (w 0x25f44eb89b3133a 0x354404f896913a6 0x33ac04f829913a2 0x26cc4ce84d112d2) (w 0x2b444e542d5813e 0x26cc2688ceb13a2 0x371e05484ee9aa3 0x35466a886e913bd))) (q (q (w 0x13ba6f9c1890791 0x2a5275ec0a90b0a 0x354416a4a95898e 0x189404f899d12d2) (w 0x1d2a16ac09f137a 0x274c363875b1fea 0xb544e58695138a 0xa243d788750e52)) (q (w 0x25a4191899d09a2 0x1ebc43a89f9013e 0x25a44e8828909a2 0x27c4be809f133a) (w 0x150c2658b629aa3 0x26f43128d5096c7 0x150c4934d51813e 0x1f6c2658add0c32)))) (q (q (q (w 0x1d9c32c87af131a 0x165c191828909a2 0x25f44ce89bd13be 0xb546a8809f12d2) (w 0x354604f89bd0c4a 0x29c2c486410549 0x19644c68f63124e 0x1ebc3ed881d0ee6)) (q (w 0xca44ee899d09a2 0xa9614489bd13a2 0xa942c4cad113bd 0x354416a809f12d2) (w 0xb561de8704854b 0x27c4de86250549 0x134467589b6854b 0x40fa1dec70f1342))) (q (q (w 0x1d5442f895d16e2 0x25842df8c73122a 0x257c4ad8eeb12da 0x2d741dec725077a) (w 0x26c443a89f88c83 0x13441448ceb0f5e 0xef432082891aee 0xe6a1dec3bd1c96)) (q (w 0x21438182670582 0x50c2b5849f0dce 0x1cdc39d83231526 0x3c4463c8aa90ffa) (w 0x1d845b88de701e2 0x178c0b080f713aa 0xa941de85bf0e1e 0x3de387896c81e3)))))))))) (q (q (q (q (q (q (w 0x6dc5e540f181e2 0xef616088890542 0x2fc2320c00b10b9 0x2cfa3aac48d17ea) (w 0x237c2f2817502d6 0x31ba3fec547007e 0x3c6078885d8e1e 0x1906004800d0c81)) (q (w 0x33aa4adcb251255 0x12324fcc9d509a2 0x27e448f89b50652 0x2aa6638892a93f3) (w 0x16fc38789f91341 0x5dc6f949f995a2 0x58413f8ba70bca 0x2f2e179876f0e1e))) (q (q (w 0xbce17985471931 0x27e607b8bcb13f1 0x20a44ad4bcb96ba 0xa242688e2b1062) (w 0x5843fe899097eb 0x2fd441888290a2a 0x134438785bf0512 0x3c44fc8e4b1796)) (q (w 0x1bf2078cb37054a 0x2e0a042c703010a 0x9fc5d385e502ee 0x2cda4fcc76f05e2) (w 0x1bf2078c0f10c4a 0x132c55b4b8384ea 0x1a3c4c886670eda 0x21d428a8fd91c16)))) (q (q (q (w 0x275440387af1012 0x2ade26882890532 0x2b764c08add1255 0x26825e5c0e30e45) (w 0x36a47284ab7956e 0x2e1c6d44bf58a82 0xf45648b8785e2 0x2d765ae8bf50a32)) (q (w 0x132c67682d51931 0x1a3c4c887710a82 0x21d40288d330ade 0xa2426886590f5e) (w 0xb560208d0680a3 0x2fd62a084cb1b52 0xa6455b805116b9 0x21d43338d3280a3))) (q (q (w 0x199e1448e3f0f5e 0x134459183f91321 0x199a55bcbfd0512 0x17442e985bf00a2) (w 0x3c42e989d50baa 0x15042e74051854a 0xa245328adc8ccf 0x260459e894295bb)) (q (w 0xbde17b872296bb 0x1f6c3f78add16b9 0x268414487af0e1a 0x268455b89a109a2) (w 0xa641af8149029a 0x1cdc39d82410642 0x1c8a55bc7630b2e 0x358c2a086230766))))) (q (q (q (q (w 0x2adc5688a4f08f6 0x165c3b187370e76 0x3c42e985bf00a2 0x3c42e9896d054a) (w 0x3c42e989c1054a 0x18944e04051854a 0x1c8a55bc5d30767 0x2adc0284add85e2)) (q (w 0x355a028c2a501e2 0x22cc2df8d8b06da 0x25f414488e11212 0x26cc4b482a5137a) (w 0x2742078c051133a 0x3c42c484d119d6 0x1444d98969133a 0x3c602889bd0c4a))) (q (q (w 0xa9407885d313a5 0x38a439340f180a2 0x160c82742a59a3a 0x256255bc9d5136e) (w 0x2ade3878ab71bb6 0x282c0c187b10155 0xa5c14a8c230bea 0x34f458a802d079e)) (q (w 0x2ac43e3884514ea 0x29bc43d887f1042 0xf3e289858309a2 0x299c4188b2b1455) (w 0x1fb43394b2b948e 0x2adc42e47ed964a 0x2cdc07b80f11746 0x2ade387895890bb)))) (q (q (q (w 0x243a5aec28f1b95 0x27e4728490f9b56 0x256a638c70f013e 0x160c395887b1562) (w 0x21cc48f4c7389a2 0x2b82639c4d118e6 0x160c07f872b0136 0x31cc17990290086)) (q (w 0x1dbc391851109a2 0x275413f809f0b7e 0x5ac1e283c90642 0xb9c04f817702ea) (w 0x31c43b7870f121e 0xc847d6805882d7 0x144467b8c7308fe 0x2b841798ac895c3))) (q (q (w 0x1c8c5d386fb04fa 0x1dbc17385bf13f2 0x179425384990946 0x27c38785e30726) (w 0x1c3c4ea8c7102d6 0x27e481f416b921e 0x31bc387809f02d6 0x189459b8ab70e1e)) (q (w 0x5ae59b885d01e2 0x12660c181810155 0x1ecc32a84b90bf6 0xf8c3bf8785102e) (w 0x2c5414b829507ca 0x2f844228d3d16ee 0x171c43d887f1042 0x22cc1e7858314de)))))) (q (q (q (q (q (w 0x13444d989bd11c2 0x26744b489d712fa 0x200a2f1c0f102d6 0x1d3c70d8a1719d2) (w 0x19cc3f380e4902f 0x277a3f3c1830596 0x25542f189d1102e 0x7822f1c16b01e2)) (q (w 0x94e0fd81f704a6 0x5ac4de86250bc5 0x17ca2f1c16b13a6 0x2dd4216817b0956) (w 0xfdc49380c9007e 0x20a4591887317ca 0x41041f088311082 0x1ebc40e84ef0136))) (q (q (w 0x272a2f9c4d1051e 0x21764e889b31aea 0x16f426385bf1711 0xb8c13f8e890be6) (w 0x1ebc40e84ef0136 0x27442c184d1051e 0x24fa2f9c99d1366 0x1d742f9890f8cb6)) (q (w 0x41041f2898d10ba 0x13444d989d10b06 0x16241478625133a 0x3c44aa8969137a) (w 0x274c2f1816b13ae 0x174c4ac416b82d6 0x318439445e3813e 0x1c8c67c8d068be7)))) (q (q (q (w 0x21763b685410996 0x18945ae4ac99662 0x16fc2688bfd1322 0x27c2e8885d0ba6) (w 0x270404f85d11592 0x174c62f809f0ba6 0x86c0344ac9813e 0xa1c6b84ae188a6)) (q (w 0x275445885831663 0x2cde4d089b71dce 0x2d762288f791fed 0x2e2643d82870f8d) (w 0x26dc2c18ee715be 0x3f1c14f4be19342 0x26043128be097fb 0x1f7c1de4be19382))) (q (q (w 0x1c3c5f089d498e3 0x1ce25f0c70f12b2 0x16842d18dd11526 0x2f843b08c7399de) (w 0x3f3a5f0c71702d6 0x114c3464c79870e 0x326636e82191cc6 0x216a674c4531e45)) (q (w 0x4012675c3870712 0x3bec03785dd19d2 0x49450a4cf78246 0xe2467b4a159932) (w 0x33e63878c5e9933 0x3d0439c4be197c2 0x32a44ea4d518e6e 0x35d6631821e9953))))) (q (q (q (q (w 0x33f402c811d1e4d 0x2a743568baa9aef 0x372e0e28dab942e 0x71c11f8e971729) (w 0x1c741554dcb9b96 0xd2c6d68dcb1be7 0x3b0c74a8d5c9b5b 0x242e229890b1e7a)) (q (w 0x34643e288bd0bc9 0x242c35e903708fe 0x3df415648bd88a6 0x3cd42b6830f0896) (w 0x28d2187c1251bd2 0x33f235ec6bd206e 0x179477b8b990896 0x1af47bd830f1972))) (q (q (w 0x71445e8883024a 0x242e38b816b05d6 0x8fc11e8e97062d 0x5ac48581c71a62) (w 0x32e477b490b8e2e 0x220c09286bd0ada 0x33f41a3844b117a 0x28d651180588d7b)) (q (w 0x1a46cd86e5016a 0x8641c888bd00e2 0x417418e83190426 0x1af415582b105da) (w 0x5ac5f08dad1216 0x3a5c1b846bd8e2e 0xc7408e8a011de2 0x3c1a58d031bbe)))) (q (q (q (w 0x22ac6f448bd8436 0x366481b84751472 0x86c0e081c306e2 0x5ac5f086bd117a) (w 0x21846aa43718e2e 0xc84157809b1436 0x2eb43478e3705d6 0x97c13086b690c3)) (q (w 0x3cec0d8886103be 0x1af410d88bd06e2 0x77e38b816b17c2 0x2e5403580690721) (w 0xdc61a58dab1f7e 0x34c40e3823d1a29 0x26445b856c8d7b 0x49467e82a70896))) (w 0x2c72b8cf690c3 0x8ab942a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,30830375736082308503060484),(1,9445872493556225515707),(2,309512516130751096919064748057),(3,1541621604640814286542195166150660),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,8855365003568129228912),(11,106663500726277),(16,106663500726409),(17,7969952814327376576658),(18,12080996517),(19,121510263562434),(20,106663500726279),(21,145140367032329),(22,188022394601479),(23,255039224581416696507137130500),(25,106663500726289),(26,106663500767378),(27,106663836401810),(28,109414427410578),(30,13423018121),(32,11275534473),(33,13423149193),(34,131954281685163),(38,15089778950057228369924),(39,8781708647608557986005),(40,75264118759689451629117493),(44,13691617436),(49,14942214005766452543494),(50,229256563884124),(51,2892119),(52,106663500832914),(53,106664373272722),(54,113812473921682),(58,9334926305739763105938),(59,927843789497942074),(60,1441187618913452049),(61,7416460409127688241305),(63,14966513810),(64,1153060609002537121),(65,873790697559441448),(66,77380144857959665627627696),(67,36573400640615597048528916),(73,106663500767381),(75,8634076146023695310995),(79,9187514498682141180090),(85,10182836931263069331474),(86,10182981046451145187346),(87,10182981059645553156114),(97,1080987069898670284),(98,954848893111279762),(99,954862087519248530),(102,1540281106044280857),(108,10201784466),(109,10604445847),(110,10604437650),(113,16711622709),(114,10330573028833030774804),(120,8486488678785503658037),(123,16711630906),(131,7969853728537095381128),(132,7969822190145497145480),(152,309521583996748924420970643460),(153,841895944026637555944877654045),(154,32154429949899951024901591935461058236787495845892),(155,13909408017268712341533),(157,106389051217824414873919509),(171,29231214808626033813761762493379106538569716686866),(173,84628054283738580041015304),(176,2080936),(179,554662426678488025538321612936),(181,8486511200633676578936),(184,990912328102264981),(191,126457663250629),(194,193137990638882247014594314246),(203,864779649745649816),(204,1008894837821505688),(205,1008911880453079196),(206,1008911880453079192),(207,1008911880453062808),(209,11363464596172608692259),(211,11806208974138999431207),(212,126034132481866612198375459),(215,102266125508775),(222,1541591888941272553707278082113540),(227,94569275629730),(228,98967590576290),(233,10847144907794660253730),(237,8523323606392395554974),(238,126455112851618),(239,5152348606011308589602969858244800),(240,126455515504802),(248,58337459986447837324140680),(255,38365611197765780921311502653806152128594427559940),(258,151103151426616674620679737151574912401412),(259,136355549446196),(272,1053946229137195179),(275,114859537981652103437107245),(276,792374714829109685930913316909),(277,11806208971939237896224),(291,222852178285380721557119303684),(292,3121473),(293,6491123774564741343056225133461536),(297,8486331029157569642632),(308,96718677764131257546375213),(309,5152348606313355554546792407834816),(310,11216124826914795126824),(320,864788446912544936),(321,1080961229026295973),(322,1121502422638174372),(338,114856217869494648656535611),(345,66800678647564632935727268),(353,1116991671687913513),(362,69521204558143005752885400),(365,864790095776915513),(377,1121528811856863385),(379,77380439906768059247165592),(390,52177918696915032112346196160568066066),(391,41875448783193281170263338421564301459),(392,71335294317890092899213499),(393,8191340768108928786603),(403,11363460092572981239833),(406,1711436584387567645),(414,1080970574069645433),(432,1135012671898730676),(433,14228742341),(434,76171108344352201986490524),(440,5152358508019875140169342958084258),(443,14462598669197799194630),(454,139650863194298),(455,1153060607727730907),(468,68010268680583499793031353),(469,139651869827258),(471,9334921801040624099485),(472,869294245764432020),(473,17047535715),(478,3434429106416450869538842444045957745015308292),(487,309514632083017362537793937460),(489,569483248557709473859642834972),(490,3652793136153727483908),(491,210471871788584133279982231574),(493,119860593516741),(502,990910679573176515),(504,8302025742198999892116),(505,954871434978828435),(506,116561924391109),(512,139103993340097),(517,113263121064130),(518,126457663258823),(519,126457663250626),(521,12618117935304666660889),(533,65289853509026811628535944),(539,1540284404176830489),(560,1486240109874995269),(562,12986944728738331992096),(565,72846082666532455566549145),(566,129661279064764051601571908),(578,5172628540037113112642078031437944),(579,12175328514744127152194),(581,58492846981491014125376546817803092000),(582,423385098243973145),(583,1139531116745236676),(585,1540279456575905814),(588,83419460514522278003908626),(589,8855500134100294574284),(599,77380144799411771899814089),(601,1153060608600146101),(602,2292152470062705267505270049783812),(604,12396716465226540220488),(614,1008921229322191048),(615,1139547610761666747),(618,14351949740946371952644),(619,229254751756307),(629,762599174861357561160967536676),(642,125731753624163095194943513),(646,1540282755513368601),(647,231453775061042),(650,1540287703718469705),(652,136904298733721),(659,34155954870293305429237833),(662,1008922878186299481),(664,1135030266232471725),(674,1153058408905384089),(691,990912328102043799),(708,1139547060603412673),(711,1947341606001797778061369811271684),(729,1135030266232520916),(731,1144046262788374758),(734,5192920853160673228727553977942192),(743,77380144799410672119652512),(751,139653010940122),(753,616563661100768456125718102068),(761,4612172461068717097010),(766,3449143),(767,1157548814259364036),(769,563009331411771418),(772,72846451614928575923609761),(777,5192893615155299821884578911821960),(779,176475978817561),(796,126035128795223068785655858),(800,954876382378442836),(805,4543804502870746586786549281783956),(815,139654084493415),(819,77380440019376194557911200),(822,16644964520),(825,170428664864793),(826,102266259726501),(848,1711436585461309485),(858,138554573168874),(859,1071985916682657962),(862,8080516169785152913555),(879,112161730027669),(880,113261375971486),(896,77380661380311125581226160),(902,237501088940082),(922,9335174019113236807867),(932,16040845503),(938,77380586944738410820444185),(939,209461327650841),(940,954869236425367636),(957,12987016787981905911881),(958,9335034398176925941915),(959,14499438098204019703812),(960,1769969080590188548),(961,14647012050793696116740),(962,14794586003383372529668),(963,14794631044877875544068),(964,1540282755714842649),(965,93090424309049696622772249),(966,139101912670389),(967,563010433741979690),(968,3547457),(969,106389051217826615239647257),(971,170980635459634),(972,851279295821291666),(973,14315015698961427202052),(974,2271818057305997054198241195851780),(975,14610163604140780027908),(976,29621708139352918277373974),(977,14942204997467551956996),(978,255037108223340089959562477572),(979,14351918195407746891782),(980,145655974592827369775372087065332959723524),(981,14610172612439680614406),(982,233103042428978),(983,227055728476210),(986,3350805),(989,3514649),(990,3547417),(991,3186971),(992,3219739),(994,120960977551519),(995,231453774987314),(996,77380661348776582005170366),(999,1004412131129745566),(1000,140204712927451),(1006,3416373),(1007,3449141),(1008,138554371817629),(1009,4612100385331395076121),(1010,3547445),(1011,3579064702804949147668),(1013,15906611389),(1014,3468384247708943605785),(1015,3547447),(1016,3416379),(1018,3547451),(1019,1117024662003662994),(1020,3187007),(1021,1035941175671111782),(1022,76775977033006585518301337),(1025,1148557009375559900),(1026,3383643),(1027,235302065684530),(1028,3514711),(1029,136353670299732),(1030,3187019),(1033,3514715),(1034,12433456811741953523718),(1035,1148557009375420597),(1039,74961259993876903796998308),(1040,3449173),(1041,27808430067875769167003673),(1042,959370087072440473),(1043,4464548966684787482649),(1045,1589822351414542361),(1046,3416411),(1048,229254751731762),(1049,927837191354384408),(1050,7342349128574266130488),(1051,927840490963058740),(1053,1711436584052072493),(1054,1035937878478438546),(1058,3514721),(1059,1053948976305422442),(1060,3416421),(1061,999920078253678739),(1062,70730351788226115544768659),(1063,3416427),(1064,3481963),(1065,139650997174418),(1066,1008908583192756275),(1067,67707668191693884584075357),(1068,1135020367473262716),(1069,927847088032825408),(1070,75264524637605817308750005),(1071,463922444840378441),(1072,581898014126464164859405861011),(1073,2398355985748044677158),(1076,959370086870974611),(1077,3800322046149255364649),(1080,130857655943341),(1081,3615985225196059975705),(1083,4612231013361833705528),(1084,1058466322244468931),(1089,1080990367426560146),(1090,828761848514101396),(1091,959367887847751827),(1092,1387144423384981540),(1093,13423149177),(1094,9642768576939755901140474355534653490674853028936525786693636),(1095,1261091464453488645),(1096,1062978718233215141),(1097,1117015864970518580),(1099,136354475475033),(1101,8265015132419829735513),(1102,65289853400927223680278678),(1103,1071986469458288813),(1105,9371954918369550155922),(1107,9150449850655714771001),(1109,77078319217912082282799267),(1110,1004404981955256466),(1112,139653681225837),(1114,126458804101314),(1115,14966522007),(1117,76473450290568017609162921),(1119,1085498367852232860),(1120,8892402629444485013660),(1122,1008928922883293336),(1123,17047027833),(1124,1144037465285173341),(1125,92369178271801),(1126,959372835851509917),(1127,5030616996283986353804802922315836),(1129,72846562344929316084162736),(1130,123156577591385),(1132,1071985916682657955),(1133,11806479192865622130736),(1135,1004421478052601992),(1137,9150593986731625611357),(1138,1085496716369977517),(1140,1396149973305196582),(1142,1053963273782206618),(1143,139653010899039),(1144,792319407653467451461401509913),(1145,2535568624824790168057856701931545),(1146,37782510954696409776357408),(1148,170428463489049),(1149,12987516750764408815633),(1150,1008919577906888800),(1152,7859218298442515480729),(1155,421970241644681269319087081854618965164036),(1159,136350717116519),(1160,98967321780281),(1175,98966247579705),(1177,1153058408301404313),(1182,1153058408905482393),(1184,93096586134132991183880316),(1197,12618716944291878076498),(1223,9298167936027800084552),(1259,136354475966553),(1260,16108011641),(1261,136355548954727),(1262,136355549855864),(1263,16644964582),(1264,105565196853305),(1265,123158725075033),(1266,1080990368634183764),(1267,959377234703327385),(1268,131956428709984),(1269,1080969471806275641),(1270,13873032512901389017176),(1271,3121461),(1272,14462598659850004201478),(1273,1008928924963709084),(1274,4543811930510723900533779375227016),(1275,1711436585125814325),(1276,76775977109568330416005289),(1277,869299194237984922),(1278,1148538865957069002),(1279,1148547112361484495),(1280,139104127639708),(1281,3383607),(1282,210470662604424519479910858758),(1283,1541626551262151142884897198227460),(1284,1062978719374139562),(1285,14351864145614343290884),(1286,14499483139698522718212),(1287,1148557008972775612),(1288,1071985916615409820),(1289,9445872506752915439803),(1290,1148547112294113455),(1291,139103053766828),(1292,2810197),(1293,131956832206944),(1294,864796144299262107),(1295,17114792176),(1296,2089200),(1297,1071985918763294925),(1298,12654903335411828588576),(1299,29319919527920164615495705),(1300,1396149973103820825),(1301,841856053016797495743725871155),(1302,28413003757230016550027289),(1303,37782326334113491792052265),(1304,9334908288042316177562),(1305,140754468577483),(1306,8781708646508911755420),(1307,1630371791967707210),(1308,1071985917487964323),(1309,1540282755714842646),(1310,12618036868861905223759),(1311,1540287703517167695),(1312,65289410679062857581273236),(1313,1387210943570026501),(1314,1711436584387829820),(1315,3416405),(1316,8670983146620136554655),(1317,1866199586675567109017255218135060),(1318,3514709),(1319,139101912703165),(1320,544757999817130445397331189810),(1321,4612100385331395076118),(1322,15436029957),(1323,8892199939422498898056),(1324,9187564022331767832712),(1325,66526359494661),(1326,77380144655277889508679840),(1327,4464508416693539061798),(1328,1148524020402397338),(1329,1400655222199984169),(1330,9187383865151929393300),(1331,3416445),(1332,3121529),(1333,139104395894977),(1334,9445881516151260635312),(1335,1711436584052072507),(1336,1751945887061426180),(1337,77380144857966263972520112),(1338,186922882998277),(1339,77380144655278989221634208),(1340,1144036913785069742),(1341,4464548950739855573017),(1342,3449209),(1343,2629943),(1344,990910679573176521),(1345,1013428677710029001),(1346,3088665),(1347,102265856663610),(1348,11843079942089057124372),(1349,187475121897532),(1350,128658296479850),(1351,113262516822174),(1352,3121493),(1353,139104396091548),(1354,9445872508949925273776),(1355,169882935853116),(1356,1153060608667197621),(1357,986392784549527699),(1358,1139540462862295221),(1359,5152286700545276938076909480935506),(1360,72844901930781155104465056),(1361,869297544769216676),(1362,77380144655278989020307616),(1363,114856808336475333139079270),(1364,12544929967996905627701),(1365,983045),(1366,3383639),(1367,28413151358216850119376916),(1368,3449175),(1369,9445602264933595480097),(1370,206716306915393),(1371,16711581748),(1372,186925097590789),(1373,1693419986854879285),(1374,11363640236558076231700),(1375,1139516820946329748),(1376,77380144799411770624311449),(1377,68010047216050380687458440),(1378,9445881516149314232496),(1379,1153054009651191984),(1380,616563661100768456125718110267),(1381,3800398608442230980633),(1382,15436677288),(1383,16107765928),(1384,139104395944129),(1385,1153060607593291933),(1386,9445818460257039810735),(1387,136354877866025),(1388,1067481769648562348),(1389,1153060609002741948),(1390,1153058408301600937),(1391,1711436584052072501),(1392,71032472490597288967921810),(1393,208915598762076),(1394,12618036868861905223753),(1395,8043739782374401204373),(1396,102762273749971679968665625),(1397,209465085984833),(1398,77380661164111953778835616),(1399,1693419986250801177),(1400,11363739320698083385380),(1401,1441187618846318624),(1402,106389051217824415880847385),(1403,1135043460975624316),(1404,114856439230453770881949798),(1405,208915598762044),(1406,93997229354213564211183624),(1407,11437274092115052609558),(1408,1878129702909657138),(1409,1711436585058926652),(1410,1153060607929073883),(1411,1396151622572638230),(1412,1071986469458370723),(1413,12544200349672429731917),(1414,990909029500002452),(1415,1148557009375559868),(1416,4746633558828223189341617905713308),(1417,475425196777588976188991881266),(1418,1531274456747122708),(1419,126045163792461872479911940),(1420,1585320401255964752),(1421,1531274456747122756),(1422,12544222869869992517705),(1423,128657827389637),(1424,3468402263757861330969),(1425,3615985225196060065842),(1426,1540282755513466905),(1427,1139543212782231701),(1428,3088727),(1429,8458220421365709051710911130804306),(1430,128656686538949),(1431,15705358435),(1432,4612172461069388365877),(1433,9408956492909703970936),(1434,9445881516149381128361),(1435,76776087758507574542745653),(1436,11437274092115052609574),(1437,1396151622572638246),(1438,1396172513696243753),(1439,9187383865151929393302),(1440,14020579443897663463516),(1441,7822248249101095469202),(1442,1531277205794627652),(1443,923343489412317364),(1444,139103322218668),(1445,139103053717676),(1446,126456723087424),(1447,15495828025202067570717),(1448,1153060608599883932),(1449,131957302050973),(1450,126458065264724),(1451,8892402623947866644656),(1452,119860995194963),(1453,954873080286339156),(1454,8892389111500925165755),(1455,208919893876844),(1456,123156108107928),(1457,8892344063958369771673),(1458,11363937476332707291186),(1459,1058450378654703779),(1460,2271830445472209030955562512285702),(1461,1062978720179642575),(1462,7969930299079092674713),(1463,1711436585126076507),(1464,1153058407294771353),(1465,7121298999197035692195),(1466,60755311598650549368701076),(1467,12544222867670566584397),(1468,15436415097),(1469,1148557008972767425),(1470,1396146674166276143),(1471,1544803397839364149),(1472,188574633525308),(1473,9445818464107209547945),(1474,1153054011731583152),(1475,75264524615070225240760456),(1476,209463542431797),(1477,1008926177526521949),(1478,1711436585461702716),(1479,12987449168730841120856),(1480,8744810636617775857818),(1481,1071986469458534605),(1482,1139539911093215405),(1483,132507057873052),(1484,122608164495519),(1485,16107864148),(1486,209465085984824),(1487,116561655308372),(1488,131955623403604),(1489,16711843924),(1490,1153054011597381808),(1491,1153054010724966576),(1492,77378373745326615895974041),(1493,586854611130726402679532593324),(1494,131956832108628),(1495,1148547663123931343),(1496,1153060609002922172),(1497,9335137974922652352688),(1498,65289410679062857581273238),(1499,9298082356639026282652),(1500,96717644530288698296016921),(1501,1540297599323095065),(1502,8633891473697612832933),(1503,139104395993269),(1504,15121510078609214046209153087049875460),(1505,77380144848952466238668976),(1506,17047691432),(1507,126458870956128),(1508,17047691366),(1509,140754200231989),(1510,229255355711538),(1511,123159531028569),(1512,1878059874593038386),(1513,131405465313438),(1514,14647124667723489001476),(1515,17047535737),(1516,120960574455897),(1517,7416419876731041923225),(1518,9445737374571684036767),(1519,1135039055815188583),(1520,75264118782211299802087604),(1521,96717644530287048760139807),(1522,1540282755513491478),(1523,1071986469458256035),(1524,63144699026110621330755484294800957490),(1525,1693419986855043128),(1526,3088699),(1527,136355146301539),(1528,3579091739247865405465),(1529,1148557009375371445),(1530,616566985831266855393280139416),(1531,12544200349672429494291),(1532,10441199443482421362692),(1533,1540282755513016339),(1534,51177002013389432873733359235772841990),(1535,9445818463005819019437),(1536,1117005968963780728),(1537,927837192025522297),(1538,66801121355896757796634760),(1539,1008921229322182856),(1540,208915598319661),(1541,66498779238544706291056787),(1542,1032513932520806920036964327474),(1543,2629947),(1544,98966449619093),(1545,130857723322443),(1546,138549740404857),(1547,11585325427914766245938),(1548,96717644530288698228908057),(1549,72543814291112455550042248),(1550,126456723021888),(1551,1540282755513491526),(1552,1878069770264780853),(1553,106389051217824416216391709),(1554,14056689230934203318292),(1555,4612100385331193749545),(1556,12544200351321898524740),(1557,683372221236001323004608028690),(1558,9777116656828877504516),(1559,8117526766917053014168),(1560,13624737989),(1561,990910679573160136),(1562,1878059875398467634),(1563,187473309876274),(1564,1139534415280119956),(1565,231454378967090),(1566,58033051441885882312204330),(1567,14056842373115293614154),(1568,1540297599323119638),(1569,77380144857966262831554733),(1570,12765570287955625025562),(1571,633898145421887363423929630876),(1572,72846082657525256110481568),(1573,1153054011731607661),(1574,113261375897751),(1575,7969898772232433639577),(1576,1396146674166259734),(1577,64080189725060445274079378),(1578,1540282755513466911),(1579,229253677752355),(1580,633893310309008307953239031960),(1581,7890624882221308542129837755727878),(1582,995398884292640925),(1583,17047617766),(1584,209463542431794),(1585,104466155413658),(1586,17047027815),(1587,17047535784),(1588,1724175665335251888982071854546948),(1589,76169411041232688092774554),(1590,139650863153215),(1591,17047617639),(1592,4694421210133431077035610526450590170103201796),(1593,1153060609002791099),(1594,17046896663),(1595,1751954682080706564),(1596,9408794353975390855252),(1597,1486237360290619461),(1598,8892199939422498881672),(1599,1139543212715417813),(1600,1085497268340482223),(1601,11363487114170745634861),(1602,37783396461460141648576565),(1603,869299194237984938),(1604,1080990368231964830),(1605,544989436686303282),(1606,4612231012812077891640),(1607,3615931167705135464473),(1608,206716306890808),(1609,242662847204281874212022796308),(1610,4464508427689594912790),(1611,37782916629923850497703956),(1612,77078319217912082282799263),(1613,2892087),(1614,4612231004565740724277),(1615,8855310942778535387239),(1616,119989023854011543407607812),(1617,37782326433197631597879346),(1618,170428664815647),(1619,1144045709878091934),(1620,114857324944339654165405749),(1621,14020088499304699224117),(1622,4464548950739855515677),(1623,1148521271623278762),(1624,12544348970109601751060),(1625,1711436583985127484),(1626,1540282755312140313),(1627,12544200349672429731907),(1629,1062978719441445071),(1630,1540284404982284310),(1631,9445818464107209957583),(1632,905331286368460871),(1633,1540284404982284358),(1634,1540287703919845449),(1635,1062978720179380399),(1636,1387139475112747028),(1637,1085496718316322982),(1638,8892389096103936671865),(1639,14020088505352482988085),(1640,1148557009039925468),(1641,9187325324954648723604),(1642,75263786578667493039292573),(1643,1008927823371681944),(1644,8154442768665032343698),(1645,9445602264932790018197),(1646,8117553783566612283539),(1647,851282594758877330),(1648,119857573224594),(1649,64382716206256697879199880),(1650,66498779297111294199693458),(1651,130305551278274),(1652,71032583243129772234465454),(1653,9408767324681045237824),(1654,72846082657525255842046112),(1655,1153060609002799291),(1656,139104395993275),(1657,932356736383549611),(1658,990909029500002451),(1660,16712073446),(1661,995407680587128986),(1662,112162871140533),(1663,918837140670292132),(1664,8892389109850718036131),(1665,1139515171880214698),(1666,9445818464107209695401),(1667,8486475165788941131912),(1668,990910679572979865),(1669,69519728665474378209968264),(1670,990912328102273171),(1671,14056711752231344865312),(1672,14462751801482010001480),(1673,93091900089109639502118932),(1674,986391685037899923),(1675,1148557008301629628),(1676,1058467972988494019),(1677,1035937873578999897),(1678,1711436585125814331),(1679,7708172375834577044036901709504594),(1680,206716306890817),(1681,1711436583582212125),(1682,1711436583582310429),(1683,11363757335096391540756),(1684,1153060609002922204),(1685,6789212563826609037448),(1686,1711436585058967643),(1687,1396146674367512598),(1688,11476992165),(1689,1711436585125765173),(1690,959366237774971033),(1691,4612172439626495467540),(1692,810737553594581141),(1693,1387177409069359140),(1694,1531292599292960836),(1695,1396148323836280854),(1696,12618009843965203439686),(1697,1153060607593291963),(1698,959351393294139539),(1699,972891332455989384),(1700,1135039062928752761),(1701,7969948313477736579208),(1702,69521204576157404262580360),(1703,138553901514876),(1704,1153060608667246779),(1705,12986944727638820266015),(1707,140212620182001502139912407818019291578372),(1708,9298023808193998979221),(1709,4543794602070552273357612181078166),(1711,131956429430987),(1712,9298167940976408666268),(1713,16107765863),(1714,11806479210458210852889),(1715,792349332072929287970629853236),(1716,102265051635863),(1717,986399931912011934),(1718,8191340768108593004690),(1719,131956831895610),(1720,4612172461069388365874),(1721,4612172461069723934770),(1722,70729171052472615656767642),(1723,70730241040197231972810914),(1724,1053963822665654466),(1725,12483723315),(1726,75264524615086170307109057),(1727,9445818464107209695407),(1728,15385584476995955048555),(1729,8523224523902394065032),(1730,1153060604975882388),(1731,873787398823288983),(1732,123159329726664),(1733,136352327213109),(1734,2832533601498501278054197439216567453042024600),(1735,623988883263422019092392083603),(1736,77379554481075716529324191),(1737,126455917781044),(1738,113945870671121725149085725),(1739,229255355711547),(1741,120960977461407),(1742,1711436585126027349),(1743,864779649745617045),(1744,72846525401904322818277536),(1745,8670983144969795371167),(1746,1148550411030372527),(1747,119860459299015),(1748,1121528812863496361),(1751,846820508370924167308899942482),(1752,123709890928812),(1753,999919527357005975),(1754,1139541563380416668),(1755,1711436585058967637),(1756,1445724207110955067),(1757,1067456477927940244),(1758,4543787174429467893747834472808596),(1759,103915929772194),(1760,121510733455532),(1761,1071983718733037726),(1762,1085494517682479270),(1763,102762089264516544363667485),(1764,569500778867573644611941629976),(1766,1148557009375428795),(1767,1139532216055341243),(1768,139101912670395),(1769,112163139592379),(1770,65893504672012992762839186),(1771,1148557009039925461),(1772,8781713157804248031390),(1773,1139547611097424053),(1774,1153060609002799285),(1775,1121499673456353443),(1776,8892398125847408255189),(1777,1153060609002741941),(1778,105563317805113),(1779,139650862145595),(1780,8670969634721742938284),(1781,112163139592373),(1782,76473450488743443375235225),(1783,76473450412163558012264601),(1784,633900563900765432433706762409),(1785,1157562006049824932),(1786,1067459227311104173),(1787,8892402629995650212009),(1788,5030592242923662081461603888447636),(1789,1013427025690697876),(1790,3121433),(1791,1878069771338784859),(1792,864795043109781656),(1793,9408924972110560370878),(1794,1153054011731345489),(1795,77380144857950868594868392),(1796,9335137999663073337517),(1797,139651802579102),(1798,96718677547956825762471968),(1799,9445818463005819003055),(1800,96718529974004236287385648),(1801,7822356347589263671432),(1802,6936804533563641110676),(1803,1540297599524495430),(1804,923348437818695816),(1805,1153060609002479789),(1806,9298194960917522522197),(1807,1269911),(1808,1144019871287533726),(1809,72846562340426815028764842),(1810,8892402629446632571036),(1811,138554572243065),(1813,123159530635353),(1814,64080005230591513344573586),(1815,139654621560921),(1816,12544930007587377619012),(1817,139653010849881),(1818,139654084739272),(1819,1121499673456353444),(1820,959372836119945369),(1821,8080547696631610581147),(1822,1053968770869780564),(1824,6490940593293536096501609198829630),(1825,534854176828936405283429826696),(1826,8486285993711320203427),(1827,136354475868249),(1828,102265185853589),(1830,139652204798041),(1831,129758144225455),(1832,116559507677268),(1833,126458065649748),(1834,17047617657),(1835,1148531167496462499),(1836,986400481130938523),(1837,1135033563357347961),(1838,3800470677031989239849),(1839,17047535816),(1840,17047683312),(1842,986405429872664729),(1843,846776247090618516),(1844,136355549495354),(1845,139650057314361),(1846,1053953926456688786),(1847,113812339941562),(1848,11584848046354197815322),(1849,777501304935034428973220593690),(1850,918840439003709588),(1851,116561655308377),(1852,8634062631925674623125),(1853,70730351792736861527957666),(1854,918837140468826260),(1855,995400533492850834),(1856,544989436686327864),(1857,1053962722549948575),(1858,1135030259722166361),(1859,121508182917277),(1860,918840439003750548),(1861,5192925804921051672627443257426093),(1862,855786745685713044),(1863,138552693194835),(1864,123709890977964),(1865,114857103286218826661691484),(1868,11438116331772267429950),(1869,1053934679902470247),(1870,71939388288306286689861830),(1871,9445854468161928601775),(1872,7600896323567142273179),(1873,9408924974858399916207),(1874,77078356138423476800716986),(1875,109961364316249),(1876,6863004037123065208978),(1877,589330793994154389098380648603),(1878,1062978718233108643),(1879,69519913132917314731442339),(1880,72846082657525255842046111),(1881,131407344656581),(1882,139651399491673),(1883,846777897163530409),(1884,138553901154425),(1885,9408902456310238666908),(1886,102762273731957281459183645),(1887,779216205366214819),(1888,1035941175671111801),(1890,9298194964216057405525),(1891,74960485181075215703277716),(1892,954868679756472379),(1893,1080969471201894459),(1894,633893007081312119729128022171),(1895,1139540462862434485),(1896,1148550411903000783),(1897,3615985225196060065851),(1898,9445881516151193452734),(1899,864793395117137981),(1900,116558434082905),(1901,136353670168665),(1902,1058469622255935695),(1903,9298010295745849467036),(1904,1144019870548959289),(1905,8707732500335073534116),(1906,990910679572783257),(1907,17047388243),(1908,940909390341817856168337170491),(1909,9298167936026860560442),(1910,1013430876733087897),(1911,14020390289414376366172),(1912,75263454537274165730443410),(1913,1035933474257100859),(1916,9298212978621948969053),(1917,1058450378587398298),(1918,842268249215500451),(1919,8191345281054807646380),(1920,71938096822548198619160739),(1921,67103500542409780936302778),(1922,71938207566063035659657379),(1923,1062978719441445059),(1924,105564391546937),(1925,136354878521464),(1929,136353669906515),(1930,138554169589859),(1931,77380144655278989490118816),(1932,128656283598954),(1934,855786745148760218),(1935,9150449850652828827709),(1936,14020579464784290562140),(1937,67103463590368790980288686),(1938,9298023808193998921884),(1940,995415928467857573),(1941,8228243272802927886523),(1942,74961665948361060144152757),(1943,170159296362317815635686259600300856885252),(1944,1711436584051974189),(1945,1085497268340744399),(1946,9298158932676165722259),(1947,8191345281054673428652),(1948,986405429537317021),(1951,4827755765672994872631162500858019),(1953,9408924951216685138086),(1954,8265096218102433816648),(1955,623987975572856566946932818075),(1956,5030587293279604838703310507982968),(1957,69521536653583375001239576),(1958,954862085169905721),(1959,900818889641361465),(1961,1117015866045014105),(1962,1013430877135560858),(1963,990909029164687507),(1964,8080597253820570157202),(1965,77380144799411771832705225),(1966,229254751731765),(1967,105563922063512),(1968,9335137998564702781628),(1970,8892344075503443386521),(1971,9335110969269954240684),(1972,8670956115124821655739),(1973,5192893616666457123424463413010607),(1974,927837192025522216),(1975,8892389109851255054537),(1976,8670956115124821647541),(1977,8670969634171584471212),(1978,74961001743963471893184632),(1979,8892389092256921264297),(1984,1071985918628880557),(1985,77379554359467530467483801),(1986,71335294173751263377039523),(1987,114856217842503288603017308),(1988,72846082535912671397879968),(1989,8892393622247377756318),(1990,8633913994991197044797),(1991,842274297536159913),(1992,9150418326008145838104),(1993,8670956115125022998715),(1994,77378779596215884910551200),(1995,1153060609002791125),(1996,855787295844196525),(1997,1860040527677186101),(1998,846779546028302490),(1999,42207877511264290032471647141129314462),(2000,8892389109847899226268),(2001,990909029500231833),(2002,9445872508950931808405),(2003,633893007081312119729866277033),(2004,77379554490088964776108233),(2005,114857250887196314448920600),(2007,8486511163793929453657),(2008,1035951067718533209),(2009,71939757236704607479652539),(2010,8301940156211544694937),(2011,1035948324577435847),(2012,8486367063999016386617),(2013,990909029500354713),(2014,8080606256072827879579),(2015,8670956106328527184019),(2016,70730278001255318868623512),(2017,9445872506752915431611),(2018,8117553797862142804154),(2019,25692219556204164505796614),(2020,628944875251286549098589954210),(2022,114856217869528184902123612),(2024,9445881514500852031647),(2025,846776247090651289),(2026,1148557009375551707),(2027,67103500542409780936261790),(2028,14020390286112150356027),(2030,77378373754329416634466457),(2031,77379554490089513994952861),(2032,84628386437726846977253396),(2033,5679654112667783409422844784214036),(2035,77380661380303428932599994),(2037,5679698678509197683122636757336084),(2038,1053955576194228371),(2039,31132459522444039311982596),(2040,15385665537940084506683),(2041,120410080493661),(2043,1085496717511090332),(2044,62266542709692423493099581),(2045,999920628009640090),(2046,986402131472122012),(2047,927843789497966747),(2048,5192853998656006592061233763401902),(2049,7707939640688934316813390674108518),(2050,631425590553520425547173478559),(2052,93700901641088210332770345),(2053,15238145628550902808674),(2054,58337681405931763935813792),(2055,1071985918628978861),(2056,1035937877941231674),(2057,633902377990606257510164209823),(2058,544992185465372722),(2059,7600923345164905734203),(2060,5679629344195369783961531271544852),(2061,131954281226304),(2062,1008911880453079195),(2064,72241951798120116749811859),(2065,9408956483562110443640),(2066,5192853998655969649032389589319852),(2067,8191340770858244718743),(2069,106663836426386),(2071,1058469622390153421),(2072,99517682000020),(2073,139652205445189),(2076,17047289959),(2077,126457260490810),(2080,29622077177831479294066738),(2082,69520909401227878030917768),(2083,1153054010590732464),(2084,5192920853161079070612923547517084),(2085,14610325754071686414408),(2086,209463542431803),(2090,628933990048397569841592680498),(2094,116558635663509),(2096,1144052858045079645)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2467373,get4 s2467373 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2467373 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3dc20efc70f03bd 0x341c88ff700aa 0x26040c1892a917b 0x32e639589d49217) (w 0x38ac283882914ce 0x21e41fb840d0ffa 0x2e641908cfd08fa 0x1f14791856f0b7e)) (q (w 0x1c5c0b588bd00e2 0x114c5f081df1bb6 0x1b2c10c8e228ffb 0x214c77387fc99ef) (w 0x5ac5f081df19ee 0x35c04c47fd8e2e 0x22dc6c74d558162 0xc3a6aec1250132))) (q (q (w 0x35741548d151732 0xc3e09280711aaa 0x337418c87eb1e65 0x337609283910012) (w 0x2c54410887b1971 0xc442b789a11b1f 0x26c19086a90896 0x38ac6ae8e3719fe)) (q (w 0x33740388d55061e 0xbac7bb87fd024a 0x2f840ef8cf71bb6 0x2aba187c71702d6) (w 0x144c5e3431189a2 0x221404d8e530622 0x21e41fb90490e3a 0x2e647438cfd08fa)))) (q (q (q (w 0x3c8c0e382810b7e 0x1f14038856f0a62 0x376c4298453117a 0x5ac5f081df19ee) (w 0x394a3fec30f0e2e 0xc84686856f1b1e 0x38ac67f82ab0896 0x4946aa8d5d0136)) (q (w 0x21e667b8cdd00e2 0xc6414090491b35 0x21e438e88611f7e 0x1c46aa8d5d016a) (w 0x1ff40928cdd0d7a 0x1c5c0b58cf7061e 0xc3e5f081df1bb6 0x48c18e8d0119f9))) (q (q (w 0x33dc71186c90016 0x1c3c18746bd8436 0x5ac5f081df0d7a 0x358c4c341df8e2e) (w 0x1ff61498782861f 0x28f2430c8b113a9 0x1eaa21fc43f08c2 0x10fc51b86c10d86)) (q (w 0x354c1488783101e 0x22c4c0890d1392 0x2ddc69e8b1507c6 0xb4410885114ea) (w 0x20a4420887b10fa 0x160c6b98b2b0e4e 0x2cbc289886113aa 0xbac2a989b709a2))))) (q (q (q (q (w 0x2f8467c8ddb03be 0x319c38789a11382 0xa4465041df8e1e 0x20843e384ed0526) (w 0xd040918f9e887f 0x2d746f485690d56 0xbc44fc85bd1a32 0x1186568876f04fe)) (q (w 0x77c38b816b18ca 0x1d6472845bd99f2 0x16f62de89c090f3 0x264440e82f31551) (w 0x256414386590f5e 0x134459789d50b06 0x1c5c0b58879136e 0x16f40ef8cf915a2))) (q (q (w 0x1a541438d7290f3 0x26b44a789b9137e 0x16f45978879132e 0x1c3c0ef8cf915a2) (w 0x71c3558fc88b7b 0xcfc14286bd08c2 0x21e65de8d3088c3 0xc7482e82f32071)) (q (w 0x3a7c142846110f2 0xcfc1568cf90ede 0x77c173871702d6 0x77e38789c10b7a) (w 0x1caa230cc3715d1 0x3f0c6a845bd984a 0xfd623f83f4910b 0x24b2458c24106d1)))) (q (q (q (w 0x15a245ec2c10592 0x30a496c56d1af2 0x27e6218842f08ee 0x2a4a51ec1c904a5) (w 0x95c1404aaf8b46 0xc7212bc7050df6 0x2cae08e82819f3a 0x350a5aed003137d)) (q (w 0x7e239ac7650e6a 0xb143c54bbd83c2 0x2f1e130868c8f17 0x2f86037807119d1) (w 0x48c79a8efb00d1 0xb042de4be197c2 0x48c7aa4c65850e 0x33767488de89943))) (q (q (w 0x35ba137c26f1f29 0x3cdc0354ce99592 0x82e42582150416 0x33de30f8f5f0ad1) (w 0x26844ac848d1255 0x33e612a8702891b 0x1c8c071c0e312b1 0x3a2c6a8c60b1a03)) (q (w 0x1db42b48a4904f6 0x77c71a812300e2 0x8d4458831c9aab 0x3a4413d86fd1abb) (w 0x33c43b68ca10b32 0x1c46aa86e70246 0xc5a373ce3503be 0x2e9411a8ca19162)))))) (q (q (q (q (q (w 0x33dc2cc8e9104f6 0x1b9c1c88e0b0986 0x38d43b6854519e2 0x9ec74546e783be) (w 0x48c2b48e910c16 0x3cdc41e460b80e2 0x2d0c0e281c11d22 0x1c8c30583911e6a)) (q (w 0x151467886e705d6 0x182e0ef8e350eda 0xc5c0fa811d1e49 0x1cc12e8bd3063e) (w 0x33ec2b446e780de 0x1644588f98907b 0x2e1441e8b43823a 0x33c413a86e71706))) (q (q (w 0x77c3b68545007a 0x1aea67bce350c16 0x7d411f8e911bd2 0x329c7108b83170a) (w 0x151401e8cf119ee 0x9d403781df0eda 0x3cda67bce350c16 0x71479a806b1d22)) (q (w 0x7e40fd8e2103aa 0x1bc13a8cf705d6 0x151401e8cf10c16 0x182e0ef8e350eda) (w 0x31ac18f82190fc1 0x1b9c5c18b851686 0x1b9e678876d04ea 0x47418e83210919)))) (q (q (q (w 0x2e140fa823f00b2 0x329c710825b1706 0x382c13a803d0dce 0x182c2df85d10baa) (w 0x38d40ef876d0a8a 0x18041308702891b 0x1234175872303f2 0x17442ea8e0b04ea)) (q (w 0x1db42a2803d0c16 0x12365668e3503be 0x36a2300c2190d6d 0x182e3b682f10c26) (w 0x1db45c385450079 0x38d40ef848d159a 0x9960fe82648c27 0x9f41d68e910c3d))) (q (q (w 0x1b9e26185d10e06 0x417418e860b1a61 0xb9c1568519007a 0x12343098285067e) (w 0x40ea246c1df1c6a 0x123402885e31592 0x2f82246c1df0e2e 0x134465a460b8baa)) (q (w 0x100c6b58e9c8c27 0x17546f44ac9897e 0x382c36587029687 0x158467d4b8383de) (w 0xbdc07d86670b2a 0x17446838b8301f7 0x33c4265860b04d6 0x150462f876d0e46))))) (q (q (q (q (w 0xe4217bc1df091a 0x1754305cca719f2 0x1db426582f704d6 0xbde0ef848d18be) (w 0x1c1412e87e11941 0x3ec0f78e0b0e06 0x9ac2e885d51a0e 0x1db43918cf10996)) (q (w 0x77c246854118be 0x5a431040fb85ee 0x36320f7c60b0baa 0x3ec42e893d0ba2) (w 0x1db4265872303de 0x77c246854118be 0x131476e8d0681f7 0x14640208f930b2a))) (q (q (w 0x3ec3b8854115ba 0x32220f7c1df091a 0x2dcc77188831592 0x48c08e802500b2) (w 0x3ea46e9883d062e 0x7bc35a85b71e6a 0x1dc424685410e6a 0x1620f7c0fb03be)) (q (w 0x181c6e9826f1656 0x146416a425d898a 0x9743b8854115ba 0x7bc2e885d51912) (w 0x77c07d8771091a 0x12fc1d4872283df 0xdfc1be8c890ba2 0x1dc4246854103de)))) (q (q (q (w 0xc720f7c1df01f6 0xab4698819520ba 0xb9c74f82830796 0x2b740f78285067e) (w 0x3ec3b8848d0a82 0x17446be41ef83be 0x3ec0f782f317ea 0x33a207dc1df091a)) (q (w 0x27c2f185d110ba 0x1c5c24680fb00a2 0x8e47a3405183be 0x27e79f8317063e) (w 0x2f6a07dc49d0851 0x1c3c02841ef85ea 0x1c46b5856484bb 0x67c0bc426b80e6))) (q (q (w 0x3fec426426f81b2 0xa16107831c8507 0x25644e48627166d 0xb9e02a8bb685ab) (w 0xa0e09282831095 0xbde10986ab0d0d 0x24aa1d4caa91341 0x972246c95911f2)) (q (w 0x35d418f45198e22 0x30e23c80c28b6f 0x1a322f1c6cd1b85 0x29fc70646078db2) (w 0xbac7c746678572 0x1e446898d668db3 0x35ec43d88810fbe 0x185e30b8d648e6b))))))) (q (q (q (q (q (q (w 0x1432426c0cf0ccd 0x21ec5338ab10a0a 0x21760b884fc8a0b 0x180c43d812f18e1) (w 0xb041928d33192e 0x23e605984fe9107 0x17ac2f785ed1119 0xe746b38e411186)) (q (w 0x1e4400d807911e2 0xc9468e88810e6a 0x17ae80b807680f3 0x13f22f6cc25199d) (w 0x17be0cd81470296 0x1cd6004800d0041 0x22362ed86db1f65 0x33c21b802f1a5d))) (q (q (w 0x23c61998c64886f 0x24f62ed85dd0019 0x3cd20bfc17f13f1 0x123c27c80231e56) (w 0x17be2f781089553 0x17b614383330bd9 0x9be1c4812304dd 0x36c42584f50131)) (q (w 0x2b260088125200a 0x39f41a382310639 0x2cde0ec86529657 0x115c49680551ad1) (w 0xcbc3c34b739b66 0x20dc19988ce9707 0x3c7c64b48cf90b2 0x22f64e88955117a)))) (q (q (q (w 0x2742498c6711261 0x219a5c3c9c50d2a 0xe1c7954bb79b02 0x25ac738897e97eb) (w 0x31963a78f96984b 0x2502638cfd9150d 0x25063ee8a671682 0x90a644c67312fd)) (q (w 0x90e13c83c103ce 0x1c62650c66f1e9d 0x180c4be4ca79bca 0x33a6090892c996b) (w 0x294267bc22f0dfd 0x33e6144832305b2 0x344e1e28edf0791 0x35564a78329137d))) (q (q (w 0x23fc4bb8131137d 0x395c18b48ff9152 0x1bfa6b1c00b042a 0x359613d81fb047e) (w 0x195c57ccaf91371 0x35a633789869acf 0x35e63898d758cae 0x35f6389870f1e16)) (q (w 0x233e00588cf10b5 0x28dc33f813d0409 0x2aea102cafb0d2a 0x26d44bf8c2517da) (w 0x25fc4ab896b06da 0x304407c8d1297db 0x3f5c28084f9022e 0x15a43a586d31ffe))))) (q (q (q (q (w 0x262207cc75d18ca 0x3ae457c8ae30cb2 0x278438c886714ce 0x309601e81f495f3) (w 0x3452689c6571e41 0x125437f822f0472 0x49414190210ada 0x25bc16c89489a2b)) (q (w 0x29f438c8fb90cc6 0x198e72d8eef10f6 0x25da4a4c56f1681 0x7ea6c6c657156a) (w 0x26326c7c27b038a 0x3e4449f4d998cb2 0x3d226d5d0090ce6 0x36941c0874b0da6))) (q (q (w 0x2ee26d6c70f0eba 0x303e4aa8e73181e 0x9a26e5c1c503e9 0x1a22134c6a10492) (w 0x180c4b146a199ee 0x195c67bc977137e 0x26ec47f89629bb7 0x30be617856891ff)) (q (w 0x112c08b8b971d55 0x45e68c85650ad2 0x30026f4c2f71ee5 0x1b743a54e0d9932) (w 0x3f844bb4e218706 0x4226e4c9ad1b92 0x13ea1dac3b50776 0x38d60598e298a7a)))) (q (q (q (w 0x2cba638ca6718e1 0x10141ef4e378e26 0x39062f889b49c7f 0x255e4b58f9b12ad) (w 0x118e23384630be1 0x119e767878d1b75 0x258a725ccfd1ac5 0x33e64a7897719f2)) (q (w 0x28a26aacd5512c5 0x209c4bf4e518606 0x7f45af83169ca7 0x1ee4533884f0cfa) (w 0x60c16580e496bf 0x3c8c005889a9caf 0x318a731c5630246 0x2b22739c3890246))) (q (q (w 0x2b266be853d001e 0x3e62657c20b195d 0x3eec6174e8b870e 0x111c0348126985f) (w 0xbbc5da4e9580aa 0x3a5e6178d7c976b 0x3a7624e83dd1259 0x25a44be87e7124d)) (q (w 0x19743fd47e79366 0xb1c16989129d3f 0x362c4f089549227 0x13e36e804e9d87) (w 0x35b276fc2fb03e5 0x23e2771c07108a2 0x326400448f98a7a 0x1fac6dd488d911a)))))) (q (q (q (q (q (w 0x3226644896a9b77 0x17742ed804f0015 0x3bd601f8d06809f 0x3bde120823f10d1) (w 0x25f277dc1c105fd 0x195c67c48bd917a 0x249c16b8d3699f3 0x25a44e88b8712fa)) (q (w 0x336a786ccf912aa 0x3c343ae82770706 0x1e640a082810e26 0x3394280853d0136) (w 0x31946be870f09f2 0x3ec443b47999442 0x26fa672c657137e 0x339432b89b90d2a))) (q (q (w 0x3c36339892699cb 0x3552787cbf50f31 0x35564f08ce50cae 0x36f66de82f90205) (w 0x220a6aac7131aa9 0x21ec2fe82890ce6 0xa2458984db09ba 0x27445c3897d15c6)) (q (w 0x23844e2895512d2 0x138c7878d551166 0x2cbc387856f18ca 0x220e51087990e26) (w 0x231407e80f309fd 0x1bf43f583c3078e 0x9c4441875d0706 0x1b543cc859f1b82)))) (q (q (q (w 0x9fc57647999442 0x17e442d817b0eba 0x21141908ff90666 0x2bbc16e886d10ee) (w 0x10b429e84ab1066 0x1a543388083085e 0x2c39a8039106e 0x216400588471136)) (q (w 0x1e64599893d11fa 0x28846328d7d0e1e 0x20e2ee85db0b7e 0x1bfc17c84230211) (w 0x27cc04f827103aa 0x47410a88b106d2 0x319438783871ac6 0x288436a85dd0bb6))) (q (q (w 0xbe216ecd7d0a7a 0x1fc0818ce3007e 0x2b5c49f43698a7a 0x2172441cb790f33) (w 0x1ac58f853d05ba 0x20c4768d7d07d6 0x249c2828afa85bb 0x229c6a78b79138a)) (q (w 0x27c0ed81cb03aa 0x47410a83211e4a 0x16fc63283871ac6 0x288436a85dd0bb6) (w 0x27e476870f112e 0x329c4338a671acd 0x2e1c65a421597da 0x854282c96913a2))))) (q (q (q (q (w 0x225c04f82158e26 0x28843878c6505ba 0x42c6be83eb00d6 0x217204fc08311da) (w 0x1bf421086bb1bea 0x1d7413b83830e06 0x35f41f78c65013e 0x288436a8083163e)) (q (w 0xb761c38f1c813f 0x9c40ea81bf03e5 0x25a4786897c95af 0x25043f48867194e) (w 0xda444b82fb15ae 0x3c14441436993e6 0xb741b487130706 0x37042b084f70412))) (q (q (w 0x1ac04f856f0b3e 0x1c3c5108c650daa 0x20e6be808307d6 0x2ccc32b85e30ff5) (w 0x176c510870f0106 0x195c6e440838bba 0x21b43dd8671013f 0x1432104cca71bca)) (q (w 0x1edc5af8aad0c8e 0x25f449389bd1cae 0x27144d989d1170e 0xe1c71b87130412) (w 0x3942104c09b0532 0x347433f8917060a 0x406434a862715f6 0x280c3dd8fe31fd6)))) (q (q (q (w 0x21944368a67109e 0x1f9c6538de510ce 0x5c4182c43505bb 0x1044271820902e3) (w 0x3d4c2df8a2118ca 0x35f44f381990e1e 0x140404d8f390bba 0xa9c1e342098106)) (q (w 0x1d7413b83830792 0x66451085010412 0x3ce42ee8d7d13ce 0x2d047f542098106) (w 0x219c4368a670f76 0xda63f38ca71bca 0x3eac5a08e531369 0x1436653886714ce))) (q (q (w 0x25f449387571681 0x1434323c96913a2 0x21145a08e408a1b 0x1d5e433886d14ce) (w 0x1d741c18351078d 0x37041388bf50a1a 0x288463282090ade 0x6643878f530b7e)) (q (w 0x3ce42ee8d7d13ce 0x1b3432942098106 0x1c3c32b8b3295db 0x2bb42ed85dd0ff6) (w 0x24f4370800b0072 0x17742ed8a210412 0x70475182fe8413 0x3aa43f082ad0842)))))))) (q (q (q (q (q (q (q (w 0x3e8c4568cdf10ba 0x2884632870f11da 0x1ac7258e79163e 0x17746be83ef07d6) (w 0x225c28648ad8bb6 0x1fc2118ce315df 0x36ec73a86ff13e6 0x167c6e082710386)) (q (w 0x392c73c88ad0ade 0x319438786d500d6 0x17742ed85bf1442 0x8241f783eb0106) (w 0x2bb43fd40839afa 0x1b8400580390cae 0x8241f580831666 0x176c5108d7d0e1e))) (q (q (w 0x3a8c17340838bba 0xc6422b84c708ea 0x35f40928d0d070e 0x8260088a2118ca) (w 0x3194280809b02e1 0x20c71a88971442 0x24104870f1afa 0x5c62ed80830bba)) (q (w 0x9dc5c284571f89 0x4410481710eba 0x177404180090daa 0x2bba0b8ca210bb6) (w 0x31946be870f11f2 0x5c45fa856f0b7e 0x176c2ee80830012 0x23e446242e79442)))) (q (q (q (w 0xe0c37e87eb078e 0x370413882e70eba 0x1b546be81710b3e 0x176c2ee80830012) (w 0x22dc04c41719442 0x3d5c05c89e70ac2 0x5c60418d7d02e2 0x299c4228eef1c81)) (q (w 0x219a173c86710da 0x22b66538c1518e2 0x217421087410e05 0x9c41048b1f0daa) (w 0xfbc476811b00b2 0x20c0048d7d02e2 0x82651085db0bba 0xfc37f823f03e9))) (q (q (w 0x1d5c4a084ab03b2 0x1d5e138871910ce 0x7644a0c03f03e9 0x8fc20a86fe95db) (w 0x9c40ec8aed0ca6 0xb6c46a8756882b 0x2744613897c85b7 0xb6c49f895512d2)) (q (w 0xb9c38c42db882a 0x105632b8fb085cf 0xdb452942e785ce 0x25544b489d112fa) (w 0x108c08482bf05ce 0x3243a087030956 0x16fc38782db1b7a 0x13cc2b78d7d0daa))))) (q (q (q (q (w 0x3704138817109ee 0x176c2ee800917ea 0x27cc5108c650106 0x319457782090b3e) (w 0x8245fa856f0b7e 0x20c2ed85dd0012 0x231216dc70f1442 0xf1c1e1809901da)) (q (w 0x1d741c186fd0fd6 0x158427b827105b6 0x1b54104859f1b82 0x176c2ee80830012) (w 0x1bf2076c1711442 0x37041388dbb0e82 0x177400486d51f46 0x2e45108d7d0bb6))) (q (q (w 0x234a104c08301da 0x46c02c82711dee 0xfbc4768d0d10ba 0x31941048aee85b7) (w 0xb6c5fa856f0b7e 0x5c436a8b1f01da 0x20c2ed85dd0012 0x8263878d7d1442)) (q (w 0x9c46dd875d0df9 0x2e416d8dc10412 0x1b540b88b1f01da 0x176c2ee80830012) (w 0x3a5c041cd7d1442 0x5c64f08ce481db 0x2e1c4be8d8b0bd9 0x5c4104c95513a2)))) (q (q (q (w 0x5c629e84ff0136 0x2e1c4be88f3124d 0x2de44d9895513a2 0xbec554842703f6) (w 0x1bfc2558171112e 0x3a2c19087eb1e4a 0x35f46328713070e 0x20c6d286d50e1e)) (q (w 0x3704138859f0ade 0x313a0b8ca2101da 0x2d0464442db8a7a 0x21945338a031f56) (w 0x1e2173cca710ce 0x2e1c4be8d8b06da 0x26cc4aa896913a2 0xb6c44b82e70a1a))) (q (q (w 0x15bc6d28c651106 0x167c0938e9d0e26 0x1bc04181711ada 0x1c3c6be8a2101da) (w 0x66c29e8dbc80f3 0x14161738504884f 0x42c7248427112e 0x1e40088097125a)) (q (w 0x3b42b7859f02e2 0x35f4039806f1b4a 0x1c3c5108c650106 0x25e26080fa80f3) (w 0xe439a84c70855 0x35ac04b800b08ae 0x15942b4884b0246 0x5c600688ce81f7)))))) (q (q (q (q (q (w 0x40a215cb790411 0x10ac17c809b01ba 0x10cc214803f080e 0x14f40cd81710982) (w 0x48c1c48cfa8bdb 0x3004731892c8eaf 0x26c21548c5801a 0x37401f8407084e)) (q (w 0x231426084330852 0x167c2b78c650bda 0x1c3c03c853d01f6 0x10ae0418a211afa) (w 0xa0c09280970ad9 0x17b43ab842a8bdb 0x288429e80fb0b36 0x3ee03c80831afa))) (q (q (w 0x27444be87e3124d 0x60c143884c8857 0x12a42b1831c8fc7 0x1bfc20f88b1046a) (w 0x2136260827b1aca 0x10421684071105 0x22c442680229163 0x37042cf81710982)) (q (w 0x17b2011c89705f6 0x28846328d7d1592 0x31943ab80228bdb 0x17b407d859b00f2) (w 0x35f4510808301da 0x9bc0b840238e1e 0x225c2f680230da6 0x319407d80ed0b3e)))) (q (q (q (w 0x1e4041870f1442 0xe407e842e8047 0xf0c00687350332 0xd0473983c71ac6) (w 0x30bc2cf8dc104fa 0xe042f6874b0da6 0x35f451080230eba 0x249a011c0790106)) (q (w 0x3ee4be8f1f181e 0x2c4404b88f91ad9 0x25e6be853d1442 0x29f415188930e31) (w 0x2fb45a0887b0fbe 0x42c10482bf0366 0x15b404d81f903ea 0x4c1ee84ff03c2))) (q (q (w 0x35ec03c8083081e 0x15bc011888304f6 0x3b46e0870f18ca 0x220c16d803f1442) (w 0x1c3c04b80710e26 0x167c01180790106 0x35f429e80ed0b36 0x2c4c2818a52812f)) (q (w 0x1f0431385c706ee 0x25544b489d112fa 0x238448489c51366 0x224097815f0226) (w 0x14141b4850d05ce 0x1c3c2a98d7b112e 0x306207eca2118ca 0x25f44938e930492))))) (q (q (q (q (w 0x26cc4aa896913a2 0x15bc01180fc8227 0x2c4204bc09701da 0x2b1458840ed99d2) (w 0x167c6e0859b04fa 0x1d746be8fd11fae 0x5bc7eb415f9442 0x3e6510856901f2)) (q (w 0x25544e88b87192d 0xafc177832116f2 0x13fc1e483c70136 0x6666bd853d0312) (w 0xc843828b8f078d 0x1c9c3958f870d1e 0x219c4368a67108a 0x1c641638d928367))) (q (q (w 0x6ce75c81b30413 0x314421b82030f49 0x20a43c784db09ba 0x35c406782c50fd2) (w 0x249c4de8d810652 0x25544b489d1170e 0x22cc48489c51366 0x2cbc0cc88970366)) (q (w 0x2c441c281551af6 0x167c6e0859b04fa 0x1b3436980f90ade 0x25c3ae815f0d7e) (w 0x288463280790046 0x8e041870f1afa 0x25545c382871179 0x10c404d803f16f2)))) (q (q (q (w 0x13f203cc53d084e 0xc5c120823911a6 0x39ec1078a211afa 0x359c74c40979dfe) (w 0x219c4328a671406 0x362c3f140f9994e 0x25544e8897d124e 0x25c1b580f91366)) (q (w 0x387c03c88971822 0x1c4c091811d0982 0x15942b48b2d093a 0x8c3878a2118ca) (w 0x345203cc0831afa 0x319470f80dd1aba 0x2b5c44140979442 0x220a0ccc2fb00d6))) (q (q (w 0x130425484191aca 0x158c389819902e2 0x28846328f3518c6 0xfbc3ab8dc107d6) (w 0x5c638782fb1afa 0x1c4c07c842b12a9 0x109c44b817106d6 0x370427b8757012e)) (q (w 0x20c03c856f0b3e 0xfbc3878a2118ca 0x233a03ccd7d0046 0x15b41418123118a) (w 0x3acc36a86d30aca 0x2884632870f00f2 0x35f401183eb0106 0x1e473c8b0c80f3))))))) (q (q (q (q (q (q (w 0x85204bcd7d0046 0x42c03c8a2118ca 0x1c3c04188970ad2 0x3ee07d89b281f3) (w 0x338a04bc09701f1 0x24b45b9842702ca 0x109c813843081f3 0xfc07c80710982)) (q (w 0x1c3c51087131106 0x39e46be83eb0106 0x8c279859f00f2 0x25c2b780fd012e) (w 0xfc671407980f2 0x9f47668b78812f 0x1f242b2856d1b82 0x374c6d683811c06))) (q (q (w 0x28843ae8d7d07de 0x1bec13e86ba81f3 0x3acc59684c1158a 0x1fa469740fd8eba) (w 0x27444938d81019e 0x225c0d989c512aa 0x39140d882ef0396 0x1afc15f8221047a)) (q (w 0x1a41e48e03078e 0x3ffc0768e831fa2 0x370413e8ac51d42 0x15942b6856f0b3e) (w 0x36943ae80f901fa 0x8c1f583ef00f2 0x1c3c6be8a2118ca 0x3d6467e40238106)))) (q (q (q (w 0x82c65782751e02 0x5c67608c0080f3 0x1042638fb70859 0x5c4657807919fa) (w 0x1594510870f0e26 0x48c6be8f571f46 0x370c0b840798ad2 0x1c3c03c838702e3)) (q (w 0x27a03cc5690246 0x27e38c886d0f76 0x213c57185870409 0x26f472b87b914ce) (w 0x26cc4e8897d124e 0x27c4598909138a 0x88c75b81e3057e 0x16467e81a10082))) (q (q (w 0x1c4c24e806d085a 0x1e4260826b0886 0x319420884e31c6e 0x10d414c870f1442) (w 0x15a47d18b610aca 0x14446be8f391eae 0xc04280809b09f2 0x319416e80830046)) (q (w 0x10d47d1870f1442 0x14446be80830aca 0x8c280809b09f2 0x395c5428ab480f3) (w 0x20cc42d8c0111fa 0x1b4c182870f0246 0x144404d80790daa 0x288463284f90a02))))) (q (q (q (q (w 0x20c2b485650e1e 0x1e60118d7d1f46 0x360450186490579 0x33c72b87b90f6e) (w 0x27444be8927137a 0xdac04f89c51366 0xc5c04d82bf03c6 0x83c15882ab103e)) (q (w 0x3bfc67e87130386 0xa6420884e31cf6 0x31941f7856916c2 0x20c03c88971442) (w 0x1c3c0118d7d1f46 0x9ec0078d0a813f 0x49e02c8127038a 0x46c73681c11d51))) (q (q (w 0x2cb40398071024e 0xab44438cde824f 0x2884387812705fe 0x2cb40388d7d07de) (w 0x13f421287131cf2 0x3e8c03c809f1cf2 0x20c6be85650ad2 0x29a457140798046)) (q (w 0x300442c8847156a 0x27e725885b001a 0x299c3dd87271fd5 0x395a093c86710da) (w 0x25f44938ae31bfa 0x329c4e289b313a2 0xafc37f868f024e 0x10cc0208eb704f6)))) (q (q (q (w 0x225c2b7809b09ea 0x36ec11b86fe824f 0x27c26081271cfa 0x225c67e8e8b0ade) (w 0x17b444b809f0da6 0x319467e8e731d16 0x15bc041870f1442 0x279c03c859b1b82)) (q (w 0x191a04fcd7d0046 0x15bc093c89705ce 0x35f401189e700f2 0x1c3c5108c65013e) (w 0x8401a8ce2813f 0x70c092819b05fe 0x2cac73982ad038a 0x35f43878cfd1cfa))) (q (q (w 0x9c421186fe8043 0x66c5888ce31b76 0x13dc2cd8dc10b3e 0xac20ccc3eb16e6) (w 0x24040e18eaf0442 0x1c4c090816500d2 0x2884496819900de 0x27c1f584f70042)) (q (w 0x167c6e0859b1afa 0x486041802300f2 0x13046dd90310dfd 0x27c27b8a210242) (w 0x8c03c8dc11afa 0x25a46d5897c8243 0x252443d85fd16f2 0x3ffc44e890115ee)))))) (q (q (q (q (q (w 0x1b54369856d1b66 0x13cc09086cd1d66 0x843878a2118ca 0x35f404f83eb09ee) (w 0x1e42cf8dc10b36 0x15bc09380830046 0x843878a2118ca 0x35f404f83eb09ee)) (q (w 0x1e42cf8dc10b36 0x1bc482240798046 0xf1c6b580410da6 0x48c5508e030e96) (w 0x1d746d28381067e 0x27e6be89e71442 0x1c14216827f0081 0x48626384751f6e))) (q (q (w 0x1b340908deb188d 0x2d8404f815f1e06 0x3ce46d285650ad2 0x1d746be802313ce) (w 0x27e0418a2100f2 0xe047398cd7078d 0x3604420412186a2 0x27144d989d10bf6)) (q (w 0x3a7421684ab16f2 0x594171856d0082 0xe141e383c302f6 0x57c58886bf0d9a) (w 0x9f41a88ac50242 0x27c2b78dc10b36 0x319479c89e7112e 0x3694011870f1afa)))) (q (q (q (w 0x20c51080790eba 0x3ffc73f83c6813f 0x370413e8ac501da 0x3f42b2856d0b3e) (w 0xfac1f780f91bd6 0x1e46d2875d013e 0x31946be80830046 0x3cc1e140239442)) (q (w 0x2bd44194079878e 0x21b4255853d108a 0x278438c842d085e 0x216c39a889b0072) (w 0x22ac446893d11fa 0x8c6328485142a 0x16fc3878d7d1442 0x35f2041c5dd0bb6))) (q (q (w 0x46c605409f9f76 0x26c67c87e681db 0x27c44b87130a02 0x300a04fc0830e1e) (w 0x1cd433a822f03ea 0x23943448b330dc2 0x3704027855f172e 0x1b1c041809f0b3e)) (q (w 0x176c3878a210046 0x370c760404f8bba 0x1b1c2428a150107 0x176c3878a210046) (w 0x3e84035409f8bba 0x3aea079ccf51cca 0x9c437e40f9972e 0x1e6207ecb9700b2))))) (q (q (q (q (w 0x108c0fc4121915a 0x48459a827503aa 0x1c4c0358f8b0d1e 0x225c0ce82fb01da) (w 0xd8402783eb0bba 0x1d0407e8c65013e 0x1b1c6be8f6f0e1e 0x3f47328a210046)) (q (w 0x8c7b786c70e82 0x333204fca211afa 0x8c59980090016 0x1c3c51085dd0bb6) (w 0x13e6be804f07d6 0x3b66e0855f11c9 0x8c510804f013e 0x16413888d2809f))) (q (q (w 0x232c43b409f972e 0x26f4435893e8243 0xc84090896912fa 0xbfc38982ad15ee) (w 0x1c0c59a868f04ce 0x3ce427e84210df6 0x225c3a080fd0182 0x3dbc3638c651f46)) (q (w 0x13c3878d7d1442 0x28840768023142a 0x20c599404f8046 0x288401186c7009e) (w 0x13e2ee85db0e1e 0x336c280842109f9 0xe0c07e87030b3e 0x35f47b786c704ee)))) (q (q (q (w 0x20a076ca210eba 0x20e51080ed0d8e 0x2cca07ec27d0df9 0x177402780ed0106) (w 0x13e38780230bb6 0x8c50a806f1fae 0x3b63478dda8107 0x27c08d806b1f16)) (q (w 0x39240858f6f09fa 0x1c4c6d28a1500de 0x15a40118d190d8e 0x20c5108c65009e) (w 0x3cc07d40839afa 0x25a44e8897d06da 0x1bc6be8c650e1e 0x34645108da5142a))) (q (q (w 0x13c2b4810b0046 0x3bec15840838106 0x46c0a1806b055a 0x3e8c7eb84fd013e) (w 0x34642b48e490106 0x1bc6be8f6f0e1e 0x8c3638da5142a 0x1c62041c04f1442)) (q (w 0x167c07c409f882a 0x28840118f6f0106 0x1c3c0b840839afa 0x1b1c08b808313fe) (w 0x3ce011804f1442 0x3e651086c71bd1 0x1dc42c81fd1879 0x3b4434385eb106e))))))))) (q (q (q (q (q (q (q (q (w 0x3ee51086c718ca 0x46e26084510d41 0x167c5cb856f01f5 0x13c04180f301f2) (w 0x351207dc0231442 0x3bbc57b412181ae 0x299c09082fb03e6 0x19d4117809f10ce)) (q (w 0x49e34381e113c2 0x25a4090836d0225 0x3aac389812712fa 0x319407c80fb00d2) (w 0x13c3878d7d1ede 0x2f9c7c0856f0106 0x8c363859f172e 0x13e0798dc11442))) (q (q (w 0xe427b84f5085d 0x326444680210e6a 0x3e040418f6f18ca 0x167c5cb811b17ce) (w 0x8c36380f31b82 0x860278d7d1442 0xafc16f8d8f1ed9 0x21ec44d8a7d0e32)) (q (w 0x216439a807714de 0x319442d8c010012 0x2f9c7c0856f0106 0x37042cf8b970236) (w 0x8c363870f01e6 0x840278d7d1442 0x1a1c33a886880ef 0x8403b806906ca)))) (q (q (q (w 0x3e040418c65009e 0x1b1c2cf8b9717ce 0x3cc6e08a210046 0x843ae80fc8043) (w 0x3cc2cf8dc1172e 0x8651080230d8e 0x842e9875b1eb5 0x2612010cd7d1442)) (q (w 0x8e4d689950a2a 0x13e50b85611461 0x99203bc66f1315 0x1c4c12e408384ce) (w 0x3e60108a1f01e7 0x257207dc02101e5 0x1fa07ec9690cde 0x52c6fc856b1fda))) (q (q (w 0x66c09f814700aa 0x15242ee85db0212 0x249a021c0430042 0x1344645807f90e6) (w 0x10c78c88a70c4e 0x275c2df8d7b05f2 0x10e010880b01fa 0x26744cc8c8d133d)) (q (w 0x1fac23a8d0c81fb 0x94467e84c70dfe 0xe1c0928a9b0632 0x2ab460f41138daa) (w 0x2d6c4cb411b90ca 0x37320afc99d024f 0x1452027c387009e 0x263c762809f1652))))) (q (q (q (q (w 0x57c4eb8af913c2 0x3e402787130b7e 0x5963898f0b0042 0x1d3c04282750085) (w 0x59407c86d50bb6 0x18b442a8b228087 0x3b142c184d107f2 0x396c331898f1df2)) (q (w 0x5940b581270086 0x1c4c01089d70b7e 0x84389815e8087 0x354c19a8134824f) (w 0x2ac453388430e56 0x27442c185151052 0x26cc4be89bd131a 0x49c6bc88b311c2))) (q (q (w 0x1c4c4eb82450b7e 0x8407c8043102e 0x2b40c1824a8087 0x29c414f82a1036a) (w 0x282a093c70b09ba 0xa34145813587fa 0x1f6409387af0a0e 0x1e1c3d1879b0f66)) (q (w 0x1f745568791169e 0x21bc53e869d0d36 0x2aec43b886710ca 0x252c4cf833305b2) (w 0x266471e8971132e 0x228447b88d1132a 0xa341458a06824f 0x30d4691869d0d36)))) (q (q (q (w 0x25d44da83fd13ee 0x13444d689af129a 0x13c75c415f94ce 0x20520b2c71301f2) (w 0x118c24484b902b2 0x160c69e85f10bea 0xb447d815f02ca 0x211453a8c1f1882)) (q (w 0x21944368a47155a 0x10c208824510ce 0x1c4c027812709a2 0x16fc07c86e913ae) (w 0x2784648415f8042 0x16fc093815f02cb 0x13c38989d70dd2 0x3c820afc02101f2))) (q (q (w 0x3ae432b81719d8a 0x6665aa886714ce 0xc5c02a82a913e9 0x7ec12c81d51aee) (w 0x37401f8bdb1b1e 0xafc5bc8275194e 0x44c5aa81991922 0x1c4c4eb85dd02be)) (q (w 0x3e402783870086 0xffc5b441138042 0x2ddc60f85f11aa6 0x21fc4108ab1108a) (w 0x160c2688db710f6 0x25f44de899d13a2 0x238448489c51366 0x9142df804f0226)))))) (q (q (q (q (q (w 0x3e401089d70dd2 0x10e02184110e26 0x253c4b182891601 0x3e6c4b0404f90ce) (w 0x195c0274113929a 0x5ac40b8b5509a2 0x8407c87130086 0x275c40b89e10e32)) (q (w 0x84021816b01f2 0x160c777415f8e26 0x44e31689570226 0x25944a88cab138d) (w 0x299c5ae8113135e 0x13440b2886710ca 0x275c37485bf024e 0x1c4c021816b01f2))) (q (q (w 0xc3207cc02102be 0x1c2c26e8a710406 0xa5409a41138f7e 0x44c4188507052e) (w 0x347434e869b0f36 0x299c3f88aad169e 0xc94433886514fa 0x265c4af899f156a)) (q (w 0x26544cc8e3d12e2 0x49e45088f711a2 0xa54692858b1e5d 0x25844da8fcd054a) (w 0xcd43cd413592ea 0x160c6118d530f4e 0x564070818482cb 0x118c0b28b4f162a)))) (q (q (q (w 0x160c69e85f51606 0x20c404881352016 0x299c26882450c5a 0xffc5238a750062) (w 0x18941e7403187fa 0x26bc4bc8965138e 0x2d7462088fb0062 0x46c5338aad108a)) (q (w 0x219c432886d14fa 0xb344bb40318532 0xc464880e18cae 0x154c0af80f9024e) (w 0x10c0b589d70b7e 0xc638787130042 0x2aca021cff112cd 0x211439485f90642))) (q (q (w 0x3e6433886d14ce 0x2c9406a85850309 0x26d41ff85f10bf2 0x30d206ac4d1137e) (w 0x35407c89ad1fde 0x31040168c1f11f6 0x291c556884514ea 0xe54433886510da)) (q (w 0x5241b340f989a2 0xf246e98deb0482 0x3be42f8411b8786 0x21b407c8845135e) (w 0x2d5408d82bf0e32 0x1bf4381868f0956 0x1b543ae8277170a 0x9142df8a1f15a2))))) (q (q (q (q (w 0x844eb80310706 0x39647ba40f98e26 0x2e1437e8dd31bea 0x276c36a875d04ee) (w 0x1c4c07c89bd02d6 0xc41c185db0042 0x287a018c02101e6 0x49e01880f99faa)) (q (w 0x2d3432b8aeb16b9 0xc450a816b026b 0x844eb8713024e 0x265c32b816a824f) (w 0x840188a150e26 0x57e32b89ac82b3 0x2854010871302d6 0x19744df41658062))) (q (q (w 0x66632e8962830b 0xb42f8858301a9 0x2ab44228c1f1882 0xafc04f886510da) (w 0x1bf4381811b0956 0x277c3ae8277170a 0x9142df84d102ca 0xe0c1ca89d70dba)) (q (w 0x1c4c0b5812716f6 0x5640188a150042 0x178c19e402d8e1e 0x24f4004800b1666) (w 0x3b0401685dd0bb6 0xb42ed85dd1666 0x1d3c3a5402d81f6 0x357c70940318daa)))) (q (q (q (w 0x1bf4557838e813f 0x1b543a7803104aa 0xc6016871313be 0x2d5206ac5c918a9) (w 0x46e38980fb8042 0x25da093c171137d 0x56632b812715d6 0x287c0168da5142a)) (q (w 0x8401889d70236 0x369409a411b8e26 0x8401889d7143e 0x46e389802d0236) (w 0x3543d587a51a81 0xa4c1488ab1087e 0x2e1c6db8d7310f6 0x160c48488e11166))) (q (q (w 0x27444e2862d09a2 0x5ac4ce8a1502cb 0x1c4c08d89b3137a 0x91401089d70062) (w 0x1d6433289348063 0xc2c12382b88237 0x1fc4501869b0d3a 0x219c432813710ee)) (q (w 0xc9455a828f059a 0x267c4af899912e2 0x2fa20b8c8a111ee 0x299c3f8819b864a) (w 0x6d6294815e8367 0xc20eac66b1319 0x2632018c02101e6 0x19a40ea40f387ca))))))) (q (q (q (q (q (q (w 0x75403b89ca83ab 0x80e2e38c1e83fb 0x1e9c50580d30925 0x82e1438c8a840b) (w 0x2792107c6e9143d 0xffc10142158dd2 0x8863a78c728407 0x74413681130fa5)) (q (w 0xc8c65682291c22 0xdb44748b3d1f36 0x280c3c8822112be 0x219443787dd0fe2) (w 0x252c38c828710ce 0x25c44cd82cd102e 0x23444ca89971c7a 0x44e01085531142))) (q (q (w 0x83c32b82211375 0xb3464542298e26 0x13c6484247851e 0x26ec4bb8817059a) (w 0x8a4089865709a2 0x83c389802113ae 0x272a027c713151a 0x13c0b5820f0442)) (q (w 0x87a027c7130042 0x162402741138462 0x34c055404f8e26 0x1ecc58b82b91452) (w 0x20ec1f187870f3e 0x299c52384d116ee 0x8a608e8ffc8443 0x3ea124c5831841)))) (q (q (q (w 0x844eb804f02b2 0x18b412341598e26 0x267c4b589c712fe 0x257c7648170848f) (w 0x299c5c3872682e3 0x2744010899d0b06 0x203c63d8a3684a3 0x208421f88511636)) (q (w 0x36dc361887b10fa 0x160c47088b302ca 0x271431689d109a2 0x20a44de82030aa6) (w 0x267402789b304a2 0x844eb871302b2 0x8140698c5082b3 0x5963cf879b0f06))) (q (q (w 0x189c101c2c70415 0x46e08d8996840b 0x20f449684470ad9 0x1b4c42c820b8246) (w 0x19744e6875d0e96 0xe04018802d137e 0x1b4c10588fc84a3 0xb44d8875d0e96)) (q (w 0x344a132c3810062 0x160c104886714ce 0x47443c8c528413 0x82419f89fb062e) (w 0x83c13283810042 0xe0479a803104a2 0x13c0ac87130236 0x46e010802d13ae))))) (q (q (q (q (w 0x2cbc4b1904d024d 0x6ac0f041278cae 0x49a128c07b0413 0x46c02780fb09a2) (w 0x82c600404f8e26 0x276c3ae874b0da6 0xb41c08713137a 0x46e02781590062)) (q (w 0x46c093c71302d5 0x3e4027c021009e 0x3d9c3a18b9481f3 0x1c4c760411b910a) (w 0x13c5f0803102b3 0x3da20b5c0f9005a 0x2ebc4ff87eb1446 0x5ae027816b0db6))) (q (q (w 0xa400b82490441 0x24005800d0066 0x219450184d1010e 0xdac43787910266) (w 0x219c5238d3d059a 0x31e41c08ceb156a 0x215c1c488590042 0x24006800b11fa)) (q (w 0x3e401889d710b2 0x5e0b583890042 0x5c22883130d19 0x13c016816b0e8a) (w 0x14c408e8a34802f 0x1b6c22889fd0ada 0x8400b811b1c1a 0x5e0278031005a)))) (q (q (q (w 0x2762014cc9f0ff5 0xce0278fd50e26 0x3b5207cc9d70269 0xb44ef811b8eba) (w 0x5c019871301f2 0x3b02099c021009e 0x1c4c07c8133070a 0x8401980170062)) (q (w 0x3b8c007821c8067 0x3e6228900f0d1a 0xc401680330db6 0x13b2016c017009e) (w 0xc652387dd17fa 0x8400b802d024d 0xb6009892c802f 0x287a019c1d500ed))) (q (q (w 0x2024285404f8d8e 0x2474a845680ef 0x49e004892d1ada 0x5a099ce871de1) (w 0xb42db40178e1e 0x4d60c48fdc805b 0x241a0b5c5171741 0x18bc318816500c2)) (q (w 0x18626885171916 0x1c4c00b875b13bd 0x18b432e804283ab 0x25e2021c9ed10ce) (w 0x240c4e189650262 0x219c5238ab90086 0x352447f851713da 0x2c12021c9e50a2e)))))) (q (q (q (q (q (w 0x2f7a098c0170ba6 0x274438989bf0daa 0x174c1c3874b0262 0x5a105c1d5002e) (w 0x3694123421d8fa2 0x8744e889bf1a92 0x174c38980210416 0x1b5450f420b802e)) (q (w 0x5c2e983870e96 0x1a3c43b421d83aa 0x95416683250dfa 0x1b546d2874b12ee) (w 0x265c4b189bb0a2e 0x91e6d289de8443 0x1c4c33486570441 0x174c0ea820b043a))) (q (q (w 0xf0a110c021002e 0x25f413982e30706 0x2e3468e893f0642 0x66a12ac6930cc2) (w 0x36943a5897d06d6 0x1fcc12a89cb0daa 0xa3c3d787c710ea 0x25a4268862d12aa)) (q (w 0x26744e289bd01e2 0x84105821d0442 0x5c2e981d50e26 0x1d443ad8e268417) (w 0x16542b4421d802e 0x174c1c48123107a 0x8a42b44221802e 0x3ae2114ce910aca)))) (q (q (q (w 0x87412ac1310e26 0x5c3ad89d8843b 0x19744bb42658e26 0x24005884684d7) (w 0x4fc7fe426f801a 0x3a4430f85650ad2 0x1b4c37d87030476 0x9c600b85d30986)) (q (w 0xa0e105822102b1 0x1c4c141827113bd 0x174c114427184ca 0x2b044c14229802e) (w 0x5c476c85210316 0x2bac5a041718c82 0x1d2c50e85690ade 0xa0e00b85d3072a))) (q (q (w 0x5c2e98bb71569 0x145c14186bf0a2e 0xe54021855302e2 0x8400b85d30e4a) (w 0x5c2e981b282e3 0x82c38981708367 0x5c610e827104ca 0x174c006800b024d)) (q (w 0x2edc6484127802e 0x4092141c0170ba6 0xafc1e486f104fa 0x6347e886bf0506) (w 0x2d3407d83852026 0x87400b85d3024e 0x1c4c105826502e2 0x6cc43340fb84e2))))) (q (q (q (q (w 0x145c4bc836d156a 0x49e14780211332 0xf5c80084cb1311 0x248c41180cf0ade) (w 0x2a9409a8f8d12a2 0x844cc85d304fe 0x6341c28965051e 0x5c3898fd10dc6)) (q (w 0x1c4c4dc8e9b04de 0x24ea0b8c965024e 0xafc16883c904fe 0x3f4438986e302e2) (w 0x25940938385031a 0x82c00b80fb04de 0x3ee10e827104ca 0x843928fe70085))) (q (q (w 0x99407d8713043a 0x10e13880170ba6 0x287c36986e70e95 0x174c13280fb0086) (w 0x174c0164043802e 0x30041c48123002e 0x30ea016c20b0086 0x21ec4ce84d1051e)) (q (w 0x272c34980211a3a 0x1d444e889c50eb6 0x10c00b875f12fa 0xb6021802d12d2) (w 0x27444e590131dd1 0x26f431687c710f6 0x267426889c50e26 0x25a414781310042)))) (q (q (q (w 0x82c600802d0442 0x2b046cc40fb8086 0x174c33989270316 0x26f461a87e9002e) (w 0x267426889c50e26 0x8844b4828f0042 0x10c1058c01005a 0x2a94487412781f6)) (q (w 0x49c4be9023031a 0x26f4078895501f6 0x88401080170e26 0x10c1058c01005a) (w 0x8a413d8702805b 0xb436980170986 0x10c0ea820f1396 0x130c10583811c0e))) (q (q (w 0x83c4e586d30e96 0x5c2e9802d0086 0x1b9c73740fb83aa 0x272c369874b01f6) (w 0x10c01681d5041e 0xa2016c0170ba6 0x22ac64c800d0012 0x55a014ca150e26)) (q (w 0xc2418581a5011e 0x9a459c8aff026e 0x1fc40cc832506da 0x1e444328a0310ce) (w 0x27941668c9110de 0x10c14781988087 0x10e33c818504d6 0x29bc113858b00c1)))))))) (q (q (q (q (q (w 0x299c3f88a03155a 0x1864338865026e 0x3ef200ac00d0029 0x28e466e856d1f02) (w 0x114436d80170ba6 0x23e03986db01f2 0x3e637481310051 0x3ee38981310309)) (q (w 0x10c7108fd11d3d 0x1ba438980f90262 0x5c2e985530042 0x843898214824f) (w 0x5c65338aa682af 0x2824049905d02f1 0x8ec1d882e51c8a 0xf1413c8237045e))) (q (q (w 0x1c4c0108deb078e 0x174c524818d1c42 0x5c44334185802e 0x1ba44a782c71922) (w 0x55c74f81850cba 0x40bc71081270e8a 0x1ba42a980fb0086 0x5c2e9871301f2)) (q (w 0xb40ea80210262 0x1b1c17b8cdc8087 0x4c400b85d30052 0x3e60ea82548053) (w 0xa3c166806113d9 0x26ec4b38ecb0a2e 0x241446e88af12f6 0x227c37e40619336)))) (q (q (q (w 0x42c07640fb8d56 0x3a441c585691c9e 0x1b1c3a580fb1492 0xa4098802100c2) (w 0x3e400b85d30e26 0xa601681d50086 0x6144a982c72029 0xe144b3828f205e)) (q (w 0x266c4dd80151932 0x4c471087130042 0x3b0200ac0170ba6 0x388400a86c71fa2) (w 0x5c2e987130052 0x23c01681d50086 0x5601680170ba6 0x540168a151c19))) (q (q (w 0x10e16589268053 0xa3c312869f0be5 0xc9438989bd09a2 0x25f44e8802912d2) (w 0x1d6c3af87511396 0x8400a899d002e 0x1fd443d819a80c3 0xdb4312870d0f8e)) (q (w 0x267426889bd12fa 0xa44b4828f13a2 0x18438980210262 0x3b600a80170ba6) (w 0x408c71081851801 0xa40788955205e 0x18438980210262 0x5400b85d3005a))))) (q (w 0x174c016808f01da 0x267200ac70f002e 0x3b9c06a401781e6 0xa63b384ae8043) (w 0x2ee2016c4d90825 0x123449585fd1002 0x6192b2 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,30830375736082308503060484),(1,9445872493556225515707),(2,309512516130751096919064748057),(3,1541621604640814286542195166150660),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,2089179),(11,1117009269243183173),(16,12618716977277428236319),(17,103371644088247579017216094),(18,12080996517),(19,121510263562434),(20,76473450434700800018784457),(21,145140367032329),(22,1540297599524495385),(23,255039224581416696507137130500),(24,4649830612427893991855439172001270490139328518),(25,136355549610105),(26,106663500767378),(27,106663836401810),(28,109414427410578),(30,13423018121),(32,11275534473),(33,1116976278525190201),(34,131954281685163),(38,15089778950057228369924),(39,140204377497835),(40,1144051209986597076),(44,13691617436),(48,76773431057995962069270588),(49,14942214005766452543494),(50,229256563884124),(51,2892119),(52,106663500832914),(53,106664373272722),(54,113812473921682),(58,9334926305739763105938),(59,1932092624157065238),(60,77378373754336014173937813),(61,7416460409127688241305),(63,614064203094353954395331903547),(64,1153060609002537121),(65,8781505959233354866731),(66,77380144857959665627627696),(67,36573400640615597048528916),(73,106663500767381),(75,64382716246792943017574548),(79,72543814273097507284762760),(85,10182836931263069331474),(86,10182981046451145187346),(87,10182981059645553156114),(97,1080987070704001230),(98,954848893111279762),(99,954862087519248530),(102,1540281106044280857),(106,1540284404780908575),(108,10201784466),(109,10604445847),(110,10604437650),(112,126456723087417),(113,139654688350388),(114,10330573028833030774804),(123,16711630906),(125,1153054011731828909),(126,623996741834678803559212351544),(131,7969853728537095381128),(132,7969822190145497145480),(137,1053937981793280162),(139,72846562340428466511110303),(141,9408924974309583626430),(144,959354142140342419),(153,75263786686757732990877842),(154,77378373754329416634458265),(155,13909408017268712341533),(157,106389051217824414873919509),(172,1148531166355374201),(173,84628054283738580041015304),(175,126458870571104),(176,2080936),(178,2096685877483586558475308638536604792697998417046825648132),(179,554662426678488025538321612936),(181,131955623403609),(191,594280740356724608933704540296),(203,864779649745649816),(206,1008911880453079192),(207,1008911880453062808),(209,11363464596172608692259),(211,11806208974138999431207),(212,126034132481866612198375459),(215,102266125508775),(218,1035951067718426709),(222,1541591888941272553707278082113540),(227,94569275629730),(228,98967590576290),(233,10847144907794660253730),(237,8523323606392395554974),(238,126455112851618),(239,1121522766086627540),(240,126455515504802),(247,9187383869000824176793),(248,58337459986447837324140680),(254,16644964552),(255,38365611197765780921311502653806152128594427559940),(257,66527030845493),(258,66527634825269),(259,136355549446196),(260,126455515504805),(277,11806208971939237896224),(289,4787126568747871563520468321624224),(291,9408956496758196150447),(292,15385147560759206092853),(293,6491123774564741343056225133461536),(296,569513173714946503224784642201),(297,8486331029157569642632),(299,77380144848943669340111016),(302,136904634491092),(310,11216124826914795126824),(320,103366643802266),(322,846779545894019226),(345,66800678647564632935727268),(353,1116991671687913513),(362,9372081025208444158132),(365,7859218307790176329881),(377,1121528811856863385),(379,1085498367852109997),(391,131956832010312),(392,3468402265407330238484),(403,11363460092572981239833),(406,1711436584387567645),(432,1135012671898730676),(433,14228742341),(440,5152358508019875140169342958084258),(443,14462598669197799194630),(454,139650863194298),(468,12544930000986281050165),(469,139651869827258),(471,9334921801040624099485),(473,17047535715),(474,77681453772978409536954504),(478,3434429106416450869538842444045957745015308292),(489,569483248557709473859642834972),(490,3652793136153727483908),(493,119860593516741),(502,990910679573176515),(504,8302025742198999892116),(505,954871434978828435),(506,130306356609221),(512,139103993340097),(517,113263121064130),(518,126457663258823),(519,126457663250626),(522,126458870571097),(543,8539877397150623018251541989605380),(560,242665567545643949252132880409),(561,12986944728738331992133),(562,12986944728738331992096),(563,9335043405377388781716),(565,72846082666532455566549145),(566,129661279064764051601571908),(579,12175328514744127152194),(581,58492846981491014125376546817803092000),(582,1396255534542422078),(583,1139531116745236676),(588,83419460514522278003908626),(589,8855500134100294574284),(599,77380144799411771899814089),(601,1153060608600146101),(602,2292152470062705267505270049783812),(604,12396716465226540220488),(614,1008921229322191048),(615,1139547610761666747),(618,14351949740946371952644),(619,229254751756307),(629,762599174861357561160967536676),(647,231453775061042),(652,16711901396),(659,34155954870293305429237833),(662,1008922878186299481),(674,1153058408905384089),(691,990912328102043799),(711,1947341606001797778061369811271684),(729,1135030266232520916),(731,8633932013241286017178),(734,37782326334113491792052244),(743,77380144799410672119652512),(751,139653010940122),(759,554662427453287320824640118920),(766,3449143),(767,1157548814259364036),(768,1071985916682657967),(769,563009331411771418),(771,1058472919582498986),(772,72846451614928575923609761),(773,77380624486807583925461150),(777,188022797279257),(779,563003284097818649),(796,126035128795223068785655858),(805,4543804502870746586786549281783956),(815,139654084493415),(819,309504657153562302308401020950),(822,16644964520),(825,170428664864793),(858,138554573168874),(859,1071985916682657962),(862,8892389109849510027427),(876,1121499123700572329),(879,112161730027669),(880,113261375971486),(896,77380661380311125581226160),(902,237501088940082),(932,16040845503),(938,77380586944738410820444185),(940,954869236425367636),(957,12987016787981905911881),(958,9335034398176925941915),(959,14499438098204019703812),(960,1769969080590188548),(961,14647012050793696116740),(962,14794586003383372529668),(963,14794631044877875544068),(964,1540282755714842649),(965,11363577184513824161817),(966,139101912670389),(968,3547457),(969,106389051217826615239647257),(971,170980635459634),(973,14315015698961427202052),(974,2271818057305997054198241195851780),(975,14610163604140780027908),(976,29621708139352918277373974),(979,14351918195407746891782),(980,145655974592827369775372087065332959723524),(981,14610172612439680614406),(982,233103042428978),(983,227055728476210),(986,3350805),(989,3514649),(990,3547417),(994,120960977551519),(995,231453774987314),(999,1004412131129745566),(1006,3416373),(1007,3449141),(1008,138554371817629),(1010,3547445),(1013,15906611389),(1014,3468384247708943605785),(1015,3547447),(1016,3416379),(1019,1117024662003662994),(1020,3187007),(1022,14647012060140618694660),(1025,1148557009375559900),(1026,3383643),(1027,235302065684530),(1028,3514711),(1030,3187019),(1033,3514715),(1039,74961259993876903796998308),(1040,3449173),(1042,959370087072440473),(1043,4464548966684787482649),(1045,1589822351414542361),(1046,3416411),(1048,229254751731762),(1050,7342349128574266130488),(1053,1711436584052072493),(1058,3514721),(1060,3416421),(1061,999920078253678739),(1063,3416427),(1064,3481963),(1065,139650997174418),(1070,8117553799512148492474),(1071,463922444840378441),(1072,139654890078317),(1073,2398355985748044677158),(1080,130857655943341),(1081,3615985225196059975705),(1083,4612231013361833705528),(1089,16644882600),(1092,1387144423384981540),(1093,13423149177),(1095,1261091464453488645),(1096,1062978718233215141),(1097,1117015864970518580),(1099,136354475475033),(1105,9371954918369550155922),(1114,126458804101314),(1115,14966522007),(1117,76473450290568017609162921),(1119,1085498367852232860),(1120,8892402629444485013660),(1123,17047027833),(1124,1144037465285173341),(1126,959372835851509917),(1129,72846562344929316084162736),(1132,1071985916682657955),(1133,11806479192865622130736),(1135,1004421478052601992),(1137,9150593986731625611357),(1138,1085496716369977517),(1140,1396149973305196582),(1142,1053963273782206618),(1143,139653010899039),(1144,563000535318700052),(1146,37782510954696409776357408),(1152,7859218298442515480729),(1157,1144019868669714465),(1159,136350717116519),(1160,98967321780281),(1161,98966248038457),(1175,98966247579705),(1176,105564391546944),(1177,1153058408301404313),(1184,7416383844085530919065),(1197,12618716944291878076498),(1259,136354475966553),(1262,136355549855864),(1263,16644964582),(1265,123158725075033),(1268,131956428709984),(1269,1080969471806275641),(1271,3121461),(1272,14462598659850004201478),(1275,1711436585125814325),(1276,72543814291113555061686408),(1277,869299194237984922),(1280,139104127639708),(1281,3383607),(1282,210470662604424519479910858758),(1283,1541626551262151142884897198227460),(1285,14351864145614343290884),(1286,14499483139698522718212),(1287,1148557008972775612),(1288,1071985916615409820),(1289,9445872506752915439803),(1291,139103053766828),(1292,2810197),(1293,131956832206944),(1296,2089200),(1298,12654903335411828588576),(1299,29319919527920164615495705),(1300,1396149973103820825),(1301,841856053016797495743725871155),(1302,28413003757230016550027289),(1303,37782326334113491792052265),(1305,140754468577483),(1307,1630371791967707210),(1309,1540282755714842646),(1310,69520023840402804930003080),(1311,1540287703517167695),(1312,65289410679062857581273236),(1313,1387210943570026501),(1314,1711436584387829820),(1315,3416405),(1317,1866199586675567109017255218135060),(1318,3514709),(1319,139101912703165),(1320,544757999817130445397331189810),(1322,15436029957),(1323,8892199939422498898056),(1324,9187564022331767832712),(1325,66526359494661),(1326,77380144655277889508679840),(1327,4464508416693539061798),(1328,1148524020402397338),(1329,1400655222199984169),(1330,9187383865151929393300),(1331,3416445),(1332,3121529),(1333,139104395894977),(1334,9445881516151260635312),(1335,1711436584052072507),(1336,1751945887061426180),(1337,77380144857966263972520112),(1339,77380144655278989221634208),(1340,1144036913785069742),(1341,4464548950739855573017),(1342,3449209),(1343,2629943),(1344,990910679573176521),(1345,1013428677710029001),(1347,102265856663610),(1348,11843079942089057124372),(1349,187475121897532),(1351,113262516822174),(1352,3121493),(1353,139104396091548),(1354,9445872508949925273776),(1355,169882935853116),(1356,1153060608667197621),(1357,986392784549527699),(1358,1139540462862295221),(1359,5152286700545276938076909480935506),(1360,72844901930781155104465056),(1361,869297544769216676),(1365,983045),(1366,3383639),(1368,3449175),(1370,206716306915393),(1371,16711581748),(1372,186925097590789),(1373,1693419986854879285),(1374,11363640236558076231700),(1375,1139516820946329748),(1376,77380144799411770624311449),(1377,68010047216050380687458440),(1378,9445881516149314232496),(1379,1153054009651191984),(1381,3800398608442230980633),(1382,15436677288),(1383,16107765928),(1385,1153060607593291933),(1386,9445818460257039810735),(1388,1067481769648562348),(1389,1153060609002741948),(1390,1153058408301600937),(1391,1711436584052072501),(1392,71032472490597288967921810),(1393,208915598762076),(1394,12618036868861905223753),(1395,8043739782374401204373),(1396,102762273749971679968665625),(1398,69822882466592219106410649),(1400,11363739320698083385380),(1401,1441187618846318624),(1405,208915598762044),(1406,93997229354213564211183624),(1411,1396151622572638230),(1412,1071986469458370723),(1413,12544200349672429731917),(1415,1148557009375559868),(1418,1531274456747122708),(1420,1585320401255964752),(1421,1531274456747122756),(1422,12544222869869992517705),(1423,128657827389637),(1424,3468402263757861330969),(1425,3615985225196060065842),(1427,1139543212782231701),(1428,3088727),(1431,15705358435),(1432,4612172461069388365877),(1434,9445881516149381128361),(1435,1071983718196175017),(1437,1396151622572638246),(1438,1396172513696243753),(1439,9187383865151929393302),(1441,71032693928104960407732383),(1442,1531277205794627652),(1443,923343489412317364),(1444,139103322218668),(1445,139103053717676),(1446,126456723087424),(1447,15495828025202067570717),(1448,1153060608599883932),(1449,131957302050973),(1450,126458065264724),(1451,8892402623947866644656),(1452,119860995194963),(1456,123156108107928),(1457,8892344063958369771673),(1458,11363937476332707291186),(1459,1058450378654703779),(1461,1062978720179642575),(1462,7969930299079092674713),(1463,1711436585126076507),(1464,1153058407294771353),(1466,60755311598650549368701076),(1468,15436415097),(1470,1396146674166276143),(1471,1544803397839364149),(1472,188574633525308),(1473,992850883495799136721865670660),(1474,1153054011731583152),(1475,1135043461243666541),(1476,209463542431797),(1477,1008926177526521949),(1480,8744810636617775857818),(1481,1071986469458534605),(1483,132507057873052),(1484,122608164495519),(1485,16107864148),(1486,209465085984824),(1487,116561655308372),(1489,16711843924),(1490,1153054011597381808),(1491,1153054010724966576),(1492,77378373745326615895974041),(1493,586854611130726402679532593324),(1494,131956832108628),(1496,1153060609002922172),(1497,9335137974922652352688),(1498,65289410719595254227607702),(1500,96717644530288698296016921),(1501,1540297599323095065),(1502,69520023822389505932148872),(1503,139104395993269),(1504,15121510078609214046209153087049875460),(1505,77380144848952466238668976),(1506,17047691432),(1507,1058456974851915943),(1508,17047691366),(1509,140754200231989),(1510,229255355711538),(1511,123159531028569),(1512,1878059874593038386),(1513,131405465313438),(1514,14647124667723489001476),(1515,17047535737),(1516,120960574455897),(1517,7416419876731041923225),(1518,9445737374571684036767),(1521,96717644530287048760139807),(1522,1540282755513491478),(1525,1693419986855043128),(1527,136355146301539),(1528,3579091739247865405465),(1529,1148557009375371445),(1531,12544200349672429494291),(1532,10441199443482421362692),(1533,1540282755513016339),(1535,9445818463005819019437),(1536,1117005968963780728),(1538,66801121355896757796634760),(1539,1008921229322182856),(1540,208915598319661),(1542,1032513932520806920036964327474),(1544,98966449619093),(1545,130857723322443),(1547,11585325427914766245938),(1548,96717644530288698228908057),(1549,72543814291112455550042248),(1550,126456723021888),(1551,1540282755513491526),(1553,106389051217824416216391709),(1554,7379490355938111815832),(1556,12544200351321898524740),(1557,683372221236001323004608028690),(1558,9777116656828877504516),(1559,67103500542409781271888052),(1560,13624737989),(1561,990910679573160136),(1562,1878059875398467634),(1563,187473309876274),(1564,1139534415280119956),(1567,14056842373115293614154),(1568,1540297599323119638),(1569,77380144857966262831554733),(1570,12765570287955625025562),(1572,72846082657525256110481568),(1573,1153054011731607661),(1574,113261375897751),(1576,1396146674166259734),(1579,229253677752355),(1580,633893310309008307953239031960),(1581,7890624882221308542129837755727878),(1582,995398884292640925),(1583,17047617766),(1584,209463542431794),(1585,104466155413658),(1587,17047535784),(1588,1724175665335251888982071854546948),(1589,76169411041232688092774554),(1590,139650863153215),(1591,17047617639),(1594,17046896663),(1595,1751954682080706564),(1598,8892199939422498881672),(1599,1139543212715417813),(1600,1085497268340482223),(1601,11363487114170745634861),(1602,37783396461460141648576565),(1603,869299194237984938),(1605,544989436686303282),(1607,3615931167705135464473),(1608,206716306890808),(1609,242662847204281874212022796308),(1610,4464508427689594912790),(1613,2892087),(1614,4612231004565740724277),(1616,109963243364409),(1617,37782326433197631597879346),(1618,170428664815647),(1619,1693459023209111640),(1620,114857324944339654165405749),(1622,4464548950739855515677),(1624,12544348970109601751060),(1625,1711436583985127484),(1627,12544200349672429731907),(1628,1711507513289703484),(1629,1062978719441445071),(1630,1540284404982284310),(1631,9445818464107209957583),(1632,905331286368460871),(1633,1540284404982284358),(1634,1540287703919845449),(1635,1062978720179380399),(1636,1387139475112747028),(1637,1085496718316322982),(1639,14020088505352482988085),(1640,1148557009039925468),(1641,9187325324954648723604),(1642,75263786578667493039292573),(1643,1008927823371681944),(1644,8154442768665032343698),(1645,9445602264932790018197),(1648,119857573224594),(1651,130305551278274),(1654,72846082657525255842046112),(1655,1153060609002799291),(1656,139104395993275),(1657,932356736383549611),(1659,76170813002788934685343770),(1661,995407680587128986),(1662,112162871140533),(1663,918837140670292132),(1664,1153061159295451316),(1665,1139515171880214698),(1666,9445818464107209695401),(1667,8486475165788941131912),(1668,990910679572979865),(1670,990912328102273171),(1671,14056711752231344865312),(1672,14462751801482010001480),(1675,1148557008301629628),(1676,1058467972988494019),(1677,1035937873578999897),(1678,1711436585125814331),(1679,7708172375834577044036901709504594),(1680,206716306890817),(1681,1711436583582212125),(1682,1711436583582310429),(1683,11363757335096391540756),(1684,1153060609002922204),(1685,6789212563826609037448),(1686,1711436585058967643),(1687,1396146674367512598),(1688,11476992165),(1689,1711436585125765173),(1690,959366237774971033),(1691,4612172439626495467540),(1692,810737553594581141),(1693,1387177409069359140),(1695,1396148323836280854),(1697,1153060607593291963),(1699,972891332455989384),(1701,7969948313477736579208),(1702,69521204576157404262580360),(1704,77380624522845728739565748),(1707,140212620182001502139912407818019291578372),(1708,9298023808193998979221),(1709,4543794602070552273357612181078166),(1712,9298167940976408666268),(1714,72846562218810382696652936),(1716,126457259958374),(1719,131956831895610),(1720,4612172461069388365874),(1722,15436677241),(1724,17114398841),(1725,12483723315),(1726,2089160),(1727,9445818464107209695407),(1729,8523224523902394065032),(1730,1153060604975882388),(1731,873787398823288983),(1732,123159329726664),(1734,1693479916614393944),(1735,8892159405376853581960),(1736,77379554481075716529324191),(1737,126455917781044),(1738,113945870671121725149085725),(1739,229255355711547),(1740,136352864600167),(1741,120960977461407),(1742,1711436585126027349),(1743,864779649745617045),(1744,72846525401904322818277536),(1745,8670983144969795371167),(1747,119860459299015),(1748,1121528812863496361),(1751,846820508370924167308899942482),(1752,123709890928812),(1754,1139541563380416668),(1756,1445724207110955067),(1757,1067474619869798548),(1759,103915929772194),(1760,121510733455532),(1762,1085494517682479270),(1763,102762089264516544363667485),(1765,6678514083336373452936),(1766,1148557009375428795),(1767,1139532216055341243),(1768,139101912670395),(1769,112163139592379),(1770,65893504672012992762839186),(1771,1148557009039925461),(1772,8781713157804248031390),(1774,1153060609002799285),(1775,1121499673456353443),(1776,8892398125847408255189),(1777,1153060609002741941),(1778,105563317805113),(1779,139650862145595),(1781,112163139592373),(1782,76473450488743443375235225),(1783,76473450412163558012264601),(1784,633900563900765432433706762409),(1785,1157562006049824932),(1786,1067459227311104173),(1787,8892402629995650212009),(1789,1013427025690697876),(1791,1878069771338784859),(1792,864795043109781656),(1794,1153054011731345489),(1796,9335137999663073337517),(1797,139651802579102),(1799,9445818463005819003055),(1802,6936804533563641110676),(1803,1540297599524495430),(1804,923348437818695816),(1805,1153060609002479789),(1806,9298194960917522522197),(1809,72846562340426815028764842),(1810,8892402629446632571036),(1811,138554572243065),(1812,8117526769666905809044),(1813,123159530635353),(1814,64080005230591513344573586),(1815,139654621560921),(1816,12544930007587377619012),(1817,139653010849881),(1819,17114677347),(1820,959372836119945369),(1821,8080547696631610581147),(1823,1040442578087477443),(1825,534854176828936405283429826696),(1827,136354475868249),(1830,139652204798041),(1831,129758144225455),(1834,17047617657),(1835,10330613578824077746196),(1838,3800470677031989239849),(1839,17047535816),(1840,17047683312),(1842,986405429872664729),(1843,846776247090618516),(1844,136355549495354),(1845,139650057314361),(1847,113812339941562),(1848,11584848046354197815322),(1851,116561655308377),(1854,918837140468826260),(1856,544989436686327864),(1858,1135030259722166361),(1859,121508182917277),(1860,918840439003750548),(1861,1148521271623278765),(1862,855786745685713044),(1863,138552693194835),(1873,9408924974858399916207),(1874,77078356138423476800716986),(1875,109961364316249),(1878,1062978718233108643),(1880,72846082657525255842046111),(1882,139651399491673),(1883,846777897163530409),(1884,138553901154425),(1886,102762273731957281459183645),(1887,779216205366214819),(1889,136352328220729),(1890,9298194964216057405525),(1891,74960485181075215703277716),(1893,1080969471201894459),(1894,633893007081312119729128022171),(1895,1139540462862434485),(1897,3615985225196060065851),(1899,864793395117137981),(1900,116558434082905),(1901,136353670168665),(1902,1058469622255935695),(1903,614076294566510711540081262744),(1904,1144019870548959289),(1906,990910679572783257),(1907,17047388243),(1909,9298167936026860560442),(1910,1013430876733087897),(1913,1035933474257100859),(1914,69521204558143005752893593),(1916,9298212978621948969053),(1918,842268249215500451),(1923,1062978719441445059),(1924,105564391546937),(1929,136353669906515),(1930,138554169589859),(1931,77380144655278989490118816),(1935,9150449850652828827709),(1940,995415928467857573),(1942,74961665948361060144152757),(1944,1711436584051974189),(1948,986405429537317021),(1953,9408924951216685138086),(1954,8265096218102433816648),(1957,69521536653583375001239576),(1958,954862085169905721),(1963,990909029164687507),(1966,229254751731765),(1967,105563922063512),(1968,9335137998564702781628),(1970,8892344075503443386521),(1973,5192893616666457123424463413010607),(1976,8670956115124821647541),(1977,8670969634171584471212),(1979,8892389092256921264297),(1985,77379554359467530467483801),(1986,71335294173751263377039523),(1988,72846082535912671397879968),(1991,842274297536159913),(1993,8670956115125022998715),(1995,1153060609002791125),(2001,990909029500231833),(2002,9445872508950931808405),(2003,633893007081312119729866277033),(2007,8486511163793929453657),(2010,8301940156211544694937),(2016,70730278001255318868623512),(2019,25692219556204164505796614),(2025,846776247090651289),(2031,77379554490089513994952861),(2035,77380661380303428932599994),(2041,120410080493661),(2052,93700901641088210332770345),(2054,58337681405931763935813792),(2056,1035937877941231674),(2061,131954281226304),(2062,1008911880453079195),(2069,106663836426386),(2072,99517682000020),(2073,139652205445189),(2076,17047289959),(2080,29622077177831479294066738),(2083,1153054010590732464),(2085,14610325754071686414408),(2090,628933990048397569841592680498),(2094,116558635663509),(2096,1144052858045079645)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2467373 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x136c2e383fb0a0d 0x1f2c3e6877f00c6 0x1bac39e408f83a6 0x15d451340ed95b6) (w 0x3c62f489ab11de 0x33fc060823f00b1 0xbac07140f3855a 0x3e62d5878c81c7)) (q (w 0x49e1aa87650e71 0x149a098c4d31355 0x33020abc5e911de 0x2d1470b85f107c2) (w 0x21b45238aad108a 0x5c628b886710ca 0x61606b818916e9 0x6664e98a571ca9))) (q (q (w 0x268471885831515 0x150c29e83e1136e 0x12ec2038431085a 0xc840cc81d91c16) (w 0x2afc1568e8913aa 0x1c44177803f030a 0x101470c8e888333 0xfc6c1819910a6)) (q (w 0xedc0fc419985de 0xfc01a902b16ea 0x2dc44ef403585de 0xbbc156827f0772) (w 0x1cc2f082468337 0x150c38a81e1002a 0x6961778a651482 0x277a0ccc7130331)))) (q (q (q (w 0x277a0d9c47f0e0a 0x6cc21684a5170a 0x1d2a0d9c6e10976 0x98438a80150bc2) (w 0x2dc40cc81b300e6 0x6540c483a50776 0x7941568e89007e 0x7820d9c2ef055e)) (q (w 0xabc0e081a500de 0x11fc46941a585de 0xf2425d8775085a 0xd40c283930dc2) (w 0x76432686511c32 0x29042a181a50e26 0xfc0f281b314ca 0xab419f8e89157e))) (q (q (w 0xd617782af0382 0xd40fc81990335 0x277a01ac03f05de 0x385402c418584fe) (w 0x63c23b81999bd6 0xfc5208431085e 0x2a3c1e0419b85de 0x1cc037827303f2)) (q (w 0x3ac01a41a5977a 0x6ce3ae8a5c81d7 0x74e20384bb0859 0x7560ec827303f1) (w 0x11dc6f5900d00b1 0x101405d8431085e 0x5cc0c480691482 0xfc6c180eb01ae))))) (q (q (q (q (w 0x2c406e40d785de 0x3134203819b03c3 0xbbc01f81d501ae 0x9e40d240d781d6) (w 0x24c1f48deb00b2 0x6960f080348337 0x13441888ed31dd5 0x23bc5d68a1b0a26)) (q (w 0x1cf459789df0e1e 0x11ec2b383191122 0x16455084c508f2 0x71415483f707ba) (w 0x24c0cd8253085e 0x1c4683816d02e6 0x26c48080d7007e 0x6940c48a410176))) (q (q (w 0x3532049c0eb05de 0x62448080930026 0x3ac01f81a500e2 0xd54716409381ae) (w 0x2ca462040d78382 0x2ec0c78a4081d7 0x12042da416d85de 0x6961f4842e8337)) (q (w 0x7860e2827900f5 0x1d40d2820b80b2 0x2c405f816d01ae 0xfc1778093020a) (w 0x1e43b289de834b 0x34139840506aa 0x35c03a81890806 0x41405880bf02da)))) (q (q (q (w 0x24c5da803f05de 0x2a3c0f789de80f3 0x34139840500f2 0x1d45da81890806) (w 0x2c405f816d01ae 0x24c01f82ef020a 0x2f6c12f88ba80f3 0x100c006827300f2)) (q (w 0xd545da8189034a 0x2fc0b680d700ea 0xbbc04981050162 0x542f24075807e) (w 0x7c400540798bc2 0x2b0c03c400b8382 0x24c5da8189007e 0xda06bc03f11be))) (q (q (w 0x1ec21881ab0806 0xfc13f84c103f2 0x41405889df05de 0x696049803f05de) (w 0xed41df8ddf1779 0xbbc01f81a516e2 0x1cc0498bb50312 0x10c425d820a834b)) (q (w 0x6940b6803f080e 0x15946b08d06834b 0x144c769896c8357 0x23bc50d8bad09a2) (w 0x1a244ef8b2f0e1e 0x16418a847b098e 0xaa45478bd304b2 0x341c12981f9038a)))))) (q (q (q (q (q (w 0x3384006827307ee 0xe420283dd0356 0x35c0d281890016 0x2b0c0b680bf00ea) (w 0xfc17781050162 0x16201cc093176a 0x10bc4fc84771b1e 0x346a540759a0e)) (q (w 0xbbc08280bf03aa 0x24c5da8189007e 0xe403a8039034a 0xfc561816d034a) (w 0xda006c09305de 0x131c5ed842d07d2 0x164177803f04fe 0xe6177803f1b1e))) (q (q (w 0x2c006854713be 0x10b2005c03f05de 0x277c26386ff08fe 0x66413981f917a6) (w 0xfc00580b10012 0x26006854705de 0xbbc01f825103f1 0x1d62a381850017)) (q (w 0x2dd206bc06f001a 0x24c17780bb031e 0x240398074820b 0x26006810501ae) (w 0x2a03acbd713a5 0x9fc03a875d166a 0x151c004841b13be 0x27c71f4009801a)))) (q (q (q (w 0xfc004853d0a86 0x342a387f7001a 0x24177803f1b06 0x27e1f487f680eb) (w 0x27c03a84050fed 0xfc6c1800d0a8e 0x78402c800905de 0x2c401a400d820a)) (q (w 0x11fc37f400d801a 0xd626381d30d9e 0x2c401c84052055 0xd4370818901fe) (w 0x3413f8a5700f6 0x7546c181e100b2 0xfc04981050012 0x75c0e4400985de))) (q (q (w 0x9fc1778a5700f6 0xb52006c03f0012 0xd621686ed0d0e 0xd4327841b1ac9) (w 0x14f407f80c707e6 0x5cc1c287690ee6 0x8f412183cb020e 0x34029823f0462)) (q (w 0x295c03d86e10312 0xbbc0ea800904fe 0x6bc5e3400d807e 0xe63f58a98806b) (w 0x267a03ac6351061 0x2e2c4d489b50ae2 0x24e32c8bc880f7 0x268426985191355))))) (q (q (q (q (w 0x24c33789d2813f 0x33c28f8cbc818f 0x41675b805881af 0x41e1918a8915e5) (w 0x26044ac8d2713a9 0x318c6ac831882db 0x41e1438106830b 0x2d620c4cde711d1)) (q (w 0x3b9c00a819989a2 0x6ae2688994834b 0x27520f0c571144d 0x19cc4b041ef9192) (w 0x3c20f8c975123e 0x80418440f189b2 0x82e02985b88403 0x20c2107c08b0c71))) (q (q (w 0x83c055829d18ee 0x11a43cd87870f66 0x1c9c276822d0272 0x299c52384d31966) (w 0x83e1718f8e8273 0x8563b8854115b9 0x87621d86c10cf5 0x26c05f84ef1341)) (q (w 0x18840a581968443 0x36e446d42278c32 0x8b61668bea8453 0x7ea075c0eb1921) (w 0x1be45ed82098412 0x17bc038806f1a0e 0x14fc01f8b7105ea 0x90e32b8c00846f)))) (q (q (q (w 0x91e26d86331061 0x36d2128c7691761 0x3342129c0530426 0x95668b85a70482) (w 0x97e05e81910201 0x289a132c5a71a51 0x1c3c70542698b82 0x9be13f8b5684d7)) (q (w 0x56613581591801 0x1c644328aad0059 0x9c6500873c805b 0x90a0acc1591c15) (w 0x8bc0fa424384d6 0x9ce2698638845f 0x1ce2047c0d3011d 0xa0e3a88cd101f2))) (q (q (w 0x1bc0b7821f1a05 0x3043568b910252 0x3adc15680f30172 0xa5e1a582eb1bbe) (w 0x307214ecdd51a05 0x1d843b2897b0e22 0xa963888c5e8547 0xd2c14e42d58ec2)) (q (w 0x1ac034826a853b 0xe4418c42dd80da 0x1b9216fc1290502 0x1d8422486850e22) (w 0x280416e805900e2 0x1d3416f806f043e 0xaac0d682310eca 0x209428c80b1053a))))))) (q (q (q (q (q (q (w 0xd2c17682ad0176 0x1ce4240873a85bb 0xa74118805905ba 0xab428c80bb0162) (w 0xd2c17688250556 0x53c0d68cd285bb 0x8d45a580590266 0x1ce439d848119b2)) (q (w 0x14c66a42df8696 0x2e4404a8d8485cf 0x3c1738b5100b2 0xd2c39c873b0902) (w 0xbe62ce851885db 0xd2c39d82ed05be 0xb9c0628cd285bf 0x31609981ad0462))) (q (q (w 0x3145a582311be5 0xb741a582f919b2 0x1c7407940c585be 0x2a7416f834b00ae) (w 0x11fc36f4133818a 0x123a173c4f909fa 0x3cc573847f0e36 0xc740b7871d055a)) (q (w 0x31454e834b1a06 0x9640fc42ed85be 0x6b469886ad043e 0x14ec15580f3007a) (w 0x11416e834b0e42 0x11616f87610eca 0x96650080c109f9 0x11fc2478297159d)))) (q (q (q (w 0x2a743b082590d72 0x104219425985be 0x11fc23d848f052e 0x86c669429785ba) (w 0xa5c02c86b90182 0xd2c176804504b2 0x31454e82df0ec2 0x78449540458266)) (q (w 0x38ac4db89a11356 0xa8c28c88ef0332 0x1d343b182dd008a 0x147c513404585be) (w 0x3d5c1b88b1e818b 0x146417c884b1a1a 0x3c16f874d0eca 0x289a099c0450022))) (q (q (w 0xab439084fd0ade 0x268212cc51f0172 0x136428f825903c2 0xa8c4db89ab1256) (w 0x23bc02282dd0696 0xb7c3b1874d0266 0x4ce23f84f8808b 0x78639d85ad16a1)) (q (w 0x29da12cc5250e31 0x544b9429785de 0x134c6b842a39302 0x2fc29c8c3885bb) (w 0xbb6337896e85bf 0x32f217cc0c100b1 0x1e22182c9b71c5e 0x250476f430b8a4a))))) (q (q (q (q (w 0xc462658b34861b 0x258c4bb86731241 0x1874265854e8627 0x1b3c0ac43158c3e) (w 0x28644ad43298da2 0x7e219ec1a50752 0x82629f803d0412 0x1a341a0cda31b4d)) (q (w 0x26421a8c6c51996 0x1c0c26583658cde 0x6221b4c6c513a6 0x3b621b8c8db14fe) (w 0x5d46d8814f01fe 0x1bdc0c386210c46 0x3ad21c7c511172e 0x1b141c786fb0996))) (q (q (w 0xf342bf8164871f 0xa1c56f8c0918ae 0x25644d5845509b2 0x1640968cff1b46) (w 0x22e434286fb08de 0x1c4362890d11ce 0xea653389d502aa 0x32406780ff1255)) (q (w 0x25640b68d2f0136 0xacc5cc861e81ff 0x61c07f81870692 0xea43548b970dee) (w 0x21943ee8a03155a 0xdc44b68ab510ce 0xb340e5838f13aa 0x5b64e982671302)))) (q (q (q (w 0x1cfc0d7846f1ba1 0x2d2434386850df6 0x7940f5816d0d4e 0x9fc13d86c503d2) (w 0x132437d416d86d2 0x144443b41af8d52 0x36c431142b38c46 0x1c6464885111342)) (q (w 0xea62b78726871f 0x187c15983211731 0xacc43d83a88567 0x8a44b6838f14fa) (w 0x1a3c35386f713aa 0x332c1a081870d0a 0x2604166826702da 0x6bc02c89d304fe))) (q (q (w 0x5b61b4827b0d8a 0x52c1d48a69071d 0x64449542b393aa 0xc621c7c259071e) (w 0x64470083b19ebe 0x79467f8958876b 0x128c66589f703d2 0x219c53383b50c3e)) (q (w 0x8a44b682b3071e 0x1bec34786a713aa 0x5b40ac83910986 0x260416681af00b2) (w 0x99c13f827b04ea 0x5b636289d306d2 0x14444d0857b1939 0x6144ac861b07e2)))))) (q (q (q (q (q (w 0x79408c8cff19f6 0x113c665803703d2 0x23643428da7093e 0x1544ea89810d8a) (w 0x5645b589ab0722 0x3ad438c418584ea 0x20040e58a7d1b8a 0x6144b688db06e2)) (q (w 0x260416689d502b2 0xd420c2c27504ce 0x1ffc0e587f1182e 0xa3c19288db06e2) (w 0x99c4c0896d18da 0xd04665422984f6 0xd062bd89a08567 0x148467d8c9d14a2))) (q (q (w 0x10b4431899106d6 0x26ac1ed82870666 0x194467f8da312b2 0x72c0f481e503d6) (w 0x8a408a86850566 0x1b1402a818500e2 0x99c4c082cd13aa 0x32c44d0418584f6)) (q (w 0x3fc157809b0172 0x219452387dd1406 0x2644290871910ce 0xb344ea8651085a) (w 0x325207fc1cb1302 0x1364219854318ea 0xda114c3f70816 0x1a14238844901fe)))) (q (q (q (w 0x75c0f481e503d6 0x61471289ab00b2 0x268201bc27b0d8a 0x3fe288851709f2) (w 0x8a464a803f18e9 0x112426c840b01fe 0xfdc342847308e2 0xb3403880371996)) (q (w 0x38944d580591302 0xde13d86c5030a 0x16401b8b9302b1 0x9d413d86c5030a) (w 0x2c6c1488c68806f 0x20ec13980a50116 0x21c4958a4714ce 0x26840c588670af6))) (q (q (w 0x3fc27c81590e32 0x1a14238844509b2 0x22e402a8e251356 0xb34362890d11ce) (w 0x3fe13a827b1302 0x280c583831912d9 0x24ac067825910ca 0x6440a4813f0722)) (q (w 0x185407f8059030e 0x9ec13a80370c1e 0x1d9c4ea86f90dea 0xde3b98981059a) (w 0xfc42df84090951 0xc644d0895b0282 0xc844ac857b1fa6 0x21dc4fb87270d06))))) (q (q (q (q (w 0x25b44d586b709b2 0x2ab41d48d1d1dba 0x1c64433886514ce 0x1a3c16689d50d8a) (w 0x101c5b140ff972e 0x148429289911256 0x2604039839101fe 0x24ac6d88ee481ff)) (q (w 0x144428b85251342 0xa1c1998b64830b 0x2eac2058959061a 0x8643038da707ba) (w 0x3fc0ac81d91996 0x34744b683a90fba 0x61438c886714ce 0x26041668b970d56))) (q (q (w 0x1b1437f868f0ee6 0x1d9c4ea89d3006e 0x3044d040ff82da 0xc844ac857b02a6) (w 0x26ac43b89f70e4e 0x1c644338a6713aa 0x3fc08a81871686 0x299c1d48d1d12da)) (q (w 0x1aac0c2871910ce 0x1b1437f868f172e 0x1dcc4c082cd13aa 0x274c0b68767006e) (w 0x40cc2bd8b1a81ff 0x26ac1ed84f91342 0x5641068058830b 0x34646ec85691c76)))) (q (q (q (w 0x219c5238185022e 0x1a144c885210e32 0x1bcc26184cb0d0e 0x3fc30686050c22) (w 0xb343b389d50d8a 0x274c0b687731302 0x1aa426486fe81ff 0x274c0b6803701fe)) (q (w 0x11bc34240378d8a 0x1b1435486ff01ff 0x7d41718024822f 0x1334343841d14ae) (w 0x1bfc08b8ccb092e 0x25b2012c27f0d8a 0xa3c4d5816d9f26 0xaf415d830506d6))) (q (q (w 0x9644328a03155a 0x3449582d3019e 0x274c3428495180e 0x9fc36286ff022e) (w 0x9601b80250396 0x274a0c2d0331c61 0xdac0b641e586ca 0x26c4ac848d1a6e)) (q (w 0x25b20b6c5011e72 0x214c69b836b16ce 0x2dc0a68959091a 0x332a0f5c09b0182) (w 0x256420b8d2f0396 0xfac0f58e8909fa 0x9644328a0302da 0x399449582d3019e)))))))) (q (q (q (q (q (q (q (w 0x45e13f81171b82 0x26ac08b90610e4d 0x45e4ea8a6716de 0xb4c73580091255) (w 0x45c433871902db 0x2e5c3558e2f03ca 0x274c3bb80250d1e 0x3f4a012c037136e)) (q (w 0x5c208bc0550f1a 0x285c4d089ab11de 0x5c64db856f1696 0x2c1c0d381a3011d) (w 0xc846e8896d0312 0x1e4465281710e7a 0x21bc3ee8a03155a 0x256455d886710ca))) (q (q (w 0x239c45c803f022e 0xb344db81e3121a 0x23e02980551302 0xd746e88c6d00c1) (w 0x18602a89810642 0x285c4d088ef01d5 0x33c030873d1696 0x26dc029808f1256)) (q (w 0x17ea030c981059a 0x25b425586731936 0x16413d82530dfe 0x1a9c342856f08e6) (w 0xb44d5408f8306 0x23c39e82331c4a 0x274c16686a70d0e 0x10b426c8834805b)))) (q (q (q (w 0x11c423789ab11de 0x1a144e980591c4a 0x297a047ce2f0d4e 0x31b44a0828f0396) (w 0x9ec129823112da 0xb4495803f011e 0x1a1c4db864500c2 0x260416686a70d8a)) (q (w 0x38bc4e980250ed2 0x182012c1e5006e 0x11bc6c480591c5e 0xdc32289d30d0a) (w 0x1bf413d86fb1a0a 0x2dd2016c6c5004a 0x256449582e90176 0xe6c1cf83330306))) (q (q (w 0x1861b5817302d2 0x48427d8ae107b5 0x92449589a10a7a 0x5441d089590306) (w 0xc641908349029a 0x219c437879100c2 0x56408a8e2f156a 0x1a1c34284951b12)) (q (w 0x99c37d8037136e 0x34144c082cd04ea 0x16401689d513a6 0x1b1401286fd04f6) (w 0x236c60687fe811f 0x26044b68c6d051e 0x3ac07f808e81d7 0x99c166802d13aa))))) (q (q (q (q (w 0x341437d86fd1302 0xb601286c513a6 0x29f4047ce2f0e31 0x274c4d58b6f10f6) (w 0x23c4e940eb936e 0x236454d88a2811f 0xe6c2b7836b0ad2 0x388c4ac8333199e)) (q (w 0x1a0c0758453023a 0x299c4ea8b970d1e 0x23c437879110ce 0x1cba075c6c50d4e) (w 0x5dc2b640ff9fe6 0x25647b8860b022f 0x1bdc07580ff0666 0x26ac08e86a9004a))) (q (q (w 0x23c4338a6716de 0x26dc4e98981059a 0x1a9c4ea868f006e 0x212090c02d172e) (w 0x3dc41c8806100e2 0x86407f833312b2 0x26ac08e89810d1a 0x3ac4ea89b716de)) (q (w 0x1e4435480250242 0x23c4338a6710de 0x1b144e98981059a 0x2e5c353868f006e) (w 0x161c3ce4061805a 0xa1c6678c0916fa 0x22e43418e2312b2 0x2e5c09686e9121a)))) (q (q (q (w 0x2dbc4d588651406 0xb34047886714ce 0x1a3c4db86c513a6 0xe42075c6a713aa) (w 0xccc4ac8f71022e 0x3ac346821901fe 0x2dbc4d5811d00c2 0xb34047886714ce)) (q (w 0x1b144e981e31302 0x1aa43478037136e 0xb435389d5172e 0x16fc72685f080c3) (w 0x26ac2b5856d1b82 0x26ac7f989d516de 0x1232075c9d516de 0x34711831b06d6))) (q (q (w 0x3ac56386831b12 0x21145b789ab023a 0x21944368a671406 0x2e5c34789b710ce) (w 0x374c35389d50d56 0x9fc38184ab0d52 0x5b44c840eb8d8a 0x184075866f011e)) (q (w 0xb4012803713a6 0x63c6f58a5c80c3 0x39ac166892b1302 0xb8c46640eb85a6) (w 0x1c9c4c0895920c2 0x219c5338d1d1a66 0x1844b680eb011e 0x1a9c3548b9713aa)))))) (q (q (q (q (q (w 0x26dc012802d0d1e 0x1402012c9d3006e 0xab474487eb08fe 0x1ac0ac402d85c6) (w 0x37ac082403780da 0x274a030c2e3119a 0xb4c64a40338066 0x24ac4d580cf09b2)) (q (w 0x14441fb87c513a6 0x75420481590e26 0x120427c83df007a 0xb8c41284751c7e) (w 0x1ae388806108fe 0x1ac01bc069006d 0xab415580b90382 0x1c4c019406985c6))) (q (q (w 0xaa401e871118fa 0xdc71f802d017e 0x18423f847505c6 0x9fc0f9402d80d2) (w 0x7dc20f865280d3 0x1c4427c87130066 0x6c403486b50d02 0xb8c01681d70382)) (q (w 0x18423f84811eae 0x6346c883c4805b 0x1c4479640338ed6 0x10240ea81590066) (w 0xdc71f83df007a 0xd5415588250382 0x11ec2408f57005a 0xb8c030847f08ea)))) (q (q (q (w 0xce169892a805b 0x2752035c37f02b1 0x16a427e406d8e4e 0x148c4c6408f8182) (w 0x10a2075cea7124e 0x3afa07fc40507d6 0x90a082c1bf045e 0x3f7a08bc3850706)) (q (w 0x30fc5b741218ee6 0x86c18e412d8aea 0x250c59e896c82db 0x1e2a0b8c9c11302) (w 0x2dc01b4173850e 0x37d40a28058816f 0x217c4c841898632 0xe044e08b7111de))) (q (q (w 0x133c24083451be2 0x15bc2d987650e22 0xe0449587590a32 0x133c24083451be2) (w 0x63e28c85b30eca 0x37c41c0833d12b1 0x1d942678481068a 0x14642b785b3008a)) (q (w 0x1d640c7852b01be 0xd146f8838111de 0x16cc3b284cf0902 0x37c41c089b70a32) (w 0x1d942678481068a 0x23ba0c7c5190b66 0x289a0d1c70f0a32 0x2dc448d8e2b0332))))) (q (q (q (q (w 0x2b920d3c9950ade 0x6645e7877b00ce 0x265c4c18993132a 0x25c40d3899b0ade) (w 0x1c4428c81a3031e 0xe241c3815880cf 0x26ac2698a9e834f 0x2534590891e83ab)) (q (w 0x1d54513894683cb 0x7de5a9873883d7 0x19544a78bf11241 0x1142b7819903ca) (w 0x7ac28c85b3124a 0x15bc0cc8e2b03ca 0x63c28c85b3008a 0x7ae38880670346))) (q (q (w 0x8a64d6885f1309 0x26ea0abc157139d 0x210457289a50ef6 0x2c6c40e8a47155a) (w 0x2dc4114830f07ca 0x7ac5b88bcf0332 0x68c28c856f0e22 0x217c4d6406780ce)) (q (w 0x27020f5c9850e22 0x1c44387899110be 0x2e8c2b781a316e2 0x251c5f889168453) (w 0x1bec2638dd0845f 0x90e35386c70e72 0x44414f8b830f85 0x13bc75e8c451f8e)))) (q (q (q (w 0x293440983e70fb6 0x189c40390410f5e 0x29344048bf701aa 0x90c4918627100e) (w 0x230c19e8bcb0a96 0x2fc4555891d11d6 0x15bc1808717050e 0x1144978e2b0332)) (q (w 0x11455b85190b66 0x11411785190b66 0x8a42b785190b66 0x2e8c0c781a300ce) (w 0x7945b881ea80cf 0x68c0cc8ba300ce 0x14642d980450ade 0x13bc143803080cf))) (q (q (w 0x243447382c1148e 0x30e0618d068063 0xe44084901d0631 0x151c061807100e6) (w 0xe42061c2f5007e 0x42618e831702de 0x30c4c881571381 0x63c2b789a1136e)) (q (w 0x19c399874d0ec2 0x2a7c38885190b66 0x1142b788ef0332 0x16cc033874d031e) (w 0x15045e540678a32 0x138c0ea40c38ec6 0x55e4d589b70ae2 0x356c038840f13f1))))))) (q (q (q (q (q (q (w 0xfc7218b3f0022 0xe5c018416f8a8e 0x1fbc42182b90bea 0x1424414882f1562) (w 0xa1c160816f0192 0x55c7198b710ec2 0x256406189b70ae2 0xe54388825d1356)) (q (w 0x1894439403189c6 0x15040d2825d11de 0x270449585110a76 0xb543888b710e46) (w 0x55e175804512da 0x26043b28b710679 0x26ac47785710062 0x25640618e33136e))) (q (q (w 0x146427181a502ae 0x317a018c0e309c6 0x55c4ac8bcb0ec2 0xc44d0853b0e22) (w 0x30e2b889aa8063 0x55e05e815109f9 0x23a2063c0c71321 0x1c9a0b7c28f0f2e)) (q (w 0x1b2c0ac418f987e 0x147c07841a38d92 0x1dc40340f19356 0x128c0ba815880ef) (w 0x175c2ec815883ab 0x2d605a803683cb 0x30120f5cb4919a1 0x1d8c2a240bb8176)))) (q (q (q (w 0x7de1ae81f68453 0x66e39d819b0e71 0x622117c5a71ec1 0xf220c4c4810fd6) (w 0xf2a121c2770706 0x77a124c1950ee6 0x77e38887611f2e 0x77c2da853b1a01)) (q (w 0x35443b0870f1786 0x1643c682390e0a 0x1d8439b873902a2 0x19c1af41df8e1e) (w 0x319a129c15104ae 0x1c3c388825304fe 0xa3c82a42538ec2 0x25b401889a11382))) (q (q (w 0xbac391851104b3 0x94c093804504ae 0x16842d784790332 0x77c02b90470b56) (w 0x1d8439b87390ade 0x2f12093c7110e1e 0x77e38780310e1e 0x962129c7111599)) (q (w 0x77c5e7825300ce 0x2b6438787110ade 0x2d2c50b81990d4e 0x2682033c1270d66) (w 0xa244ac41318262 0xe141e341df92da 0x26604c803684a7 0xf467380131479))))) (q (q (q (q (w 0x14ec280871f0a7e 0x123212bc71109fa 0x1fbc549835918da 0x2cbc02881990e1a) (w 0x1cec59382570e22 0x1c3c6ee8d7b0d66 0x1a9c3b0806719de 0x30c12c4267824e)) (q (w 0x14444778daf0046 0x202413389330452 0x2cbc0288199100e 0x1cec59382570e22) (w 0x1c3c6ee8d7b0d66 0x1a9c3b0806719de 0x8e3878031024e 0x66438687ef02e1))) (q (q (w 0x1c44597870f00a2 0x14ec56640519af6 0x1a9c388805109fa 0x2c9c1ac8ddd19de) (w 0x2a4c3b080670e76 0x2602011c023024e 0x1464b6892b0fda 0x2b6c2d38fa51871)) (q (w 0x30e1198a1080cf 0x5ba093c4d91355 0x10ec3d4416f86da 0x6662b88b1c82e3) (w 0x26046548a9115d1 0x20ac2fc42299256 0x1545a98ece84af 0xf0c0b48cd684b3)))) (q (q (q (w 0xca432942678796 0x399c79482ae84e7 0xbac29f80bf1a12 0x82403980848553) (w 0x36a43b7827f0a76 0x5472f408585e2 0xace05f8166855f 0x13f447683ef0dbd)) (q (w 0xa7a15ccdc109f2 0xcd45fc42bb952e 0x156c659845f0222 0x2084402887b0ab2) (w 0xa1c5174111903a 0x16c45a842d58666 0xf4450343058e76 0x4be2ad8559025e))) (q (q (w 0x92a16ac2c905a9 0x167c27e430f8fae 0x8c414e431b817a 0x53c5a5859d0172) (w 0xa762c18ae88463 0x265a1a8d061136d 0x147c13443699c3a 0x52409f816c84d3)) (q (w 0x37600780dc827f 0x362007c00f0251 0x4409440d98022 0x46008812a8253) (w 0xda04ac095006d 0x2c401b4125824a 0x2ce05980368163 0xda08fc11f006d)))))) (q (q (q (q (q (w 0x2e401b41198232 0xa62d38028806f 0x87205cc51f1cad 0xb04083412b8c5a) (w 0x87628f8256820f 0x8da12bc2870ccd 0x6c097423785e6 0x1f603e8110825f)) (q (w 0x1dfc3d583770401 0x258a088c28f0f06 0x4e465842018cae 0x2940434139948e) (w 0x98c0ac40a58b1a 0x64c2538bdd078e 0x1acc5498ad90242 0x132c13787050d4e))) (q (q (w 0x30c0f042c184fe 0x1b1c69485ad1692 0x8c3888d6e8187 0x25a4389901083c3) (w 0x18b410142f383c2 0xa4389895f12c6 0x2a1a014cbbf128a 0x132c01481e5166a)) (q (w 0xbcc73489690ea2 0x12ca014c1e112ca 0x331201cc3050072 0x7862ba85c1144a) (w 0x21da134c4d904d1 0x18ec27542f38a4a 0x6543b9829686e3 0xdde29c84fa852f)))) (q (q (q (w 0x341437f87731b11 0x1d9c132437f84fe 0x2360468c2a84cb 0xe1e2358ea303c9) (w 0x1d2a129c18d04a5 0x150c676438f83ca 0xe5e19486fe8723 0x1a21cdc4790999)) (q (w 0xa4403a40698382 0xca46bf815880eb 0xe7e3b98329197e 0x26e209cc57b0271) (w 0x1d7438043a98d2a 0x9e0138618876b 0x13642ba8b7f0a0d 0x13040ac43b78a36))) (q (q (w 0x1c9438988608773 0xefe26183b48777 0x1c121d4c3bb0751 0x36c425743bb8996) (w 0x1dcc13f83ba8783 0xea632b83a88777 0x1c941d4870f170d 0x21821d4c72510c2)) (q (w 0x1caa1e2cb870e1e 0xba415943c99a1e 0x265c00289208567 0x323a1e5c94f134a) (w 0x12b42f843cf89b2 0x3cc21ebc5c30ae6 0x3c1c09243dd8aea 0x112c354859b0ad6))))) (q (q (q (q (w 0x1eaa1f2cf710d7a 0xa8a1f4c5cb0b9a 0x944e042a38b82 0xfce38b88c70cae) (w 0x1a1a05ac0b50131 0x2f427d43fb8d8a 0x2be05780e487fb 0x146495851f00a1)) (q (w 0x1152072c2870f5d 0xffe343868b0942 0x102626485a518b1 0x2752207c3f91791) (w 0x49c0788051008a 0x24ac4c089b711de 0x5ec1108102808b 0x17d406480d300fa))) (q (q (w 0x845f28b191846 0x268445c88291082 0x14600983fe8043 0x32e203ec0b309fd) (w 0x284c39b40d383de 0x3c46e7830481e3 0x40e1ef809881e3 0x363a093c0e31789)) (q (w 0x34ba110c2a9007a 0x7ec0e5803b15fa 0xfac09281bf1dfa 0xdac6358c1109fe) (w 0x25b436c895904ae 0x33c16586170306 0x275411b892b0a3e 0x36a44c089b704f6)))) (q (q (q (w 0x540118bc50a76 0x37042c9812704af 0x1c442cf82af002a 0xc1600a82a50a32) (w 0xf562ac83d5183d 0x24321e9c65707a5 0x12a21ffc9090e1e 0x14e4789441387b2)) (q (w 0x107629a8cec8837 0x264220fc49507b5 0xcfc51540938126 0x20a44b68a471062) (w 0x26ac47780d710e6 0x1c444e0825d0c4a 0x24ac0d289a1136e 0x2f14178803106a2))) (q (q (w 0x270431280e48847 0x207438881a5084b 0x26dc2118959053a 0x24ac0d289a10a22) (w 0x24c01889d50a8e 0x974022429d978a 0xa7411489590e22 0x151c01881a506a2)) (q (w 0x26dc5e289a10126 0x78415789aa84bb 0x24ac4c081831382 0x14fc4db85111322) (w 0x7864ea825d0a76 0xa764e0853b0cbd 0x78612e81e10046 0x82214ec29d04b9))))))))) (q (q (q (q (q (q (q (q (w 0x9fc52c808504c2 0x2f140f082f1053a 0x97429d853f007a 0x1d2471240858e22) (w 0x30436c83e51ee6 0x1ee43ee8d2712b2 0x27544db82cb0172 0x2f146d489810046)) (q (w 0xc1404284fd0136 0x48c6cd831e83c3 0x3204059826b0436 0xc6c5cb8f071976) (w 0xc1427e81e11256 0x9ec7c241e1810a 0x2cc1b08b9700b2 0x36a401182a90636))) (q (q (w 0xbac12b82208413 0x256406080590e22 0x8244958183020e 0x25b442e844b08a6) (w 0xc1427e809b03c2 0x2146d48981136e 0x36a40224107978a 0x25620f0cbc5010a)) (q (w 0x27540f0820991e2 0x2f140428da91302 0x822110c02303de 0x275404d8221017e) (w 0x2f140428da91302 0x2562104c02303de 0x103c0ab83b7055a 0x8dc23e89910b72)))) (q (q (q (w 0xbd447784fd09fe 0x26044ea89b70e22 0x26ac5e280851b52 0x95e08382090046) (w 0x6dc63b8bd501c9 0x8ac13687d30fae 0xa1c3c882bb0742 0xf2443a888106e6)) (q (w 0x27416b833315be 0x784110818312b2 0x26ac0f782571256 0x78c45c88e7020e) (w 0x8c4ea86e9136e 0x2f140428da91302 0x12b434d846c81cb 0x1f4c3ea87a7141a))) (q (q (w 0x13fc136817107c2 0xdd43c883a10456 0x28c43f888106e6 0x88406983c90576) (w 0x24344d581ef0412 0x1ba40f188b911ce 0x26dc0c180e51392 0x36a44c0833305ae)) (q (w 0xa1c01189d5010a 0x3f02069cbc51256 0x3944ac80d3060a 0x3e3c4b640d3810a) (w 0x78415786170572 0x24ac069871105d6 0x260401189d5136e 0x3945e280851b52))))) (q (q (q (q (w 0x270411b903881a7 0x34e5e280d30e22 0xf842558b6d0309 0x27544db8e311632) (w 0x14644d589a10046 0x20840428bc501a6 0x39643f884510f6 0x36a44c089d515be)) (q (w 0x2145e2802306a2 0x29bc010410781a6 0x38cc47780e50272 0x243406f810712b2) (w 0x27544db88b911ce 0x38c4d08da91302 0x4c44d5802306a2 0x34c0428bc50a32))) (q (q (w 0x8a402289588043 0x14641a881310042 0x8c6d480d31342 0xa9404289b7178a) (w 0x1db409387228043 0x31ba011c0210a6e 0x1c4439189c10eda 0x842a0895905d6)) (q (w 0xa92022cbc50126 0x1c4421240238046 0x27c4d58cb310ea 0xccc01189a10a32) (w 0xc44c089d5008a 0x2f140108093042a 0x1646d88a808043 0xc629a8a828047)))) (q (q (q (w 0x844e983f31cc1 0x2160108e60808b 0x24e4db85291341 0x13e204fc48b0be9) (w 0x7146fd40d387d6 0x6ca071c0bf1a6a 0x2063ae83550102 0x1ce2072c11900b1)) (q (w 0x41e1a28d430312 0xf4a093c7131219 0x12402f80470096 0x11e093805b00ba) (w 0x293a024c2ef17b5 0x12e1dd82c10d62 0x187a024c27f0091 0x5640c682530fd6))) (q (q (w 0x9bc1dd827f0da6 0x16e2658b3503ca 0xffa02ec5a51891 0x30b40154047808e) (w 0x2c2a00cc0470032 0x2044220405f8b16 0x4542248058824f 0x4c610d8213023e)) (q (w 0x1a1439c874d009d 0xc5c09881151402 0x367a027c3890632 0x13f43118059017a) (w 0x45629a8db10062 0x23820b8c2910ff9 0x1c3c47341858cae 0x1c4c46b4185830a)))))) (q (q (q (q (q (w 0xc1af4185830a 0x345c16f84f902ae 0x14e43a882550b4e 0x55e0c288e68007) (w 0x18820c2c34b1a2d 0x6541c8418997ba 0x24e438988c68367 0x78633880090cae)) (q (w 0x134c2b88529010d 0x8263ae824283df 0x66a10ac28f12d1 0x24fa10dc34b18ba) (w 0x8864b4897d1cba 0x8a66d882f907e1 0x882115c2211379 0x26744de862509a6))) (q (q (w 0x8de1f784828443 0xba121c2a312e9 0x11c3cd402f808e 0x9560238a0c84a7) (w 0x13212bc0470f3d 0x11c3c3404d808e 0x55c023806284bb 0x11c0ab87a680c7)) (q (w 0x55c02387aa84d7 0x55c02389f084db 0xa760ab8a0a8523 0x7fe023815703fd) (w 0x12d2151c1570f09 0x11c2c742a582ae 0xabe0ab87808553 0x316a15cc15709a9)))) (q (q (q (w 0x281215dc04702ae 0x2f52160c157008e 0x55c6ab42cb82ae 0x11c5e042d7808e) (w 0x11c00342df82ae 0xbae0ab843e800f 0x29c2178c1570779 0x11c0b242f582ae)) (q (w 0x11c0de416582ae 0x55c0238c68837b 0x55c023812e85f3 0x55c0238110825f) (w 0x55c02381388223 0x55c02383e88273 0x55e0ab8170808f 0x94a099c13300b1))) (q (q (w 0xa74129417184d6 0x1360268126860b 0x41a093c70f0041 0x24fa083c7530702) (w 0x269a161c9110586 0x26cc4e985c1002a 0xc6e10a87ae862f 0x222a18fc3a90e4d)) (q (w 0x33f414043459b96 0xe46292892086c3 0x13f21d0c6d70d19 0xba470a43b7806e) (w 0x82e02b820a877b 0x2fc5a587330779 0xf4e0bb87ce8793 0x402117c6b3045d))))) (q (q (q (q (w 0x2d42080c18b1b0e 0x277207cc4b301f2 0x1bc03c43e58e26 0x195c4d243e980e6) (w 0xfce0938713134e 0x10c21ffc601071d 0x29b2207c4070982 0x2ec15944238e9e)) (q (w 0x109601f82e90567 0xba400482b31f45 0x14443388937007e 0x1c5c44b89d713c6) (w 0x52c52042b38a3a 0x11e42194427817a 0x10a64f1851100b2 0x306a215c27b03f5))) (q (q (w 0x10140af442f80ae 0x10ac16d81bf00fa 0x59c27b8429085e 0x225c213803f0a3a) (w 0x14444f1871713ae 0x1054207800c80fb 0x225c4f1803f0a22 0x14744f4807d0e2e)) (q (w 0x3a1426c8ca280fb 0x275c6e08b4b1346 0xbbc4ba82bf0ade 0x147444b807d050e) (w 0x1f638b82b31126 0x82c0b3c0151c5d 0x108c717420b8e2e 0x26c44d6827b0d66)))) (q (q (q (w 0x1f410586690cae 0x38ba03ec51d0e2e 0x27a438b86b31006 0x59a105c07d0a3a) (w 0x2e5c50d41678e2e 0x14c1088ead0742 0xe8405984fc8743 0xe8601f8d4707d6)) (q (w 0x275c20ac07d09f9 0x7d2211c5110e2e 0x306c4fc817f0c9e 0x3ab44388b970476) (w 0x5fe0298057037e 0xe840bf80b30845 0xfc4eb851d00fa 0x14444f18717112e))) (q (q (w 0x1c5c4eb807d01a6 0x10c20bfc51113c6 0x5fc6d382db083e 0x278c01f89d70a22) (w 0x59c02b8717112e 0xccc5c48afa82ff 0xfc207800d12ea 0x26bc0af89e90c4e)) (q (w 0x59c4d184d902fe 0x1c5c44b82b31126 0x82c742851113c6 0x24da0b3c51d126e) (w 0x2f428e8511082a 0x59c4f183ef00b2 0x5fe38b889713ae 0x16421984c713d1))))))) (q (q (q (q (q (q (w 0xfc0bf84fb017a 0x275c49b807d112e 0x147428889e30e2e 0x131c219407d82ce) (w 0x1f6338807c82cf 0x2d2c2ce821100a1 0x1df414240518b5e 0x16bc5a5859d1ba2)) (q (w 0x82e2d88a9282ff 0x169c0a682410265 0x4d61c281348267 0x180c43d85570f8d) (w 0x2a4182414d9a3a 0xe242db40a18142 0x15e458d406f80de 0x47c18c428587ce))) (q (q (w 0x308c04480aa823f 0x2114277855b0f26 0x21d443f8821100a 0x2b7a044c4d310f6) (w 0x9fc7c142b398c2 0xe867048b4885b7 0x2ea220ac4790df5 0xefc0ac441f85de)) (q (w 0xf04310827d031a 0x132c29a8ea303ca 0x18e03187d88847 0xf2c2a18677130d) (w 0x1bea213c5110532 0x564261875b0da6 0x1c0a214c383070a 0x53c4a782ad074e)))) (q (q (q (w 0x258c4df85bb084e 0x26f4214848105a2 0xe8431083810e1e 0x1d6c0f2861f0da6) (w 0xe0c1c281590986 0xb1c1e542d1802a 0x297413f8f83129e 0x26f400a82d11272)) (q (w 0x14441c089630e1e 0x187c1d089bf0c42 0x1b4c261875b03ca 0xb461c1838502b2) (w 0x5641d187eb0769 0xf3a1d0c383070a 0x2e5c4908b2f05a6 0x36c42d485391886))) (q (q (w 0x187c31083a105a2 0xdac3ad870f137a 0x1b4c00a89a503ca 0xe0c1c281590986) (w 0xb461c08963051e 0xeb436984c30e05 0xe0c1c282d102b2 0x16c4c342d18eb6)) (q (w 0x1c3c4de8b790cde 0xb1400243838eb6 0x25a44ce89a712aa 0x68c37d4005924e) (w 0xdcc15b43a3972e 0x134c61a41d183a2 0xba469843a7933a 0x66c6f6821b1d0e))))) (q (q (q (q (w 0x377400a834b161e 0x86e6e78dcc8337 0x40221d6c6c71b69 0x13640b743b594c6) (w 0xed449f830d0396 0x544d3895512fa 0x378c3898bc31d86 0x26f41d689c50c5a)) (q (w 0x8e4119823d0e26 0x2d1c2d8820b1696 0x5be6f1821b12d2 0x347a0ffc7c703fd) (w 0x82e3838a67105a 0x2b6a11cc2a50bf1 0x5a4194421b8436 0x9fc1e18a5d1a0a))) (q (q (w 0x5640598100847b 0xfc0fa8aed03ae 0xfbc05b805883eb 0x1bfa05bc4f909fa) (w 0x370461742a58d8a 0x269a186c5bf11de 0x8e21d6c1270cae 0xdd4148413b8276)) (q (w 0xdd613f82488473 0xf2e29e84251f45 0x37ac71c44258012 0x109e0ca853900ba) (w 0xf0a1f6c3ed076d 0x1aa1e1c27f05c6 0x33cc072406b86fa 0x84c0988159088a)))) (q (q (q (w 0x3dac1c740e58432 0x20a098c7730e96 0x2cec46d83090396 0x1bfa041c28f064a) (w 0x30e20e5c6fd0c0a 0x345c6eb85350266 0x1fc41b680828267 0x1e444328a0310ce)) (q (w 0x34c1db408390de 0x2de06980b68427 0x942069c5b102fd 0xcac43b417f86aa) (w 0x1c4c4d542518d3a 0xab417181c68613 0x26920e3c33f0562 0x22fa184c3ad0612))) (q (q (w 0x2c3c6e8834f1466 0xcae363874f0d4e 0x86a1d6ca330d09 0x2fc733421b8e9e) (w 0x10a63a7819a876f 0x29f4215c07d0e31 0x10de12a8d10885f 0x2b216cc2d91905)) (q (w 0x92c15081830302 0x1ecc4b689810646 0x137c27087d70546 0x219c3ee84d30596) (w 0x1eba056c86f0f22 0x2b643280ad0766 0x2f4408883d705bd 0x39c44e48be3021e)))))) (q (q (q (q (q (w 0x25b401289810646 0x6e44a180ad18da 0x7437481bb036e 0x21b442288670fe2) (w 0x2b638c886f0f22 0x44621e84390609 0x25a2010c02113a5 0x33f407940f781ee)) (q (w 0x6e606d809881e7 0x245a182c1b70221 0x6b408943b381ae 0x6b600a83f28227) (w 0xf5e1fc84d91645 0x1e82133c2670e7d 0x10ac0104439851e 0x45625f8114887f))) (q (q (w 0x2714087810d0221 0x43609388b312d2 0x3e9a220c6d502b1 0xe041a1827f0262) (w 0x1d6c1ff41318eba 0x1a1c07286848687 0xffe093866c81cb 0xc5c4e888e30ab1)) (q (w 0x49c00a83f309b2 0x49c00289d08887 0x9dc3ad86fc800b 0x3ac32b8004888b) (w 0x4c0ee82ef00b6 0x336c22a8f430a02 0x1a0c3f5838306a6 0xf6c2228b970d52)))) (q (q (q (w 0xd0c2008713002a 0x82413b83c70bae 0x1b1c1c7811b0c12 0x40a002c1270eb6) (w 0xbbc02d80db081a 0x6cc56641038eb6 0x40e093810305fa 0x7760d98dfb07e9)) (q (w 0x77417e805b1849 0x336c0a181c90206 0xd410b87eb06a6 0x23943468685117e) (w 0x9dc10483c7000a 0xe3c30485d70bb2 0x1b1c389811b0686 0x153a002c1270eb6))) (q (q (w 0x18841d08db105b6 0x2e5c35581930242 0x1d1c02d827f077e 0xb4408b84c30eb6) (w 0xd609380050e26 0x2b32081c1271b31 0x2b2a0a1c0350e26 0x85449f8927059e)) (q (w 0x4841d141dd824e 0x2de40ee42098986 0xd41c0836b034a 0x1c4c16881431eca) (w 0x108a01ac0050e8e 0x50c10480351bc2 0xb441c28747022e 0x163ad8713000a))))) (q (q (q (q (w 0x542dd8473117d 0x1a0c37d40358d8e 0xd40a28151063a 0x33c436382f71b62) (w 0x175c3ad80051fce 0x195c08141438986 0x2b0420181b883bb 0x5b40a184a903ba)) (q (w 0x53c0a5814502a2 0x130c0388db1006a 0x175c7f382f719e2 0xd636380050eb6) (w 0x26422784030951 0x65c7af8d9f027e 0x36e038854301b6 0x22fc072844f0131))) (q (q (w 0x3bc07a88c1172e 0x175c0028fe70322 0x104a04cc6c70eb6 0x15428083f11862) (w 0x2640cb854f1b3e 0xd430c861f01b6 0x1c42eb84c31fce 0x49c00286c70eb6)) (q (w 0x49c03f8968806b 0x3794021897c80ff 0x150c6834043824e 0x2e5c7074099807e) (w 0x188c30c819103ca 0x36e265875b0a86 0x1fa43398099124d 0x136431288310456)))) (q (q (q (w 0x195c10a897d12d2 0xd40d381dd0996 0x1400a83f30c8a 0x15bc06d4035824e) (w 0x21dc0c783911a36 0x393c346868f086a 0x1b1c26c89bd137e 0x96c00a83f3006a)) (q (w 0x258c4df8325024e 0xd438989bd059a 0x43c1574099824e 0x393c3478cf7029a) (w 0x2642e585cd0522 0x22a400a83f3048a 0x1c4c4b1828f137e 0x346a04cc035000a))) (q (q (w 0x49c4de83911582 0x18a4315816481b7 0x1a8c5018aad1062 0x219c43281370d4a) (w 0x5a406d8ab510ee 0x2640f2815902aa 0x22a41b58325059a 0x258c14789bd137e)) (q (w 0x14737871309b2 0x541f980350eb6 0x143898977024e 0x130c6254099806a) (w 0x1b1c3ad8099034e 0x15bc7a5836881b7 0x27dc3938a29129e 0x219c4328a671406)))))))) (q (q (q (q (q (q (w 0x49c4de82cd137e 0x2d5408a8d1a81df 0x25dc4de8ab51a42 0x5ec05740f5824e) (w 0x187c49083910f66 0x15ec2bf8eed04ba 0x253c19a856f06d2 0xa1c14987290e4e)) (q (w 0x36540778a670f76 0x36c07a886710da 0x25dc26182f7059a 0x1d1c4de88a9137e) (w 0x2643898389034e 0x1b1c3ad801507e6 0x49c01a836b000a 0x2663ad80c2806b))) (q (q (w 0x2de455a83111a35 0x25dc4b182cd0106 0x1d6c1c789bd137e 0x1c4c32b8083824e) (w 0x1404c80350686 0xc4411540af8d8e 0xfcc26c862503ba 0x1c4c041838f002a)) (q (w 0x1404c80350686 0x2bc09386c70eb6 0x195c3898976806b 0x291418388308107) (w 0x20b42ad8a670416 0x17c413f8e048133 0x15d404c884116f2 0x1b1c3ae801507e6)))) (q (q (q (w 0x1704389803500fa 0x1c4c00a83f31d72 0x80400a83f309b2 0x1c4c0af80830e26) (w 0x5045cb4099806a 0x236453081c701ca 0x2be36382f70702 0x30e01a871302bd)) (q (w 0x18a435180d502c9 0x280c5568b4f07ba 0x299c4188c571bfe 0x1c64433886514fa) (w 0x195c4df82c7050e 0xfcc26c807d14b6 0x46c2df8d93002a 0xd43898381015e))) (q (q (w 0x26604180c30132 0x1b1c39c83ad0f19 0x36d2061c6a70e9e 0x1b1c0a8835f0466) (w 0x1d3c69480c30656 0x30c1d68a4e8187 0x1b1c3a786a7161e 0x204c60984428187)) (q (w 0x1b1c01a8215100e 0x189400a83f309b2 0x30c04c8713137a 0x204c2ac40d5824e) (w 0x1a141438435100e 0x274447180af12aa 0x136401a83170d8e 0x26f4312801507e6))))) (q (q (q (q (w 0x30c04c897d0e26 0x35c2057c0d5024e 0x35609388e3042a 0x2e5c06a8131121d) (w 0x136431280af0d1e 0x25f44e88713137a 0x1b1c00a83f30132 0x26609380c3006a)) (q (w 0x6ec0c182cb061d 0xb5469d82f1036e 0xe5478f89551d86 0x1384269870b1166) (w 0xfca057c12709be 0x57a06ac01509b2 0x36e4338a6716de 0x39668e8b6f12c1))) (q (q (w 0x2482077c6571f5d 0x13646b840f58cae 0x4560938220821f 0x2bc1658181061d) (w 0x22243e381b70376 0x18944598ec3050e 0x21ec3ef8955137a 0x49c1ca8f1f0e56)) (q (w 0x26f42128d68815f 0x253c4908b79024e 0x1f42e08c9d104e 0x26b44de89bf0aea) (w 0x204c2ad411b824e 0x13640488bfb100e 0x117c2f840919476 0x1a8c6ff812d1082)))) (q (q (q (w 0xcdc0c088f4825b 0x46c5bc890e8263 0x4de093801507e6 0x49c44b84251c8d) (w 0xc845c08cc4827f 0x26cc21283b7131a 0x9a44934141824e 0x26cc4e888e30282)) (q (w 0xdcc15e4141824e 0x195c0a0402f805e 0x264389811b026e 0x541f980350186) (w 0x1c4c32b811a826f 0xfcc01a80c30132 0x1e44057411b802a 0x3c7c471872b1102))) (q (q (w 0x1ba408d89b313a2 0x30c04c8713072a 0x4dc00a83f3006a 0xb52057c12703c6) (w 0x274449f895511c6 0x5409b80af16f2 0x1c4c06180350132 0x49c44140af824e)) (q (w 0x17c441d84368237 0x2ab4420887b147e 0x4de40e8a471042 0x20a421683f71985) (w 0x12ac4938139007e 0x49c45985f10f26 0x20ec02684428283 0x2ac4533882d147e)))))) (q (q (q (w 0xf8c0a088431082 0x217c4c681371636 0xc5c4ce812d0262 0x22cc4d989d1137a) (w 0x5403d83f30dd2 0x13609389d7034a 0x203423183d1090d 0x20143d88b1b0ab2)) (q (w 0x21ec43a80891042 0x17c438c83990e56 0x4e442088670bea 0x57c2e08c9d104e) (w 0x3ae409389d716aa 0x5403d83f314aa 0x4dc58d4089834a 0x217c098812d07c2))) (q (q (w 0x26f418b899d009a 0x22445989b313a2 0x1ec0d289d70236 0x30c04c8713015e) (w 0x1ba400a83f3006a 0x8400ac1270cf2 0x13609389de806b 0x1c5203dc1271379)) (q (w 0x49c4934089824e 0x2be09389548133 0x275a061c1271339 0x49c2a8412d824e) (w 0x4de093898c8263 0x1dda0a0c12713a1 0x143824e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,30830375736082308503060484),(1,9408979012006949945497),(2,1148550411903049921),(3,188186231035255650212670308356),(4,905329640121639065),(5,69520651088250305569431705),(6,72846303955395498699202713),(7,981874339568910491),(8,981891933634003099),(10,17114734827),(11,1117009269243183173),(12,2804229382568962916361),(16,2080888),(17,8302007727800288903324),(18,9372063014658963726505),(19,633893310382795286448174571714),(20,9408979016955557527610),(21,145140367032329),(22,8744797139563191902377),(23,421967250374600802303574928755122172477444),(24,123709353992393),(25,139648178266169),(26,16175161464),(27,959373385405841557),(28,1153060608600088757),(30,13423018121),(32,11275534473),(33,12886147129),(34,2081003),(35,217709678387246),(36,8892235973167320187033),(37,77380587593328782959190185),(38,1966310),(39,9408979017502830321823),(40,9335115480016541622435),(44,13691617436),(45,77380661380305077797396649),(46,72846082639509208333557920),(47,12544348968460132958285),(48,959378883769442473),(49,167680758104094),(50,229256563884124),(51,9445872508951267573973),(52,72844901903755708244213923),(53,113262651236539),(54,1711507513289834588),(55,9408893422719886155930),(58,229255355711523),(59,3615958200298955489302),(60,123160269275294),(61,15436021862),(62,15033376857),(63,56220658962764501990703186),(64,9408979020801700700329),(65,140200618434624),(66,2081008),(67,36573400640615597048528916),(68,2080998),(70,683372221236082405390422343701),(71,1013428677709832349),(72,103366773562278190124826643),(73,1144037464882487385),(74,106663500800149),(75,64382716246792943017574548),(76,10201530392),(79,7140240110045289796713630539513888),(80,210472778704296257388619669508),(82,309521583074398219282258567193),(85,10182836931263069331474),(86,23204104113096808580264360996606204571979998445605),(87,12080578612),(88,873797844385079445),(89,959373384130699413),(90,7158151941202839290006),(91,8117540287063193387170),(92,1261061226339966996),(93,66801121355909952204644488),(97,14228062292),(98,3579091739247664177177),(99,2080968),(102,1540281106044280857),(105,1139532216055324835),(106,2089043),(107,188022998655001),(108,13087473815),(109,113949745009827750238584923),(110,10940039319),(112,126456723087417),(113,1013427026294808729),(114,114856217842473050892361793),(117,136352864862297),(118,9335138000213634621628),(119,1035951069799063641),(120,1153060608600088763),(121,8744716069821694279861),(122,126454038732824),(123,12483231802),(124,9445872505652732403868),(125,1153054011731828909),(126,623996741834678803559212351544),(127,8523368656685273522371),(128,557138306830746684840423358600),(129,13422755943),(130,779215655409049736),(131,140204712665275),(132,9371810783939551150250),(134,579412157863798495400436187163),(135,4612172461069388439602),(136,264946674236677399775751061508),(137,128654538793125),(138,69521056912121824707280987),(139,1148531167630712935),(140,873801142919995547),(141,1884328),(143,7158192487895150117023),(144,72846082666534654589804701),(146,986394983572717723),(147,249),(148,981891931754954907),(149,13355929156956256428111),(150,15034122329),(151,470966416113736319603704212603372017197074),(152,123159866572952),(153,1148557008301629641),(154,77380661164105355500970137),(155,13422755912),(156,126035128790719469157810180),(157,3925084978690034150387713733381479297221566468),(159,1008923426667438169),(160,16912449656),(161,1157564759124213952),(166,309517654434464394156312059954),(171,218257487716356),(172,13825851550),(173,84628054283738580041015304),(175,126458870571104),(176,2080936),(179,8892303533760948240520),(181,131955623403609),(183,348491518001470351609348341274239804350584),(184,23576857594774246886965252),(185,1387155418031357977),(191,1139543212648046773),(194,9408979012006949904565),(196,5192853996842175023676933530714271),(204,1531277205727518793),(205,5192928284428313602662395500994713),(206,1008911880453079192),(207,1008911880453062808),(209,132507192090782),(210,1736787),(211,140201558532283),(212,126034132481866612198375459),(213,123159530176595),(214,2089050),(215,9445818464107142848717),(217,8892344074403931758745),(218,1035951067718426709),(222,188182603630526434778720468996),(228,98967590576290),(229,8892402629996791455920),(232,11437445232199427571759),(233,8523328119890110873736),(234,122608902586519),(237,8523323606392395554974),(239,139650460450867),(240,905329640121507961),(242,140202833862830),(245,1148557009039925420),(247,4464548965035050205204),(248,11437990237582052753504),(250,314458295953856490111676115476367329755289),(251,9445872508402115453085),(254,16644964552),(255,145657137991884338798340874955976585134084),(256,126456320434234),(257,66527030845493),(258,66527634825269),(259,136355549446196),(263,869297544567824553),(265,8117540287063193460898),(266,136351925076019),(269,1148557009375371451),(270,3579091733749971550233),(275,633893310382795284248077254808),(276,8301994212053134778540),(278,1693419986855043137),(279,9335137992516583260333),(280,76472712510875412037148821),(283,71334740884036637108551881),(284,1765453939245309998),(286,5192893616968909804146267352637609),(289,123158187991104),(291,229255355588658),(292,72846082535912671599263897),(293,6491123774564741343056225133461536),(296,37783396456956542021206061),(297,1747438439814627332),(298,1769956437951479812),(299,1783467236833591300),(300,9335133493865227919517),(302,1805985234970443780),(303,68010047306115776165101704),(306,1139543212648308949),(307,5192923327529594398855832997855384),(308,436899747497254937),(309,213860246470686),(310,217708537167902),(311,8892402623947866644649),(312,1139539913106489500),(313,1085494517078212766),(320,103366643802266),(321,1148557009039925429),(322,1531273906991308877),(328,215509513912350),(331,8892344059559786389657),(334,1751936541212688388),(337,1805979736741134340),(338,8892393622248183431344),(340,237712598388891330329757057028),(345,37782547839171858839019570),(348,1751946989861617668),(349,117579473290164895983484950),(352,3136257270044453732370),(353,136351522816057),(357,1787979085415464964),(363,2089330854743741484581118938595332),(364,11363739320697680707629),(366,37782916801080430097506354),(367,225328059175747842285173432324),(371,8744747601617900372123),(373,1042465502581863161407658934276),(374,109964048670784),(377,4612231013359954624537),(378,213860581916676),(380,25692219515670119061798916),(386,2170443155347193345397224215035908),(388,1785946),(389,1540297599323168793),(390,628941247662089905572129636447),(393,11438017259179816976486),(394,5192910949640395843681501152805016),(395,136354475212895),(397,15238127599854312767570),(399,208922913775708),(403,11363460092572981239833),(404,132507192058014),(406,1711436584387567645),(414,76774611649615032025284661),(416,1144030861974020187),(418,60452969494814794907189369),(424,1144052858851328093),(432,918837140468916378),(433,14228742341),(434,17047289977),(440,762600988545306953025147281458),(442,72846082535912671599206553),(443,8302025742198462685332),(447,72846562344921619435626665),(451,631422266524052353074612150425),(454,139650863194298),(455,9445881514501254660270),(456,1035911485299933273),(459,8892393620047616409758),(461,1008927826593300680),(463,8892393620048757399710),(467,1032516953986783234313620774962),(468,15704498285),(469,139651869827258),(471,9334921801040624099485),(472,7084405511600311902360),(473,12618437721115182456896),(474,74961886858848608597745705),(475,959370086871015577),(476,1085482422651699358),(477,8892393616748611903657),(478,6936791018366443921556),(480,77380144799411771429953708),(481,77380144655278989490167977),(482,138554169557101),(484,77682818958153849293316249),(485,67707705116723724418359449),(487,3615971700101781798937),(489,122608902725799),(490,3858494442074848869453247879751608033217757188),(491,31133455840303546978869298),(498,140204377505912),(500,15034212527),(502,8117540287063461896354),(506,130306356609221),(509,1085497268340842666),(510,8117540287062857719961),(511,1966248),(516,5192893613643810487965164768559256),(517,113263121064130),(519,8892371093803075444872),(522,9445818464107209924813),(525,9150598489783376216147),(526,72846082657523606574604448),(527,77378373745322217379700889),(530,8265100722255575720089),(531,8892344070555104092313),(532,631425893485974131899171774617),(533,206723219398712),(535,231462231023672),(539,277323052425806766473933455364),(540,3615931169354604281878),(543,206725233508408),(544,1148550412171329694),(560,242665567545643949252132880409),(562,12986944728738331992096),(563,9335043405377388781716),(582,1396255534542422078),(588,83419460514522278003908626),(589,8855500134100294574284),(599,77380144799411771899814089),(601,1153060608600146101),(604,12396716465226540220488),(619,229254751756307),(647,231453775061042),(662,1008922878186299481),(731,8633932013241286017178),(734,37782326334113491792052244),(743,77380144799410672119652512),(751,139653010940122),(766,3449143),(767,1157548814259364036),(777,188022797279257),(796,126035128795223068785655858),(805,4543804502870746586786549281783956),(825,170428664864793),(902,237501088940082),(940,954869236425367636),(966,139101912670389),(968,3547457),(969,106389051217826615239647257),(971,170980635459634),(982,233103042428978),(983,227055728476210),(986,3350805),(989,3514649),(990,3547417),(1006,3416373),(1007,3449141),(1008,138554371817629),(1010,3547445),(1013,15906611389),(1014,3468384247708943605785),(1020,3187007),(1025,1148557009375559900),(1026,3383643),(1027,235302065684530),(1028,3514711),(1033,3514715),(1039,74961259993876903796998308),(1040,3449173),(1042,959370087072440473),(1046,3416411),(1048,229254751731762),(1053,1711436584052072493),(1058,3514721),(1060,3416421),(1063,3416427),(1064,3481963),(1071,463922444840378441),(1072,139654890078317),(1083,4612231013361833705528),(1092,1387144423384981540),(1093,13423149177),(1095,1261091464453488645),(1099,136354475475033),(1114,126458804101314),(1115,14966522007),(1119,1085498367852232860),(1120,8892402629444485013660),(1123,17047027833),(1126,959372835851509917),(1157,1144019868669714465),(1161,98966248038457),(1176,105564391546944),(1197,12618716944291878076498),(1262,136355549855864),(1268,131956428709984),(1269,1080969471806275641),(1271,3121461),(1275,1711436585125814325),(1277,869299194237984922),(1281,3383607),(1287,1148557008972775612),(1296,2089200),(1300,1396149973103820825),(1301,841856053016797495743725871155),(1302,28413003757230016550027289),(1307,1630371791967707210),(1309,1540282755714842646),(1311,1540287703517167695),(1313,1387210943570026501),(1315,3416405),(1317,1866199586675567109017255218135060),(1318,3514709),(1319,139101912703165),(1323,8892199939422498898056),(1325,66526359494661),(1326,77380144655277889508679840),(1328,1148524020402397338),(1331,3416445),(1332,3121529),(1333,139104395894977),(1337,77380144857966263972520112),(1340,1144036913785069742),(1341,4464548950739855573017),(1342,3449209),(1344,990910679573176521),(1351,113262516822174),(1353,139104396091548),(1354,9445872508949925273776),(1358,1139540462862295221),(1360,72844901930781155104465056),(1361,869297544769216676),(1365,983045),(1366,3383639),(1368,3449175),(1370,206716306915393),(1372,186925097590789),(1374,11363640236558076231700),(1378,9445881516149314232496),(1385,1153060607593291933),(1386,9445818460257039810735),(1389,1153060609002741948),(1393,208915598762076),(1398,69822882466592219106410649),(1400,11363739320698083385380),(1412,1071986469458370723),(1415,1148557009375559868),(1418,1531274456747122708),(1420,1585320401255964752),(1421,1531274456747122756),(1427,1139543212782231701),(1428,3088727),(1431,15705358435),(1432,4612172461069388365877),(1434,9445881516149381128361),(1435,1071983718196175017),(1444,139103322218668),(1445,139103053717676),(1446,126456723087424),(1450,126458065264724),(1451,8892402623947866644656),(1456,123156108107928),(1457,8892344063958369771673),(1463,1711436585126076507),(1468,15436415097),(1483,132507057873052),(1485,16107864148),(1486,209465085984824),(1487,116561655308372),(1490,1153054011597381808),(1491,1153054010724966576),(1497,9335137974922652352688),(1500,96717644530288698296016921),(1501,1540297599323095065),(1503,139104395993269),(1510,229255355711538),(1515,17047535737),(1516,120960574455897),(1521,96717644530287048760139807),(1527,136355146301539),(1529,1148557009375371445),(1533,1540282755513016339),(1535,9445818463005819019437),(1540,208915598319661),(1544,98966449619093),(1548,96717644530288698228908057),(1553,106389051217824416216391709),(1556,12544200351321898524740),(1561,990910679573160136),(1563,187473309876274),(1570,12765570287955625025562),(1572,72846082657525256110481568),(1576,1396146674166259734),(1579,229253677752355),(1580,633893310309008307953239031960),(1585,104466155413658),(1590,139650863153215),(1599,1139543212715417813),(1602,37783396461460141648576565),(1603,869299194237984938),(1605,544989436686303282),(1609,242662847204281874212022796308),(1610,4464508427689594912790),(1616,109963243364409),(1619,1693459023209111640),(1622,4464548950739855515677),(1624,12544348970109601751060),(1627,12544200349672429731907),(1634,1540287703919845449),(1635,1062978720179380399),(1636,1387139475112747028),(1640,1148557009039925468),(1656,139104395993275),(1662,112162871140533),(1665,1139515171880214698),(1666,9445818464107209695401),(1667,8486475165788941131912),(1675,1148557008301629628),(1678,1711436585125814331),(1681,1711436583582212125),(1682,1711436583582310429),(1685,6789212563826609037448),(1686,1711436585058967643),(1688,11476992165),(1692,810737553594581141),(1695,1396148323836280854),(1701,7969948313477736579208),(1720,4612172461069388365874),(1722,15436677241),(1724,17114398841),(1725,12483723315),(1726,2089160),(1729,8523224523902394065032),(1732,123159329726664),(1734,1693479916614393944),(1735,8892159405376853581960),(1737,126455917781044),(1739,229255355711547),(1742,1711436585126027349),(1744,72846525401904322818277536),(1752,123709890928812),(1754,1139541563380416668),(1757,1067474619869798548),(1759,103915929772194),(1762,1085494517682479270),(1763,102762089264516544363667485),(1768,139101912670395),(1769,112163139592379),(1771,1148557009039925461),(1774,1153060609002799285),(1783,76473450412163558012264601),(1787,8892402629995650212009),(1789,1013427025690697876),(1799,9445818463005819003055),(1805,1153060609002479789),(1811,138554572243065),(1812,8117526769666905809044),(1813,123159530635353),(1815,139654621560921),(1819,17114677347),(1823,1040442578087477443),(1827,136354475868249),(1834,17047617657),(1845,139650057314361),(1851,116561655308377),(1854,918837140468826260),(1856,544989436686327864),(1859,121508182917277),(1861,1148521271623278765),(1862,855786745685713044),(1863,138552693194835),(1874,77078356138423476800716986),(1880,72846082657525255842046111),(1884,138553901154425),(1889,136352328220729),(1890,9298194964216057405525),(1891,74960485181075215703277716),(1893,1080969471201894459),(1894,633893007081312119729128022171),(1899,864793395117137981),(1901,136353670168665),(1904,1144019870548959289),(1910,1013430876733087897),(1913,1035933474257100859),(1914,69521204558143005752893593),(1916,9298212978621948969053),(1918,842268249215500451),(1924,105564391546937),(1930,138554169589859),(1931,77380144655278989490118816),(1935,9150449850652828827709),(1954,8265096218102433816648),(1958,954862085169905721),(1966,229254751731765),(1967,105563922063512),(1970,8892344075503443386521),(1979,8892389092256921264297),(1985,77379554359467530467483801),(1988,72846082535912671397879968),(2001,990909029500231833),(2010,8301940156211544694937),(2061,131954281226304),(2072,99517682000020),(2080,29622077177831479294066738),(2085,14610325754071686414408),(2094,116558635663509)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2467373 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbea0a5c1271395 0x49c4e2414f824e 0x596093854c82ab 0x25f20b6c1270ef1) (w 0x49c4d9418f824e 0x6e6093893e832f 0x225a0e3c12705fd 0x49c10341dd824e)) (q (w 0x8260938e46840f 0x207a105c1271c5d 0x49c76d4217824e 0x8ae09389dc8443) (w 0x3f2119c1271e3d 0x49c00b40fd824e 0x3ae09380ea802f 0x920fec12703f9))) (q (q (w 0x49c18a4025824e 0x96e0938bee848b 0x852157c1270835 0x49c7634215824e) (w 0xb1e093831a857b 0xc5a168c12707c9 0x49c16142d5824e 0xb6e0938ec28587)) (q (w 0x5ba178c127074d 0x49c1da416f824e 0x2b609380ac85ef 0x2aaa093c56d0611) (w 0x3b8401042fb9572 0xbfe735802085fb 0x92183cf4d0185 0xe4403d4025802a)))) (q (q (q (w 0xc464f5814a861f 0x4b218aca5b1555 0x14e412f413f827e 0x12e3b5804a84bf) (w 0x6f202dc75d00b5 0x7c17c401d803a 0x28600d80a0803f 0x30a011c5350045)) (q (w 0x1d9c03341bd96aa 0x29629780a480cf 0xcf202ac0550811 0xb8c11e42f98442) (w 0xc5e2258308847b 0xc2218dc4530611 0x164c184432b88a2 0xcf62ca8308866f))) (q (q (w 0xc221a1c5970611 0x174418443538b32 0xda62ea830886bf 0xc221c1c5a10611) (w 0x16741844385888e 0x48e09183088723 0xc2208ec11d0611 0x167c18443a18b46)) (q (w 0xe9e2cd83088747 0xc221d6c44d0611 0x15a41844125824a 0xefe2b28308876b) (w 0x177a184c56b0611 0x154c22d43c78aa6 0xf6e2a9845887a3 0x3a094c5530251))))) (q (q (q (q (w 0x154c008400f8aa6 0xf762a985b48023 0x10921f2c5530bcd 0x15c23343f181c6) (w 0xdc6384837080af 0xca2033c53900cd 0x6fc37f80b30202 0x3fc13d81f5047e)) (q (w 0x2d8c203803f0996 0x9d40e48aec8167 0x186c0ba81d501ba 0x36c402c819104be) (w 0xfc421983ef0166 0x6e2059cb63007e 0x2ba06ec2cd0592 0x52a0bac7131b26))) (q (q (w 0xe3a0dfc1550d22 0x1ccc51541c98eb6 0xa5416f41d58ade 0x7d64168831188a) (w 0x20b40fa843d0ab1 0x3dc14a810c83eb 0x6846118110821b 0x434083806f031e)) (q (w 0x20142ac8c450216 0x18f458d9041103a 0x2aac41488410122 0xf1434c862705aa) (w 0x15c428984d902aa 0x1b4c0ac8197035a 0x1ba048c1bf0daa 0x22c097810b0342)))) (q (q (q (w 0x2c542768c4501ee 0x291c416883103ea 0x6b426c81551556 0x42e32d81b880df) (w 0x1b4c0ac806f0121 0x1a5c31382d50daa 0x144c0aa81bf0d32 0x1be0cb81ad0ae2)) (q (w 0x2c3c0a8841507b9 0x138c3a7868f1006 0xf140df806f035a 0x2b6c0b7880280df) (w 0x1d3c03780c314d6 0x1be0df83c50d1e 0x2460c0817d02e1 0x1ea037c06f0041))) (q (q (w 0xfa41da410d8cb2 0x14f4540412f8b6e 0x1cdc1c18a4e82a3 0x196c03d41718e72) (w 0xc74140811282fb 0x6861c180588227 0x44a0fac3cd0539 0xe840d0425fa0ba)) (q (w 0xa561f090408343 0xb5409b820907ad 0xf1463f81be8413 0x1da164c06f0d1e) (w 0x6fa03bc62d07f2 0xb7e03783c5177e 0x22221c1c7130041 0x18b416387db0c7e)))))) (q (q (q (q (q (w 0x554269838300f6 0x2bc19182c90186 0xb2607b818f05be 0x1d9c16483430e6d) (w 0x6fc1e2806f0d1e 0x2c3c1ab81ea8593 0x1bc0df868f0042 0xb1404c41eb8592)) (q (w 0x7ae0f583c4858b 0xea40a08cf100dd 0xc620dfc1bf03d6 0xd7c30f41eb8246) (w 0xda41da42c98986 0x4a404a42df8246 0x4a60c68328812b 0xd0e21884a51a0d))) (q (q (w 0xcf619e835300b1 0xc621a9c4cb0df5 0xe5c005435780d6 0xe3e13f80730982) (w 0x98400586cf0019 0x194a005c04904fe 0x12603982630816 0xcac039c35f077d)) (q (w 0x98e195868484c3 0x9fc6828ba50881 0xd6420f43978eba 0x14c05e8dfa86b3) (w 0x9e41208f8280a7 0xe8651082fe84f3 0xb1648982c5015d 0xfc695823f03f5)))) (q (q (q (w 0x2a4c3b4835883f7 0x96c087423f84fe 0xbfc0d680150aea 0xa1c347810f832e) (w 0xb6c11f8141015e 0xd6616182c50742 0x1743f583fd00b1 0x654124853904f2)) (q (w 0xf8400b83590ee6 0xe8416d827f03f6 0x5e15f82c3058a 0x14e402e805300b1) (w 0x1240864053832a 0x2a3c0f98dbf0026 0x5dc26180050726 0x368431186bb1ba6))) (q (q (w 0x7ec09b823f1892 0x1dcc13c8297032a 0x4e13f82490fd6 0x8fc3f0800505fd) (w 0xb1416d82c30742 0x41042bd82c8800b 0x2e5c1b3825b00d6 0x4c28882af000a)) (q (w 0x9e43f58053060e 0x1dcc0ca82970492 0x2bc14382bf04fe 0xb141d0823f0282) (w 0x43c00b82db0586 0x1a3c05782870282 0xb0c16283a1047e 0x9fc0fd8ca105b6))))) (q (q (q (q (w 0xb0c16d82bf0742 0x2c6824005858a 0x34038838e8017 0x5e36b82628027) (w 0x1ac0ac8dd3023d 0x1a14195831b062e 0x383a024ccc71612 0xeac1c9873f0736)) (q (w 0x1a12029c769074a 0x4d41cb405d8636 0xbfc086c27f0eba 0xb6c1d08005058a) (w 0xdfc34240058586 0x1744608124821f 0x7ac0ac405d823a 0xcfc00b8cc700d6))) (q (q (w 0x47e2bd82dc802f 0x20e209ac32b077d 0x38fa0bbc59104ba 0xdcc11c41eb87d6) (w 0x9262e282908473 0x97643089f713a9 0x37606e8f09031d 0x90e16a82cd0485)) (q (w 0xfc4131c2cd05d9 0xef213cc04301ba 0x2fcc0fe429786b6 0x3741f88021055f) (w 0x38a206ec2790086 0x2a4c0b6427987de 0x1641f78500857f 0x4dc05c809b00ae)))) (q (q (q (w 0x87441784b70f7a 0x60c16a80d709b2 0x52c0d6818f0132 0x845f98259032e) (w 0x9e402b80588173 0x96405c80bf055e 0x26202bc02117e6 0x840d6818f04d2)) (q (w 0x2e602b856f032e 0x2e405f829707fd 0x845f980571696 0xdb41e7809880af) (w 0x2fc1bb40b9831e 0x1e3410a847f0172 0x375c68b81850052 0x840d680570b4e))) (q (q (w 0xaf202bc0dd04b6 0x2d2c7bb82170462 0x1a9c02880390e66 0x6165f980208173) (w 0xb9c28083eb0261 0x54c73e81c10232 0x3cc0ce80c1038e 0x13c13886af0d5a)) (q (w 0x1fb2027c34b153a 0x2640ee84d905aa 0x63c02780f701e7 0x15c01c816d035a) (w 0x15bc134404f830a 0x65c0c78099009e 0x15c01c816d035a 0x3e8c0fe404f830a))))))) (q (q (q (q (q (q (w 0x4641e483fe8233 0x61402b8039009e 0x13c3a88020809f 0x8a027c0570072) (w 0x1cea02bc35b06ba 0xfb402c411982da 0x6165df81fc82a7 0x1ca0cec0bf04f1)) (q (w 0xd940274073875a 0xac40e282bc843b 0x8720e1c2b10386 0x8340ac421d855e) (w 0x68c45f8db5089e 0xe340088178841b 0x8340cf80b901b2 0x2d2c2d8803902da))) (q (q (w 0xdc2d38391078e 0x465a586af00a2 0x13a05cc90b0be9 0x304011822f1caa) (w 0x13041ed40d9843a 0x1cf20bcc0ff03d6 0x67e06080851526 0x34c01b81790111)) (q (w 0x21427a85af043a 0x2e2069c19f0722 0xe4406981f10b82 0x280c422819f0ade) (w 0x3640ee886510da 0x3640ee804f194e 0x1cec15f873c8173 0x169c29a84fc81a7)))) (q (q (q (w 0x22208cc11901b3 0xab40e381e70ca6 0x13f428084170562 0x87405c811901da) (w 0x46632b831281db 0x2e407681c31695 0x2e41db81608173 0x2e45f98a208173)) (q (w 0x87406c816c8173 0x30439e86a70072 0x2e206cc0b904e2 0x4406cc0d9141e) (w 0x3fc02640118172 0xdc0088bf30936 0x169c2d7821d09ea 0x36401c873100a2))) (q (q (w 0x35c48a40118172 0x2d2c00881c280a3 0xfec5bc401181b2 0x3642d3873102da) (w 0xac46988039009e 0x441db80b9017e 0xe45f983fe8073 0x25b2008c011076e)) (q (w 0x15c0c240398ce6 0x29ec49540b98022 0x219450181f11302 0x37405c81dd0e32) (w 0xd2c6368321009e 0xe449540b98022 0x15c0fe40399302 0x15e05c8bf30022))))) (q (q (q (q (w 0x3663348ecb12cd 0x19a44d88a7b1249 0x1c6459483b281db 0x3b20bcc1dd12ea) (w 0x2fcc02b817901b2 0x13c06e80b9035a 0x13e008834b0642 0x16bc027819d0439)) (q (w 0x1232008c0110f1a 0x1438c88651406 0x840758c6d0022 0x13f2027c1fd19e2) (w 0x132c62c8623028e 0x14d4042876700af 0xefa027c5a7009e 0x19c02740b99866))) (q (q (w 0x2a4c63f406783fa 0x1d9c26586230322 0x13c29c8067010a 0x1c4c03d404f8b4e) (w 0x5d4143807700cf 0x33c0d6815509b2 0x36609b80eb0132 0x376027813303f9)) (q (w 0x280c32b87130625 0x14075871910ca 0x13c06e8cf10022 0x994008800301b2) (w 0x173a001c04f01ba 0x2a4c0a480030a6a 0x345c668875101ba 0x15a001c5a7009e)))) (q (q (q (w 0x75c329404f8a6a 0x17409181a280af 0x36618b830900bb 0x3762fa846502ed) (w 0xd346e883ef0619 0x16fc1da811d01a6 0x3742076c3910022 0x5b4353873d01b2)) (q (w 0xc62078c39101e2 0x4ce1c880d3023a 0x14046088d39025d 0x37441a783ef02a2) (w 0x3c41c880110266 0x374405e80d281e3 0x2f629e815109fa 0x32b45dc832f01b9))) (q (q (w 0x24ac0c180f106d6 0x1c941c880ed017a 0x22e4008895909c6 0xc03e89b71302) (w 0x189c7ae40bd8042 0x1144e440d389b2 0x256406380bd01a6 0x1e44436884510ce)) (q (w 0xc17e843f10de 0x171c03140bd8022 0xc9c06e824b06de 0x14f449581831832) (w 0x138c392839109fa 0x2b45f183231172 0x5840f189b70416 0x21b442280850dd2)))))) (q (q (q (q (q (w 0xb64578886f0f22 0x1f74150809b0042 0xc8c001843f10ce 0xbf44ac896d1302) (w 0x31c05e801103be 0x18c10d8a2080c7 0x15dc12a8248815b 0x24604885fb0bf2)) (q (w 0x13205ec71300c5 0x60404640d3802a 0x4ec2b78bd8811b 0x9b425885c30bee) (w 0x2f8c125839d06de 0x21b443788450f22 0x10ac3eb809b0646 0xb2c15187b3011a))) (q (q (w 0xa8427084df036e 0x1f7441882d915e2 0x19c414481ad09c6 0x290c10081750646) (w 0x57c21588670fba 0x18c0698175165e 0x4400182db015a 0x23605e8b4d017a)) (q (w 0x136404b80c90871 0x2c9c0a480f30412 0x2b6c0b788031526 0xa240c781ad0e9e) (w 0x14312817501ee 0xbdc0dc804d0022 0x63c05680f70006 0x1ec008806302ea)))) (q (q (q (w 0x462001c08d017a 0x48c1da40118fd2 0xda40ac406382b2 0x135c000850a811b) (w 0x26e0018b9a812f 0x25c44bc8205128d 0x2f63138998815b 0x33c4064ce8112d9)) (q (w 0x26844e48627059a 0x11404280031302 0x15f46e340dd8042 0xd2c39c40ed89a6) (w 0x25c4294897481e3 0x46618a889481e7 0x4be6ee8e1b0341 0x206a099c22d02bd))) (q (q (w 0x10ec25c80ab0f6a 0xba40ea8dee8157 0x352c0fa87948277 0x142c01d802b07ee) (w 0x5940c180cf01d2 0x22e40f1813b1256 0x219c52389b71342 0x21b43dd8865155a)) (q (w 0x19bc0b08991034a 0x80c0648959025e 0x2140d2883100ea 0xb3406e89b70a52) (w 0x189c43384d71302 0xae00189a11392 0x17c201dc5c1136d 0x308c3c985590156))))) (q (q (q (q (w 0x134c37482990076 0x26dc4c085290ae2 0xa1c4ac403b8116 0xa1441884ef0076) (w 0xac26985710332 0x21b4523882d108a 0x2724313808510ce 0x268406e89b70a52)) (q (w 0x26844db822d0006 0x8406e80031302 0x1c2c65b81568057 0xae022802a8077) (w 0x3ca045c1330379 0x2efc04d40ab859a 0xe2400780948137 0x8d46dd8d03063a))) (q (q (w 0x6b41a5873b1692 0xc42007c2830ea2 0x365c4e140958cd2 0x134c38c88670cd2) (w 0x7dc0078029012a 0x6b404d8bbf0ea2 0x16b425940298056 0x1d44014809b81f2)) (q (w 0x1ecc24c40298056 0xf8c40c82a3013e 0x211414284ed0076 0x291c03a84d71062) (w 0x219c436866f013f 0x134c2b8862703de 0x266c4e18311045a 0x19a44d8897b115e)))) (q (q (q (w 0xa6401581ad0006 0x35c48d40c98052 0xac3a781ad0336 0x20c206bc003132a) (w 0x35c4af828f034a 0x1c644338865155a 0x189c0018971059a 0x3a1c0a2811281af)) (q (w 0x37741a580f11526 0x21b404f808681bb 0x258411682cd10ce 0x134c33786271132) (w 0x6b42698d96813f 0x1ba404f8ab510ce 0x35c041802b035a 0x1d3c6ee856f0532))) (q (q (w 0x20c2014c0290056 0x134c14788671c6e 0x25e44cc8965156a 0x3740d680030052) (w 0xa601580c90e9e 0xaa041c0151735 0x326026809f8e26 0xa60158029002a)) (q (w 0xc0968bbf02d5 0xc21440298052 0x37602680d78056 0x26a074c47d02cd) (w 0x2efc064409b8ea2 0xb5c1cc85f481e3 0xb1c1b681ff107e 0x55406e80f7042a)))))))) (q (q (q (q (q (q (q (w 0x63c06280991556 0xc061857109a6 0x3c40cb802b035a 0x34c014807b0c4a) (w 0x3c401582d5013e 0x19540a540c58052 0x2efc0fb800e81bb 0x35c06e400f8ea2)) (q (w 0xc015800f1c56 0x3e014807b018a 0x377405d80e907b9 0xfc174804d0e9e) (w 0x196409b80f11c56 0x27c03d800f022a 0x144401581ad0006 0x4b2007c029018a))) (q (q (w 0xc015800f0136 0x1c41c5400f818a 0x2cd41a18ef50392 0x35d401f85430996) (w 0x35ec418801116f2 0xc0d2804d19e2 0x2cbc007802b0ea2 0x27c01580d3013e)) (q (w 0xac2eb8ea48023 0x6ec19788888053 0x15740e7811080e3 0x5740688163056e) (w 0x95415d826b0472 0xa14095807104a6 0x204c42881d101da 0x1eb43f4881d0fb6)))) (q (q (q (w 0x1ec17887af100e 0x134c0c78aab013e 0xa1c00280030186 0x96c0df800f02ea) (w 0xac0d6801102aa 0xa42658ef48137 0x88432a814b19e2 0x6e403d85110006)) (q (w 0x1ec32c81370cb6 0x46008809b013e 0xac00880151441 0x219c5978f5c8023) (w 0x27c0d282db0e32 0xac001800f02ea 0x20c4433808a8053 0xa1c079809f165e))) (q (q (w 0x5d400180110052 0x6f2014c02b001e 0xc04f802909a6 0x2af2014c02b035a) (w 0x315c314808b8142 0x1f74523828505b2 0x3d74384871910ce 0xb6c80d871910ce)) (q (w 0x540ba81ad0106 0x26c2698b9a8137 0x27a204dc015035a 0x5404d80830a52) (w 0x4401580030052 0xcc45254029801e 0xa1c17840838152 0x5d40d6800300f6))))) (q (q (q (q (w 0x540aa809f001e 0x26e014802b0192 0x4ac03884370121 0x410442887e507ce) (w 0x7443d6870d0106 0x19643128aab050e 0x1403d857109a6 0x55404d87e91082)) (q (w 0x324374801500de 0x3c0ba81ad013e 0xc061818f0056 0x4b40088029032e) (w 0x18a001c0030022 0xc2c48f400f826a 0x1343898e548023 0x2a4c0d08ad28053))) (q (q (w 0x39a015c1710d66 0x6ec16080190196 0x16042c284f102e6 0x118452687bb0fca) (w 0x29c14388070e1a 0x1c0c59b83b880c7 0x26b4031892080df 0xb4401040638cae)) (q (w 0x1da401540298052 0x293c133402b8006 0x9fc3b48a950016 0x5a454980530006) (w 0x29741e183af1766 0x9fc3b4835505c6 0xac01440538006 0x217c00589908057)))) (q (q (q (w 0x27042b885c105f2 0x1a9c4d08959136e 0x29ac0bf8015004a 0x432038c0030ed2) (w 0x29ac096807f047e 0x8416a825b020e 0xac03884d90006 0x2c1b240838052)) (q (w 0x201c404895b047e 0x25642e082870c4e 0xc3b489b71392 0xa4015807109b2) (w 0x2a048c08300fa 0x2e0018769047e 0x2cbc32b8063132d 0x78c208800b0e26))) (q (q (w 0x20c03e800509b2 0xc048817514d6 0x35e4014802b00e2 0x14a005c0830122) (w 0xa400580030102 0x12c6be80c68017 0xe01480030016 0x2de2005c71302f9)) (q (w 0xc0b040298e26 0xa600180290057 0xa4001800b0371 0x29c64940038056) (w 0xa3400f400b8a5e 0xa600580a50516 0x2a000c0010cfd 0x3c544948e8f050e)))))) (q (q (q (q (q (w 0xdc4014400b8006 0x29c66482b909e2 0x1c6443387dd148e 0xa410289228053) (w 0x299c18f858b04a6 0x1c6419c833b10ce 0xea400288770232 0x268400282210016)) (q (w 0xb24046400b92b2 0x16419e81930242 0x2d5c0d780fb04ee 0xa63b986c50996) (w 0x840058025118d 0xae33789188017 0xccc4af875912e1 0x19c449a80fd190a))) (q (q (w 0x12e001899f0752 0x80a005c7130015 0x14e00189591e2a 0xc7c2b781b31261) (w 0x21dc433833314ce 0x2b2031c3a90e32 0x101c00688770666 0xea4005806316c6)) (q (w 0x2b41778374801b 0xea443b83210666 0x2564005800d1116 0x4e4433400b80a6) (w 0x145c002800a801b 0x8438989a1008a 0xc75c400b8e26 0x18e0058bd680a7)))) (q (q (q (w 0x1c6001800b1d71 0x17608e8b9700b9 0x1c42bd83a91661 0x2cbc0d684d302ea) (w 0x2d540058063002a 0xa1c05740638016 0xbbc0fd407180c6 0x18c010408184fe)) (q (w 0x50461b8cb08107 0xc14381ad09a6 0xfc14a8432811b 0x26432d85430372) (w 0x1ec312808d014e 0x6b42bd84d30996 0x20c00182870282 0x18c00580c3015e))) (q (q (w 0x18c005807b0206 0x23604083ba8107 0x24615089ef0e59 0x6e4041808d0441) (w 0x18c005807b0cb6 0x13a427382b2811b 0x1f6c27287ae8137 0x8cc04d82a10b7a)) (q (w 0xc0578141031e 0x18940618071011a 0x2c041806300f6 0x18c005807b0206) (w 0x5d44ac400b800a 0x22a038c28700c7 0x275202fc62900be 0x1b1402440838006))))) (q (q (q (q (w 0x1c1c315805e8093 0x20c6048c8b00bf 0x291c53387dd00e2 0x1c4c031871910ce) (w 0x13b2038c00b025a 0xa3400f86571d8a 0x3024523870b0516 0x1c644338a671a46)) (q (w 0xea408f80530006 0x6b400a8b2f00a6 0x18c03881b517ae 0x544d040638016) (w 0x4b4031894b0096 0x17a005c0050016 0x204009404b8e12 0x17e00580208027))) (q (q (w 0x17c0d68287023d 0x2bc01a81bf04b6 0xc00581410186 0x389a01ac2070017) (w 0x12c101405f8006 0x299c523805f1812 0x2c38c88670fba 0x2c0b54035806a)) (q (w 0x2c5cd8005006a 0x8ac3898021006b 0x562005c00b006a 0xca42078b5704ee) (w 0x14d40d98eb10082 0x1074094826e806b 0x14d426580b28097 0x132c5ff8db080bf)))) (q (q (q (w 0x21ea031c773006a 0x2065b78071885e 0x35c2045cd890d09 0x31c26c804b0ade) (w 0x275401283a90016 0x944e486270006 0x26da046c959050e 0x20600189d50102)) (q (w 0x260412e850f10f5 0x189c1438081011a 0x273c01283a91392 0xc0b0895913aa) (w 0xa6c17a88308103 0xea2046c1b70c6e 0xed2024c68f0092 0x26e19b861b1ebe))) (q (q (w 0x53c0fc84190bfd 0x76413a8b3715aa 0x132c04d835f02b2 0xb7c194805f0a6a) (w 0x1bea04fc00b066e 0x3b5c179408b8116 0x12c04f83a91256 0x2754463802500be)) (q (w 0x2c0408337139e 0x6a2025c3650006 0x56c1bd824f049a 0x12343fc829d011a) (w 0x4c00c82531256 0x2b8c4c084dd0b0e 0xce419d82471062 0x299c50187bb0666))))))) (q (q (q (q (q (q (w 0x321443b8627050e 0x82c433886510da 0x9421583a91392 0x256420888c703c6) (w 0x26dc45c89cf13aa 0x19a41b280030096 0x6340c440138e26 0x90411d87030652)) (q (w 0x132c01a80631b62 0x4c4e040198a6a 0x16c6ba40358cae 0x62c187404b96f2) (w 0x188413d8ac502b2 0x132c59a81e50782 0x2de443b85111aea 0xea402589770666))) (q (q (w 0xc4df80150eb6 0xd40ba8657009a 0x362025c0130016 0xc7a02fc3a70d52) (w 0x19a44dd801500e2 0x195c4df89ad0aea 0x4c0258035035a 0xc35d40138006)) (q (w 0x12e00189be806b 0x502031c00312fd 0xc0a140818006 0x27e00187e0811b) (w 0x3be2050c0031d89 0xc03640a58006 0xe001835080db 0x22a053c0130041)))) (q (q (q (w 0x3546b8408b8d8a 0x540df80af050e 0x6b40cb80810aea 0x4c053801504b6) (w 0x28da054c0a71442 0x1f7c428829f060a 0x21ec43e809d0146 0x40a048c72d0122)) (q (w 0x4c05380a900b6 0x19c009865b0372 0x262033c013014e 0x1afc0ac80910316) (w 0x88c13d8703158a 0x186431083c10ade 0x132c29a8b3503ca 0x196c0dc8659026e))) (q (q (w 0x6b4555800b00f6 0x2bc14380a90eb6 0x29c00a81bf02aa 0x4c04080670466) (w 0xd5a005c0a70e26 0x19e02e81270656 0x175c0f281171e2d 0x6cc7b283870fd6)) (q (w 0x6543ae84cb0a86 0x2762ba89948123 0x2e02680050015 0x28e16f826102b1) (w 0x2652002c0050025 0x4e5b787270af6 0x1600283830015 0x36c40a9400b8532))))) (q (q (q (q (w 0x29e00281c50382 0x2a600285350425 0x3aa056c2fb1141 0x1403e842700b6) (w 0x26b45ce8d2c815f 0x2de46ba80af00b6 0x540d686571372 0xa3c08f40af97ae)) (q (w 0x2bc32b8963132e 0x5459783a9035a 0xf2c49040af97ae 0x21dc2948533132e) (w 0x258c4bb89ad064a 0xea45bc8d750cae 0x3bcc1ce40b3800a 0x1e44288862102f6))) (q (q (w 0x3474192888110ee 0x79432b896312ee 0x2de46ba84cb166a 0xea405780b30eb6) (w 0x2582057cbd7002a 0x2bc029405180a2 0x7941e08026815f 0x2cd421983d91b1e)) (q (w 0x132c2a18b63007e 0x9e00282e90eb6 0xa42057c0af0099 0x95433e867f0922) (w 0x1ca431382510606 0xc7c1d489c90b0e 0x26dc1bc832d008a 0x33c1478a2918a2)))) (q (q (q (w 0x1eec447896d1256 0x21b4533884f1406 0x1f438c886710ca 0x582022c00503c2) (w 0x2602059c0af004a 0x25b405983a91a3a 0x1f438c886714ce 0x2dbc4ba4045808a)) (q (w 0x15545e640b381ca 0x14414789af0022 0x299c5568b6f0e4e 0x1f438c886710ca) (w 0x541d481e1035a 0x2ca008c005008a 0x540d683a900e2 0xeea008c011008a))) (q (q (w 0x660028019005a 0xd4c34783410e4d 0x1dcc00c86c50052 0x9bc0948f888053) (w 0xda41224045800a 0x74a028c773031a 0x9f402c815908fe 0xe7c5ab809f04ee)) (q (w 0xd0402840718652 0xc84022804100e2 0xea418f88770ade 0x1c644338a670052) (w 0x7843b980190442 0x1c4c00280af0022 0x61c1f24019815e 0x132c2578c590c46)))))) (q (q (q (q (q (w 0x84411440298a6a 0x75c0e080310362 0x36ec1524041800a 0x2a401b8db12062) (w 0x132c29a80ff0082 0x8d40e54041800a 0x75c19481b104f6 0x2a41b480a70046)) (q (w 0x38c19b809b011e 0x14600284cb0a6a 0x1c61948df702b1 0x149426c814d1459) (w 0x26044e4828f0c4e 0x23e1d48c6d12da 0x13e411484190209 0x2a40eb80570062))) (q (q (w 0x14265853501fe 0x144047892a8137 0x4400c80e30082 0x1060b08005015e) (w 0x402047c025015d 0x103c20280710162 0xba401f8b631b06 0x1c600284cb0a86)) (q (w 0x1c644328a030071 0x6600c80410442 0xe600880af00e2 0x363c219847f0069) (w 0x132c2a182e9007e 0x23c00c8035800a 0x1c4c0b080110072 0x2ba008c085015e)))) (q (q (q (w 0x4600880198e26 0x27201cc6c5021d 0x441b240418af6 0x23e3378f448023) (w 0x1f407583371dd9 0x64008409d800a 0x660d2895a8023 0x2bc38980110105)) (q (w 0x27e0f08d748023 0x247a057c2d301e9 0x27c00240b185a6 0x35d204fc011015e) (w 0xb344c040af8796 0x18e16680628177 0x1a600281d700d1 0x31636784bd0dfd))) (q (q (w 0xca05ac0b50009 0xd94002801103c2 0x1860308004818f 0x31e00880c70175) (w 0x3ed40388b970069 0x240fe4035800a 0x3266bc80c680e3 0x27e0638713013d)) (q (w 0x90c05582b51475 0x31c0d68011013e 0x2f45fd83d48197 0x2b42ad80cb0f5e) (w 0x2ac4402824309b2 0x10443d88751042 0xea421280b30156 0x31c0d68015004e))))) (q (q (q (q (w 0x1044008809f00c6 0x4404f8095000a 0x4404f8f090192 0x10404f80428083) (w 0x1d7476640118022 0x9fc19f8a610702 0xdd41b28041800a 0x4419f800905ca)) (q (w 0x7840024063800a 0x1c4031c0631116 0x18e03183ff000a 0x3632038c6570141) (w 0x1c418f887b14fa 0xec268863880e3 0x349441d86a304ae 0x219c5238a6700da))) (q (q (w 0x260404980bb087e 0xf2c45c80031342 0x21da001c00500c6 0x33f402f83a904c6) (w 0x44412809d0642 0xee00282e900c6 0x22c433868f00c9 0x98c0478d750e32)) (q (w 0xc7a032c52d011a 0x23c036c71914d2 0xec296806504c6 0x2d52001c0630006) (w 0x1401a80e30a2e 0xd8c45a83be8077 0x363c21983d9067a 0xd42a184cb16c6)))) (q (q (q (w 0xc07182e9007e 0xc5c1b04003800a 0x17419e83090146 0xd92032c0051eee) (w 0x10fa001c0830006 0x268404980bb001a 0x18c06f83cb1172 0x361b280050006)) (q (w 0x30a452388671b19 0x18c5aa803b0af6 0x10cc1f0803501c6 0x142658543007e) (w 0x39da01ac00d0006 0x4e201dc00501c6 0x1c6404388670036 0x98c269857b0076))) (q (q (w 0x38c03180df173e 0xc0068035000a 0x12001c1610106 0x4cc079400d9dda) (w 0x21ec53e81bd00e2 0x2ba009c3a90026 0x4c5bc800500c6 0xc00a8063035a)) (q (w 0x12a009c0030e26 0xc00986570e26 0x69c3a28a728027 0x37ec6dd8e8d2062) (w 0x143ad80bf1dda 0x1c4c0138d748037 0x1c4c5bc80030026 0xb8c00240038006))))))))) (q (q (q (q (q (q (w 0xd60e080048027 0x1201dc1c50009 0xd24002403f867e 0x18e1a380048097) (w 0x12038c2ad0009 0xa9c00240878562 0x23e4fd80048117 0x12049c0c10009)) (q (w 0x2a8c00240959542 0x2864668004813f 0x12055ccfd0009 0x85c00240ad8556) (w 0x2ce73e8004815f 0x1a05dcf770009 0x2c00e40078016 0x2600480048017))) (q (q (w 0x1200ec20f0009 0xdc002402d805a 0x2f65308004806f 0x1205fc3cb0009) (w 0xd1400240c1990e 0x3262138004818f 0x12065c23d0009 0xf0c00240d18426)) (q (w 0x35609f800481a7 0x132002c0170009 0x1c4c04240178006 0x192a001c003002e) (w 0x16418c80930746 0x17c02e80ab00c2 0x4400180650176 0x1965b08094802f)))) (q (q (q (w 0x2161be82190181 0xfc03385bf0031 0x6600880030442 0x2ac18e8d31015d) (w 0x21a02fc05f00ba 0x25682e80c11a62 0x1ac3b980650631 0x9fc01680c50196)) (q (w 0x4401f800300c2 0x76c2028124805b 0x1860918dc504e6 0x5e008801700bd) (w 0x4940ec807302b1 0x3bf4049802280bf 0x2eec48f4065810e 0x3c05181ab0b7e))) (q (q (w 0x1a3c393856f0b06 0x440018085000a 0x3e04980b2800b 0x74011804117ad) (w 0x446ba80130142 0x329a00ec04d16f2 0xc3a011c00301de 0x8a035c0030cae)) (q (w 0xe241d8402381b6 0x2ac0f282270c42 0x132c29a8031166a 0x541d480230eb6) (w 0xc0088089035a 0x746ba8b79009a 0x2f5c02d8040803b 0x35d45bc804d0022))))) (q (q (q (q (w 0x542bd806c8047 0x3840358bd7035a 0x14c00e8b550046 0x8e016801d809a) (w 0xa0418c8a790769 0x19440f4806e805b 0x48c19480ad00c2 0x7aa029c01d0022)) (q (w 0xd402c8125070a 0x4404980530076 0x7b4381403b803a 0x1c404385010842) (w 0x48c194803b09fa 0x1f443b8321005a 0x740088051011a 0xee01180030086))) (q (q (w 0x42402b827b043d 0xfa403c84a3174e 0xc04681310172 0x5c01681230652) (w 0x14e00e80110046 0x9ec06381d700bd 0x17a4154845d00b2 0x223c091811d00a6)) (q (w 0x4f419a87bb005a 0x329c43b886d0642 0xec01e82ed013a 0x10c1d484e30ade) (w 0xc008801d002e 0x144075402d8046 0x10c016806d00fa 0x8c00e8003002e)))) (q (q (q (w 0x96012801c802f 0x1bac11b800f00b1 0x1b3c1e88efd0052 0x26c07f803503ae) (w 0x26dc29a84cb0152 0x740018011004a 0xd942ba856f0046 0x1bbc0f9400f802e)) (q (w 0x2dc04d808b03ae 0x1542d280a709f6 0x2ac031804b07de 0x8c00e80030022) (w 0xd40eb8064802f 0x5c00e801101a2 0xdc0eb8efc8053 0x16a46d880a7010e))) (q (q (w 0x132c07f80170052 0x94036851100fa 0x7400180110086 0xaa00bc00f0046) (w 0x3ac03640298006 0xbb4012802905c2 0xc011800f002e 0x299c002801c801f)) (q (w 0x164328aad10ce 0x19fc0678075012d 0x1405281ab0c4e 0x1c4278aad044a) (w 0x1c6443b886710ca 0x163448f80b1114a 0x191418085830b16 0x1243ac83950442)))))) (q (q (q (q (q (w 0x16001801d0022 0xc04f825f00e1 0x6400bc011007e 0x14393887b1562) (w 0x1044009800f0092 0x4401f801d008a 0x94019806c800b 0xc11080050af6)) (q (w 0x16008800f0eb2 0x22dc1e983df0169 0xc745cb83f50d06 0x17401c8067011e) (w 0xf452b8069007e 0xc0098011003a 0xa2009c013002e 0x15ec012806d05a6))) (q (q (w 0x443ac80050026 0x16001800f0442 0x1d464a84d70001 0x33c2688627044a) (w 0xc0448b8979000e 0x4f400e86450022 0x219c42783a910ee 0x329c43687bb111e)) (q (w 0xc021806d0b16 0x2c00f86428003 0x694313807509ae 0x162c00083351392) (w 0x219c09e88491342 0x10c653806d10ee 0x3c11081e30822 0x941d480050006)))) (q (q (q (w 0x395400e871306ca 0xe389801c8003 0x7438981610002 0x204000c0030106) (w 0x160008aaa8007 0x822003c11f0185 0x35410a807f0012 0x540aa862d0082)) (q (w 0x2240d684d900f6 0x1ec085800105aa 0xe0406940098002 0x3ac03b8215007e) (w 0x55403d805b026e 0x6b426c875d002a 0x2240048099019e 0x1ec064810b0002))) (q (q (w 0x34fa005c0010012 0x407b82150f2e 0x2f41c08094801f 0x734167800f007e) (w 0x16c04c81b9019e 0x2400581030122 0x55431681ad09b2 0x403d8089002a)) (q (w 0x4dc05f810a8013 0x63c1348cc50132 0x24393887b1562 0x6b403d81970aea) (w 0x40448015037e 0xbac825400b8006 0x196409682851632 0x4ac00580c309a6))))) (q (q (q (q (w 0x21fc4108851108a 0x1ba4393887b10fa 0x540aa862d037e 0x6b40cb857500f6) (w 0xc00080050112 0x1cb42b7800c8017 0xb1c07b8875064a 0x55431681bf0036)) (q (w 0x240c7807b002a 0x2240d684d90016 0x13a006c0010006 0x224005875b0012) (w 0xe247af8c62801f 0x3a2c0f282270c42 0x3c0188db10156 0x1d6c00484cb0a6a))) (q (q (w 0x3dc081800b0112 0x26402180cf0872 0x540aa862d001a 0x1364004818f00f6) (w 0x360008089035a 0x1e00080070005 0x40018d9d0185 0x11c1f1802e801f)) (q (w 0x13b430980cd147e 0x20842fe8ab105d6 0x1c149800f10f6 0x2641108043019e) (w 0x15ec081811b004e 0x18b40df800d0186 0x63c03d801502aa 0x6b426c800b0012)))) (q (w 0xc00080050112 0x1c4c00080208007 0x402680030003 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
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
  intro h27 h43 h50 h52 h58 h59 h61 h63 h64 h114 h123
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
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
  have u107 := (R u43 Z2170 43)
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
  have good : Claims4 f s2467373 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3616,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1019,Z1769,Z2466⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3879,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1210,(R u70 Z1951 70),Z2730⟩,⟨⟨Z575,Z4004,Z575,Z575⟩,Z1428,(R (R Z2168 u105 105) u122 122),Z2909⟩,⟨⟨Z755,(R Z4101 u63 63),Z755,Z755⟩,Z1564,Z2340,Z3320⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3710,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1054 u69 69),Z1836,Z2486⟩,⟨⟨Z431,Z3917,Z431,Z431⟩,(R Z1292 u58 58),(R u71 Z2000 71),Z2768⟩,⟨⟨Z619,Z4026,Z619,Z619⟩,Z1481,(R u43 Z2231 43),Z3097⟩,⟨⟨Z792,(R Z4122 u63 63),Z792,Z792⟩,(R Z1613 u64 64),Z2363,Z3376⟩⟩,⟨⟨⟨Z188,Z3759,Z188,Z188⟩,(R u70 Z1103 70),(R Z1875 u5 5),(R u52 (R u50 Z2557 50) 52)⟩,⟨⟨Z466,Z3942,Z466,Z466⟩,(R u27 Z1376 27),Z2043,Z2818⟩,⟨⟨(R u70 Z664 70),Z4046,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1509,Z2266,(R u123 Z3243 123)⟩,⟨⟨Z873,(R Z4157 u63 63),Z873,Z873⟩,Z1634,(R u43 Z2383 43),Z3443⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3841,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1155 71),(R u6 Z1912 6),(R u52 Z2654 52)⟩,⟨⟨Z528,Z3973,Z528,Z528⟩,Z1394,(R u57 Z2083 57),Z2854⟩,⟨⟨(R u7 Z703 7),Z4082,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1529,Z2306,Z3301⟩,⟨(R Z950 u91 91),Z1693,(R Z2430 u107 107),Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3629,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1031,Z1784,Z2471⟩,⟨⟨(R u1 Z373 1),Z3900,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1223 57),(R u7 Z1965 7),(R Z2750 u125 125)⟩,⟨⟨Z579,Z4009,Z579,Z579⟩,(R Z1450 u61 61),(R (R u43 Z2193 43) u59 59),(R u57 Z2927 57)⟩,⟨⟨Z771,Z4108,Z771,Z771⟩,Z1576,Z2345,Z3331⟩⟩,⟨⟨⟨Z88,Z3718,Z88,Z88⟩,(R u6 Z1069 6),(R Z1846 u116 116),(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z440,Z3927,Z440,Z440⟩,Z1312,Z2005,Z2782⟩,⟨⟨(R Z628 u69 69),Z4030,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1488,Z2235,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z814,Z4138,Z814,Z814⟩,Z1619,Z2368,Z3384⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3776,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1116 7),Z1884,(R u52 Z2601 52)⟩,⟨⟨Z474,Z3948,Z474,Z474⟩,(R u27 Z1380 27),Z2051,Z2835⟩,⟨⟨(R u70 Z673 70),Z4051,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1513,(R Z2270 u107 107),Z3257⟩,⟨⟨(R Z896 u114 114),(R Z4161 u63 63),(R Z896 u114 114),(R Z896 u114 114)⟩,Z1638,(R u43 Z2389 43),Z3491⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3860,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1178,(R u6 Z1924 6),(R u52 (R u50 Z2658 50) 52)⟩,⟨⟨Z552,(R Z3978 u63 63),Z552,Z552⟩,Z1415,Z2130,Z2859⟩,⟨⟨(R u71 Z720 71),Z4087,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1533,(R (R Z2325 u105 105) u125 125),Z3305⟩,⟨Z982,Z1720,Z2435,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3670,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1037,Z1799,Z2478⟩,⟨⟨(R u1 Z382 1),Z3904,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u57 (R u27 Z1231 27) 57),(R u7 Z1974 7),(R u50 Z2754 50)⟩,⟨⟨(R Z601 u5 5),Z4015,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1462,Z2223,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z778,(R Z4112 u63 63),Z778,Z778⟩,(R Z1585 u91 91),Z2354,Z3339⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3733,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1089 70),(R Z1850 u116 116),(R u57 Z2503 57)⟩,⟨⟨Z450,Z3932,Z450,Z450⟩,(R (R Z1320 u89 89) u122 122),Z2019,Z2793⟩,⟨⟨(R u6 Z642 6),Z4035,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1493,Z2240,Z3198⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4143,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1624,Z2374,Z3412⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3806,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1139 71),Z1892,(R u123 Z2640 123)⟩,⟨⟨(R u27 Z486 27),Z3957,(R u27 Z486 27),(R u27 Z486 27)⟩,(R u27 Z1384 27),(R u57 (R u43 Z2067 43) 57),Z2839⟩,⟨⟨(R u70 Z679 70),Z4058,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1518,(R Z2274 u107 107),Z3293⟩,⟨⟨(R u27 Z916 27),Z4165,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u1 Z1647 1),Z2410,Z3522⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3866,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1193,(R u70 Z1938 70),(R u52 (R u50 Z2662 50) 52)⟩,⟨⟨Z561,Z3984,Z561,Z561⟩,Z1419,(R Z2141 u58 58),Z2895⟩,⟨⟨(R u71 Z727 71),Z4091,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1537,Z2330,Z3309⟩,⟨Z998,(R Z1742 u114 114),(R Z2456 u64 64),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3691,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1045,Z1829,Z2482⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3911,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1269,(R u71 Z1993 71),(R u50 Z2760 50)⟩,⟨⟨Z612,Z4020,Z612,Z612⟩,(R (R Z1477 u89 89) u125 125),(R u43 Z2227 43),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨Z787,Z4118,Z787,Z787⟩,Z1599,Z2359,Z3353⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3746,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1097 70),Z1860,(R u50 Z2547 50)⟩,⟨⟨Z457,(R Z3937 u63 63),Z457,Z457⟩,(R (R u27 Z1345 27) u59 59),Z2034,(R Z2802 u114 114)⟩,⟨⟨(R u6 Z650 6),Z4042,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1499,Z2262,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u50 Z860 50),Z4153,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1628,Z2379,Z3433⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3835,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1148 71),(R Z1902 u69 69),(R u52 (R u50 Z2650 50) 52)⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3968,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,Z1388,(R u57 (R u43 Z2076 43) 57),Z2845⟩,⟨⟨(R u7 Z691 7),(R Z4062 u63 63),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1523,(R Z2297 u61 61),Z3297⟩,⟨Z931,(R u65 Z1670 65),Z2418,Z3550⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3875,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1200,(R u70 Z1946 70),Z2700⟩,⟨⟨Z569,Z3994,Z569,Z569⟩,(R Z1423 u91 91),(R (R Z2164 u105 105) u122 122),Z2905⟩,⟨⟨Z735,Z4097,Z735,Z735⟩,(R u27 Z1546 27),Z2334,Z3315⟩,⟨(R Z1002 u116 116),(R u43 Z1754 43),(R Z2460 u64 64),Z3606⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1022,Z1773,Z2467⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3881,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1212,Z1952,Z2736⟩,⟨⟨Z576,Z4005,Z576,Z576⟩,Z1430,(R u43 Z2183 43),(R Z2910 u116 116)⟩,⟨⟨Z758,Z4102,Z758,Z758⟩,Z1569,Z2341,Z3321⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3713,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1057,Z1838,Z2487⟩,⟨⟨Z433,Z3918,Z433,Z433⟩,(R Z1293 u58 58),(R u71 Z2002 71),(R u50 Z2770 50)⟩,⟨⟨Z622,Z4027,Z622,Z622⟩,Z1482,(R u43 Z2232 43),(R (R Z3104 u116 116) u122 122)⟩,⟨⟨(R u1 Z795 1),Z4132,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1615,Z2365,Z3378⟩⟩,⟨⟨⟨Z189,Z3760,Z189,Z189⟩,Z1105,Z1880,(R (R u50 Z2566 50) u58 58)⟩,⟨⟨Z468,Z3943,Z468,Z468⟩,(R u27 Z1377 27),Z2045,Z2819⟩,⟨⟨(R u70 Z667 70),(R Z4047 u63 63),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1510,Z2267,(R u123 Z3244 123)⟩,⟨⟨Z876,Z4158,Z876,Z876⟩,Z1635,Z2384,Z3446⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3854,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1156 71),(R u6 Z1918 6),(R u52 Z2655 52)⟩,⟨⟨Z548,Z3974,Z548,Z548⟩,Z1412,Z2117,Z2855⟩,⟨⟨(R u7 Z704 7),Z4084,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1530,Z2311,Z3302⟩,⟨Z951,(R u50 Z1701 50),(R Z2431 u107 107),Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3651,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1032,(R Z1794 u107 107),Z2472⟩,⟨⟨(R u1 Z376 1),Z3901,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1225 57),(R u7 Z1967 7),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z580,Z4010,Z580,Z580⟩,(R Z1451 u61 61),(R (R u43 Z2194 43) u59 59),(R u57 Z2928 57)⟩,⟨⟨Z772,Z4109,Z772,Z772⟩,(R Z1581 u91 91),Z2346,Z3333⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3719,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1074 6),Z1847,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z442,Z3928,Z442,Z442⟩,(R (R Z1317 u89 89) u122 122),Z2011,Z2783⟩,⟨⟨(R Z631 u69 69),(R Z4031 u63 63),(R Z631 u69 69),(R Z631 u69 69)⟩,Z1490,Z2236,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z821 65),(R Z4139 u63 63),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1620,Z2369,Z3385⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3780,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1118 7),Z1886,(R u52 Z2604 52)⟩,⟨⟨(R u27 Z477 27),Z3952,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u27 Z1381 27),Z2054,Z2836⟩,⟨⟨(R u70 Z674 70),Z4052,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1514,(R Z2271 u107 107),(R Z3261 u125 125)⟩,⟨⟨Z898,Z4162,Z898,Z898⟩,Z1639,(R u43 Z2393 43),Z3500⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3861,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1181,(R u6 Z1925 6),(R u52 (R u50 Z2659 50) 52)⟩,⟨⟨Z557,Z3979,Z557,Z557⟩,Z1416,Z2135,Z2887⟩,⟨⟨(R u71 Z721 71),Z4088,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1534,(R (R Z2327 u105 105) u125 125),Z3306⟩,⟨Z983,Z1721,Z2439,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3677,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1039,Z1803,Z2479⟩,⟨⟨(R u65 Z396 65),Z3906,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 (R u27 Z1232 27) 57),(R u7 Z1976 7),Z2755⟩,⟨⟨(R Z602 u5 5),Z4016,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1468,(R u43 Z2224 43),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z781,Z4114,Z781,Z781⟩,(R Z1586 u91 91),Z2356,Z3341⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3735,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1091 70),(R Z1851 u116 116),(R u57 Z2505 57)⟩,⟨⟨Z451,Z3933,Z451,Z451⟩,(R Z1321 u122 122),Z2022,Z2794⟩,⟨⟨(R u6 Z644 6),Z4036,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1494,Z2242,Z3200⟩,⟨⟨Z845,Z4144,Z845,Z845⟩,Z1625,Z2376,Z3417⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3823,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1142 71),Z1895,(R (R Z2643 u113 113) u116 116)⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z3958,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,(R u27 Z1385 27),(R u57 Z2070 57),Z2840⟩,⟨⟨Z682,Z4059,Z682,Z682⟩,Z1519,Z2276,Z3294⟩,⟨⟨Z921,(R Z4166 u63 63),Z921,Z921⟩,(R u1 Z1653 1),Z2411,Z3545⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3868,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1194,(R u70 Z1940 70),(R u52 (R u50 Z2663 50) 52)⟩,⟨⟨Z565,Z3990,Z565,Z565⟩,Z1420,Z2154,Z2899⟩,⟨⟨(R u71 Z729 71),Z4093,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u27 Z1539 27),Z2331,Z3310⟩,⟨(R Z999 u116 116),(R Z1744 u114 114),Z2457,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3696,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1048,Z1830,Z2483⟩,⟨⟨Z421,Z3912,Z421,Z421⟩,Z1274,(R u71 Z1994 71),Z2761⟩,⟨⟨Z613,Z4021,Z613,Z613⟩,(R Z1478 u125 125),(R u43 Z2228 43),(R u123 Z3084 123)⟩,⟨⟨Z789,Z4119,Z789,Z789⟩,(R Z1609 u64 64),Z2360,Z3372⟩⟩,⟨⟨⟨Z141,Z3754,Z141,Z141⟩,(R u70 Z1099 70),Z1866,(R u50 Z2551 50)⟩,⟨⟨Z459,(R Z3938 u63 63),Z459,Z459⟩,(R (R u27 Z1346 27) u59 59),Z2038,(R Z2804 u114 114)⟩,⟨⟨(R u6 Z651 6),Z4043,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1500,Z2263,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u50 Z863 50),Z4154,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1629,Z2380,Z3437⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3837,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1150 71),(R Z1904 u69 69),(R u52 (R u50 Z2651 50) 52)⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3970,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,Z1390,(R u57 (R u43 Z2078 43) 57),Z2846⟩,⟨⟨(R u7 Z694 7),Z4077,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1525,(R Z2299 u61 61),Z3298⟩,⟨Z937,(R u65 Z1673 65),Z2422,Z3563⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3876,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1202,(R u70 Z1947 70),(R Z2721 u61 61)⟩,⟨⟨Z570,Z3999,Z570,Z570⟩,(R Z1424 u91 91),(R Z2165 u105 105),(R Z2906 u116 116)⟩,⟨⟨Z739,Z4098,Z739,Z739⟩,(R Z1558 u63 63),Z2335,Z3317⟩,⟨(R Z1003 u116 116),(R u43 Z1757 43),(R Z2461 u64 64),Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1025 u5 5),Z1775,Z2469⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3896,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1213,Z1958,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z577,Z4007,Z577,Z577⟩,Z1433,(R u43 Z2185 43),(R Z2911 u116 116)⟩,⟨⟨Z760,Z4105,Z760,Z760⟩,Z1570,Z2342,Z3323⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3715,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1065 6),Z1840,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z434,Z3923,Z434,Z434⟩,(R Z1294 u58 58),(R u71 Z2003 71),(R u50 Z2771 50)⟩,⟨⟨Z625,Z4028,Z625,Z625⟩,Z1485,(R u43 Z2233 43),Z3158⟩,⟨⟨(R u1 Z804 1),Z4134,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1616,Z2366,Z3380⟩⟩,⟨⟨⟨Z190,Z3762,Z190,Z190⟩,Z1110,Z1881,Z2594⟩,⟨⟨Z469,Z3944,Z469,Z469⟩,(R u27 Z1378 27),Z2048,Z2833⟩,⟨⟨(R u70 Z668 70),Z4049,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1511,Z2268,(R u123 Z3255 123)⟩,⟨⟨Z882,Z4159,Z882,Z882⟩,Z1636,Z2386,Z3472⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3858,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1158,(R u6 Z1920 6),(R u52 Z2656 52)⟩,⟨⟨Z550,Z3976,Z550,Z550⟩,Z1413,Z2118,Z2857⟩,⟨⟨(R u71 Z714 71),Z4085,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1531,(R (R Z2323 u105 105) u125 125),Z3303⟩,⟨Z978,(R u50 Z1707 50),(R Z2433 u107 107),Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3661,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1034,(R Z1797 u107 107),Z2475⟩,⟨⟨(R u1 Z377 1),Z3902,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 Z1226 57),(R u7 Z1971 7),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z590,(R Z4013 u63 63),Z590,Z590⟩,(R Z1453 u61 61),(R (R u43 Z2195 43) u59 59),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z775,Z4110,Z775,Z775⟩,(R Z1582 u91 91),Z2348,Z3335⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3722,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1077 6),(R Z1848 u116 116),(R u57 Z2499 57)⟩,⟨⟨Z443,Z3930,Z443,Z443⟩,(R (R Z1318 u89 89) u122 122),Z2013,Z2787⟩,⟨⟨Z633,Z4032,Z633,Z633⟩,Z1491,Z2237,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u65 Z824 65),Z4141,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1621,Z2371,Z3386⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3801,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1124 7),Z1889,(R u123 Z2638 123)⟩,⟨⟨(R u43 Z481 43),Z3954,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u27 Z1382 27),Z2059,Z2837⟩,⟨⟨(R u70 Z676 70),Z4055,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1516,(R Z2272 u107 107),Z3291⟩,⟨⟨(R u27 Z907 27),Z4163,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1640,(R u43 Z2395 43),Z3505⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3863,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1186,Z1926,(R u52 (R u50 Z2660 50) 52)⟩,⟨⟨Z559,Z3980,Z559,Z559⟩,Z1417,(R Z2138 u58 58),Z2893⟩,⟨⟨(R u71 Z723 71),(R Z4089 u63 63),(R u71 Z723 71),(R u71 Z723 71)⟩,(R u27 Z1535 27),(R (R Z2328 u105 105) u125 125),Z3307⟩,⟨Z988,Z1724,Z2442,Z3578⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3689,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1041,Z1826,Z2480⟩,⟨⟨(R u65 Z399 65),Z3907,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1234 57),(R u71 Z1988 71),(R u50 Z2758 50)⟩,⟨⟨Z609,Z4018,Z609,Z609⟩,(R Z1475 u89 89),(R u43 Z2225 43),(R u123 (R (R Z3050 u91 91) u107 107) 123)⟩,⟨⟨Z784,Z4115,Z784,Z784⟩,Z1587,Z2357,Z3351⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3737,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1093 70),Z1852,(R u57 Z2506 57)⟩,⟨⟨Z453,Z3934,Z453,Z453⟩,(R u27 Z1325 27),Z2025,(R Z2800 u114 114)⟩,⟨⟨(R u6 Z647 6),Z4037,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1496,Z2260,Z3204⟩,⟨⟨Z847,Z4145,Z847,Z847⟩,Z1626,Z2377,Z3420⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3830,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1144 71),(R Z1900 u69 69),(R u52 (R u50 Z2648 50) 52)⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z3964,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,Z1386,(R u57 Z2072 57),Z2841⟩,⟨⟨Z686,Z4060,Z686,Z686⟩,Z1520,Z2277,Z3295⟩,⟨⟨Z925,(R Z4167 u63 63),Z925,Z925⟩,(R u1 Z1659 1),Z2412,Z3546⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3873,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1196,(R u70 Z1941 70),(R u52 Z2665 52)⟩,⟨⟨Z566,Z3992,Z566,Z566⟩,Z1421,Z2156,Z2900⟩,⟨⟨(R u71 Z730 71),Z4094,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u27 Z1540 27),Z2332,Z3311⟩,⟨(R Z1000 u116 116),(R Z1745 u114 114),(R Z2458 u64 64),Z3596⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3707,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1051 u69 69),Z1832,Z2484⟩,⟨⟨Z424,Z3914,Z424,Z424⟩,Z1275,(R u71 Z1997 71),Z2762⟩,⟨⟨Z616,Z4023,Z616,Z616⟩,(R (R Z1479 u89 89) u125 125),(R u43 Z2229 43),(R u123 Z3085 123)⟩,⟨⟨Z790,Z4120,Z790,Z790⟩,(R Z1610 u64 64),Z2361,Z3373⟩⟩,⟨⟨⟨Z164,Z3756,Z164,Z164⟩,(R u70 Z1100 70),Z1869,(R u52 (R u50 Z2553 50) 52)⟩,⟨⟨Z460,Z3940,Z460,Z460⟩,(R (R u27 Z1347 27) u59 59),Z2040,(R Z2805 u114 114)⟩,⟨⟨(R u6 Z653 6),Z4044,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1502,Z2264,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z866,Z4155,Z866,Z866⟩,Z1630,Z2381,Z3439⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3839,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1152 71),Z1905,(R u52 Z2652 52)⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3971,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,Z1391,(R u57 (R u43 Z2080 43) 57),Z2847⟩,⟨⟨(R u7 Z697 7),Z4078,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1526,(R Z2302 u61 61),Z3299⟩,⟨(R Z948 u91 91),(R u65 Z1679 65),Z2424,Z3564⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3877,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1204,(R u70 Z1949 70),(R Z2722 u61 61)⟩,⟨⟨Z572,Z4000,Z572,Z572⟩,(R Z1425 u91 91),(R (R Z2166 u105 105) u122 122),(R Z2907 u116 116)⟩,⟨⟨Z749,Z4099,Z749,Z749⟩,Z1562,Z2336,Z3318⟩,⟨Z1004,(R u43 Z1760 43),Z2462,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3627,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1027 u5 5),Z1778,Z2470⟩,⟨⟨(R u1 Z370 1),Z3897,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 (R u27 Z1220 27) 57),(R u7 Z1962 7),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z578,Z4008,Z578,Z578⟩,Z1434,(R (R u43 Z2191 43) u59 59),(R u57 Z2926 57)⟩,⟨⟨Z769,Z4107,Z769,Z769⟩,Z1575,Z2343,Z3327⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3716,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1067 6),Z1843,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z437,Z3924,Z437,Z437⟩,Z1307,(R u71 Z2004 71),Z2781⟩,⟨⟨(R Z627 u69 69),Z4029,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1487,Z2234,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z806 1),Z4137,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1618,Z2367,Z3382⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3763,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1113 7),Z1883,(R u52 Z2600 52)⟩,⟨⟨Z472,Z3946,Z472,Z472⟩,(R u27 Z1379 27),Z2049,Z2834⟩,⟨⟨(R u70 Z670 70),Z4050,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1512,Z2269,(R u123 Z3256 123)⟩,⟨⟨(R Z894 u114 114),Z4160,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1637,(R u43 Z2387 43),Z3479⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3859,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1163,(R u6 Z1923 6),(R u52 Z2657 52)⟩,⟨⟨Z551,(R Z3977 u63 63),Z551,Z551⟩,Z1414,Z2121,Z2858⟩,⟨⟨(R u71 Z717 71),Z4086,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1532,(R Z2324 u105 105),Z3304⟩,⟨Z979,(R u50 Z1710 50),(R Z2434 u107 107),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3665,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1035,(R Z1798 u107 107),Z2477⟩,⟨⟨(R u1 Z379 1),Z3903,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 (R u27 Z1229 27) 57),(R u7 Z1973 7),Z2753⟩,⟨⟨Z599,(R Z4014 u63 63),Z599,Z599⟩,Z1456,(R (R u43 Z2196 43) u59 59),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z777,Z4111,Z777,Z777⟩,(R Z1583 u91 91),Z2351,Z3337⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3724,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1086 70),(R Z1849 u116 116),(R u57 Z2502 57)⟩,⟨⟨Z446,Z3931,Z446,Z446⟩,(R (R Z1319 u89 89) u122 122),Z2016,Z2788⟩,⟨⟨(R u6 Z638 6),Z4034,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1492,Z2239,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u65 Z830 65),Z4142,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1623,Z2372,Z3388⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3803,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1127 7),Z1890,Z2639⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z3956,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,(R u27 Z1383 27),Z2061,Z2838⟩,⟨⟨(R u70 Z677 70),Z4057,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1517,(R Z2273 u107 107),Z3292⟩,⟨⟨(R u27 Z913 27),(R Z4164 u63 63),(R u27 Z913 27),(R u27 Z913 27)⟩,(R u1 Z1644 1),(R Z2406 u63 63),Z3517⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3864,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1191,(R u70 Z1935 70),(R u52 (R u50 Z2661 50) 52)⟩,⟨⟨Z560,Z3982,Z560,Z560⟩,Z1418,(R Z2140 u58 58),Z2894⟩,⟨⟨(R u71 Z726 71),Z4090,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1536,Z2329,Z3308⟩,⟨Z994,Z1730,Z2444,Z3579⟩⟩⟩,⟨⟨⟨⟨Z35,Z3690,Z35,Z35⟩,Z1043,Z1827,Z2481⟩,⟨⟨(R u65 Z405 65),Z3908,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1235 57),(R u71 Z1991 71),(R u50 Z2759 50)⟩,⟨⟨Z610,Z4019,Z610,Z610⟩,(R (R Z1476 u89 89) u125 125),(R u43 Z2226 43),Z3052⟩,⟨⟨Z786,Z4117,Z786,Z786⟩,Z1590,Z2358,Z3352⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3739,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1095 70),Z1857,(R u52 (R u50 Z2545 50) 52)⟩,⟨⟨Z454,Z3936,Z454,Z454⟩,(R (R u27 Z1344 27) u59 59),Z2028,(R Z2801 u114 114)⟩,⟨⟨(R u6 Z648 6),Z4040,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1497,Z2261,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u50 Z854 50),(R Z4146 u63 63),(R u50 Z854 50),(R u50 Z854 50)⟩,Z1627,Z2378,Z3432⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3833,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1146 71),(R Z1901 u69 69),(R u52 (R u50 Z2649 50) 52)⟩,⟨⟨Z501,Z3967,Z501,Z501⟩,Z1387,(R u57 Z2074 57),Z2844⟩,⟨⟨(R u7 Z688 7),Z4061,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1522,Z2289,Z3296⟩,⟨Z928,Z1661,Z2416,Z3547⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3874,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1198,(R u70 Z1944 70),(R u52 Z2667 52)⟩,⟨⟨Z567,Z3993,Z567,Z567⟩,(R Z1422 u91 91),Z2161,Z2901⟩,⟨⟨(R u71 Z732 71),Z4096,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u27 Z1545 27),Z2333,Z3313⟩,⟨(R Z1001 u116 116),Z1746,(R Z2459 u64 64),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3708,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1053 u69 69),Z1834,Z2485⟩,⟨⟨Z425,Z3916,Z425,Z425⟩,(R Z1291 u58 58),(R u71 Z1999 71),(R u50 Z2764 50)⟩,⟨⟨Z618,Z4024,Z618,Z618⟩,(R (R Z1480 u89 89) u125 125),(R u43 Z2230 43),(R u123 Z3088 123)⟩,⟨⟨Z791,Z4121,Z791,Z791⟩,(R Z1612 u64 64),Z2362,Z3375⟩⟩,⟨⟨⟨Z187,Z3758,Z187,Z187⟩,(R u70 Z1102 70),(R Z1874 u5 5),(R u52 (R u50 Z2554 50) 52)⟩,⟨⟨Z463,Z3941,Z463,Z463⟩,Z1375,Z2042,Z2806⟩,⟨⟨(R u70 Z661 70),Z4045,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1508,Z2265,(R Z3210 u122 122)⟩,⟨⟨Z872,Z4156,Z872,Z872⟩,Z1633,Z2382,Z3441⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3840,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1153 71),(R u6 Z1909 6),(R u52 Z2653 52)⟩,⟨⟨Z527,Z3972,Z527,Z527⟩,Z1393,(R u57 Z2081 57),Z2853⟩,⟨⟨(R u7 Z701 7),Z4079,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1528,Z2304,Z3300⟩,⟨(R Z949 u91 91),(R (R Z1687 u105 105) u113 113),(R Z2429 u107 107),Z3566⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3878,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1207,(R u70 Z1950 70),(R Z2725 u61 61)⟩,⟨⟨Z574,Z4003,Z574,Z574⟩,(R Z1426 u91 91),(R (R Z2167 u105 105) u122 122),(R Z2908 u116 116)⟩,⟨⟨Z751,Z4100,Z751,Z751⟩,Z1563,Z2337,Z3319⟩,⟨Z1013,(R u43 Z1763 43),Z2464,Z3615⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
