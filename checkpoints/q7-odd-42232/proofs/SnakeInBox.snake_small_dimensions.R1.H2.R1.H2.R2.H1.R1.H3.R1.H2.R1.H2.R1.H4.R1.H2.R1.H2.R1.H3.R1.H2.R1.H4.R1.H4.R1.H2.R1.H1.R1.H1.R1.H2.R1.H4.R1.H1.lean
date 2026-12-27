import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s1835078 : Store4 := (node (node (node (node (node (lf 17314627602) (lf 3211535) (lf 17314627602) (lf 17314627602)) (node (lf 12617973924) (lf 109963645616186) (lf 12617973924) (lf 12617973924)) (lf 13826064583) (lf 1080992019110232232)) (node (node (lf 10604445847) (lf 3473761) (lf 10604445847) (lf 10604445847)) (node (lf 1581241) (lf 1966192) (lf 1581241) (lf 1581241)) (lf 7583965261) (lf 62129856929895)) (node (node (lf 12819095707) (lf 3449251) (lf 12819095707) (lf 12819095707)) (lf 12953559197) (lf 1810589) (lf 17181769912)) (node (node (lf 12282355879) (lf 100066832859176) (lf 12282355879) (lf 12282355879)) (lf 9371810785588751483038) (lf 1908841) (lf 140754603065534))) (node (node (node (lf 147339658756124) (lf 3522871) (lf 147339658756124) (lf 147339658756124)) (node (lf 1396149973103861798) (lf 139650460008506) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 8560262142083443753096) (lf 130857723322538)) (node (node (lf 7969822190145161560200) (lf 3408231) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12416524441) (lf 131957099724906) (lf 12416524441) (lf 12416524441)) (lf 1777813) (lf 140203773485287)) (node (node (lf 88521290514584) (lf 3383707) (lf 88521290514584) (lf 88521290514584)) (lf 35738356244535) (lf 14966964382) (lf 17248788669)) (node (node (lf 15772115115) (lf 126455112319016) (lf 15772115115) (lf 15772115115)) (lf 11806208975238779568160) (lf 62129454243881) (lf 17249067249))) (node (node (node (lf 148439304618014) (lf 3473729) (lf 148439304618014) (lf 148439304618014)) (node (lf 1515577) (lf 128655746220096) (lf 1515577) (lf 1515577)) (lf 15906480331) (lf 7584194667)) (node (node (lf 10604478619) (lf 3359083) (lf 10604478619) (lf 10604478619)) (lf 104466222637226) (lf 5973286937) (lf 13577312605488510992464)) (node (node (lf 1400999) (lf 3506559) (lf 1400999) (lf 1400999)) (lf 69823216705591) (lf 1603340847951675428) (lf 15839494332)) (node (node (lf 15906349229) (lf 105565330604086) (lf 15906349229) (lf 15906349229)) (lf 141300197728417) (lf 7047028777) (lf 17248952513))) (node (node (node (lf 13825851550) (lf 3342667) (lf 13825851550) (lf 13825851550)) (node (lf 35737953443865) (lf 126457259802696) (lf 35737953443865) (lf 35737953443865)) (lf 5302214727) (lf 16175177933)) (node (node (lf 14832607389) (lf 3457393) (lf 14832607389) (lf 14832607389)) (lf 35738222026781) (lf 6376104011) (lf 17248887001)) (node (node (lf 56628540153895) (lf 105563317338136) (lf 56628540153895) (lf 56628540153895)) (lf 140200686117023) (lf 130857454854342) (lf 210015244501054)) (node (node (lf 16040583343) (lf 128655075131446) (lf 16040583343) (lf 16040583343)) (lf 5033746499) (lf 15638257833) (lf 3514795)))) (node (node (node (node (lf 40134926082057) (lf 3424553) (lf 40134926082057) (lf 40134926082057)) (node (lf 12617973908) (lf 1523770) (lf 12617973908) (lf 12617973908)) (lf 15436726471) (lf 1925227)) (node (node (lf 12215107735) (lf 3490145) (lf 12215107735) (lf 12215107735)) (node (lf 1515689) (lf 2080894) (lf 1515689) (lf 1515689)) (lf 7583965257) (lf 69826572574827)) (node (node (lf 12819095703) (lf 3219847) (lf 12819095703) (lf 12819095703)) (lf 1548461) (lf 1040479) (lf 17181638840)) (node (node (lf 15503646887) (lf 105564391079976) (lf 15503646887) (lf 15503646887)) (lf 9371810785588483047582) (lf 7584161895) (lf 140754602934462))) (node (node (node (lf 1417373) (lf 3391803) (lf 1417373) (lf 1417373)) (node (lf 104465954168998) (lf 109964048269376) (lf 104465954168998) (lf 104465954168998)) (lf 7181279307) (lf 129758144315562)) (node (node (lf 3959660571) (lf 3424615) (lf 3959660571) (lf 3959660571)) (lf 1531963) (lf 1810581) (lf 140203773485263)) (node (node (lf 105563922088092) (lf 3408255) (lf 105563922088092) (lf 105563922088092)) (lf 69823350956091) (lf 1585318751787155488) (lf 17181802716)) (node (node (lf 11611234469) (lf 128654135607336) (lf 11611234469) (lf 11611234469)) (lf 11806208975238511067168) (lf 57731273269289) (lf 17249067201))) (node (node (node (lf 1433759) (lf 3522881) (lf 1433759) (lf 1433759)) (node (lf 35737953558569) (lf 131954281152576) (lf 35737953558569) (lf 35737953558569)) (lf 15906513101) (lf 7584194637)) (node (node (lf 14832345243) (lf 3391851) (lf 14832345243) (lf 14832345243)) (lf 103366643761306) (lf 1777865) (lf 13577312605488510992432)) (node (node (lf 1351717) (lf 3539327) (lf 1351717) (lf 1351717)) (lf 69823216705583) (lf 1612349146718330950) (lf 2089087)) (node (node (lf 3154468903) (lf 109963377180726) (lf 3154468903) (lf 3154468903)) (lf 9445602264933595545776) (lf 62129453998121) (lf 3195139))) (node (node (node (lf 1253525) (lf 3391835) (lf 1253525) (lf 1253525)) (node (lf 1515703) (lf 131954818023496) (lf 1515703) (lf 1515703)) (lf 14966972615) (lf 16175177901)) (node (node (lf 10805829783) (lf 3482023) (lf 10805829783) (lf 10805829783)) (lf 1548475) (lf 190221820592154) (lf 17248886969)) (node (node (lf 12282306727) (lf 1245208) (lf 12282306727) (lf 12282306727)) (lf 140200551833775) (lf 130857454854310) (lf 1720444884026638398)) (node (node (lf 62126769446959) (lf 131953610063926) (lf 62126769446959) (lf 62126769446959)) (lf 1613893) (lf 16175145161) (lf 3547567)))) (node (node (node (node (lf 11275534473) (lf 3424567) (lf 11275534473) (lf 11275534473)) (node (lf 12349374612) (lf 126456320278586) (lf 12349374612) (lf 12349374612)) (lf 99135754527527676485861384) (lf 1630363545496281162)) (node (node (lf 1253401) (lf 3514795) (lf 1253401) (lf 1253401)) (node (lf 1515673) (lf 128658296356966) (lf 1515673) (lf 1515673)) (lf 131955422773452) (lf 69826572574823)) (node (node (lf 14966841503) (lf 3416479) (lf 14966841503) (lf 14966841503)) (lf 1548445) (lf 8523604047) (lf 15571026104)) (node (node (lf 89464347826477860678565896) (lf 109962437656616) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1581121) (lf 7047274537) (lf 2105599))) (node (node (node (lf 1679517) (lf 3350935) (lf 1679517) (lf 1679517)) (node (lf 104465954168982) (lf 1572928) (lf 104465954168982) (lf 104465954168982)) (lf 12175328513094859710530) (lf 130857655943338)) (node (node (lf 3959676955) (lf 3457383) (lf 3959676955) (lf 3959676955)) (lf 1414164371881812010) (lf 120960776175764) (lf 8855513644349823500462)) (node (node (lf 1368229) (lf 3441023) (lf 1368229) (lf 1368229)) (lf 35738356211759) (lf 1585317652275527712) (lf 17181802684)) (node (node (lf 15906218155) (lf 131952670539816) (lf 15906218155) (lf 15906218155)) (lf 11806208974138999439392) (lf 7584161865) (lf 2105585))) (node (node (node (lf 1695903) (lf 3547567) (lf 1695903) (lf 1695903)) (node (lf 35737953558553) (lf 139650862661696) (lf 35737953558553) (lf 35737953558553)) (lf 15906480325) (lf 15906726093)) (node (node (lf 12684894365) (lf 3457387) (lf 12684894365) (lf 12684894365)) (lf 1548349) (lf 1777817) (lf 13577312605488242360368)) (node (node (lf 1384613) (lf 92369177608216) (lf 1384613) (lf 1384613)) (lf 69823216705567) (lf 1612349146718330918) (lf 210015244632158)) (node (node (lf 12819243183) (lf 1490998) (lf 12819243183) (lf 12819243183)) (lf 9445602264933595545760) (lf 16175145191) (lf 3219847))) (node (node (node (lf 1286293) (lf 3375457) (lf 1286293) (lf 1286293)) (node (lf 12953526455) (lf 1884262) (lf 12953526455) (lf 12953526455)) (lf 16040714439) (lf 1080994218401956012)) (node (node (lf 12819112095) (lf 3506545) (lf 12819112095) (lf 12819112095)) (lf 1581245) (lf 761885) (lf 17248755897)) (node (node (lf 15503532199) (lf 126454038577176) (lf 15503532199) (lf 15503532199)) (lf 140200551833759) (lf 127558852591782) (lf 1720444884026638398)) (node (node (lf 62126769446953) (lf 139650191573046) (lf 62126769446953) (lf 62126769446953)) (lf 13758963909) (lf 16175145129) (lf 3195149)))) (node (node (node (node (lf 13423149193) (lf 3473719) (lf 13423149193) (lf 13423149193)) (node (lf 12617810068) (lf 131953878499386) (lf 12617810068) (lf 12617810068)) (lf 8560262142083443769480) (lf 1630363545496281130)) (node (node (lf 7969822186296669536392) (lf 3424613) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953526425) (lf 131956831289446) (lf 12953526425) (lf 12953526425)) (lf 1810649) (lf 69826438324327)) (node (node (lf 4362346521) (lf 3359103) (lf 4362346521) (lf 4362346521)) (lf 1564735) (lf 8523603999) (lf 17248919741)) (node (node (lf 58827831877675) (lf 1376296) (lf 58827831877675) (lf 58827831877675)) (lf 11806208975238779568176) (lf 62129454243913) (lf 17249067201))) (node (node (node (lf 13691617436) (lf 3440961) (lf 13691617436) (lf 13691617436)) (node (lf 101167352037526) (lf 126456722931776) (lf 101167352037526) (lf 101167352037526)) (lf 13758980293) (lf 1941613)) (node (node (lf 3959644179) (lf 3539303) (lf 3959644179) (lf 3959644179)) (lf 1414164371881811994) (lf 1777753) (lf 9372026984762097385646)) (node (node (lf 1400997) (lf 3473791) (lf 1400997) (lf 1400997)) (lf 69823350956087) (lf 7315431461) (lf 17181671612)) (node (node (lf 15906250925) (lf 102266795671606) (lf 15906250925) (lf 15906250925)) (lf 141300197744801) (lf 7584161833) (lf 2105537))) (node (node (node (lf 1695919) (lf 3424585) (lf 1695919) (lf 1695919)) (node (lf 31339772715033) (lf 1638472) (lf 31339772715033) (lf 31339772715033)) (lf 15906611405) (lf 15906726061)) (node (node (lf 14832378013) (lf 3375473) (lf 14832378013) (lf 14832378013)) (lf 35738222026797) (lf 14564270233) (lf 13577312604388730732592)) (node (node (lf 1368103) (lf 100065759117336) (lf 1368103) (lf 1368103)) (lf 140200686117039) (lf 1612349146650951718) (lf 210015244632126)) (node (node (lf 12819226791) (lf 126456051843126) (lf 12819226791) (lf 12819226791)) (lf 9445602263833815416992) (lf 15638257865) (lf 3449251))) (node (node (node (lf 100615985504407) (lf 3440993) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416639129) (lf 1917034) (lf 12416639129) (lf 12416639129)) (lf 16040845519) (lf 1957999)) (node (node (lf 14966595743) (lf 3539313) (lf 14966595743) (lf 14966595743)) (lf 12953559213) (lf 1810637) (lf 17181769944)) (node (node (lf 127005875314855) (lf 128653061865496) (lf 127005875314855) (lf 127005875314855)) (lf 7084410014100092207262) (lf 130857387475110) (lf 140754603065566)) (node (node (lf 1080961229026328744) (lf 105565599039546) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 13691846853) (lf 15638012073) (lf 3326221)))))
set_option maxRecDepth 65536 in
private def p1835078 : Prog := (q (q (q (q (q (q (q (q (w 0x42155c0550109 0x65400742ad8402 0x6840aa4197832e 0x240fa81fc855f) (w 0x3a0fec20103eb 0x6240c680710222 0x63602c80888223 0x8c2100c23b0459)) (q (w 0x2f40e6422d8492 0xac604d808e8463 0x70a159c2410499 0x72a15ac1ef013a) (w 0x92412342b783ce 0xaee05181c48573 0x3a15ec1ef0385 0x50c0ec40bf817e))) (q (q (w 0xb0605081c0857f 0x232161c13f0395 0x33c044408d8136 0x5fe0bf82ba858b) (w 0x75a0abc1a702ad 0x66c00742b38566 0xb1e04d81c28337 0x56a164c175037d)) (q (w 0x58c0aa405f80be 0x6640cd42cb834a 0x80e12082028337 0x712166c0bd039d) (w 0x48c0a542cf8136 0xb4e05281c285a3 0x70216ac0cf03b1 0x30405f42d7814a)))) (q (q (q (w 0x7340a0819a817f 0x664161419b839e 0x7c60f8819b017e 0x420edc0cb03b5) (w 0x90c0f9401183fa 0x224159820483e7 0x90e0d3815483fb 0x6c20dbc123036d)) (q (w 0x26c04042b38246 0x7ee0fd82128587 0xb42109c0cb057d 0x18c0af42bf808e) (w 0xb4605181c082bf 0x8f20d9c07d0365 0x8aa0fcc1b703f2 0xb66126823d8482))) (q (q (w 0x934102c2410409 0xb7602c815485b7 0x8ac0fb824d03a9 0x7e60fc822283ef) (w 0x8da115c01b0051 0x88a123c2470492 0x32c0eb4223844a 0x92611d8238844b)) (q (w 0x2ec06f42118422 0x82610a820885bf 0x89a10ac241042d 0x6a40ef42178482) (w 0x9060f281de844f 0x2220bec17d05a1 0xb8604980898192 0x3a16fc0bd05bd))))) (q (q (q (q (w 0x672171c141027e 0x9c2006c00d0016 0x5bc0d942e58196 0x60f980008367) (w 0x7ce11c823b0441 0x8d2119c2450465 0x7fc00442358476 0x7fe122820a8013)) (q (w 0x22105c2450435 0x2640764009841a 0x24c07340ed808e 0x5dc0e240e78192) (w 0x9a210dc133041b 0x24c12b416382c6 0x25412a42398132 0x76211cc23904c2))) (q (q (w 0xb54137423b81a2 0x8ec172424584fe 0x344138425583b2 0x95412242578196) (w 0xfe01f8048848b 0x65a12ac1430545 0x3060e581cf0182 0x732053c0a70385)) (q (w 0x50409f8197017e 0x5dc0df40c18182 0x29e09a80a684c3 0xb9609a809f0385) (w 0x4606a80d30021 0x94a069c11d0201 0x65c0e640d583f6 0x64c09081b08203)))) (q (q (q (w 0x4160018104823b 0x9f2090c1a5051d 0x96a0c9c2950192 0x11c07441b1826a) (w 0x4f4015813a81d3 0x4ee06581d88057 0x3a209ec1370419 0x11c07540e98196)) (q (w 0x26c045420d8132 0x30c062800e84fb 0xa5600d80828187 0xec02542e7814a) (w 0x39a174c029004e 0x2a40e140e780fa 0xbb60bc81c485d7 0x38a011c03b0045))) (q (q (w 0x48c0da403b80f2 0x7b416441b580fa 0xbbe0f781c08593 0xc2178c1a903c1) (w 0xdc02440338066 0x2f401b81ce85e7 0xbde08a80fe85eb 0x820c6c18d0539)) (q (w 0x22c04780438086 0xbe600e8030811f 0xbee0cb80c5039d 0x3e08b8039001d) (w 0xe605180a50009 0x61208bc1790575 0x2ec05842fd8322 0x40e081810685ff)))))) (q (q (q (q (q (w 0xb12083c14305a9 0x1640aa822f0412 0x6da049c09302ca 0x9240328105029e) (w 0x87c1108203042a 0x11c03e81230296 0xe0b880030132 0x4b2032c2d903b9)) (q (w 0x79c166409981fe 0x41605d81d081ff 0x6b20a7c1a703ad 0x69c049417180f2) (w 0x6de17d81ca8127 0x1960d280650595 0xa520e8c2d902a9 0x1040194035806a))) (q (q (w 0xc2019c0b30162 0xaca018c0b30082 0x4cc0e58297031e 0xbbc0e18161024e) (w 0x7760f882a103de 0x34e0ad80d302b9 0xa7c0d180a103b9 0x7bc0f880c10542)) (q (w 0x50c0ec824f0492 0x3a406a810682bb 0x49c0de81cf016a 0x1f415041dd8122) (w 0x7ec0c6820d0592 0x41c1268253040a 0x6660cc80c2820f 0x77408341f18396)))) (q (q (q (w 0x28c12d827504ce 0xa3404880a50136 0x154040409182ba 0x3a413380b500ab) (w 0x832083c095020e 0x16c13381dd80fa 0x940838275011e 0x960e181ed0542)) (q (w 0x544083c191053d 0x13c07d810f0316 0x71c042812d00a6 0xb9c00d80c30392) (w 0x7140b0802504b6 0x7ec0e181ed0542 0x7641268253042e 0x57414681d304aa))) (q (q (w 0x7b40f840258122 0x52c09182a10106 0x11c0ec82510446 0x4cc0d88255052e) (w 0x9409781270252 0x57414681d30122 0x14e0f780c0804b 0x24601280cb051a)) (q (w 0x46408580670021 0x55c0158185030e 0x92c11e820b0466 0xa7c0d381d5049a) (w 0x74c12a818f0122 0x22c031829d00ae 0x31c065828d013a 0x4601280d104ea))))) (q (q (q (q (w 0x19e0d381f70485 0x6240cf81d103a9 0x440b28067053e 0x16c0318267053a) (w 0x22c12a805700a2 0x3441468275013a 0x74c01280c70196 0x72c09f80c28023)) (q (w 0x66c0cc8025839a 0xb4c09b818080b7 0x1dc071406785ae 0x156051805480ef) (w 0xa72045c1fb03b9 0x2460eb82a1034a 0x99a04ec01701bd 0xa1a060c275031a))) (q (q (w 0x53a068c285034a 0x1e40ef40df85b2 0xa9c0d382a880f3 0x6940d182a481f7) (w 0x8c01340fb81f6 0x33c13740238052 0x4c0d740cf84fe 0xa3406480c08217)) (q (w 0xa4a060c28304ea 0x32c147410f8242 0x64c1444121850a 0xa04065828a826f) (w 0x4ec08781d4829f 0x54602c82e08277 0x55e14780c904ed 0xa3414f809304e9)))) (q (q (q (w 0x752049c29d04ce 0x95c09b40fb81f6 0x61e11a824e82bb 0x6b20c4c0db03c1) (w 0xbf2009c0150026 0x5404e418b8342 0x9e40a8826a813b 0x9b20c6c2a50522)) (q (w 0xa9c149827b02a2 0x64e116823682a3 0x6c05281350045 0x31c06f82ae8047) (w 0x37e158808d00ae 0x70200ac0150215 0x5a4132410b8136 0x59c13641698536))) (q (q (w 0x3a0b4c16902d6 0x2ac0ae400f80e2 0x2ae07782f480e3 0x492001c1310005) (w 0x1ec07540ef8226 0x7a40be407b819a 0x3ae0c881b2819b 0xa62092c2a704d2)) (q (w 0x5a4153826902e6 0x5460a8828682bb 0x75a0b4c2db0489 0x5620b5c185030e) (w 0x4f20acc11b023e 0x4d4175413d814a 0x5fe099817e82fb 0x9920c2c19305f9))))))) (q (q (q (q (q (q (w 0x39e145827301ce 0x7720c3c0b703e9 0x5e416841938422 0x2f40f781cc8333) (w 0x4d401a80288337 0x4b2014c01d014a 0x6c0e480c301fa 0x3c012403585ce)) (q (w 0x4dc03880ce8187 0x2c4020803a819f 0x2e40c3403b8166 0x16602c81fc8163) (w 0x2e602381310299 0xbcc07b806f00fd 0xfa06bc0d901ae 0x35c07a81e3006e))) (q (q (w 0xdc0f28066806f 0x2840cd80bd01fe 0x2ec02a403783ca 0xc601882fe80ab) (w 0x204041804f003a 0x2ec01840d78176 0x36605d82e68063 0x73c019806d05c5)) (q (w 0x21a07ec0bb039a 0xcc171806b0256 0x1b401840338176 0x2e01981050016) (w 0x40c17c82f70259 0x1dc00b80ef02b6 0x6ec0de803b01c6 0x2cc020809b0072)))) (q (q (q (w 0xc417c80828063 0x2ec17f80b30082 0x4140f681e503de 0x202018c0fd0066) (w 0x3f405d81bd009e 0x65400e80988073 0x24c151403b832e 0x35c0dd82cf01a6)) (q (w 0x7940f7803b00aa 0x42201dc0fd020a 0x15400280d70376 0x3f406c81150226) (w 0x14034819c800b 0xc401c80510076 0xcc08280fd03da 0x28415e40058016))) (q (q (w 0x78408f81e28017 0x37400c4031813a 0xe60f782c08067 0x73201dc1230171) (w 0x91c112400d801a 0x1d403f4041836a 0x52a027c0f501ee 0x15601d80470272)) (q (w 0x784009811f0291 0x6d2009c1e503c6 0x5cc020406982e6 0x36062800c8083) (w 0x83201dc1f90075 0x1ae065821301aa 0x1b60f0804503bd 0x57a02dc1ed00b5))))) (q (q (q (q (w 0x1140a480310236 0x1d617881a9044e 0xbca03bc0a30555 0x1fe07b80f3007a) (w 0x20609a80a905d9 0x20e0e781410201 0x1aa011c0070045 0x974147806b80fa)) (q (w 0x24e153828504d2 0x9c204cc0e70501 0x8e412c8263012e 0x2840f5804e812f) (w 0x75409d80d0809f 0xde02d80368153 0x782009c05b0025 0x4d40e240b383ca))) (q (q (w 0x20c06181b68173 0x2ee09982608107 0x23a061c0430561 0x12a031c09b00c6) (w 0xa4115801f01e2 0x6c1738007004e 0x86c040813505ca 0x4f4011401f8136)) (q (w 0xa417440278102 0x17a014c01b026a 0x604085404b82f2 0xa6052802880bf) (w 0x60201dc07d0075 0x62400c811b02be 0x20612081e500da 0x7940408133058d)))) (q (q (q (w 0x68414f4081833e 0x5e4062c2a1053a 0x1fa040c2a30102 0x13c050807f80de) (w 0xc401f81cf039a 0x794002800d05be 0x3c03f400d802e 0x8c006400f85c6)) (q (w 0x79403682410292 0x2040cf82a30166 0xa3a006c17702f2 0x5e14982910342) (w 0x2cc07280050139 0x1b412081490102 0xfe151819f03ca 0x3fc0cd817d001d))) (q (q (w 0x5c0f280370146 0x3600682a3007e 0x3e15081a3053d 0x7940df400d801a) (w 0xde04f80b8802f 0xa5c12d82bf0519 0x1140ac8148807f 0x67c15182410166)) (q (w 0x36062800f001a 0x122007c03700c5 0x3cc07b803d0156 0xde0f780a1017a) (w 0xa201ec1350569 0x1e011803d000e 0x9c4147810f00b1 0x864086402384c6)))))) (q (q (q (q (q (w 0x4fc05f40098012 0xa60f382b7039a 0x34a019c0db0065 0x5bc150403d80ba) (w 0x58402d82bb04ce 0xa5c0b682a0808b 0x11602d80450266 0x1261368165054d)) (q (w 0x126024816f02c5 0x78a027c0b10559 0x660a4801900f2 0xa8c00280110505) (w 0xacc04c4017802e 0x81c1028249041e 0x25c022828d0112 0x4d409982750542))) (q (q (w 0x63c02d800d0506 0x2d40de80830396 0x49c0028087010a 0x34c02680570252) (w 0xe400b8133007a 0x134042400f801e 0xc09c803a802f 0xa5c022828d04ce)) (q (w 0x940c7825b0542 0x6ec05080a50007 0x3c0ba817902ee 0xa0c00882a28073) (w 0x70c008c00503ca 0xee09a80398072 0x5d40dc81770005 0x3c0bc803b0072)))) (q (q (q (w 0xee09382cc8007 0xdc166806f05c5 0x6e401d8002806f 0x152001c00f0072) (w 0x5c4036400f8246 0x4c0f2805b0032 0x92415982968033 0x11412a80fb049e)) (q (w 0x3400182a1020e 0xda01cc2a300b6 0x8c401bc1ef014e 0x2e099800a8077) (w 0x4cc02d803500cd 0x10c13e403582fe 0x25c060403d81be 0xf602b82a3007a))) (q (q (w 0xa4412f806b04d5 0xa8414182a3007a 0x5fc01a809302aa 0x934102823d000a) (w 0x95401c800b01f6 0x16c0068003008a 0xdc014400b8546 0x7cc15940298016)) (q (w 0xacc0f9800e806f 0x4bc0d8828d052e 0x34022800f8266 0x1404e82c70542) (w 0x6400981e500b6 0x4e01480030016 0x794009818f0049 0x54070400b8016))))) (q (q (q (q (w 0xb400082ac8027 0x46407c8073005e 0x5540a980ad015e 0x934125823d03fe) (w 0x4c401f4001808a 0x47405b80088053 0x60c12a80010056 0x92c10580050506)) (q (w 0x3e408c824f0492 0x934022823d02a6 0xa8c14e81a503ae 0xc005808303ca) (w 0x60058053051a 0x804127825503a9 0x69413e80570596 0x79415180710242))) (q (q (w 0x14c00280830506 0x2c0018001018e 0xe02d82a08003 0x602d80010541) (w 0x1a004c0c304f9 0x1e01a801b00ee 0x2e00981ab0065 0xb9409980630301)) (q (w 0x5aa009c2c70216 0xc400c401b8002 0xae098825a8033 0xa82016c05b0091) (w 0xbe133829700d2 0xfc0c8816d006d 0xc614f82a1052e 0x6600281e50031)))) (q (q (q (w 0xb0a019c0050181 0x31c05a827d009a 0xd603e81dd01da 0x9a01bc1a50081) (w 0x67c025401f803e 0xae411d81db04ea 0x14141803f043a 0x5fc0a1828d0542)) (q (w 0x45c097805b003e 0x9e0cc81e50546 0x11c03d804f01d1 0x1ac1414039812a) (w 0xa3402d82a1000a 0xf400f825a807b 0x22a01ec02704ce 0xbc13a823f0192))) (q (q (w 0x7c05d801304b6 0xa8c0f28075001a 0xa840138267007a 0x16c0028283051a) (w 0xca003c0070027 0xb6c019401f82d2 0x1404b801e804f 0x5c047401f8546)) (q (w 0x26c0c081c50252 0xdc14e401780b6 0xa5c01182670542 0x4c00b8097019e) (w 0x794151805b000e 0x5e00282830106 0xa3412d811d0071 0x141418145028e)))))))) (q (q (q (q (w 0xa6014825a8047 0xa740d281670046 0x92411181fb0542 0x244127825104a6) (w 0x4c13a80cf052e 0xa2011c0050546 0xa605482510446 0x53c0328057011d)) (q (w 0x28c12a80030052 0x79401180050546 0x5c003805b0106 0xe009829d0026) (w 0xa8c06780270121 0x1402d808303ca 0xc0bf80970026 0x79400a4017800e))) (q (q (w 0x444005808d0042 0x18404282c3003a 0x5ec047804d00a2 0x5c04d82c7059e) (w 0x4c00280030266 0xb416e4003800e 0x542005c05b001a 0x8cc104818d0316)) (q (w 0x141418229045e 0xc00580030026 0x16c00082750026 0x6c00c82a28003) (w 0x1414180c90026 0x644001800d04ea 0x98c135805b04da 0x60bf80030002)))) (q (q (q (w 0x22005c2110069 0x93411e815500ae 0x1415181430152 0x26001800d0026) (w 0xb3c0b0817b03ca 0x60008133058e 0x34153800b0249 0xc152828f00b6)) (q (w 0x9740bf801304d2 0x3aa005c0130002 0xa9400682a70326 0x55c0bf826900b6) (w 0x4147825d0016 0xc00980050506 0x4c02d805e8003 0x574004400b8002))) (q (q (w 0x794000801300b6 0x79415180930016 0x16c00980050016 0xa8c0a1801e800b) (w 0x1400c80050026 0xaca002c0030026 0xa7c150800f030a 0x940c7800d052e)) (q (w 0x79416881c302c2 0x1406680010146 0xac01840058006 0x50c000800d052e) (w 0x16c00180050546 0x8803b000e 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1835078 : (runProg 5 (evenMask 217) (s1835078,get4 s1835078 0) p1835078).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  intro h43 h48 h58 h64 h105 h106 h112 h114 h123 h125
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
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
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u107 := (R u121 (R u106 (R u105 Z2093 105) 106) 121)
  have u109 := (R u121 (R u106 (R u105 Z2096 105) 106) 121)
  have u97 := (R u121 (R u106 (R u105 Z2098 105) 106) 121)
  have u73 := (R u121 (R u106 (R u105 Z2100 105) 106) 121)
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u45 := (R (R (R Z4123 u43 43) u107 107) u109 109)
  have u50 := (R (R (R Z4125 u43 43) u107 107) u114 114)
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z792 81)
  have u60 := (R u58 (R u57 (R u50 Z2948 50) 57) 58)
  have u62 := (R u58 (R u57 (R u50 Z2951 50) 57) 58)
  have u26 := (R u58 (R u57 (R u50 Z2955 50) 57) 58)
  have u90 := (R (R (R Z4053 u26 26) u43 43) u107 107)
  have u124 := (R (R (R Z4129 u43 43) u60 60) u107 107)
  have u126 := (R (R (R Z4130 u43 43) u62 62) u107 107)
  have good : Claims4 f s1835078 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17),Z3384,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17)⟩,⟨(R (R u90 (R Z1317 u89 89) 90) u122 122),Z4078,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R (R u90 (R Z1317 u89 89) 90) u122 122)⟩,(R (R (R Z1794 u67 67) u97 97) u107 107),(R Z2696 u114 114)⟩,⟨⟨(R (R (R Z522 u67 67) u73 73) u107 107),Z3761,(R (R (R Z522 u67 67) u73 73) u107 107),(R (R (R Z522 u67 67) u73 73) u107 107)⟩,⟨(R u124 (R u90 Z1414 90) 124),(R (R Z4128 u43 43) u107 107),(R u124 (R u90 Z1414 90) 124),(R u124 (R u90 Z1414 90) 124)⟩,(R u48 Z2025 48),Z2807⟩,⟨⟨(R u71 Z726 71),Z3861,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u126 Z1523 126),(R u126 (R u106 Z2374 106) 126),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,⟨⟨(R u81 Z935 81),Z4033,(R u81 Z935 81),(R u81 Z935 81)⟩,Z1584,Z2647,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3579,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R (R Z1344 u25 25) u59 59),Z4089,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z1851,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z579,Z3786,Z579,Z579⟩,⟨(R u124 Z1421 124),Z4158,(R u124 Z1421 124),(R u124 Z1421 124)⟩,(R u106 (R u105 Z2147 105) 106),Z2843⟩,⟨⟨(R (R Z787 u72 72) u112 112),Z3881,(R (R Z787 u72 72) u112 112),(R (R Z787 u72 72) u112 112)⟩,Z1535,(R (R (R Z2430 u107 107) u109 109) u112 112),(R u126 Z3200 126)⟩,⟨⟨(R u81 Z1048 81),Z4042,(R u81 Z1048 81),(R u81 Z1048 81)⟩,(R Z1610 u64 64),Z2654,(R u124 Z3295 124)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3617,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1375,Z4097,Z1375,Z1375⟩,(R u70 Z1941 70),(R u50 Z2754 50)⟩,⟨⟨(R (R (R Z628 u69 69) u73 73) u109 109),Z3801,(R (R (R Z628 u69 69) u73 73) u109 109),(R (R (R Z628 u69 69) u73 73) u109 109)⟩,(R (R Z1476 u89 89) u125 125),(R u48 Z2241 48),(R Z2880 u64 64)⟩,⟨⟨(R u81 (R u65 Z830 65) 81),Z3885,(R u81 (R u65 Z830 65) 81),(R u81 (R u65 Z830 65) 81)⟩,Z1547,(R u50 (R Z2564 u49 49) 50),(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩,⟨⟨(R u70 Z1103 70),Z4064,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1629,(R u50 Z2663 50),(R u126 Z3305 126)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3670,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1392,Z4107,Z1392,Z1392⟩,(R u7 Z1971 7),(R u126 Z2793 126)⟩,⟨⟨(R u70 Z679 70),Z3829,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1484,(R u45 Z2278 45),(R u124 Z3095 124)⟩,⟨⟨Z907,Z4019,Z907,Z907⟩,Z1570,(R (R Z2641 u113 113) u123 123),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z1156 71),Z4072,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u1 Z1653 1),(R u124 Z2682 124),Z3337⟩⟩⟩,⟨⟨⟨⟨Z161,Z3510,Z161,Z161⟩,⟨(R (R u90 (R Z1318 u89 89) 90) u122 122),(R (R Z4080 u43 43) u107 107),(R (R u90 (R Z1318 u89 89) 90) u122 122),(R (R u90 (R Z1318 u89 89) 90) u122 122)⟩,(R (R (R Z1798 u67 67) u97 97) u107 107),Z2700⟩,⟨⟨(R (R (R Z526 u67 67) u73 73) u107 107),Z3762,(R (R (R Z526 u67 67) u73 73) u107 107),(R (R (R Z526 u67 67) u73 73) u107 107)⟩,⟨(R u124 (R u90 Z1416 90) 124),(R (R Z4131 u43 43) u107 107),(R u124 (R u90 Z1416 90) 124),(R u124 (R u90 Z1416 90) 124)⟩,(R u48 Z2028 48),Z2808⟩,⟨⟨(R u71 Z729 71),Z3868,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u126 (R u90 Z1525 90) 126),(R u48 (R u45 Z2385 45) 48),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,⟨⟨(R u81 Z939 81),Z4035,(R u81 Z939 81),(R u81 Z939 81)⟩,Z1585,(R u50 Z2648 50),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3591,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4090,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u45 Z1860 45),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u45 Z590 45),Z3787,(R u45 Z590 45),(R u45 Z590 45)⟩,Z1428,(R u106 (R u105 Z2150 105) 106),Z2846⟩,⟨⟨(R (R Z789 u72 72) u112 112),Z3882,(R (R Z789 u72 72) u112 112),(R (R Z789 u72 72) u112 112)⟩,Z1538,(R (R u48 Z2460 48) u64 64),(R u126 (R (R Z3205 u122 122) u125 125) 126)⟩,⟨⟨(R u70 Z1089 70),Z4043,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1612 u64 64),Z2657,(R u124 Z3297 124)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3619,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1380,Z4098,Z1380,Z1380⟩,(R u70 Z1947 70),(R u50 Z2765 50)⟩,⟨⟨(R u70 Z668 70),Z3803,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1479 u89 89) u125 125),(R u124 (R u106 Z2263 106) 124),(R Z2881 u64 64)⟩,⟨⟨Z845,Z3886,Z845,Z845⟩,Z1549,(R (R Z2615 u49 49) u59 59),Z3211⟩,⟨⟨(R u7 Z1122 7),Z4065,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1635,Z2666,Z3319⟩⟩,⟨⟨⟨(R u106 (R u90 Z463 90) 106),Z3735,(R u106 (R u90 Z463 90) 106),(R u106 (R u90 Z463 90) 106)⟩,⟨(R u124 (R u90 Z1405 90) 124),Z4109,(R u124 (R u90 Z1405 90) 124),(R u124 (R u90 Z1405 90) 124)⟩,(R u71 Z2002 71),(R u126 Z2794 126)⟩,⟨⟨(R u71 Z717 71),Z3830,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u126 (R u90 Z1514 90) 126),(R (R u45 (R Z2299 u41 41) 45) u61 61),(R u124 Z3096 124)⟩,⟨⟨(R u81 Z926 81),(R (R Z4022 u43 43) u107 107),(R u81 Z926 81),(R u81 Z926 81)⟩,Z1578,(R (R Z2642 u113 113) u123 123),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z1172,Z4073,Z1172,Z1172⟩,Z1693,(R u124 Z2690 124),Z3339⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3575,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R (R u90 (R Z1319 u89 89) 90) u122 122),Z4084,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R (R u90 (R Z1319 u89 89) 90) u122 122)⟩,Z1825,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z527,Z3763,Z527,Z527⟩,⟨(R u124 (R u90 Z1417 90) 124),Z4153,(R u124 (R u90 Z1417 90) 124),(R u124 (R u90 Z1417 90) 124)⟩,(R (R Z2061 u72 72) u112 112),Z2811⟩,⟨⟨(R u71 Z732 71),Z3875,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u126 (R u90 Z1526 90) 126),(R u48 Z2390 48),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨Z977,Z4036,Z977,Z977⟩,Z1587,(R u50 Z2651 50),(R u126 (R u124 Z3291 124) 126)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3613,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R (R Z1371 u89 89) u123 123),(R (R Z4092 u43 43) u107 107),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R Z1875 u5 5),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u45 Z596 45),Z3789,(R u45 Z596 45),(R u45 Z596 45)⟩,(R (R Z1450 u25 25) u61 61),(R (R u106 Z2169 106) u122 122),Z2855⟩,⟨⟨(R u81 (R u65 Z821 65) 81),Z3883,(R u81 (R u65 Z821 65) 81),(R u81 (R u65 Z821 65) 81)⟩,Z1539,(R (R u48 Z2461 48) u64 64),(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨⟨(R u70 Z1093 70),Z4044,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1613 u64 64),(R u50 Z2659 50),(R u126 (R u124 Z3301 124) 126)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3620,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1381,Z4101,Z1381,Z1381⟩,(R u70 Z1950 70),(R u126 Z2787 126)⟩,⟨⟨(R u70 Z673 70),Z3806,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1481,(R u124 (R u106 Z2265 106) 124),(R Z2884 u64 64)⟩,⟨⟨(R u90 (R u81 Z873 81) 90),Z4015,(R u90 (R u81 Z873 81) 90),(R u90 (R u81 Z873 81) 90)⟩,Z1550,(R (R Z2616 u49 49) u59 59),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z1144 71),(R (R Z4067 u43 43) u107 107),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1636,(R u124 Z2678 124),Z3320⟩⟩,⟨⟨⟨(R u106 (R u90 Z466 90) 106),Z3758,(R u106 (R u90 Z466 90) 106),(R u106 (R u90 Z466 90) 106)⟩,⟨(R u124 Z1408 124),(R (R Z4126 u43 43) u107 107),(R u124 Z1408 124),(R u124 Z1408 124)⟩,(R u71 Z2003 71),(R Z2802 u114 114)⟩,⟨⟨(R u71 Z720 71),Z3831,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u126 (R u90 Z1520 90) 126),(R u48 (R u45 Z2333 45) 48),(R u124 Z3097 124)⟩,⟨⟨(R u81 Z928 81),Z4026,(R u81 Z928 81),(R u81 Z928 81)⟩,Z1579,(R (R Z2644 u113 113) u123 123),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z1181,Z4076,Z1181,Z1181⟩,(R u106 Z1730 106),(R u124 Z2691 124),Z3373⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3577,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R (R u90 (R Z1320 u89 89) 90) u122 122),Z4086,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R (R u90 (R Z1320 u89 89) 90) u122 122)⟩,Z1850,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z577,Z3778,Z577,Z577⟩,⟨(R u124 Z1420 124),Z4154,(R u124 Z1420 124),(R u124 Z1420 124)⟩,(R u106 (R u105 Z2144 105) 106),Z2817⟩,⟨⟨(R u48 Z758 48),Z3880,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1534,(R u48 Z2392 48),(R u126 Z3199 126)⟩,⟨⟨Z1013,(R (R Z4038 u43 43) u107 107),Z1013,Z1013⟩,(R Z1609 u64 64),Z2653,(R u126 Z3294 126)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3616,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4096,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u70 Z1938 70),Z2753⟩,⟨⟨(R u45 Z599 45),Z3792,(R u45 Z599 45),(R u45 Z599 45)⟩,(R (R Z1451 u25 25) u61 61),Z2223,Z2857⟩,⟨⟨(R u81 (R u65 Z824 65) 81),Z3884,(R u81 (R u65 Z824 65) 81),(R u81 (R u65 Z824 65) 81)⟩,Z1541,(R u50 Z2560 50),(R u126 (R (R Z3207 u122 122) u125 125) 126)⟩,⟨⟨(R u70 Z1099 70),Z4063,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1623,(R u50 Z2660 50),(R u126 (R u124 Z3303 124) 126)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3654,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1383,(R (R Z4103 u43 43) u107 107),Z1383,Z1383⟩,(R u70 Z1951 70),(R u126 Z2788 126)⟩,⟨⟨(R u70 Z674 70),Z3826,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1483,(R u124 Z2269 124),(R Z2885 u64 64)⟩,⟨⟨Z898,Z4017,Z898,Z898⟩,Z1569,(R (R Z2620 u49 49) u59 59),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z1153 71),Z4071,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1639,(R u124 Z2681 124),Z3333⟩⟩,⟨⟨⟨Z506,Z3760,Z506,Z506⟩,⟨(R u124 Z1411 124),(R (R Z4127 u43 43) u107 107),(R u124 Z1411 124),(R u124 Z1411 124)⟩,(R u71 Z2004 71),Z2806⟩,⟨⟨(R u71 Z721 71),Z3832,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u126 Z1522 126),(R u126 (R u106 Z2372 106) 126),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨Z933,Z4027,Z933,Z933⟩,Z1581,(R (R Z2646 u113 113) u123 123),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R Z1212 u72 72),Z4077,(R Z1212 u72 72),(R Z1212 u72 72)⟩,(R (R (R Z1742 u66 66) u97 97) u114 114),(R u124 Z2693 124),Z3380⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1835078 ok1835078)
