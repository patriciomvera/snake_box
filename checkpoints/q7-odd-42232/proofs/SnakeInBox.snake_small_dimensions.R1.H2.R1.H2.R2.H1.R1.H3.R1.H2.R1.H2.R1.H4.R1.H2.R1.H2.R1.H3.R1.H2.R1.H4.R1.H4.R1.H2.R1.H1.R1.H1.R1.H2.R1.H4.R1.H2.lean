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
private def s2223197 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (lf 58827831877675) (lf 5302181955) (lf 69826572574827)) (node (node (lf 139273) (lf 16912449541) (lf 139273) (lf 139273)) (lf 33538661720085) (lf 7449731143) (lf 1024053)) (node (node (lf 4093911069) (lf 17046683665) (lf 4093911069) (lf 4093911069)) (lf 9150449853405433594024) (lf 1810525) (lf 3178761)) (node (node (lf 99517145063587) (lf 12885721152) (lf 99517145063587) (lf 99517145063587)) (lf 106115691405495) (lf 66527500754985) (lf 3522875))) (node (node (node (lf 73735) (lf 3539321) (lf 73735) (lf 73735)) (lf 4094042157) (lf 119310502125705) (lf 140203907735787)) (node (node (lf 10537345173) (lf 12885426183) (lf 10537345173) (lf 10537345173)) (lf 11437260579666835849238) (lf 62127843418185) (lf 68726792364093)) (node (node (lf 2214846491) (lf 98967321215016) (lf 2214846491) (lf 2214846491)) (lf 104466155389082) (lf 778271) (lf 3178773)) (node (node (lf 88858040197222780681601030) (lf 15435874394) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 7084410014100092207262) (lf 136904835915945) (lf 3375433))) (node (node (node (lf 368657) (lf 1089543) (lf 368657) (lf 368657)) (lf 3288719399) (lf 12175328519692063694914) (lf 9372026984762365821102)) (node (node (lf 1253401) (lf 16912449543) (lf 1253401) (lf 1253401)) (lf 66524816023607) (lf 14832836757) (lf 1720444884026638398)) (node (node (lf 14966579351) (lf 109963242962996) (lf 14966579351) (lf 14966579351)) (lf 103916399665309) (lf 6241853473) (lf 3522847)) (node (node (lf 8486322024707295297670) (lf 139653412798566) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115691421873) (lf 130857723322570) (lf 3359067))) (node (node (node (lf 918828892453732484) (lf 12885426181) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040583343) (lf 14832738507) (lf 141303419363565)) (node (node (lf 1269787) (lf 13422362641) (lf 1269787) (lf 1269787)) (lf 136901614297269) (lf 8120901657) (lf 141304224686273)) (node (node (lf 1335331) (lf 131953610063926) (lf 1335331) (lf 1335331)) (lf 1564735) (lf 131407277777063) (lf 3260715)) (node (lf 128104447402149) (lf 5033730115) (lf 110016824868412175078228012) (lf 3424613)))) (node (node (node (node (lf 1335431) (lf 3441009) (lf 1335431) (lf 1335431)) (lf 10994736874783114616866) (lf 127007486189767) (lf 62129856897103)) (node (node (lf 1187977) (lf 1105937) (lf 1187977) (lf 1187977)) (lf 101716973625493) (lf 16040730831) (lf 1693419987324829752)) (node (node (lf 10805813403) (lf 100065759117336) (lf 10805813403) (lf 10805813403)) (lf 34638710399003) (lf 8389369933) (lf 3244301)) (node (node (lf 810742502000967812) (lf 136352327729216) (lf 810742502000967812) (lf 810742502000967812)) (lf 106115691372719) (lf 62129454227497) (lf 3375425))) (node (node (node (lf 1122439) (lf 3391869) (lf 1122439) (lf 1122439)) (lf 90673421238059478307651620) (lf 7969930299079227113608) (lf 132507192058063)) (node (node (lf 1237015) (lf 737287) (lf 1237015) (lf 1237015)) (lf 104465954168998) (lf 114912858317001) (lf 141304224522429)) (node (node (lf 4228112411) (lf 109962437656616) (lf 4228112411) (lf 4228112411)) (lf 35738222026781) (lf 8523604059) (lf 3408153)) (node (node (lf 127004935774371) (lf 16912449626) (lf 127004935774371) (lf 127004935774371)) (lf 9371810785588483047582) (lf 136904835670185) (lf 3539273))) (node (node (node (lf 630789) (lf 1089553) (lf 630789) (lf 630789)) (lf 4228243495) (lf 15705161931) (lf 62129856946225)) (node (node (lf 84628054252200188107210772) (lf 10200743953) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 35737953542185) (lf 6375923735) (lf 140754603065566)) (node (node (lf 35736342749209) (lf 128654940913716) (lf 35736342749209) (lf 35736342749209)) (lf 106115557138605) (lf 1585318751787155488) (lf 3522851)) (node (node (lf 26940786663433) (lf 139653681234026) (lf 26940786663433) (lf 26940786663433)) (lf 106115691323553) (lf 130857655943338) (lf 3539291))) (node (node (node (lf 9961593105864873607174) (lf 737285) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62126769446959) (lf 15906513101) (lf 141303419347177)) (node (node (lf 50029859659795) (lf 819217) (lf 50029859659795) (lf 50029859659795)) (lf 136901614297241) (lf 16711885001) (lf 3162371)) (node (node (lf 11208532131) (lf 105565599039546) (lf 11208532131) (lf 11208532131)) (lf 69823350956091) (lf 127558852591782) (lf 3309873)) (node (lf 101716168319113) (lf 55530236715075) (lf 132507057873069) (lf 3424615)))) (node (node (node (node (lf 172037) (lf 3539313) (lf 172037) (lf 172037)) (lf 129205167055019) (lf 48933703852103) (lf 69826438324327)) (node (node (lf 1543675923) (lf 11274616839) (lf 1543675923) (lf 1543675923)) (lf 101167217803412) (lf 14966972615) (lf 136904835801273)) (node (node (lf 10805813397) (lf 10201284632) (lf 10805813397) (lf 10805813397)) (lf 1414164371814563866) (lf 16980353181) (lf 3162383)) (node (node (lf 56627600613411) (lf 13422592072) (lf 56627600613411) (lf 56627600613411)) (lf 140200686117023) (lf 66528037642313) (lf 3506497))) (node (node (node (lf 40134926082057) (lf 3383707) (lf 40134926082057) (lf 40134926082057)) (lf 15906218155) (lf 8560262142083443753096) (lf 140203773485287)) (node (node (lf 3691192343) (lf 15435874311) (lf 3691192343) (lf 3691192343)) (lf 104465886920854) (lf 1080978823360118928) (lf 140754468700348)) (node (node (lf 10805829787) (lf 128654135607336) (lf 10805829787) (lf 10805829787)) (lf 68723839311925) (lf 8523604047) (lf 3522841)) (node (node (lf 100617059360931) (lf 16107044964) (lf 100617059360931) (lf 100617059360931)) (lf 35738222010417) (lf 1117024664621220008) (lf 3211601))) (node (node (node (lf 1417361) (lf 11274616837) (lf 1417361) (lf 1417361)) (lf 11879702695) (lf 6241755211) (lf 62129454063665)) (node (node (lf 119307280507029) (lf 12080021521) (lf 119307280507029) (lf 119307280507029)) (lf 66524279119913) (lf 188022394503190) (lf 141304359002361)) (node (node (lf 2214830105) (lf 139650057355316) (lf 2214830105) (lf 2214830105)) (lf 139101174472861) (lf 6778560549) (lf 3227943)) (node (node (lf 89462576903014139050622984) (lf 138555109113976) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 141300197728417) (lf 62129722712141) (lf 3408225))) (node (node (node (lf 1302663) (lf 15435874309) (lf 1302663) (lf 1302663)) (lf 62126769446953) (lf 1695823) (lf 8892402629997261095088)) (node (node (lf 10404368998033204142098) (lf 15704342545) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101716973658265) (lf 136354006106264) (lf 3227907)) (node (node (lf 1351717) (lf 126456320278586) (lf 1351717) (lf 1351717)) (lf 69823350956079) (lf 62129454243941) (lf 3408183)) (node (lf 8560118009301034123428) (lf 13758963909) (lf 139104396091565) (lf 3359083)))) (node (node (node (node (lf 1220741) (lf 3424633) (lf 1220741) (lf 1220741)) (lf 1053944579064430763) (lf 99135754527527676485861384) (lf 69826438291535)) (node (node (lf 29138736029715) (lf 12214255623) (lf 29138736029715) (lf 29138736029715)) (lf 34638307581975) (lf 1712209) (lf 136904768684216)) (node (node (lf 14832345237) (lf 131951596797976) (lf 14832345237) (lf 14832345237)) (lf 104466222637226) (lf 8523604059) (lf 3293455)) (node (node (lf 30239724199971) (lf 136352864600136) (lf 30239724199971) (lf 30239724199971)) (lf 140200551866543) (lf 136905372803303) (lf 3178821))) (node (node (node (lf 6198790635083801870468) (lf 3506559) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12684992677) (lf 58829979639883) (lf 140203773485231)) (node (node (lf 84022336846697872777953286) (lf 16107044871) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 31339772813337) (lf 1777813) (lf 69826438225983)) (node (node (lf 10671579287) (lf 139649252048936) (lf 10671579287) (lf 10671579287)) (lf 106115557187765) (lf 17047478430) (lf 3277083)) (node (node (lf 6715398561535624495238) (lf 128658296356966) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 11806208975238779502624) (lf 1630363545496281162) (lf 3424599))) (node (node (node (lf 1679493) (lf 12214255621) (lf 1679493) (lf 1679493)) (lf 12819226795) (lf 7315529805) (lf 13577312605488510795824)) (node (node (lf 7969714099905612644488) (lf 12482723857) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279021593) (lf 729161) (lf 141304358969537)) (node (node (lf 88521357631641) (lf 12214550582) (lf 88521357631641) (lf 88521357631641)) (lf 9298023808194401697964) (lf 1612349146718330918) (lf 3457321)) (node (lf 89464347826477860678582280) (lf 9445602264933595480224) (lf 59930565189677) (lf 3514795))) (node (node (node (lf 1695903) (lf 16107044869) (lf 1695903) (lf 1695903)) (lf 7084346957107568115856) (lf 7449747535) (lf 1024121)) (node (node (lf 1286173) (lf 16643981329) (lf 1286173) (lf 1286173)) (lf 136902151184553) (lf 1558297154291458074) (lf 3482023)) (node (node (lf 29140078370853) (lf 138550948364346) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705583) (lf 66528037642343) (lf 3522871)) (node (lf 8560118009301034107016) (lf 4899528771) (lf 1135037413930401964) (lf 3506539))))) (node (node (node (node (node (lf 286725) (lf 3342703) (lf 286725) (lf 286725)) (lf 58827831894059) (lf 6912794691) (lf 62129856929871)) (node (node (lf 270353) (lf 16912523388) (lf 270353) (lf 270353)) (lf 11363464596172608667668) (lf 7449862223) (lf 827445)) (node (node (lf 6241394717) (lf 17046839422) (lf 6241394717) (lf 6241394717)) (lf 9150449853405433495704) (lf 6241869901) (lf 3227913)) (node (node (lf 99517413499043) (lf 126456722931776) (lf 99517413499043) (lf 99517413499043)) (lf 106115691405487) (lf 57731273269289) (lf 3178813))) (node (node (node (lf 188423) (lf 3187075) (lf 188423) (lf 188423)) (lf 7315267629) (lf 128106595131529) (lf 132507192090831)) (node (node (lf 12147957909) (lf 12886007872) (lf 12147957909) (lf 12147957909)) (lf 105015777091751) (lf 7583965261) (lf 1711436585126035516)) (node (node (lf 2214846487) (lf 100066832859176) (lf 2214846487) (lf 2214846487)) (lf 1548349) (lf 8523604047) (lf 3227925)) (node (node (lf 88859811084653856798556166) (lf 15704342618) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9371810785588751548590) (lf 128108608430249) (lf 3424585))) (node (node (node (lf 630801) (lf 1106053) (lf 630801) (lf 630801)) (lf 4228259887) (lf 129206509478091) (lf 9372026984762097385646)) (node (node (lf 31338296188951) (lf 16912539772) (lf 31338296188951) (lf 31338296188951)) (lf 31339772715033) (lf 14564237461) (lf 1720444884026638398)) (node (node (lf 14966841503) (lf 12080332852) (lf 14966841503) (lf 14966841503)) (lf 139100906021045) (lf 1585318752055656528) (lf 3178785)) (node (node (lf 1384489) (lf 131957099724906) (lf 1384489) (lf 1384489)) (lf 141300197744829) (lf 130857723322538) (lf 3391835))) (node (node (node (lf 253969) (lf 12885991488) (lf 253969) (lf 253969)) (lf 1450033) (lf 15906480331) (lf 132507192107217)) (node (node (lf 17044376608787) (lf 13422960712) (lf 17044376608787) (lf 17044376608787)) (lf 106115288719513) (lf 8120901705) (lf 141303956250817)) (node (node (lf 2617548835) (lf 136351656640566) (lf 2617548835) (lf 2617548835)) (lf 35738356244535) (lf 131407143297191) (lf 3457325)) (node (lf 101716705222823) (lf 5033746499) (lf 110016824881924623227781164) (lf 3539301)))) (node (node (node (node (lf 10872733828) (lf 3457393) (lf 10872733828) (lf 10872733828)) (lf 102815948431523) (lf 113263121064070) (lf 62129856897071)) (node (node (lf 1319057) (lf 1187975) (lf 1319057) (lf 1319057)) (lf 103915996881045) (lf 13893198023) (lf 141303956185305)) (node (node (lf 10537361557) (lf 102264782405656) (lf 10537361557) (lf 10537361557)) (lf 33539064422427) (lf 8389369885) (lf 3260685)) (node (node (lf 810742502202318980) (lf 138551351017536) (lf 810742502202318980) (lf 810742502202318980)) (lf 106115691372703) (lf 66527500738633) (lf 3408193))) (node (node (node (lf 1237127) (lf 3416479) (lf 1237127) (lf 1237127)) (lf 11879686315) (lf 8560226109437932765320) (lf 132507192058031)) (node (node (lf 1677910035) (lf 1106010) (lf 1677910035) (lf 1677910035)) (lf 104465954168982) (lf 132505178595533) (lf 139104127525053)) (node (node (lf 4228112407) (lf 11275026472) (lf 4228112407) (lf 4228112407)) (lf 68723839311931) (lf 6376087583) (lf 3424537)) (node (node (lf 100617059377319) (lf 17046683738) (lf 100617059377319) (lf 100617059377319)) (lf 1581121) (lf 1117024664621465800) (lf 3195211))) (node (node (node (lf 630829) (lf 1187973) (lf 630829) (lf 630829)) (lf 7449468967) (lf 1679437) (lf 62129856913489)) (node (node (lf 84628054252196339615170568) (lf 10201735192) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 35737953542169) (lf 188022797303878) (lf 140754603065534)) (node (node (lf 2214846489) (lf 131953475846196) (lf 2214846489) (lf 2214846489)) (lf 106115557138589) (lf 1585317652275527712) (lf 3227941)) (node (node (lf 31338833174537) (lf 136355548954736) (lf 31338833174537) (lf 31338833174537)) (lf 141300197744817) (lf 1941613) (lf 3178845))) (node (node (node (lf 1302673) (lf 1089626) (lf 1302673) (lf 1302673)) (lf 35737416605737) (lf 15906480325) (lf 141303419347153)) (node (node (lf 50031738740763) (lf 1187940) (lf 50031738740763) (lf 50031738740763)) (lf 106115288703145) (lf 14564270233) (lf 3187075)) (node (node (lf 11476967587) (lf 109963645616186) (lf 11476967587) (lf 11476967587)) (lf 35738356211759) (lf 1071984270166769830) (lf 3391797)) (node (lf 128105521160357) (lf 55530505183301) (lf 139104127639757) (lf 3457383)))) (node (node (node (node (lf 303109) (lf 3252619) (lf 303109) (lf 303109)) (lf 129205167022243) (lf 99135754527527676485877828) (lf 61030076833839)) (node (node (lf 1812127763) (lf 11275395112) (lf 1812127763) (lf 1812127763)) (lf 103366241058964) (lf 16040714439) (lf 140754200363224)) (node (node (lf 12684894365) (lf 10201366552) (lf 12684894365) (lf 12684894365)) (lf 105016045559979) (lf 138553297830044) (lf 3211535)) (node (node (lf 30239724216359) (lf 126457259802696) (lf 30239724216359) (lf 30239724216359)) (lf 105015911309487) (lf 66528037642281) (lf 3522881))) (node (node (node (lf 79790579942186610048679940) (lf 3408255) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11879686309) (lf 1663051) (lf 131407411994831)) (node (node (lf 2080563219) (lf 15436144742) (lf 2080563219) (lf 2080563219)) (lf 1515577) (lf 1080978823360086160) (lf 139104060407996)) (node (node (lf 10805829783) (lf 131952670539816) (lf 10805829783) (lf 10805829783)) (lf 68723839311917) (lf 8523603999) (lf 3162395)) (node (node (lf 127005338427555) (lf 16643981412) (lf 127005338427555) (lf 127005338427555)) (lf 96716463925156082222497824) (lf 1925227) (lf 3342673))) (node (node (node (lf 1679505) (lf 11275378728) (lf 1679505) (lf 1679505)) (lf 12819243183) (lf 7315497035) (lf 13577312605488510992464)) (node (node (lf 119307280507017) (lf 12080783412) (lf 119307280507017) (lf 119307280507017)) (lf 35737953443865) (lf 1540282755513368598) (lf 141304359002353)) (node (node (lf 4362346525) (lf 102266795671606) (lf 4362346525) (lf 4362346525)) (lf 139100905971885) (lf 13134568226422339960868) (lf 3309863)) (node (node (lf 89464347826477860678582308) (lf 139654620758136) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 7121298999747529801888) (lf 62129722712109) (lf 3440993))) (node (node (node (lf 1433735) (lf 15436128358) (lf 1433735) (lf 1433735)) (lf 91882494582086001678942224) (lf 5436465227) (lf 9445818464107209818288)) (node (node (lf 10604478619) (lf 15704662122) (lf 10604478619) (lf 10604478619)) (lf 136901614280873) (lf 52233044189259) (lf 3326211)) (node (node (lf 24741763391523) (lf 128655343566906) (lf 24741763391523) (lf 24741763391523)) (lf 69823350956063) (lf 66527500755045) (lf 3424567)) (node (lf 8560081976655523119240) (lf 112163609419908) (lf 1135039063399416012) (lf 3391851)))) (node (node (node (node (lf 1351813) (lf 3449251) (lf 1351813) (lf 1351813)) (lf 1417261) (lf 128106595147973) (lf 69826438291503)) (node (node (lf 10182836931262867980292) (lf 12214919222) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1396149973103861798) (lf 5436465225) (lf 1153058409375531192)) (node (node (lf 14832607389) (lf 136349643374616) (lf 14832607389) (lf 14832607389)) (lf 104466222637210) (lf 6376087583) (lf 3326223)) (node (node (lf 56628003266595) (lf 138551887888456) (lf 56628003266595) (lf 56628003266595)) (lf 140200551866527) (lf 132506789404873) (lf 3227973))) (node (node (node (lf 7379382255801213173892) (lf 3539327) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15906218149) (lf 58829979607107) (lf 140203773452495)) (node (node (lf 100615985504407) (lf 16107233392) (lf 100615985504407) (lf 100615985504407)) (lf 66524279136309) (lf 1810629) (lf 210015244632158)) (node (node (lf 12819095707) (lf 100067638165556) (lf 12819095707) (lf 12819095707)) (lf 106115557187757) (lf 6376104025) (lf 3359007)) (node (node (lf 8486285992611741450374) (lf 131956831289446) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 11806208975238511067168) (lf 1630363545496281130) (lf 3473751))) (node (node (node (lf 1417373) (lf 12214902838) (lf 1417373) (lf 1417373)) (lf 16040452267) (lf 6241755205) (lf 13577312605488242360368)) (node (node (lf 7969822186296669536392) (lf 12483436602) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288719541) (lf 991321) (lf 141304358904001)) (node (node (lf 725166411895472272) (lf 12214632502) (lf 725166411895472272) (lf 725166411895472272)) (lf 9298023808194401697948) (lf 1612345848116068390) (lf 3506473)) (node (lf 89464347826477860678565896) (lf 9445602264933327044768) (lf 68727060930661) (lf 3539297))) (node (node (node (lf 1695919) (lf 16107217008) (lf 1695919) (lf 1695919)) (lf 8855234388183685070992) (lf 5302214727) (lf 991333)) (node (node (lf 2214830107) (lf 16644186232) (lf 2214830107) (lf 2214830107)) (lf 136902151184537) (lf 12765570287955624935450) (lf 3514795)) (node (node (lf 55528357437477) (lf 139650460008506) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705567) (lf 62129454243913) (lf 3391803)) (node (lf 1400875) (lf 5302198343) (lf 1135039063399170220) (lf 3539307))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3375473) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 58827831861283) (lf 6912860231) (lf 62129856929839)) (node (node (lf 401425) (lf 17046683653) (lf 401425) (lf 401425)) (lf 103916265447589) (lf 14027448519) (lf 2039929)) (node (node (lf 4093878293) (lf 92369177608216) (lf 4093878293) (lf 4093878293)) (lf 1531963) (lf 8389369947) (lf 3178765)) (node (node (lf 99517413531813) (lf 128655746220096) (lf 99517413531813) (lf 99517413531813)) (lf 106115691405471) (lf 66528037642341) (lf 3277117))) (node (node (node (lf 319495) (lf 3219847) (lf 319495) (lf 319495)) (lf 4094009381) (lf 128107668971721) (lf 132507192090799)) (node (node (lf 12147990677) (lf 13422362631) (lf 12147990677) (lf 12147990677)) (lf 101717107859607) (lf 7583965257) (lf 141304224653533)) (node (node (lf 4228128799) (lf 102265856147496) (lf 4228128799) (lf 4228128799)) (lf 35738222026805) (lf 8523603999) (lf 3162391)) (node (node (lf 88859811120685952352403462) (lf 16107044954) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9371810785588751548574) (lf 136905372803273) (lf 3457353))) (node (node (node (lf 237573) (lf 139269) (lf 237573) (lf 237573)) (lf 7449485359) (lf 13826097355) (lf 9372022478413690945710)) (node (node (lf 48929945329673) (lf 17046683655) (lf 48929945329673) (lf 48929945329673)) (lf 66524279136297) (lf 14832672917) (lf 141304358887647)) (node (node (lf 1318945) (lf 12080414772) (lf 1318945) (lf 1318945)) (lf 139100906021037) (lf 1585318752055656480) (lf 3244321)) (node (node (lf 26940786663461) (lf 136355146301546) (lf 26940786663461) (lf 26940786663461)) (lf 106115691389105) (lf 1071986469458493610) (lf 3440987))) (node (node (node (lf 385041) (lf 13422362629) (lf 385041) (lf 385041)) (lf 35737416622121) (lf 14027432133) (lf 132507192107185)) (node (node (lf 50029859676187) (lf 737297) (lf 50029859676187) (lf 50029859676187)) (lf 136902151184567) (lf 5973286937) (lf 1157564759124345024)) (node (node (lf 2886000675) (lf 138550679928886) (lf 2886000675) (lf 2886000675)) (lf 35738356244527) (lf 130857454854342) (lf 3178801)) (node (lf 128104984289447) (lf 1450199766641705027) (lf 139104396091627) (lf 3359079)))) (node (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (lf 129204227498147) (lf 126457663250566) (lf 69826572574799)) (node (node (lf 1450129) (lf 10200743943) (lf 1450129) (lf 1450129)) (lf 103366442524836) (lf 14966972619) (lf 141303956185273)) (node (node (lf 12684861595) (lf 105563317338136) (lf 12684861595) (lf 12684861595)) (lf 1414164371881812010) (lf 12839492372788972978204) (lf 3293453)) (node (node (lf 1368103) (lf 139650862661696) (lf 1368103) (lf 1368103)) (lf 140200686117047) (lf 66527500738601) (lf 3440961))) (node (node (node (lf 1368199) (lf 3539325) (lf 1368199) (lf 1368199)) (lf 11611234469) (lf 8560262138234951729288) (lf 140203907735759)) (node (node (lf 30238650343447) (lf 819207) (lf 30238650343447) (lf 30238650343447)) (lf 101167352037526) (lf 132505178579145) (lf 140754468831452)) (node (node (lf 6375858207) (lf 11275108392) (lf 6375858207) (lf 6375858207)) (lf 35738221977645) (lf 69825364451407) (lf 3473689)) (node (node (lf 127005338443943) (lf 15435874404) (lf 127005338443943) (lf 127005338443943)) (lf 35738356260913) (lf 1117024664621465768) (lf 3342667))) (node (node (node (lf 9887797121271134814212) (lf 10200743941) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7449600047) (lf 5436448843) (lf 62129856716849)) (node (node (lf 84628054252200188107210760) (lf 11274616849) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 66524816023605) (lf 1540282755513368598) (lf 140754602934462)) (node (node (lf 4362346527) (lf 136351522422836) (lf 4362346527) (lf 4362346527)) (lf 139101174472885) (lf 7315693605) (lf 3162407)) (node (node (lf 57728185999399) (lf 138554572243056) (lf 57728185999399) (lf 57728185999399)) (lf 141300197744801) (lf 62129722712165) (lf 3318163))) (node (node (node (lf 1433745) (lf 819205) (lf 1433745) (lf 1433745)) (lf 62125695672361) (lf 15906611405) (lf 9445818464107210014928)) (node (node (lf 50031738707987) (lf 15435874321) (lf 50031738707987) (lf 50031738707987)) (lf 106115288703129) (lf 16711884953) (lf 3195139)) (node (node (lf 11476983971) (lf 12482986042) (lf 11476983971) (lf 11476983971)) (lf 35738356211743) (lf 130857387475110) (lf 3424565)) (node (lf 128104447385737) (lf 11953832472922519257092) (lf 139104127639725) (lf 3506535)))) (node (node (node (node (lf 565253) (lf 3375481) (lf 565253) (lf 565253)) (lf 837765199746654370) (lf 99135754527523827993837576) (lf 69826438324303)) (node (node (lf 1234000593027235859) (lf 12080021511) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 846777897163456660) (lf 16040845519) (lf 140754200363192)) (node (node (lf 14832378013) (lf 126454038577176) (lf 14832378013) (lf 14832378013)) (lf 105016045559963) (lf 1826911) (lf 3244303)) (node (node (lf 56628003282983) (lf 128656283091016) (lf 56628003282983) (lf 56628003282983)) (lf 105015911309471) (lf 62129453998121) (lf 3547567))) (node (node (node (lf 79791760605864921497911300) (lf 3441023) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12685025453) (lf 58829979623499) (lf 131407411994799)) (node (node (lf 3691175955) (lf 15704342535) (lf 3691175955) (lf 3691175955)) (lf 35737953558581) (lf 1810649) (lf 1153060608667254972)) (node (node (lf 12819112095) (lf 136350717116456) (lf 12819112095) (lf 12819112095)) (lf 68723839311901) (lf 17047478478) (lf 3195163)) (node (node (lf 127005875298467) (lf 16912449636) (lf 127005875298467) (lf 127005875298467)) (lf 11806208975238779568176) (lf 61030211084363) (lf 3359063))) (node (node (node (lf 1286277) (lf 12080021509) (lf 1286277) (lf 1286277)) (lf 16040468655) (lf 5436448837) (lf 13577312605488510992432)) (node (node (lf 101715094446217) (lf 12214255633) (lf 101715094446217) (lf 101715094446217)) (lf 66524816023593) (lf 188022797156374) (lf 141304359002305)) (node (node (lf 4362346521) (lf 105565330604086) (lf 4362346521) (lf 4362346521)) (lf 139100905971869) (lf 1892455) (lf 3375401)) (node (node (lf 89464347790445215167578120) (lf 139654889193596) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 9445602264933595545776) (lf 68726792478821) (lf 3473761))) (node (node (node (lf 1695879) (lf 15704342533) (lf 1695879) (lf 1695879)) (lf 132504104607917) (lf 5436465223) (lf 9445818464106941382832)) (node (node (lf 12483526811) (lf 16107044881) (lf 12483526811) (lf 12483526811)) (lf 136901614280857) (lf 51133398212635) (lf 3350935)) (node (node (lf 29139809902627) (lf 131953878499386) (lf 29139809902627) (lf 29139809902627)) (lf 34638576148511) (lf 57731273498697) (lf 3473719)) (node (lf 8560118005452542083208) (lf 1630279) (lf 1135039063399415980) (lf 3441003)))) (node (node (node (node (lf 1613957) (lf 3473785) (lf 1613957) (lf 1613957)) (lf 3288703019) (lf 119311039013063) (lf 110621361574202983892762670)) (node (node (lf 10182836931263069331460) (lf 12482723847) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 1396149973103861782) (lf 7583965263) (lf 2072701)) (node (node (lf 8117414157133615939732) (lf 138548666662936) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855787295844155546) (lf 778319) (lf 3424531)) (node (node (lf 56628540137507) (lf 139651399532616) (lf 56628540137507) (lf 56628540137507)) (lf 140200551833775) (lf 132506789404841) (lf 3342661))) (node (node (node (lf 7379454313395251101828) (lf 57349) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15906349229) (lf 12175328513094859710530) (lf 140203773452463)) (node (node (lf 86871620378758) (lf 16643981319) (lf 86871620378758) (lf 86871620378758)) (lf 35737953558569) (lf 1810581) (lf 210015244632126)) (node (node (lf 14966579355) (lf 102266661453876) (lf 14966579355) (lf 14966579355)) (lf 139101174472891) (lf 6376103969) (lf 3408159)) (node (node (lf 8486322021408760414342) (lf 136354877866086) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 11806208974138999439392) (lf 1630363545428901930) (lf 3490135))) (node (node (node (lf 1679517) (lf 12482723845) (lf 1679517) (lf 1679517)) (lf 12819226791) (lf 14027432139) (lf 13577312604388730732592)) (node (node (lf 7969822190145161576584) (lf 12885426193) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101717107974313) (lf 729113) (lf 141304224751857)) (node (node (lf 864779649745649808) (lf 126456051843126) (lf 864779649745649808) (lf 864779649745649808)) (lf 9298023808194401632412) (lf 1612349146650951718) (lf 3522857)) (node (lf 101716168335525) (lf 9445602263833815416992) (lf 62129722662989) (lf 3375461))) (node (node (node (lf 927837191354318982) (lf 16643981317) (lf 927837191354318982) (lf 927837191354318982)) (lf 8855301943827497320592) (lf 7449731147) (lf 991285)) (node (node (lf 1946378261) (lf 16912449553) (lf 1946378261) (lf 1946378261)) (lf 136901614182553) (lf 1558296054712582170) (lf 3547567)) (node (node (lf 55528894308389) (lf 109964048269376) (lf 55528894308389) (lf 55528894308389)) (lf 69823216672815) (lf 62129454243881) (lf 3440955)) (node (lf 32438613270563) (lf 56630151028807) (lf 1957999) (lf 3309933))))) (node (node (node (node (node (lf 1335429) (lf 3408241) (lf 1335429) (lf 1335429)) (lf 10994520702001000833058) (lf 98531217785703672605851654) (lf 69826572574823)) (node (node (lf 663569) (lf 17046741118) (lf 663569) (lf 663569)) (lf 103916265447573) (lf 14966989007) (lf 8121032793)) (node (node (lf 6241361941) (lf 98966247473176) (lf 6241361941) (lf 6241361941)) (lf 34638710399019) (lf 6241869853) (lf 3195149)) (node (node (lf 774711505958748292) (lf 131954281152576) (lf 774711505958748292) (lf 774711505958748292)) (lf 140200686117051) (lf 62129454227529) (lf 3350935))) (node (node (node (lf 581639) (lf 3375485) (lf 581639) (lf 581639)) (lf 7315365933) (lf 8560262142083443769540) (lf 140203907735783)) (node (node (lf 810733705035423876) (lf 13422878792) (lf 810733705035423876) (lf 810733705035423876)) (lf 105015642742935) (lf 101553901283135817486237712) (lf 141304224653501)) (node (node (lf 2080595991) (lf 105564391079976) (lf 2080595991) (lf 2080595991)) (lf 35738222026797) (lf 6376087631) (lf 3375385)) (node (node (lf 100616656707747) (lf 16643981402) (lf 100616656707747) (lf 100616656707747)) (lf 9371810785588751483038) (lf 136905372803241) (lf 3490121))) (node (node (node (lf 368645) (lf 1187845) (lf 368645) (lf 368645)) (lf 3154468903) (lf 15705145547) (lf 1974385)) (node (node (lf 84628054144109948558278664) (lf 17046757502) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 66524279136281) (lf 120960776175764) (lf 141304358887615)) (node (node (lf 2214846493) (lf 126455917625396) (lf 2214846493) (lf 2214846493)) (lf 139100906021021) (lf 1585318752055590944) (lf 3277089)) (node (node (lf 22542605918217) (lf 138554169589866) (lf 22542605918217) (lf 22542605918217)) (lf 141300197744825) (lf 129758144315562) (lf 3490139))) (node (node (node (lf 647185) (lf 13422862408) (lf 647185) (lf 647185)) (lf 62125695688745) (lf 14832771277) (lf 141303419363561)) (node (node (lf 50031738724379) (lf 1187930) (lf 50031738724379) (lf 50031738724379)) (lf 136901614297257) (lf 8120901657) (lf 1157564758855909568)) (node (node (lf 1306066984232058915) (lf 139650191573046) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 35738356244511) (lf 130857454854310) (lf 3211569)) (node (lf 128104984289445) (lf 1613893) (lf 132507057873101) (lf 3408231)))) (node (node (node (node (lf 73733) (lf 3506545) (lf 73733) (lf 73733)) (lf 129205167038635) (lf 1646665) (lf 69826572574767)) (node (node (lf 1712273) (lf 10201653272) (lf 1712273) (lf 1712273)) (lf 103366442524820) (lf 16040714443) (lf 141303956054201)) (node (node (lf 14832345243) (lf 109961363914776) (lf 14832345243) (lf 14832345243)) (lf 1414164371881811994) (lf 16980353229) (lf 3326221)) (node (node (lf 30239321546787) (lf 13422510152) (lf 30239321546787) (lf 30239321546787)) (lf 140200686117039) (lf 57731139051561) (lf 3473729))) (node (node (node (lf 1630343) (lf 3359103) (lf 1630343) (lf 1630343)) (lf 12684992683) (lf 8560262142083443769480) (lf 140203907735727)) (node (node (lf 2080579607) (lf 1106020) (lf 2080579607) (lf 2080579607)) (lf 855785096552431766) (lf 941365585509941392) (lf 140754468831420)) (node (node (lf 86441664369572614550798358) (lf 126455112319016) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738221977629) (lf 69825364451359) (lf 3490073)) (node (node (lf 127005875314855) (lf 15704342628) (lf 127005875314855) (lf 127005875314855)) (lf 35738356162593) (lf 1080992019110232232) (lf 3178833))) (node (node (node (lf 1286289) (lf 10201636888) (lf 1286289) (lf 1286289)) (lf 11879702699) (lf 5167996997) (lf 62129722499121)) (node (node (lf 84628054252200188107194376) (lf 11275477032) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 31339638497305) (lf 188022797303830) (lf 140203706269886)) (node (node (lf 35736342732825) (lf 138550545711156) (lf 35736342732825) (lf 35736342732825)) (lf 139101174472877) (lf 59930162274341) (lf 3211559)) (node (node (lf 57727112241161) (lf 139654083887216) (lf 57727112241161) (lf 57727112241161)) (lf 141300197728441) (lf 68727060930667) (lf 3375457))) (node (node (node (lf 1695889) (lf 1089636) (lf 1695889) (lf 1695889)) (lf 62126769446957) (lf 8707854109071898132676) (lf 9445818464107210014896)) (node (node (lf 10404224882845128286226) (lf 15436226662) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136902151184565) (lf 136903761928345) (lf 3219847)) (node (node (lf 93469629776035) (lf 12483067962) (lf 93469629776035) (lf 93469629776035)) (lf 69823350956087) (lf 1908841) (lf 3359031)) (node (lf 6789194545579406164104) (lf 11953940561512599404548) (lf 139104396091597) (lf 3539303)))) (node (node (node (node (lf 1122437) (lf 3408249) (lf 1122437) (lf 1122437)) (lf 1053937981860438178) (lf 99135754527527676485877768) (lf 69826438324271)) (node (node (lf 1220629) (lf 12080701492) (lf 1220629) (lf 1220629)) (lf 1499191) (lf 8781650092566125297862) (lf 140754200232120)) (node (node (lf 12684861589) (lf 128653061865496) (lf 12684861589) (lf 12684861589)) (lf 105015911211163) (lf 778331) (lf 3260687)) (node (node (lf 56628540153895) (lf 131954818023496) (lf 56628540153895) (lf 56628540153895)) (lf 140200551866551) (lf 66527500509225) (lf 3424579))) (node (node (node (lf 110512261243017) (lf 3473791) (lf 110512261243017) (lf 110512261243017)) (lf 15906250925) (lf 50033081278531) (lf 140203773485263)) (node (node (lf 3691241495) (lf 15704580202) (lf 3691241495) (lf 3691241495)) (lf 31339772813353) (lf 1777861) (lf 2089087)) (node (node (lf 14966595743) (lf 138549740404776) (lf 14966595743) (lf 14966595743)) (lf 95509714816837451367415836) (lf 14966964382) (lf 3244315)) (node (node (lf 127005875364007) (lf 17046683748) (lf 127005875364007) (lf 127005875364007)) (lf 11806208975238779568160) (lf 59930564976683) (lf 3408215))) (node (node (node (lf 1417349) (lf 12080685108) (lf 1417349) (lf 1417349)) (lf 11745452199) (lf 6241787981) (lf 111225344864161882050265136)) (node (node (lf 6789122479188201341064) (lf 12215001142) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524816023577) (lf 1777753) (lf 141304358969585)) (node (node (lf 87045020344130017658339344) (lf 109963377180726) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 7084401006900703232156) (lf 1612349146718330950) (lf 3424553)) (node (lf 89464347826474012186542088) (lf 9445602264933595545760) (lf 59930565189709) (lf 3490145))) (node (node (node (lf 1433759) (lf 15704563818) (lf 1433759) (lf 1433759)) (lf 132504104607913) (lf 6376005711) (lf 9445818463007429755056)) (node (node (lf 12483543195) (lf 16107315312) (lf 12483543195) (lf 12483543195)) (lf 106115288604825) (lf 1558297154291458122) (lf 3449251)) (node (node (lf 55528088969251) (lf 136351925076026) (lf 55528088969251) (lf 55528088969251)) (lf 69823216705591) (lf 57731273498665) (lf 3506487)) (node (lf 8560118009301034123400) (lf 43435608825923) (lf 1080994218401956012) (lf 3457387)))) (node (node (node (node (lf 1105927) (lf 3506553) (lf 1105927) (lf 1105927)) (lf 4094009387) (lf 128107668906183) (lf 132507192090855)) (node (node (lf 99516339658901) (lf 12483354682) (lf 99516339658901) (lf 99516339658901)) (lf 1396146674501730326) (lf 5436448841) (lf 8389500989)) (node (node (lf 1302559) (lf 139648178307096) (lf 1302559) (lf 1302559)) (lf 103366643761306) (lf 1040479) (lf 3490067)) (node (node (lf 56628540203047) (lf 819290) (lf 56628540203047) (lf 56628540203047)) (lf 140200551833759) (lf 136904835915977) (lf 3342663))) (node (node (node (lf 237585) (lf 1105925) (lf 237585) (lf 237585)) (lf 3288719403) (lf 12175328519692063703115) (lf 8855513644349823500462)) (node (node (lf 100066162565254) (lf 16644104312) (lf 100066162565254) (lf 100066162565254)) (lf 35737953558553) (lf 1613973) (lf 210015244501054)) (node (node (lf 12819095703) (lf 105565196386356) (lf 12819095703) (lf 12819095703)) (lf 103916399665325) (lf 6241853521) (lf 3440927)) (node (node (lf 8486322024707362447494) (lf 138553901154406) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115691421881) (lf 131407546245291) (lf 3539287))) (node (node (node (lf 1679533) (lf 12483338298) (lf 1679533) (lf 1679533)) (lf 16040452263) (lf 13758980293) (lf 132507192107241)) (node (node (lf 7969822190145161560200) (lf 12886089792) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101717107974297) (lf 5973286937) (lf 141304224751809)) (node (node (lf 864779649745617040) (lf 128655075131446) (lf 864779649745617040) (lf 864779649745617040)) (lf 9298023808193998979228) (lf 131407277777095) (lf 3162411)) (node (lf 92919941079177) (lf 4765294659) (lf 62129722662957) (lf 3391845))) (node (node (node (lf 1187857) (lf 16644087928) (lf 1187857) (lf 1187857)) (lf 1482805) (lf 6375989319) (lf 1024101)) (node (node (lf 6241361947) (lf 16912621692) (lf 6241361947) (lf 6241361947)) (lf 7084382990303170461848) (lf 1558297154224209946) (lf 3383707)) (node (node (lf 88253503491431971867082756) (lf 12885639232) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823216672799) (lf 66527500755017) (lf 3506491)) (node (lf 58826892337187) (lf 6912811079) (lf 62129856929895) (lf 3342701))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x275e2b985851375 0x275c4d685791361 0x26f42b889ca8af3 0x24fa2bcc5791366) (w 0x248a15dc2bb0582 0x27664aa89d785aa 0x2602166c2cd12a9 0x60414849db8cf6)) (q (w 0x277e051800b13bb 0x1c4a4f0c71300d1 0x1403486ed104a 0x27960ce819f13c7) (w 0xc6a4f3c3770d79 0x17ac03049e98672 0x1f942ab49eb8bda 0x27be418876e93db))) (q (q (w 0x1c124f8c29b102a 0x1402686e91046 0x1ba6374800493e7 0x1c1a4fac5ff0ab1) (w 0x1c4c383c04d0dde 0x8f4231806093ef 0x27aa4fcc5c30b92 0x65c14d49fb868e)) (q (w 0x27fe058829c93fb 0x1faa500c3f5092d 0x28163ba8a03901a 0x281e05b80b513c9) (w 0x282631686d30d91 0x74c3f288310ea9 0x283636b86c89417 0x1fc2507c26100f9)))) (q (q (q (w 0x16842b447f19062 0x17342dd4a118352 0x285610985c89427 0x81a507c493141d) (w 0x11b42e34207847e 0x285e08d851308c2 0x28c17a86a9051d 0x286e41887e49433)) (q (w 0x1d8639c88010ec1 0x1b5450ec34d0d5d 0x288617082ac943f 0x19d2511c34d07b9) (w 0x140427b4a258c4e 0x2154341886c944f 0x149c20284ca9453 0x28ae33d886c8a4f))) (q (q (w 0x28b643283ff0829 0x28be17786e30d29 0x1ee4518c81b1069 0x28d637d87a69467) (w 0x183435e4a37882a 0x28ee17783dc9473 0x105451eca350eb5 0x29061728696947f)) (q (w 0x1b543564a438dbe 0xe541c9807c948b 0x1a52523c847107e 0x292e36f8a4985ca) (w 0x1c543a8c8130ea1 0xc41e8069034a 0x206c4044003908a 0x20ba527c819149b))))) (q (q (q (q (w 0x294e40a8a519062 0x1a6252ac6811101 0x29443d04a5785e6 0x181c20c8a598d7a) (w 0x297636f869694b7 0x18252fc2dd0559 0x9dc0fb434f869e 0xb9c1564a6185f2)) (q (w 0x29962fe856694c7 0x1afa533c2db0555 0xe1c4f44a698a32 0x29b6177869494d7) (w 0x6bc1564a6f8db2 0xb941c682aa94e3 0x20a6415882894e7 0x1b2a53ac50f0d59))) (q (q (w 0x15c44364a778c4e 0x1bfc41786ba94f3 0x1aec306887894f7 0xbe434a4a7d8dc6) (w 0x1be43ac4a7f8b42 0x2a0e17082aa9503 0x21441ff81af10e1 0x75c4284a85882a)) (q (w 0x2a2633f886c950f 0xd0c18d4a8b9102 0x2a3e0e88850951b 0xb6c1eb4a9185ce) (w 0x20bc35f4a93869a 0x7945474a958dfe 0x784119818683cb 0x288414683dd02d2)))) (q (q (q (w 0x1b7c34a800d069a 0x21f45458a2905ca 0x218442c81451456 0x2a3e05480b102aa) (w 0x1cd2515ca2b10f9 0x3c43898a97904a 0xc6c42e4a9980d2 0x2a76191832b1537)) (q (w 0x1ac254fc36f0535 0x295a550c5010646 0x206c3c64aa38b52 0x208c3994aa59032) (w 0x2aa637b8818954f 0x1dbc555c8310f11 0x1bdc3b9829a8edf 0x16943494aad906a))) (q (q (w 0x28c651886bc955f 0x182397c7d90e5d 0x20ac3ef4ab18be2 0x1dae415876a8fbf) (w 0x2a1a559c2ef0d2d 0x4c007856f0b52 0x11e623c86ba950f 0x1a5a55ac18d1441)) (q (w 0x16643494ab785c2 0x2aee28285449573 0x1f255ec6f70fa5 0x1dac3944abf84ba) (w 0x4400780cf0506 0x29443e747298026 0x1b22560c6bb0ed7 0x2adc5144ac38c76)))))) (q (q (q (q (q (w 0x2a0c3408854958b 0x91454c4ac786c2 0x1afc35e85310a52 0x1144228001107a) (w 0xcac1cb885c9533 0x22143688881153a 0x3841db83bb1532 0x2b2628f86be953b)) (q (w 0x2a7443086d9110a 0x2b2e1cb831a953b 0x2adc35884c1051d 0xc94440885505c2) (w 0xc8c565885d0656 0x2a144324acd81c2 0x1a542b78a8703ae 0x3c51082e1031a))) (q (q (w 0x159a542c0150026 0x21442cc8acf835e 0x183c0e8887110f2 0x1c4c034824b0c36) (w 0x17f407887350dde 0x2a6435e85310a52 0x3c000883d0d7e 0x2b4602288450026)) (q (w 0x2b42569c3810555 0x1d6439386ff105e 0x44067872d0df2 0x79434a4ad1801e) (w 0xf541578263031a 0x2b3443082e5071a 0x1ca41918ad1110a 0x1e9454e8a8510aa)))) (q (q (q (w 0x1be4417878d0eb2 0x1cac39686ff0dee 0x4400780cf0e4e 0x2a2419b41e58026) (w 0x132a023c047008a 0x15242538a9d87fe 0x11c1dc82690a3e 0x1e0c3d7871300d2)) (q (w 0x1cd423886eb0dde 0x21740778a470e66 0x1144228001107a 0x1bfc3e787890092) (w 0x20d437b87b9105e 0x181c2b88558808f 0x1b7443688790e67 0x21923c1c32b1102))) (q (q (w 0x169c52b84e9153a 0x1ee435b86e50a3e 0x21c434e88350dee 0x19442ac4a47835e) (w 0x21e428f86070a92 0xee452388810dba 0x1f3c3f480470f06 0x20d437f86f70f12)) (q (w 0x63442a83ab105e 0x2a0c56481af10e2 0xb4c42a88511442 0x2a2a023c1e50596) (w 0x11c3c1c8610dbe 0x181c52c8414808f 0x169c432887907fe 0x1a54438856f0b52))))) (q (q (q (q (w 0x21544288a21035e 0x5400782cb05a6 0x28b44384a478566 0x540078a7f0b52) (w 0x13a45164a598ade 0x154a516c015001e 0x21b443c84190c9e 0x21c42cf859910ca)) (q (w 0x296442881d5145a 0x2adc0c686950ade 0x54009800f1442 0x2a2e3ee87a10eaa) (w 0xb3c4288a590d29 0xacc3d08a8b10aa 0x2b361ff855a94b3 0x16a44388ad190ca))) (q (q (w 0x2b562b7818d035e 0x1bec3ad8a9903a9 0x4c0078a2d0f4e 0x75256bc851031a) (w 0x1afc54c84c9147e 0x49c00a8013001e 0x2b5c438859f10ca 0x1a542b78ad510a2)) (q (w 0x2a45108ab7031a 0x181c2ab4a3f824e 0x219443c83ff1533 0x15bc2d485a710e2) (w 0x214456bc69514fe 0x20bc51f8855059e 0x218452c86ff0fca 0x7941598047148e)))) (q (q (q (w 0x2a3c058885909ba 0x2aea023c0a9024e 0x1bbc39a80f10a2e 0xee413480690e26) (w 0x441e87890f9e 0x2b42000c045108a 0x2b5452b8a7909d2 0xcac00086ff0fca)) (q (w 0x21c403e885d08e2 0x6bc0d5839f072e 0x21445108a83031a 0x21e416582d310aa) (w 0x1b4436b88611102 0x794423883f0db2 0xffc51b87ec8003 0x16a4432804595aa))) (q (q (w 0x6bc34a88710ade 0xb4c42a88511442 0xacc00a800f0596 0x1a5456a88508357) (w 0x1bfc42a87e5059e 0xe3452c8a83055e 0x221400081ab10c2 0x2a40f282b3008e)) (q (w 0x216454784dd024e 0xc2454d40018162 0x38416587290646 0x1b7c52a404786c2) (w 0x1bfc3f28ad483cb 0x1ca41678a5910a2 0x21740f283090d2a 0x21841728ad3055e))))))) (q (q (q (q (q (q (w 0xd845418855008e 0x2c442c80a90002 0x299a000ca8f09ba 0x17bc5584047871a) (w 0x60008a2a8613 0x1aea377c81b0ead 0x1bf43ae47138c32 0x1d761a686b08e6b)) (q (w 0x106241ec2e10d31 0x296a422c865094a 0x5400784a50af6 0x28fe1b08a82946f) (w 0x2142523c2b30d2d 0xc8c0eb828d03c2 0x63434c83b70ade 0x2a0c51082e106c2))) (q (q (w 0x2a4252ac013001e 0x127430382ab0006 0x1aec1b08371075a 0x221428f86bf0a92) (w 0x220436e86d110f2 0x295442a87290662 0x1bfc41788590026 0x1bdc3e9878d0e4e)) (q (w 0x1cb437c87590e56 0xeb60078011019e 0x181c0018a8710c9 0x1aec53e8379094a) (w 0x147c42e86bf0a92 0x221443c869915a6 0x218436c86e305ca 0x1bfc4178859075a)))) (q (q (q (w 0x1cac37b87d30e4e 0x33c39686f90eb2 0x75a001c00f0022 0x78437f88510eaa) (w 0x63435f828d105e 0x299c51083610786 0x22141728013001e 0x215434c856f0db2)) (q (w 0x2204442851f0d02 0x218436f86d905ca 0xe42c800302aa 0xe5c440832b10b9) (w 0xedc56488850da2 0x1bfc41782ab06c2 0x1cac37b878d0e4e 0xeb60078011019e))) (q (q (w 0x22044428ac71591 0xeb443086df0db2 0x33c39386ff105e 0x1e0a1d6c011001e) (w 0xc34783ad02aa 0xcc4394400390b2 0xeb656288588663 0x1e9c35f84c90829)) (q (w 0x1d6c37f86fb105e 0x132600a800f0eaa 0x1404434851709f1 0xcc419188810d62) (w 0x1e9454288550e52 0x1bfc37c87c10eb2 0x3c06787270e5a 0x2192198c1550022))))) (q (q (q (q (w 0x28b4438859f0992 0x75c3ad86fb0f4e 0x22143f28ad710a2 0xd841c6818d0dfe) (w 0x4c5338a211516 0xb9434a856f001e 0xc1d6833110c2 0x2a400084dd015e)) (q (w 0x651480b110b2 0xe3f288310f41 0x1684432804510e1 0x15bc00a800f1546) (w 0x167c3d08844808b 0x5a441781bb0dfe 0x221443c828d1592 0x218436c86e30786))) (q (q (w 0x974022885105a6 0x3c5418a2106c2 0x1a642b7883f002a 0x79443040458566) (w 0x1140f2c8550596 0xcc62748864808b 0x1b4443c8885146e 0xd8454488810dba)) (q (w 0xb4c42881af10e2 0x15242528330875b 0x2b2441786ff0f9e 0x1b8c44288790a3e) (w 0xd841d688610db2 0x1160228a831442 0x792198c4a50a91 0xd845644045808a)))) (q (q (q (w 0x20bc541838d110a 0x6ac4308a590dfe 0x426e80c3008a 0x28a405480b110b2) (w 0x1a437a871a8003 0x30e19c828c808b 0x11e20d5c5ef00c1 0x208c3a141e588ee)) (q (w 0x451543ad8e4a 0x11de1ff85568003 0x6ae1aa83530355 0x1ed223cc27103b5) (w 0x286444044c99062 0x108c43684c70cfe 0x1bd617a86990146 0x36c37a89df0079))) (q (q (w 0x211c41f800d0146 0x442682f50152 0x1bd6000884d09da 0x1ee238dc2f50d2d) (w 0x28cc26547439036 0xffc28f8ac90eb3 0x1bd4276871a8f07 0x1afa37ac001109a)) (q (w 0x211628f87a786de 0x1bd643e86f51451 0x132a4efc6211419 0xab250cc6ff0f6a) (w 0xbd434a4a29831a 0x28b61bb8ac89457 0x10c251bc80d0f49 0x10242b24a55898a)))))) (q (q (q (q (q (w 0x296e1a6828e94b3 0x24a253cc38d0d99 0x24ba53ec5750aee 0x29f653e89930b1e) (w 0x26c44cb858f1265 0x26742c789b6950b 0x16542c3892c950f 0x24a42c489909513)) (q (w 0xd3a542ca851512 0x6bc0fb434f86a2 0x1abc28883089517 0x17bc53a4a8f8d62) (w 0x29d63708a8f069e 0xa960b482a50521 0xd661ad805b06b1 0x3b421d843513e5))) (q (q (w 0x81427c84f701ce 0x1bac374435b8402 0x1bae382804c8dd3 0x23c04686d31449) (w 0x289619283b68e0b 0x234c2d382f303f1 0x22433d868311f6 0xdb41dd4a91811a)) (q (w 0x5c45484a9b829a 0x27b641889ec9523 0x1294558c653100a 0xc2094abb87fe) (w 0x6341ff84a50ab2 0xbcc27481ef11c6 0x1a0c2a888fb11a6 0x135c04680890cf6)))) (q (q (q (w 0x23dc2ff857102e2 0x19c2001c8f31522 0x14431387050bf2 0x17e6047808d00a6) (w 0x1a2382c0b109a1 0x2a460a989f793ee 0x1bb2562c60313ed 0x17f42b246ed904a)) (q (w 0xa6c5188772958f 0x2b5634188d295a3 0x23ec2d081f905e6 0x22400188ef0cf6) (w 0x1caa001c171011a 0x17e447b4a4d949a 0xffc252890311de 0x133c26884190a3e))) (q (q (w 0x1bfc37c87b50f4a 0x55406687270e5a 0x13a4471858f0062 0x1a4415984d70162) (w 0xbbc46f82e111ae 0x1a522fcc2f51196 0x23dc56bc5990dba 0x10641ff84a511de)) (q (w 0x1cb437c87a5082a 0x237c1698155019e 0xa4404b828d069a 0x163c018867f11fe) (w 0x13a427688e31196 0x5c42a885f909ae 0xc467817d11a6 0x15461b1829c8007))))) (q (q (q (q (w 0xfe420a45f98162 0x19ec47d46f987d2 0x1a22001c0030f4b 0xb6c1ee4ad985b2) (w 0x2b76308855895b7 0x194a56fc4a50cb9 0xb841464ae1894a 0x2b9633f88fe95c7)) (q (w 0x155a573c51f0d75 0x2bae1ff8ae98c22 0xedc37ec6fd0f25 0x1b4c3564aed9076) (w 0x2bc61b48a6895df 0x15a2579c1550661 0x6d42b64af5836a 0x2be6179869495ef))) (q (q (w 0x1afa57dc3230d65 0x180435d4afd86c2 0x2241738a8a95ff 0x9c432a4b01811a) (w 0xbbc46788df1607 0x2adc1d04b0585e6 0xefc036806b0686 0x222c05e4b078d2e)) (q (w 0x2c42674b0980d6 0x1ac02780f29617 0x2c3e2648814961b 0x1512588c1550a89) (w 0x1bfe3da86ff0f9e 0x2c4e0588155099e 0xa0a58ac27103b1 0x2af440c4b1782fa)))) (q (q (q (w 0x1ef43ec87769033 0x2b7c37d880e957b 0x19162f286448df7 0x20d458cc81b0fd1) (w 0x1dce40d87729637 0x2ab43d34b1d906a 0x12942a14aad86de 0x2c860cb8558963f)) (q (w 0x15bc2d48b23919e 0x1bdc41a86ba964b 0x166433a46f78fd2 0x23c04686dd164f) (w 0x19d435286709653 0x236a595c08f011a 0x1a0c4754b2d8636 0x5544654b2f91a6))) (q (q (w 0xc0405183029663 0x2cce2fe86ca8603 0x13e237dc6fb0fad 0x138c2a14b3581c2) (w 0x17fc2ab4b37894a 0x1a6417286e49673 0x23fc33f88ea9677 0x2cfe05180de967b)) (q (w 0x20bc5a0c8311009 0x14da5a2c6531687 0x1f3a5a3c06f00d6 0xb941ed4b498992) (w 0x1b64046808b071a 0xbd42768b3e9697 0x1f5a5a6c08b0112 0x20643444b4f8fb2)))))))) (q (q (q (q (q (q (q (w 0x1afc58e829c9033 0x1dac2a24b5186ee 0x20343f5855696a7 0x2d5626587bb0fd7) (w 0x1c540344b5787fe 0x22c1778a228e2b 0x2c245414a23811a 0xdbc55e829c96b3)) (q (w 0x2d6e05882bf1616 0xffc5aec7590d75 0xda435e4b5f8c0e 0xffc252841296c3) (w 0x20344054b6389b2 0x2c3e587868896cb 0x2cb61b083691659 0x234a5b3c60711ed))) (q (q (w 0x167c2054b69969a 0xacc445806f0d32 0x181c37b8a9896d7 0xfd45b588ef0ae2) (w 0xb4c4654b6b91d6 0x13142d480df119e 0x22c0448429085e 0x2cb25b6c2b3011e)) (q (w 0x20e427c8ac901c2 0x1f5c41587d90f86 0x12942a187d78fa2 0x2dac5b688e309b2) (w 0x23dc35484b50a02 0x146436f88df0dba 0x2cf447386d11206 0x1f5e28c87d696d7)))) (q (q (q (w 0x2b245b6cb0d1659 0x2c7e26c8b1e96df 0xeec34680df1661 0x13142d488cf04e2) (w 0x22c0448429085e 0x1a3452a4b31811e 0x137446580dd01b2 0xfd426a84cb0152)) (q (w 0x2cb458f88e31662 0x1f0c3c484f901c2 0x206c41588310f72 0x2dbc41a8833105e) (w 0x22c04485010fae 0x23dc35484b5011e 0x146436f88df0dba 0x2cf447386d11206))) (q (q (w 0x2c6c35f47d796d6 0x2b2252ac5711532 0x2b7c4028831105e 0x168447188cf04e2) (w 0x2cb6349856f0b3e 0x238c46785a9085d 0x194c32a84a504e2 0xfd441b880d1016)) (q (w 0x15c43038a550d7e 0x23c0448b2d11de 0x23ac35785cb16da 0x151252ac8e70a32) (w 0x1f6c0ed8283018a 0x206c3ca87570eda 0x5f41de878d0f26 0x232c467815504e2))))) (q (q (q (q (w 0xacc17482e70ade 0x2adc34b869311a6 0x232c17e88ce818b 0xedc1da815504e2) (w 0x1e2434b87578566 0xdbc3d3882f1062 0x295419180c511ae 0x316473851911d6)) (q (w 0x31446f8a2315a9 0x184447940c591d6 0x19cc59485e511de 0x1e4e047808d0bfa) (w 0x1f5c59e8a23165d 0x238c272854494ab 0x1a4c46585a502aa 0x169c5914b2d85d2))) (q (q (w 0x191433b4b238ade 0x234036806f1656 0x2cb434b4645811e 0x1f3c3228b2311ae) (w 0x20bc40d88310fd2 0x295446f86bb106a 0x23dc3c98ab911de 0x1f5c25a8501018a)) (q (w 0x2cf447385190d6e 0x19161ad85ba818b 0x194c3c9cb650f1d 0xc8c1df88df0eae) (w 0x17dc25285cd0d5e 0x167c31888e311e6 0xd84475805100a6 0x1d5e47b85fd0ade)))) (q (q (q (w 0x139440687d50a95 0x237c465880b02aa 0x129417c82fd0ca6 0x23dc2b788e30b5e) (w 0x2adc59288d6905f 0x29563f4868311a6 0x206c4048b0515a9 0x1a5c475882f14aa)) (q (w 0x23bc47b86930ade 0x1abc5838ad4905f 0x23ac41785cb14ab 0x1a5c34987570bfa) (w 0x29523abc6c90d9a 0x1a4c36487570cbe 0x1f5c06289030d9a 0x23ac25a8b470a02))) (q (q (w 0xd0c1d040c5967a 0x19cc2f288f28eaf 0x23c04685fd0c22 0x20be52986ba8faf) (w 0x222c037840d085d 0x1eea529c08f0112 0x189c3644a559406 0x3143d24b058da6)) (q (w 0x1e543bc40c591d6 0x2c1e3b9829c8ef3 0x2aca3d1c81b0f45 0x1b8c55c4b238dc6) (w 0x2c9636c86969573 0x1caa3f5c7eb106d 0x1d0c265472b9036 0x1f6441c86ba9657)))))) (q (q (q (q (q (w 0x206c3f04b2d8f7a 0x2cbe31886c88fc3 0x294a598c2710cb9 0x1b443644a538b4a) (w 0x1b7c51188d2967b 0x2dae31388f6968f 0x6ae43781ab1289 0x2db64d384e9131d)) (q (w 0x1ab2388c8230e21 0xe64365446788ce 0xb455f4b6f8c5e 0x2dc62d38af8957f) (w 0xaf45b9c3630535 0x1d5e1a6875696eb 0xaaa5bbc469095d 0x194a5bcc38b0176))) (q (q (w 0x12942ff857b0b9e 0x2df636b869296f7 0x2dfe02e805f06ad 0xf3e1e783c30551) (w 0x14742a484750995 0x7ac0f484309703 0x1444287806083d3 0x1214249867083d7)) (q (w 0x55406444858816 0x28c651887e88ce3 0x13425c1c7eb0d79 0x279a5c2c0b109be) (w 0x14cc35f49e7968a 0xedc55587b4968b 0x1ed615f81551616 0xe8e1d280770745)))) (q (q (q (w 0xe9602e805b0bed 0x2552555c1b50561 0xddc1874b8786d2 0x2e2e2c48b029713) (w 0x1fa640d87e90ab1 0x17d25c6c1af0551 0x27e22f9c5f300be 0x17d61908319021a)) (q (w 0x1a625c7c829100d 0x15c43f44b918b52 0x1f923f4c8350c0e 0x2d0632987e59682) (w 0x1ee640d87b9099d 0x56a5c9c5a70d29 0x3325cac1310212 0x84c18c4b978e4e))) (q (q (w 0x2e6e30886ba9733 0x15125ceca331615 0x2d0c32a4b9f8a02 0x2e8e1fa85649743) (w 0x10ba5d2c16d0631 0xcf43574ba787ea 0x1e6e409879a9753 0x105a376c6ed0009)) (q (w 0x2af42694bab946e 0x2eb605882b9053e 0x202e405880d0fa9 0x1c325d7c5290995) (w 0xa6a386c04d0f9a 0xfba5d8c24d0496 0x2ece20b841907be 0x1a25dac231042d))))) (q (q (q (q (w 0x83c18c47118e22 0x179c2f48060976f 0x2eee09e831a9773 0x1fca084c10907ad) (w 0x206c3b647f39056 0x2ef61fa85688edb 0x1fda5dfc03701bd 0x1dac2a447f7901a)) (q (w 0x2f0e15c89fe9783 0x19da5e2c3610d79 0x19d25e3c66f0912 0x1af25e4c495090e) (w 0x17c1af4bcb9686 0x55416583b6979b 0x8ae115827c979f 0x2f460c08185042d))) (q (q (w 0x61a5cac08b1729 0x6c0c441878036 0xfce00e83f28313 0x7020ddc02d0375) (w 0xb40de41c1805a 0x576045815c837b 0x9f20c5c01b0315 0xac05f427d811a)) (q (w 0x6e601681b8817f 0x2f20dfc02d037d 0xbc50740bd8056 0x56e045815a941f) (w 0xea103c21d040d 0xa401c403b8052 0x57e045815e8073 0x9ea13cc08d04f1)))) (q (q (q (w 0x64053427b811a 0x12c604784b0814f 0xf2257c08f095d 0xbc205403d8052) (w 0x1036017840c8817 0x2c02259c08f0965 0x23c5bb4b018b42 0x288e36f8a2296ef)) (q (w 0x30a115c08d0455 0x1b7c5d44bd385de 0xd600780349753 0x272253c087094d) (w 0x3c019409d8022 0xfbe00a83ee8067 0x101a1f6c01507d9 0x940d24407804e))) (q (q (w 0x68601281a0834b 0x2e20d1c0250345 0x4c0bf40b98046 0x26e008809a82ff) (w 0x9ca0abc08302ad 0xb8c5bc4273810a 0x294e2748a5285c7 0x2792242c02f0909)) (q (w 0x8c50349e5804a 0x1bc63788004940f 0x132002c6f30009 0x1c2402646f38e16) (w 0x136387804c8e13 0x1a2385c71700d1 0x1c7c04a40698e32 0x25638e80948e1f))))))) (q (q (q (q (q (q (w 0x4ba38bc73f025d 0x1cec09747198e7a 0x4be3a0812e8e3b 0x8a20b3c74902cd) (w 0x1e5c1f242298ec6 0x8a6406822887cb 0x1f1a38fc7d90f79 0x1f64387473b8fb2)) (q (w 0x1cc63ca87308e1f 0x4ba39ec7950f01 0x1e540b3412f8f2a 0x1cfe41887c082cf) (w 0x1dea38ec8310e39 0x20ac3e147419056 0x25640d80948e93 0x1c921f2c81b07c9))) (q (q (w 0x208c3a647259046 0x1d7e411875e8e9b 0x1c0a3b1c8250f55 0x204c39147039026) (w 0x1d2e409874a8e47 0x1bca378c8130de1 0x200438546f39002 0x1a63e680688e17)) (q (w 0x132002c7870009 0xac005404d8f0e 0x1d603a800a8057 0x2a3bdc83f0015) (w 0xa4005401f803e 0xb6016800a8053 0x2a017c02f0015 0x1cc005407180e2)))) (q (q (q (w 0x1e06444800a80e7 0x2a3c3c88b0015 0x227c00547959156 0x1eae449800a8f2f) (w 0x2a3dec8af0015 0x223c00547c19166 0x1f1e44b800a8f87 0x2a3e6c8a70015)) (q (w 0x231c00547d9916e 0x203645f800a9003 0x2a409c8c30015 0x228c005481b9136) (w 0x2e45d800a9047 0x1f2004c00900f9 0x8401a407d9086 0xce0108032806b))) (q (q (w 0xca01ac0810069 0x5c01d40338102 0xe600b80388077 0x8aa01ec0170079) (w 0x343bd422b849e 0x7e420801e801b 0x1e02014c0170051 0x212c3c3424f9092)) (q (w 0x1f6425807c8ef7 0x1e5a3c0c86b0f29 0x214c3d5478790be 0x1e5e43787bc8f2b) (w 0x1f0a3d5c8730f81 0x215c3e347bd909e 0x1f0e43387cc8f83 0x20023e3c8770fb1))))) (q (q (q (q (w 0x21fc40647cd910e 0x200644188128fb3 0x208a406c85b1035 0x21ec005481390c6) (w 0x206e2b88a988017 0xa6c411c76f0769 0x20961b182bd032e 0x20ae0aa82d30779)) (q (w 0x20c62e082310b91 0x20fe1b182bd0769 0x13a4420c59f0d31 0x212611c81869087) (w 0x244a425c291051e 0x24ba429c95b05d2 0xb42b6485f8ae2 0x137448d4867805e))) (q (q (w 0x15b420f85b090d7 0x14143c0441f8ace 0x2444058895890e7 0x21ee282899e90ef) (w 0x26ba441c4e71225 0x2422444c5cf0bb6 0x2412445c2d3057a 0x223e4458923057e)) (q (w 0x26ca01ec0890079 0x2fa449c5890b26 0x136c43548978282 0x226e1f8842890d7) (w 0x227e48d84e51331 0x227c27184e7121d 0x228e55e829e913f 0x1702453c1410179)))) (q (q (q (w 0x14d2333c6670cd2 0xa4229ac53900f2 0x105a29cc01b0032 0x1afa455c4a50062) (w 0x17544d848af86ee 0x254a444c8891386 0x16e2459c9690f4e 0x2bfc4af48b78bfe)) (q (w 0x26da45dc8af12c2 0x2e1a45fc9c90baa 0x2552461c6bf115e 0x22ca463c36906ee) (w 0x5542a348b39186 0x2de624384b29533 0x246448a8b7b121d 0x1724418821496f7))) (q (q (w 0x5ba5c3c07b091a 0x56a5eac25b04be 0x14144d54bd7826e 0x2f6e09e80f297b3) (w 0x2f764af85d512b5 0x2f7e16382c51209 0x2f7c49182d91211 0x2f8605884d297bf)) (q (w 0x2f8e052834b051d 0x2f96251849d13ed 0x261a2fac2130be9 0x26aa5f3c9270b12) (w 0x27825f4c51f0a2e 0x145c4a14a97952e 0x101c002879e97d7 0x1d1a203c02708f6)))))) (q (q (q (q (q (w 0x2e23cfc1570de6 0x39c0768157075a 0x172c35643ad8246 0x1ac41a889ea97db) (w 0x17641144bef8d5a 0x1cfc3f886448453 0x2fc617d86968c8b 0x1e02412c2711049)) (q (w 0x267a473c8e70012 0xd3c3574bf38a2e 0x2fbc288850f13d6 0x21c041854897eb) (w 0x2fe62cf869297ef 0x2fc25fdc4a5082d 0x3b44f94bf189da 0x2ffe174869697fb))) (q (q (w 0x8041144c0189da 0x8a60bd832704d6 0x27da601c5990d29 0x196a602c37b06f2) (w 0x124c2054c0784ce 0x302e41986ba9813 0x1a6a606c3770539 0xb241da4c0f85f6)) (q (w 0x1bf441d4c1184e2 0x30565a48b1e9827 0x1df43e2835b0619 0x30665a78542982f) (w 0x306e4e184a51329 0x20aa60ec19715b9 0x58c0d24c1f84e2 0xed20b1c1db03b2)))) (q (q (q (w 0x127c2a14c2184e2 0x1bac612c5031847 0x6540c889e2984f 0x16342cb89909853) (w 0x23b445889f69857 0x12943008652985b 0x12942728542985f 0x30ce39e883a9863)) (q (w 0x194a61ac9eb0d5d 0x1062251c5dd0946 0x2c44824c378062 0x30ee1b489809873) (w 0x30f64c28601130d 0x30fe4d88601135d 0x82607887610411 0x30f23b0c6071305))) (q (q (w 0x3106431830913d6 0x916122824b03a5 0x310e040808503b5 0x31164c6836312cd) (w 0x252a10ac16d0429 0x251a623c9490c02 0x1c4a624c94b0c0e 0x132a625c5310eb2)) (q (w 0x24c2674c4d8902 0x5d60ba89f28127 0x4400780010195 0x314630889bc989f) (w 0x308a629c091099d 0x2d3c2a24c238a12 0x315e00487d898ab 0x1f0262cc0090f29))))) (q (q (q (q (w 0xeda62dc8d30012 0x317e1958c5d82aa 0xfec20b4c6186d2 0xde44f0449b8936) (w 0x183c603437b86f6 0x3196019841698c7 0x2292633c17d11d1 0x2fee013802117f6)) (q (w 0xc3c634c7410f15 0x152422b854498d7 0x55c385874698db 0x1d1e2c2892c8e17) (w 0x13fa637c0310829 0x114427f4c718e92 0x39c27c4c7389f2 0x12842e8865298eb))) (q (q (w 0x2c7c081854898ef 0x2f3a081c4d9094a 0x31ee1b48c79864a 0x27da63ac50718e9) (w 0x15246128c7d8296 0x32061b486be98ff 0x320e4c285cd1301 0xda4608c3251821)) (q (w 0x321e39f87ce990b 0x1e82420c4ef1081 0x21c5f24c898992 0xff43f5871297cb) (w 0x41c2a243fd8c32 0xfe4265410782a6 0x1c4e644841287f3 0x1c223f5c6fd0fb5)))) (q (q (q (w 0xda462e4c898e06 0x32360c885589917 0x323e16981550775 0x1972648c50115f5) (w 0x1e6c3844c9384da 0xb4c63043ef87de 0x32562cc86988f37 0x262264bc3251841)) (q (w 0x1afa64cc2d10592 0x325e1b48c971826 0x1af2633cc671885 0x196a1bcc3790c1e) (w 0x194a64dc087010a 0x1d0c5854c9d96ca 0x328658c8476993f 0xd5a64bc2c9192d))) (q (q (w 0x8d413d4ca3847a 0x329e2ed865c994b 0x334654c7310f7d 0x18341fd8b5c9957) (w 0x32b629686ba96bb 0x21c040841911c1 0x6400e84c68833 0x32be004802a803b)) (q (w 0x32c60d782e703e9 0x32ce14e8249053d 0x1c1c23f812d13c1 0xb841544cb5804e) (w 0xfb622783ec996f 0x21aa65cc3970631 0x1c4265dc2e105be 0x32f614e8cb306da))))))))) (q (q (q (q (q (q (q (q (w 0x53e19a814f0779 0xc6c18f82591769 0x32fe34089d4866b 0x247a660c683136d) (w 0x11ac3564cc38162 0xd141a381eb00c2 0xd4c1aa8060998b 0x100c20289e2998f)) (q (w 0x3341d782a09993 0x2a04398877903b2 0xc45c287bb0f7e 0x65c05883ff0b06) (w 0x332e52a855a970b 0x28c1474ccd89a2 0x22ca668c2f5199f 0x4dc0ae4cd38a3e))) (q (q (w 0x335609a86cc826f 0x335e3e0868310dd 0x5723e0c6830f81 0x37c06d8cd98266) (w 0x2ce61ff8b3899b7 0x20fa66ec6811001 0x9c40e94cdf84e2 0x338e17e869699c3)) (q (w 0x15942b4862b0371 0x18bc316807c99cb 0x4dc66a815c80fb 0x335633d886e826f) (w 0x8442e14ce78fb2 0x33a633c88008423 0x1f62675c67b0fb1 0x145c58f4ced8cfa)))) (q (q (q (w 0x2d762988b5c99df 0xed257dc5cb15f5 0xc62080c3bb0202 0x19fc4004cf18672) (w 0x33d6177829099e7 0x6c67bc34d0525 0x6c67a4cf98032 0x335e0038cd70032)) (q (w 0x33a267ac00719da 0x335c3ec800719f2 0x335e67a8857000e 0xa7a674c0b7099d) (w 0xefc1494cf58ef2 0x1bcc3c243bf8522 0xd84070831a8f0b 0x33e628c86bf09f2))) (q (q (w 0x2b61bf80ad0539 0x1a6a1bfc6150e21 0x7267dc6e30b4a 0x7602a80590a26) (w 0x85c2df8b9f0d59 0x2f6c29b832100ee 0x1b343658787092a 0x1f4c14e836106c6)) (q (w 0x1efc3a186d10ef2 0x145c5ad84cf110e 0x1c26e80b10f02 0x216c15a805700aa) (w 0x337466b886302aa 0x1c4394059800e 0x1c02c8cec8f03 0x2d6e2d0869880b3))))) (q (q (q (q (w 0x28925cfc133017d 0x132a512c2b506c6 0x5d2298c53107f6 0x2dc14e417582f2) (w 0xea21b6c2b506da 0xc6c3c34bdb84c2 0x33f6644803299bb 0xedc512832319b9)) (q (w 0x218c42d82b5000e 0x4fc3664a2599ae 0x4dc06c80bf112e 0x6400b801d0da2) (w 0x1644278cd700aa 0x33b209bc00719da 0x213c003813709da 0x4c4512413780b2))) (q (q (w 0x3640a2815d026a 0x6400b829d0152 0x335c43182b500aa 0x5e42d8059109e) (w 0x9c402ac4a50cb5 0x1dcc41a884481b3 0x164276884e8263 0x216a02cc00719da)) (q (w 0x221c66b88630262 0x2114443484f826e 0x216c66b8863026e 0x20ec37e8016912f) (w 0xdbc02c884f112e 0x218c42d8137110e 0x2c43de401799ae 0x1c00d829105ea)))) (q (q (q (w 0xa7400b88570032 0x1660038ce710b6 0xbd41918c5d0f79 0x335443f82910526) (w 0x6c02c87730f1a 0x335c4318019000e 0x14e202cc01710ae 0x4de00b88570566)) (q (w 0xd0c00e405980b2 0x1641b187870526 0x216c00c80070036 0x5c42b8cd710c6) (w 0x1661a18292803b 0x29da427c0190036 0x3174431487f86c2 0x1e34149832319ae))) (q (q (w 0x1a3c43f8b07112f 0x1c17a87bd0162 0x6c00b88570522 0x216c09b801d0032) (w 0xa843b9889690ff 0x4dc17a87bd0162 0xa441798795032e 0x5c42b80190036)) (q (w 0x1c43f87ab10b6 0x85c09e832090ff 0x2dbc366807d0c42 0xd841b187870d96) (w 0x216c02b800710fe 0xa443478cd710c6 0x6400d801710ae 0x1bf462e4057803a)))))) (q (q (q (q (q (w 0xc8c09b87a71076 0xa4417a87bd0526 0x5c42b80190036 0x218c42d836f000e) (w 0x15c443851f19ae 0x2c4411829c80af 0xa4c191813710b6 0x2c13882f50f7a)) (q (w 0xa44179879500ae 0x5c42b80190036 0x1f666b8863000e 0x1e0428a8c550f21) (w 0x55440086cd077a 0xdbc3c38887109e 0x9c403e836106c6 0x1e543de80570016))) (q (q (w 0xbcc17a868f0646 0x1c00d82910526 0x335c431885b0032 0x135c09b801710ae) (w 0x21bc0038ceb003a 0x92412083b4802f 0x1b6c1c686ca8033 0x7612e81ba8037)) (q (w 0x9f202bca5509a1 0x1684658407d84a6 0x92636f8694826f 0x21bc00385390f81) (w 0x1b6e28b84ce8a73 0x133a3c0c6d30d99 0x2a451448238a52 0x5c1708cea909f)))) (q (q (q (w 0x1f04003853910de 0x74a003c00710de 0x4ba00bc26b02f6 0x132a29cc0eb06ce) (w 0x4e405e47c18a2e 0x216e31886ca90af 0x1a6a108c6350421 0x2c406448638b4e)) (q (w 0x5ec0bb89f290df 0x654122855890ff 0x134423f84ce848b 0x221e28f854288ff) (w 0xa3a44bc67b0f2d 0x1b7c4f9c6b10232 0xd5444b87d905de 0x28a60528292944b))) (q (q (w 0x2c1e1aa82f3030e 0x1f0c30384a513cd 0x15bc2d085a90f56 0x61c54681f70f0e) (w 0x2c1c147828d0216 0x1f3451283a904fa 0x172c03880730052 0xd542f2800b0bda)) (q (w 0x2884406877b13d6 0x2896003802b005a 0xa3c14982f3030d 0x1b4428886b0960f) (w 0x1dec4f58355144a 0x219c3d54a25800e 0x1f6262ac5fd0c0e 0x225e51287d9912e))))) (q (q (q (q (w 0x27ce00389f30611 0x1aba512c1870519 0x1dec370834d13e6 0x32c608780f293e7) (w 0x27cc66ac2ef0fb1 0x335e08a815a93e7 0x33761a681150d61 0x1dec02d81eb0eb9)) (q (w 0x28c0ad4ce7800e 0x11b42fb823b052a 0x30d44f980710d5e 0x33541ee877b19ce) (w 0xd343588007069a 0x8dc23685f699ab 0xd343ae86af112e 0x1f6244bccd513e6))) (q (q (w 0x31523ecc8970dbe 0x1a0c3cb4897800e 0x315622f844493e7 0xfca66ac5290d75) (w 0x1c4fd4ce788d6 0x27ae00389ea93f7 0x1824fcc00713f1 0x1c1a74061800e)) (q (w 0x29d60038a74869f 0x2a3a184c0070611 0x1c5dc4a8f800e 0x7ae00381ea9773) (w 0xba433c00710cd 0x1c016402f800e 0x1d60038074805b 0x1c2015c0070055)))) (q (q (q (w 0x1c0394071800e 0x17d600385f480e7 0x2fd25f7c00717dd 0x1c61a4bf5800e) (w 0x32be0038cae986b 0x3312663c007198d 0x9bc4fb4007800e 0x7cc34881ee998b)) (q (w 0x2b820f7c08d0112 0x17f42ac8b191012 0x12e41484ceb8b96 0xe341cb835699db) (w 0x1722027c051009e 0x13c0e0816d088a 0x1b403786cb19da 0x1ac40f085a10d22))) (q (q (w 0x14402985f70bf6 0x13e062868b0b4e 0x13a511ca2315a9 0x169c47b856f19d6) (w 0x168447785a911c6 0x209449e404f831a 0x251c49d894b127e 0x2c448a4ceb9242)) (q (w 0x33fe14d829d032e 0x25220f5c0c503d5 0xffc5aa8d018bfe 0x340e4a0894b0af6) (w 0xab4682c13f0179 0xad414d4d078552 0x232c00487bc9a13 0x342e05280f28f7b))))))) (q (q (q (q (q (q (w 0x159c2b281b5005d 0x5400985529a1b 0x235c004880c802b 0x344636c8a7e9a1f) (w 0x1b5431e838f0d95 0x6b60d685669a27 0x34564f583550d61 0x1ac435683470611)) (q (w 0x11b408d80609a2f 0x346e26f8b569a33 0x347617982f50071 0x200a68fc5a114ad) (w 0x8f40304803808a 0xcfc1a080609a43 0x3482692c28d1a47 0x3486148828d022e))) (q (q (w 0xc32693c2130b8d 0x20fe1b1883f18d2 0x254c4bd8c1d12e5 0x34a62e685b898d3) (w 0x1a52695c3430631 0x34be2d38d2d85ce 0x27a2698c2db051d 0x34c61c08d310216)) (q (w 0x372699c40d085d 0x132429840bf817e 0xdf430786c09a6b 0x22403580be86fb) (w 0x15ec68d408b8116 0x34de3418c5a817f 0x2d4a69cc57b15c1 0x1b745724b5382aa)))) (q (q (q (w 0x34f63688ae49a77 0x7ca69fc7b1094d 0xc8c1da4d41831a 0x19262e586490d66) (w 0xdfa6a1c2230769 0x316a6a2c37106e6 0x1d5c0c683f5175a 0x2c040f7856511ae)) (q (w 0x1b4035806f0b42 0x9c41de41ef89ae 0x35261b789fe9a8f 0x11e26a5c3330769) (w 0x11e62ca803105a6 0x133a241c4831899 0x1e82299c0af0a66 0x2c9a626c3ff1432))) (q (q (w 0x236047808d0c4e 0x133a593c2691989 0x28543bd4cc58256 0x35360378053088a) (w 0x2f826a7c5291539 0x147c26e89ff157a 0xad41fa82fd1196 0x16a462d842f0d32)) (q (w 0x1ac03784e91546 0xdbc047808900da 0x1f3c2a4408991ae 0xdbc0aa8a95011f) (w 0xbf40454d518a3e 0x13646a888cb09da 0x235c04488e3094a 0x34ec5b840898f4a))))) (q (q (q (q (w 0x1b4035806f1a6e 0x2263d2808911ee 0x2e2a045c5190f4d 0x239a5e5c6011796) (w 0x1ac036806f0116 0x1b743eb4d3b91ae 0x2da23ebc60711ee 0x323c4658b698d06)) (q (w 0x23bc59488f704e2 0x1bf433d88fb0fae 0xdbc2fe8d3b1076 0x2b9446b8089119e) (w 0x1ee63dc88349653 0x20d469dc77313fd 0xdbc5b486bd1196 0x235c04488cf057a))) (q (q (w 0x1de454f40899652 0x15dc0cb85590fde 0x177c3754b29857a 0x22604487a49aa3) (w 0x19ec47d8b4d16b1 0xeac18283a715aa 0x224035806d0d6e 0x172c5c588f6969b)) (q (w 0x2d6635886b30dba 0x236c5ac83431a6d 0x1b4035806f169a 0x23ec41b8b65018a) (w 0x61a5a6c6bd0cf6 0x354e1548b5982d2 0x1e925a6cb4d15c9 0x2245a688cf1602)))) (q (q (q (w 0x355605e8a20969b 0x6343418b6911a6 0x1b0441a8b190ab2 0x23bc33d88fb0a3e) (w 0x2d36044806b169a 0xaa415882e90179 0x2c343bd832102da 0x5ba3bdc08900d6)) (q (w 0xd843bd4b0d8316 0x1e945a6836911b6 0x23dc52988e28ef7 0x1dec47785710aea) (w 0x355e1708842969b 0x1bc036806b1a6e 0x233c2c788e31ab3 0x2243bd8b4d1602))) (q (q (w 0x89c1de477b8f4a 0x294c5b34b4d8446 0xba44218a5391de 0x136426e88e31196) (w 0x356e2768c9496cf 0x294a5b4cb690f49 0x1e943bd80891ab2 0x30dc2a78ade94a7)) (q (w 0x1bbc3d18b6503b6 0x12942a487d30faa 0xc4169815504e2 0x102c2b24d598b1e) (w 0x357e03785991abb 0x1e246308d4d11b5 0xffc47988ff1432 0x357c47786110fae)))))) (q (q (q (q (q (w 0x233c1698d5911ee 0x2243bd8b670bfa 0x238c5b488cb0a3e 0x2b92529c7a514a6) (w 0x22458088ef0fae 0x22652987a50ef6 0x131a3bdcb1b0d81 0x2d1c47f43f387e6)) (q (w 0x22446f867f0d06 0x1f5e306865a8113 0x1a4a044c0890f49 0x294e274859f1a7a) (w 0x224481867b11f6 0x23fc2ed8b30968f 0x14543d18b3d1012 0x23dc2528d59082e))) (q (q (w 0x15b42b383f50b32 0x2d2c46f84e5031a 0xc42c780891206 0x19ec47d8b01119e) (w 0xfca47fcb4711c6 0x33c0ed80970006 0x196c404872b0dde 0x18c447b84a504e2)) (q (w 0xc447f85fd0c4e 0x233c0aa858f05a6 0x23ec5a58b0111be 0x22448180530cf6) (w 0x2d1c47184e5018a 0x2c436d88e68007 0x1b4035806f0e86 0x1734329880909ca)))) (q (q (q (w 0x18c447b88f3094a 0x2d1c47185fd0c4e 0x224481800311ae 0x15b4037840a8007) (w 0xe5a38003031a 0x159a30ec8030c39 0xc2b7858716d6 0x240c0c68b4711c6)) (q (w 0x1b5c04640038112 0x161c47d88f7011b 0x200e04489030b16 0x224481808d0f49) (w 0x19ec51188fa811b 0x93465a48f395ca 0x196c08283eb044e 0x105c4158c8f0cba))) (q (q (w 0x1e3c40480cf186e 0x2a04377872f146a 0x9c46ac81d90eb6 0x1fc42382d30062) (w 0x1fe0aa84a509ca 0x159c28a81dd03dd 0x17dc318885b0d92 0x1ac434986950d5a)) (q (w 0x240c02880530da2 0x233c2d080c50112 0x23dc47988df00fe 0x23ec0018803011a) (w 0x238a001cae50cf6 0x224481800314a6 0x1b543ae40038f4a 0x235c15c8c5a80a3))))) (q (q (q (q (w 0x1ac0378b4b069a 0x2c24510405380da 0x234c46788d7009e 0x237c16582d3057e) (w 0xacc34a869700a6 0x16ba029c6d10182 0x2884027807f89d2 0xb8455b86951612)) (q (w 0x22448180030182 0xedc69d878c809f 0x236c02788d706c6 0x14c19186470686) (w 0x31436886ad0d62 0x237c0aa80891206 0x19ec47d8ad500a2 0x2b940448903018a))) (q (q (w 0x14e2d287a4809f 0x2244818b7d0f49 0x13a43d2405380a6 0x17f468d405380a6) (w 0x239c29b8517141a 0x1ac037867b11f6 0x15d4044890300da 0x13c47b805311c6)) (q (w 0x1b2a001c00311de 0x90c139404f870e 0x232a029c3b7077a 0x2efa001c00316d2) (w 0x1ae17884eb0146 0xa4a036c1a70551 0x84c2e1406f8146 0x2363c283368113)))) (q (q (q (w 0x61a062c3430d65 0x136c36d410582d6 0x7be36c8bf083bb 0x1fba19bc6e3181d) (w 0x634532478599ea 0x200e1b78d088f4b 0x211e05182f10521 0x30ba465c32b19bd)) (q (w 0xe5c15448cf8b2a 0x235e28f8afe91a7 0x76e01882d303b5 0x150a46dca4f0d11) (w 0x2a4246fc5190a0a 0x65c68448e3829a 0x213c0eb48ef86de 0x213e39586ef019a))) (q (q (w 0x132a479c33d0d61 0xc47548f7974e 0x23ae004802c8007 0x219a47dc003157d) (w 0x2964433c0030012 0xc004881291ff 0xc00487aa9027 0x85612b82148f57)) (q (w 0x15b21f6c3e107d9 0x184435e49038c62 0x293e2bd8b389447 0x101a529c495170d) (w 0x136424d440787c6 0x29664388c2c8937 0x2fa385c0830e15 0x946144a658bfe)))))))) (q (q (q (q (q (q (q (w 0x2afe0138cc89523 0x21fa56ac2bd1709 0x13743da487f8026 0xc08580608f6b) (w 0x2c0615f8d4895cb 0x2b52584c3ab19a5 0xc4754ad589be 0x283a59cc25f11d7)) (q (w 0x244004b47827e 0x98431f4b4b8006 0x2da631c86ca96cf 0x6ea5b5c1411671) (w 0x2e16173832102da 0x2e1e0ae811101b5 0x2e9e4a58d01128d 0x265a5dfc003195d))) (q (q (w 0x317a607c5750ae2 0x25ba614c2bf06c6 0x33aa616c9750bb6 0x30be49f893d0656) (w 0x7d262fc68312dd 0x5345f24c618352 0x12841f58412995f 0x128633d89448827)) (q (w 0x253a3b5c76b1591 0x334e4a28cc98cfe 0x1b3a67ac5cf1291 0x16842b34d018c7a) (w 0x34f624584449a77 0x137c5278a5509a5 0x1b8c4314d4987fe 0x160c2ad486385f2)))) (q (q (q (w 0x147c54e4d4d832e 0x357e3f6871f09b2 0xbe434b86df19a5 0xc68a86ac9ac3) (w 0x181c3bd87329a2b 0x1b0458d85588ef7 0x359626c8a9c9ac7 0x25e2389c71309a1)) (q (w 0xdbc1bb898b17a6 0x2eee0a18bba97a7 0xab42b48b470acd 0xc62c4b478006) (w 0xc4f585c298b3 0x109c27780389acf 0x35a6001859f0856 0x35ae04f82ed051d))) (q (q (w 0x35b611e823b0529 0x8e46b7c11b06b9 0x348e0018d229ae3 0x2e0e303857b1705) (w 0x35ce4e7836f130d 0x35d63658b390561 0xa4a62bc00318ad 0x331c3578d778476)) (q (w 0x13843444d798006 0x44c66744e185ae 0xa440c0802a9af7 0x35fe28b8a9c9afb) (w 0x27526c0c5e50b89 0x15aa6c1c9a914d2 0x4ec65844098812 0x27ea6c2c31f0632))))) (q (q (q (q (w 0xc4f549fb8006 0x27e600189f893d7 0x283a030c00300c1 0xc01d4a0f8006) (w 0xe600180388077 0x29d21a7c003069d 0xc1844a758006 0x2a3e0018a8e8613)) (q (w 0x2ee20d5c0030355 0xc0044bb98006 0x17d600185f48013 0x31025f7c00317dd) (w 0xc5fa4c418006 0x30d60018c3497eb 0x1a663c003198d 0xc68b40078006))) (q (q (w 0x34960018d249a2f 0x3472690c0031a41 0xc68c4d1d8006 0x15cc2c6892e8007) (w 0x24b42c089ac9a33 0x1a044a245819a32 0x82c18c4d198cfe 0x3cc030813b068a)) (q (w 0x3626250894c9b0f 0x362e15e818f153d 0xaa2113c2271a85 0xc041494d438702) (w 0xd140f54301851a 0x363e21a89f69b1b 0x36461a3834500c1 0xc7c6c9c13b01e5)))) (q (q (q (w 0x60c1a982929b2b 0x36661f885b09b2f 0x15a26cdc2310d5d 0x331a604c5671812) (w 0x1ac43568d9d8bde 0x36860c0828c9b3f 0x2fd26d1c271191d 0x1bdc56e4da58dbe)) (q (w 0x167c12446f78c22 0x369e1ce8d0095bb 0x331a6d4c22f0431 0x36ae35786ad0a1e) (w 0x36b627485a516f9 0x36765478d9d1b55 0x258c1b185170f69 0x246c4d3898912ee))) (q (q (w 0x245c16b89849b5f 0xb5c16389549b63 0x243416089089b67 0xb746904db39b66) (w 0x13a417386989b6b 0xd145db4db78b52 0x1c6c27785ae976f 0x20c410a4db99456)) (q (w 0x11ac0304dbb8b92 0xd2c1a480609b7b 0x370604f828e9b7f 0x2dbc365862d177d) (w 0xdfe30b837e9b87 0x8dc030810f0635 0x2e5418e4dc588da 0x45417d80610462)))))) (q (q (q (q (q (w 0x1b7c6e283d907aa 0x2b042a3431d88da 0x2e561cb86ce87b3 0x9ea6e2caa50d11) (w 0x8cc13e4dc78466 0x368a6e4c1f703ea 0x371627385931b8a 0x2f926e5c7010069)) (q (w 0xb745384dcd8652 0x374616e8b8c9b9f 0x1c226e9c58b1259 0x8dc13c474b8e96) (w 0x2efa6eac6750cda 0xab26ebc6350c66 0x23ec16d8389177e 0xe0418d4dd98716))) (q (q (w 0x377633d89b69bb7 0x15b4314862b0011 0x102631d84089bbf 0x1a226f0c58b1359) (w 0x26b26f1caa90b02 0x27cc62d4de58cfe 0x30ac6e9892893e7 0x247445589cc9857)) (q (w 0x8bc10b4dd3926e 0x2eee09e83211776 0x30826f3c6d31b39 0x39c5fe4de985aa) (w 0x138c46d8ade97fb 0x32be65783ba91b7 0x33f60a9815519f9 0x236a6f5c1850529)))) (q (q (q (w 0x236e2c882d504e2 0x132a6f6c6310d9d 0x37c628b8def89b6 0x3702630c18118c1) (w 0x1f326e0c0611b7e 0x19ec4da4df38012 0x37de12e83a89beb 0x37e609f81390641)) (q (w 0x27426fdc67f0f2d 0x12826fec9b30cfe 0xcf437344a18cfa 0x26ca6ffc6b30d5a) (w 0x1a0c4a84e0189b6 0x26b2702c9b71c07 0x247a703c9af0dee 0x273c4e489c114ca))) (q (q (w 0xffc4cb4e09933a 0x2dec48b4e0b9376 0x26ec37b89c296f7 0x18445aa4e0d939e) (w 0x26ec4e18e0b1c1f 0x304c6d14e11939e 0x26e448a88d71c27 0x38564e08983125e)) (q (w 0x253a70bc51f13a9 0x386e4da8e198d06 0x26da70ec67f1361 0xbcc6d04e1f8cfe) (w 0x38866ee89d29b43 0x388e4d786111359 0x386a628cc511389 0xbb46674e259a32))))) (q (q (q (q (w 0x37f433c8df49c4f 0x26b457589909beb 0x387c4ea4aeb935e 0x38a616d828c9bfb) (w 0x31e448a4e2b9b7e 0x38b64b88983128e 0x251c4a48a4f1281 0x38c634189b09c5f)) (q (w 0x27544e386f7137d 0x2704566899c9c67 0x136c26c8998959b 0x38de24786729c6b) (w 0x252c4a08d5f1c5d 0x2271cc94712a2 0x242271dc39f073a 0x170a71ec9231b46))) (q (q (w 0x307271fc26104b2 0x26bc4ad8a231636 0x273260ec92d135a 0x22720c9c70b9a) (w 0x2752721c3990736 0x39044da4e458cfe 0x304c3cd4e419112 0x391e13889808f37)) (q (w 0xd726a4c0b11a91 0xb32724c05d00be 0xad44c442bb8576 0x27d215dc2bb12c6) (w 0xbc414742cd832e 0x393633d89769c97 0x393e4e38611137d 0x29023cdc79b1901)))) (q (q (q (w 0x1ec1d04e518dc6 0x394e192830e8743 0x25f44c18a4f130d 0x374e6e9899a9cab) (w 0xa4a627cc4f1099 0x181c4ba4e579b7e 0x311c4a84e5992e2 0x25c46348924988f)) (q (w 0x288e58d8a2298d3 0x253272dc2610b81 0x128472ec9b30d06 0x2a965528de89cbf) (w 0x252a6f4c67f1695 0x33cc3cb4e618d02 0x398e691829299e7 0x2d2c6fdc0091bf5))) (q (q (w 0x399e16f82909ccb 0x1b226e2c2d71b89 0x38bc4a5426184c2 0x39a6058890a9c5f) (w 0x2e0a735c2dd0521 0x30bc4a74b8387fe 0x251c5c18940985f 0x171a5c1c9511296)) (q (w 0xbbc1474e6d841e 0x26ec30889c29cdf 0x181c30089b89ce3 0xd8c4c04e719ce2) (w 0x39d60be894e9ce7 0x39de4b983691309 0x39e64bc83691315 0x36a61dcc3b12dd))))))) (q (q (q (q (q (q (w 0x229a5cfc0df173e 0x39ee15882a905be 0x39f64df8a9d1335 0x171a73fcb291a1d) (w 0xdbc4a94e81841a 0x19fc4ad4e8392d2 0x3a1e0c2828c9d0b 0x2572744c0770c85)) (q (w 0x25d2745c971115e 0x3a2c3038961115e 0x67c05a8abe9d17 0x391e723892c9d1b) (w 0xd8c4b04e8f8caa 0x1d2c0bf4e91930e 0x1d2e0d882b082ff 0x3a4e4ab8a9d12b9))) (q (q (w 0x194a084c10d0211 0x2452111c65b0446 0xb741464e959616 0x1d863b089869d2f) (w 0x274a74ccaff12e9 0xda44c14e9b8a3e 0x31144bd4e9d92e2 0x33d667a894a988b)) (q (w 0x22ee45d8e9912e5 0x1afc73b86111d39 0x25ac1b4897c9cef 0x32043b086ba9d33) (w 0x3a8605d8bbe9d3f 0x2a725bac19716e9 0x38d474d8ac91466 0x221a74dc99913a6)))) (q (q (q (w 0x25723b5ce350ed6 0x25ca751c98306c6 0x25d448589531a92 0x25ba6a4c96b12e2) (w 0x1a0c4a34ea58cfe 0x24f2754c9ad1d4f 0xbbc7124c5f98be 0x2542756cb251d57)) (q (w 0x20944b34eaf8d02 0x27044e78939131a 0xddc60e4eb192f6 0x6dc1544eb392b6) (w 0x3ad63038b28836f 0x273449b898b12ca 0x261275bc9bf136a 0x307275cc9810baa))) (q (q (w 0x30764ad898106de 0x24c275dc2130641 0x351e4e189851a8e 0x3af64c1836f12b9) (w 0x275275fcd7312c1 0x24da760c9cd0c02 0x3af470a4e759cea 0x252270ac9c11376)) (q (w 0x12542b64ebd8d06 0x18045d04ec38922 0x39c435d4ba195fe 0x1b5c31086ca9d8b) (w 0x3b2636b8b6e9d8f 0x2baa765cd5f08ed 0x3b364c889b71abe 0x3b3e4c287a712bd))))) (q (q (q (q (w 0x3b4624384950ce5 0x276416082c5124d 0x26043d3895a93b3 0x258c1b789889da7) (w 0x3b3c57f8ebe9dab 0x39dc35d4ebf8d7e 0x39ce739896e9cef 0x2642755ceab0d2d)) (q (w 0x39544c24ecf8cfe 0x3b5e177828c9cab 0x3b3633f8ecd1359 0x273276cce611399) (w 0x28145ba4edb9c3a 0x26344b3897b059a 0x3b764e089391392 0x370276fc8c71889))) (q (q (w 0xe4c0044dc185da 0x12ac3394ee1872a 0x3b8e1ff899a8ce7 0xc6276aced513a5) (w 0x327219dc33b0462 0x2645484c9d894a 0x31963818c648133 0x20da772c0ab157d)) (q (w 0x306c3294ee78fee 0x37641554ee99386 0x3bae05482ac9bb3 0x352a082c22d0209) (w 0x942ad4d4b84d6 0x186c2ac4eed804e 0x1ebc2534eef832a 0x3bce66386b29de3)))) (q (q (q (w 0x155a256c4ad08dd 0x2141dd447588ea 0x5342a34ef58106 0x315a77bc9e1094e) (w 0x155a77cc3950726 0x3bda30cc619080a 0x331c3584ef78f62 0x3bf6178891a9df7)) (q (w 0x21c04083ff082d 0x24f4640893e9dff 0x21c041854a9e03 0x3c1612c831a9e07) (w 0x3c1e35886690d65 0x4460888113051d 0x10a2089c21302dd 0xf9c2a94f098962))) (q (q (w 0x3c363f98d289e17 0x1ac2787c37117c9 0x1dcc5804f1193f6 0x195278ac8351e27) (w 0x2d9430585590482 0x5544374f179406 0x26045ba895a9e33 0xe743654f1b925a)) (q (w 0x256c78c89129e3b 0x243cb4f199302 0xe5c6e18d749e3f 0x23b477f88e09aeb) (w 0x3bfe5ba89629b87 0xffc5ba8a051a99 0x3bfe77f89bc9e43 0x2d2e1c783911695)))))) (q (q (q (q (q (w 0x3c8e09a813f01b9 0x3c964fc822f06b9 0x3c9e03c80770c7d 0x26b20c2c1851d2d) (w 0x4841044f298ab2 0x4861da83b7047e 0xe82104c5ff1a51 0x55448b423f80f2)) (q (w 0x3cae4ff89168743 0x26144af8b751261 0x2dd44994f2d9372 0x26ec797c98712c2) (w 0x249458189689e63 0x1fc44024f3392ea 0x2c0c5c786a28fe3 0x19fc4df4b8f8656))) (q (q (w 0x26da79bc9ad1e6b 0x18444ce4f399c46 0x13645aa4f3b932a 0x24f279fc3ff1e7b) (w 0x13b45cf4f418d06 0xa425cfc0a305ea 0x29e27a1c171012e 0x288c4fa4f458db2)) (q (w 0x2884541818d06c2 0x3d26004800a9e8f 0x3d2e73885ff1391 0x3c2601780751e11) (w 0x17ea7a6c2ef1649 0x1e47444f4f88da 0x26c430389b69d13 0x273430389d49ea3)))) (q (q (q (w 0xadc16789089ea7 0x3d5e34089469eab 0x2f2a7acc681137d 0x13bc5ff4bcb8b9a) (w 0x3d6e6098c7a97ff 0x24fa7aec23b0d5d 0x3d7e4a289211716 0x3d864a285cd1291)) (q (w 0x26c47b1c6831295 0x3d9e37e8c789ecb 0x248a7b4c5831259 0x1a627b5c939181a) (w 0xae44864f6d85fa 0xafc2fc4f6f856a 0x3dc617086948bf3 0x24223b7c76f0bf1))) (q (q (w 0x1a527b9c90d06c6 0x9bc67e4f7585fa 0x172c3294cfd9662 0x3dbc15f89069eef) (w 0x3de636c86949edf 0x3dee4cb857d1251 0x3dec2c1857b1265 0x19dc5e384ae9ef7)) (q (w 0x26dc2b88edc8cef 0x3b762778698978f 0x270274ace9512b9 0x30cc7294bc7978e) (w 0x2e6a7bec36916c2 0x67c2ac4f7f8a3e 0x66e0cd85589f03 0x5342a24f838c16))))) (q (q (q (q (w 0x2141de4f858a42 0x3e0c3744f878106 0x3e0e38386eb13c2 0x296a001c23d0005) (w 0x9fc15d4f8985b6 0x3dbe1d58f6e8577 0x337276fc3051dbd 0x13646bf43cd879a)) (q (w 0x35fe2aa8f4a99bb 0x104a182c3051611 0x15dc77744138b0e 0x35e602f8d789613) (w 0x2eea18ec6ab0639 0x15c478b46ab80ee 0x312e2028c4a9777 0x3c2207acd8701e9))) (q (q (w 0x13643c14d878052 0x3afe35b8ebe8f07 0x34c267ec00f19f9 0x191c6bf4d318682) (w 0x3bbe2be82cc9aff 0x39b2784c57508ed 0xd2c6b54e6d8bda 0xc7618e8ba89ad7)) (q (w 0x3562355c1430d55 0x2f942a44d5989ca 0x3d2e23484b09e2f 0x3dd636e85a71ee9) (w 0x2ac27c5c5a91a59 0x2ac62b885ff0b9a 0x1b2a3e1c0090f85 0x259a7c6c6d70c5e)))) (q (q (q (w 0x33ea7c7c91f1616 0x2da27c8c2fb09de 0x3a944bc4b69871e 0x19d45bb866e9f27) (w 0x2dde55e8bc28cdf 0x1a6a7cac57b08ed 0x2c827cbc2f90b52 0x3e662b88b8b0fca)) (q (w 0x3e327cdc18d196d 0x2af42fc4f8d873a 0x244c4ad8f9d9616 0x249c77789549f3f) (w 0x3e8e6d189069f43 0x26027d2ce8512c9 0x34746994fa78cfe 0x169476e469b8d36))) (q (q (w 0xd842fe85f49dbb 0x132a7d4c6bf0d76 0xdb4684829d1d1a 0x342615a87730e86) (w 0x2e161558b850561 0x13bc746c5a91ed9 0x3eae13486549edb 0x1294527857b1681)) (q (w 0xebc32d4fad8bfe 0x5342a443af8d82 0x1f4c1d785489f5f 0x15121d7c8351012) (w 0x2cc378415182a2 0x278409285489f63 0xef2327c2430c9e 0x3c3a7d9c6550f26)))))))))) (q (q (q (q (q (q (w 0xeec196832f06e6 0x5542a48651077a 0x372c0664f0f8596 0x22ae1ff88aa9b97) (w 0x196a7dac4030aad 0x1c527dbc4a5164e 0x152632ca3718ca 0x1f9458140558af6)) (q (w 0x3ee61388ba08fcb 0x25f27ddc3ff1a99 0x15f460e4fbd9f5a 0x26b44d889b7125a) (w 0x26141d08d469f7f 0x24dc2ff8f989a8f 0x3f064c589c712ca 0x2b9a7e1c6d716e1))) (q (q (w 0x4127e2c9b71ea2 0x41418c4bd197a2 0x3f2611e835e9f8f 0x62a7e5c23b0315) (w 0x3ee44914fcd8472 0x3ee64af895512c2 0x256c4af85cd12c1 0x3f4615a829c9f9f)) (q (w 0x24ea7e9cf611295 0xaf44904fd58d06 0x17345c54fd7856a 0x3f6e4dd892f1fb3) (w 0x24c2511ca2315d1 0x270c4ca89171ab2 0x260c37b898495d3 0x3f767ed89b88def)))) (q (q (q (w 0x3f7e1d08c1b0a91 0x26ec49785951325 0xb9c5c84f7b9ef6 0x3f8e47d8a829fc3) (w 0x3f964b580d91249 0x2f927f1cfe31441 0x3f7c4c24fe786e6 0x230c74186c09fbf)) (q (w 0x3fae64589069fd3 0x254a745ce8b1fd1 0x25a4492896f1652 0x3cc679889749fd3) (w 0x10bc21684650961 0x10be36e8d2e885b 0x2522232c67f1225 0x3e9c4c544b18baa))) (q (q (w 0x24a459489569fdb 0x2ca64c889931e76 0x262c49b88ef12c9 0xc7a477c9bf129e) (w 0x2dd44b24f059e0a 0x3cee4bc898b126e 0x3cec7f7cb1d1165 0xc744794f3b93aa)) (q (w 0x1b8c5c94ff18dbe 0x23a44fb4b9385f2 0x27da7f9c86d115a 0x21d643a88b511e2) (w 0x24dc4b281971c65 0x16c2fd48b5937e 0x3acc4b748f180ba 0x3ace7ac89469c67))))) (q (q (q (q (w 0x25927acc3870d99 0x266c48e893715aa 0x19fc4bc4ad5937e 0x3fde11d81889feb) (w 0x26b27fccd371e3d 0x3af44d74f699ed2 0x256c7dd892c9ff7 0x26427ddc991135a)) (q (w 0x2b4253eca7d1ed2 0x2c0a7b4c1970c0e 0x119448e4ffd8afa 0x102c01685689fff) (w 0x159c2498568a003 0x123c2458564a007 0x102c5089000a00b 0x2ce42b250018b42))) (q (q (w 0xb9c5c650078ad2 0x402e2f686b2a013 0x108634c842103ed 0x23ca7dcc51f1f71) (w 0x1b7c53f500d8dbe 0xb40178568a01f 0x16e477386bca023 0x23ec50785669dcf)) (q (w 0x82c18f48fba00e 0x123c2458af68417 0x404e17d8840941f 0x26da5e6c05d1799) (w 0x18044ca5015987e 0x2f0c4895017932e 0x406e4a2901992b6 0x407612b825b0acd)))) (q (q (q (w 0x94612a82510acd 0x407e24884950ac9 0x2922810c7731fa1 0x4440ae50238dc6) (w 0x409e17a8840a04b 0x24dc4cd8d591239 0x2ba44c250299316 0x40b614d8960a057)) (q (w 0x25ac4ba85951249 0x40c6340893ca05f 0x6bc1738b471719 0x401e2059006971b) (w 0x35320d6c6350359 0x65c16180b10f0a 0x15f4455463587fe 0x18d448e478589ba))) (q (q (w 0x3ef67de89829157 0xbfc34b807f0d29 0x13a42d4869280ff 0x40d633f8fbaa067) (w 0x3eb44b086351265 0x40de55d89191386 0x3ef64c38fbd1309 0x3f064e68fc11369)) (q (w 0x152281cc4ed19c5 0x3f044df503b9692 0x1dbc6144fc19c82 0x24644b089751853) (w 0x40fe2748aa2a07b 0x389255dc57b1575 0x1a0c4895041a07e 0x2642822c9072087)))))) (q (q (q (q (q (w 0x2412823c9410d06 0xe7436750498592 0x413642b82b0a097 0x3892827c40d0859) (w 0x6bc6e450518da2 0x41563418e46a0a7 0x283282bc6551ebe 0x40f44c350598c4e)) (q (w 0x1b5c601503d939a 0xd8c3b78da2a0b7 0x24dc4bc891d0edf 0x1fc4694505d92ca) (w 0x41860aa8912a0bf 0x26044be858715c1 0xcfc116831ea0c7 0x54c1db50659cc6))) (q (q (w 0x41a641e8e24a0cf 0x236e4c888db1259 0x27424edc9db1311 0x41ae4e289b30baa) (w 0x41b678f867b18ad 0x25f44ab8cdf1251 0x41c62c389b2a0df 0x194a839c5911321)) (q (w 0x41d625285b90fe2 0x328a003c0070d61 0x5345934ca3874a 0x15cc2bf8990a0ef) (w 0x265478489ae8aff 0x17e477e8934a0f3 0x26e277ec9631dfe 0x1b545fa5079a0f2)))) (q (q (q (w 0x25ac784896ea0f7 0x1cbc33d8f18a0fb 0x10aa83fc689103e 0x150a215c5ad0072) (w 0x35da22ac45b08aa 0x2f9222dcef3198e 0x116c2fb4d778296 0x24241668904a103)) (q (w 0xafc43742cd922a 0x4ec367508382aa 0x20ac4c050859e4e 0x26c4489892d1c8e) (w 0x16362c68932a10f 0x2332844cf1b1359 0x1d2a633c8d118ce 0x6bc204508b873a))) (q (q (w 0x1ac465186ac8813 0x2b7c83b85489947 0x260283bc4a507f6 0x423e49f908d8d06) (w 0x2602848cfd512b5 0x37844c94be797ce 0x16840d6457f8afe 0x37861938706835b)) (q (w 0x2c9c38383270769 0x31dc7db50939dea 0x275e16089d698ef 0x41ca290c52119d1) (w 0x41c44cc45858b0a 0x162c4cb45858b0a 0x16162c289cb1362 0x162e44987471269))))) (q (q (q (w 0x162c4e5858d1361 0x1d1e0aa890e8b1b 0x11fa674ce7312b5 0x11fe38886e9016a) (w 0x39ce2e9826d0ca9 0x284a603c605180d 0x18141018b030fe2 0x174c32a47f18b9a)) (q (w 0x404657507184de 0x11fc05a8cb2995f 0x11fe38486eb0de2 0x219a0e0c1690381) (w 0x219e6f68631073e 0x368a839c7411ca5 0x168457c50958f26 0x42663178f1ca12f))) (q (q (w 0x1f1a31ec63d0d91 0xe5c36647c78012 0x37b41ce8866a137 0x37b631c904a90cf) (w 0x26c2825c2bf1235 0x11541f7509d8cf6 0x494091829c87df 0x49633d89ae8247)) (q (w 0x1a428e84010995 0x68c3a787530dda 0x2a3c33086b28347 0x32465486da8803) (w 0x2c4a22ac0971356 0x14764d58be90a0a 0x3494052823b00c1 0x74f851e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1677910021),(1,15906611389),(2,15089733908562725355524),(3,1153060607593324731),(4,113261375938718),(5,16107454576),(6,1327109),(10,1603340847951945733),(11,732891939054790170753278222374),(12,11806208974138999431207),(13,1148550412104114359),(14,1035932928931324066),(15,1327111),(20,1327241),(21,1327255),(22,1368226),(23,1630370),(25,145138219417609),(26,145140367032329),(28,11275534473),(29,13423018121),(30,13423149193),(34,15089787958356128956422),(35,1148524020133961878),(38,15089778950057228369924),(39,1153061708312879291),(40,1148557007965921461),(41,6491123774564741343056225133461536),(42,13577312605488175194160),(43,197368243339286),(44,1139513522209980564),(48,13691617436),(52,14942214005766452543494),(53,905323042246492313),(54,855785096552456355),(55,103366241058969),(56,1327263),(57,1433762),(58,1695906),(62,1080969476504428716),(63,5192913425218427291850249063432344),(68,1071986469458370723),(69,1720444882751332407),(70,2515206976177037316018260806860804),(71,1855534729429385248),(73,1540282755513016339),(74,1896029738250698771),(76,140209296483155817754774280879816640167940),(77,1243022086335799314),(78,1243022086335823893),(83,98966516727957),(86,11437553313642614874137),(92,10256632915856673923090),(94,10604445847),(95,4169459613248527081497),(97,869297544769216676),(98,1139540462862295221),(108,111225344864159680946511913),(122,1139522866850791579),(128,11806208975238511067165),(129,1585329197550215197),(130,11476992165),(131,12986931214639371100181),(132,9445602264933326889115),(136,101167217778845),(137,1058448727910678691),(144,29231214808626033813761762493379106538569716686866),(145,1396146674501689375),(146,15704465514),(151,130869688240410236721250326),(152,170982581477431),(155,9187518980837935972488),(167,96718677547953526690521113),(168,12986931216839937859609),(171,10625612834976808796184),(173,88521290514584),(174,105563922088092),(175,105563922088088),(177,49187399129987718734583328971937882120),(179,1950081730946039843),(186,12629004730224578821920678820347691012),(191,1541591888941272553707278082113540),(194,846777347407716521),(195,94569275629730),(196,98967590576290),(197,98967590600869),(205,13208364209916566954019),(208,10846928735012546469922),(209,3813566278776881343618534884329460739728261124),(210,10847144912193109418018),(213,9335137999112041693236),(214,1121525515335098537),(219,1040435979876753583),(220,819750800968704162),(221,1035923583082487970),(222,1035927981128999074),(223,1035927981531660455),(224,1035927981531652261),(237,732891938021772498227228344345),(238,188024609267734),(242,210015244394575),(244,65289669010055928265121957),(245,16980353196),(247,140204444229785),(259,1342104578082299938),(260,13355951674954393362506),(261,846779545894019226),(264,1062978720179380399),(266,102266125508775),(273,13577312605488242360365),(275,11806407135271785529389),(276,128452316392185424108691497),(277,131954281685163),(287,932350688801276086),(290,886454532476370428269387128868),(292,1139547610493231288),(295,1327121),(296,127558852419759),(304,1153061707239121071),(313,11216124826914795126824),(316,864788446912544936),(317,1080961229026328744),(318,1080969475564880044),(338,6752323574330410852500),(349,1116998272918429749),(358,7261672145537692869783236364795928),(369,106115154305177),(384,74960485212608110951465124),(386,1720475121737015355),(388,139104396091548),(398,9335174019113236807867),(408,12987016786332369887264),(410,8744810636617775857818),(411,9187564043775398912153),(413,1067459227311104173),(423,139101912703165),(428,1135012671898730676),(429,57491281268285738268900803298793144324),(438,1396151622304178207),(444,1720444884227678255),(445,118479416146543790858043398),(446,14093884491595489140783),(447,117572721930475793989894150),(464,1053925882802479137),(465,1144019871287689398),(466,131957302050973),(470,225324432140012057319794999319),(471,8518926504459893220883204403757121),(479,869299743591006356),(486,9334921801040624099485),(487,1157531219791372454),(492,4685968442364458041376),(498,1896056129751384131),(502,178125917454405),(503,58488060288255989874440862838802219012),(505,990910678969155732),(508,1540282755513393219),(510,4685941425714630352969),(512,1139543212916703420),(515,30830375736082308503060484),(516,77077581330128137985908905),(517,13826064583),(518,15436726471),(521,99136086627472196728594502),(524,12101964889459450740753),(527,74962256325246108887744678),(528,616564264678144460515865600166),(533,5030631862445380626379100524970136),(534,72544109439018734414512264),(535,1139547611097129129),(554,628918577092729678716001787926),(557,9335043405377388781716),(562,10201571352),(563,1153060608667164877),(570,13208364209916567232591),(571,1612349146718330953),(572,89464679944441726964629529),(575,255943100278749956375336525212114574655986258015207428),(577,188023938154575),(578,8892393620596835541168),(589,1477237857684365320),(592,1474681),(593,13577312605488242532429),(595,12396716465226540220488),(598,72846488485888830205403332),(599,114912791199944),(600,8633886943155789275188),(601,131955422773448),(612,3383639),(624,1693419987324641305),(654,76771438688033863696310297),(656,188022394380319),(659,1540287703517167695),(664,1540300897455300681),(665,1540300897454907417),(666,2080991),(668,1072084487135500449676905406486),(680,11437274092115052650518),(700,136355549855849),(703,126457259958377),(704,126455112474729),(706,136355549610089),(709,136350717059177),(710,136355549347945),(761,138554573168874),(762,1071985916682657955),(764,1396151622572630041),(780,1612358492567167055),(782,2555858464789129534723152861593606),(794,463910897484898329),(798,1153061707843354799),(802,562164749229097569010686127702842412154884),(804,6490997537323502481006968720310328),(807,533621239656028231563185861985799621443590),(819,1157557611157856458),(823,77380144857964063674138800),(824,84628054292745778893078548),(825,77380144857966262764544176),(827,77380144848956864285180080),(845,5192913422800575760721677167173813),(853,1053964920901877919),(877,188022595977238),(884,14351864145614343290884),(885,14315015698961427202052),(886,14499438098204019703812),(887,3449129),(888,14647012050793696116740),(889,14794631044877875544068),(890,8053252101),(891,579425458704307548468393017382),(892,99135754586078869688180744),(893,13023910282177444126768),(894,3547457),(895,1544786355409322016),(897,3252489),(898,1540279455770402841),(899,14499483139698522718212),(900,14610163604140780027908),(901,193137990638882247014594314246),(902,14942204997467551956996),(903,1932058535269662739),(904,14351918195407746891782),(905,31435318297265438485676054),(906,14610172612439680614406),(907,126940679326662691903455254),(908,125731753507048062728749078),(909,1153058408301502617),(910,124825059142337090847719446),(911,3514711),(913,3252501),(914,3186967),(916,26598581893041405328302085),(917,3449113),(919,3514649),(920,3547417),(921,13208440776058035019814),(922,3547433),(925,3514715),(926,3547451),(927,3383643),(928,3416379),(929,3449175),(931,900803493190180897),(932,3416411),(933,855784546259722390),(934,3186983),(935,8744675528628954923189),(936,3252519),(939,76471605598141849628164254),(940,210562785673286),(942,1153060607593291957),(943,3186987),(944,8855473088856519991360),(945,3219787),(949,9150485850310574735422),(950,3449141),(951,4169256927073422090265),(953,3449143),(956,3547447),(957,38387564200851427920691238),(960,1148557009375445182),(961,69825901174846),(962,12101573075741106839577),(963,12483575866),(969,3023169),(970,11275616296),(971,1327204),(973,38388006882157006745313305),(975,1541621599501957116888347532460036),(977,3449161),(978,127558851878951),(979,1720444882952658999),(981,1035941175671111782),(986,3468280653922062229529),(988,210562785673238),(990,927837191354384408),(992,188022595977286),(993,927851486079336520),(995,1053955574180593770),(998,17046978686),(1003,111225861386504544165945392),(1004,139101174407330),(1007,3416421),(1008,3449189),(1010,108505261770028966407053353),(1012,14130777979743512600614),(1013,2892097),(1016,279806791481548300089664331817),(1017,3416427),(1019,3481963),(1024,16912760956),(1025,11437553318590417379366),(1029,3023201),(1030,12215140406),(1033,927847088032825408),(1036,1589837195895308344),(1037,13208440776058035019846),(1041,1540300897656700950),(1042,34155954726159423440871465),(1044,3416445),(1045,11806208974138462511129),(1047,207266465562718),(1048,130857655943341),(1054,1121523865061089461),(1055,19647258443769187041361961),(1056,1121523314298650777),(1057,136904701452472),(1058,210015244263479),(1059,99517145055385),(1060,103915124465826),(1061,828761848514101396),(1063,573066081850701901132260924682485511692296),(1065,1121498018752151576),(1067,10403119255),(1069,1153061708111863998),(1071,8486258940773246214184),(1073,1121528812863496361),(1075,9408897950512796254391),(1077,16644243545),(1079,84628054252212832960716820),(1081,10872660061),(1082,579387977797812130688010534940),(1083,100065759412247),(1085,8389427293),(1087,2048711556803578913924463196241926),(1089,83571004702809),(1091,1585336893997514832),(1092,131957099831405),(1093,819738699427684393),(1095,819747501359243321),(1097,136347026006057),(1099,89068965601391),(1101,7969930301278451712136),(1103,136352864862297),(1105,1544765462204956694),(1107,14966522007),(1109,76167935004423029252349993),(1111,1720444882952609847),(1113,14094177265709348806750),(1114,5152356031837970888818363579826270),(1115,13355951675504417628234),(1117,115461271264297046370148446),(1119,1144042956669296749),(1121,14094177263506634293307),(1123,864791192536604731),(1125,96718677764131257345040425),(1127,111225861386506745001091113),(1129,1148520721666203814),(1131,210015244656747),(1133,60452489631737909712027713),(1135,12987079853769784754256),(1137,1582216135617543538238702254866436),(1139,113261375897690),(1141,113261375971486),(1143,6288170968432136660401778573959292),(1144,138554573168797),(1145,1153060607593291963),(1147,846821112538668055598199455832),(1149,1044962120968954014),(1151,8781695141206379839646),(1153,1148547113099509926),(1259,819747499278868537),(1260,864791195288543289),(1261,16644571200),(1262,828761848581218452),(1263,1148554810352296158),(1264,14462598659850004201478),(1265,1582191371073917402547305542893572),(1266,2089281327771555914135819929124868),(1267,314470926191660845254394208311),(1268,869299194237984922),(1269,139104127639708),(1270,1860047126223708230),(1271,3383607),(1272,1697891148137685030),(1273,927840490963091614),(1274,13208377722364784074790),(1275,1582216129875072045039775274549252),(1276,1071985916615409820),(1277,1139541013624758459),(1278,11437445230550160171049),(1279,1396149973103861785),(1280,8781650092566125297735),(1281,3481959),(1282,2941239),(1283,255039224581488759049312927748),(1284,1148557009375445199),(1285,108504929485408270180204580),(1286,1148554810352320734),(1287,1040445327000658083),(1288,1121523314097201315),(1289,13355951676603929239594),(1290,1071985917487964323),(1291,1135036313546236074),(1292,227055460089926),(1293,3383655),(1294,1153060608667033781),(1295,1148557009039663285),(1296,1121496924677259414),(1297,4685954937063872184382),(1298,6936804533563573993634),(1299,1558366973414039626),(1300,103366241058973),(1301,1153058409375244441),(1302,210015244214327),(1303,1121528813937238197),(1304,197370860912702),(1305,3137879),(1306,3514697),(1307,3481929),(1308,1720444884227842110),(1309,77380439803183068861563040),(1310,2695465),(1311,1121496924677128255),(1312,1153058408301600951),(1313,1139547609419489463),(1314,1148557009039884481),(1315,140754200231993),(1316,1153058409375342775),(1317,1139547610493231287),(1318,3023129),(1319,1612350796187099209),(1320,3383679),(1321,1058468521871622306),(1322,2941271),(1323,1121523865061073065),(1324,569483248557709473859642834972),(1325,1139516820946329748),(1326,1139547609419489464),(1327,824258248953872534),(1328,75264524646595421894131848),(1329,1121496923871953046),(1330,4169446102449644970009),(1331,869299193969549462),(1332,210015244476478),(1333,1148524020402397338),(1334,1153058409375342773),(1335,1148554809747972277),(1336,1040432681274646678),(1337,1148554807130644630),(1338,16980517057),(1339,1153061708514517182),(1340,1153061707239137463),(1341,227057674862686),(1342,126457260343401),(1343,1153058409308233897),(1344,3481897),(1345,1121500773102297238),(1346,131954818482281),(1347,1144024264971460649),(1348,92366560895049),(1349,70126220762173494508462216),(1350,1139515171880214682),(1351,140754468872380),(1352,2089281327771039405301756061679620),(1353,77380587377136758183862432),(1354,227057674731582),(1355,10441208451781321949190),(1356,12986931216839401283609),(1357,11806208971939909074975),(1358,1540287703718494281),(1359,11437553318590484504614),(1360,140754467659837),(1361,1121515067961417897),(1362,113945723119687133609558057),(1363,3186971),(1364,3449209),(1365,1040435979809480854),(1366,4685896368825085386790),(1367,1153058409979510985),(1368,4169446102450114789446),(1369,1153058408301600949),(1370,1121496924677128231),(1371,1153058408301519029),(1372,1121528813870317761),(1373,508967238280994889),(1374,2810167),(1375,255037108223340089959562477572),(1376,194072326029406),(1377,1153061707843354831),(1378,153826075057111709574152350216366183202820),(1379,127558852591727),(1380,25636626494),(1381,1148521271623344282),(1382,108208232837436629502984230),(1383,1071984270166646953),(1384,4685968424769855873062),(1385,869297544769233046),(1386,623991300413976876711884587073),(1387,1139547611097522360),(1388,13872496536165005205529),(1389,77378373745326066475860128),(1390,9335174024611331842232),(1391,13577312604388730675248),(1392,13577312605488510992457),(1393,1121499673590669476),(1394,112161730027669),(1395,25636626542),(1396,4868357721267276231061642498785345),(1397,108207494967673681188028516),(1398,14130498728526183071776),(1399,1148557009375559900),(1400,1720444882751332411),(1401,106389641513634774116737049),(1402,1044962120432017571),(1403,1071983718196240547),(1404,1153058409375244457),(1405,139102985756733),(1406,210019539738718),(1407,1720444884228071518),(1408,1396185707835744281),(1409,111225344864161882050142249),(1410,1148557009375518942),(1411,9187325324954648723604),(1412,13208440770560342220841),(1413,1540282755513245721),(1414,6641602579141110317219),(1415,1544801199621603384),(1416,12986931216839938154521),(1417,3468402265405987938329),(1418,732894659248564768110910160904),(1419,93091014622876103306715156),(1420,3449191),(1421,3137895),(1422,3137847),(1423,1585329197550370889),(1424,13208364209916567019561),(1425,1121528812863496373),(1426,1148554808674230456),(1427,18776927656597554358921924727409786884),(1428,5152311464786523990869415664615489),(1429,231453506601030),(1430,188574767890526),(1431,1153061708111864030),(1432,111225344855152482161532969),(1433,140754602672239),(1434,1558330689530331227),(1435,12987052825575152123977),(1436,131405465313438),(1437,636377956280511531664539320503),(1438,1148557009912447198),(1439,7969822201690503454856),(1440,13245271212161739063376),(1441,3137905),(1442,210015244238879),(1443,8560329686730864517286),(1444,2892119),(1445,9408974497960619925628),(1446,11806407135271382786080),(1447,3514721),(1448,4685896365526550503446),(1449,14130629349409930354713),(1450,4058752127208505671750),(1451,4058752127208505671753),(1452,94569275646117),(1453,1121523315305283753),(1454,572019280989249609),(1455,4685981958111276761161),(1456,1720444884026400827),(1457,12101573076292876181572),(1458,3481969),(1459,8855513644349823500479),(1460,1153061708111552687),(1461,1076482920313839767),(1462,119305065414728),(1463,1153061708514156719),(1464,1153058409979224233),(1465,11437274092115052650534),(1466,11437445232199628939305),(1467,1544768760739962905),(1468,131956362322120),(1469,911196413097328924447967518744),(1470,1148554810352271576),(1471,923343489412317364),(1472,1585455091228991520),(1473,76775645018622210716713012),(1474,616563659809352239834249511062),(1475,534848132199752766493616685192),(1476,11585127268431583174682),(1477,111225344864161881848815657),(1478,1121523866067722409),(1479,2535581008154782303482700324364329),(1480,1121515067961442473),(1481,136905372475561),(1482,1148548761762881719),(1483,124522606299482950872514568),(1484,1058450378654703779),(1485,1720444883825385566),(1486,1724930340235436057),(1487,1121496374921339016),(1488,38387564223372725263777840),(1489,130857454854215),(1490,855787295844130979),(1491,8855491124149307170868),(1492,1139547610761666747),(1493,128452205653182433972502536),(1494,28413003703182972529459225),(1495,1540300897656700998),(1496,1396176911138742319),(1497,54504919585414888494110198018707881988),(1498,1067481766225600674),(1499,1139539911093215405),(1500,132507057873052),(1501,15680241428791552679983),(1502,127558852329543),(1503,113261375897751),(1504,1724930340235640864),(1505,1396149973036736537),(1506,210019539738734),(1507,5152311464786228860986334154571889),(1508,9445818460807802511536),(1509,38387564218865824484016169),(1510,1135019818925662388),(1511,11806208975238779543577),(1512,1053941830285353125),(1513,623997042110562684064340893751),(1514,131403384914083),(1515,122606352302232),(1516,139646433468509),(1517,9372022455321329320094),(1518,1053942376752324662),(1519,819747501359702073),(1520,12617996333165515825177),(1521,106115221594269),(1522,279798931323641768027426439172),(1523,1080969474960334912),(1524,2080863),(1525,12080373812),(1526,140754468700269),(1527,1153060608600146113),(1528,140754200043673),(1529,819295),(1530,140754468823233),(1531,193520355442705),(1532,1153058409308422345),(1533,12101964894408326971399),(1534,15121510078609214046209153087049875460),(1535,1153058407294886041),(1536,140754199961753),(1537,1153058409979633848),(1538,21103076649220553042591711637287256068),(1539,111225344850648882534015017),(1540,127558852608166),(1541,228706942304350),(1542,11437553315291949621270),(1543,1080973868778971237),(1544,96718234826099056934559785),(1545,3137857),(1546,1544796800904036425),(1547,571692156758394553084105021472792922603524),(1548,1932095923363184720),(1549,1080992566852010065),(1550,579425458704555281634485403748),(1551,11806425149670160670745),(1552,96718234826099057001693225),(1553,12987070829527898366025),(1554,12986931216290182438985),(1555,64474697436509138918827340287623430148),(1556,562985691509088281),(1557,109962438058089),(1558,1080966173539803194),(1559,5111761500859396944701739247140916),(1560,12987016786332638322713),(1561,3137851),(1562,1153060608599883932),(1563,812120101089506725772176728089),(1564,756688303973269527),(1565,864793391560163391),(1566,8855491103255029473344),(1567,1080992561953103972),(1568,76473302712093132513468480),(1569,10920940896786378424337),(1570,9371810782839703584831),(1571,9372026982009962094644),(1572,8855473082259450224692),(1573,69825901297743),(1574,1481740908562677833),(1575,1261091464453488645),(1576,9150639029325103300719),(1577,1540282755512967187),(1578,13826089157),(1579,1117005968963780728),(1580,927837192025522216),(1581,927840490963058740),(1582,11806208975238779568153),(1583,12483723322),(1584,70126220762172394527023240),(1585,111225861386504544165683241),(1586,38822297000145119375525636012678427770286321565702),(1587,10921283231934937759761),(1588,7261731582377901772452075353735226),(1589,1445689569273405466),(1590,1585318751787130912),(1591,812120101089475198925517692953),(1592,1878052727767515162),(1593,1558297154224234522),(1594,1558297154224087069),(1595,33615797800456506078112534585438493007266933948420),(1596,11806208975238712434713),(1597,11806488200064876847129),(1598,12961514535936590303646308439838212100),(1599,263406258423247665805147031770259453726347576322605060),(1600,1720444882952659003),(1601,1053947873505157184),(1602,96718751551107552183230505),(1603,2892123),(1604,9777116656828877504516),(1605,96718751334932021290401817),(1606,13208364209916566904867),(1607,11806208975237974138905),(1608,139104059367485),(1609,111225344855152482161369129),(1610,1121528813870317752),(1611,38387564160299237716172841),(1612,1116998264529788969),(1613,1657386792662138897),(1614,15680241429891399876681),(1615,1896067126075514905),(1616,1896075923242672201),(1617,633901773527696444696206721204),(1618,1080967826297438376),(1619,111225787599528250737033264),(1621,103668635911130597608833032),(1622,1720444884026613839),(1623,435580206647277824011133123123935522635780),(1624,14832353435),(1625,1396146674501804054),(1626,1927017100693637863179502787624964),(1627,1121500773102297254),(1628,1148521271623344298),(1629,101717107974233),(1630,7890624882221308542132586534797318),(1631,139654889193525),(1632,17046683701),(1633,1143997876691984407),(1634,1540282755513311263),(1635,139101912670389),(1636,138550545522740),(1637,1544791853705510950),(1638,3837386686476415451158),(1639,103366442524825),(1640,136901815607449),(1641,16912908340),(1642,210015244632155),(1643,121506840690840),(1644,105563922071703),(1645,65289078637662383513960584),(1646,188023401308233),(1647,96718234826097957422948393),(1648,732894659248564768110910160932),(1649,1153058408301404313),(1650,72846340961471986796920994),(1651,15906439365),(1652,864793395251150911),(1653,4868347815329774526725513747595316),(1654,119309361127588),(1655,1585329197416144969),(1656,869299194237984938),(1657,2064546),(1658,8855491096657825472564),(1659,1139516820744863892),(1660,115465181766875636000587867),(1661,9187564034978299257016),(1662,500914421643819633058664543450474798514185),(1663,93700237206988899412795433),(1664,1148544913472209071),(1665,594281948396938321806205059124),(1666,12819038359),(1667,101167352037528),(1668,573052621612070503101689934940405562998788),(1669,99516406784149),(1670,130857454854327),(1671,927841590474686518),(1672,1148554809680863401),(1673,1148557008704118959),(1674,1153060608600146101),(1675,1153060609002799291),(1676,1474685),(1677,4058752127208505548825),(1678,136901614280841),(1679,1121523315305259177),(1680,1067465274222354596),(1681,112162871140533),(1683,1062978718233223331),(1684,13355951676603929239626),(1685,1139515171880214698),(1686,1153058409375260841),(1687,1153058409979240617),(1688,869297544702107805),(1689,70126184012814281074090120),(1690,1860056470998605897),(1691,927840490963058789),(1692,13577312605488510984265),(1693,1121527164602491046),(1694,13691871431),(1695,14462751801482010001480),(1696,8560081976655388672039),(1697,869297544769233062),(1698,963155738054457723609820561414),(1699,6490965355116636272063490575269944),(1700,4868357730335400622956250915389498),(1701,96718677547956825762406441),(1702,13208332667674530603049),(1703,12618144960200965816393),(1704,960675626661704320010273554436),(1705,7010591510957923827877),(1706,9187302806956109185176),(1707,1121523314298642613),(1708,34155881069794665024528409),(1709,1121528813870055577),(1710,1071984270166835400),(1711,197370860855369),(1712,9187451432341821792308),(1713,38387453524891684802379814),(1714,188023401332809),(1715,1139541563380416668),(1716,75264155603631956639121576),(1717,106115020071065),(1718,1067454278904684692),(1719,9298154414233064259756),(1720,9298154414233064259749),(1721,9372026958915654115383),(1722,77380661380294631497326750),(1723,2292112845403273377191477546893316),(1724,1153060604975882388),(1725,828761848044298393),(1726,828761848581120148),(1727,1144042955796766823),(1728,9335137999664885350570),(1729,1720514712544706622),(1730,121508652867754),(1731,8855410045063773323426),(1732,16644472884),(1733,11437553318590417281059),(1734,139103053521083),(1735,145655974592827369775372087065332959723524),(1736,139101912670395),(1737,12819071131),(1738,860290895471526044),(1739,1139510223138218132),(1740,9150666052577370087592),(1741,1153060605445644459),(1742,140754468872373),(1743,1153060609002799285),(1744,1121499673456353443),(1745,11806425149670294888473),(1746,139104932946113),(1747,1148544913472151727),(1748,1053946229137195179),(1749,140754468831413),(1750,140204444623049),(1751,74960485203600909750173756),(1752,8633941001195530043449),(1753,864791194214801465),(1754,8744675525879773077668),(1755,136902688039081),(1756,77380440014875341092094105),(1757,1071985917487956135),(1758,130305349746844),(1759,112163139592373),(1760,918840439003775129),(1761,12102100050225903894545),(1762,4464621008333893345305),(1763,1080961229026295973),(1764,594281343638898662748470952072),(1765,7870268199237872552337504540499990),(1766,18776988476590475892842163757469712388),(1767,1040432131384615062),(1768,1040435979809628329),(1769,54503459588673342356756811675603763270),(1770,633898146676441610717519790248),(1771,1076489519061254295),(1772,7600927854263769931926),(1773,869298094726373530),(1774,17046683769),(1775,8892371083904719020190),(1776,973043842867233055622014566404),(1777,15533194430344835301432),(1778,15436062822),(1779,140204713058485),(1780,1135020367473262693),(1781,6936804533563641110676),(1782,1148547112495407279),(1783,188024609292358),(1784,188024609267782),(1785,1144027566728003710),(1786,2064632),(1787,9371810785588482990238),(1788,102815747006615),(1789,113261375897725),(1790,17047715966),(1791,76776124715054914449670331),(1792,16643817561),(1793,139650057355365),(1794,17047126142),(1795,70730646521744047106408486),(1796,628946084140262221770967203934),(1797,1080990367828803655),(1798,628946084140262173389234094118),(1799,38387342844427242545283142),(1800,5152326321277028120725771625676888),(1801,14130714902957698392089),(1802,5152326321277028084735461809127526),(1803,139654889177183),(1804,138550545711205),(1805,16912908412),(1806,16107151472),(1807,17046683773),(1808,17047683198),(1809,1053968765165625444),(1810,2064564),(1811,106115490029721),(1812,869298094457921700),(1813,918840439138066596),(1814,792351145461658709914391724094),(1815,108207716346633461786116148),(1816,16107044917),(1817,579425458483194352749970784356),(1818,16644636761),(1819,77380144848943670346997936),(1820,76775645036653103243755572),(1821,1148531167496429731),(1822,792336637466226459599427846198),(1823,129758144225455),(1824,138554573144173),(1825,1148531167496462499),(1826,139654889193573),(1827,864783495015989297),(1828,1135019818925662394),(1829,846776247090618516),(1830,136351924920378),(1831,9298212981914779746415),(1832,1121528812863496375),(1833,11584848046354197815322),(1834,108207716346633461786214464),(1835,918840439003709588),(1836,8855473085557985108026),(1837,1062978718233256111),(1838,16644472952),(1839,2031796),(1840,131953475952752),(1841,918837140468826260),(1842,138552290951326),(1843,824258248618221716),(1844,837753097467387927),(1845,824258248953856148),(1846,1139539911898521773),(1847,1121502422705283220),(1848,1080992568865448047),(1849,111225344864161332294164521),(1850,9297969753449839763493),(1851,115461049885357062149365854),(1852,9298023806541174374463),(1853,1004407182790664358),(1854,103372455772001817831653464),(1855,34231312720860339258445751032113274921),(1856,1062978718233108643),(1857,7084387493899240202298),(1858,12214837302),(1859,846777897163530409),(1860,1144046262788341919),(1861,945858734049574475075058393182),(1862,1121515067961319577),(1863,911181903551996360530831671396),(1864,8855301946572114747451),(1865,103371643980144688172302390),(1866,103371643899063402742136920),(1867,846777347407683748),(1868,7379562422875380580415),(1869,9372062992111256789054),(1870,8486367067297953923135),(1871,115461271246285942704291899),(1872,927842140230459543),(1873,8486367065097252626491),(1874,12483272762),(1875,126455917625445),(1876,15436513382),(1877,1153060059783823553),(1878,1148556460156453057),(1879,139650057355389),(1880,5152326320066700285549632944062524),(1881,138553901613158),(1882,38387564200851425974476841),(1883,623994323835375601401323315324),(1884,1053947874310463552),(1885,1058450378587398298),(1886,128654940913765),(1887,115461271264300344905031774),(1888,9372081028500267327595),(1889,127008559980710),(1890,14094393464882962882654),(1891,1148554810352296126),(1892,1148554810351902895),(1893,572017632795746377),(1894,9371999958214516908136),(1895,13422796872),(1896,9445818463006825767088),(1897,14094177263506634342494),(1898,9372062987717371166783),(1899,1121502422705283236),(1900,138554572701808),(1901,16913399920),(1902,1121528811856789657),(1903,1144019870682701883),(1904,927846539149631651),(1905,1135017065582485575),(1906,2089263990565602016952584576827396),(1907,4685968450062046019646),(1908,911196413097193766978170208360),(1909,101167352037399),(1910,196819561537543),(1911,13208377722364716572713),(1912,14315177848892333588552),(1913,1139540462862434485),(1914,1441187619047669777),(1915,4371425195095725532393666776781342634942791686),(1916,9150512907099087233144),(1917,1153060607593382069),(1918,6288161064911564122943093981323323),(1919,767597786244073872459924201513),(1920,115459500160689885913268276),(1921,193520221224977),(1922,103366643802266),(1923,1139543212514050236),(1924,1612349146651205705),(1925,13134969048988400787492),(1926,15385093524711979917386),(1927,3925366737474835079510092910199989011526762500),(1928,9445872506752915439803),(1929,1896085266473869337),(1930,1724948480633790489),(1931,479136349876886212587577843496484547379204),(1932,693304457154453901099019993108),(1933,93698835389605563578744891),(1934,1153061708312797359),(1935,113261375897700),(1936,3800358077695053455401),(1937,7969853728537095381128),(1938,76171108344352201986490524),(1939,1080995317913796767),(1940,13208904645170453839910),(1941,93700384780965678747680823),(1942,767593555003750291345859493947),(1943,767595366990482119991082410043),(1944,767595368392479715489584840816),(1945,7464521003397973985507378178359354),(1946,138553900974181),(1947,16913317990),(1948,1144042963648503908),(1949,5152356019142626469386270804861022),(1950,4058752127208505548870),(1951,495453140528382025),(1952,102266661806138),(1953,101167216762901),(1954,1148554809076883639),(1955,5050773132073072317546843935146087),(1956,1080977171944816752),(1957,131957301846222),(1958,1148554808674230453),(1959,1135039063399309484),(1960,1144046254197366884),(1961,9372081028500267327591),(1962,819738698890780713),(1963,126455917813862),(1964,1153061707239137467),(1965,14130777953352280350745),(1966,1153060605445644453),(1967,911181903994965917928767979572),(1968,1053941276435390516),(1969,131953475846245),(1970,16107602032),(1971,15975173135897071099929),(1972,38387564200829984893755433),(1973,767599597861852779397077336086),(1974,136902687924377),(1975,810731500172943415),(1976,1153058409375260853),(1977,7084369463003761303576),(1978,1139547611097014425),(1979,13577871053491706593360),(1980,1148554809747972280),(1981,1080990367829262441),(1982,4685968426419324624922),(1983,210015244607591),(1984,13208364209916567019567),(1985,267897727131297790417200844082690896016707963490189316),(1986,1585317652275404831),(1987,1441187618913452049),(1988,1139516820879220884),(1989,1153058407294886057),(1990,1148554810351870127),(1991,103372529342778942411227224),(1992,1121528811856863385),(1993,16912957498),(1994,1612350796388425801),(1995,9445854480807251943593),(1996,279807698323495990642088534057),(1997,1121500773102297127),(1998,3468384238362692083737),(1999,55011733053075680842489915),(2000,886423103283045288725422334016),(2001,792336032412845175152186916905),(2002,16912924726),(2003,12885925952),(2004,14094370921041806483550),(2005,111225344864161882050142255),(2006,508966138702258249),(2007,12986931214640378028063),(2008,119988322720109106554781700),(2009,2292184664666115886695801392857120),(2010,1612349146718330947),(2011,33615797800456007090266513786885581535891198885892),(2012,4868357718849941172735587396681782),(2013,13208904694653712138340),(2014,72544183289042124896305216),(2015,628946084140262217374934302820),(2016,623994323983120696275337805948),(2017,1148554810351853737),(2018,1720514711739228260),(2019,855787295844139173),(2020,9298226471827102138524),(2021,130304208863397),(2022,103915929796773),(2023,1080992565644075062),(2024,11437274093764252966934),(2025,1080992565509857332),(2026,100067638550582),(2027,810740296265965623),(2028,111225344864161332093001769),(2029,7464521014882104927849273736601665),(2030,7464521016093318404939470550638657),(2031,7140002462433784981621373026418776),(2032,1121515067961434281),(2033,9187406390848056967318),(2034,7464421966380778095178809168371770),(2035,21103786545936685854403128440490344452),(2036,475425196851569623211933753402),(2037,6490816777526544183679680048988212),(2038,16913006656),(2039,11474739607242592477278),(2040,1139547607875961019),(2041,30226023524740091458338844),(2042,138550948175930),(2043,130304208838818),(2044,113261778682014),(2045,15704948842),(2046,111225344864161881983033385),(2047,16912678936),(2048,1121523314634326185),(2049,127558852665510),(2050,127558852665547),(2051,1044962120969027742),(2052,1121523313560445097),(2053,1139539913106489517),(2054,1139547609687924923),(2055,1139547610426122409),(2056,15571148962),(2057,1121523314298724505),(2058,1144046262451822692),(2059,8855491107653075984456),(2060,11437801064401698537525),(2061,11437801079798351298622),(2062,127558852403371),(2063,127558852796623),(2064,15532451278127773425686),(2065,1121528813937238199),(2066,864792295672914078),(2067,1121523314298626201),(2068,5111662454170573231070954434371678),(2069,4868357721268161746860063698231390),(2070,93700606277005850618298406),(2071,8855337977571915407418),(2072,102266662002746),(2073,140754200109225),(2074,13208904694653712138365),(2075,39881586408055685470601303701152653385),(2076,140754199847065),(2077,1544786355140821024),(2078,76171181937670413842841712),(2079,136902688022697),(2080,138555176853673),(2081,10200981528),(2082,12080840728),(2083,13423247432),(2084,6198790591647723200536),(2085,9150269673678358126647),(2086,855784545655677080),(2087,72544109502074627091406984),(2088,141304358969524),(2089,4868352778877179779426981237825672),(2090,864783495015604273),(2091,911181903994965917928767979624),(2092,1148554810352263390),(2093,1148554810352263352),(2094,623978001565815269944663613505),(2095,13614206093635862962250),(2096,83569595129889),(2097,111228554966928626138579008),(2098,7527113854721228750996),(2099,11806208975238779568157),(2100,1135044010866049207),(2101,1135043461243666541),(2102,136353267695774),(2103,6490866307219403400784975361441851),(2104,111225344864161332294328365),(2105,15384877325538365448218),(2106,34156213174257080894832713),(2107,2256096844148734419614324531424821272627960205018094682116),(2108,13208922725546103521386),(2109,140204713009345),(2110,13208769578963477258298),(2111,475423986818733682331839037460),(2112,626470204172389951060542136468),(2113,10330573033782376603668),(2114,77077876491556762013655195),(2115,96722920871109212194504764),(2116,93700237387198862721843259),(2117,1148518522038804630),(2118,12885426229),(2119,12886376512),(2120,12215287862),(2121,35901702239992659190927823656884683787388370075652),(2122,13614206068893830946841),(2123,1153058409308135593),(2124,1153061708514123951),(2125,1153061707239088311),(2126,16107118704)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2223197,get4 s2223197 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2223197 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32a61a686df0d5d 0xaf40cb8a0b1641 0x13b46bd80de9417 0x2f8a692c0a505ea) (w 0xd946474d7b85de 0x69c0fa509f84ca 0x28c6be41f58302 0x27d44e250a185ee)) (q (w 0x267a851c9cb137a 0x28c06d50a58cfe 0x13ac850803705ee 0x42860a0853685ef) (w 0x374791cf232049 0x136436d80a91506 0x4096170803d132e 0x1bc40a680e9025d))) (q (q (w 0x3ed41b080a90e22 0x2c6415482ad0c32 0x20ec0c68191032a 0x39c470689bb106a) (w 0x21e445c88f51d8a 0x1aea074c9cf0a2e 0x1d0c41a86bf1a8a 0x1c240749027204a)) (q (w 0x23d40e185b30dd6 0xb8428b88791172 0xa32074c9cf130e 0xd0c782831f17a2) (w 0x31d427c897501c2 0x1b4407485071a8b 0x1d24276871b0dbe 0x39042eb85d90a2e)))) (q (q (q (w 0x3512782c2e10b66 0x29c26a2c5070a2e 0x13644dd86db0152 0xba47b6899719ba) (w 0x2a426c84ce94e3 0xd848138a83132e 0x16cc28b86bf1d8a 0x3002853c8330f6e)) (q (w 0x429c4e78edb0da2 0x3a42258cc6a14f 0x35140b8817b051a 0x1b4436f87490b66) (w 0x1a642b7867f139a 0x429c276871b05d2 0x28c35484c681d3 0x3a42a983e719a2))) (q (q (w 0x15bc33f89cd1e0a 0x1c6c17487df0d32 0x3842074d0a709da 0x3db45ad899709b2) (w 0x273436880e91266 0x1a6438d856f0cfe 0xba428b85b309da 0xd847cd855a81d3)) (q (w 0x29c43dd87831406 0x1b444dd8e0b139e 0x1a6438d8b5b0ade 0x29c67b6899705d2) (w 0x29c26a2c5a11719 0xd0c5124a7189da 0x25d42fe85f5176e 0x1afc64086bb06c2))))) (q (q (q (q (w 0x3c161f884c6944b 0x334405186a9198e 0x20d43a19025214f 0x1b7c4e78987144a) (w 0x29c4276871b0da2 0x3a44e182e90a2e 0x3c8c06f40e99db6 0x7840f682a9079e)) (q (w 0x28c27688470d32 0x7b61748cd11802 0x36aa512c5a10d29 0x141c0a84a718006) (w 0x2abe3718aae82a3 0x32fa661c4ed1985 0x273c27486930dba 0x16a416583bd04de))) (q (q (w 0x3e744b34cbf865a 0x1e842648cdc9e47 0x35462ee8d50a04b 0x36c263811519b1) (w 0x1b6a06fc4ed01be 0x24fa66cc0b109ba 0x3a1c03050a98d06 0x42b628c8958a157)) (q (w 0x1e9c1b790211069 0x1342408222a043 0x12063cc879d0e22 0x42be4ea8f530d75) (w 0xa6a858c5a714ad 0xdbc4bf50b39dbe 0x17544d150b592b2 0x275285bc99f1352)))) (q (q (q (w 0x2f744b248bf917e 0x311476f8e8297bb 0x3a0e1b08319188b 0xc7c18c813b17b5) (w 0x42ee36e8d9ea173 0xc454a8155172d 0x24444bf892b10ee 0x42f626b8b6d1356)) (q (w 0x25944ea8bd30f69 0x42f285fc91d1316 0x42fc28289ab216a 0x42ec5f484ed0d0a) (w 0x1a541598a2f0a02 0x166434a82850b32 0xafc85e50bf8646 0x2564488897f216a))) (q (q (w 0x1a3c67650bd9356 0x2d646044ceda17e 0x13a42cc8ced0472 0x8ec2428ce499db) (w 0x30245ac81690466 0x2e5a242c4e90b32 0xafc01880b1152a 0x385c4cd8bd302aa)) (q (w 0x24dc4c5896513aa 0x24c04a4b97923a 0x1c8c378809d016a 0x362c6a583f90e12) (w 0x2c04482888d121e 0x2d3c37e8c4f17ee 0x20ec39587730e86 0x211428f88351072)))))) (q (q (q (q (q (w 0x135c13f8bd386de 0x142428584e909da 0x1414276888f12b2 0xa4a284c50512fe) (w 0x330c447815508aa 0x14244c68967123e 0x12145cb84ed09ae 0x135c27684e919da)) (q (w 0x166451785012176 0x42d478a86be88ab 0x26ac4ac891112fe 0x1664517850517d2) (w 0x121622a8c9505ea 0x3343b981c90541 0x1e2439388350776 0x2a5426e80b11592))) (q (q (w 0x27540aa836f1c2e 0x247449b898b12ca 0x325415982f5090a 0x42ec2cc8a2f08aa) (w 0x2c465542a18a02 0x266c0aa8cd90062 0x24dc4c589651352 0x32f43754455923a)) (q (w 0x142628290a4890b 0xacc17a84d708aa 0xa8482d8b7d1b5a 0x14042cc8a2f2176) (w 0x142e78a87a68543 0x2a564228b1d0bf1 0x142a5cbcf151089 0x1f32285c9d51c2e)))) (q (q (q (w 0x14144884cc3972e 0x14144bf4ce5923a 0x31846728cc31316 0x2b5c179903f0076) (w 0x28bc1508fc305e6 0xbcc56b8fa50b32 0x166452b84ed0542 0x16645c642a18542)) (q (w 0x2752661c2a1171b 0xb4c3384bd997b2 0x24444bf892b0ce3 0x24dc338898a99cb) (w 0x19c66728505123a 0x134c676c5fd1745 0x1c9c52884c90d76 0x2a442580970ce2))) (q (q (w 0xb8465b8a83036a 0xb2338c83d09ae 0x19c45a3802d836a 0x416c5178be917b2) (w 0x330c2cc8d5b15ae 0x3572150c2a105c2 0x142c4b24671a00a 0x554484450b9316)) (q (w 0x20d42a2884517b3 0x2b1c35d4cc38fa6 0x5545e98908958f 0x15142a1844d01f6) (w 0x1d245a784f709f2 0xfd456388331072 0x115466187430996 0x42f45f48fed111e))))) (q (q (q (q (w 0x247a07dcbe909ae 0x26344b389d50a3a 0x33a07dc4d701f6 0x1f4c395884f1e86) (w 0xb4c0aa80310a8a 0x24e4543891f133a 0x208c04b8ce4958f 0x2a0c0da80a91096)) (q (w 0x294435f8361196e 0x1f4c3e7872b0e86 0x15140aa8ffe97a7 0x2fa426b8ac717a6) (w 0x2b5c6ad884301f6 0x28bc1508c9520b6 0x3fb4342859904fe 0x3ee2cc8a2f15ae))) (q (q (w 0x19fc7694ac7971a 0x166451787cf14a2 0x3fb40458bd8971b 0x256a5e9cac9216a) (w 0x19fc26789130162 0x20d4661c74317b3 0x2b1c5c6854517a6 0x2b5c64a84d71ab6)) (q (w 0x2e362cc8a2f0542 0x387a285c50b1239 0x416c517850b171a 0x2b1c6ad859915ae) (w 0x2b1c28f87cc958f 0x166407d8c6120b6 0x3ee6ad88430076 0x26123e6cd3d0b81)))) (q (q (q (w 0xca46f043a18742 0x2b5e66c8912958f 0x9e2289c05b0a25 0x2d7a257c4af00be) (w 0x15ec7654b8d8a52 0x3186812878497a7 0x259c64ac60719a9 0x306441c4ce592ba)) (q (w 0x34f628b89589833 0x3e6a6a5c67f1351 0x174c6494d5b86c2 0x19bc2578dd49abb) (w 0x3786503855a895f 0xa4469181811e75 0x28c1f8880119a2 0x3c5681389bf05ea))) (q (q (w 0x37c01b8edd1d6d 0x28c17a90271e2a 0x266c71280df93aa 0x142c26d89d109b2) (w 0x23ba78ac9d50a3e 0x25944c589d50262 0x7060e081f88263 0x147c06f8f6d0261)) (q (w 0x27fa06fc50b13aa 0x169c372413186c2 0x357c40d41f98d32 0xbcc07d48ef87fe) (w 0x385c78a8e7c9abf 0x275404589a89e2b 0x37c78a4f3b9316 0xa5c79d88350e86))))))) (q (q (q (q (q (q (w 0x126c1fc89e281bf 0x1a5a78ac7a30e86 0x15cc78f41f983f2 0xbc2b785689e77) (w 0x1f0a7a1c8eb0012 0x15d478f4f9b89b2 0x1ef2802cf430f56 0x1e547b6902589ba)) (q (w 0x3d0c3d587970aee 0x401680287c30012 0x315a85dc5711e3d 0x3d0c3d590051e76) (w 0x2efc5c380dc98af 0x37626b80090052 0x34da5c3d0250756 0x2e1c4098e650fb2))) (q (q (w 0x204a3ecc0090f2e 0x1ef45f88bff1cfe 0x1e5c6f9860709ba 0x1eac8198c590012) (w 0x2e1e26b906d17f2 0x316c138817d1415 0x2ffc17a88131a1e 0x2cf43de85fd17e2)) (q (w 0x316462b853709ba 0x243ec87972066 0x135c8368bf90f56 0x2e1e0048cf3170e) (w 0x1f645c3868d0859 0x135c004802f0052 0x27ca3ecc64720da 0x1f647cd4b8785ea)))) (q (q (q (w 0x137406e87bc8fb3 0x41b426e87bd170e 0x3e447cd40dd8012 0x1ef43ec8f4920da) (w 0x3fe206ec0dd09ba 0x1f665df88eb1442 0x37a2557c4e9155d 0x2e1e004879714ea)) (q (w 0x27ca530c5a714c1 0x1b5c6fd88011b3a 0x2e7c69b4c578012 0x316600487d90052) (w 0x204c3ec8b971a1d 0x1ef462b8df3170e 0x2c4a3eccf1f18b2 0xe341574b878a2e))) (q (q (w 0x2efc7f18b9e98af 0x244f980090052 0x1e8424d47bd8f7a 0x1c1c3274c599a6a) (w 0x88c251865b0ca6 0x1f5440486c10206 0x1e8451b87a314a2 0x193e28f8587094a)) (q (w 0x40c2a4826718f9 0x2d945a782230cb6 0xfac57388371072 0x225c62c864f186e) (w 0x93c006801f0a3e 0x1e5c2c384a501ba 0xc400487d90016 0x11c40643eb8f7a))))) (q (q (q (q (w 0x1d0c3418cd918b6 0x193e4738009177e 0x3574603814b1589 0x31d42a48c250ca6) (w 0x193c3e287d31012 0x204c36c8f590f0e 0x1f1c28b85cd1ab2 0xfac6f9890311ce)) (q (w 0x3400f88eb0f7a 0x129429b80dd049e 0x2c01787970b0e 0x1e5200fc0090fb2) (w 0x24207801f2002 0x1ab42fe8f76803f 0x21cc40086d1167a 0x2d943e985430a02))) (q (q (w 0x145c66e87bb0e86 0x129429b80dd11ce 0x2c00f87ab0af6 0x3b2a1f5c0090fb2) (w 0x15ec1f58df30c0e 0x1f64005801f0f56 0x28844f9401f8012 0x133c2ac8a07101a)) (q (w 0x1aec62588350e86 0x93c0068bbf11d6 0x3ed428f800901ba 0x147c35d88351632) (w 0x167c808400d9be6 0x2c85d800c81bb 0x7c3e180dd0f56 0x1eac30380090fb2)))) (q (q (q (w 0x1f640058df301ba 0x3600f87c30012 0x361c21485eb08cd 0x34da127c02f0052) (w 0x35e469b43eb9a2a 0x93c1f584c503d6 0x20043688b3d0c7e 0x3429b87d91bf6)) (q (w 0x7c3e187970aaa 0x13a43e1400d8012 0x13a4006424f803e 0x10b2006c01f0f86) (w 0x343d5859f049e 0xbc014801f0f86 0x2cb2004c7d90012 0x1c62006c8230a52))) (q (q (w 0xd9c29580af20e6 0x2b4200fc0eb0292 0x27ac3594029832e 0x526004906c805f) (w 0x2652127c5ff1ff9 0x1aba1f5c9910b9a 0x13942a5442d86a6 0x8dc13d446782aa)) (q (w 0xe441c78cd707ba 0x1b3408a8bd6871f 0x36e208ac38f07ae 0xd3402881150da2) (w 0x45636882ef1952 0x1f3c3a48a5119f1 0x5b400e438f8fa2 0x2884541831f1086)))))) (q (q (q (q (q (w 0x255405480e105c2 0x1d2466c882309f2 0x146441a88330e86 0x3ea406e401d89ba) (w 0x2bfc35d89850ec2 0x1b444c686dd130e 0x33644aa40dd8dbe 0x1d0c274801d1fc2)) (q (w 0x30c44be80dd106a 0x261c4868519071e 0x1b7c368898d0dba 0x85c695401d8686) (w 0xcd407980770276 0xa3c3a780a50bd6 0xd0c1798da11d0e 0xcd66ca8d2a81bb))) (q (q (w 0xa3c082838f814a 0x3362262c343051a 0x1aec41a864f8e86 0x1b444c685191882) (w 0x137464f47198dbe 0x398c0c38fa9106a 0x17402d83a5014a 0x131417089550e32)) (q (w 0x7428080c501ba 0x2634486897f0a32 0x334436f86dd0da2 0xd0c19a401d8686) (w 0x1cc0388008866b 0xd0c668471980ea 0x361411881ea8ec3 0x1e1e1a186af0d62)))) (q (q (q (w 0x7ac11684bd0525 0xcd23cac3431b0a 0x1e54062805b0462 0x342c67384c68f2f) (w 0x1ec7a585671a66 0x1a3c85c83a91bee 0x4ec1708d1d0d1a 0x2bcc4c947ab863e)) (q (w 0xa3a3dec9151376 0xc7c09d87ab1a16 0x1b4436f83431a56 0x1e1c3ca80c50dba) (w 0x85c12b81f68f57 0xec0b581050bd6 0x1a2c274828d0e9e 0x8ac3b083430d1e))) (q (q (w 0x85e3c386dd0dbe 0x2ed458380a513d5 0x8ae1a1825702da 0x27ac2f580a507e5) (w 0x39c481b8b288f87 0x20f46048e091c2a 0x2fa4262868d150a 0x1b7c3b087c301ba)) (q (w 0x3142e586dd0da2 0x10c200ec787003a 0x37401c84c50d1a 0x1e1c3b0846b08d2) (w 0x2941098b0681bb 0x7406e80610bee 0xd0c3d582170456 0x1e5406287870dba))))) (q (q (q (q (w 0x1374589401d8f2e 0x85e170828e81bb 0x273a115c07b0751 0x17e47dc44c5978e) (w 0x3e842b885cd059a 0x1dcc58c8f2f1e5a 0x3a2c73888351fd2 0xb362aa84c51f7e)) (q (w 0xb32262c2ef14b9 0x297405284bd005e 0x2fa4668801d051e 0x3dc0af811c8ec3) (w 0x27ac052904f00f2 0x7435886b30d1a 0x57e177903f0072 0x1e1e0f584bd1b2d))) (q (q (w 0x1d8417782cd02be 0x745f4903f0e32 0x1b320afccd10aaa 0xb3611f86cb092a) (w 0x1ac40f584bd1af1 0x25ba0afc15f0da2 0x267a38cc9811f3e 0xe7c0a447618d06)) (q (w 0x24c4173895e8f2b 0x1eae2948e0e8f2f 0x1afa3e3c4db0a89 0x17223ecc6bb049a) (w 0x10240a44801842a 0x284a204c39d073e 0x1d64534480d82ca 0x28cc41147598a52)))) (q (q (q (w 0x162449b481394d2 0x16244954873936a 0x16244824897933e 0x1b6452448e79226) (w 0x25742fc891491d7 0x5224f9c9711306 0x7da314c62b0c52 0x13b4697803b0382)) (q (w 0x13c426341c18b4e 0x14a45ce88ae8c57 0x246c4d3896312ee 0x1cc0a44ac593a6) (w 0x36fc855407380ea 0x1ca03ac2eb17c6 0x1ce0c0807180e2 0x2ca61758af3851a))) (q (q (w 0x7c62ce827703e1 0x17cc2df8d3b1be9 0x6a40c0816f03e2 0x267a0f8c2eb00e2) (w 0x18044e545bf8cf6 0x2e7636f8a6c965b 0x7c4579c34d15e5 0x400c32041f185d6)) (q (w 0x344d34bbf8ace 0x1dc5e84bc793a6 0x301e1c2814897a3 0x21b21c2c3850631) (w 0x147c4db4015802a 0x312e40586589883 0x240a2fdc23b0bf5 0x2442400c6311002)))))))) (q (q (q (q (q (q (q (w 0x61a62cc91f001a 0x6e47614c5b8476 0x180448b41b98292 0x2f542b34c7d923e) (w 0x84c18f41b38366 0x446088815a97ab 0x18264fd0af137d 0x43e18d833b021e)) (q (w 0x150a233c4a508cd 0xe943574cf39016 0x34ce38f86da9a1f 0xea269bc8350115) (w 0xea618f83190276 0x288269dcecf1335 0x2c402b4d798152 0x26bc4ad83ff149e))) (q (q (w 0x26c44c889ad1226 0xdb465f8f1680af 0x1de437e87d31966 0x2c4c3df87430a0e) (w 0x22144d58be919b2 0x2c426e82b5118a 0x273c17e891f02aa 0x1a4c36f898d0dba)) (q (w 0x36dc4b385a909d2 0x13a434c903f12a2 0x305466e4a4f8b52 0x1e403d83a6982b) (w 0x361606c898c997f 0x345a6c3c2fb14b9 0x36866c886dd0a1e 0x37a6138858903a5)))) (q (q (q (w 0x132c268851710ed 0x2dbc0a1814890ef 0x11125b7c6c90d96 0x37ce2e185c908c6) (w 0x37de2e1848f0b8d 0xe8a06fc0df12c9 0xd2e71283410696 0xe541ac8f711be9)) (q (w 0x198432f834b0716 0x37d47b88e248697 0x2c821acc6610cbe 0x13a434d43a3940a) (w 0x26b44db87831322 0xd8433f8d191bea 0x188c33186610cbe 0x197e2f2861f0c42))) (q (q (w 0x37d47128a3b01bd 0x4d41a583590cbe 0x198433286210292 0x179431286230c3e) (w 0x1e411540df9772 0x182423a86528457 0x4cc158434b8ae2 0x124c3204359826a)) (q (w 0x26a23acaf51a1a 0x26e06680cf0122 0x1b9228ec4dd0a39 0x189634c86970b4a) (w 0x1dfa217c42f1bf9 0xc3c27f86418e76 0x11dc58d8cd48cbf 0x199638f8cdc8cc7))))) (q (q (q (q (w 0x2d8234dc0a914bd 0x3e7239dc0d91686 0x464737477f8a2e 0xf74129827a9477) (w 0x2af466c427b87ae 0x38265a18afe9bf7 0x119c0aa84f30a91 0x199633287ec9c1f)) (q (w 0x3c9c70ac4950a6d 0x1b44732c6cd0d96 0x32c0a580989cdf 0x3204cc2cf019a) (w 0x2d0c4674e7f8152 0x165406c4e8b91ae 0x27c16f828e81b3 0x2a9655286889d87))) (q (q (w 0x3b2e2e982010b75 0x2c478bc8a319b1 0x261c5a98c809e3f 0x2b761778adc96a7) (w 0x25f279dc1430a6d 0x165439d47478e8e 0x3d0e58d8b208e77 0xb0c5858abd1819)) (q (w 0x30646404f498162 0x1bc40fe86f29833 0x24c07887370e72 0x30d2078c30f061a) (w 0x1b7c1a68bef1476 0x1bce1aa8d0e83fb 0xc3a39bcbf30e31 0x150a39cc32901ce)))) (q (q (q (w 0x36251dc5451aee 0x35de6778d0f9016 0x323a37dc6fb08cd 0xda45788f4b9826) (w 0x16ec1838da29eef 0x201c40887f30dfa 0x5542ff824f1f66 0x12f4359430784e2)) (q (w 0xd9c1938dcc9f37 0x19fc4964dcd86ca 0x3ee670a86ca9f3f 0x43e2368003021d) (w 0x11b649885d51259 0xaac54981330221 0x1b341c881489527 0xd0c1c780589f7f))) (q (q (w 0x13e36c804e871f 0x18411a84e90ced 0x1abc08d86930a1e 0x24b233bc6dd0d5a) (w 0x7aa7f1c9210d06 0x1b2a7f4c6770be2 0x2f245044ff98286 0x14dc3178a0ca003)) (q (w 0x50c364462f8292 0x3e7448350058d96 0x1cda808cbeb127e 0x424462f90110d06) (w 0x19dc18486b106a2 0x3fa46cf8d171a5e 0x1b7434984d71eea 0x3dd634187188e6f)))))) (q (q (q (q (q (w 0x3fae49e8feb127d 0x25bc4298c7b1301 0x20ec37e8feb0d06 0x2b2417f82970566) (w 0x189c68d894698f7 0x9e480084af0bfa 0x241c4a090990b1e 0x367c341895117d6)) (q (w 0x29f468d892e9fd7 0x400425785fd0c4e 0x24a428b909904f2 0x3fac482892b1272) (w 0x29f468d89ac9fd7 0x400425785fd0c4e 0x214c4c8909904f2 0x17c47f58bf3136e))) (q (q (w 0x13b417f829709d2 0xc2435883510d26 0x3fa46cf86950cee 0x25b27f5c7370dba) (w 0x3d02800c97f06d2 0x31ec61d90a906d2 0x367c68b84ed1fd6 0x3fa435883510646)) (q (w 0x1a5439b86770612 0x245a1a8c6dd0d26 0x257c4b989311e92 0x1cde1bb89fe8cef) (w 0x14cc63a8c2513ed 0x1d0c3a48b4f0936 0x20e4132826b0f46 0xc42c788351066)))) (q (q (q (w 0x241c4a08f011eee 0x21544a1893d127e 0x1a0c49088d1112a 0x3c8c4c649f797d2) (w 0x2a3a63dc97b123e 0x25026d0c6dd1b42 0x1c7c6b24f018d06 0x1d844a14f238fda)) (q (w 0x3fae34189209fd3 0x169c79183ff1a9a 0x16647548fd506a2 0x3c844d64f2386a2) (w 0x24b44b7895b1302 0xd442cc85a71e46 0xd442d290471b42 0x24a454e892e9e43))) (q (q (w 0x40460578a909e47 0x26b44ad86351225 0x16642d3892d1322 0x1a0c812c3510b4a) (w 0x40dc31a8906a06f 0xd442d290251e02 0xd4481285a71fd6 0x166475390251faa)) (q (w 0x3672753d02506a2 0x3a9e7538f018dba 0x409675386dd17e1 0x3a9c5cf85171e41) (w 0xd442d385a5007a 0x3a9c5cf8fe9204a 0xd442d385a5007a 0x1b746ce90469d4f))))) (q (q (q (q (w 0x2a72790c3510b4a 0x2b22812c3ff1996 0x1d0c41a89f71876 0x241a4fbc4d91a9e) (w 0x27dc70250378d06 0x1b747538c010b4a 0xd442d38f211e02 0x1e0428a8f3c93ef)) (q (w 0xffc802839f0bfa 0x3cf626f90448f03 0x33c06680912021 0xc416981550df2) (w 0x1a0c4908855127e 0x3fca048c3ff0ab6 0xecc24f826504d6 0x7c0aa8c75082e))) (q (q (w 0x24b44c08031059e 0x370c8228091128a 0x28dc50187310dfa 0x1edc3dd87bf0e92) (w 0x14541b08f3d153a 0x11c43168a090d96 0x2a3c19187810c5e 0x16942b783ff13ee)) (q (w 0x3c0436e8ea71802 0xd442d385991e42 0x3c041a885991d52 0x3d02048cf011fd2) (w 0x3684048896f1e02 0x996272890a8123 0x2bda048ca750121 0x14dc1668a530922)))) (q (q (q (w 0x216c3188b2f0286 0x127e21c8d8e86a3 0x522316c5191735 0x266a31cc6370c72) (w 0x27344c5891d08ce 0x31e4608890488cf 0x24fc16989208dbb 0xb3c16589268f03)) (q (w 0x412448347818f02 0x25124fbc781121a 0x252449f894b1796 0x62c7e68f5c94a7) (w 0xa61b78028951f 0x24fc49089511892 0x9740df4d8f8aaa 0xc841a380f29b43))) (q (q (w 0x3c9c31f825b1972 0xe5c84d86cb092a 0x23cc1c3831c84b7 0x747f4431d8da2) (w 0x15245a48b0a8c7f 0x18f41cd81489b87 0x3caa31ec6cd1586 0x2892753c9171bf6)) (q (w 0x32841d74f0185fa 0x277617989dc875f 0x328602e83a51de5 0x335a790c2e716b5) (w 0x335e1ee83d5026a 0x4dc54582330311 0x13b417e8b5a826f 0x24fc1b789508313))))))) (q (q (q (q (q (q (w 0x168417381368467 0x946128827c826f 0x9f654583cb1ba1 0x393c1e5c67f1e71) (w 0x3cf60a985489c9f 0x13a40e0807b0cdd 0xbe443186e304ee 0x13a4312466f8b4e)) (q (w 0x81c28d8c748c4b 0x1e743af8711009a 0x13b434b42078f32 0x14dc2468a148a37) (w 0xd4480283990372 0x6e6318885b165e 0x2e7a1ccc0a1005d 0xf44d289b101d2))) (q (q (w 0x3a64a590270312 0x3a23afc355051d 0x144461a40e99c62 0x7ac356479d8d62) (w 0xd163ce834513f6 0x13bc85384ef0e35 0x2734597cf6510c7 0x3d7641986be986b)) (q (w 0x3d8a61ace1d1869 0x1a644d885af03da 0x3a461a84ed05d2 0x399e0518e6681d3) (w 0x1825cfc03d173d 0x27740054f639a4a 0x3a461a80a3173e 0x37dc222400b9eca)))) (q (q (q (w 0x7ac2f68e81041a 0x35b40f540e98a1e 0x28c02882ed1b56 0x30d61298dc685db) (w 0x35b61a681f10d5d 0x2692400c8311001 0x8b419a4e818a2e 0x23fa08cc11903d6)) (q (w 0x266a19ac1490c66 0x25aa47fc60717a6 0x30d41eb426584ca 0x3d2448e4bd387ba) (w 0x27544bc8965126e 0x40461388f76986b 0x268449789151306 0x21da822c9bb12e2))) (q (q (w 0x41bc4b548778e86 0x25f45898956a093 0xb0c4aa4b13921e 0x223e447890d124e) (w 0x41b617786d904f5 0x1dcc3a18a9d13e5 0x2a74058890ea0df 0x3a4e74a8e93099e)) (q (w 0x14145c3c4dd170d 0x243c4ab897d1d2b 0x2b544c55073931e 0x2b84581897c95ab) (w 0x42ae36c8a40a133 0x42be4c581551239 0x1b3431b83910011 0x2636c8b690d92))))) (q (q (q (q (w 0x2682119c2331275 0x2462364c92b1ed2 0x3a7c72c4b698016 0x137c5c64e598d76) (w 0x26fc4d4899b123a 0x42ba7b4c9cd13aa 0x129467785490a0a 0x181c69c50bb8a2e)) (q (w 0x34e64d289a1131e 0x26aa64fce17193d 0x145c4d44d399a72 0x1dc29b8deca17b) (w 0x2d0c5704ded80f6 0x2414608890aa17f 0x3382860c919121a 0x18c42e04ce185a6))) (q (q (w 0x420e26e9082a187 0x2002862c4e30661 0x16243f848018c62 0x421609e90848fe3) (w 0x452859c2972165 0x2e5c28e41158122 0x39be0488e6e8a3b 0x27526e1c4dd1b85)) (q (w 0x223c22a48ff91fe 0x313626c8c4c88ab 0x2732776ceed1f05 0x1b443654f83894a) (w 0x38267048ae0a18f 0x32bc3888d511661 0x16241388a9b0202 0x2d161b98b44a193)))) (q (q (q (w 0x5446d185df1fcd 0x1bf45848f330cb6 0x20ec58c8b65169e 0x1aec41a88371072) (w 0x9c41d5885d113a 0x25d430389250b12 0x432e3688ff49fcf 0x39364b78e4d12de)) (q (w 0x143638887cb0a19 0xa23e5c5191cb1 0x1ec6e440298592 0xdc27785a9209e) (w 0x63417e897120fa 0x25d4303896f0e66 0x2443e588351632 0x37264b8897b12da))) (q (q (w 0x3e4c6e486d10a35 0x2447fa504f85fa 0x433e2768698a19b 0x254a6c3c4ef1b0d) (w 0x249462f8f9905c2 0x25cc2ff896f0b9a 0x2acc62f50d192d2 0x2c245f250d38db2)) (q (w 0x372432a89250bbe 0x53424e890b164e 0x15142a1815502a6 0x128c42e88d9113a) (w 0x25c44bd86070ae2 0x3ed47d850d592d2 0x196c5f287090db6 0x9c45848c8d0bbe)))))) (q (q (q (q (q (w 0x22746e489251e66 0x128c3a1885d11b2 0x435428389690ae2 0x20dc5b28839169e) (w 0x181c35d88351632 0x3a944bc897b0a32 0x3ec64b7897512e2 0x41f45808db712a5)) (q (w 0x25a47d8890b1fce 0x20d458c877312de 0x25c44ba86070d76 0x31a2580c97b0a32) (w 0x25ac2748a411f2e 0x2fd44b985cd15c2 0x2c645b28b010dbe 0x146435d8835106e))) (q (q (w 0x25d4303896f0ae2 0x25ec4b88ea512f2 0x3ec626e890a9603 0x1eb402680e50089) (w 0x3ed427b84f9087a 0x173432d849d0a7e 0x3ccc1388b090bbe 0x128c7d88dc9124a)) (q (w 0x20dc58c874916ca 0x25a43e588351066 0x15c442e88d9113a 0x14644ba860712de) (w 0x25c475289791602 0x3e5c4b547cb92f6 0x2d942e68c6915c2 0x20d441b89731632)))) (q (q (q (w 0x1aec36f8a4117ea 0x2c0426b85190f96 0x25d4303896f0ae2 0x25c4752897912f6) (w 0x1f2e4b790cd12da 0x25ba580c2e703f1 0x31844b64c69a19a 0x25d40f7890b124a)) (q (w 0x37264b887cb18d2 0x25ac2748ab31e81 0x25bc3e586d91b92 0x1e745388d149b93) (w 0x25bc17f8ff514e3 0x13a434b90d10182 0x2adc7a04ea592ea 0x13a44b8896f1d4a))) (q (q (w 0x25bc3e590cb1b92 0x25bc86587ca9b93 0x3a9438d8f409d4b 0x25bc2748dc91216) (w 0x13b4630890a9b93 0x25ac2d78e4d0d26 0x25b44b889751b92 0x33726e4c9250f96)) (q (w 0x372237fc5170dfe 0x41ec7fa4c6998d2 0x2e4c81985171a92 0x25b44b786d903de) (w 0x1b2a6a4cc690f96 0x1de483e85fd0262 0x13443dd87bf1406 0x25c473483ff09be))))) (q (q (q (q (w 0x254c827890b057e 0x40cc4b58d4912d2 0x25bc86587cb18d2 0x1b5c69741318f96) (w 0xc8c5e7893c9a5f 0xe343ce8a7112d2 0x19fc365897906c2 0x1efc2fe89730dfa)) (q (w 0x145c66e8d1b14ca 0x15d44b690391216 0x34bc4ba8db712d6 0x1f2c63481312196) (w 0x3372098c97112de 0x141437f47cb9692 0xcde276833692e3 0x3542014c6070051))) (q (q (w 0x3edc32e860f0e22 0x31a62c384a5164e 0x23a292c5251f5d 0x242c13281551a6a) (w 0x129420781310312 0x136469a408f8a46 0x103c2c38fe5100a 0x23e047896f0c1a)) (q (w 0x148e4a9808b12d9 0x25bc0a28b3f1e81 0x148c174851f0a92 0x4c40c484ed007a) (w 0x147c2a44d2f881e 0x1364697890b02aa 0x20144078a51169e 0x1a840464d2f894a)))) (q (q (q (w 0x11e44158b4d0502 0x1cc439a86fd019e 0xb4c018827102aa 0x31a42408bb28503) (w 0x1f6c3d48525082e 0x2cc4018860f0502 0x2274492902f1fca 0x103c323885d11b2)) (q (w 0x6b44b94281894a 0xb9c528905311ae 0x2e5c2a489530f9e 0x55414085a10a3e) (w 0x4c4485803b04ca 0x129420783ab0c8e 0xee2140cd2f011e 0x1acc1b9814d0646))) (q (q (w 0x3004372896f18d2 0x1f6c52886fd0a46 0x217446c889d0f9e 0x23c1d586b70a02) (w 0x249459885cb04e2 0x6248178d2f094a 0x103c32381310502 0x2274634896e8503)) (q (w 0x1492240c85d11b2 0x34bc140848109b2 0xdb2047c4a5011e 0xa0654d878d0ee6) (w 0x2a7c04581930a19 0x1e343c4877314a2 0x27840c98aac8903 0xed429e832d0e0e))))))))) (q (q (q (q (q (q (q (q (w 0x236444e84810776 0x2494138869d10ba 0x25ba240c1310312 0x20dc5b2865b0b12) (w 0x120424e860d1472 0x254c62282710502 0x409c1748925127a 0xacc1d586b70312)) (q (w 0x317a140c1311086 0x1206098884305c2 0x254a286cba30995 0xa044858b970902) (w 0x167c27486930dca 0x4c41d5808f12d6 0x25b2047c6b70c8e 0x9244bc82818a0a))) (q (q (w 0x25a409882f90b42 0x29ec3d04481811e 0x148e300896d0a32 0x174c41c8b4f07dd) (w 0xf7c74588d70b9a 0xc42918c37082e 0x25ac8178265094a 0x2494323885d11b2)) (q (w 0x14045f789730902 0x2fc4485896d0a32 0x25a414089790dbe 0x13a45fc43df811e) (w 0x25e436f83df07df 0x4c404789690502 0x328c38d890a811f 0x434c4b483511ab2)))) (q (q (q (w 0x1a4c4b785a1124a 0x25ac28085170c8e 0x14144bc86d107de 0x2cc2140c13112da) (w 0xb9c51243df8b2a 0x254c5b283df124a 0x5542a48dc30faa 0x120626c84a50262)) (q (w 0x12044b4805118bd 0x25ac14084ed1216 0x1ab42e5851707de 0x25b428289790da2) (w 0x25b2140c5010262 0x140c4b644818a0e 0xa044bd8481011e 0x4c41509030811f))) (q (q (w 0x23c4ba809112f2 0xa066828a20811f 0xb8401684818552 0x1aa40c18d6e8a47) (w 0xb41478291079e 0x2c5229ec071097a 0x148c09846a185a6 0xb840da8480913b)) (q (w 0x28c29e84c68903 0x4c444e84ed1802 0xf440ae453d85c2 0x36c6928b3f0176) (w 0x30040518cd1007a 0xb84421818909da 0x2a2c13e807c8177 0x21242d090971ba2))))) (q (q (q (q (w 0xa3c14882390902 0x210c05d803b01f6 0x14f425f813105c2 0x254c5cb896887a3) (w 0x1b7c7c9453d92f6 0x1bea29ec3d10a7a 0x25e44b48271185a 0x165429e86d10db2)) (q (w 0x3ec4ba890b011e 0x14f6098884312d6 0x21264b68b8712d1 0x227604781311a22) (w 0x29445f08ced15cd 0x147c3e987cf0e86 0x168444e897b110e 0x254c047853d124a))) (q (q (w 0x1294132890b07a2 0x210c4b580fb12ea 0x2f4c14a453d8262 0x25e40a28097069a) (w 0x1cc433f80cd0196 0x3ec4b68cd90f7e 0xf444a982c312de 0x25ac51289250062)) (q (w 0x25b2065c1311086 0x32c4244295970e 0x210c132853d1cd2 0xf444a9808f0262) (w 0x23c14a40cb9216 0x25a41e889531216 0x2e7a047c0cb05de 0x9960c480cba04e)))) (q (q (q (w 0x317c09883d1011e 0x216c1c68350811f 0x167c59d8bf88263 0xf461748840852b) (w 0x14be29783730d7d 0x238a29ecb470551 0x11662a1854508b2 0x3ca420c1830525)) (q (w 0x175448941398272 0x44456d4849922e 0xd26371834904ea 0x11ba443cb591aa9) (w 0x12ac26084c31c6e 0x2b8c1df8e2b0782 0x1b8c7288349110e 0xefe1c4838b0292))) (q (q (w 0x336a255c4b11289 0x12c605184ed1a4a 0xe261c4838b0291 0x130e4ca85d51321) (w 0xf066df83c10ce5 0x169c01e84b11c49 0x146c8678edd0dc6 0x1a7483588890d3a)) (q (w 0x19cc17a8d188ce7 0x19ce342869d20d6 0x22242cc8a2f1a31 0x22762fe800c910f) (w 0x3ae2471cb1d1459 0x242e0488bdd1852 0x3892492c2e101f5 0x17544dc493d8122)))))) (q (q (q (q (q (w 0x9fc68c45d5935a 0x25ce34084aa92db 0x222433c906b124a 0x6bc2b549798d3a) (w 0x28bc485497b8b3a 0x16644bc896d0956 0x222434e867920d6 0x18f42438b6e9217)) (q (w 0x242c4244a398dae 0x23c4b684ab1456 0x172c36b866d1472 0x1a7433c906b0b32) (w 0x193c3e9490b9112 0x1a744bc8bdd11be 0x19e41f7906a92db 0x25b485b4adb8d3a))) (q (q (w 0x1a7456d84c309ca 0x25b634e88bf1092 0x41ac2cc8a2b1a31 0x25b4444869d0cf2) (w 0x16642e5866d0932 0x242c444867920d6 0xbd44b9466d8d3a 0x41ac4448599219e)) (q (w 0x21224b6c69d0cf2 0x25e45ee896d172e 0x1b8c75c890b117e 0x1a7433c906b0cda) (w 0x3174424466d9112 0x3ec15982f50d3e 0xdbc35e883b0dfa 0x19e4835897917ba)))) (q (q (q (w 0x1a744448627117e 0x19b668c866d0bfa 0x41ac33688871d71 0x1754336c69d0cf2) (w 0x1a7e28b90b68bab 0x2a742ea48878d3a 0x169c5cf490b910e 0xcde3718c01066e)) (q (w 0x65c5ee83bf196d 0x169c2ad846d031a 0xffc17785cb0ade 0x41ac20783370baa) (w 0xefe444869d0cf2 0x3de445f8e4f0d75 0x1d0c5018835077e 0x221c336890b0f76))) (q (q (w 0x1a7433c906b05de 0x103c19b884909be 0x222434e867920d6 0x130c2748cfa877f) (w 0x41ac44482ef077e 0xefe68c869d0cf2 0xf2336c67f135d 0x55442484b103da)) (q (w 0x12ac17090b712e2 0x3ae434e84d90d02 0x7b62ea840f077e 0x1e9c2368fc3117d) (w 0x12ac50188351a9a 0x1f0434087bb0e86 0x3ae444484d90d3e 0x2f742ea83ff077e))))) (q (q (q (q (w 0x21220f6c69d03da 0x7b485b446d8ce6 0x1a7483441ed8d3a 0x175616f8cce8957) (w 0x7b634e81ed1be9 0x14ae29580af099d 0x2f742d284e90955 0xefc75c88bf172e)) (q (w 0x22240f684c31b5a 0x11b434e867920d6 0x7b634e867920d6 0x2a0c0c680a91999) (w 0xefe4e0856f196e 0x3d1400d84952141 0x1664766846d94e6 0x3a148118aaf0ade))) (q (q (w 0x130e5a18cd48957 0x37e455546739606 0x84c5078ee10292 0x84610880711a4e) (w 0x24ea34fc5a1159d 0x1e9e7aa89070586 0x1952424c5af1ee1 0x260472388cb0f26)) (q (w 0x18d44904887925a 0x222649d8941120e 0x363a45fc0911e69 0x24fc4a3893b1fae) (w 0x242e08581389197 0x27f2465c6b71195 0x18d44a0496d940a 0x24844a38973920e)))) (q (q (q (w 0x1b4466449799276 0x16944a58eb512a2 0x13a44a286990d2e 0x251c17f893f12f2) (w 0x25424bcc9211276 0x241c49d893f172e 0x28ae2528dc2940b 0x250c4a5851702aa)) (q (w 0x210c4a08a0520b6 0x25e449d893f120e 0x28166c4897985fe 0x255256dc18d2165) (w 0x2b9e491895701b2 0x2cee1ff84df17c1 0x25fa3f4c7e91929 0x14b454b4b3f8a2e))) (q (q (w 0x127c27e84f701de 0x1c441bf8cac89fb 0x2f4c146452d8a5e 0x18046944a97869a) (w 0x2e8e7a989be969b 0x26fc4e685ff138d 0x2ecc2ff8de49767 0x167c5d9866d0b3e)) (q (w 0x17fc4ca4bd39db6 0x17fc3364bdd9326 0x2f846f28bb297c3 0x27025f0cedb1766) (w 0xbd42584bef9afe 0x3b3a5fcc03d0963 0x9c45fc84650df6 0x374a616c5091f4e))))))) (q (q (q (q (q (q (w 0x5ec2838503196a 0x11e42338da30a76 0x2d3c37e9029123a 0x204425886ef0f46) (w 0x12941ef8809101e 0x26a44da899b1316 0xf4616888111fa 0x3e7c49b417b9c82)) (q (w 0x18140bdc17b08cf 0x2f845e985a10ade 0x271a23ccedb1c4a 0x11e623c853b8cda) (w 0xaa336c67f2029 0x11a015c0470902 0x1d0c36d8bd90152 0x14145f98b1f0fa6))) (q (q (w 0x1394060867f1a32 0x244a023cedb214a 0x19b4023867f03de 0x11e5e98ecf08f2) (w 0xac336ccd912c9 0x26d43a18683129e 0x31fa015c1ef123a 0x2f6627285170206)) (q (w 0x23044408c2d9aba 0x7bc48e893711fa 0x3e0c01587d31012 0x266c76086030c0a) (w 0x15bc02389a9139a 0x11e45f085a117a6 0x1f4c61640478a76 0x3e3c3dd874316ca)))) (q (q (q (w 0x1a0c6238b9f123e 0x15bc2528be909b2 0x26ac4808885118a 0x168449c86050c06) (w 0x2fbc80a859f133a 0x44223cc9c9139e 0x14ee5498a970716 0x263436f82e51c06)) (q (w 0x273c49c80c11ab2 0x290c2588e029527 0x145c5494a9789da 0x26ac54b891f1527) (w 0x26742d0803d008e 0x273c5f790150b3e 0x9c437d447988f2 0x2f4e3418fd2952f))) (q (q (w 0x16bc57bcaf700e1 0x401478e81490922 0x2e9a5f0cb3d0da2 0x13a455b4c2d8d06) (w 0x1b445f0859f185a 0x26c261bc0470bfa 0x31764d689af0bfe 0x3d9c3df4c5f8b3e)) (q (w 0x317c5f04c7f99ba 0x2f8602385fd186e 0x298a616cc2d18b9 0x40944dd48a7914e) (w 0x2bc29c4c37932e 0x31d456f8b27195b 0x1f543ed874916ca 0x24540aa87bd0fa2))))) (q (q (q (q (w 0x23b445889a11306 0x30dc5ee902510e2 0x6340f08db50896 0x30b46d585cb114e) (w 0x1684173869709ae 0x14542b78be11f16 0xe5c0478b3d071a 0x3c740a48471218e)) (q (w 0x17f402386d1200a 0x11e402386d11802 0x229e11b8cd683c3 0x1ac4357906d05de) (w 0x1bcc3ab82cd17ae 0x1bce03d86d1003a 0x1d5e0f58003114d 0x229e66c8abd13fd))) (q (q (w 0x23b64a189071276 0x17f486383610d06 0x3a9a55ecfeb0f4e 0x24c44d1895f056e) (w 0x37ec80d4bd79292 0x2af44cf891312b6 0x2af62fe90c706c2 0x7842d085370de6)) (q (w 0x431c3689005167a 0x2f8602384790bfa 0x1bf458f8aa10769 0xf7c4078811169e) (w 0x146c49f82b304e2 0x1294368868303de 0x2cf428a8feb0b9a 0x3af42fe90c706c2)))) (q (q (q (w 0x11c23c85a117c2 0x40c6128ff29543 0x1c7c5a78d5d0a42 0x13643ba877716ca) (w 0x6342b64c37894a 0x181415b8c370536 0x2a844d7892d128a 0x14dc238849106c2)) (q (w 0x401459e85150b42 0x11e42fe90c70da2 0x784848856f008e 0x7845f08b9f1fd2) (w 0x1bca550c59f0b42 0x2ddc66c46f3973e 0x252c5f0c96116ef 0x2a8461bcb69134a))) (q (q (w 0x2cf429b86f3208e 0x431c1b086d1200a 0x78402385fd08f2 0x265a379c59f0b42) (w 0x17fc7ef4aa197ba 0x17fc4c14bdd8f7a 0xf7a65ac987130a 0x2f844d24cc996ca)) (q (w 0x1a0c62f4be196d2 0x1ddc38f8d65132a 0xd845f085ff0a2a 0xeac11f801d174e) (w 0x1b448028b3d0a6e 0x17f423c90c703c2 0x24c262fc6f3008e 0x3a9c62f89fd2072)))))) (q (q (q (q (q (w 0x17fc4d1895f056a 0x8fc00e8ba717c2 0x78486383610756 0x401459e85370de6) (w 0x11e42fe80470da2 0x2f0c5f8891698bf 0x17f436890c706c2 0x32d40f085ff12be)) (q (w 0x11e402386f318be 0x26546c3891699db 0x34964d18d6519b2 0x14465490390ead) (w 0x456368811505e6 0x1ddc4af871f1a49 0x2e9c5f08ced0bfe 0x145462f8cb5022a))) (q (q (w 0x11e48638361167a 0x1bcc0f080470bfa 0x33b65f8891498bf 0x33b2692c9a119b2) (w 0x34943df87791786 0x431c1b08115174e 0x257423c85fd0da2 0x1bcc62f804703c2)) (q (w 0x8fc00e8c2c98bf 0x401459e853718be 0x17f423c90c70da2 0x78637981e1008e) (w 0x11e64d185192055 0x1bce4d286011345 0x9ac2968151184d 0x311a135c51909ca)))) (q (q (q (w 0x11e4258852d8d06 0x167c35b9015007a 0x78473885a10756 0x309e655882288f3) (w 0x9ae3e9883504d5 0x1a0c0eb8ab5188d 0x58c1358f1502ee 0x21e480a85550ade)) (q (w 0x2a414b85190d6e 0x2bc03487530156 0xb4c2728155184e 0x24cc2cf90170062) (w 0x2da43798e710b42 0x180445c861511ea 0x1a60f084790c2e 0x20ac04d832d0dd5))) (q (q (w 0x1e3c1358151184a 0x2a04377872f169e 0x1c4439080690eb6 0x185430b8c27015e) (w 0xc447a88791172 0x14642d0893305a6 0x167c80b84e50de6 0x18045b481551ce2)) (q (w 0x2582034c1e108f2 0x18045b48069172e 0x3d22034c1e108f2 0xd845f0409b89be) (w 0x25d400e8ff1188e 0x139428c89611e92 0x1a461e85a11266 0x405c35b80470de6))))) (q (q (q (q (w 0x58e0f08e710b3e 0x5de172853b0a59 0x405436f8bf102c6 0x11c0348c3d0b42) (w 0x58e0f08e710d6e 0x747f8836117ad 0x5dc36f8bf10cee 0x58c300852909be)) (q (w 0x405c35b90150b42 0x1b7c5f886f30b3e 0x39c40238069187a 0x31f45b4416383c2) (w 0x30f436f8bf102c6 0x11c0f086b700d2 0xd847f88676808f 0x29fc3798be91d4e))) (q (q (w 0x135c12482fb0566 0x257c35b8e710d26 0x180402386df1492 0x311c3418c3e80d3) (w 0x1adc02390cf05ea 0x7865cb895e82ef 0x180461e8ae9187d 0x11e6341901484d7)) (q (w 0x13a441e852d988e 0x784379851904d6 0x30f435b817718fa 0x1a7c023860100d2) (w 0x30f40bb8c7d03c2 0x39c435b85fd00d2 0x19fc61f40698c02 0x1a63008069138e)))) (q (q (q (w 0x5de5a28a330a65 0x59a0f0c0691c39 0x24cc0c681ff02e6 0x373c51086ed0dd6) (w 0x2ac1fc871113c2 0x204c3a181770152 0x20d441d85070a06 0xda45788b53202e)) (q (w 0x20f404784d709d2 0x23d443c88b9003a 0x270c30a861716d2 0x11c28c8a4b187a) (w 0x7844e686f31ce2 0x3d6c578416780d2 0x1adc0b3852c82e7 0x1a426e8b6882cf))) (q (q (w 0x25d41b08ff083ff 0xacc6238c0d1786 0x2e5c61e8249173a 0x14a426787bf0ef2) (w 0x59c4b081ff0162 0x2da40f089cd0de6 0x1a602386b700d2 0x26ec2748c7f132d)) (q (w 0xa8c4c3808f0ad6 0x2f84248838d072e 0x26945b4894b0a6e 0xd8459e8695200a) (w 0x59e3688693218e 0x3dc40f0c2cd0a6d 0x40140b38b9d003a 0x11c76d86d1167a)))))))) (q (q (q (q (q (q (w 0x59e03489cf0bfa 0x33fa0ffc67f18b9 0xbe44ae892f1bf6 0xacc86383611496) (w 0x2f72135c9151342 0x38b43c88b4f09d2 0x431c1b08b3d0a2a 0x9ac65a869309ae)) (q (w 0x7fc5d986d10d2a 0x59c5f785fd008e 0x2ddc4ae453380d2 0x1b445d3853304b6) (w 0x7fc5d990c706c2 0x59c5f789a10bfa 0x782299c91500d2 0x9ac299801d05c2))) (q (q (w 0x17f459e8695200a 0x7fc0238bb30da2 0x13b4034816717de 0x2ecc02386d10d26) (w 0x1a40b38bef03fe 0x9ae276869283c3 0x7fc0238bb30da2 0x14ce034816717de)) (q (w 0x306c6308dc30f2d 0x11c36886951542 0x7fc5d98b3d0a2a 0xe844d189170bfa) (w 0x2fbc0f085ff0a66 0x1a4c274816700d2 0x7fc5d980470da2 0x18060b3806917de)))) (q (q (q (w 0x2e7452582f917ad 0x11c36886950c02 0x7fc5d990c706c2 0x17fc0348bef0bfa) (w 0x786299816703c2 0x2c520ffc6d10d25 0x2542299c417147a 0x1806034847988f2)) (q (w 0x389233bc6df1bf9 0x26dc379c8eb157a 0x1a4023827f0d06 0x26dc53789448e43) (w 0x1bce53786f28ea7 0x1bcc4a88b9d1c89 0x1a402387210ea6 0x1c8617d90ce8de7))) (q (q (w 0x37f2379c0470de6 0x1bcc68882f90492 0x1bce0f08069008e 0x259c3cbcbe91b85) (w 0x247c0aa869f11d7 0x26340f085fd0312 0x26740b384a50de6 0x5543cb4a3d80d2)) (q (w 0x11e2524c167094a 0x259c524891f0962 0x28f401e86f3131a 0x433a23cc069133a) (w 0x6342994a4985d2 0x2a4c4db453387ea 0x18047b886e51356 0x28f423c8a49123e))))) (q (q (q (q (w 0x1bcc0348047133a 0x1594299856688f3 0x17f401882d30b2a 0x139425281e1008e) (w 0x145c286453382ce 0x15243e987431256 0x554299892b0a2e 0x17f402381e10d3e)) (q (w 0x14ce2728167094a 0x52415184910ad5 0x1b441ce81430d2a 0x3892300cb3d218e) (w 0x16544c2860502f6 0x5ee0b386f3124e 0x42ec2e78cc90fa9 0x2414488891d09b2))) (q (q (w 0x12940bd8533122e 0x1804524869f02ce 0x17f402381e108f2 0x4a424f417b8de6) (w 0x13dc647814f0666 0x1d2437e86a309f2 0x15143e887db1052 0xb4c28b85cf0a0a)) (q (w 0x181426e815504e2 0x243c494898f1336 0x25f4452886511c2 0x1a7c300817b132a) (w 0x59c02385fd1492 0x4a623c86f303c2 0x431c0a1901f0a6d 0x1a044a14143967a)))) (q (q (q (w 0x42ea0a7c189173e 0xafc242417b89b2 0x330c3e943338162 0x41cc26c851702f6) (w 0x1bcc23c81290286 0x17f4023816703c2 0x42bc5154485a14a 0x266c4b290bd123a)) (q (w 0x7840a184850a67 0x11e409485fd008e 0x1432242c1670de6 0x141467787d30e86) (w 0x12140a784d90a2e 0x59c0f08129008e 0x2e7c4a0414f8bfa 0x4a40a786810312))) (q (q (w 0x433a094c48503c2 0x4a40a7ce1b05ea 0x78423c8143090a 0x3c2a094c5fd008e) (w 0xccc21883bd044a 0x12643ef87790dfa 0x1edc3df85070a06 0x33645c38dc304e2)) (q (w 0x2474857893710e6 0x253c813903f1a3a 0x26d447e88c11102 0x262c42182b309d2) (w 0x1b644da89650d06 0x7840948e4107de 0x26a403489d5008e 0x59c4e38603217a)))))) (q (q (q (q (w 0x247c26e8c7a82cf 0x2e74813801d044b 0x2fa480a868312a2 0x4a40f08069008e) (w 0x11c0f081670286 0xb8429641438bfa 0x50c0f081291086 0x11e62048dd082cf)) (q (w 0x180442182e11c35 0x11c2fe814302ce 0x34320a1c12903c2 0x11e0f080470bfa) (w 0x267c4898b8712b5 0x11c0a185090cfe 0x7848138d18808f 0x11e02381430252))) (q (q (w 0xfbc70f86d91f4d 0x11c09481e100d2 0x102480440478286 0x50e5ce8e048253) (w 0x381400e80cb0449 0x1204702416797d2 0x59e0b38a4900e2 0x1a7c545825520a5)) (q (w 0x370c4b382e703c3 0x2fa448f84a502aa 0x293c0c4899d0076 0x50c4c689cf02ce) (w 0x80c21c8bd88287 0x34a4047891f0402 0x2d3c00e84b11426 0x201c40789510fe6)))) (q (q (q (w 0x27240238d850d06 0x26ac4808885118a 0x168401e89390ade 0x167c4ce84a5136e) (w 0x259a0b3c9cf0286 0x2544177853b19b2 0x2fc448f87430d06 0xf340ad42558dbe)) (q (w 0xd341ea83dd026a 0x278a09ac6df05de 0x380a0adc0af0156 0x202432b8263026a) (w 0x59c36f8bf104aa 0x26744db84a50b9a 0x50c2b785a10b3e 0x26ac4e489cf008e))) (w 0x287 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1677910021),(1,15906611389),(2,15089733908562725355524),(3,1153060607593324731),(4,1148554809949536449),(5,136905305038960),(6,572017631923208214),(10,195720318353413),(11,732891939054790170753278222374),(12,11806208974138999431207),(13,1148550412104114359),(14,139104932552885),(15,3357600187830067519513),(20,38387564200831634094071849),(21,1042422591397571160538325418075),(22,15503646887),(23,1139539913106489500),(25,145138219417609),(26,145140367032329),(28,11275534473),(29,13423018121),(30,13423149193),(34,15089787958356128956422),(35,136905305702511),(38,15089778950057228369924),(39,1148554810150625467),(40,1148557007965921461),(41,6491123774564741343056225133461536),(42,13577312605488175194160),(43,594281949503833081655927275608),(44,1139513522209980564),(48,13691617436),(52,1121528264315101295),(53,905323042246492313),(54,855785096552456355),(55,103366241058969),(56,162),(57,12148088997),(58,112163139526825),(62,1080969476504428716),(63,5192913425218427291850249063432344),(68,1071986469458370723),(69,1720444882751332407),(70,2515206976177037316018260806860804),(71,16711630906),(72,16980582641),(73,1540282755513016339),(74,1896029738250698771),(76,25577427261460879863555783608997776148859185070084),(77,38386863089445545775013913),(78,1243022086335823893),(83,98966516727957),(86,11437553313642614874137),(92,10256632915856673923090),(93,1121523313090666649),(94,10604445847),(95,4169459613248527081497),(97,869297544769216676),(98,1139540462862295221),(101,9187518980288985497753),(108,13577312605486161862697),(110,423388946870231065),(111,1085498917742534847),(116,139103993307299),(120,2096688871187092145479583186555678975955599342036165115908),(122,1139522866850791579),(125,1121528813870055605),(128,11806208975238511067165),(129,1585329197550215197),(130,11476992165),(131,12986931214639371100181),(132,9445602264933326889115),(135,1067474620675244219),(136,828761848044306584),(137,1058448727910678691),(138,9408979025202230337717),(140,9335047899631167250581),(144,29231214808626033813761762493379106538569716686866),(145,1396146674501689375),(146,15704465514),(148,77078208523943437877567657),(151,130869688240410236721250326),(152,9445881512852389839031),(154,9335174003719268597912),(155,75264155491030419136331912),(156,10470252695),(161,76776124719558513942913150),(164,13825851550),(167,1135044010865533052),(168,12986931216290182045721),(171,10625612834976808796184),(173,1582191371073917380032056185110532),(174,105563922088092),(175,5132066196406955812280038757671015),(177,9187559541276423348249),(185,4685882858026404585497),(186,12629004730224578821920678820347691012),(187,572005535550005273),(189,106394770149875215911051337),(191,1541591888941272553707278082113540),(194,846777347407716521),(195,94569275629730),(196,136904701190297),(197,98967590600869),(205,13208364209916566954019),(208,10846928735012546469922),(209,3813566278776881343618534884329460739728261124),(210,10847144912193109418018),(213,9335137999112041693236),(214,1121525515335098537),(217,1044962118888358051),(219,1040435979876753583),(220,77380661353286777963987112),(221,1035923583082487970),(222,1035927981128999074),(223,1035927981531660455),(224,42540346781865237375826271555766567081),(237,732891938021772498227228344345),(238,188024609267734),(240,5050914272654343716297658902847624),(242,210015244394575),(244,65289669010055928265121957),(245,16980353196),(246,15704498285),(247,140204444229785),(248,1067480118233309353),(250,70124486763725866201800840),(252,76776087826057169565319337),(254,1139547610694557877),(255,1148557009912398040),(259,31608596902251279906180149597785447089935535357956),(260,13355951674954393362506),(261,846779545894019226),(264,1062978720179380407),(266,102266125508775),(267,1121499673590669460),(273,13577312605488242360365),(274,76773873933022853512282206),(275,11806407135271785529389),(276,128452316392185424108691497),(277,1144028117692047542),(281,9371810780640545595444),(287,932350688801276086),(290,886454532476370428269387128868),(292,1139547610493231288),(295,111225344855154132972478505),(296,8855482117500614090924),(301,633902378470248627224138178743),(304,1153061707239121071),(306,1121523313023557785),(309,140754200363161),(313,11216124826914795126824),(316,864788446912544936),(317,633897842784581568847280406688),(318,5213153742139295070122232398553224),(320,9187338836853646475416),(330,628949711471168440912777388215),(336,1121528813870030941),(338,6752323574330410852500),(349,1116998272918429749),(358,9445881497456609804470),(369,106115154305177),(374,9445881522745444311193),(379,905329640121639065),(384,74960485212608110951465124),(386,1720475121737015355),(387,18777536205649735363875465815851868185),(388,139104396091548),(398,1148557009912078523),(408,12987016786332369887264),(409,421963096496546676331332836284130427715588),(410,8671014676764122529950),(411,9187564026181669265561),(413,1067459227311104173),(418,140754468823227),(420,5050916736745661511338598964904088),(421,111234383782268798545731663),(423,139101912703165),(424,9445881512852389888186),(428,100616455331999),(429,57491281268285738268900803298793144324),(438,1396151622304178207),(444,1720444884227678255),(445,118479416146543790858043398),(446,14093884491595489140783),(447,117572721930475793989894150),(450,869298094726267039),(452,113262651236535),(455,1139513522210029732),(460,9335110968168361959573),(464,1053947876122378273),(465,11474370266987869167657),(466,131957302050973),(468,76773873942032803559751850),(470,225324432140012057319794999319),(471,21103786617748996635652149890716868673),(479,42208039763111966782833492565705818182),(480,5192893617573557244447463067590837),(485,1144042963648618607),(487,1157531219791372454),(488,1121523314298642585),(492,4685968442364458041376),(495,111225344855139287552237609),(498,1896056129751384131),(501,1053952271551668296),(502,178125917454405),(503,140754200355017),(505,990910678969155732),(508,1540282755513393219),(510,4685941425714630352969),(512,1139543212916703420),(515,30830375736082308503060484),(517,13826064583),(518,15436726471),(521,99136086627472196728594502),(524,12101964889459450740753),(527,74962256325246108887744678),(528,616564264678144460515865600166),(533,5030631862445380626379100524970136),(534,1153060608666935469),(535,9372067518255100928126),(554,623982233175181861813721464920),(556,3925079533673662352137677273607020987988099076),(557,9335043405377388781716),(562,10201571352),(563,16912810024),(566,1148554810351952055),(570,628946084140271246014732943523),(571,1612349146718330953),(572,77077581330124838243049641),(575,255943100278749956375336525212114574655986258015207428),(576,9187518980838741270680),(577,188023938154575),(589,1477237857684365320),(591,17780270328602092265278209970992627716),(592,1474681),(593,13577312605488242532429),(595,12396716465226540220488),(597,9187564044873366478902),(598,72846488485888830205403332),(599,5192893617573409665995122121490600),(600,1121501872479477896),(601,131955422773448),(609,202868419051611),(610,1139547609419489461),(612,3383639),(624,1693419987324641305),(638,258919539918905534961092606374642860803674083812229124),(644,1024093),(645,9372081002115880910972),(649,138553297830061),(653,140754199969945),(654,1143983029191368729),(656,188022394380319),(657,1121523313090666648),(658,12987079833428081254431),(659,1540287703517167695),(661,1540281106245607449),(663,1720444882751332383),(664,1540300897455300681),(665,76169706198142316041961585),(666,2080991),(668,1072084487135500449676905406486),(669,5192923328737376479802746553565336),(670,1044962119492493478),(680,11437274092115052650518),(700,136355549855849),(703,126457259958377),(704,126455112474729),(706,136355549610089),(709,136350717059177),(710,136355549347945),(735,991322),(746,103366375415961),(761,138554573168874),(762,1071985916682657955),(764,1396151622572630041),(765,1135039063399170213),(780,1612358492567167055),(782,2555858464789129534723152861593606),(786,9372081033453237698744),(788,132507192058014),(789,9150575962442276470932),(790,1720444883825385563),(791,1148554810352058526),(794,463910897484898329),(796,140203773485214),(798,1153061707843354811),(799,139104932552794),(800,2842939),(802,562164749229097569010686127702842412154884),(804,6490997537323502481006968720310328),(807,231453305004057),(815,28413114401665662056882202),(817,4685968447862754467913),(818,197369250144329),(819,1157557611157856458),(822,12618707953587311042585),(823,9187564047074873319593),(824,1071984270166810824),(825,314470926191660845255132454953),(827,1157564758922633342),(845,824258248953872407),(847,1121527164602605737),(848,732894659248564759864371519496),(853,1053964920901877919),(868,569503197641680691841238237239),(877,188022595977238),(878,792332405635386331264662855733),(884,14351864145614343290884),(885,14315015698961427202052),(886,14499438098204019703812),(887,3449129),(888,14647012050793696116740),(890,8053252101),(891,579425458704307548468393017382),(892,99135754586078869688180744),(893,279807093712962675748760846361),(894,3547457),(895,3800443660383570960416),(897,3252489),(898,1540279455770402841),(899,14499483139698522718212),(900,14610163604140780027908),(901,193137990638882247014594314246),(902,14942204997467551956996),(903,1932058535269662739),(904,14351918195407746891782),(905,31435318297265438485676054),(906,14610172612439680614406),(907,126940679326662691903455254),(908,58035302350036322115895384),(909,1153058408301502617),(910,124825059142337090847719446),(911,3514711),(912,136904768495769),(913,3252501),(914,3186967),(916,26598581893041405328302085),(917,3449113),(919,3514649),(920,3547417),(921,13208440776058035019814),(922,3547433),(923,11437553315291949621273),(924,11584965141593978265629),(925,38387564232361230203314217),(926,3547451),(927,3383643),(928,3416379),(929,3449175),(931,900825488791502881),(932,3416411),(933,855784546259722390),(934,3186983),(935,8744675528628954923189),(936,3252519),(937,9187523489932235276340),(939,77380587575312184889507992),(940,572007186361270334),(942,1153060607593291957),(943,1139511872942481556),(944,737333),(945,3219787),(949,9150485850310574735422),(950,3449141),(951,4169256927073422090265),(953,3449143),(956,3547447),(957,38387564200851427920691238),(959,3357703773920434774041),(960,864790095776391193),(961,69825901174846),(962,12101573075741106839577),(963,139103053455523),(969,3023169),(970,1148531167496429742),(971,1143958289508466713),(973,38388006882157006745313305),(974,140754468823228),(975,1541621599501957116888347532460036),(977,3449161),(978,127558851878951),(979,819754098428944425),(981,38387342844427242343956550),(986,3468280653922062229529),(988,210562785673238),(990,7140002461224858981835270160842817),(992,188022595977286),(993,76473302905783106835906741),(995,1585333595596881952),(997,194070715261001),(998,1071986469458510023),(1003,111225861386504544165945392),(1004,210015244501039),(1007,3416421),(1008,3449189),(1010,108505261770028966407053353),(1012,4685981958111746547750),(1013,2892097),(1016,34156102462244348481626153),(1017,3416427),(1019,3481963),(1024,9408897950511454011578),(1025,11437553318590417379366),(1029,3023201),(1030,109411956134739388330729507),(1033,572007186361204758),(1036,1589837195895308344),(1037,13208440776058035019846),(1041,1540300897656700950),(1042,34155954726159423440871465),(1044,3416445),(1045,11806208974138462511129),(1047,207266465562718),(1048,130857655943341),(1054,1121523865061089461),(1055,19647258443769187041361961),(1056,846776247359135892),(1057,136904701452472),(1058,210015244263479),(1059,99517145055385),(1060,633900564601858804672802234536),(1061,828761848514101396),(1063,573066081850701901132260924682485511692296),(1065,1121498018752151576),(1067,10403119255),(1069,1153061708111863998),(1071,8486258940773246214184),(1073,1139547608412758169),(1075,9408897950512796254391),(1077,16644243545),(1079,84628054252212832960716820),(1081,1134999473396523113),(1082,579387977797812130688010534940),(1083,1896115508882374726),(1085,8389427293),(1087,2048711556803578913924463196241926),(1089,83571004702809),(1091,31904879653170560464841916741084209207),(1092,60453006406314591116910644),(1093,819738699427684393),(1095,864791195288797241),(1097,136347026006057),(1099,92366560895066),(1101,7969930301278451712136),(1102,1076430136037539862),(1103,136352864862297),(1105,1544765462204956694),(1107,409861654709723161),(1109,76167935004423029252349993),(1111,1720444882952609847),(1113,14094177265709348806750),(1114,5152356031837970888818363579826270),(1115,13355951675504417628234),(1117,115461271264297046370148446),(1119,1121528813802274917),(1121,14094177263506634293307),(1123,864791192536604731),(1125,594280739175979851533096312884),(1127,111225861386506745001091113),(1129,1148520721666203814),(1131,210015244656747),(1133,60452489631737909712027713),(1135,12987079853769784754256),(1137,170982581428279),(1139,756688307866116120),(1141,9371765713851235172377),(1142,6715425574330248396852),(1143,572019281996062793),(1144,138554573168797),(1145,1153060607593291963),(1147,846821112538668055598199455832),(1149,1044962120968954014),(1151,9372081006510034788455),(1153,1148547113099509926),(1157,10403111061),(1170,1121528813870047413),(1182,16712081588),(1206,13245226149773696229417),(1208,4612149939222692306976),(1209,60452932493201766074449961),(1212,75262716640489070096744500),(1213,8892402627246200119465),(1259,819747499278868537),(1260,864791195288543289),(1261,16644571200),(1262,1121495824360300692),(1263,1148554810352296158),(1264,14462598659850004201478),(1265,1582191371073917402547305542893572),(1266,2089281327771555914135819929124868),(1267,314470926191660845254394208311),(1268,869299194237984922),(1269,139104127639708),(1270,1860047126223708230),(1271,3383607),(1272,1697891148137685030),(1273,93700237387201062685048934),(1274,13208377722364784074790),(1275,864790095777169465),(1276,1071985916615409820),(1277,1139541013624758459),(1278,11437445230550160171049),(1279,1396149973103861785),(1280,8781650092566125297735),(1281,3481959),(1282,7084369478403971285044),(1283,255039224581488759049312927748),(1284,1148557009375445199),(1285,272378244514415684236087730212),(1286,1148554810352320734),(1287,1040445327000658083),(1288,1121523314097201315),(1289,13355951676603929239594),(1290,1071985917487964323),(1291,1135036313546236074),(1292,227055460089926),(1293,3383655),(1294,1153060608667033781),(1295,1148557009039663285),(1296,1121496924677259414),(1297,4685954937063872184382),(1298,1153058409308160169),(1299,1558366973414039626),(1300,103366241058973),(1302,210015244214327),(1303,1121528813937238197),(1304,197370860912702),(1305,3137879),(1306,3514697),(1307,3481929),(1308,77078208564479684828078267),(1309,479136349876896128801687073510680728485892),(1311,1121496924677128255),(1312,1153058408301600951),(1313,1139547609419489463),(1314,1148557009039884481),(1315,140754200231993),(1316,136904768413849),(1317,1139547610493231287),(1318,3023129),(1319,9372085537052864880766),(1320,3383679),(1321,594281948101790429818843988009),(1322,2941271),(1323,1121523865061073065),(1324,569483248557709473859642834972),(1325,1139516820946329748),(1326,1139547609419489464),(1327,824258248953872534),(1328,9187564022331767832712),(1329,1121496923871953046),(1330,4169446102449644970009),(1331,869299193969549462),(1332,210015244476478),(1333,1148524020402397338),(1334,1153058409375342773),(1335,1148554809747972277),(1336,140754468823221),(1337,1148554807130644630),(1338,16980517057),(1339,1153061708514517182),(1340,1153061707239137463),(1341,227057674862686),(1342,126457260343401),(1344,3481897),(1345,1121500773102297238),(1346,131954818482281),(1347,1144024264971460649),(1348,92366560895049),(1349,70126220762173494508462216),(1350,1139515171880214682),(1351,1153060604908732581),(1352,2089281327771039405301756061679620),(1354,571992890763829273),(1355,279807093712962675748760789017),(1356,12986931216839401283609),(1357,11806208971939909074975),(1358,1540287703718494281),(1359,11437553318590484504614),(1361,1121515067961417897),(1362,2454451367926048846945140697661481),(1363,3186971),(1364,3449209),(1365,1040435979809480854),(1366,4685896368825085386790),(1367,136905372541121),(1368,4169446102450114789446),(1369,1153058408301600949),(1371,1153058408301519029),(1372,1121528813870317761),(1373,508967238280994889),(1375,255037108223340089959562477572),(1376,194072326029406),(1377,1153061707843354831),(1378,76775939968359108982014040),(1379,118779765975004035110010884),(1380,25636626494),(1381,1148521271623344282),(1382,108208232837436629502984230),(1383,1071984270166646953),(1384,4685968424769855873062),(1385,869297544769233046),(1386,623991300414021920405813657724),(1387,1540314642156052535),(1388,13872496536165005205529),(1389,93701122830906147127885879),(1390,9335174024611331842229),(1391,13577312604388730675248),(1392,13577312605488510992457),(1393,1121499673590669476),(1394,112161730027669),(1395,911184322289390085587700924470),(1397,108207494967673681188028516),(1398,14130498728526183071776),(1399,1148557009375559900),(1400,1720444882751332411),(1401,1139516820946329769),(1402,1044962120432017571),(1403,130857387475127),(1404,1153058409375244457),(1405,139102985756733),(1406,210019539738718),(1407,1720444884228071518),(1408,76776087826057169565311145),(1409,111225344864161882050142249),(1410,1148557009375518942),(1411,9187325324954648723604),(1412,13208440770560342220841),(1413,1540282755513245721),(1414,6641602579141110317219),(1415,1544801199621603384),(1416,12986931216839938154521),(1417,495234050868793053816893931592),(1419,93091014622876103306715156),(1420,3449191),(1421,3137895),(1422,3137847),(1423,1585329197550370889),(1424,13208364209916567019561),(1425,1121528812863496373),(1426,1148554808674230456),(1427,18776927656597554358921924727409786884),(1428,106115490029737),(1429,231453506601030),(1430,9150665994297548857451),(1431,9335174029559133839472),(1432,111225344855152482161532969),(1433,140754602672239),(1434,1558330689530331227),(1435,12987052825575152123977),(1436,131405465313438),(1437,12618036868860898369561),(1438,1148557009912447198),(1439,12885680192),(1440,13245271212161739063376),(1441,3137905),(1442,210015244263455),(1443,8560329686730864517286),(1444,2892119),(1445,9408974497960619925628),(1446,13356014728647979868234),(1447,3514721),(1448,4685896365526550503446),(1450,4058752127208505671750),(1451,4058752127208505671753),(1452,94569275646117),(1453,1121523315305283753),(1454,572019280989249609),(1455,4685981958111276761161),(1456,1720444884026400827),(1457,12101573076292876181572),(1458,3481969),(1459,8855513644349823500479),(1460,136905304703000),(1461,1076482920313839767),(1462,119305065414728),(1463,9445881516151394648251),(1464,1153058409979224233),(1465,11437274092115052650534),(1466,11437445232199628939305),(1468,131956362322120),(1469,911196413097328924447967518744),(1470,1148554810352271576),(1471,923343489412317364),(1472,1585455091228991520),(1473,76775645018622210716713012),(1474,616563659809352239834249511062),(1475,414381197859676185),(1476,11585127268431583174682),(1477,111225344864161881848815657),(1478,4685981958111075434569),(1479,2535581008154782303482700324364329),(1480,1121515067961442473),(1481,136905372475561),(1482,1148548761762881719),(1483,69823350890521),(1484,1058450378654703779),(1485,1720444883825385566),(1486,1139547610493231285),(1487,9187379368700537012377),(1488,38387564223372725263777840),(1489,9372081028507380973679),(1490,855787295844130979),(1492,1139547610761666747),(1493,128452205653182433972502536),(1494,28413003703182972529459225),(1495,1540300897656700998),(1496,1396176911138742319),(1498,1067481766225600674),(1499,1139539911093215405),(1500,132507057873052),(1501,15680241428791552679983),(1502,127558852329543),(1503,76775645036654204835709094),(1504,1724930340235640864),(1505,1396149973036736537),(1506,210019539738734),(1507,9372062948130120466454),(1508,9445818460807802511536),(1509,38387564218865824484016169),(1510,1135019818925662388),(1511,11806208975238779543577),(1512,1053941830083977375),(1513,1080992565509857381),(1514,1058449279075770522),(1516,3925084977692829175058192771249308651629887492),(1517,9372022455321329320094),(1519,819747501359702073),(1520,9187559512681000452149),(1521,106115221594269),(1522,279798931323641768027426439172),(1523,1080969474960334912),(1524,2080863),(1525,12080373812),(1526,140754468700269),(1528,140754200043673),(1529,819295),(1530,140754468823233),(1531,193520355442705),(1532,9187379374198095151257),(1533,12101964894408326971399),(1534,15121510078609214046209153087049875460),(1535,1153058407294886041),(1536,140754199961753),(1537,1153058409979633848),(1538,21103076649220553042591711637287256068),(1539,927847638929727662),(1540,127558852608166),(1541,228706942304350),(1542,11437553315291949621270),(1543,1080973868778971237),(1544,96718234826099056934559785),(1545,3137857),(1546,4169428083103199092809),(1547,571692156758394553084105021472792922603524),(1548,38386863175029883291574331),(1550,579425458704555281634485403748),(1551,11806425149670160670745),(1552,96718234826099057001693225),(1553,12987070829527898366025),(1554,12986931216290182438985),(1556,562985691509088281),(1557,109962438058089),(1559,5111761500859396944701739247140916),(1560,12987016786332638322713),(1561,3137851),(1562,5152356017329090102952546490105944),(1563,9187559512685564264510),(1564,756688303973269527),(1565,864793391560163391),(1567,1080992561953103972),(1568,17046470751),(1569,10920940896786378424337),(1570,1144019870952112191),(1572,8855473082259450224692),(1573,13023910283277224247344),(1574,180876575752265),(1575,1261091464453488645),(1576,9150639029325103300719),(1577,1540282755512967187),(1578,13826089157),(1579,9408708773487305867414),(1580,9371630597066857840662),(1581,130303403532450),(1582,1080992568865316964),(1584,4169428081452656173081),(1585,111225861386504544165683241),(1586,38822297000145119375525636012678427770286321565702),(1587,10921283231934937759761),(1588,33615953909755286747181346755021646435955354157060),(1589,1445689569273405466),(1590,1585318751787130912),(1591,812120101089475198925517692953),(1592,1878052727767515162),(1593,1558297154224234522),(1594,1558297154224087069),(1595,33615797800456506078112534585438493007266933948420),(1596,11806208975238712434713),(1600,1720444882952659003),(1601,1053947873505157184),(1602,96718751551107552183230505),(1603,2892123),(1604,9777116656828877504516),(1605,96718751334932021290401817),(1606,13208364209916566904867),(1608,139104059367485),(1609,111225344855152482161369129),(1610,1720444884228038747),(1611,38387564160299237716172841),(1612,1116998264529788969),(1613,1657386792662138897),(1614,15680241429891399876681),(1615,14094456525174022652028),(1616,9335133493865227919517),(1617,633901773527696444696206721204),(1618,1080967826297438376),(1619,111225787599528250737033264),(1620,1139547610761666741),(1622,1072084487135500449676905406489),(1623,435580206647277824011133123123935522635780),(1624,14832353435),(1625,1396146674501804054),(1627,1121500773102297254),(1628,1148521271623344298),(1629,101717107974233),(1630,7890624882221308542132586534797318),(1631,1144028117692047546),(1632,17046683701),(1634,1540282755513311263),(1635,139101912670389),(1637,1544791853705510950),(1638,3837386686476415451158),(1639,103366442524825),(1640,136901815607449),(1641,16912908340),(1642,210015244632155),(1643,77379406785514941327999128),(1644,188022595706905),(1645,65289078637662383513960584),(1646,188023401308233),(1647,96718234826097957422948393),(1648,732894659248564759864371609625),(1649,1153058408301404313),(1650,115461787755114508074049590),(1651,15906439365),(1652,864793395251150911),(1653,4868347815329774526725513747595316),(1655,1585329197416144969),(1656,869299194237984938),(1657,1661879945720954960),(1658,8855491096657825472564),(1659,1139516820744863892),(1660,115465181766875636000587867),(1661,9187564034978299257016),(1662,500914421643819633058664543450474798514185),(1663,93700237206988899412795433),(1664,1148544913472209071),(1665,594281948396938321806205059124),(1666,12819038359),(1667,101167352037528),(1668,573052621612070503101689934940405562998788),(1669,99516406784149),(1671,13023910283274875314217),(1672,1148554809680863401),(1673,1148557008704118959),(1674,1153060608600146101),(1675,1153060609002799291),(1676,1474685),(1677,4058752127208505548825),(1678,136901614280841),(1679,1121523315305259177),(1680,1067465274222354596),(1681,112162871140533),(1683,1062978718233223331),(1684,13355951676603929239626),(1685,1139515171880214698),(1686,1153058409375260841),(1688,869297544702107805),(1689,235851351785494),(1691,1891581668591411255),(1692,111230547431525696353960026),(1693,16913072200),(1694,12214591542),(1695,14462751801482010001480),(1696,8560081976655388672039),(1697,869297544769233062),(1698,136904701305001),(1699,6490965355116636272063490575269944),(1701,16912261210),(1703,12618144960200965816393),(1704,117269973957727574904930308),(1705,7010591510957923827877),(1707,1121523314298642613),(1708,34155881069794665024528409),(1709,1121496924676415527),(1711,1121528813870031017),(1712,9187451432341821792308),(1713,38387453524891684802379814),(1714,188023401332809),(1715,1139541563380416668),(1716,75264155603631956639121576),(1717,106115020071065),(1718,9445872503451561664681),(1719,9298154414233064259756),(1720,9298154414233064259749),(1721,9372026958915654115383),(1722,77380661380294631497326750),(1723,34156213102190688683434025),(1724,1121496924677259287),(1725,136902151151773),(1726,828761848581120148),(1728,9335137999664885350570),(1729,1720514712544706622),(1731,1139547608412856473),(1733,11437553318590417281059),(1734,139103053521083),(1736,139101912670395),(1737,12819071131),(1738,860290895471526044),(1739,1139510223138218132),(1740,9150666052577370087592),(1741,1153060605445644459),(1742,140754468872373),(1743,1153060609002799285),(1744,1035932929870856359),(1745,11806425149670294888473),(1746,139104932946113),(1747,1148544913472151727),(1748,1053946229137195179),(1749,140754468831413),(1750,140204444623049),(1751,74960485203600909750173756),(1752,8633941001195530043449),(1753,864791194214801465),(1755,136902688039081),(1756,77380440014875341092094105),(1757,1071985917487956135),(1758,130305349746844),(1759,112163139592373),(1760,918840439003775129),(1761,423382349129187353),(1762,4464621008333893345305),(1763,1080961229026295973),(1765,7870268199237872552337504540499990),(1766,279798932024703628265820045316),(1767,1040432131384615062),(1768,1040435979809628329),(1770,633898146676441610717519790248),(1771,1076489519061254295),(1772,7600927854263769931926),(1773,869298094726373530),(1774,17046683769),(1775,8892371083904719020190),(1776,59485062437012989815281716492662603780),(1777,15533194430344835301432),(1778,15436062822),(1779,140204713058485),(1780,732894659137884303668652851236),(1781,6936804533563641110676),(1782,140203504623791),(1783,188024609292358),(1784,188024609267782),(1785,130857655976106),(1786,2064632),(1787,129758144356522),(1788,102815747006615),(1790,17047715966),(1791,76776124715054914449670331),(1792,16643817561),(1793,139650057355365),(1794,17047126142),(1795,70730646521744047106408486),(1796,314470926191660846905272549449),(1797,1080990367828803655),(1798,628946084140262173389234094118),(1799,7139687982440575868690553035563033),(1800,5152326321277028120725771625676888),(1801,14130714902957698392089),(1802,16040845470),(1803,139654889177183),(1804,138550545711205),(1805,16912908412),(1808,17047683198),(1809,1053968765165625444),(1810,2064564),(1811,106115490029721),(1812,869298094457921700),(1815,108207716346633461786116148),(1816,16107044917),(1817,579425458483194352749970784356),(1818,16644636761),(1820,76775645036653103243755572),(1821,1148531167496429731),(1822,792336637466226459599427846198),(1823,129758144225455),(1824,138554573144173),(1825,1148531167496462499),(1827,864783495015989297),(1828,1135019818925662394),(1829,846776247090618516),(1831,9372081025208846114927),(1832,1121528812863496375),(1833,11584848046354197815322),(1834,108207716346633461786214464),(1835,918840439003709588),(1836,115461271246285946663985246),(1837,1062978718233256111),(1838,16644472952),(1839,2031796),(1840,131953475952752),(1841,918837140468826260),(1842,9445881515601370595518),(1843,100617461989529),(1845,824258248953856148),(1846,1139539911898521773),(1847,9408979025202499076286),(1849,111225344864161332294164521),(1850,9297969753449839763493),(1851,115461049885357062149365854),(1852,9298023806541174374463),(1853,1004407182790664358),(1854,103372455772001817831653464),(1855,680113370104029272),(1856,16107044959),(1857,9371810783939215573055),(1858,12214837302),(1859,846777897163530409),(1860,1144046262788341919),(1861,4685981960860928122921),(1862,1121515067961319577),(1863,911181903551996360530831671396),(1864,8855301946572114747451),(1865,103371643980144692064665688),(1866,562999985562902553),(1867,846777347407683748),(1868,7379562422875380580415),(1869,9372062992111256789054),(1870,8486367067297953923135),(1871,115461271246285942704291899),(1872,927842140230459543),(1873,8486367065097252626491),(1876,15436513382),(1877,1153060059783823553),(1878,1148556460156453057),(1879,139650057355389),(1880,5152326320066700285549632944062524),(1881,138553901613158),(1883,623994323835375601401323315324),(1885,1058450378587398298),(1887,115461271264300344905031774),(1889,846777347407585433),(1890,14094393464882962882654),(1891,1148554810352296126),(1892,1148554810351902895),(1893,13355951676603928895533),(1894,9371999958214516908136),(1896,9445818463006825767088),(1897,14094177263506634342494),(1898,9372062987717371166783),(1899,1121502422705283236),(1900,138554572701808),(1901,16913399920),(1902,1121528811856789657),(1903,1144019870682701883),(1904,927846539149631651),(1905,1135017065582485575),(1906,2089263990565602016952584576827396),(1907,4685968450062046019646),(1908,911196413097193766978170208360),(1909,101167352037399),(1910,32702359268957249806787212412437853517664546324484),(1911,13208377722364716572713),(1912,14315177848892333588552),(1913,1139540462862434485),(1914,1441187619047669777),(1915,4371425195095725532393666776781342634942791686),(1916,9150512907099087233144),(1917,1153060607593382069),(1918,6288161064911564122943093981323323),(1919,767597786244073872459924201513),(1920,1153058409308037273),(1921,193520221224977),(1922,990910679036272788),(1923,1139543212514050236),(1924,1612349146651205705),(1926,15385093524711979917386),(1927,3925366737474835079510092910199989011526762500),(1928,9445872506752915439803),(1929,1896085266473869337),(1931,3357559653233391247382),(1932,693304457154453901099019993108),(1933,93698835389605563578744891),(1935,409858356107591705),(1936,1121523315305275561),(1937,103371643980136991590907944),(1938,76171108344352201986490524),(1939,1080995317913796767),(1940,13208904645170453839910),(1941,93700384780965678747680823),(1942,767593555003750291345859493947),(1943,767595366990482119991082410043),(1944,767595368392479715489584840816),(1947,16913317990),(1948,1144042963648503908),(1949,14966964415),(1950,12986931214640378028061),(1951,495453140528382025),(1953,14130701413602044600361),(1955,5050773132073072317546843935146087),(1956,38386863156999540185571353),(1957,14130498728525377642521),(1958,1148554808674230453),(1959,1135039063399309484),(1960,1144046254197366884),(1963,126455917813862),(1964,1153061707239137467),(1966,228706942173246),(1967,911181903994965917928767979572),(1968,1053941276435390516),(1969,9187397382548686577800),(1970,16107602032),(1972,76776087785532470036988028),(1973,767599597861852779397077336086),(1974,136902687924377),(1975,810731500172943415),(1976,1153058409375260853),(1977,7084369463003761303576),(1978,58035302350036321713193013),(1979,38386752372952306028978201),(1981,1080990367829262441),(1982,4685968426419324624922),(1983,210015244607591),(1984,13208364209916567019567),(1985,1135039055814860873),(1986,1585317652275404831),(1987,1441187618913452049),(1988,1139516820879220884),(1990,1148554810351870127),(1992,1121528811856863385),(1994,1612350796388425801),(1996,279807698323495990642088534057),(1997,139104060145813),(1998,3468384238362692083737),(1999,11275313192),(2000,886423103283045288725422334016),(2001,792336032412845175152186916905),(2002,16912924726),(2003,12885925952),(2004,14094370921041806483550),(2005,111225344864161882050142255),(2006,508966138702258249),(2009,2292184664666115886695801392857120),(2010,1612349146718330947),(2011,33615797800456007090266513786885581535891198885892),(2012,1153061707306221726),(2013,13208904694653712138340),(2014,72544183289042124896305216),(2015,9445881505703886594222),(2016,623994323983120696275337805948),(2017,1148554810351853737),(2018,1720514711739228260),(2019,855787295844139173),(2020,9298226471827102138524),(2021,130304208863397),(2022,103915929796773),(2023,1080992565644075062),(2024,11437274093764252966934),(2025,1080992565509857332),(2026,100067638550582),(2028,111225344864161332093001769),(2029,7464521014882104927849273736601665),(2030,7464521016093318404939470550638657),(2031,7140002462433784981621373026418776),(2032,1121515067961434281),(2033,12080971816),(2036,1474650),(2038,16913006656),(2039,11474739607242592477278),(2040,1139547607875961019),(2041,30226023524740091458338844),(2043,130304208838818),(2044,1153061708313125023),(2045,15704948842),(2046,111225344864161881983033385),(2047,16912678936),(2048,864793391560081471),(2049,127558852665510),(2050,140754603065503),(2051,1044962120969027742),(2053,1139539913106489517),(2054,1139547609687924923),(2055,1139547610426122409),(2056,38387564146788438833963033),(2057,1121523314298724505),(2058,1144046262451822692),(2060,11437801064401698537525),(2061,11437801079798351298622),(2062,127558852403371),(2064,4685896368825018261526),(2065,1121528813937238199),(2066,3837386689776158580774),(2067,1121523314298626201),(2068,5111662454170573231070954434371678),(2070,93700606277005850618298406),(2073,140754200109225),(2074,13208904694653712138365),(2075,98966247874584),(2076,140754199847065),(2077,1544786355140821024),(2078,76171181937670413842841712),(2079,136902688022697),(2080,138555176853673),(2081,10200981528),(2082,594280739175997859333462286438),(2083,13423247432),(2084,6490866307219551037818199142367292),(2085,9150269673678358126647),(2086,855784545655677080),(2088,141304358969524),(2089,4868352778877179779426981237825672),(2090,864783495015604273),(2091,911181903994965917928767979624),(2092,1148554810352263390),(2093,1148554810352263352),(2094,623978001565815269944663613505),(2095,13614206093635862962250),(2096,83569595129889),(2097,111228554966928626138579008),(2098,7527113854721228750996),(2099,11806208975238779568157),(2100,1135044010866049207),(2101,1135043461243666541),(2103,8539463953590726873444568101748809),(2104,111225344864161332294328365),(2106,34156213174257080894832713),(2107,2256096844148734419614324531424821272627960205018094682116),(2108,13208922725546103521386),(2109,140204713009345),(2111,475423986818733682331839037460),(2112,626470204172389951060542136468),(2113,1261043633482833940),(2114,9408920470160737034395),(2115,96722920871109212194504764),(2116,93700237387198862721843259),(2117,1148518522038804630),(2118,12885426229),(2119,12886376512),(2120,12215287862),(2121,35901702239992659190927823656884683787388370075652),(2122,13614206068893830946841),(2123,1153058409308135593),(2124,911184322289079305327239561257),(2125,1153061707239088311),(2126,16107118704),(2127,11806208973588639588377),(2128,14966964375),(2129,886440030384639507981885308966),(2130,1024090),(2131,77682819084256289469407385),(2132,105565196689472),(2133,1148554808674230455),(2134,100064081731638),(2135,1135012669415194657),(2136,1121528812863398057),(2137,93701122830846773298651174),(2138,864791192536825919),(2140,76775607953990680858509482),(2142,16912449631),(2143,14130714927699797540937),(2144,6490965342422693805180996773388312),(2145,1148547663124029642),(2146,12987052825575151968288),(2147,1148557009912447166),(2148,2256072898905830302098532686417033416199310147870018027524),(2151,136904768422041)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2223197 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x293c4ce8be9017d 0x26dc2e68306817f 0x15f44e4898d05a6 0x1314047891f139e) (w 0x13a46608951003a 0x24e44d58c61133a 0x11c4e7891f017e 0x2ada05fc1431382)) (q (w 0x3e644a88967214e 0x26dc27685cd0d06 0x11c6c389cf131a 0x3cfc4ce41679392) (w 0x11c2be8be902ce 0x3cfa0b3c9c1139e 0x26745f482558af6 0x2fc0b38939149e))) (q (q (w 0x273c02381431382 0xe4c0a440bf9bfa 0x159a0a1c319072a 0xc6485c83a904ba) (w 0x976261865a82cf 0x17f403487cd0ac9 0x171c247844480d3 0x27e45ea43078b86)) (q (w 0x33321d4c0710426 0x259c05883ff032e 0x2446fe43cd89be 0x55416980cc87ab) (w 0x121633b8a408813 0x1212198c331139d 0x12c4702448589da 0x3812242c485007a)))) (q (q (q (w 0x2702242c485173e 0x130e55c8e51079a 0x273c4db8be91ab1 0x247c4ce89390122) (w 0x14366fe898d090a 0x14b605f8da51bf9 0x11ba2b2c2ef01f6 0x85c03084c10886)) (q (w 0x2ee431183c10692 0xefc25583890716 0x1b8c261902313aa 0x273c24c83e70122) (w 0x13643c28417082a 0x35ec14b83ff0062 0x15944e083cd05de 0x12142868a87123e))) (q (q (w 0x33044a88939133a 0x32dc1c580bc8693 0x286c566818d1442 0x27041e683490f42) (w 0x25442868a870aca 0x2674242891f1982 0x7f46fe43499272 0xd242748cfb017e)) (q (w 0x427c77241fd85de 0x1bf43e0852b0db6 0x13743e987db0e86 0x56c43f82448717) (w 0x1f0436d84030156 0x15dc37787431632 0x3734415424589ba 0x1274122878d1b46))))) (q (q (q (q (w 0xe2c0a8854918da 0x58426e815505a6 0x2fa4038891f1356 0x22144628697214e) (w 0xb844e083491202 0x273c138801d011e 0x13a449c898d0122 0x18940fe89b70692)) (q (w 0xefe0fe834905c2 0x1474112801d13a9 0x247c4b3898d17d2 0x57c1918eb0844b) (w 0x7f44e08091003a 0x37f41a484e9077e 0x57c813822482bf 0xd240af8d570692))) (q (q (w 0x7f456e8dfc83fb 0x26dc701834902be 0x24647a4896082bf 0x1db414141fd9266) (w 0x39cc19681791012 0x89629490b482f3 0x24644c385f912c1 0x310433f8e168693)) (q (w 0x186c1b88a30877f 0x89435e43c19612 0x3a8415542258d76 0x3c4435643cd836e) (w 0x5440558eec882b 0x121633f88e88887 0x4282255c2b916a1 0x13063658a730c6e)))) (q (q (q (w 0x130e45e887d13c5 0xcc2286c3e7098d 0x26ac5f48cdd1692 0x135c6fe80910663) (w 0x5544e084e9133a 0x1656276891f131a 0x97c0e0452d8a5a 0x1b8c13b8a610cde)) (q (w 0x57c2ca82f90a5a 0x70627484ed0076 0x9244ea8eaf0aca 0x7040af82f90b42) (w 0xec82988ea84ef 0x9dc4c681550b42 0x273c25284ed123e 0x2fc0d684e9133a))) (q (q (w 0x23aa0d6c1c102be 0x273c25281ad05ce 0x554274899d02be 0x13b448f8277131a) (w 0x275428e8966835b 0x26340d68091085e 0x57c276891f04ee 0x182c3048c64835b)) (q (w 0x2d540a681550f76 0x26ac5f4833119ba 0x13644c688c51202 0x26741ff89cf094a) (w 0x15c46fe8a4f1b4a 0x2fc4e7815f0386 0x2fe4db89c107aa 0x293c4ce84a50f2d)))))) (q (q (q (q (q (w 0xbe44c686e502aa 0x2d6c349891f12ce 0x2fc0c485a11e42 0x57c0d683d5139e) (w 0x26a20afce21017f 0x2ebc4d241ad975e 0x15b46eb82ac8383 0xcc633d88f884ef)) (q (w 0x19c01f867b1fe5 0x104021806300ca 0x3441e78a4087ab 0x3341d988c911ba) (w 0x105c3d487310dfa 0xa44054827707ea 0x28841918361027e 0x21c5718cb705c2))) (q (q (w 0x34604280810106 0x1cc406780a31191 0x25c04080830f52 0x195c52680ce8767) (w 0x15b45cf85fd1192 0x106420b854f07ea 0x20c04380970766 0x5c406880850102)) (q (w 0x19fc47e40d191c2 0xa443468a710767 0x5c42cc88f501a2 0x70c621856f0b3e) (w 0x19c01f8ff30ade 0x104021806300ca 0x326a068c3d511f2 0x105c1fa856d0bfa)))) (q (q (q (w 0x1d6c3778a351012 0x15bc040808701a2 0x167c470859911ea 0x2fa068c3d511f2) (w 0xeec64d8bf70d72 0x369453888dd0da2 0x23f220cc0850106 0x1e3c4048419194e)) (q (w 0x1d6c54086ef169e 0x21c068818d03b2 0x3fcc2b780850102 0x18c0328067007e) (w 0x166447a80410086 0x2342068c3d511f2 0x3fcc06884198d06 0x18c0328067007e))) (q (q (w 0x3fca068c0410086 0x19c01f842f8832 0x104021806300ca 0x14b625888c88a3b) (w 0x153e26b84c509ca 0xeca2b2cae311a9 0xf4068851d0a9e 0xf5447c859f11c2)) (q (w 0x19c01f8ff30386 0x104021806300ca 0xfc1d98ff281a3 0x10c031806500ce) (w 0x369446e454f8082 0x16562a780d10592 0x369446e82d30a59 0xf42ca88d10a5b))))) (q (q (q (q (w 0x153c06881c30b3e 0x9dc2af8d668b2b 0xa341718105005a 0x2354468834d1ad6) (w 0xb1416888dd1192 0xacc0e182d505b2 0x23e2068c54f01a2 0xcc2068c0d10b2a)) (q (w 0x11842e342778122 0x151c3f58ef4858b 0x1b4405f851906d2 0x21c35986af0a02) (w 0xb8e00e88d90106 0x5c42afc3630ac9 0x1bbc37e8c430776 0x172c32e88091022))) (q (q (w 0x214041808705c6 0x326a171c01d11b2 0x1bbc5b281d90f4a 0x214040878d0f1e) (w 0xb8c47241d981a2 0x10640ec8f870646 0x237413b88f50b12 0x76633d88f91b4a)) (q (w 0x2324277803d0a59 0xb24169869911a2 0x369446e81d90566 0x3440e1867b11f2) (w 0x1a0446840d191d2 0x23247c888e083b3 0xb3c2c788dd11f2 0x7440ea82c905a2)))) (q (q (q (w 0x5f60be80850102 0x4e20e8c2c90779 0x3442a741098212 0xd347c388dc81a3) (w 0x173447442778646 0x11c04280870cb2 0xfc03188750c8e 0x104033804300ca)) (q (w 0xb8e1a68ed685a3 0x1bf477a82770abd 0x237416882d31022 0x7417188f511b2) (w 0xf5447c80d10122 0x28c13bc8c90a9e 0xa4417a827685a3 0x9de1ea88f905a2))) (q (q (w 0x1472168c68311d1 0x24447a427784ee 0x202433f865b11fa 0xb8e04280870f46) (w 0xb8c20b884311c1 0x15a42b383f50bfa 0xfc7f98081010e 0x10c031806500ce)) (q (w 0xacc34c84d70082 0x21404081d5031a 0x2342040c27702e2 0x73447a817d01f6) (w 0xfc7f980810b12 0x10c031806500ce 0x2402040c2b30082 0x23f436888e50a32))))))) (q (q (q (q (q (q (w 0x1d6c5a78bf70cfe 0x1a5434c84d70102 0x194033803f1fe6 0xacc020804300c6) (w 0x240428c8ba08103 0x23520bec0850da2 0x76c16188dd0a76 0x23940be851b1192)) (q (w 0x2024377867f11fa 0x1734168865711a2 0x167c47a804711c2 0xacc040856f0b32) (w 0x5c40e18085010e 0x34443a8ff304ee 0x10c032803f00c6 0x195a040c04100ce))) (q (q (w 0x24447a80470b9a 0x1bbc404867f11fa 0x21d404280871886 0x10c032803f00c6) (w 0xeca0bec04100ce 0x5f42c488f50122 0x3fcc13b81710102 0x18c0328067007e)) (q (w 0xcc406880410086 0x194033803f1fe6 0x206020804300c6 0x972068c6e31805) (w 0x2f1465b417d8c0e 0x2c840c688d50832 0x29444048b190e66 0x181c2be8c9b100a)))) (q (q (q (w 0x121447e809111ea 0xfc021808114b2 0x18c032804100ce 0x1e0463341cd91d2) (w 0x23242748ab72156 0x2c6459088d517fe 0x70c64d88090dde 0x296404888f50afa)) (q (w 0x19c01f80430102 0x1b4403180650082 0x121447e81cd1202 0x104538842e83ab) (w 0x1940318043007e 0x24402386d100ce 0x23f40e6890103aa 0x1b7c55b41cd890a))) (q (q (w 0xf427684b1173e 0x75463088c883ab 0x24447a81c30a3a 0x20452c848511fa) (w 0x104033803f0086 0x734470806300ca 0x206474833111ca 0x211a0e6c34d1c51)) (q (w 0x145c47241db80e6 0xb4628b8bf684ef 0x23e40408d111199 0x2d6a171c90107aa) (w 0x203c5a78f0309ae 0x18c443a85cf0cb2 0xfc04380410bfa 0x19c03280630086))))) (q (q (q (q (w 0x23e404088cd010a 0x1a7c46a433187aa 0x23340c488c9170e 0xf5447c88e50102) (w 0x141419882e311ba 0xb8e47a88e51202 0x20446682f303b1 0xb8a0ecc3d511f2)) (q (w 0xf5447c81d920b6 0x9dc6e141d99202 0x1a5446482e711aa 0x76447e86d11e02) (w 0x168404180871202 0x20446683d511f2 0xeec789878c83b3 0x232446e88d506de))) (q (q (w 0xacc17e82f905ce 0xf5447c80850106 0x20e0ec8081119a 0xec5cb81e111a9) (w 0x16840c488431192 0x20446683d511f2 0x20c12488dd03b2 0xf5447c85a10122)) (q (w 0x20e2a78081119a 0x2964042808702f9 0x19c01f80430106 0x21603180650082) (w 0x20446686d119c5 0x21e1ea88f909da 0x216042857111d1 0x20c52c80871202)))) (q (q (q (w 0x104033803f0086 0x24447a806300ca 0x2962043c3d511f2 0xfc0218083010a) (w 0x18c032804100ce 0xf5447c809111ea 0x23843e582d0810b 0x2404368903309ba)) (q (w 0x233404388c9010a 0x29641ea88f90102 0x19c01f80430106 0x239403180650082) (w 0x322401a403f8a9e 0x852007c03f001e 0x2e1c48e404180be 0x10e4d4898b12ca))) (q (q (w 0x241a031c4dd1759 0x6a403840658d02 0x19e2d086310ace 0x269a040c7ad0879) (w 0x2fd2041c9a50122 0x84c03840858dc2 0x244c382895a810f 0x374416e8b4682fb)) (q (w 0x19ec45641d9835e 0x230433f88ac84ef 0x9c303855c85a3 0x15cc45642e3804a) (w 0x9de13b88bc8663 0x9c28b8ccb09a9 0xece45480250046 0xb4645c809105a1)))))) (q (q (q (q (q (w 0x13543dd8a0305c6 0x9c45480230a52 0xcc619888bc85c7 0xeca171c3b305c6) (w 0x36b445243318662 0x22b42b885751172 0xcc417188c50766 0xcc634088c085c7)) (q (w 0x28dc5fd85871159 0x145c26c84cd0f76 0x103c01180271152 0x137420442d185a2) (w 0x36dc5248891111a 0x22942cf80210046 0x1c9c17188b105a2 0xafc26e80cc8767))) (q (q (w 0x86010802302aa 0x2312198c6d10661 0x20d41f78331108a 0x225415a829f0ee6) (w 0x2264010888d204e 0x22c401280230766 0x1c9c16888a505c6 0x223403188988043)) (q (w 0x13a439086df052a 0x9401383ef155e 0x22c416888a50b3e 0x2284462851f05c6) (w 0xbbc42140258042 0xb444528025112a 0x8445082e31162 0x9436c83ee804b)))) (q (q (q (w 0xb8c45882d1114a 0x1352010c0211142 0x8c01388a90a2e 0x35b2010c0210992) (w 0x8413b40238daa 0x961a185d48043 0x9e695810500b1 0x9ea031c59115c1)) (q (w 0x37ca13bc3dd046e 0xaa213dc5c9091a 0xe7c05e42959c76 0xb8e5108cb705a3) (w 0x2da2198c13d1c29 0xb4415443b38efe 0x4ec07b42d1855a 0x377c2cd840a81ef))) (q (q (w 0xaa409f8cbf11f6 0xc1a1eac169055a 0xc1a1eecd2708c2 0xe12162c16b058a) (w 0xfc423743858672 0x2cec78489128833 0x243a217cb190e86 0x3c22230c97d172e)) (q (w 0x15ec4ca44859636 0x3e7a266cee91372 0x2e5c48344ef8586 0x14a601f89e48a3b) (w 0xd6a296c03f140d 0x2a421adc021007e 0xfc375454f807e 0x157e01f87068abb))))) (q (q (q (q (w 0x1322b2c03f0e11 0xfc386404d807e 0x8401f80448ae7 0xfc0108710808b) (w 0x8401f87148b2b 0x8401f89e08c03 0x188e01086e88c37 0x305a337c0210de1)) (q (w 0x1bb233bc03f0042 0x8400246b98042 0x1ba60108be4800b 0x3012375c0210e15) (w 0xdea376c03f0042 0x2afa1bdc021007e 0x8465e46f1807e 0xfc43f46f3807e))) (q (q (w 0xfc32247058042 0xfc04646458042 0x8401f837e811b 0x8401f8bfc86ff) (w 0x8401f8ef68e0f 0x8401f8b268e13 0x1c360108f0e8e17 0x3eda388c03f1dd9)) (q (w 0x342238ac021007e 0xfc67e475b807e 0x8401f8c768eff 0xfc01090768f03) (w 0x1e5e0108cae8f0b 0x11fa3d1c0212125 0x5fa23fc021007e 0xfc0d1417f807e)))) (q (q (q (w 0xfc6f041a38042 0xfc010861c8f4b 0xfc01081748c3b 0x8401f80f082eb) (w 0x1ea60108a3a81e3 0x2623e6c03f1aa1 0x846e64099807e 0x21d601f8ac6908f)) (q (w 0x21fe01f80212191 0x2216010803f18d1 0x127e01f8021093d 0x81e010803f040d) (w 0x2236010803f17b1 0xcce01f80210665 0x1166010803f08b1 0x916010803f0489))) (q (q (w 0x56e010803f02b5 0x13f21c5c03f0715 0x1e7a010c03f0042 0xfc22144fd807e) (w 0xfe01f84c28887 0x245405884df0019 0x266a261c9931342 0x18d44c8479f9156)) (q (w 0x1e7e3cf89369123 0x260449680291289 0x16542ae4029935a 0x26c404889b4912b) (w 0x22861b08d629133 0x26b2452c32f20cd 0x13404048a98d06 0x22ae1f1847b0103)))))))) (q (q (q (q (q (q (q (w 0x2f1a456cb971301 0x21f448d886b02b6 0x22e628b89a69163 0x2282305c60b1f55) (w 0x228615682ab031a 0x11ba45ecb2d1389 0x22f2259c4b30be6 0x30cc64048bd808e)) (q (w 0x25bc4c08c3b061e 0x1c2c21b87069183 0xc3463a83b5043a 0x1d043a4878d061e) (w 0x24b221bc7710ee6 0xb5c16a891303b6 0x24b42c58aa4918b 0x69c16848c98d0a))) (q (q (w 0x23240ed871905ba 0x26c403884db118a 0x260419180c515de 0x19ec25086b3069a) (w 0xd6c2e389ae919b 0x1d043a4830d03f6 0x3204460883309ea 0x21b421988cd136e)) (q (w 0x260419180c512de 0x19ec25086b3069a 0x373c2c548cd8b7e 0x1b6c34480a90af2) (w 0x234634287431552 0x28c46ac4eb098d 0x12642a481551226 0x354a46cc3f108de)))) (q (q (q (w 0x244c0ed8e6705be 0x23644c890c502aa 0x136c46288d10fa6 0x30ec7108aef1362) (w 0x10cc466836119d2 0x3bcc06285bf0d0a 0x1acc1a6898106a6 0x19ec5f9867b0942)) (q (w 0x9cc2cb84a6919b 0xc443b387b10406 0x13d419388750ca2 0x15142a483b70776) (w 0x1d045a786fd0d12 0x20cc41c883b1552 0xb5c0aa8af1106a 0x25bc43689811876))) (q (q (w 0x16fc21a84390cf6 0xc3427a835a8b2f 0x30ec43685bf1182 0x320441987490e82) (w 0x1d9e33d896f1302 0x8142ca80b30c45 0x157437683110406 0x80c102815a8ddb)) (q (w 0x3441987f30b76 0x405421d843915fe 0x27ac18489af1362 0x28c05289131106) (w 0x172c43684a10b7e 0x323d8c6b70cf6 0x21b4489888302b6 0x1c8c04e809490eb))))) (q (q (q (q (w 0x15742b286ed0c46 0x13d443a80c10a0e 0x16ec1ad8203040a 0x1d043a487f31d96) (w 0x405457f88351066 0x172c436867d1362 0x1adc33d896f119a 0x10d421c843b0b66)) (q (w 0x6642ca40958b7e 0x3ac38382c12166 0x1d0476186ed12b6 0x20cc2ae89130ee6) (w 0xc9c2cb8813106a 0x30ec3b384db15e2 0xc2453a80f91302 0x10e421a80950356))) (q (q (w 0x12842df867d0876 0x19ec4b788cd10da 0x5143e340958d6e 0x38427a809d823a) (w 0xc4410f830e8357 0x20e43a08b4f0356 0x1341bd8a691066 0x16fc21e87ad0ec6)) (q (w 0x3e244ad41ab81f2 0x25bc35f88af1876 0x31cc070809c843f 0x1a9c4f585bf08a2) (w 0x20e45a788330e92 0x2544d78d15043e 0x1284466896f0f62 0xf8c6f7409d8cf6)))) (q (q (q (w 0x132c343865286f7 0x6ac23e847b08e6 0x1d0c5b2809d06f6 0x26c410f8835106e) (w 0x34542f289eb0d4e 0x12843d88095135e 0x25bc46685cb10da 0x1ac48940958cf6)) (q (w 0x2644723814502aa 0x1f4c03186590a92 0x132c3dd874316ca 0x128423e847b08e6) (w 0x1c2a04ec67b1302 0x196428181ab829a 0xc3a1bdc5430a92 0x1a241b380eb0762))) (q (q (w 0x1c621d8c6510e16 0x15e42c581d91c96 0x11341d886550ade 0x21b4250868506f6) (w 0x1df44d8809d1302 0x1f1463a88090fa6 0xdee33d896f0b7e 0xec632588c50d11)) (q (w 0x19742c2806b0b15 0x5540a689130e16 0x150c2a48503028a 0x26b22cbc9b110da) (w 0x17540b48f1b0ada 0x15b603881db0526 0x192e1dd88470779 0x15b448982d702aa)))))) (q (q (q (q (q (w 0x27bc2648df107ea 0x17f41d8864d102a 0x19ec4c0886d0942 0x554385864a8adb) (w 0x2c0a325c52b05ae 0x244c0ed892d0b16 0xdec40a84c90c96 0x31d42cb844d0ada)) (q (w 0x1e343e287d31012 0x21b425085bf0d0a 0x26c404e898112de 0x162c344437b8cf6) (w 0x15b634288c503b6 0x244c38c82d711a1 0x26042508aa90ada 0x3a2b6c67b1362))) (q (q (w 0xec42708ecb0b26 0x1c7c398881f019e 0x55432589af0f7e 0x129448989eb05ae) (w 0x25c05180a5089a 0x20241bd8c750b2e 0x1e343e287d30fea 0x136c4d8809d0ada)) (q (w 0x21b42df86a70da6 0x26044b788cd0b96 0x1a1404a8e2100a2 0x1c2a1bdc67b0942) (w 0x31d41db83bd06ce 0x15b43e2878d02aa 0x21b4489888305ae 0x19ec4d8898112de)))) (q (q (q (w 0x76c27588da8763 0x10e41d880a3098e 0x26bc4d8844b08d6 0x29c46ce8efb0646) (w 0x172c2df837b0d62 0x38840288981119a 0x19ec2508685012a 0x159c2c08c1c812b)) (q (w 0x19ec72585d516b2 0x16043d5437b8942 0x125c80183f5135a 0xb740828b590286) (w 0xdec48988ad12b6 0x26bc26d85351cc6 0x19ac3a780a5136e 0x1b4c2f284010cd2))) (q (q (w 0x19ec2f885ef0612 0xdee25083430d62 0x17f461f8a1500e1 0x1a1435b86e68763) (w 0xdec25083430d62 0x364c50a83a4892f 0x414695831f0d8e 0x28c725805900e2)) (q (w 0xd22b6c3430d62 0xa7c2708701039e 0x1de440f80cd0de6 0x1efc38f84a50e62) (w 0xb040588cd91b86 0x2e9403841cf82aa 0x2b2c1cb88570562 0x15b448981cf12b6))))) (q (q (q (q (w 0x125c71084db013a 0x10cc4c0837b1362 0x23342e585bf0d0a 0x25425083430cf6) (w 0x342c5e88d2a813b 0x376c1c08e2913d6 0x73e1a18d311f12 0x26b434481f10b15)) (q (w 0x3438f8f51103e 0x256c16380b119b2 0x26c44db8913039e 0x29d40288e2709b6) (w 0x1a1404a8343013a 0x19ec46684a10b7e 0x16ea04ac67b17e6 0xd6c2f180eb06fe))) (q (q (w 0x1d243f987ff09f2 0xca4419855d009a 0x19e44b787671902 0x10d433d898110da) (w 0x220c588409d8b7e 0x419405181cf9226 0x1d245a784f901c2 0x19ec25088331072)) (q (w 0x220c3e88150858f 0x17543a48ff31226 0x3b4c3ec8cf90a5e 0x10e421a809d058e) (w 0x260410d84a10b7e 0x2bf45db409d8cf6 0x29c44d742c7858e 0x1a1435b8aff0dce)))) (q (q (q (w 0xdee33d89b10942 0x125e59b84e31031 0x2d3c3ec81510f51 0x14be40a881f14a2) (w 0x1d4496858b15b1 0x143c6638e268adb 0x33622c9c0950942 0xbac4ad858b161e)) (q (w 0x8ec66b81cd0566 0x1a1436a8a1d046e 0x14bc2b6423b9226 0x164c489823b136e) (w 0x21b43428a751362 0x12842878cc70a02 0x16fc5f981eb0436 0x8ee04a867b09b6))) (q (q (w 0x25ba297c8d11361 0x379c4db8cf915e2 0x256c3a48a510a5e 0x2e1c3e987d10f9e) (w 0x140448981cf05ae 0x2fcc250850f198e 0x8ec4c084db0b7e 0x2020e7c67b012a)) (q (w 0x1d242658c7507c6 0x20cc22684730e86 0x25bc10f8c19106a 0x26dc04e89af058e) (w 0x140443686471bce 0x7ac10d850f198e 0x260426d85bf17e6 0x28c33d80950476))))))) (q (q (q (q (q (q (w 0x256a04ec4a1039e 0x175449686231b16 0x5140a9806b0aba 0x2c7c3e380931322) (w 0x1d245a7843509f2 0x29c44198839135e 0x1a144db86e706f6 0x143c663850110da)) (q (w 0x26040f5821b0942 0x2744d881cf0476 0x1d0c26583e30ee6 0x16fc04a8bf309b6) (w 0x6645b9421f8cf6 0x157439280b90582 0x49c43687071fe6 0x392c2ea90888173))) (q (q (w 0x10d44d789eb2186 0x41944b78c750172 0x10cc27c80e10126 0x143c66385110a02) (w 0x8ec4c081eb0436 0x12840e780a30182 0x132c1f1847b0ee6 0x16fc5f98743099e)) (q (w 0x87c33d809509b6 0x162c4eb86888173 0x26440a2806b0baa 0x1d243e88b1f0f8e) (w 0x14043428aa90172 0x2fcc250850f198e 0x25411d898109b6 0x19ec04e89b1039e)))) (q (q (q (w 0x1a2467489f08173 0x275c832895b0326 0x1ac2ea892d0b16 0x26440a281530dd2) (w 0x1f1c7c2854301c2 0x1f143e984f9163e 0x28c04e89b10172 0x136c11d8981039e)) (q (w 0x7ac663821b17e6 0x21b404a85010a1e 0x16fc33d86850942 0x256050811c80d7) (w 0x2b7a04ec11706ad 0x1f4c2c890c50356 0x11ec5aa40b99012 0x13d4376412788fa))) (q (q (w 0x66621a8ecb06b6 0x1abc0d5c50f069d 0x22ea0e7c6d5148a 0xe743ca421f8a32) (w 0xb065d88f808477 0x19e433d806b1369 0xb1e0d48c0880d7 0x3b6c1abcb7d0a15)) (q (w 0x1a6443982f505de 0x38942b78d1f107a 0x24dc6af8eda86f7 0x13a44cd858f0b0e) (w 0x274471289b506f6 0x13a4858437b80d6 0x15dc76d899b126e 0x38944da85710aea))))) (q (q (q (q (w 0x1ac4e8837b137e 0x22c58e8a9e86f7 0x268474a895c88fb 0x3a544b044a1922a) (w 0x1c22297c919134a 0x113423984e50abe 0x11360aa8a990a8a 0xfa2b6c2c700e1)) (q (w 0x63c0c980b5016e 0x302201fc29b053a 0x267a2c9c071036a 0x165e4c0815512e2) (w 0x19fc6af8b93135a 0x26b413e81e08bc7 0xb842f189b10af6 0xec48984d71ee2))) (q (q (w 0x20f427489911492 0x2a12325c67f0ade 0x13a43258a7d124a 0x37d4712856f107a) (w 0x29f407d8a848c97 0x19362b7869909d2 0x19464c08b87133d 0xbbc17a89130542)) (q (w 0xa8633f895b0cfe 0x244c32cc87b0ca1 0x193417782f50cf3 0x192c4ad8df51c4a) (w 0x1d8c30d464d8cfe 0x235c1be843f0cfb 0x1f4c41a8c2311be 0x2c2c6e187430296)))) (q (q (q (w 0x19643a9851f16ba 0x37d434089b1094a 0x22b44db437d8cfe 0x244c1be8b931f86) (w 0x295c867899109ae 0x256c32682f3207e 0x19fc6fa8e250c96 0x32021bdc56f06f6)) (q (w 0x1b444db851f1782 0x244c2528af902aa 0x13a42768991150a 0x74047809109ae) (w 0x2e744c0869d1132 0x22b44ad437d8ade 0x20f44db82f511ce 0xdf40ff869914ae))) (q (q (w 0x15bc5ce869d1132 0x16245cb892286fb 0x3a0426e81fc887f 0x239c5b4443f887e) (w 0x2fc17a8be7087e 0x7fc34c8a57107a 0x23c2b78b9d0122 0x2da221fc37d003a)) (q (w 0x255a325c90f0b0e 0x25f44c98b9703c2 0x2e5c0f089608cb3 0x19642c389871376) (w 0x2be436880bf0c96 0x303c542803b05e6 0xdf421f84e909da 0x7862b78b9d0122)))))) (q (q (q (q (q (w 0xdf649985771375 0xdf61be858910bd 0x15e221fca750b09 0x19660f08d6d14ea) (w 0x7645e380b112c5 0x1b842bc88bd10d6 0x15bc17b891b0cb2 0x19660f0843f0d6e)) (q (w 0x1ad40f5827519ad 0x29d44e542758612 0x19660f086590b16 0x21ac2e080b11139) (w 0xbdc0f889631236 0x272c2bc858b03b2 0x10fc4d38659010a 0x784035856f0866))) (q (q (w 0x28c725408586f6 0xbdc5cb891a85ef 0x15bc2bc81d912c6 0x28a20ecc1e11312) (w 0x10fe18480710302 0xb7474381eb0d65 0x1ac21f8b9712c6 0x1ac1bd843f9236)) (q (w 0x2144c481d905ee 0x766035837b03c2 0xf8c27a80ff01e1 0x2d3c265830f0a8a) (w 0x20cc41c87430e82 0x5545648177106a 0xda443e88b910d6 0x76c035891b1312)))) (q (q (q (w 0xd0c66389770896 0x78404281d90646 0x12b2078c06b06f6 0x5de28785ef07e2) (w 0xa4c5ac84010acd 0x1acc2f88309014a 0x331c2bb89bd0ade 0x24d42c7899902ee)) (q (w 0x3c42c589cb1366 0xdec219806b03c2 0x12b6105807083b3 0x331c25680f500e1) (w 0x196684f844c89eb 0x28c149818300e1 0x1bf463a86591236 0x20e441d8749169e))) (q (q (w 0x13d44bb8c811066 0x7ac4d3821b1172 0x331c0ec85010a22 0x163c4e5899902ee) (w 0x262407889350b16 0x26cc43e8433010a 0x2161bd81e100d6 0x13ac01b8d7d01b5)) (q (w 0x372a01bc0a305e2 0x11cc39887790de6 0x55466c8dc30f7e 0x262415f88b910d6) (w 0x36e035891b0162 0x8c23c8963006e 0x15e4449858b0b0e 0x379c4d389cb0b0a))))) (q (q (q (q (w 0x7844d9808513a6 0x2161bd856f00d6 0x241c05f8b97127d 0x3db40ff8d611276) (w 0x250449084e91fc2 0x1a0c4a585870b12 0x2fa078c56f0122 0x256c48986df115a)) (q (w 0x3f847b6903303fe 0x2fcc6e141d989d2 0x403c0f0c98102aa 0x244c01d813712b6) (w 0x12944d68189058e 0x22640ec89910af6 0x4de2b780f10d3a 0x20ec5a786fd0e19))) (q (q (w 0x23c1d88cd51072 0x267c5f9817309ba 0x22644a2886d1226 0x7fc05f80f10d3a) (w 0x13a434986df17ce 0x24409b856f150a 0x7ac04a802e89eb 0x13e44d780e11cda)) (q (w 0xcb42a0899f0042 0x132c04781450646 0x321445283bb076a 0x1d0c3a486fd080e) (w 0x2d405b818f0326 0x2ab441a88331076 0x10cc28f88452042 0xdbc34e889910da)))) (q (q (q (w 0x13d406088530043 0x1b7c1598be71c8e 0x7fc3498699017e 0x24b454484e90afa) (w 0x22644a28137150a 0x21472e809101e2 0x1a742b7806b0866 0x312c2a4408586f6)) (q (w 0x252c7488be081e3 0x52413086cc831f 0x147449d41498a6e 0xfe1fc803e84c3) (w 0xaf43b987430a62 0x22cc4c48ed5106a 0x274c35980c5069a 0x1aa4420432d92c6))) (q (q (w 0x2edc45e437b83d6 0x2b144098bc706c2 0x389c48d886b0162 0x269c4b189d314ea) (w 0x1dcc3a1803e89eb 0x1dac4228473106a 0xaf403589991172 0x10ec383830e807f)) (q (w 0x1dd44e287410452 0xd8c5b985c70ee2 0x258c0c6816d126a 0xfc42c98c090ada) (w 0x25dc159844b08d6 0xa444c48323198e 0x21f467b829300b2 0x5842198df51366))))))))) (q (q (q (q (q (q (q (q (w 0x12fc03589a700e2 0x162e5288cd48a3b 0x154c31887dd13a6 0x3bcc20085cb0bee) (w 0x30242fe83f1198e 0x14740b881690ace 0xf9c25f84bb1b2e 0x1c46fa89b3010a)) (q (w 0x2f1a28ec06b134e 0x1842008ca10c62 0x163e2fe81eb198e 0x274c0288b8b1311) (w 0x17ac4e589c511ae 0x188c055858f0bde 0x154c1f683e10f32 0x26cc43e80850b96))) (q (q (w 0x60449a817102c2 0x1c40c181eb00d6 0x11bc77946598bfa 0x1f7c5b288350cb2) (w 0x132c3db87bb0e86 0x13ac20e891b1172 0x7ac035843309ae 0x103c1fa80710306)) (q (w 0x3e6c2348430883b 0x294145803900c2 0x7ac20e84c70146 0x60c2b385691812) (w 0x1c46fa818102d2 0x21ac43b441d8a3a 0xd0c01c87f51d2e 0x271410c84311426)))) (q (q (q (w 0x7ec02f85eb08d2 0x15a41fa85670bfa 0x143c26380a31396 0x36a486186e68d0f) (w 0x36ac35980c5069a 0x162376c1770a1e 0x17ac34382190972 0x5bc60481770dda)) (q (w 0x1ac2198df51366 0x1c420e81b30a3a 0xfe4383468780be 0x2a0438f830f002e) (w 0x1ddc45c89990e82 0xd8c27587710eea 0xc8c159830316e6 0x33dc14982911312))) (q (q (w 0x21f404284d70972 0x24d44d3807102c2 0x3c5a376c06b12c6 0x28c48d80b10586) (w 0x258c4bb86ed098e 0x5b40da8935071e 0x143c343818d0352 0x1c46fa89b30896)) (q (w 0x107428e806b134e 0xc0402884f48a3b 0x8c40b781a9036a 0x28a425e8f9b00c2) (w 0x107428e8cc70526 0x10766fa806b00e2 0x397225ecb650f75 0x336220ec06b083a))))) (q (q (q (q (w 0x2efa27acae1097a 0x255228ed09115b6 0x17f414d8f5f1efa 0x7ec0b78df3031a) (w 0x56404a80e10622 0x14744f5833500f2 0x20dc3b9874116ca 0x311445988351066)) (q (w 0x7fc5f480bf011e 0x2cbc35385cb0566 0x1b7c34c82ff0122 0x25603881b30d26) (w 0x59c10982310bed 0x2567e5809482b3 0x159c2a985fd1d1d 0xa4c1a48b5902e2))) (q (q (w 0x1dcc5b28cd11b2e 0x20d441b80950fc2 0x1a9c0ac808f1166 0x2442e58ce708d6) (w 0x7fc5f480bf00e2 0x12fc1f386930dbe 0x7ec2e340958976 0x1dcc3a0851d061a)) (q (w 0x31140d988351066 0x36447e68225011e 0x2441f88cc700d2 0x1b7c0ff80bf00e2) (w 0xc8c34c82b30d26 0x8ca034c4bb0d66 0x42445688a9f211a 0x40b414d8ae682b3)))) (q (q (q (w 0x2d940ac801d188a 0x3afc41a88370ee6 0x6340b685c7008e 0x10cc04a80691812) (w 0x2fc0388091010a 0x1a4c36f81ff17d2 0x1a620e86990566 0x1a0c04ac261127d)) (q (w 0x6241638a5703b2 0x1b7c0ff80bf00e2 0xc8c1cc41598d26 0x1bf407483b5098e) (w 0x2f2c138883b1292 0x24fc11989210d7e 0x2c05f80710d06 0x103c60441678122))) (q (q (w 0x391c23e8021031a 0x256c4c0892d128a 0xbfc0058167133e 0x2fa405f80910aaa) (w 0xacc34986df03fe 0x256a010c1590d32 0x9720b3c99f15ae 0x159c19385fd0f2e)) (q (w 0x6340c98cdf04e2 0x21344868911120a 0x25520d9c7370536 0x1bf41a481b31c7a) (w 0x22cc41a883b0ee6 0x7417a808f188a 0xacc0ac80690042 0x1a6405f8be90dbe)))))) (q (q (q (q (q (w 0x24404281ff0d26 0x2d945734021883a 0x1afc0fe8ad1106e 0x223c35b88c717d2) (w 0x34f46ac895680d3 0x25544b089091246 0xd8c3da415992b6 0x25fc27a897c83b3)) (q (w 0x2dca0ecc08503b2 0x24347b98911086e 0x1c40b081d9109a 0x2b8482441d9911e) (w 0x1dd43b98b650f1a 0x2140ec8b3f16e6 0xecc4c341d9911e 0x1ac0ac81d90106))) (q (q (w 0x23c27684e909ae 0x401c08f8091008e 0x172c03480bf059a 0x112c53886ad008e) (w 0x23c1918cc70d1e 0x24400e82930522 0x63425c84b509ae 0x13b40388c0902d2)) (q (w 0x107401084e90ada 0x260455680be80d3 0x1a0c3688bf312b6 0x1a417f89790d2a) (w 0x6342b684ed111e 0x107401084e91812 0x59c05888a280d3 0x3c7c48341d99226)))) (q (q (q (w 0x7f60ec86831286 0x9245ce82b32122 0x13b4604818d00d2 0x8620e802109d2) (w 0x3b8426e90c1120d 0x13540548aab06c2 0x20ec3a186fd0996 0x2fc5f486bb106a)) (q (w 0x400c1fa81ff0bfa 0x6d457a84e90ace 0x292c24085931a8a 0x24403880211492) (w 0x1d0c47b4021883a 0x126425288351322 0x23c1d8825d0d76 0x2fc5f4899f1eee))) (q (q (w 0x244042843303fe 0xe448984dd1302 0x2264723892d1492 0x3562034ca4b0d3a) (w 0x24844a089430a32 0x25144a5893f120e 0x2d9457083488467 0x92641a88370ee6)) (q (w 0x9862528cf315c1 0x244a188c6df05fd 0x2543418335915a 0x424436886df017e) (w 0x8d46a082fe8733 0x7ac1a781fd0472 0x424435686af0a1e 0x8dc6a042358566))))) (q (q (q (q (w 0xd3e84881eb03fa 0x7f2128c25103e5 0x1ac411e8251031a 0xbfc1638ff7069e) (w 0x8d415990910122 0xe6434a83ef0076 0x21b424f89ae846b 0x215424f894884a3)) (q (w 0x90413682510d06 0x1f144048c750cae 0x336481b4241810a 0x9467f4909102ce) (w 0xb1e4a586831131 0x38921a7c6330b91 0x19444ad44378042 0x120633f887b1226))) (q (q (w 0x13b427484bb8a66 0xbbc28ecedb09eb 0xa8422a463385c2 0xbbc17082f30c66) (w 0x115627684e909ae 0x12e4319c1690521 0x13a422a80711812 0x115621b8021083a)) (q (w 0xd5a25dc4bb1db5 0xbd4177883d0542 0x71c3e685528caf 0x102414f86f307ce) (w 0x1f7c39887790862 0x1edc3df849908e6 0x137466c85071b86 0x21402190bd215e)))) (q (q (q (w 0x2c44c589a91102 0x26d449b891d12ca 0x195c76d84bb0902 0xacc1778d1d05ea) (w 0x115434c883d1a3e 0x8620e8021086e 0xbd42cc85331db5 0x842cf82ef05c2)) (q (w 0x78625281e0883b 0x19fc489895b1322 0x16642cf8edb083a 0xbd417082ef0042) (w 0x17e464e8774883b 0x2b8425e86da886f 0x137c058843712fe 0x35642798a96886f))) (q (q (w 0x10de042843688ab 0x25f466c84bd1715 0x10dc4c789911252 0x265c26c8f9c886f) (w 0x10de21b8e81130e 0x1bf40a687a30c35 0x1fc440880f10a0e 0x35dc13884350872)) (q (w 0x13642528ae10a2e 0x2444482890f122e 0x21344868f7316d2 0x11c04284371226) (w 0x172c04784bd82b2 0x74299ca711b56 0xbbc17082f5083a 0x16842cf82b30d1a))))))) (q (q (q (q (q (q (w 0x243a20ec0210b32 0x21421b8653094a 0x7ac3e1443782b2 0x10dc2fe88310b82) (w 0x20dc3b98b650692 0x223c25e88b3106a 0x12c400e808f0866 0x2fc5f4803d098a)) (q (w 0x13642988884886f 0x244c486890f0206 0xa7437a80b1016e 0x1d0c5b28b4f0692) (w 0x20d441b88390ee6 0x2fa421b88b308a6 0x148c4478c4502b2 0x1b4404784b1017e))) (q (q (w 0x1664035801d098a 0x842d0859f007a 0x26a21bc41d0d2e 0x24b44ad89910a3e) (w 0x137c61a409b9226 0x19fc48e899b1c2e 0x26e05f808f0136 0x41418f83851a15)) (q (w 0x26c19c80c3051e 0x148c25d85231e9a 0xe1605d8b9e8187 0x166420e84370186) (w 0x30e010859f0b42 0x37d220ec67313a5 0x199c6cc44378186 0x36a42878a71098e)))) (q (q (q (w 0x862143c287198e 0x12f602f850f005e 0x1842fcc2311f35 0xa1c14980a5097a) (w 0xd0c2fc4287820a 0x272c5e589c4897b 0x12f40f58f07005e 0x1641cb80a513a6)) (q (w 0x41412c82870686 0x10cc21b89b30042 0xb6c4c48361126a 0x1c202cc06b0186) (w 0x342c6ce8f0706f6 0x2f2c1a789c484b3 0xe544e982591396 0xd0c77c831f072e))) (q (q (w 0x10cc21b89b30042 0xd8403580c3126a 0x17dc40086e684b3 0x1ac42d8846b0836) (w 0x7ac78386b3098e 0x5bc14482850306 0x16412c837b80e2 0xac415682db1312)) (q (w 0x2c44b1802d1b9e 0x10cc21b80210152 0x96603580c31236 0x3de42b80f70561) (w 0xab416d805906f5 0xb421b80c30866 0x36f202ccd050042 0x60c26386b3023a))))) (q (q (q (q (w 0x1c40b78289050a 0x2f403b8359050e 0x3dc02c82b10552 0x10dc2198021005a) (w 0x34146e740f78186 0x262207bc0f71ba2 0x16415482db1622 0x1b6c3a187d3030a)) (q (w 0x143c0f58cc71172 0x246c01680f70a02 0x30c21b89a704b2 0x41ec4e2405980d6) (w 0x3d2465989d3093e 0x7ac10d887d0586 0x1efc3bc8f9d1312 0x1d2427c80eb18ea))) (q (q (w 0x1ac45c8cd90f6e 0x8c56240f78a02 0x3e744c480f7126a 0x269c4bb891b1172) (w 0x2b12011c06b12c6 0x22e47ce40f780a2 0x258c01180f71312 0x246c21b897700b2)) (q (w 0x8e12c806b0186 0x71c3cc83ed0aa5 0x334379829f01b6 0x1cc43bc8473094a) (w 0x1edc3df8dc30fbe 0x269c45c8cd902aa 0x262415f89cb010a 0x1ac4b1806b1236)))) (q (q (q (w 0x4145728e5680b3 0x34ac4f4833b0bd6 0x27fc46b8361138a 0x1efc3a18779106a) (w 0x22e449a8b0b0586 0x16402881f113a6 0x31478385cb1396 0x96448d89b30042)) (q (w 0x258c21b80230686 0x12b202cc06b0186 0x1edc3a484f901c2 0x7ac4d388b919b2) (w 0x246c4b180590a02 0x8c1a1806b0186 0x12f48324059886e 0x1d2427c80e1063e))) (q (q (w 0x7ac45c86db0f6e 0x3361a185010a1e 0x3de1cb904d1595 0x22f41b08b9900e1) (w 0x3dc4e98bc71026 0xb44d380cd1e0e 0x1ac011834300b2 0x96421b80c30042)) (q (w 0x336a011c0c310d6 0x143c26383f1007a 0x3e24663835503b6 0x16605182df0baa) (w 0x379c5f48e350659 0x24d44cc8ce70b62 0x240c2fe841c819b 0x26245ac816b0b92)))))) (q (q (q (q (q (w 0x37041498ca10b96 0x272c66380611de6 0x3342cd841b07e2 0x365c49a81eb098e) (w 0x269c042807103b6 0x8c02c806b0146 0x8406184370866 0x1661788dea8047)) (q (w 0x258a01fc36f007d 0x274c4c4803f0baa 0x24d42d88de714ea 0x143c0f58cc700b2) (w 0xfe051806b0a02 0xb7c73383d5030d 0x19a419683530686 0x379c6ce8a751e0e))) (q (q (w 0x76c4cc89350b62 0x13b427588b9007e 0x84035802309ae 0xfe01184ed1bea) (w 0x19641488cf70605 0x63420f858f08de 0x1de441a82c3053e 0x1d0c49a87df16ca)) (q (w 0x168c3db87bb0f7e 0x336420784250b36 0x10cc26b802109e2 0x1c46cb84b5096e) (w 0x269c6fa80230972 0xfc48d89630162 0x60473540c380d6 0x132c0558406819b)))) (q (q (q (w 0x211c046411d899e 0x368c41581510bbe 0x1f4c32d84a31606 0x1efc3a18b650dfa) (w 0x9c42fe811d0f76 0x166c4e5841f1172 0x33449a84f1081e 0x30c0168f891312)) (q (w 0x1c425c8161134e 0x2146fa869d1366 0x135c13f80210aaa 0xfc48d887d0046) (w 0x223c299408d80d6 0x7428e40c38a3a 0x1664345859f0186 0x168401f80230a46))) (q (q (w 0x3902061c08d0042 0x2b0a08ec5cb0b8e 0x171c23784b316f2 0x17cc31889f882d7) (w 0xce4082809b02d6 0x1d7414782911b7e 0x35ec25b84b50972 0x8dc0f5409b8a46)) (q (w 0x30a0b5c1350eba 0x1a2c2d085990136 0xfc046859f0d22 0x8e01084330046) (w 0x2dc1ba81230e2d 0x73c2e5824101d6 0x369404786bb017e 0x42440fe8fe90a2e))))) (q (q (q (q (w 0x20d43df87790f4e 0x1b7c5f882510e86 0xf2466b403f9c4a 0xcf44798ff104ee) (w 0x411c252803f1752 0x3f8c68c82c70d22 0x369402386df17e2 0x1294823408d9c4a)) (q (w 0x3f8c68c82c7007e 0xfe7128da5008e 0x26e35781ab0d59 0xe340548813017d) (w 0xb415482ad06c2 0x167c26b8691011a 0x8c7f485990b42 0x233c795408d8042))) (q (q (w 0x2d943bc8361017e 0x1efc479810f063a 0x94401f90470f76 0x36947f18d19058e) (w 0x1b7c04d85cb17e2 0x290c15990911c4a 0x16842cf808d14ba 0x8c0108e250b32)) (q (w 0x411c6bb908e807f 0x389428080e9008e 0x3fa47f18d19058e 0x1d0c23f408d80e2) (w 0x141c404814d0ee6 0x35dc06c80f102f2 0x1a0c43689811c8e 0x30e26c84a50a2e)))) (q (q (q (w 0xed423f8299002d 0x1d0c37e814d0db6 0x141c07886ef0ee6 0x98413888091022) (w 0x21544a2893f1ebe 0x13647fd843b0186 0x411c2258517094a 0x45c4f58061008e)) (q (w 0xc8c11e84c7012e 0x1ab435885cb19ce 0x42440388161011a 0x1664163859f010a) (w 0xfc2d08fe31a32 0x38943468fe90566 0x24fa046c0210046 0x25144a0890708aa))) (q (q (w 0x1bec27980f08187 0x391c25284e502aa 0x1a0c4c889131302 0x30e7f180850186) (w 0xc8c06c8793183d 0x173435789131302 0x3fec06185cb07d6 0x34641638e25008e)) (q (w 0x2741f940c39fc6 0x2dfc0b7820d01d2 0x1e741a280711f9a 0x234174802d0186) (w 0xfc2cc85a10b3e 0x8c712868d1fd2 0xec4687408d8042 0x5cc0aa808f0a92)))))))) (q (q (q (w 0x264448984a509ca 0x8cc7f486830a32 0x2767f18d19058e 0x30ec6088c1315e1) (w 0x10cc12e83b1011e 0x43e3418271010a 0x17ac4f580a107e5 0x17f402385c10d4a)) (q (w 0x2742528fe904ba 0x23434b86d1017e 0x9c471280850866 0x16847f1803f211e) (w 0x411c68c8599058e 0x23601180210b3e 0x4c405f810f0465 0x3f8c71280c3068a))) (q (q (w 0x423c276868b0b42 0x411c04684a5007e 0x34642cc82c70b3e 0x281204ec0230042) (w 0x145c04e83451eea 0x1a2c2768fe90186 0x389401f808d09ae 0x842cf85a10b32)) (w 0x1ac0118e5d0046 0x43 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1677910021),(1,15906611389),(2,1842008533760098308),(3,1153060607593324731),(4,1148554809949536449),(5,136905305038960),(6,572017631923208214),(7,2804229382568962916361),(10,195720318353413),(11,732891939054790170753278222374),(12,11806208974138999431207),(13,1148550412104114359),(14,139104932552885),(15,3357600187830067519513),(16,1892427),(18,1139513522344337561),(19,9334908288042718789780),(20,569510453152200969753392349239),(21,1042422591397571160538325418075),(22,15503646887),(23,1139539913106489500),(25,145138219417609),(26,145140367032329),(27,110513066680473),(28,11275534473),(29,13423018121),(30,13423149193),(32,112712425496743),(33,9298023804343828840540),(34,224855362748446),(35,136905305702511),(38,1842014031989407748),(39,1148554810150625467),(40,1148557007965921461),(41,6491123774564741343056225133461536),(42,13577312605488175194160),(43,594281949503833081655927275608),(44,6936791018366443921556),(48,13691617436),(49,13577348635934931648585),(50,98966248071192),(51,1148554809949610153),(52,626472924070935558102415343691),(53,991307),(54,855785096552456355),(55,103366241058969),(56,162),(57,12148088997),(58,112163139526825),(62,1080969476504428716),(63,5192913425218427291850249063432344),(64,262466865186226009010262474756),(65,139096274894938),(66,860235),(67,15772115115),(68,1071986469458370723),(69,1720444882751332407),(71,16711630906),(72,16980582641),(73,1540282755513016339),(74,7084369478402897338420),(76,3122244538752548811469211866332736346296221700),(77,140754468831425),(83,98966516727957),(86,11437553313642614874137),(92,571694483292792574144806205945567454134276),(93,1121523313090666649),(94,10604445847),(95,17047691390),(98,1139540462862295221),(101,9187518980288985497753),(102,824258248953847956),(104,1121528813870129336),(108,13577312605486161862697),(109,614076293533110185760664248360),(110,423388946870231065),(111,1085498917742534847),(116,139103993307299),(120,279807698323455451099623194656),(122,1139522866850791579),(123,9408686257138436456600),(125,1121528813870055605),(128,11806208975238511067165),(129,1585329197550215197),(130,11476992165),(131,12986931214639371100181),(132,9445602264933326872727),(135,338961118187665371912319503065441735450665),(136,828761848044306584),(137,1058448727910678691),(138,9408979025202230337717),(140,9335047899631167250581),(142,1135039061050081389),(144,29231214808626033813761762493379106538569716686866),(145,1396146674501689375),(146,15704465514),(147,3837386689776158629963),(148,77078208523943437877567657),(151,130869688240410236721250326),(152,9445881512852389839031),(154,9335174003719268597912),(155,1139547607003373673),(156,10470252695),(161,927844889882189994),(164,140754602803358),(167,1135044010865533052),(168,12986931216290182045721),(171,10625612834976808796184),(172,72542928739298429591814198),(173,23576488659887274802208772),(174,105563922088092),(175,2080894),(177,9187559541276423348249),(179,188028703408228),(181,77380587629364176510951576),(186,188186835202940982906828505092),(187,1139543210634854601),(189,106394770149875215911051337),(190,12618392685119110053958),(191,188182603630526434778720468996),(194,846777347407716521),(195,94569275629730),(196,136904701190297),(197,98967590600869),(199,75264487572957242804011067),(204,148935539380082139480483219507895163115787212991493528989011730436),(205,13208364209916566954019),(208,10846928735012546469922),(209,56826565843476077074088676040313552900),(210,10847144912193109418018),(214,12618707923350741254214),(217,239480747441719316203998870967807102971940449055866935),(219,1040435979876753583),(220,77380661353286777963987112),(221,1035923583082487970),(222,1035927981128999074),(223,1035927981531660455),(224,12618653880154407501894),(230,1139516820879220900),(231,140204713017537),(232,96716463916145034140131360),(234,9335174007567559229593),(236,6715299444952977039398),(237,12148088985),(238,188024609267734),(240,7084058686042841473049),(242,210015244394575),(244,65289669010055928265121957),(245,16980353196),(246,15704498285),(247,140204444229785),(250,70124486763725866201800840),(252,76776087826057169565319337),(255,1148557009912398040),(259,471004797551800011190476262536428080349188),(260,13355951674954393362506),(261,846779545894019226),(264,1062978720179380407),(266,102266125508775),(267,1121499673590669460),(271,115461271264297046370148443),(273,13577312605488242360365),(274,1720480622986649710),(275,11806407135271785529389),(276,128452316392185424108691497),(277,1144028117692047542),(282,626472924071003117045568405656),(285,140201558532279),(287,932350688801276086),(290,4694447077409216937140328589461888693770067972),(292,63641658551931710634855655287265239099),(295,111225344855154132972478505),(296,188028703637656),(298,508967237945376841),(301,633902378470248627224138178743),(302,38387564232378274378547248),(304,279807698323500490395237417033),(306,1121523313023557785),(309,140754200363161),(313,11216124826914795126824),(314,633901773564405267666180472984),(316,864788446912544936),(317,130857656115370),(318,5213153742139295070122232398553224),(320,9187338836853646475416),(330,9408767320282461683875),(336,75264524642087425092788349),(338,6752323574330410852500),(349,1116998272918429749),(352,108210298305266000912113711),(354,1062978719508111523),(355,1121528260691198064),(358,9445881497456609804470),(360,1148519072331514008),(369,9408960974516548583576),(374,9445881522745444311193),(379,103366241099929),(384,74960485212608110951465124),(386,1720475121737015355),(387,129758144331946),(388,139104396091548),(392,636377653938087901299509362840),(398,1148557009912078523),(408,16040845467),(409,6287740118750135247876239363612676),(410,864774699862491191),(411,9187564026181669265561),(418,140754468823227),(420,93700606322080335839232059),(421,111234383782268798545731663),(423,1058472919918264490),(424,9445881512852389888186),(427,5111783787106125960126300939288700),(429,856686849419560108615469981700),(438,1396151622304178207),(444,1720444884227678255),(446,1080990365681262693),(447,1751970081485447198),(450,9187518990184590147737),(452,113262651236535),(453,7159945633242593186687325174964228),(455,1139513522210029732),(460,9482766001493847212184),(464,1053947876122378273),(465,11474370266987869167657),(466,131957302050973),(468,1071985916481077402),(470,225324432140012057319794999319),(471,21103786617748996635652149890716868673),(473,616566679245776803110150692919),(479,17047715935),(480,4685936921013544935465),(485,1144042963648618607),(486,8523323608043005337753),(487,1157531219791372454),(488,1121523314298642585),(492,4685968442364458041376),(494,8707921670211926048931),(495,111225344855139287552237609),(498,1896056129751384131),(501,1053952271551668296),(502,178125917454405),(503,140754200355017),(508,1540282755513393219),(510,4685941425714630352969),(512,1139543212916703420),(516,84628054292737532555870216),(517,13826064583),(518,15436726471),(521,99136086627472196728594502),(522,1153060608600146107),(524,8707854109071898132681),(527,74962256325246108887744678),(528,616564264678144460515865600166),(533,5030631862445380626379100524970136),(534,1153060608666935469),(535,127245050820090718509932599),(543,344406966280385292061948017570322137571393),(545,17979777208435132517813978581284559775602882834761503532572676),(550,479136183723396651758895032078049887854596),(556,58488242829943632366324622535810187268),(557,9335043405377388781716),(560,7379562404183682908215),(562,10201571352),(563,16912810024),(566,1148554810351952055),(570,628946084140271246014732943523),(571,1612349146718330953),(572,77077581330124838243049641),(574,4685882858026203275302),(576,105565331325053),(577,188023938154575),(578,1724939137335468105),(587,36574175475929235361177656),(589,1477237857684365320),(591,264946674236686412472698241028),(592,8486322012609848328257),(593,13577312605488242532429),(595,12396716465226540220488),(597,38386863026392951834222614),(599,5192893617573409665995122121490600),(600,1121501872479477896),(605,9298239987024232104088),(608,633902378322652150586527957175),(609,69520614010087631097741367),(610,1139547609419489461),(612,3383639),(614,7464521016093318549056308430864490),(624,1693419987324641305),(631,756673460700635161),(634,9298280528766727274609),(638,188186230407953749620159610884),(644,1024093),(645,9372081002115880910972),(646,120960775782469),(649,138553297830061),(653,140754199969945),(654,9298280541412788797622),(656,188022394380319),(657,1121523313090666648),(658,12987079833428081254431),(659,1540287703517167695),(660,255039224581488759049782706180),(661,1540281106245607449),(662,31132717844420014532386820),(663,8855256894084039442497),(664,1540300897455300681),(666,2080991),(668,1072084487135500449676905406486),(669,5192923328737376479802746553565336),(670,1044962119492493478),(679,255039224581425708654999519236),(680,11437274092115052650518),(686,1747438439814627332),(687,1769956437951479812),(690,1783467236833591300),(694,127558852608169),(697,1823999633479925764),(700,136355549855849),(703,126457259958377),(704,126455112474729),(706,136355549610089),(709,227057674862683),(710,136355549347945),(713,127558852608183),(714,213860246470686),(715,58033051491446370880528409),(735,991322),(746,103366375415961),(753,616566984023233690052806123545),(762,1071985916682657955),(765,1135039063399170213),(768,217708537167902),(773,111225344855152483705036847),(780,1612358492567167055),(781,215509513912350),(782,38085258972482823352860702),(785,1751936541212688388),(786,9372081033453237698744),(788,132507192058014),(789,9150575962442276470932),(790,1720444883825385563),(791,1148554810352058526),(793,828761848447000724),(794,463910897484898329),(796,140203773485214),(798,1153061707843354811),(799,139104932552794),(800,2842939),(802,8376907545761727824966402764660740),(804,6490997537323502481006968720310328),(805,75264487608969542115303448),(806,138549740413033),(807,231453305004057),(808,864746110210990105),(815,28413114401665662056882202),(817,4685968447862754467913),(818,197369250144329),(822,12618707953587311042585),(823,1787965338231652356),(824,1071984270166810824),(825,314470926191660845255132454953),(827,8518876981115260021151677093994500),(828,864774699728273463),(830,181974409265182),(845,824258248953872407),(847,1121527164602605737),(848,732894659248564759864371519496),(853,1053964920901877919),(860,1769950939722170372),(868,569503197641680691841238237239),(877,188022595977238),(878,792332405635386331264662855733),(884,34155142983842989261160452),(885,23576414872910430543773720),(887,3449129),(888,31132459499919444575141892),(890,8053252101),(891,579425458704307548468393017382),(892,99135754586078869688180744),(894,3547457),(895,3800443660383570960416),(897,3252489),(898,30528181147628708391256082),(899,225328059175747842285173432324),(901,279798025736176287515788148740),(903,1932058535269662739),(904,3991987215448883033055079640190167665730535428),(905,31435318297265438485676054),(906,500914421684384451661505010528647624491012),(907,126940679326662691903455254),(908,58035302350036322115895384),(909,1153058408301502617),(910,124825059142337090847719446),(912,136904768495769),(916,26598581893041405328302085),(917,3449113),(919,3514649),(920,3547417),(921,13208440776058035019814),(922,3547433),(923,11437553315291949621273),(924,11584965141593978265629),(925,38387564232361230203314217),(926,3547451),(927,3383643),(928,3416379),(929,3449175),(931,900825488791502881),(932,3416411),(933,855784546259722390),(934,3186983),(935,8744675528628954923189),(936,3252519),(939,77380587575312184889507992),(940,572007186361270334),(941,69952712599129700085655509636279975940),(943,1139511872942481556),(944,737333),(945,3219787),(950,3449141),(951,4169256927073422090265),(953,3449143),(956,3547447),(957,38387564200851427920691238),(959,61146779985817826301106511651669286921),(960,500914421684391887159832337281681493032964),(961,69825901174846),(962,33618462743591285044168301394951660523235204890628),(963,139103053455523),(969,3023169),(971,53171411944247781251359023818839785476),(973,38388006882157006745313305),(974,140754468823228),(975,76169706090039430431432759),(977,4382532011717853905142556598740806126390181892),(978,7261360160768187233310756407795716),(979,819754098428944425),(986,3468280653922062229529),(988,210562785673238),(990,7140002461224858981835270160842817),(992,188022595977286),(995,1585333595596881952),(997,194070715261001),(998,14315182367886666858500),(1003,111225861386504544165945392),(1007,3416421),(1008,3449189),(1010,108505261770028966407053353),(1012,4685981958111746547750),(1013,2892097),(1016,34156102462244348481626153),(1017,3416427),(1019,3481963),(1024,9408897950511454011578),(1025,11437553318590417379366),(1029,3023201),(1030,109411956134739388330729507),(1033,572007186361204758),(1037,13208440776058035019846),(1041,1540300897656700950),(1042,34155954726159423440871465),(1044,3416445),(1045,11806208974138462511129),(1047,207266465562718),(1054,1121523865061089461),(1055,19647258443769187041361961),(1057,136904701452472),(1058,210015244263479),(1059,34155143069421829622292484),(1060,633900564601858804672802234536),(1061,828761848514101396),(1063,573066081850701901132260924682485511692296),(1065,1121498018752151576),(1067,10403119255),(1069,1153061708111863998),(1073,1139547608412758169),(1075,9408897950512796254391),(1077,16644243545),(1079,84628054252212832960716820),(1085,8389427293),(1087,33618105931666944952287266946092745903124066410500),(1089,83571004702809),(1090,500916747894216876435001891181195474206724),(1091,31904879653170560464841916741084209207),(1092,60453006406314591116910644),(1093,819738699427684393),(1094,58488323952150779590877782870073745412),(1095,864791195288797241),(1096,7379161555224712519705),(1098,23576857594774246886965252),(1099,92366560895066),(1100,136897520074852),(1101,7969930301278451712136),(1103,136352864862297),(1104,455617248347862550193281753182),(1106,11806208975238511108125),(1107,409861654709723161),(1108,15435874357),(1109,32039338462695884650151940),(1110,864760954154835993),(1111,1720444882952609847),(1112,5152346103530618695671395117285410),(1114,5152356031837970888818363579826270),(1115,13355951675504417628234),(1116,16643981407),(1118,1080992561953177711),(1119,1121528813802274917),(1121,14094177263506634293307),(1122,815218059718959161),(1124,3407744429058831842530185397633080),(1125,594280739175979851533096312884),(1129,1148520721666203814),(1130,990902432094691476),(1131,210015244656747),(1137,170982581428279),(1139,756688307866116120),(1142,6715425574330248396852),(1143,572019281996062793),(1144,138554573168797),(1151,9372081006510034788455),(1153,1148547113099509926),(1157,10403111061),(1170,1121528813870047413),(1182,16712081588),(1206,13245226149773696229417),(1208,4612149939222692306976),(1209,60452932493201766074449961),(1213,8892402627246200119465),(1259,819747499278868537),(1260,864791195288543289),(1261,16644571200),(1262,1121495824360300692),(1263,1148554810352296158),(1267,314470926191660845254394208311),(1268,869299194237984922),(1269,139104127639708),(1270,1860047126223708230),(1271,3383607),(1273,93700237387201062685048934),(1274,13208377722364784074790),(1275,864790095777169465),(1276,1071985916615409820),(1277,1139541013624758459),(1278,11437445230550160171049),(1279,1396149973103861785),(1280,8781650092566125297735),(1281,3481959),(1282,7084369478403971285044),(1284,1148557009375445199),(1285,272378244514415684236087730212),(1286,1148554810352320734),(1287,1040445327000658083),(1288,1121523314097201315),(1289,13355951676603929239594),(1290,1071985917487964323),(1291,1135036313546236074),(1292,227055460089926),(1294,1153060608667033781),(1295,1148557009039663285),(1296,1121496924677259414),(1297,4685954937063872184382),(1298,1153058409308160169),(1299,1558366973414039626),(1300,103366241058973),(1302,210015244214327),(1303,1121528813937238197),(1305,3137879),(1307,3481929),(1308,77078208564479684828078267),(1311,1121496924677128255),(1312,1153058408301600951),(1313,1139547609419489463),(1315,140754200231993),(1316,136904768413849),(1317,1139547610493231287),(1320,3383679),(1321,594281948101790429818843988009),(1322,2941271),(1323,1121523865061073065),(1325,1139516820946329748),(1326,1139547609419489464),(1327,824258248953872534),(1329,1121496923871953046),(1330,4169446102449644970009),(1331,869299193969549462),(1332,210015244476478),(1333,1148524020402397338),(1334,1153058409375342773),(1335,1148554809747972277),(1336,140754468823221),(1338,16980517057),(1339,1153061708514517182),(1340,1153061707239137463),(1341,227057674862686),(1342,126457260343401),(1344,3481897),(1345,1121500773102297238),(1346,131954818482281),(1349,70126220762173494508462216),(1350,1139515171880214682),(1351,1153060604908732581),(1354,571992890763829273),(1356,12986931216839401283609),(1357,11806208971939909074975),(1358,1540287703718494281),(1359,11437553318590484504614),(1361,1121515067961417897),(1363,3186971),(1364,3449209),(1365,1040435979809480854),(1366,4685896368825085386790),(1367,136905372541121),(1368,4169446102450114789446),(1369,1153058408301600949),(1371,1153058408301519029),(1373,508967238280994889),(1376,194072326029406),(1377,1153061707843354831),(1380,25636626494),(1381,1148521271623344282),(1383,1071984270166646953),(1384,4685968424769855873062),(1385,869297544769233046),(1386,623991300414021920405813657724),(1391,13577312604388730675248),(1392,13577312605488510992457),(1393,1121499673590669476),(1397,108207494967673681188028516),(1398,14130498728526183071776),(1400,1720444882751332411),(1401,1139516820946329769),(1403,130857387475127),(1404,1153058409375244457),(1405,139102985756733),(1407,1720444884228071518),(1408,76776087826057169565311145),(1409,111225344864161882050142249),(1410,1148557009375518942),(1411,9187325324954648723604),(1412,13208440770560342220841),(1414,6641602579141110317219),(1417,495234050868793053816893931592),(1419,93091014622876103306715156),(1420,3449191),(1423,1585329197550370889),(1424,13208364209916567019561),(1425,1121528812863496373),(1426,1148554808674230456),(1428,106115490029737),(1429,231453506601030),(1432,111225344855152482161532969),(1433,140754602672239),(1434,1558330689530331227),(1436,131405465313438),(1438,1148557009912447198),(1439,12885680192),(1440,13245271212161739063376),(1441,3137905),(1442,210015244263455),(1445,9408974497960619925628),(1446,13356014728647979868234),(1447,3514721),(1450,4058752127208505671750),(1451,4058752127208505671753),(1452,94569275646117),(1454,572019280989249609),(1455,4685981958111276761161),(1456,1720444884026400827),(1457,12101573076292876181572),(1458,3481969),(1459,8855513644349823500479),(1460,136905304703000),(1461,1076482920313839767),(1462,119305065414728),(1463,9445881516151394648251),(1464,1153058409979224233),(1466,11437445232199628939305),(1469,911196413097328924447967518744),(1472,1585455091228991520),(1473,76775645018622210716713012),(1474,616563659809352239834249511062),(1476,11585127268431583174682),(1477,111225344864161881848815657),(1478,4685981958111075434569),(1479,2535581008154782303482700324364329),(1480,1121515067961442473),(1481,136905372475561),(1482,1148548761762881719),(1483,69823350890521),(1484,1058450378654703779),(1485,1720444883825385566),(1486,1139547610493231285),(1487,9187379368700537012377),(1488,38387564223372725263777840),(1489,9372081028507380973679),(1490,855787295844130979),(1492,1139547610761666747),(1493,128452205653182433972502536),(1496,1396176911138742319),(1498,1067481766225600674),(1499,1139539911093215405),(1500,132507057873052),(1501,15680241428791552679983),(1502,127558852329543),(1505,1396149973036736537),(1508,9445818460807802511536),(1509,38387564218865824484016169),(1510,1135019818925662388),(1511,11806208975238779543577),(1513,1080992565509857381),(1514,1058449279075770522),(1517,9372022455321329320094),(1519,819747501359702073),(1521,106115221594269),(1524,2080863),(1525,12080373812),(1526,140754468700269),(1528,140754200043673),(1529,819295),(1530,140754468823233),(1532,9187379374198095151257),(1536,140754199961753),(1539,927847638929727662),(1540,127558852608166),(1541,228706942304350),(1542,11437553315291949621270),(1543,1080973868778971237),(1545,3137857),(1546,4169428083103199092809),(1548,38386863175029883291574331),(1550,579425458704555281634485403748),(1551,11806425149670160670745),(1552,96718234826099057001693225),(1554,12986931216290182438985),(1556,562985691509088281),(1557,109962438058089),(1559,5111761500859396944701739247140916),(1560,12987016786332638322713),(1562,5152356017329090102952546490105944),(1563,9187559512685564264510),(1564,756688303973269527),(1565,864793391560163391),(1568,17046470751),(1570,1144019870952112191),(1572,8855473082259450224692),(1574,180876575752265),(1575,1261091464453488645),(1576,9150639029325103300719),(1577,1540282755512967187),(1578,13826089157),(1579,9408708773487305867414),(1580,9371630597066857840662),(1581,130303403532450),(1582,1080992568865316964),(1584,4169428081452656173081),(1585,111225861386504544165683241),(1589,1445689569273405466),(1590,1585318751787130912),(1591,812120101089475198925517692953),(1592,1878052727767515162),(1594,1558297154224087069),(1596,11806208975238712434713),(1600,1720444882952659003),(1601,1053947873505157184),(1603,2892123),(1605,96718751334932021290401817),(1606,13208364209916566904867),(1608,139104059367485),(1609,111225344855152482161369129),(1610,1720444884228038747),(1611,38387564160299237716172841),(1612,1116998264529788969),(1615,14094456525174022652028),(1616,9335133493865227919517),(1617,633901773527696444696206721204),(1618,1080967826297438376),(1620,1139547610761666741),(1622,1072084487135500449676905406489),(1624,14832353435),(1627,1121500773102297254),(1628,1148521271623344298),(1629,101717107974233),(1634,1540282755513311263),(1635,139101912670389),(1638,3837386686476415451158),(1639,103366442524825),(1641,16912908340),(1642,210015244632155),(1644,188022595706905),(1645,65289078637662383513960584),(1646,188023401308233),(1647,96718234826097957422948393),(1648,732894659248564759864371609625),(1649,1153058408301404313),(1650,115461787755114508074049590),(1651,15906439365),(1652,864793395251150911),(1653,4868347815329774526725513747595316),(1655,1585329197416144969),(1656,869299194237984938),(1658,8855491096657825472564),(1663,93700237206988899412795433),(1664,1148544913472209071),(1665,594281948396938321806205059124),(1666,12819038359),(1667,101167352037528),(1672,1148554809680863401),(1673,1148557008704118959),(1675,1153060609002799291),(1676,1474685),(1677,4058752127208505548825),(1679,1121523315305259177),(1680,1067465274222354596),(1681,112162871140533),(1683,1062978718233223331),(1684,13355951676603929239626),(1685,1139515171880214698),(1686,1153058409375260841),(1688,869297544702107805),(1689,235851351785494),(1691,1891581668591411255),(1692,111230547431525696353960026),(1693,16913072200),(1694,12214591542),(1695,14462751801482010001480),(1697,869297544769233062),(1698,136904701305001),(1699,6490965355116636272063490575269944),(1701,16912261210),(1703,12618144960200965816393),(1708,34155881069794665024528409),(1709,1121496924676415527),(1711,1121528813870031017),(1714,188023401332809),(1715,1139541563380416668),(1716,75264155603631956639121576),(1719,9298154414233064259756),(1720,9298154414233064259749),(1721,9372026958915654115383),(1722,77380661380294631497326750),(1724,1121496924677259287),(1728,9335137999664885350570),(1729,1720514712544706622),(1731,1139547608412856473),(1734,139103053521083),(1736,139101912670395),(1737,12819071131),(1738,860290895471526044),(1739,1139510223138218132),(1741,1153060605445644459),(1742,140754468872373),(1743,1153060609002799285),(1744,1035932929870856359),(1745,11806425149670294888473),(1746,139104932946113),(1747,1148544913472151727),(1748,1053946229137195179),(1749,140754468831413),(1750,140204444623049),(1751,74960485203600909750173756),(1752,8633941001195530043449),(1753,864791194214801465),(1755,136902688039081),(1756,77380440014875341092094105),(1757,1071985917487956135),(1761,423382349129187353),(1762,4464621008333893345305),(1763,1080961229026295973),(1767,1040432131384615062),(1768,1040435979809628329),(1770,633898146676441610717519790248),(1772,7600927854263769931926),(1773,869298094726373530),(1774,17046683769),(1777,15533194430344835301432),(1778,15436062822),(1779,140204713058485),(1780,732894659137884303668652851236),(1782,140203504623791),(1784,188024609267782),(1785,130857655976106),(1786,2064632),(1787,129758144356522),(1788,102815747006615),(1791,76776124715054914449670331),(1792,16643817561),(1795,70730646521744047106408486),(1796,314470926191660846905272549449),(1797,1080990367828803655),(1798,628946084140262173389234094118),(1799,7139687982440575868690553035563033),(1800,5152326321277028120725771625676888),(1801,14130714902957698392089),(1802,16040845470),(1803,139654889177183),(1804,138550545711205),(1805,16912908412),(1809,1053968765165625444),(1810,2064564),(1811,106115490029721),(1815,108207716346633461786116148),(1816,16107044917),(1817,579425458483194352749970784356),(1818,16644636761),(1820,76775645036653103243755572),(1823,129758144225455),(1824,138554573144173),(1825,1148531167496462499),(1827,864783495015989297),(1828,1135019818925662394),(1831,9372081025208846114927),(1832,1121528812863496375),(1833,11584848046354197815322),(1834,108207716346633461786214464),(1836,115461271246285946663985246),(1837,1062978718233256111),(1838,16644472952),(1839,2031796),(1840,131953475952752),(1841,918837140468826260),(1842,9445881515601370595518),(1843,100617461989529),(1847,9408979025202499076286),(1849,111225344864161332294164521),(1850,9297969753449839763493),(1851,115461049885357062149365854),(1852,9298023806541174374463),(1853,1004407182790664358),(1854,103372455772001817831653464),(1855,680113370104029272),(1856,16107044959),(1857,9371810783939215573055),(1858,12214837302),(1860,1144046262788341919),(1861,4685981960860928122921),(1862,1121515067961319577),(1864,8855301946572114747451),(1865,103371643980144692064665688),(1868,7379562422875380580415),(1869,9372062992111256789054),(1870,8486367067297953923135),(1871,115461271246285942704291899),(1873,8486367065097252626491),(1876,15436513382),(1877,1153060059783823553),(1878,1148556460156453057),(1881,138553901613158),(1883,623994323835375601401323315324),(1885,1058450378587398298),(1887,115461271264300344905031774),(1890,14094393464882962882654),(1891,1148554810352296126),(1892,1148554810351902895),(1893,13355951676603928895533),(1894,9371999958214516908136),(1896,9445818463006825767088),(1898,9372062987717371166783),(1900,138554572701808),(1901,16913399920),(1902,1121528811856789657),(1903,1144019870682701883),(1904,927846539149631651),(1905,1135017065582485575),(1907,4685968450062046019646),(1908,911196413097193766978170208360),(1909,101167352037399),(1911,13208377722364716572713),(1912,14315177848892333588552),(1913,1139540462862434485),(1918,6288161064911564122943093981323323),(1919,767597786244073872459924201513),(1920,1153058409308037273),(1922,990910679036272788),(1923,1139543212514050236),(1924,1612349146651205705),(1926,15385093524711979917386),(1932,693304457154453901099019993108),(1933,93698835389605563578744891),(1935,409858356107591705),(1936,1121523315305275561),(1937,103371643980136991590907944),(1938,76171108344352201986490524),(1939,1080995317913796767),(1940,13208904645170453839910),(1942,767593555003750291345859493947),(1943,767595366990482119991082410043),(1944,767595368392479715489584840816),(1947,16913317990),(1948,1144042963648503908),(1949,14966964415),(1950,12986931214640378028061),(1953,14130701413602044600361),(1955,5050773132073072317546843935146087),(1957,14130498728525377642521),(1958,1148554808674230453),(1959,1135039063399309484),(1960,1144046254197366884),(1963,126455917813862),(1964,1153061707239137467),(1966,228706942173246),(1967,911181903994965917928767979572),(1968,1053941276435390516),(1969,9187397382548686577800),(1970,16107602032),(1972,76776087785532470036988028),(1973,767599597861852779397077336086),(1974,136902687924377),(1975,810731500172943415),(1976,1153058409375260853),(1979,38386752372952306028978201),(1981,1080990367829262441),(1983,210015244607591),(1985,1135039055814860873),(1988,1139516820879220884),(1990,1148554810351870127),(1994,1612350796388425801),(1996,279807698323495990642088534057),(1998,3468384238362692083737),(2000,886423103283045288725422334016),(2001,792336032412845175152186916905),(2002,16912924726),(2003,12885925952),(2004,14094370921041806483550),(2006,508966138702258249),(2009,2292184664666115886695801392857120),(2010,1612349146718330947),(2012,1153061707306221726),(2013,13208904694653712138340),(2014,72544183289042124896305216),(2015,9445881505703886594222),(2016,623994323983120696275337805948),(2017,1148554810351853737),(2018,1720514711739228260),(2019,855787295844139173),(2020,9298226471827102138524),(2022,103915929796773),(2023,1080992565644075062),(2024,11437274093764252966934),(2025,1080992565509857332),(2026,100067638550582),(2028,111225344864161332093001769),(2029,7464521014882104927849273736601665),(2030,7464521016093318404939470550638657),(2031,7140002462433784981621373026418776),(2033,12080971816),(2036,1474650),(2038,16913006656),(2039,11474739607242592477278),(2040,1139547607875961019),(2041,30226023524740091458338844),(2044,1153061708313125023),(2045,15704948842),(2046,111225344864161881983033385),(2047,16912678936),(2048,864793391560081471),(2049,127558852665510),(2050,140754603065503),(2053,1139539913106489517),(2054,1139547609687924923),(2055,1139547610426122409),(2056,38387564146788438833963033),(2057,1121523314298724505),(2060,11437801064401698537525),(2061,11437801079798351298622),(2062,127558852403371),(2065,1121528813937238199),(2066,3837386689776158580774),(2067,1121523314298626201),(2068,5111662454170573231070954434371678),(2070,93700606277005850618298406),(2073,140754200109225),(2074,13208904694653712138365),(2076,140754199847065),(2077,1544786355140821024),(2078,76171181937670413842841712),(2079,136902688022697),(2080,138555176853673),(2081,10200981528),(2082,594280739175997859333462286438),(2083,13423247432),(2085,9150269673678358126647),(2088,141304358969524),(2089,4868352778877179779426981237825672),(2090,864783495015604273),(2091,911181903994965917928767979624),(2092,1148554810352263390),(2093,1148554810352263352),(2094,623978001565815269944663613505),(2095,13614206093635862962250),(2096,83569595129889),(2097,111228554966928626138579008),(2098,7527113854721228750996),(2100,1135044010866049207),(2101,1135043461243666541),(2103,8539463953590726873444568101748809),(2104,111225344864161332294328365),(2106,34156213174257080894832713),(2108,13208922725546103521386),(2109,140204713009345),(2111,475423986818733682331839037460),(2112,626470204172389951060542136468),(2113,1261043633482833940),(2114,9408920470160737034395),(2115,96722920871109212194504764),(2117,1148518522038804630),(2118,12885426229),(2119,12886376512),(2120,12215287862),(2122,13614206068893830946841),(2123,1153058409308135593),(2124,911184322289079305327239561257),(2125,1153061707239088311),(2126,16107118704),(2128,14966964375),(2129,886440030384639507981885308966),(2130,1024090),(2131,77682819084256289469407385),(2132,105565196689472),(2133,1148554808674230455),(2134,100064081731638),(2135,1135012669415194657),(2136,1121528812863398057),(2138,864791192536825919),(2140,76775607953990680858509482),(2142,16912449631),(2143,14130714927699797540937),(2145,1148547663124029642),(2146,12987052825575151968288),(2147,1148557009912447166),(2151,136904768422041)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2223197 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ff2011c05f0a25 0x282c58c854d1012 0x844de80851642 0x9c403589631366) (w 0x25dc1b48e9a807f 0x10cc77980c502ee 0x1ac4e98021137a 0x1844458408d9bea)) (q (w 0xacc0cb847c813b 0x2862ea8ccf12c6 0x1bc2061c78700e1 0x2d540ca80af0156) (w 0x274c30387e9001a 0x246c43588b900a2 0x29d41a68e271396 0x844de887d010a))) (q (q (w 0x58449a89b3134e 0x37d4061806b00e2 0x5e6303867282e7 0x28421d84390139) (w 0x5e44e585e5138a 0x21435985cb0782 0x26cc4d38021137a 0x30c0388161126a)) (q (w 0x274c0b989891bea 0x5dc74d409d80d6 0x331c01089bd0866 0x2741a1897706d2) (w 0x5cc4c489d31bea 0x10644cc40a180d6 0x97433185cb0932 0x272c138860702f2)))) (q (q (q (w 0x274c04e8cc70142 0x844de80850866 0x37d40618935134e 0x27603581731312) (w 0x63448d82df0529 0x2c6437e8559183e 0x12a432d88091022 0x1acc23783230932)) (q (w 0x844de80850866 0xfc1f8827100e2 0x272c06181731312 0x24d46fa809d1bce) (w 0x13ac21540a180d6 0x2c642ab83f5084e 0x172c23486551012 0x16b44de80850142))) (q (q (w 0x379c4e582710042 0x262449a8df5013a 0x2861f8806b02e6 0x17fc4e285eb0b81) (w 0x10cc05081798bfa 0x379c4e58021137a 0x2860358df5013a 0x17244f581051451)) (q (w 0x331c2fe85ff138a 0x9120c1c0c31de6 0x554093815118da 0x246c4358b4f05a6) (w 0x19542ea8809101e 0x172c45c8183007e 0x2142198cc71de6 0x269c01089bd10fa))))) (q (q (q (q (w 0x30c03881611366 0x2746f389cb04e2 0x5cc4c489351bea 0x1994784403f80d6) (w 0xfc050899902f2 0x269c01089bd0866 0x2746f389cb1366 0x1d5a01fc06b1bea)) (q (w 0x143c03a409d85da 0x271440688b08143 0x172c5dd80750bd6 0x1fcc01f80a10d66) (w 0x11ec39988371066 0x20d458c881b07c6 0x181c4d385190d76 0x844de89d31366))) (q (q (w 0xbdc6fa834d00d6 0x28601f8df5069a 0x5fc1c78c7512ed 0x81c1f6855302e2) (w 0x2b845dd81fb02ca 0x172c5d08a1320e2 0x1b9c5388dab138a 0x128c23d80a11312)) (q (w 0x1fcc5b287331036 0x20dc3f08b190e92 0x146435d88351066 0x9fc4d3887d010a) (w 0xfc0e189b31bea 0x26f44e986070c8e 0x383a050c06b0042 0x227c3e58173894a)))) (q (q (q (w 0x269c01089bd1332 0x56a0bcc06b1236 0x31c8518a1302ca 0x1cac58c87f31776) (w 0x2143e987d10faa 0x27142ff864710fa 0x6820bfc06b137a 0x284c2ae81650e9a)) (q (w 0x1fdc5dd90712146 0x21f40428b651406 0x26f44e285ff0c8e 0x2c64851418380d6) (w 0x297c32a818d1012 0x31c29580a90e16 0x5440c1872d0f76 0x191c0e1887d02fe))) (q (q (w 0x258c042812702aa 0x27142ff84350876 0x284a063c06b137a 0x1fcc2ca90a3048e) (w 0x2024403852b1632 0x3c0c190710f76 0x17fc21a8647010a 0x1c0403589bd138a)) (q (w 0x14ac2ca400f806a 0x1f4c3ea87431776 0xd4380800f02a2 0x25c05289eb018e) (w 0x21409385cb0386 0x1c2007c06b137a 0x36c4b1800f019a 0x26240e188b910d6)))))) (q (q (q (q (q (w 0x84207806b1236 0xfc4d98df5134e 0x3e035898902f2 0xca40738c6b076d) (w 0x2b7c3bf8548806b 0x2d943e984170826 0x33743dd8743189a 0x266471a84a507fe)) (q (w 0x262400788b9006e 0x269c01089bd010a 0x172c035803f1366 0x14436a809c801f) (w 0xfc6fa800f05d6 0x1aa402c400f8142 0x271202cc0a303d6 0x2ac42fe809d8b82))) (q (q (w 0x38d425283ff16ae 0x10cc45c80371332 0x26cc01089bd010a 0x31e007806b007e) (w 0x10cc2fe85ff0139 0x1ac01089bd001e 0x7cc14281f6813b 0x156402a818d04c6)) (q (w 0x1f5458c8b65013a 0x16ac01d81730fa6 0x26f4042840f09ca 0x191c01f89a70042) (w 0x246c05081cf1312 0x37d4359806b018e 0x1d0c36d4055801e 0x152415587d30152)))) (q (q (q (w 0x126425482dd0476 0x11bc45c886b1b5e 0xc8c02a899907e2 0x10cc3598ef3018a) (w 0x246c0aa803f134e 0x3c0e78989018e 0x30c0358df50142 0x8842af400f9bea)) (q (w 0x31b40a883b70776 0x2b45a786fd0c36 0xafc16088391076 0x2144b18ed50116) (w 0x5544e9851910fa 0x2c643b9806b1312 0x27618486b280ab 0x61414781eb014a))) (q (q (w 0x15469b40a185ba 0x246c44f80a112c6 0xff453a8989007e 0x146401089bd1332) (w 0x3c4e58de713a6 0x21403589a71bea 0x23202ac03f05ee 0x367402a86a90d4e)) (q (w 0x272c6f38a751312 0x1560358df5001e 0x5dc66382f7087d 0x29d44e9898900aa) (w 0xfc00789cb1bce 0x3e03584331bea 0x66a01fd0bf0c59 0x1c1c073849f0c26))))) (q (q (q (q (w 0x10d421d808501d6 0x54c0a6878080ab 0x1ac0078e5c811b 0x13e43208e52801f) (w 0x15633b8b1900aa 0x2440a48b672009 0x265a050ce6f0da2 0xd8415440ad9a36)) (q (w 0x3362958442818f 0x2da44cb84e51c21 0x664629870e81b7 0x81431180eb0a7e) (w 0x16ec2ae870b06b6 0x10ec21c8c7520e2 0x3ba400a86550ca6 0x1d0c3f088391a72))) (q (q (w 0x20cc3f987490e82 0x2bac41b8b650946 0x2fa476288351632 0x173483c4179810a) (w 0x74047817902ff 0x395434180db1c5e 0x3b1441a8b1915d6 0x2440238021010a)) (q (w 0x36e0078be9017e 0x5ae36f8bf102d5 0xb1c7fd8e09208d 0x1b7c04d85cb02d6) (w 0x11c34e808501b6 0x3c5f480bf0122 0x9445198afe8137 0x131452182c71ff6)))) (q (q (q (w 0x13a4048869d1b0e 0xcbc1b9849e81b7 0x244c84381951b46 0x21b44d689811c0e) (w 0x415c7398fd30b9a 0x2141288db71fc6 0x24416380470042 0x3c7f48ffb0d3a)) (q (w 0x634063879682f3 0x214c0ca810f0592 0x260460e8e071c8e 0x17344368029135a) (w 0x3f8c82b8e731fa6 0x3fa40bc80c11d1a 0x1a7404282c71ff6 0x1d0c06d84e9008e))) (q (q (w 0x1bf441b8b65106a 0x2440108ec51076 0x429c6dc40c7801e 0x43e81f84e90122) (w 0x5e67a38d05196d 0x547b5852d1245 0x223c7d085cd1796 0x2fc0bc8c1d188a)) (q (w 0x24c20bcc18d011e 0x268c4c289172022 0x5e604780bf02f2 0xb4c0e281c9109d) (w 0x5547bb84dd05c2 0x261c0418f311266 0x11ec1f1817916d2 0x43c82285570ab2))))))) (q (q (q (q (q (q (w 0x31c00e903f011e 0x20d43f087731632 0x2fa404d80db1d8a 0x11c010808500d6) (w 0x26e00780bf0122 0x3cba063c6451009 0x26ec4b089330746 0x1abc6c686ac81b7)) (q (w 0x2dc0a5812e82f3 0x1a0c2ca8707120e 0x406c2ae8203040a 0x5463a8ecb0b76) (w 0x1f7c3a487f30ef2 0x145c12887b70f7e 0x3fa4848843b086a 0x172c04782c71ff6))) (q (q (w 0x7bc18e816b071a 0x11c34e8085039e 0x11c473783610122 0x84007809b0142) (w 0x3f8c84a90568307 0x346c8238199a066 0x66e49f8907128e 0x244c68d81991321)) (q (w 0x66c34189ad1302 0x6661638fe90a2e 0x133c2958ecb0885 0x1d0c58c87f3169e) (w 0x66e4048807101e 0x1cf465687390e15 0x54429586e88343 0x182c0d087db0f7e)))) (q (q (q (w 0x66c83886530caa 0x243c1f1843502aa 0x263c432897d132a 0x66e0428b5716aa) (w 0x6863de880b15c1 0x2140cd89831326 0x6ae28b898e8337 0x6ac55d85171341)) (q (w 0x135c02380210336 0x26ea0cdc00f09d2 0x66c5b48e81015a 0x23c11f8ab709d2) (w 0x1a740428199003a 0xd843688091008e 0x26c05084711cde 0x2b60c18021001e))) (q (q (w 0x3aa40cdc96d1ddd 0x3fec7f182b32122 0x40e4005851b1802 0x26020d5c4ed0e36) (w 0x145c43689ad00aa 0x140404785cd0ba6 0x3fec7f48fd30646 0x1abc3568179058e)) (q (w 0x6ac05685cb1b56 0x1b4473783610306 0x24434e80210136 0x1ff42f04055801e) (w 0x55401a821b0ae6 0x1ab47f4808f03d6 0x172c2d9869d068a 0x260448982cb10da))))) (q (q (q (q (w 0x22aa01ac9451b4a 0x1bf42ab88a5044e 0x1af441a883b1632 0xd436880bf1ea2) (w 0x25144c089130596 0x16cc048808510da 0x114c00780551b4a 0xe646db8b82806b)) (q (w 0x20ec37e8da31fc6 0x1b4405f86070d7a 0xe9a04dc9070122 0x2fac06e40ad9d12) (w 0x2b431b823b2122 0x14040f5822f0b8a 0xd143ce86ad1cb6 0x1a0c49f89070136))) (q (q (w 0x8421985cb006a 0x3c02a8da50122 0x3762fe81988137 0x26020bccfa3127d) (w 0x3f8c0bc86830dba 0x2f43a08a630f16 0x23c0fd8215061a 0x52411f85c90646)) (q (w 0x37480285c10bda 0x1a7401080850866 0x1e741a28da50122 0x66206ec00f00aa) (w 0x21406e80bf0c0e 0x3694048869d0042 0x37604d800f00aa 0x2b848238db70731)))) (q (q (q (w 0x1af441b8b6520ae 0x37436880bf0c0e 0x1546d280850136 0x1a0c01a409b801e) (w 0x2147f1905702f2 0x20dc5b280551b4a 0x181c35e883b0dfa 0xd600786d1017e)) (q (w 0xe643c18db7208d 0x3c36880bf006a 0x181c86380be806b 0x12421e40dd8bfa) (w 0x3ac30d87630d72 0xf8c123816501da 0x155c186830f08f6 0x20cc58c87410ab2))) (q (q (w 0x171a024c085106a 0x172c35681eb045e 0x10cc01a879d0332 0x24434e8021010a) (w 0x26c06e80551b4a 0xd60108ea9001e 0x40fc28f84dd0f79 0x2d3c37e8da3125e)) (q (w 0x245404888391076 0x26c57889a08137 0x26e00e808f1306 0x32b419384430019) (w 0x24ac251804909ba 0x20dc5b2892d10a2 0xf8c23d8839169e 0x21441a8b190aae)))))) (q (q (q (q (q (w 0x20ec37e8da302aa 0x3a4a06ec6070d7a 0x1a6c006417989ba 0x1e0c26e8179131e) (w 0x23c2d980dd207e 0x15640c68743003a 0x20d40428b1917d2 0x369404d86070d7a)) (q (w 0x29c43688021017e 0x3760078055006a 0x31d425183270101 0x2444489884d0092) (w 0x23c2d98be901ba 0x2d944198749003a 0x155c1f1847b106e 0x1af441a80851632))) (q (q (w 0x2fc6d2809b0c0e 0x15401a8a710da2 0x2552024c021001e 0x137466c800d1af2) (w 0x1d0c024897f121a 0x20d458c8559031a 0x26c30380850d7a 0x1b4405f80211b4a)) (q (w 0x3c02a803514e2 0x20dc5f486ba806b 0x32dc0c687331406 0x3b7c74e8c3b0c0e) (w 0x29c404786d1017e 0x1261b08da5003a 0x23c61d83692151 0xf8c33e843c8103)))) (q (q (q (w 0x2d942ab84a308f6 0x1aec41a88371632 0x21434189471892 0x1a3c17380688137) (w 0x15640c682a90d1a 0x3d4435d88351632 0x3fa428c809b135a 0xdcc1b8836f2122)) (q (w 0x21435b8081068a 0xd842d980910042 0x3c02a8da5211e 0x3ecc229843c80d3) (w 0x186c1f18e470ec6 0x411c0938b552066 0x346c165815509ba 0x2144a289ad1226))) (q (q (w 0xc8c28a85fd0b66 0x23c1b383650f3a 0x431c6d2908f068a 0x2fc1b086d10d9a) (w 0x15401a804900d2 0x3eca04dc021001e 0x27dc21e82710bba 0xf8c81987631fc6)) (q (w 0x49c5aa90470c36 0x251c0aa84dd1a36 0xd9c04d8683120e 0x1454047832306ca) (w 0x1b341a2879d0bfa 0x1a405f86d1218e 0xd41b08049211e 0x36942d98021010a))))) (q (q (q (q (w 0x113201ac00f00aa 0x10f463a804b08a2 0x12630d87630882 0x12e048903f1c15) (w 0x147c0aa85390091 0x65451080830152 0xf8c025893301b6 0x15642ab818d08f6)) (q (w 0x20ec58c8749169e 0x2d8441a88331072 0x21e42d9808500d6 0x26ec6d2898716d2) (w 0x2fc00e808f0042 0xd41638a710da2 0x3c02a869d0122 0x1ae1408cb68093))) (q (q (w 0x1e0c4cb409b9e62 0x26a06dc091207e 0x20d4564409b9b76 0x17f406d809b0ee6) (w 0x1b4405f83690092 0x26ec00e8a71011e 0x10cc01a82c7130e 0x3694048869d0042)) (q (w 0x1c201ac00f00aa 0x28c0ea804993ba 0x1e0c454409b821e 0x1b4405f80691706) (w 0x13b47468ce3208e 0xd404d80910016 0xa206dc021001e 0xa684888cb0d06)))) (q (q (q (w 0x2cc0a380e3025d 0x2fac002804d008a 0xf8c21e85df0f5a 0x32342518b0308f6) (w 0x20ec58c8b650aae 0xf0435e8835106e 0x1a0c42a89471892 0x89c3cb4005810a)) (q (w 0x156432d8b03032a 0x20ec58c8b650dfa 0xb2435e8835106e 0x21b44a289ad1ea2) (w 0x21405f8069000a 0x36c7f182710b66 0x3694010809b211e 0x24401a800b00aa))) (q (q (w 0x20944544005801e 0x23c191909119d6 0x1b441a2879d1802 0x423c048800b000a) (w 0x26c06d8fe31b4a 0x840078055006a 0xfc42118f62800b 0x38ca01ac2f5219e)) (q (w 0xf3c19c88b50cfe 0x389405f851f0dca 0x282c496404d8c8e 0x26b44c0895b1c8e) (w 0x35bc4698fc10cfe 0xb1402680470db2 0x5a401a84c71e9e 0xa4442581710472)))))))) (q (q (q (q (q (q (q (w 0x28c32385af199e 0xbd486784ed0e36 0x3b745fc40359c4a 0x13b401a8edb1646) (w 0x28c0248e2505ea 0x2e3c49f40359c4a 0x136340850519ea 0xd202ac1972049)) (q (w 0x140078021010a 0x4174195883e80d3 0x1a40fd8087011e 0x9c400781c3052e) (w 0x19e2059c0051db6 0x172206dc3ab0cfe 0x36c4da8f990bfa 0x2cc79b85c70b96))) (q (q (w 0x1401084331db6 0x3b1c05f40b380d2 0x65c4fe8a9f06c2 0x28546918b0681b7) (w 0xa4c08285c881bb 0xc340fd85c881c7 0x37404780e30646 0x38e05f836f1c4a)) (q (w 0x277c36582cd1e75 0x29406e80e30dae 0x17042f485e71772 0x1d045018b210bfa) (w 0x3cdc06d87710eea 0x8404284331c4a 0xeac0e18005001e 0x2cc03482971116)))) (q (q (q (w 0x12bc2438dd48167 0x2a7a06dc6d7141a 0x65c05f8e4f0746 0x40d456a40dd9e6e) (w 0x1192071c2970386 0x1de414f8ad50162 0xeac0e180e30fde 0x3cdc0cb82971116)) (q (w 0x8404280dd1b5a 0xa5c4458005001e 0x2c8206ec0b300d2 0x3b6c79b8e410fca) (w 0x21405980dd008e 0x2ce002800f0042 0x37644485af14d9 0x37606e84e91d55))) (q (q (w 0x19fc7a88f431f89 0x8404280dd0db2 0x70c14b8005001e 0x8479b868100d2) (w 0x2cc33f8981000a 0x2c847568ba281bb 0x266c3ba84e91406 0x65c0588635053e)) (q (w 0x24744c589bf0586 0x3c010808501ba 0x3760598069000a 0x26fc55786351335) (w 0x244a071c91d1316 0x26045578f371122 0x2cc06e80e30cfe 0x1a4002800f0042))))) (q (q (q (q (w 0x142c33f83348167 0x38942338fc3017e 0x1a4002800f052e 0x2e4c23340dd8166) (w 0x2cc002800f01ba 0x2fcc43d8c3081bb 0xffc0be87430fa6 0x19fc489899109ca)) (q (w 0x1c5a071cf371db6 0x23c1b0814b01d6 0x1eb402786cb008a 0xf84227843d0bfa) (w 0x49c5aa8743033e 0x3364666871314ca 0x26a477190bd0162 0x3cdc00780850db2))) (q (q (w 0x37476d84a50042 0x1a448e899b09ca 0x40fc07188ff000a 0x8476d8f3708ce) (w 0xa5c0348005001e 0x12ea071c0dd0166 0x1403480dd052e 0x2cc233903f01c6)) (q (w 0x14712800f000a 0x58c5a085588167 0x171c2348d2081bb 0x12fc214849901ba) (w 0x5a40b682a5023a 0x4fc20682a9031a 0x3cdc04280bd00f2 0x3b6c01c82e11226)))) (q (q (q (w 0x1c4274883d0b4a 0x389433f895b207e 0x1a421980050166 0x1a8a06ec021001e) (w 0xed43c5882910f6 0xf0c4c08e4705a6 0xd84571811d0646 0x2884541816902da)) (q (w 0x169476d807101ba 0x40fc55b883d08ce 0x19fc712895b1226 0x2cc03480050866) (w 0x3c9206ec00f09d2 0x3ecc2fe8047142a 0x42bc4c582d304e2 0x26a43f480bf0db2))) (q (q (w 0xa4408e8323022e 0x6340b4816d15c6 0x1a448e80850866 0x36dc49b8021137e) (w 0x3b6c55b82e1136a 0x13a4712883d0b4a 0x3c05980dd12ca 0x3894034806b000a)) (q (w 0x2cc00280dd12ca 0x409206ec071001e 0x38e4df899b217a 0x2b605686370475) (w 0x2fcc812818d05a1 0x38941708f3709ca 0x356c812411d9226 0x139428f81278f06)))))) (q (q (q (q (q (w 0x389479b811d017e 0x33ba08ec67f1226 0x4744c8412f8f96 0x37403480850cfe) (w 0x2cc7d2800f0042 0x634171411d800a 0x24742728e2501c6 0x385c09340e39336)) (q (w 0x389479b80e3017e 0x4744cd891d09ca 0x1a405980dd1f4a 0x214010800f000a) (w 0x423c39d82c6800b 0x2472007cfe3208e 0x1364487402180ca 0x2fc2032c1791d26))) (q (q (w 0x79c29d40698dbe 0xb840e686df026a 0x30a44be40858122 0x982059c957121e) (w 0x26e428285170b9e 0x165a06ec9bb1342 0x19fc44340e38cfe 0x390476d8fa51f82)) (q (w 0x31d46438150823b 0x12342488800824f 0x1ac40618e5c826b 0x1dc29b413f8daa) (w 0x40ec6b2407780f6 0x39920a3c4a500f7 0x13020a5c091071a 0x4f45c24151871a)))) (q (q (q (w 0x12547c68d750282 0x3e520b1c3970d96 0x42d436441799632 0x2d0c1bc418392b2) (w 0x173455d419998c6 0x26a453889a3008e 0x2dc44d089a5214a 0x263c179899f144a)) (q (w 0x30644bf419fa07e 0x1b7c04780bf17d2 0x42944d4801d0da2 0x40fc4c784d9094a) (w 0x352a0cfc9a5033e 0x267c0cf81ab8122 0x263c5b68b90833f 0x67c7f441c58d0a))) (q (q (w 0x71e17e90ce833f 0x25fa0d5c1ab133d 0x36dc17c8959172e 0x267c477898f038a) (w 0x2fc54a897e8393 0x7436886df011e 0x1d844a190a51352 0x72405f41e792b2)) (q (w 0x352c34280830da2 0x414a0e4c99f1342 0x374413e8a8b04a6 0x79c0e48d5f0b42) (w 0x250c179903f0076 0x3fa20e4c0c10ec2 0x26a20f3c1c9212e 0x267c2e585db0d5a))))) (q (q (q (q (w 0x7ce55d89a483e3 0x7cc0238a711a95 0x3fa45b889a503e2 0x40cc4c781e71342) (w 0x67c280899f0392 0xcc3818600833f 0x15246268417029a 0xce25284d907fe)) (q (w 0x267c81c86d11a95 0x2fa0e4c19f1222 0x7144cf81c911de 0x26940c489a105fa) (w 0x67c48881c70b4e 0x40047098c80833f 0x25fc0cf892b011e 0x2d146098a9a838b))) (q (q (w 0x16543e68b308393 0x23c3b7891083cf 0x60c7f4801d0196 0x67c4958297057a) (w 0x7120c1c97f017e 0x3fa405d891117d2 0x177c3cb41c5817e 0x2d9437e8ffd0cb6)) (q (w 0xf045b088371076 0x21a40e289a10c0e 0x25fc1388897133e 0x60c4ac819f1256) (w 0x71605f9001011e 0x13b460090a703a9 0xb4c16489111286 0x2c320f8c19f1256)))) (q (q (q (w 0x17b40da81f38426 0x7de00e821100e2 0x25640f8863f0389 0x2db20c1c97f0306) (w 0x17347f48ab31d16 0x60c36f8da51346 0x67c495899f0d0a 0x60e4cf8d4b017e)) (q (w 0x1a140c180831a95 0x4246ed4183933e 0x4261728ad30702 0x225c041864d1351) (w 0x13a041c19f0d0a 0x1b645358f590662 0xe4409a8536838b 0x71427485af10b6))) (q (q (w 0x2436c8a6f1e9a 0x7c60b58ca8826b 0x7f685289a91fd2 0x26a43688a711fd1) (w 0x16ba103c183214a 0x3dc460084e90a46 0x32c488420d956e 0x3bbc1b189a11b46)) (q (w 0x2c64368820d12b2 0x195440886fd1012 0x23c04185cd04e2 0x11c3418943003a) (w 0x24ac0fe897f0306 0x6ac4d2899f033e 0x42944d482071346 0x364407a820a8107))))))) (q (q (q (q (q (q (w 0x143207ac50f03d6 0x369472f419f812e 0x1d41e380268357 0x27ac2f58be3014a) (w 0x46452d402797ea 0x83c5db838f078e 0x29d40138dff03d6 0x9e83d8bf51b4a)) (q (w 0x1d684c8ae11251 0x20a0fec63d17d1 0x1477342078a2e 0x84615080fa8417) (w 0x34c34f86c7055d 0x3c8409490530076 0x1b5c1738da7035e 0x242c54140d38b42))) (q (q (w 0x85c04783971596 0x4e2094c3230656 0x108c26341af821a 0x1a040268920842b) (w 0xf42588e24809b 0xd2110c3ab0312 0x273411089bf0af6 0x7bc4c542219336)) (q (w 0xb3c0eb42218442 0x89e49b894f1cea 0x89c09a86a11315 0x105c1fa8903031a) (w 0x13947c18a81146e 0xc44e689b50b0e 0x19b2113c067126e 0xf5a119c6cb071a)))) (q (q (q (w 0xac3fa4237994a 0x26d404180051a52 0xae4e685b3008e 0x18c411387bb0465) (w 0x20c36c802b138e 0x42f4814402b923a 0x8844da89cd00ce 0x5cc6944227937e)) (q (w 0x201c40787f3169e 0x271c0238e410ca6 0x20c015898b044e 0x161c48e84e51f06) (w 0x27344cd8221136a 0x42f403d402b937e 0x24742728f83215e 0x5ce015899b0442))) (q (q (w 0x13fc07580ed0a51 0x25945b183e9000a 0xe343a48a37011e 0x2ccc3db87bb009e) (w 0x337481285fd0c12 0x20c44090bd1a36 0x266c2c3891d09ca 0x8844da802b139a)) (q (w 0x29da015c1730db2 0xc420440ed8dae 0x5cc28d891c82e7 0x253c1708a210152) (w 0x259400d898b0d06 0x6340cb87310bfa 0x3b8c81287bf16aa 0x24dc4da89bf1cfa))))) (q (q (q (q (w 0x1b5c2b785a70b32 0x266c26c90bd0056 0x416403b80da8037 0x1b5c13542218c4e) (w 0x17f423b42278056 0x89c56a8f8d01b6 0x39f42c187bb1406 0x42f40158221137e)) (q (w 0x24dc00d899b09b2 0xbec3cf896481b7 0x1b5c4df86952046 0xf145e442218056) (w 0x416453b905b1696 0xac36b80db0442 0x3f0c712401b8036 0x253a00dc02b0036))) (q (q (w 0x16a44da8683041a 0x17d2015c01b0b4a 0x1445b40db872e 0x390412788070fe6) (w 0x11142e3420d938e 0xd746908637045e 0xa4408b8e491e4a 0x5a40dd422195c6)) (q (w 0x170c23185fa844f 0x89c65b86c70b92 0x4e475d4233820a 0xe5c4698a830376) (w 0x2b8c1488221022e 0x37b470c81178466 0x1a342d489b50b4a 0x83400d859f0056)))) (q (q (q (w 0x27342d489371316 0x6c2cf89bf0b4a 0xe3436c8e648057 0x6ec0a880088377) (w 0x167c2d2802b0db2 0x13a400d40098036 0xbec78f891c8057 0x1b640158b25148e)) (q (w 0x244b281970106 0x16a449b859f137e 0x5c199402b8036 0x1efc24e8a810ef2) (w 0x370c28384570f76 0x2474857804319b2 0xaf40cb88810087 0x42f449b89651316))) (q (q (w 0x6ee2b7803482a3 0x42f4021801b0b3e 0x2204015898b057a 0x27344da856f0106) (w 0x244b281970b4a 0x16a449b859f137e 0xfbc00d40098036 0xc8c7e38e628057)) (q (w 0x307c1f8809706c2 0x1bf4218886f1b46 0x370c3df84990e62 0xacc4b2905d19b2) (w 0x210c49b8039107a 0x42f426e903f09d2 0x20c48e90af1c36 0x1b5c4e680090036)))))) (q (q (q (q (q (w 0xae01586d91316 0x6c01590271c35 0xe641e8e1a8057 0x26fc4e685710069) (w 0x20a021c9b50056 0x26d44e6857102a2 0x1a4c36c8043137e 0x3892015c02b0012)) (q (w 0x13a4004802b14ae 0x13a401c402b8036 0x36b400d80090056 0x32c71240098036) (w 0x2e7c2d28eb68037 0x53c00489d51c36 0x20dc64f402b8036 0x1b8c4e687331406))) (q (q (w 0x26fc0cb802b17e2 0x244ea89650036 0x228200dc937136a 0x385c42583cf054a) (w 0x2e8c71280a3199e 0xba400489d5137e 0x3944524856f1802 0x3892015c01b09da)) (q (w 0x2924015859f070a 0x1664372402b8036 0x6c6008a490012 0x189477140398056) (w 0x360c41a874309aa 0x32dc28f80a906c2 0x399c42581691442 0x6c17489d50146)))) (q (q (q (w 0xe44df80090056 0x6ec0e3401b9c36 0x2e4200dc01b0312 0x247b4402b89d2) (w 0x3201cd0410036 0x18647da815b09ba 0x20d40ca81911632 0xe449b8c950fd2)) (q (w 0x26fc5d185710306 0x26d400489d51102 0xe64e6801b123a 0x9b41338b4f1119) (w 0x335412e8b5d1072 0x266c7c184dd0306 0xe444082e51086 0x6c48e800913aa))) (q (q (w 0x10e4e689b50b12 0x1ee400486bb13a9 0x10c4b280b109ba 0x1c2021c01b123a) (w 0x204c1b0814f8bea 0x275414b80b1186a 0x6c48e84dd1c2e 0x54600481830386)) (q (w 0x1f4c44685df1925 0x16243dd874316ca 0x6b41fa8af68323 0x210c4cd8f830322) (w 0x60c0a8896505ca 0x247426e89b51102 0x183430785fd0036 0x385c02188bd139a))))) (q (q (q (q (w 0xe4342800913aa 0x5464718c0c8087 0x10c37283ef2051 0x273400d89b50386) (w 0x10e0048e170072 0x243728d2d0a15 0xac2b641838036 0x24dc2d0818305f2)) (q (w 0x142a01cc0390086 0x386a021c01b0012 0x166414b8043145e 0x165477840438072) (w 0x38920c8c1e50307 0xe40218965124a 0x6562d290688087 0x67c63741ad8072))) (q (q (w 0x286439387a1019e 0x6b44cd8ee30062 0x275428f85450a02 0x26fc4da8577215e) (w 0x2c0449b82d30086 0xe4728898b0012 0x1c20cfc01b123a 0x271c73c8a511f52)) (q (w 0x1f3c5288f7f1592 0x26fc01c8e51033e 0x244ea851f0086 0x153c38281d6833f) (w 0x1be405580af020e 0x1e846368173019e 0x28643e787550e4e 0x15d428f82d30062)))) (q (q (q (w 0x147c81240cf82aa 0x266c2ba800913aa 0x26fc4da819f09d2 0xb9c68341078086) (w 0x5cc0c6810682e7 0x247444080cf126e 0x147c1fe8ee30036 0x266c2ba800913aa)) (q (w 0x26fc4da819f09d2 0x32dc4a740cf8086 0x280c2ad818d0132 0xaac05484d30f76) (w 0x2cac41a8ac906c2 0x286439387a10df2 0x2e4c17289370062 0x15d41fe80cf1316))) (q (q (w 0x67c274899b1dc6 0x24744ea88810a3e 0x26fc00480390036 0x266a04cc9b50086) (w 0x26426b84e5032a 0x26601c801b123a 0x6c0048b930a15 0x24da004c0990072)) (q (w 0x6c48e80090c6a 0x2644b28043137e 0x16941ab40099336 0xe400d84e9155e) (w 0x2b42004c0090132 0x2d3200dc60f0326 0x29944ae4039800a 0x10e4af890912ae))))))))) (q (q (q (q (q (q (q (q (w 0x328a04cc33d0211 0x2daa067c5af0262 0x426c6a18ad3092a 0x13e02786d905ca) (w 0x41e36b81632135 0x249a084c1291f4d 0x3fe43174129856e 0x349a098c6d7059a)) (q (w 0x97c2fa41638866 0x5ce0de81bf1b42 0xc1a0cac6351359 0x67e1098b99179a) (w 0x15920d6c5170f8d 0x26b20d2c1a50ea2 0x124411d41bb917e 0x2c143138a7712f6))) (q (q (w 0x6fe6ce8e5c837b 0x29e20ebced11411 0x1427b41e59f72 0x8ce413873f041b) (w 0x3e9211ec0a30091 0x8f40658b9f021e 0xac021410fa122 0x43c17c86df17ea)) (q (w 0x255a021c09112c2 0x42440aa903f028e 0x25844ae804312aa 0x242426e8d3d0122) (w 0x4242021cfa5021e 0x103c2b64147a07e 0x255a021c0430b42 0x3e92021c043028e)))) (q (q (q (w 0x43c0ac41478122 0xc1211ec1470086 0x744a98c451e96 0x13a40ff82ff12ce) (w 0x259411e859f1086 0x9c408789091d0a 0x2584021892312aa 0x7c44b24147828e)) (q (w 0x51e84881471d0a 0x8f6421831107dd 0x2fd44af8fcf1d15 0x43c4ab81590dbe) (w 0x56632380431246 0x254c6228e131185 0x10c491810f1212 0x307a11fc95512ce))) (q (q (w 0x24244aa8b0315f6 0x248c4ad8577021e 0x2d944ae86070086 0x339441d86fd106e) (w 0x2444b086b712b2 0x9060a38e8512ca 0x904122c4c52121 0x3f52120ce8512ca)) (q (w 0x9144b24251898a 0xcbc49d42459d0a 0x2a6400e83730dd2 0x255411f8da3183e) (w 0x14040f5821b048a 0x43c48488590482 0x1bf441c8b4f215a 0x20d458c8b091076))))) (q (q (q (q (w 0x258435b895919ca 0x256c74289650122 0x51c4ae80431246 0x86c27481588437) (w 0x3a144b2809112c2 0x2424630895682b3 0x25740218923021e 0x2444b08959028e)) (q (w 0x28616680a08437 0x1b4417f801d14e2 0x51c021810f04a2 0x86c274869712b6) (w 0x3e940ac89670da2 0x43e302861a8087 0x170c744848f1671 0x16fc4d341478b8e))) (q (q (w 0x4cc6ec40838106 0xb6c1c483d30222 0x34c409c89e88223 0x301a099c38114ce) (w 0x6bc19041598706 0x1e9210dc143035f 0xffc4f684d30c12 0x79211fc4c907f2)) (q (w 0xe3436a8c570282 0x4f408680f283cb 0x6aa09ecb991d76 0x1a9c51441ab804e) (w 0x144407a424193d6 0x916303882e81eb 0x1b546898ac31f7d 0x172c28086b284a3)))) (q (q (q (w 0xc8c423865d0a96 0x139c0aa8dc5183e 0x65c30e425384e2 0x9760c6890284b3) (w 0x34fa131c70b0ca9 0x2fc4e942678abe 0x9b6047897684d7 0x7fc06a889b0b5d)) (q (w 0x24428d84ed098e 0x1b44048807f0da2 0x135c3418d0280ff 0x260c3da891481ab) (w 0x9dc06a805684ef 0x40e405384c709ae 0x11ac103807f2066 0xc8c6c883610926))) (q (q (w 0x2d9c24483a50086 0x426c358863d0d9a 0x1b4459e84150d5a 0x244280900d003a) (w 0x40642b8803e80af 0x133471c84c308c2 0x20d43b990332072 0x11c112883716ca)) (q (w 0xa5c61b868504d6 0x9ac14b8c370052 0xdbc84740298d0a 0xa6342826b0052) (w 0xfe1b790631ae5 0x118203fc20b1dd1 0x2a14780901b0b0e 0xfbc01f8c3700fe)))))) (q (q (q (q (q (w 0x20dc3b98b650052 0x9ac14b8225106a 0x2a12014c0470d0a 0x1a5434982e709d2) (w 0x2d9403a403f8ade 0x1fc1354075906e 0x20dc5b280470d0a 0x13a405384c680ff)) (q (w 0x9ac03f86c0814f 0x1c206ac0470d0a 0x3352036c2e700da 0xd847b2806d00ea) (w 0x300401f80a701aa 0xe945f480290086 0x1ab400380470b96 0x1404806801d082a))) (q (q (w 0xa6342826b0122 0x11c3428cd504d5 0x2bac3418e3881ab 0x20d403a8b191a8a) (w 0x9ac806801d01aa 0xb1c04880470d0a 0x9de048869d003a 0x3d920fbcd4503ed)) (q (w 0x22a4624427d8122 0x5e441a42818c0e 0x411c75486bb050f 0x7dc5f4827d0502) (w 0x15c1358091003a 0x1b4412d40578d0a 0xd84036425b8122 0x29c13e807500fe)))) (q (q (q (w 0x1ab400385cb074a 0xfc6008047003a 0x1a1413580991d8a 0x1e12d8be90122) (w 0x1c01fc0f500e1 0x1b66ca8318800f 0x3ff42668db71261 0x16ec4c289c31372)) (q (w 0x1acc2e5806d03f6 0x9f2036c091008e 0xba48438d471426 0xc4c15482b305ce) (w 0x1bf402381fb02da 0x1c403683231076 0x20dc5b2803f003a 0x9ac76288330fe6))) (q (q (w 0x96c5f480910d0a 0xa0a003c0070dbe 0xeda008c0110026 0x24a009c14d06e6) (w 0x91c07789f514aa 0x2d542028ff30406 0x15f409b8fe2807f 0x391c0e8892c80ff)) (q (w 0x13742a089131eda 0x954823807f007e 0x13dc07f855d154e 0x17442de85d309fe) (w 0x1a0c7fd85b917e6 0xeac0488047000a 0x9fc04187f30e92 0x1fe36f8098807f))))) (q (q (q (q (w 0x24e368841504b5 0x2666fb89fb063d 0x41a053c6d12135 0x148a077c39701da) (w 0x249409986e51802 0x1d406a40ff8d3a 0x3fc68c4075808e 0x3b8410d8a8281ab)) (q (w 0x21e03880871bee 0x21c2f38d230e9d 0x832043cd1905c2 0x1aea07fc7490a0a) (w 0x2fc07f88330796 0x20c04385190106 0x334a043c0bf01aa 0x1a0456480a9147e))) (q (q (w 0x1f3c3a18a511046 0x55426e85450fa6 0x1b942828c0108ca 0x2fc04383bf1fda) (w 0x3462043c69d0106 0x24b2043c0870266 0xdf444c89ad0afa 0x3f7206ac0090122)) (q (w 0x383441b87e916ca 0x11c76286f71c0e 0x3540048091017e 0x17f44508ea8820f) (w 0x38427f84330b92 0x2e645ea82a70546 0x51c41989fb0e92 0x2fa406a81071f52)))) (q (q (q (w 0x6340da816d034e 0x740488083017e 0x41e043800900fe 0x24435983a500d9) (w 0x2da2036c0f500fe 0x294c5e782c91842 0xd1c003832106c2 0x2d9437e806d0646)) (q (w 0x20cc41b883b0fe6 0x7404880bf1d8a 0x1e043800900fe 0x1c5ea8fcd0225) (w 0x41c0438009003a 0x4ce7d48ec4800f 0xd1c18a81390561 0x1b42f681f2826f))) (q (q (w 0x1fcc07a801d0d66 0x1b641b8b651066 0x1b409b80071fc5 0x7405f80910266) (w 0x423c08380870012 0x21c004807f003a 0x3f34805818a800f 0x1464003406d8226)) (q (w 0x2baa003c0bf0106 0x2fc023827702fe 0x26209bc0090122 0x4dc1098057166a) (w 0x20cc2b78b190e92 0x3b84524800b106a 0x14d41548d070266 0x1c6db82e717d2))))))) (q (q (q (q (q (q (w 0x3d40488083017e 0x1e08380870012 0xfac15684d91cfd 0x2fc2c980750d1a) (w 0x86c3a540578122 0x11d48018393203a 0x7dc08380910b3e 0x2660438009000e)) (q (w 0x2a1403a805717d9 0xa42a240578122 0x137441c868d169e 0x2da435d8d0702aa) (w 0x164c02b89870016 0x11c5f48d450132 0x20c05f800703ee 0x2407a807f0122))) (q (q (w 0x1e0388107010e 0x38548508aab0d55 0x29c04983450c76 0xa61cb86d1218e) (w 0xe5c0da8cb71a31 0x2e9202bc0070012 0x2e5203ac16d035e 0xba405e8f270282)) (q (w 0x3bc1cb807511a6 0x4214079407f800e 0x422c5d28b85021a 0xe5c02b807f0562) (w 0x1c4003802901de 0x2a0c7e4819e80ff 0x84c31c810d1bf2 0x1c406d8b991d76)))) (q (q (q (w 0xe5c027802900fe 0x84c50b4029800e 0x1d4541407f9732 0x1d60038397196e) (w 0x32c2043c11b06bd 0x1d40438acb210a 0x3d4011807f00ae 0x1c0778397009e)) (q (w 0x34ea003c0710052 0x8e7ff8f3701c6 0x178c69d402989ae 0x22027c0091ffe) (w 0x18e45ed40579a32 0x172c28486a280eb 0x141427b407f8012 0x1fc6938433040e))) (q (q (w 0x1af441988290e92 0x17f403a839b017e 0x2f5419183410752 0x241b0800700e2) (w 0x1c2043c083003a 0x21e043833917aa 0xf72049c6d10689 0x23c2001c2130006)) (q (w 0x27ec712409981be 0x29e0388bd5010e 0x108408984e903d1 0x28440d485a10816) (w 0x250406c892081b7 0x4a414d40d9927e 0x158c6b480d91006 0x2d9406d806d031a))))) (q (q (q (q (w 0x1b0c41a88370ee6 0x2fa461b807d0c86 0x390c5e680bf0122 0x117c22e85fd02b2) (w 0x22471f8df700be 0xc05383071a4e 0x21c038821317aa 0x1b61b080070086)) (q (w 0x8ac4ef809311e1 0x1c03a8df304f6 0x364c02e83070276 0x3ea203ac06d062e) (w 0x2fa427f87491066 0x20c0708a150866 0x1d41c380bf00da 0xc1c03a8da50132))) (q (q (w 0x1b418b8d9300ba 0x1b66d28e2480bb 0x53c02ec05d00e1 0x28c33f816680eb) (w 0x31540018007098e 0x2e6408680f300f2 0x10cc27f87c50e86 0x38404182071a4e)) (q (w 0x1f602e80711d76 0xa445ac85691d25 0x1a3c345840b13ba 0x135c27484ed0972) (w 0x13fc3e2874300fa 0x3840038d270866 0x3aec08680f300f2 0xcfc00482070106)))) (q (q (q (w 0x1f602e80711732 0x44c0b98aa30975 0x147426380a30516 0x2ee423586e50c62) (w 0x43403a800700fa 0x84c6788ebb0006 0x1740388b991a46 0x1fc0b184fe8007)) (q (w 0x1aec41988290e92 0x17f400186cd017e 0x384191813d00ea 0x1740388ebb1732) (w 0x2468c82070106 0x10cc63888328007 0x2fc5f48d27044a 0xc6d2809313d6))) (q (q (w 0x2e6475d810d01c2 0x1d42fe808300e2 0x15aa001c00700ba 0x416c33a849103c6) (w 0x3b245b78a391baa 0x166431390590dae 0x1d628a81fc80bb 0x62400385a10469)) (q (w 0x1fe003839880fb 0x1d1a03ec07d00ad 0x21e2a18545094a 0x1f4049d00f00ad) (w 0x168481f856c80fb 0x3364482407d80fa 0x29e5c5852e8133 0x2640538cd91219)))))) (q (q (q (q (q (w 0x3fc3db880702ce 0x32c02181ed040e 0x20c004800700fa 0x7402e8003008e) (w 0x3afc07f883280bb 0x84405f80030a32 0x7402e8009000e 0x3fc605405d8106)) (q (w 0x11c04180a78a32 0x71417780bf01a2 0x74004800300ba 0x3d92065ce2500bb) (w 0x346542904715c2 0x42341b7820b1ff5 0x167c390800b1ebe 0x20dc5b280d1047a))) (q (q (w 0x10c05f8be90d76 0x11c02e807d000e 0xed206cc0030196 0x18040ab826906d6) (w 0xacc0b0866f0e8a 0x59a06dc51b00e2 0xc8c06d8a050d06 0x152435880b507f6)) (q (w 0xfe426784cb0a42 0x1404283801519b2 0x1f843a18b4f0dfa 0x2024407881104c2) (w 0x34426c8f65094a 0xfbc03a8a85208e 0x20c06c86d1063a 0x1c02180470196)))) (q (q (q (w 0x24f402e807d0006 0x1734498407580ba 0xdbc1da8e4704e2 0x2c867908d0566) (w 0x1bf47e9832300fe 0x2ea428c86bb1076 0x11c041807d00ba 0x10c36880bf0122)) (q (w 0x364428786ad000e 0x1d40f680090b96 0x415432d40cb8006 0x1fc823800b094a) (w 0x1aec41b8b651fa6 0x20c02e8ba90a32 0x1b4405f8091008e 0x364428786ad0ade))) (q (q (w 0x1d40f680090b96 0x1f4065859f0006 0x20cc3a4820c80bb 0x2fc28c86bb00fb) (w 0x11c04185010da2 0x2404886b30d5e 0x1d42e5800303da 0x74004405d80ba)) (q (w 0x32e340800880eb 0x36600480a7017d 0x2206dc003008e 0x38e04880df8cfe) (w 0xc4d78f390415 0x10c1b786b700ba 0xc0f640ef800e 0xc8c01f40ef81de))))) (q (q (q (q (w 0x83437a85010d66 0x2fa43428fd106da 0x1dcc00e8c370d6e 0x1bf44198749106a) (w 0xdbc0488ac91076 0xc04180070086 0xc0488fd30b96 0x82c4d7403f803a)) (q (w 0xdbc0488047007e 0x10c00180ef0012 0x1744d6403f800e 0x784489403f807e) (w 0x24b481990391322 0x26bc4a282b50336 0x39bc3688361186e 0xc0038043003a))) (q (q (w 0x24b2077c3ab00ba 0x244c77784e91d1a 0x2aec32887e71322 0x7b443d89b101fe) (w 0x11c0038043135e 0x3bc00482070006 0xfc13580830756 0x1edc66e40ef8d0a)) (q (w 0x81c4c880f381fe 0x3bc0488dad0012 0x1a1401f826b0106 0x3be2508008807f) (w 0xfe02e803f1359 0x2b8207ac05d0375 0x3db40e389930ade 0x20dc48a892f16ca)))) (q (q (q (w 0xdbc7628b971796 0x173402380070086 0xc4dc80f51376 0x41e02e8207007e) (w 0x1b443a1903900c9 0x37457080091012 0x11c003899309b2 0x17410389bb0006)) (q (w 0x3a3436880ee81bb 0x17400384e92066 0x3be342810704d6 0x3bc4c9858701b9) (w 0x26e407a89bb0b9a 0x1a14135803f0006 0x1d206ec05d020e 0x1a0c403894701fe))) (q (q (w 0x81c4d080dd1fb6 0xc4dc80f5008e 0x3f8a03ac03f00ba 0x1c0218f99003a) (w 0x3e64233803f00ea 0x1d401f80070086 0x20c69987ec81bb 0x2da459084dd0162)) (q (w 0x1c02180dd1266 0xdf4001804700ea 0x2f4a06ec05d007e 0x374077ce41003a) (w 0x3ba06ec003007e 0x30da077c03f0006 0x9ac00e8e6f06c2 0x2c2978b970012)))))))) (q (q (w 0x1c021868516d2 0x411a07ac05d0006 0x74060807f2066 0x41e00180471576) (w 0x7403f9033121d 0x1fc7b6904680ff 0x11c03a8abb020e 0xc06e80f501de)) (q (w 0x1d601f80df003a 0xfa03fc0ff0fcd 0x1d404880090cfe 0x1b641c38e64807f) (w 0x3ac05d0006 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1677910021),(1,16712032443),(2,75),(3,16711639223),(4,16913473660),(5,136905305038960),(6,572017631923208214),(7,41377089642344433740110895351717543995),(8,1387141674337476613),(9,11806488200064943980575),(10,195720318353413),(11,732891939054790170753278222374),(12,11806208974138999431207),(13,38387564016179101569507369),(14,139104932552885),(15,3357600187830067519513),(16,138550545940504),(17,76170813038821033192169560),(18,1139513522344337561),(19,1139539911294542005),(20,76170813115386627588554877),(21,136902688047273),(22,15503646887),(23,1139539913106489500),(25,479136350079747461333637507783593763864600),(26,1135044010731315304),(27,110513066680473),(28,1630372891680661605),(29,13423018121),(30,13423149193),(31,16711639105),(32,112712425496743),(33,16711598134),(34,224855362748446),(35,136905305702511),(36,136901345747092),(37,76473745605101434096713799),(38,326709956057645986808882136587937352736827),(39,623997044324334132185907003480),(40,1148557007965921461),(41,6491123774564741343056225133461536),(42,31435871762646291093839913),(43,16913473716),(44,9482765986100617224345),(46,16711999675),(48,13691617436),(49,13577348635934931648585),(50,12618608884295006355550),(51,1148554809949610153),(52,139104932602009),(53,1121496924677259416),(54,136904969822388),(55,103366241058969),(56,162),(57,12148088997),(58,1148554810284843195),(59,1826991),(61,3800452665933021388832),(62,210562785706075),(63,197370726563931),(64,9187343342102473859135),(65,90),(66,76473745618618830988681368),(67,871570241032122778564262854744),(68,1071986469458370723),(69,1720444882751332407),(70,61146779990770494038065470859580284932),(71,16711630906),(72,16980582641),(73,1121523313761747113),(74,7084369478402897338420),(76,12618329634723722616872),(77,1139547610358915225),(78,1139543211641372828),(80,5192928284428608795613467067760822),(83,69827377872987),(86,4868370111248057582948256797089966),(89,60453375350194466657468475),(92,571694483292792574144806205945567454134276),(93,1121523313090666649),(94,10604445847),(95,17047691390),(97,16980353205),(98,1139540462862295221),(99,7484481523201054326312723708076036),(101,16913473589),(102,17979777379794098597421305830717524377652602856351227705483268),(103,2854842515467882841298702069111651884756009128),(104,111230030742520157453533292),(105,636378258401204896187993743529),(106,1121522762327752809),(108,1144052860528214107),(109,9372081033455854903387),(113,16712081509),(116,139103993307299),(118,1148554810352263358),(120,279807698323455451099623194656),(121,563006584579121225),(123,9408686257138436456600),(125,1121528813870055605),(127,229256563769435),(128,11806208975238511067165),(129,1585329197550215197),(130,11476992165),(132,77078208343773063161028669),(135,14462756321576257962014),(136,62266801000143201792032920),(138,9408979025202230337717),(139,23478213737686443724132216322394830760262820544680),(140,9335047899631167250581),(142,41875550224955185101926951372484051003),(144,29231214808626033813761762493379106538569716686866),(145,1396146674501689375),(146,15704465514),(147,3468397761805957701657),(151,508963388916457545),(152,631424684560217573712429793462),(154,77078208559974433382899880),(159,9408979024649991454840),(161,927844889882189994),(164,140754602803358),(165,633902378470289159620784562359),(168,571989592027619350),(173,23576488659887274802208772),(174,105563922088092),(175,2080894),(179,188028703408228),(181,1139547610828775605),(186,188186835202940982906828505092),(187,1139543210634854601),(188,1896077572912767049),(189,106394770149875215911051337),(190,12618392685119110053958),(193,33852911673072115048103966),(194,846777347407716521),(195,94569275629730),(196,136904701190297),(199,75264487572957242804011067),(200,945824577541238800366258470942),(202,8485952674004996530201),(204,38387564205343480327036969),(205,34156102471249898267664425),(208,21925089417912525955571897936746511483653522530369),(209,56826565843476077074088676040313552900),(210,2068993962780637624476505798311940),(213,139103993077947),(214,1585333595462656032),(217,239480747441719316203998870967807102971940449055866935),(219,1040435979876753583),(220,77380661353286777963987112),(221,136905372778598),(222,77380661434357071432048809),(223,1153060609472733304),(224,12618653880154407501894),(226,1148554807130677429),(228,4685765759488022151199),(230,1139516820879220900),(231,140204713017537),(234,9335174007567559229593),(235,77380661434357071767789744),(236,6715299444952977039398),(237,12148088985),(238,188024609267734),(242,77078356057342739045867686),(243,4103490941441495588895915511379415092225605636),(245,16980353196),(246,15704498285),(247,140204444229785),(248,139104932602037),(250,70124486763725866201800840),(252,76776087826057169565319337),(255,1148557009912398040),(259,2039903),(260,13355951674954393362506),(261,572017633064214590),(262,190221820592219),(264,9187564043223361298557),(266,8597173649027418456201),(267,1121499673590669460),(271,115461271264297046370148443),(272,42374254149429484710164916120048804004),(273,13577312605488242360365),(275,1035923583082487973),(276,128452316392185424108691497),(281,209463274078299),(282,626472924071003117045568405656),(283,5192891128091365998975965111582880),(285,140201558532279),(287,68628656664840273986929401021229096964),(288,9482765994900334223524),(290,1697926886091186270),(292,63641658551931710634855655287265239099),(295,111225344855154132972478505),(296,1148557008704356545),(297,4103816287276510920041132881065777058015289348),(300,2555858464788243987424824111980574),(302,1148547113099509799),(304,279807698323500490395237417033),(305,500914421684394363039910921553030173392900),(306,1121523313023557785),(307,277323052425806766473933455364),(309,17046683768),(310,12483231802),(313,11216124826914795126824),(314,633901773564405267666180472984),(316,864788446912544936),(323,1724940787072688201),(349,1116998272918429749),(355,1121528260691198064),(358,9445881497456609804470),(369,9408960974516548583576),(379,103366241099929),(384,74960485212608110951465124),(386,1720475121737015355),(387,129758144331946),(388,139104396091548),(398,1148557009912078523),(411,9187564026181669265561),(420,93700606322080335839232059),(421,111234383782268798545731663),(423,1058472919918264490),(424,9445881512852389888186),(446,1080990365681262693),(447,1751970081485447198),(452,113262651236535),(453,7159945633242593186687325174964228),(464,1053947876122378273),(470,225324432140012057319794999319),(471,21103786617748996635652149890716868673),(473,616566679245776803110150692919),(486,8523323608043005337753),(488,1121523314298642585),(492,4685968442364458041376),(495,111225344855139287552237609),(498,1896056129751384131),(501,1053952271551668296),(503,140754200355017),(508,1540282755513393219),(512,1139543212916703420),(527,74962256325246108887744678),(533,5030631862445380626379100524970136),(534,1153060608666935469),(535,127245050820090718509932599),(545,17979777208435132517813978581284559775602882834761503532572676),(556,58488242829943632366324622535810187268),(557,9335043405377388781716),(560,7379562404183682908215),(562,10201571352),(566,1148554810351952055),(572,77077581330124838243049641),(576,105565331325053),(577,188023938154575),(578,1724939137335468105),(587,36574175475929235361177656),(589,1477237857684365320),(593,13577312605488242532429),(595,12396716465226540220488),(597,38386863026392951834222614),(600,1121501872479477896),(609,69520614010087631097741367),(610,1139547609419489461),(612,3383639),(624,1693419987324641305),(631,756673460700635161),(634,9298280528766727274609),(638,188186230407953749620159610884),(653,140754199969945),(656,188022394380319),(657,1121523313090666648),(658,12987079833428081254431),(659,1540287703517167695),(661,1540281106245607449),(664,1540300897455300681),(666,2080991),(670,1044962119492493478),(679,255039224581425708654999519236),(680,11437274092115052650518),(686,1747438439814627332),(687,1769956437951479812),(697,1823999633479925764),(700,136355549855849),(703,126457259958377),(704,126455112474729),(706,136355549610089),(709,227057674862683),(710,136355549347945),(713,127558852608183),(714,213860246470686),(746,103366375415961),(780,1612358492567167055),(781,215509513912350),(782,38085258972482823352860702),(788,132507192058014),(789,9150575962442276470932),(793,828761848447000724),(804,6490997537323502481006968720310328),(805,75264487608969542115303448),(807,231453305004057),(815,28413114401665662056882202),(824,1071984270166810824),(847,1121527164602605737),(877,188022595977238),(884,34155142983842989261160452),(885,23576414872910430543773720),(887,3449129),(894,3547457),(895,3800443660383570960416),(899,225328059175747842285173432324),(901,279798025736176287515788148740),(904,3991987215448883033055079640190167665730535428),(906,500914421684384451661505010528647624491012),(908,58035302350036322115895384),(910,124825059142337090847719446),(912,136904768495769),(916,26598581893041405328302085),(917,3449113),(919,3514649),(920,3547417),(922,3547433),(923,11437553315291949621273),(928,3416379),(929,3449175),(932,3416411),(939,77380587575312184889507992),(940,572007186361270334),(941,69952712599129700085655509636279975940),(943,1139511872942481556),(950,3449141),(953,3449143),(956,3547447),(957,38387564200851427920691238),(961,69825901174846),(962,33618462743591285044168301394951660523235204890628),(969,3023169),(973,38388006882157006745313305),(974,140754468823228),(977,4382532011717853905142556598740806126390181892),(979,819754098428944425),(990,7140002461224858981835270160842817),(992,188022595977286),(1003,111225861386504544165945392),(1007,3416421),(1008,3449189),(1013,2892097),(1016,34156102462244348481626153),(1017,3416427),(1029,3023201),(1033,572007186361204758),(1041,1540300897656700950),(1042,34155954726159423440871465),(1045,11806208974138462511129),(1054,1121523865061089461),(1057,136904701452472),(1058,210015244263479),(1059,34155143069421829622292484),(1060,633900564601858804672802234536),(1067,10403119255),(1073,1139547608412758169),(1075,9408897950512796254391),(1077,16644243545),(1087,33618105931666944952287266946092745903124066410500),(1089,83571004702809),(1090,500916747894216876435001891181195474206724),(1094,58488323952150779590877782870073745412),(1095,864791195288797241),(1098,23576857594774246886965252),(1106,11806208975238511108125),(1107,409861654709723161),(1108,15435874357),(1110,864760954154835993),(1111,1720444882952609847),(1116,16643981407),(1118,1080992561953177711),(1122,815218059718959161),(1124,3407744429058831842530185397633080),(1130,990902432094691476),(1131,210015244656747),(1139,756688307866116120),(1142,6715425574330248396852),(1143,572019281996062793),(1182,16712081588),(1208,4612149939222692306976),(1209,60452932493201766074449961),(1259,819747499278868537),(1260,864791195288543289),(1261,16644571200),(1263,1148554810352296158),(1267,314470926191660845254394208311),(1271,3383607),(1273,93700237387201062685048934),(1275,864790095777169465),(1276,1071985916615409820),(1279,1396149973103861785),(1280,8781650092566125297735),(1281,3481959),(1287,1040445327000658083),(1294,1153060608667033781),(1295,1148557009039663285),(1297,4685954937063872184382),(1298,1153058409308160169),(1299,1558366973414039626),(1300,103366241058973),(1302,210015244214327),(1303,1121528813937238197),(1307,3481929),(1312,1153058408301600951),(1313,1139547609419489463),(1316,136904768413849),(1317,1139547610493231287),(1320,3383679),(1326,1139547609419489464),(1330,4169446102449644970009),(1332,210015244476478),(1336,140754468823221),(1338,16980517057),(1341,227057674862686),(1342,126457260343401),(1344,3481897),(1345,1121500773102297238),(1346,131954818482281),(1350,1139515171880214682),(1351,1153060604908732581),(1357,11806208971939909074975),(1358,1540287703718494281),(1359,11437553318590484504614),(1364,3449209),(1365,1040435979809480854),(1366,4685896368825085386790),(1367,136905372541121),(1371,1153058408301519029),(1376,194072326029406),(1380,25636626494),(1383,1071984270166646953),(1392,13577312605488510992457),(1393,1121499673590669476),(1397,108207494967673681188028516),(1398,14130498728526183071776),(1400,1720444882751332411),(1401,1139516820946329769),(1404,1153058409375244457),(1407,1720444884228071518),(1409,111225344864161882050142249),(1412,13208440770560342220841),(1417,495234050868793053816893931592),(1419,93091014622876103306715156),(1420,3449191),(1423,1585329197550370889),(1424,13208364209916567019561),(1425,1121528812863496373),(1428,106115490029737),(1432,111225344855152482161532969),(1439,12885680192),(1447,3514721),(1450,4058752127208505671750),(1451,4058752127208505671753),(1452,94569275646117),(1454,572019280989249609),(1455,4685981958111276761161),(1458,3481969),(1460,136905304703000),(1464,1153058409979224233),(1466,11437445232199628939305),(1469,911196413097328924447967518744),(1472,1585455091228991520),(1476,11585127268431583174682),(1477,111225344864161881848815657),(1478,4685981958111075434569),(1481,136905372475561),(1483,69823350890521),(1485,1720444883825385566),(1486,1139547610493231285),(1487,9187379368700537012377),(1490,855787295844130979),(1492,1139547610761666747),(1493,128452205653182433972502536),(1496,1396176911138742319),(1498,1067481766225600674),(1502,127558852329543),(1505,1396149973036736537),(1519,819747501359702073),(1521,106115221594269),(1524,2080863),(1525,12080373812),(1528,140754200043673),(1536,140754199961753),(1540,127558852608166),(1542,11437553315291949621270),(1543,1080973868778971237),(1546,4169428083103199092809),(1548,38386863175029883291574331),(1550,579425458704555281634485403748),(1551,11806425149670160670745),(1554,12986931216290182438985),(1556,562985691509088281),(1557,109962438058089),(1559,5111761500859396944701739247140916),(1563,9187559512685564264510),(1564,756688303973269527),(1568,17046470751),(1570,1144019870952112191),(1572,8855473082259450224692),(1575,1261091464453488645),(1576,9150639029325103300719),(1580,9371630597066857840662),(1581,130303403532450),(1582,1080992568865316964),(1590,1585318751787130912),(1594,1558297154224087069),(1596,11806208975238712434713),(1600,1720444882952659003),(1601,1053947873505157184),(1605,96718751334932021290401817),(1606,13208364209916566904867),(1608,139104059367485),(1611,38387564160299237716172841),(1612,1116998264529788969),(1616,9335133493865227919517),(1617,633901773527696444696206721204),(1622,1072084487135500449676905406489),(1627,1121500773102297254),(1628,1148521271623344298),(1629,101717107974233),(1634,1540282755513311263),(1635,139101912670389),(1638,3837386686476415451158),(1639,103366442524825),(1642,210015244632155),(1644,188022595706905),(1645,65289078637662383513960584),(1646,188023401308233),(1647,96718234826097957422948393),(1648,732894659248564759864371609625),(1651,15906439365),(1652,864793395251150911),(1655,1585329197416144969),(1663,93700237206988899412795433),(1664,1148544913472209071),(1667,101167352037528),(1672,1148554809680863401),(1675,1153060609002799291),(1676,1474685),(1679,1121523315305259177),(1680,1067465274222354596),(1684,13355951676603929239626),(1685,1139515171880214698),(1693,16913072200),(1698,136904701305001),(1703,12618144960200965816393),(1708,34155881069794665024528409),(1711,1121528813870031017),(1715,1139541563380416668),(1720,9298154414233064259749),(1728,9335137999664885350570),(1731,1139547608412856473),(1739,1139510223138218132),(1741,1153060605445644459),(1743,1153060609002799285),(1745,11806425149670294888473),(1746,139104932946113),(1747,1148544913472151727),(1748,1053946229137195179),(1749,140754468831413),(1750,140204444623049),(1752,8633941001195530043449),(1753,864791194214801465),(1755,136902688039081),(1756,77380440014875341092094105),(1762,4464621008333893345305),(1763,1080961229026295973),(1767,1040432131384615062),(1774,17046683769),(1777,15533194430344835301432),(1778,15436062822),(1779,140204713058485),(1780,732894659137884303668652851236),(1784,188024609267782),(1785,130857655976106),(1786,2064632),(1787,129758144356522),(1792,16643817561),(1797,1080990367828803655),(1801,14130714902957698392089),(1809,1053968765165625444),(1810,2064564),(1811,106115490029721),(1816,16107044917),(1818,16644636761),(1820,76775645036653103243755572),(1824,138554573144173),(1827,864783495015989297),(1828,1135019818925662394),(1834,108207716346633461786214464),(1836,115461271246285946663985246),(1839,2031796),(1840,131953475952752),(1843,100617461989529),(1847,9408979025202499076286),(1851,115461049885357062149365854),(1853,1004407182790664358),(1856,16107044959),(1857,9371810783939215573055),(1860,1144046262788341919),(1864,8855301946572114747451),(1868,7379562422875380580415),(1871,115461271246285942704291899),(1873,8486367065097252626491),(1876,15436513382),(1878,1148556460156453057),(1881,138553901613158),(1890,14094393464882962882654),(1894,9371999958214516908136),(1898,9372062987717371166783),(1900,138554572701808),(1901,16913399920),(1902,1121528811856789657),(1909,101167352037399),(1913,1139540462862434485),(1918,6288161064911564122943093981323323),(1919,767597786244073872459924201513),(1922,990910679036272788),(1923,1139543212514050236),(1926,15385093524711979917386),(1932,693304457154453901099019993108),(1933,93698835389605563578744891),(1937,103371643980136991590907944),(1940,13208904645170453839910),(1942,767593555003750291345859493947),(1944,767595368392479715489584840816),(1947,16913317990),(1950,12986931214640378028061),(1963,126455917813862),(1966,228706942173246),(1968,1053941276435390516),(1970,16107602032),(1974,136902687924377),(1975,810731500172943415),(1981,1080990367829262441),(1983,210015244607591),(1988,1139516820879220884),(1998,3468384238362692083737),(2000,886423103283045288725422334016),(2006,508966138702258249),(2009,2292184664666115886695801392857120),(2010,1612349146718330947),(2013,13208904694653712138340),(2014,72544183289042124896305216),(2017,1148554810351853737),(2018,1720514711739228260),(2025,1080992565509857332),(2028,111225344864161332093001769),(2029,7464521014882104927849273736601665),(2031,7140002462433784981621373026418776),(2033,12080971816),(2038,16913006656),(2039,11474739607242592477278),(2040,1139547607875961019),(2041,30226023524740091458338844),(2045,15704948842),(2046,111225344864161881983033385),(2047,16912678936),(2050,140754603065503),(2054,1139547609687924923),(2055,1139547610426122409),(2057,1121523314298724505),(2066,3837386689776158580774),(2070,93700606277005850618298406),(2073,140754200109225),(2076,140754199847065),(2078,76171181937670413842841712),(2079,136902688022697),(2081,10200981528),(2082,594280739175997859333462286438),(2083,13423247432),(2085,9150269673678358126647),(2088,141304358969524),(2095,13614206093635862962250),(2096,83569595129889),(2098,7527113854721228750996),(2101,1135043461243666541),(2103,8539463953590726873444568101748809),(2106,34156213174257080894832713),(2111,475423986818733682331839037460),(2112,626470204172389951060542136468),(2113,1261043633482833940),(2115,96722920871109212194504764),(2118,12885426229),(2119,12886376512),(2122,13614206068893830946841),(2123,1153058409308135593),(2126,16107118704),(2133,1148554808674230455),(2136,1121528812863398057),(2140,76775607953990680858509482),(2145,1148547663124029642),(2146,12987052825575151968288),(2147,1148557009912447166),(2151,136904768422041)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2223197 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36e03a80db0105 0x361c41a864f120d 0x740418e3919aa 0x10c03a80bf01b6) (w 0xc023805d000e 0x3e8403f808280eb 0x242e78fbd207e 0x26144c1893f003a)) (q (w 0x1c03a8987167e 0x7601f805d0006 0x36b405f8611014d 0x1744c18003130a) (w 0x1d60488009007e 0x20c03a80f312f9 0x740488009040e 0x1d601f805d1306))) (q (q (w 0x28bc2b785a51d99 0x2402e8003038a 0x2fc44b9407f8122 0x1fc4a38921155e) (w 0x10c03a8b930dc6 0x7600e805d000e 0xbe452e40758d02 0x1fc846801c80ff)) (q (w 0x1fe03a8009007e 0x261c4868a6512f9 0x36e59f89851306 0x1b7c80687571751) (w 0xc04880db05f2 0x13a4276803f00ba 0x1fe00e80cb00fe 0x20dc73788d7017d)))) (q (q (q (w 0x3e840cd8a0306c2 0x2415b8091130e 0x26144c18681124e 0x7401f805d0006) (w 0x1e03f80070086 0xd8400ec07d0d85 0x20c28080bf17d2 0x403418e8ff1008e)) (q (w 0xe00380030122 0xe00180750011 0xc4ef86210261 0xc36880a0800f) (w 0x34ec6a78de4807f 0x29a441a87430d3a 0x30e4606405d86d2 0xc047804319fe))) (q (q (w 0x244c620879a80eb 0x1fe33f8981125a 0x24113825f218d 0xcac65b826b15c6) (w 0x20ac1b083690646 0xc04786851b46 0x35644d640a184e2 0x85c6b8821481bb)) (q (w 0x12c40518e67007a 0x37e52484ed0006 0x1a7a077c86303a9 0xb9c51280d30d8a) (w 0x3ce0028f0c81a7 0x24400482e10421 0x26040028d2881eb 0xd840768987008e))))) (q (q (q (q (w 0x154414e826b130a 0x1a14021888f181a 0x1edc3f98003011e 0x20c36d87bf0ef2) (w 0x13d481e40ed8a46 0x335413580d30da2 0x425c68f8d5f008e 0x1b6c3a1883501da)) (q (w 0x34e00180830d0a 0x13d410f86d104d5 0x243c32585cd0492 0x357c81f80470766) (w 0x20c34290971a3e 0x2434001808f0086 0x3cc40340ed922e 0x17340238b8b01e7))) (q (q (w 0x3d407d41078c8e 0x141411986a281eb 0x2412086c32b0b9e 0xecc38c80ed020e) (w 0x2c4486891701ea 0x81c001808f0086 0x34e29180d30106 0x3d45b481071225)) (q (w 0x347c4868917120a 0x34e06984d709ba 0x34c05dc0bb04c9 0x3b605d852281a7) (w 0x3b405d84810011 0x223c47381b2820f 0x1dcc05d903f0b3e 0x1d0c66c883b0dfa)))) (q (q (q (w 0xc0478a2d106a 0x44e04180ed0086 0x309429885211109 0x2134089846109b2) (w 0x59c66c8c75121a 0x1d245b28b4f0692 0x20dc41c87730e86 0x311451688351066)) (q (w 0x41c53886d1017e 0xc05d8207011e 0x3b402180d30106 0x1fc04740d381ea) (w 0x1d7a03fc0bf0006 0x34c04d409f813e 0x34c3728db881eb 0x41c76e8b9e820f))) (q (q (w 0x37a07ac2f501ea 0x7e206fc0f501de 0x37c04d82f509da 0x35c4263409b81a6) (w 0xc2118ccf0522 0x13b417a90cf0962 0x12401e40df8146 0x28c28d86d101be)) (q (w 0x12617a809b0962 0xd74690822f060d 0xa3405280031c92 0x8c004409b8522) (w 0x8e02480d309ae 0x8c34c80730b5d 0x8e36b80d30136 0x5ec26c906f0fa5)))))) (q (q (q (q (q (w 0xb84059903d040e 0x23c04186d70046 0x2402480d30006 0x1d67f780748047) (w 0xb8404dcc45040e 0xc06982b305e6 0x223c03a40df817e 0x1d605f8003188a)) (q (w 0x12403fc07f0011 0x13e26b804e81df 0x12407780df03f2 0x20a011c0230dca) (w 0x7e47f684d700ba 0x34c05f80ef05e6 0x1760048003011e 0x34c17980290d2d))) (q (q (w 0x5545b440df8012 0x141460a8971130e 0x21c3f580a081df 0x243c4be89291626) (w 0x81c06980ef132e 0x41e26b80f58a0a 0x264c4dd80dd1229 0x40f206ec983125e)) (q (w 0x41c55b80b3182a 0x34c001808f01ba 0x240418505040e 0x5a411040df81be) (w 0x1c170807105c6 0x124001805d01be 0x18cc68340078046 0x16bc03886990972)))) (q (q (q (w 0x1d2011c09105c2 0x1240698023040e 0x8e0038a710da2 0x27cc3038207085d) (w 0x2b2441a87730692 0x34c0218c4508c2 0x176001808f017e 0x37e30382871cb1)) (q (w 0x2da402584dd0381 0x29c436880bf0122 0x1dec0c68d06820f 0x41c06f8e991322) (w 0x2fa472c88350e86 0x17400180bf05e6 0x1240488a710da2 0x8e06980070046))) (q (q (w 0x37e4c984d90f79 0x20e45a780231306 0x1240698be91cb2 0x29c436880bf0122) (w 0x2432003c003000e 0x27cc04c8cd916ea 0xc04787730e86 0x1f1410640238086)) (q (w 0x81c04185050046 0x2fa04cc0090047 0xc53886d10136 0x1c81f888f01a6) (w 0x12481f80990092 0x45a04cc0d3000e 0x2a0c05e8e890da2 0x2b8c05289f9015a))))) (q (q (q (q (w 0x5a40b681b10522 0x20f403885a51a0e 0x13a404c82e1156e 0x34c0018007207e) (w 0x41844c040078092 0x11c06a8b208133 0x3c6a04dc69d0122 0x1de47968f310412)) (q (w 0x23c3f387ef0fe6 0x2b600380d30006 0x26c590857d1db5 0x34c0038047015a) (w 0x1fa04dc0050086 0x26c03fc0911b5a 0xc08e808e8137 0x2b6003804701a6))) (q (q (w 0x1a14105803f04d5 0xc047836301a6 0x173400380470086 0x1fc499837d015a) (w 0x26c493892d1262 0x1fe81f80d3000e 0x1aa04dc7930141 0x20d458c8559031a)) (q (w 0xc05f85191cb2 0x1ae003804701a6 0x20b437e867f210d 0x390428281090d46) (w 0x169403586d10012 0x13a455b883d0ade 0x20c003807f207e 0x26ec04d8fda80ff)))) (q (q (q (w 0x26e44c18091008e 0x3cdc069892f000e 0x245481f80d3135a 0x3f6204dc0d300fe) (w 0x26e402389bb212a 0x3a8c81f892f0376 0x260c4d689150136 0x34c001808f00fe)) (q (w 0x244424407f800e 0x1aa04dc07f01a6 0x1fc06980911ef6 0x4114041809b0da2) (w 0xc04d86d1017e 0x1d2035c09101a6 0x20c06980bf0a32 0x34c035803f00d6))) (q (q (w 0x1374487406b800e 0x81c07a8c1500eb 0x1ac004850500fe 0x55427286fe8137) (w 0x26c4c38b69132e 0x24041850500fe 0x81c06e409b80d6 0x26e03f80d30136)) (q (w 0x1fc0358ecd0011 0x1fc53e80d3000e 0xa455b40a181a6 0x284069807f0dae) (w 0x8c03580090136 0x8e069806b0012 0xa64c18c291229 0x1ae34e8c291ffd))))))) (q (q (q (q (q (q (w 0x15d405f8c451445 0x26147de89811f86 0x7b405983ff00d6 0xa4003802300fe) (w 0xc04780d30086 0x24401f805c8053 0x1c06980290012 0x31b4131402980fe)) (q (w 0x1fcc5a78cad100e 0x1469487f90ff6 0x26544c88155024e 0x12c1ff890f10ca) (w 0xc047820716aa 0x17682f8ae08097 0x12c4c981a11375 0x135c6d585cb040e))) (q (q (w 0x2be434b84710ade 0xbcc73786d10476 0x1fc04180db0052 0x8c7e1804701a6) (w 0x13742a24029800e 0x1f444038b7b02aa 0x24103850501fe 0x20c7e180db0052)) (q (w 0x8c03f800701a6 0x13646a787bc8053 0xd2c26e804a80d7 0x264469d83eb181e) (w 0x1ac4c9890f132e 0x1fc0238e550106 0x2d9441a8b190e86 0x39dc41c8b4f106e)))) (q (q (q (w 0xc05f80230a3e 0x1e00380d30052 0x1c048804f2161 0x265a003c02300fe) (w 0x124003402387d6 0xa60048d19000f 0x136403a40498122 0x240268ed88097)) (q (w 0xc0478083000e 0x366a026c049008e 0x2a3c0f5816f045e 0x1a341a8804d019e) (w 0xc038802d1a0e 0x164c2b78049000e 0xb48288c00805b 0x41441f7402d800e))) (q (q (w 0x241a016c007005a 0x423c64b86bf1c26 0x81c7f18081058e 0x23c05f8049000e) (w 0x1b94026c69d0006 0xb402483d107de 0x1c0268e24809f 0x14942ee8884809b)) (q (w 0x2d945a7865d0206 0x21544a288371072 0x1afc30684a509b2 0x423c8238c9704e2) (w 0x81c7f18081001e 0x2a1434e804d0016 0x2fc02480071c4a 0x13c001808f005a))))) (q (q (q (q (w 0x5d42a78ce0801f 0x31b420184cf0156 0x3aa429387c101aa 0x1bbc3a18681169e) (w 0x1ca4093878d0f22 0x55426e8c1f003e 0x23c1928207000e 0x20c8218e310006)) (q (w 0x1c4fb800f0092 0x39ba00fc0071fc6 0xcac00486d10f3a 0x368c41583610646) (w 0xb61388003011e 0x2ac388854f002d 0x1f042678c6d0806 0x2c645a785270a56))) (q (q (w 0x1e343c886ef0e86 0x20c0938945005a 0x81c4fb8003011e 0x3c4a3857d10aa) (w 0x554024894b1242 0x1c00f890709ba 0x5e003908f009a 0x13fa00fc007211d)) (q (w 0x32342ef80830e0e 0x21544a284a31f6a 0x9c464b86070caa 0x1c7f18ea9040e) (w 0x20d458c80050ade 0x20dc5b288330e92 0xc04783691592 0x1240058a49017e)))) (q (q (q (w 0x3e0078017003e 0x3c00fc6d10051 0x32a007c0171802 0xfec44240178da2) (w 0x1d6428185070a4a 0x20e40418b65169e 0xda474f8c19106e 0x129426c8017017e)) (q (w 0x21c41038993135a 0x23c81c81891306 0x22a2016c0490006 0x1c4a3800f1a8a) (w 0x262027c00f1a8a 0x411c252807b0d06 0x36dc003804b040e 0x40e2035c04f001e))) (q (q (w 0x3c035801f803e 0x1d0c66e904680d7 0x20c28f8e9f106a 0x124003806b017e) (w 0x13c0078d451b6e 0xb1a035c003011e 0x3a04025808301de 0x1c035800b132e)) (q (w 0x13c0078db70092 0x1b4481c890680d7 0x3bc03d800902aa 0x13645f5893f0106) (w 0x1c024894b094a 0x2fc62483ae80eb 0x13642bd84a500ea 0x24fc4a58beb1282)))))) (q (q (q (q (q (w 0x36dc6a2804f00d6 0x3e0248007001e 0x25247e980c71fb1 0x3aa2027c93f128a) (w 0x20947f1406b800e 0xfc3ce8323211e 0x124003818f0da2 0x10c2aa8003011e)) (q (w 0x1a04617403f801e 0x3c2aa803f0012 0x1ac02480070006 0x140458f9046807f) (w 0x6e41f78ca3040e 0x1a045a780090da2 0x1c007818f0f22 0xfc001808f0092))) (q (q (w 0x1ac66f8fe280d7 0x3c0c78043064a 0x1240038003011e 0x328c280804e80d7) (w 0x2436881b9008e 0x2fac4a289210cfe 0x63c041806b10aa 0x1c001808f001e)) (q (w 0x1c847803f0092 0x1ba43eb887e807f 0x162466f8101064e 0x21544a28b650dfa) (w 0x325c41b883b0392 0x28b415e82710036 0x3f8c847800b040e 0xfc05f8c45009a)))) (q (q (q (w 0x3c0218049011e 0x251a00dc0070006 0x250401fc8ef0312 0x252c00d80951eda) (w 0x13600780070092 0x25040c48075128d 0x9ac476804f9eda 0xd8c00d8685009a)) (q (w 0x3c0218003011e 0x13c00d404d800e 0xfc05f404f800e 0x3dbc7b68941009e) (w 0x1c024894b0036 0x251201fc00f0086 0x2512026c007009a 0xfe003804d007e))) (q (q (w 0x13640d1860702f1 0x640b28f6d1322 0x1d0c3a086fd061a 0x20cc41d80b7016a) (w 0x5445568913106a 0x147c43688ad145a 0xd8c00d81c31362 0xad4001808f064a)) (q (w 0x3c0218049007e 0x40e200cc03f0d06 0x1a04004801b0da2 0x1a1400c826b007e) (w 0x1e3463c9043009b 0x23c007804306c6 0x22027c003007e 0x63c48b810d046a))))) (q (q (q (q (w 0x2f0c1038049000e 0xfc02787730106 0x23c007804306c6 0x6c03385a10006) (w 0x624342801904d6 0x7fc01040678036 0x6742d4875b09ae 0x19c026891500ca)) (q (w 0x6c1038bc30536 0x1a1400c826b06c6 0x443a18773000e 0x23c192804f0eda) (w 0x10c01f82b50006 0x7c00d4011801e 0xb45c680828033 0x2fc7b6897d09b2))) (q (q (w 0x1c49f801b0032 0x660088049130e 0x172c57085871301 0x401428085fd0d5a) (w 0x2d943e98149010e 0x1b6c3dd8743059a 0x9ac04180170052 0xc04786850956)) (q (w 0x2c40038b3f127e 0x243426e800f0086 0x444c3840f0032 0x5c135401f8092) (w 0x7c4be90330956 0x2cfc00c890d0162 0x10c00d8011127e 0x23c3428007001e)))) (q (q (q (w 0x39bc13540078006 0x36948078361001f 0x1de40048bc30e6e 0x23c34287bf0d02) (w 0x4615c80070006 0x460088cd90105 0x264433f81150011 0x1c17c802b1a22)) (q (w 0x5c51680be802f 0x23c36d8743106a 0x444a080830006 0xac025890f0162) (w 0x411a008c00705f2 0x2200bc00703e2 0x1b6c3db801701fe 0x12c48780b10106))) (q (q (w 0x54200bc043040e 0x2fc7ff80b109de 0x3ab40048003011e 0x6627480070086) (w 0x10c47688a72085 0xddc007401b8106 0xfbc159801b06c2 0x369436f84c514ba)) (q (w 0x4400b84e90032 0x1c001808f0d0a 0x404c01a400f8086 0x1c390856f00d2) (w 0x1c00780691a76 0x292c0429046801f 0x1c0078d3b00d2 0x29c3038f368023)))))))) (q (q (q (q (q (q (q (w 0x37cc02340178012 0x2f400680791d12 0x2b8c1e182ab0152 0x1374683816902da) (w 0x24557846500e2 0x42ac5208e25017e 0x13a452182e51086 0x2a00cc083000e)) (q (w 0x2fc0418019002e 0x13a44218a432156 0x3c1728011155e 0x1a0c575400b800e) (w 0x146476288351632 0x2446d28e390106 0x15bc005840f0d6e 0x3e0038e251496))) (q (q (w 0x11c0258b8d0985 0x2446d28069186e 0x20c005840f000e 0x23c007804306ee) (w 0x1e0c4a340118006 0xddc00880090d02 0xc047800f0086 0x2e4c490400f8016)) (q (w 0x3acc67789731cc2 0x1943a186810fa6 0x9ac0f7800b081e 0x81c0038685001e) (w 0x10c04180090a0a 0x5e23680068023 0x5c7ab8c151cc1 0x1a14007826b0022)))) (q (q (q (w 0x2428282070016 0x81c5ab40118106 0xd8461b8ea90af6 0x3694737814b008e) (w 0x7bc02580110122 0x1a14007826b0db2 0x3e005840f000e 0x64c111849b1119)) (q (w 0x7645b28a370fa6 0x59c01887bb0e86 0x20c4898043094a 0x1c00480691486) (w 0x11c68c886d0016 0x2c2078a850b66 0x4403689ae8023 0x3cc0684011800e))) (q (q (w 0x103c0238f611292 0x38946d286830016 0x467f180070022 0x944863856103c9) (w 0x17200bca4b071a 0x6600589451ec2 0x3fca00dd0750015 0x345ae8199015e)) (q (w 0x174c2e881cf017e 0x244c093801b0b96 0x129410380190d06 0x20c02380051ff6) (w 0x1c001808f1b4a 0x135c005840f150a 0x15c0088fe309da 0x5e00b80068023))))) (q (q (q (q (w 0x150c00cc58b0f9d 0x6e207804b094a 0xf6a00cc0470031 0xeb462c401f846e) (w 0x1ad41678323061e 0x2d9457085cb1fa6 0x1b0441988370e82 0x1b7c1d58003011e)) (q (w 0x6c28087a7052e 0x2fc00c8549008e 0x12c2528da50106 0x2c207800700d2) (w 0xd840db801e8037 0x642a481450036 0x1e9c00b80bf17d2 0x1a4041804b1fc6))) (q (q (w 0x129402b8da50dbe 0x103c542800f000e 0x3d9400882b30016 0x3c0038093127a) (w 0x244c0ca892c801f 0x2dc4236804301c6 0x2c20783370dc6 0x1c00782ef01f6)) (q (w 0xc457808e8023 0x409200bc0bf040e 0x5c0218d07031a 0xcdc6a78743106a) (w 0x81c177800b081e 0x2c8c26b8a2f0ade 0x2fc0418007001e 0x3ec0488f370022)))) (q (q (q (w 0x46003800f05de 0x1a00bc7830015 0x20a00cc00f022a 0x81c54e87b701fe) (w 0x137c2aa80190012 0x447e2401b8016 0x3c0428b9c803f 0x15d48124021800e)) (q (w 0x81c005801f0053 0x2a42688743106a 0x10c65b82ab031a 0x2fc00b836106ee) (w 0x23c26f83ff0036 0x3c177800b0006 0x141460a4017800e 0x20c00c8009040e))) (q (q (w 0x2c0088b690aaa 0x2c26c8b5e8037 0x2fa405f801116d2 0x379400bc0170036) (w 0x10c2e689e68037 0x8402389b9017e 0x246d280690032 0x23c4d685870036)) (q (w 0x444dd84a50006 0x5e0058007002e 0x1c36f86d901b1 0x6600880470106) (w 0x3c003816b1439 0x14141308eda8037 0x2a1400d80091c82 0x440238083040e)))))) (q (q (q (q (q (w 0x2ec005840f0096 0x425c00c800f002e 0x6600b800f0032 0x6e00780ed002d) (w 0x141466c8b1f16d1 0x1d0c00480830016 0x1afc41c8b4f106a 0x81c001808f06ee)) (q (w 0x4400380191b4a 0x4d2001c01b0086 0x64001826b1a22 0x1c0078011002e) (w 0x1e4ed80038d0a 0x2622004c0031be9 0xc6d989632096 0x3e21984fa8017))) (q (q (w 0x16c2008c0030af1 0xc4d940178006 0x6e00185aa8033 0x246a00fc0031379) (w 0xc4a640218006 0xb600189988057 0x258a018c0031395 0xc4e240358006)) (q (w 0x10e00186e6807f 0x21f2023c0031311 0xc49a40498006 0x13e0018302809b) (w 0x21aa02bc003083d 0xc64c405d8006 0x19e0018e3480cb 0xaea034c0030601)))) (q (q (q (w 0xc700406b8006 0x1d60018ed480db 0x41aa03cc0031dfd 0xc77e407f8006) (w 0x216001842a8103 0x18aa043c0030b09 0xc09f408f8006 0x24e00188b88123)) (q (w 0x397a04ac0030b19 0xc0df409b8006 0xe0018c508143 0x62053c59d159d) (w 0x36c401f40ab9106 0x2c60748070815b 0x11e2059c2dd03e9 0x17c83240b78b46))) (q (q (w 0x2f6002865e8177 0x125a000c00102b5 0x1b4c0eb40bf8b22 0x32e0558718818f) (w 0x1ea067c0ab02f9 0x12c7ef407b89b2 0x1b60368f1881a3 0x1c2069c6d30379)) (q (w 0x17c22d40898112 0x1b6005806c80bf 0x13206ac1b50a79 0x3664eb8035057a) (w 0x192206ec5070e15 0x1e1438a861d049a 0x2d9435b8df107f6 0x1bf440a84c9103a))))) (q (q (q (q (w 0x3cf40418c251042 0x53405f8501094a 0x1a2440f8b4f218a 0x43a05fc4e30b22) (w 0x17440a9808d0abe 0x140c06e408d8ba6 0x2e4301806281bb 0x18e27184a51e7a)) (q (w 0x2e68618a0f00e1 0x219c22280411cf5 0x170c86180b90476 0x18c404480418c62) (w 0x5ba044c09b0b96 0x1acc06282851b52 0xaa473d80c31a02 0x2242e58071036a))) (q (q (w 0x6205cc09b0012 0x38e01f80310b9a 0x1b4c063842d04f1 0xe7407180c781a6) (w 0x34e2e5838d0476 0x3a62a4814d0119 0x136c46483230ba9 0x24b416a8dc51226)) (q (w 0x34c1c683611302 0x26c04480090172 0x1f4c07440ed8b9a 0x1b6c3dd874316ca) (w 0x21b427184a50a2e 0x21c01180a91302 0x173407680b71b9e 0xe7406384710106)))) (q (q (q (w 0x34c1c6823b0b96 0x26c04480090172 0x8c09280d28047 0x2e404d80890012) (w 0xe7406380d3213a 0x2405c838d0476 0x8e04485cb0136 0x24c2044cc83130d)) (q (w 0x2e62e689171b8a 0xe842e681551231 0xb5c2e68918818f 0x19ec84340ad815a) (w 0x3a684e80e281a7 0x63433d8c5d1e51 0x13240ee80a9055a 0x20c40e88151406))) (q (q (w 0x2312076c0e30022 0xb7c07686890cf6 0x287c04480e30022 0x244a077c5cb1c82) (w 0x38c34484e1015a 0x101406640ad8112 0x244c7da85d30ba2 0x4462e89af135a)) (q (w 0x38c6f881dd0a2e 0x2e042018442819b 0x31c4dc89170256 0x17342ef85dd0172) (w 0x7746f88c4f019a 0x1cbc5a782b305ba 0x207c0768a030992 0x3bc056881d102a))))))) (q (q (q (q (q (q (w 0x287c04480e90a2e 0x4472080e309b6 0x8c2e5809b0106 0x1fc36980a08047) (w 0xfdc1f2408981c6 0x3ac383861b07d2 0xc3c2db8203040a 0x175c2ec855f061a)) (q (w 0x2b64198af08143 0x13ec07580e71129 0x2e630a86170b6a 0x157c30d80eb09fd) (w 0x185c2da80b90a0e 0x2e63a485190c2a 0x331c016844902ed 0x186c04d80a108e2))) (q (q (w 0x1acc2af80eb0616 0x80c280850709fe 0x38c2e585bd09ee 0x1fcc3a4874100fe) (w 0x176405c86c1106a 0x1464024803f0bae 0x224135804706d2 0x9ac02380ad000a)) (q (w 0x324427b40058112 0x22942af861b0026 0x29c02640a18a32 0x1ae015806b00ca) (w 0x11c024802b0142 0x28451380c48143 0x20cc41d87490dfa 0x9ac28c85cb0d7e)))) (q (q (q (w 0x1bf458b80528143 0x13dc3e287c90eda 0x141c0a9832f01fa 0xac03587650aba) (w 0xd841b98a8d06fe 0x173402480e10142 0x11c07185d90bae 0x1fc002826d0a32)) (q (w 0x185c00186150bfa 0xfc2da808904d6 0x644207806680a7 0x1f4441984590a8e) (w 0x141c0a984fb0e92 0x1241b9837f0aba 0x185c30a8519008e 0x3d72050c5b504d6))) (q (q (w 0x28427f85190e92 0x175c2e685b500a6 0x9ac28c803f0bb2 0x1ac57640538112) (w 0xdcc0a686290d82 0x157c191861b023e 0x140428386b3018a 0x1ae28c80470092)) (q (w 0x72050c34300dd 0x1242af861b06e6 0x172c0358519008e 0x9ac28c801c814f) (w 0x136425383d8803b 0x2b0422c40ad84d6 0xdcc02287b3015a 0x1ac0538153003a))))) (q (q (q (q (w 0x175c2e680490b96 0x11c01f80e30bb2 0x9b4044826b0a32 0x9ca00ec07f000a) (w 0x53400983b900ca 0xac3b4861b06e6 0x3142b9855f0646 0x12428085070d66)) (q (w 0x10442ab4013808e 0x53444a402b8aea 0x39427c404582a6 0x99c25387af0b2a) (w 0x116402283d90056 0x1d245a786fd0026 0x20cc41c883b1632 0x7400f8b9b106a))) (q (q (w 0x175c2e680490b96 0x11c03f803f0bb2 0x9b4044826b0a32 0x13da009c053000a) (w 0x1aec41987490872 0x26a00ec03f0a32 0x74015c501018a 0x22413585cb0026)) (q (w 0x14c03f800504da 0x834015826c8027 0xdc436088330e92 0x4c1358519008e) (w 0x2242e5800500a6 0x12147bf400580fe 0x4e01f801f0006 0x38c53a80050105)))) (q (q (q (w 0x1c1a002c01900fe 0x12403383f9184a 0xd34713401d805a 0x1160968cc48057) (w 0x76c06c89d9008d 0xbc001400b8016 0x42c08281191b9e 0x34ac147828d10ae)) (q (w 0x9b41a180250636 0x34409836106d2 0x2c159808300ce 0x10a001c26b008e) (w 0x1acc006c0a50612 0x12dc66d40538d62 0x1eec2528baa80cb 0x135c66684d10396))) (q (q (w 0x7c1ff8065098e 0x8e40c381eb01aa 0x399c05185d5013e 0xb4c01e80170042) (w 0x11c00582b30386 0x379c0188087005a 0x1960d38d06807b 0x134035c07103b6)) (q (w 0xacc001803d00ff 0x1ac00540038016 0x7ac782403d8566 0x17542758239198e) (w 0xb4c0108e670146 0x2c001803d009a 0xb4c03f4003808e 0xacc00580470042)))))) (q (q (q (q (q (w 0x2265ac82ac80ff 0x399c2ea8239007a 0xacc00180a900fe 0xfc446a40038016) (w 0xb5433d892c807b 0xacc0358003000e 0x19403840038016 0x1961b488128017)) (q (w 0x59410087070105 0x19c5c4830d07f2 0xf41918a9f005a 0x3bcc359826d0896) (w 0xdbc0248003018a 0x2e5c01080a30126 0x1d0441a87430ee6 0x11c01a88451066))) (q (q (w 0x5a4514407f807e 0xb400980711812 0x15dc00f409f8032 0x5a41f385530ace) (w 0x1bc263804d02e2 0x27c275803700e2 0xc2433486a70cc2 0x1400c8d9f00fe)) (q (w 0x1f845cb80210146 0x11c01a8845106a 0x1f628c807c80ff 0x1fc28080830116) (w 0x82a03fc035008e 0x11c1b7807f117a 0x1fe002803f006a 0xa3c1498073009d)))) (q (q (q (w 0x420c1a1809700e7 0x1efc7ce873104da 0x84049805d19b2 0x27e0418035008e) (w 0x3022053c0f315c1 0x17c5ac80ad802e 0x28c6f380a105ee 0x1bc0b480ac8143)) (q (w 0x2b66f3807103b6 0x1c2c3d187930cb9 0x2f407580e70c36 0x331c136844b06c6) (w 0x180c05683230686 0x3eb400f80a70c0a 0x1240168087094a 0x379c0188019006a))) (q (q (w 0x182053c0830126 0x28c053803d00be 0x11c0018ca1013e 0x9ac6f38005007e) (w 0xd2030c0c300fe 0x9ac0238021172e 0x74090407f9bce 0xed40b28153043a)) (q (w 0xa6c5c4830d076e 0x1d0c3a08b4f0dfa 0x20e441d80b50ee6 0xc140a888351066) (w 0x9b401e83230126 0xd40628ef30d66 0x3c6c0401d8146 0x83c05d90b901c2))))) (q (q (q (q (w 0x359c1168068801f 0x3c13680790c3e 0x20d441987730e92 0x1640458519009a) (w 0x20c0f585110d52 0x1fc051801d0a02 0x379c2f2826b00ea 0x16cc01a80470006)) (q (w 0x23a007c06114e2 0x166052801d99ce 0xbdc00f80550099 0x20202ac02d0142) (w 0xf7c40487731812 0x333c026801716b2 0x172c01882f700de 0x129402a826d005a))) (q (q (w 0xd4016808700ce 0xbc02d80930062 0x127430e40558d66 0x2cc45c58193032e) (w 0x1bf44038de91536 0x154c3f187df0e6a 0x2540b883e704e2 0xdc03784c7009a)) (q (w 0x1acc2e5805509d6 0xc42d98019006a 0x19c201bc0a30d6e 0x209400f90c30c62) (w 0xc40ed804d002e 0x331c353826d007a 0xd401b83230686 0x27c05880a314e2)))) (q (q (q (w 0x29c402380030086 0x13a007c00f00c2 0xc2201bc28f0302 0x20a027c6b300b2) (w 0x322c3c48a5115e2 0xc8c1a1826d00ab 0x84001804f00b7 0x13e6f3826b008e)) (q (w 0x111c29a8a010eb1 0x50c695808306c2 0x15245c0826680c3 0x1d0c1148b4f18da) (w 0x320441a88371072 0x1004335806080d3 0x174034826d1a2e 0xb7402681050126))) (q (q (w 0x3e40528293051e 0x12435983090bde 0x840aa803f001e 0x379c1358647008e) (w 0x16c0278019081e 0x11c0018de704d6 0x10c358404f8042 0x18616e806a80b7)) (q (w 0xe5c5d282571769 0x3a034c0f71972 0x211c078407580c2 0x39ec36785fd1f66) (w 0x93c0d2407986c2 0x1bbc5b2822919c2 0x1e46d1878d0f1e 0x5c45ac844b02c2))))))))) (q (q (q (q (q (q (q (w 0x17c14985f7030e 0x2543598155052e 0x2cc203fc7f104e2 0x1e3a040c5491016) (w 0x211c3748c1f0452 0x2bc374408b86ce 0x1e3c39582290192 0x2040458da30f1a)) (q (w 0x2543f8807f012e 0x9b40938075009a 0x64049805d00d2 0xc02d80830d66) (w 0x1401f800f0092 0xc4023802102aa 0x2bc38e407f809e 0x22c11486e901d6))) (q (q (w 0x307c040878f0f12 0x1d402680950fe2 0x1740418019024e 0xc8c1a1826d0126) (w 0x554027803100fe 0xfc02380490042 0x373c044404f800a 0x4c04180650152)) (q (w 0x3c0238de704d6 0x164a009c01904da 0x3eb400f806b002e 0xb403380130062) (w 0x175411c8cc7007a 0x399c051802505be 0x1401f800f009e 0x16401740058186)))) (q (q (q (w 0x142ea80b10d66 0x2c43594013801e 0x1453880430bca 0x11142458084804b) (w 0x17f426385c900ae 0x2d942a98b0307ce 0x368c3c6878f0fc2 0x3dc24c826d00f2)) (q (w 0x2d64082808104e2 0x32ec049804d012a 0xa4c147817105ba 0x172c2f685eb014a) (w 0x55402486b3005e 0x379c01885d50042 0xc01280b10032 0x4c0078005008e))) (q (q (w 0x133c0b48eea8027 0x8473382df00e2 0x20ec3a186fd1916 0x24c0338ac9106a) (w 0x96136826b06d2 0x2d943e981e70065 0x92c0aa814d0c12 0x141c5aa87bb0e86)) (q (w 0xffc66e802900f6 0x19c020801f025e 0xc404384a50126 0xb401280831bce) (w 0xf2012c0190092 0x15413540298146 0x841a1826d0646 0x331c53886a90052))))) (q (q (q (q (w 0x132c1fa8084805b 0x1e342a487430932 0x1240268c1f0716 0x7c01081550062) (w 0x104038816100c2 0x20c6f3809300ba 0x941f88029005a 0x331c35486a704da)) (q (w 0x29c400983230686 0xc023800f000a 0x3e2bf8688800b 0x30ac604867b1839) (w 0x1c451481db02d2 0x29400e8669000a 0x1acc35880430612 0x72009c0051bba))) (q (q (w 0x1ac400985d5001a 0x19ec036400d8d66 0x1cbc00e80970027 0x21c0338689103e) (w 0x302433d8fba804b 0x365c037801716b2 0x94051807103b6 0x19c344881d1406)) (q (w 0x379c04380050006 0x341a012c00d0d66 0x164c0da801705ba 0x93c705402d80e2) (w 0x37c40688f2301be 0x6c06d80b30a2e 0x172c0418071005a 0x132440e8b650076)))) (q (q (q (w 0x1a2440f8b4f102a 0xc6f380870096 0x1acc01285d5000a 0x10c538400d801a) (w 0x26b200dc6b30bca 0x302433d899119ba 0x9040ed8169002e 0x1a2440a84c900e2)) (q (w 0x29c4002800300ce 0x3435985e5010e 0x1acc052801d0106 0x262006c00d005e) (w 0x29a40af40178cf6 0x3200ec81514a2 0x27402d400d8186 0xb60618052804b))) (q (q (w 0xce2c084db0d11 0xde03880371451 0x205428b8e2314f5 0x159c0198ddd0cf6) (w 0xa4c14782dd16b2 0x100478385f1006e 0x1400186b3004a 0x30c016808300b6)) (q (w 0x159c6f18834804b 0x3a0c2008f0714d2 0x136c04181691bba 0x14001805b00e2) (w 0x1bc17b81050baa 0x34ac622402d804a 0x1f4534403386c2 0x140404180331bba)))))) (q (q (q (q (q (w 0xbdc0378105005a 0x9600280250baa 0xb6264867b019d 0x2ef2009c7270025) (w 0x168c038802d0352 0x174008907e805b 0x379c001802d012e 0x3400280970026)) (q (w 0x25483f4013804a 0x379c00280030026 0x4e012805d012e 0x8c410c80771b4d) (w 0x6d4683828902de 0x3ff44d6402d80e2 0x26044d8892d18ba 0x2d9403080338cf6))) (q (q (w 0xb40088689103a 0xc02e801300d2 0x1acc2e58de7000a 0x1cc009c0c3004a) (w 0x2aac05481dc805b 0x132404180570d8e 0xcc04a8689102a 0x11ac40e84c716ca)) (q (w 0x1742fb8b590d12 0x1ac4359805f18b6 0xa4c01180050006 0x4c14782dd012a) (w 0x30c0128de7005a 0xa484086b28027 0x379c00980c30146 0xd3a006c00d004a)))) (q (q (q (w 0x6c0064013941e 0xbc05280728037 0x94c4b74023801a 0x244c4c089b1125a) (w 0x2d3c37e80150cf6 0x207c41087df16ca 0x1a2465c8817103a 0xb7404a810500ba)) (q (w 0x6c0118293051e 0xbc2e585e5014a 0x3400280030d66 0x30c00d40158186) (w 0x120c12582588037 0x13242908b0303a6 0x24b47238b651502 0x20544c0895b1362))) (q (q (w 0x172c344867b103a 0x1400186b309b6 0xa4c0b885d50b66 0x6c6f380950d6e) (w 0x3400a80a305ee 0x5c1db400d8186 0x6e33d8ce8802b 0x5641086fd0029)) (q (w 0x32a011ce9112e9 0x14041867b0a2e 0x3022012c00d0686 0x3c34481b50ade) (w 0x244c02a896e801f 0xc003867b02be 0x341a18323000a 0x34c16e800a805b))))) (q (q (q (q (w 0x21c34488210dfa 0x379c19180050006 0x34012802d00ba 0xc8c00180148017) (w 0x4200ac005001a 0x60a008c095016e 0x6b45c0854901ba 0xef412180450a2e)) (q (w 0x1324207844b0646 0x208437e8b4f102a 0x5440f872f189e 0x2c008805d0d12) (w 0xb40418de7004a 0xc002800d198e 0x1e0038005002e 0x2aa434481db1855))) (q (q (w 0x20c0af8a69106a 0xa400280670006 0x3114663850f000e 0x1c2005c00d0686) (w 0x2a4155400f801e 0x20c00e83610db6 0x3c40a84c905be 0x1c01480670016)) (q (w 0x140068cc70a1e 0x234031400b8006 0x26444d889af07f6 0x37c40a6867b10da) (w 0x2aa4041844b0a2e 0x2054264881d16ca 0x1bf41db881f169e 0x21c03386891042)))) (q (q (q (w 0x2fa007c01b0052 0x25d44a9896b047e 0x46041851710ba 0xfd4816825d1c15) (w 0x3fcc1fd8990802b 0x54134826f0cf6 0x112c0a9814d1be2 0x205426489ef0106)) (q (w 0xedc1da8343001e 0x19c34488210dfa 0xa40058de7010e 0x14663850f000e) (w 0x56001800d0646 0x21644ab8cdd017d 0x20c28b801106c6 0x16cc00a80230992))) (q (q (w 0x20541a18323001e 0x19c344881d1406 0xa40058de7010e 0x34663850f000e) (w 0x88a007c0050006 0xfec37584fd1762 0x129463a90c50246 0x261c59f89551be2)) (q (w 0x3c430896912fa 0x20c060844b0686 0x20745b288170e92 0x2d3c40a84c913de) (w 0x21c0338689103e 0x1c014800b1bce 0xc0068cc70a1e 0x77c06b400f800a))))))) (q (q (q (q (q (w 0xab41cf8b5902ba 0x77404140118556 0x19c34488150992 0xb7c00880a9010e) (w 0x2c6f3800f1cce 0x143c00380a30052 0x34663835306aa 0xe04d8003000a)) (q (w 0x26c001834d1651 0x1e0d58002800b 0x1a2440a8a5111ad 0x19ec4d780ab0017) (w 0x1c0028bdf012a 0x29445164007a13a 0x2ac4b78689102a 0x2f7c04a867b12b6))) (q (q (w 0xa003c007000a 0x1c04d800d8056 0x37dc0098c5a800f 0x6dc6e3400f820a) (w 0xb6c00783890222 0xd342ea80068023 0xe241e640138006 0x7ac017400f801e)) (q (w 0x3e241a68185014a 0x5604d80070006 0x26b428f82450d11 0x254496801105b2) (w 0x19ec0558913002a 0x26c0e6834d0026 0x2bca009c0070006 0x1c001809b05b6)))) (q (q (q (w 0x24b416c800a802b 0x19ec0558913135e 0x17540098015012a 0xc04d834d000e) (w 0x3c0084007a13a 0x1c0af400b85b6 0xc0618050800f 0x1e003809b001f)) (q (w 0x4641987f30071 0x1c001834d0121 0x29d400140138136 0x840008822802b) (w 0x1864713808300ba 0x2c645848c8d1f6a 0x147c35d88350e86 0xc1a68005009a))) (q (q (w 0xc4005801f0c0e 0x7341a68019012a 0x9ac04d80050006 0x4446b4001800e) (w 0xc41358001007e 0x600980070032 0x1b847138be304e9 0x26c16d8003069a)) (q (w 0x1a000c0030002 0x2bfa005c00314ea 0x146400a80310022 0x2c01f801904d6) (w 0x2e04d800f0106 0xddc02682c313fd 0x22bc41a8773000a 0x9c1368001006a))))) (q (w 0x2c53a800704d6 0x2fa404d800f0006 0x29d4003800d0042 0x24001809b001e) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h43 h48 h58 h64 h105 h106 h112 h114 h123 h125
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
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
  have u42 := (R u106 Z2117 106)
  have u107 := (R u43 Z2170 43)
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
  have u109 := (R u121 (R u106 (R u105 Z2096 105) 106) 121)
  have u97 := (R u121 (R u106 (R u105 Z2098 105) 106) 121)
  have u73 := (R u121 (R u106 (R u105 Z2100 105) 106) 121)
  have good : Claims4 f s2223197 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1013,(R u43 Z1757 43),Z2808⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3935,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1286,(R u7 Z1977 7),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R u6 Z647 6),Z4013,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1423,Z2329,Z3351⟩,⟨⟨Z873,(R Z4095 u114 114),Z873,Z873⟩,Z1561,Z2656,Z3596⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3864,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1071 6),Z1834,Z2834⟩,⟨⟨(R u106 Z460 106),Z3953,(R u106 Z460 106),(R u106 Z460 106)⟩,(R Z1347 u59 59),Z2023,Z3178⟩,⟨⟨(R u7 Z688 7),Z4032,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1480 u89 89) u125 125),(R u48 (R u43 Z2389 43) 48),Z3412⟩,⟨⟨Z919,(R Z4134 u109 109),Z919,Z919⟩,Z1581,Z2682,Z3652⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3897,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1116 7),(R Z1878 u5 5),Z2856⟩,⟨⟨Z527,Z3975,Z527,Z527⟩,Z1382,(R u106 Z2156 106),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 Z730 71),Z4051,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1513,(R u48 Z2448 48),Z3467⟩,⟨⟨Z950,Z4157,Z950,Z950⟩,Z1615,(R (R Z2747 u113 113) u125 125),Z3733⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3913,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1156 71),(R u70 Z1940 70),Z2887⟩,⟨⟨Z580,Z3991,Z580,Z580⟩,Z1405,(R u43 Z2233 43),Z3305⟩,⟨⟨Z792,Z4073,Z792,Z792⟩,Z1534,Z2627,Z3522⟩,⟨Z981,(R u1 Z1647 1),Z2778,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3828,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1027 u5 5),Z1778,Z2812⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3941,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1309,(R u71 Z1994 71),(R (R Z3077 u59 59) u64 64)⟩,⟨⟨(R u70 Z661 70),Z4017,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1431,(R u48 Z2343 48),Z3375⟩,⟨⟨(R Z896 u114 114),Z4099,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1565,Z2660,Z3614⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3874,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1079,Z1847,Z2838⟩,⟨⟨Z474,(R Z3961 u109 109),Z474,Z474⟩,(R (R Z1370 u89 89) u123 123),Z2038,Z3200⟩,⟨⟨(R u7 Z700 7),Z4036,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1484,(R u43 Z2394 43),Z3433⟩,⟨⟨Z928,(R Z4138 u109 109),Z928,Z928⟩,Z1585,Z2693,Z3660⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3901,(R u6 Z260 6),(R u6 Z260 6)⟩,(R u7 Z1127 7),(R (R (R Z1904 u69 69) u97 97) u109 109),Z2863⟩,⟨⟨Z550,Z3979,Z550,Z550⟩,Z1386,(R u43 Z2188 43),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z745,Z4058,Z745,Z745⟩,Z1518,(R (R u48 Z2460 48) u64 64),Z3486⟩,⟨⟨Z957,Z4161,Z957,Z957⟩,Z1621,(R (R Z2752 u113 113) u125 125),Z3741⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3921 u109 109),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1172,(R u70 Z1947 70),Z2896⟩,⟨⟨Z593,(R Z4001 u114 114),Z593,Z593⟩,Z1411,(R u106 Z2263 106),Z3317⟩,⟨⟨(R u65 Z821 65),Z4077,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1538,(R (R Z2644 u113 113) u123 123),Z3550⟩,⟨Z991,Z1696,Z2783,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3832,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1045,Z1804,Z2817⟩,⟨⟨(R u1 Z370 1),Z3945,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z2002 71),Z3098⟩,⟨⟨(R u70 Z670 70),(R Z4023 u109 109),(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1454 u25 25) u61 61),(R u106 Z2374 106),Z3382⟩,⟨⟨Z902,(R Z4106 u114 114),Z902,Z902⟩,Z1570,Z2664,Z3618⟩⟩,⟨⟨⟨Z161,Z3881,Z161,Z161⟩,(R u70 Z1093 70),Z1851,Z2843⟩,⟨⟨(R u43 Z484 43),Z3967,(R u43 Z484 43),(R u43 Z484 43)⟩,(R (R Z1374 u89 89) u123 123),(R Z2061 u112 112),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u71 Z714 71),Z4043,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1494,(R u43 Z2399 43),Z3439⟩,⟨⟨Z935,(R Z4149 u114 114),Z935,Z935⟩,Z1598,(R Z2699 u114 114),Z3690⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3905,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1142 71),(R u6 Z1914 6),Z2878⟩,⟨⟨Z557,Z3983,Z557,Z557⟩,Z1390,(R (R u43 (R Z2194 u41 41) 43) u59 59),Z3291⟩,⟨⟨(R u48 Z752 48),Z4062,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1523,(R u58 Z2561 58),Z3501⟩,⟨⟨Z972,Z4165,Z972,Z972⟩,Z1629,Z2756,Z3759⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3927,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1181,Z1958,Z2908⟩,⟨⟨(R Z602 u5 5),Z4005,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1415,(R (R Z2274 u107 107) u112 112),Z3321⟩,⟨⟨Z845,Z4084,Z845,Z845⟩,Z1543,Z2648,Z3574⟩,⟨Z999,(R u106 Z1730 106),Z2794,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3860,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1054 u69 69),Z1825,Z2823⟩,⟨⟨Z424,Z3949,Z424,Z424⟩,Z1339,Z2011,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u70 Z677 70),Z4028,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1476 u89 89) u125 125),(R u48 Z2385 48),Z3388⟩,⟨⟨Z909,Z4110,Z909,Z909⟩,Z1575,Z2678,Z3632⟩⟩,⟨⟨⟨Z188,Z3885,Z188,Z188⟩,(R u70 Z1100 70),Z1866,Z2847⟩,⟨⟨Z495,Z3971,Z495,Z495⟩,Z1378,(R u106 (R u105 Z2147 105) 106),Z3231⟩,⟨⟨(R u71 Z723 71),Z4047,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1508,(R (R (R Z2431 u107 107) u109 109) u112 112),Z3446⟩,⟨⟨Z945,Z4153,Z945,Z945⟩,(R Z1611 u64 64),(R (R Z2721 u49 49) u61 61),Z3719⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3909,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1150 71),(R u6 Z1921 6),(R Z2883 u64 64)⟩,⟨⟨Z575,Z3987,Z575,Z575⟩,Z1395,(R u48 (R u43 Z2228 43) 48),Z3297⟩,⟨⟨Z766,(R Z4068 u109 109),Z766,Z766⟩,Z1529,(R (R Z2616 u49 49) u59 59),Z3512⟩,⟨Z976,Z1637,Z2760,Z3763⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3931,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1210,(R u7 Z1968 7),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z633,Z4009,Z633,Z633⟩,Z1419,(R (R Z2299 u41 41) u61 61),Z3335⟩,⟨⟨Z856,Z4088,Z856,Z856⟩,Z1549,Z2652,Z3579⟩,⟨Z1003,(R u43 Z1748 43),(R Z2804 u114 114),Z3808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3825,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1019,(R u43 Z1760 43),Z2809⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3936,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1290 u25 25),(R u7 Z1978 7),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨(R u6 Z648 6),Z4014,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1426,(R u48 Z2331 48),Z3353⟩,⟨⟨Z876,Z4096,Z876,Z876⟩,Z1562,Z2657,Z3598⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3866,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1073 6),Z1841,Z2835⟩,⟨⟨(R u106 Z463 106),Z3954,(R u106 Z463 106),(R u106 Z463 106)⟩,Z1353,(R u48 Z2025 48),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u7 Z691 7),Z4033,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1481,(R u48 Z2390 48),Z3415⟩,⟨⟨Z921,(R Z4135 u109 109),Z921,Z921⟩,Z1582,Z2683,Z3654⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3898,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1118 7),Z1881,Z2857⟩,⟨⟨Z533,Z3976,Z533,Z533⟩,Z1383,(R u106 Z2158 106),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u71 Z732 71),(R Z4054 u109 109),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1514,(R (R u48 Z2456 48) u64 64),Z3469⟩,⟨⟨Z951,Z4158,Z951,Z951⟩,Z1617,(R (R Z2748 u113 113) u125 125),Z3735⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3914,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1163,(R u70 Z1941 70),Z2888⟩,⟨⟨Z581,Z3992,Z581,Z581⟩,Z1407,(R u48 Z2240 48),Z3308⟩,⟨⟨(R u1 Z795 1),Z4074,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1535,Z2639,Z3531⟩,⟨Z982,(R u1 Z1653 1),Z2779,Z3783⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3829,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,Z1035,(R (R Z1794 u97 97) u107 107),Z2813⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3942,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1312,(R u71 Z1997 71),Z3095⟩,⟨⟨(R u70 Z664 70),Z4018,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1436,(R u48 Z2345 48),Z3376⟩,⟨⟨(R Z897 u114 114),Z4100,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1566,Z2661,Z3615⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3875,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1086 70),Z1848,Z2839⟩,⟨⟨(R u43 Z478 43),(R Z3962 u109 109),(R u43 Z478 43),(R u43 Z478 43)⟩,(R (R Z1371 u89 89) u123 123),Z2040,Z3204⟩,⟨⟨(R u7 Z703 7),(R Z4039 u109 109),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1485,(R u43 Z2395 43),Z3434⟩,⟨⟨Z929,(R Z4139 u109 109),Z929,Z929⟩,Z1587,(R Z2694 u114 114),Z3663⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3902,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1129 7),Z1905,Z2865⟩,⟨⟨Z551,Z3980,Z551,Z551⟩,Z1387,(R (R u43 (R Z2191 u41 41) 43) u59 59),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u48 Z746 48),Z4059,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1519,(R (R u48 Z2461 48) u64 64),Z3491⟩,⟨⟨Z959,Z4162,Z959,Z959⟩,Z1622,Z2753,Z3742⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3922 u109 109),(R u71 Z301 71),(R u71 Z301 71)⟩,Z1174,(R u70 Z1950 70),Z2899⟩,⟨⟨Z596,(R Z4002 u114 114),Z596,Z596⟩,Z1412,(R u106 Z2264 106),Z3318⟩,⟨⟨(R u65 Z824 65),Z4078,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1539,(R Z2645 u123 123),Z3564⟩,⟨Z992,Z1705,Z2787,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3854,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1048,Z1820,Z2819⟩,⟨⟨(R u1 Z379 1),Z3946,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z2003 71),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u70 Z673 70),(R Z4025 u114 114),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1456,(R (R Z2379 u109 109) u112 112),Z3384⟩,⟨⟨Z903,Z4107,Z903,Z903⟩,Z1571,Z2665,Z3619⟩⟩,⟨⟨⟨Z162,Z3882,Z162,Z162⟩,(R u70 Z1095 70),Z1852,Z2844⟩,⟨⟨(R u43 Z487 43),Z3968,(R u43 Z487 43),(R u43 Z487 43)⟩,Z1375,(R Z2062 u112 112),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u71 Z717 71),Z4044,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1496,(R u43 Z2401 43),Z3441⟩,⟨⟨Z937,(R Z4150 u114 114),Z937,Z937⟩,Z1608,Z2700,Z3696⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3906,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1144 71),(R u6 Z1915 6),(R Z2880 u64 64)⟩,⟨⟨Z562,Z3984,Z562,Z562⟩,Z1392,(R (R u43 Z2195 43) u59 59),Z3292⟩,⟨⟨(R u48 Z755 48),Z4063,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1525,(R Z2564 u49 49),Z3505⟩,⟨⟨Z973,Z4166,Z973,Z973⟩,Z1634,Z2757,Z3760⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3928,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1186,(R u7 Z1962 7),Z2909⟩,⟨⟨(R (R (R Z628 u69 69) u73 73) u109 109),Z4006,(R (R (R Z628 u69 69) u73 73) u109 109),(R (R (R Z628 u69 69) u73 73) u109 109)⟩,Z1416,Z2278,Z3327⟩,⟨⟨Z846,Z4085,Z846,Z846⟩,Z1544,Z2649,Z3575⟩,⟨Z1000,(R (R Z1742 u97 97) u114 114),(R Z2800 u114 114),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3861,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1057,Z1828,Z2824⟩,⟨⟨(R Z446 u42 42),Z3950,(R Z446 u42 42),(R Z446 u42 42)⟩,(R (R Z1344 u25 25) u59 59),(R u48 Z2016 48),(R Z3104 u122 122)⟩,⟨⟨(R u70 Z679 70),Z4029,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1477 u89 89) u125 125),(R u48 Z2386 48),Z3390⟩,⟨⟨Z911,Z4111,Z911,Z911⟩,Z1576,Z2679,Z3635⟩⟩,⟨⟨⟨Z189,Z3886,Z189,Z189⟩,(R u70 Z1102 70),Z1869,Z2849⟩,⟨⟨Z506,Z3972,Z506,Z506⟩,Z1379,(R u106 (R u105 Z2148 105) 106),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z726 71),Z4048,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1509,(R u48 Z2436 48),Z3460⟩,⟨⟨Z947,Z4154,Z947,Z947⟩,(R Z1612 u64 64),(R (R Z2722 u49 49) u61 61),Z3721⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3910,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1152 71),(R u6 Z1923 6),(R Z2884 u64 64)⟩,⟨⟨Z577,Z3988,Z577,Z577⟩,Z1402,(R u48 (R u43 Z2229 43) 48),Z3299⟩,⟨⟨(R Z787 u112 112),(R Z4070 u114 114),(R Z787 u112 112),(R Z787 u112 112)⟩,Z1530,(R (R Z2618 u49 49) u59 59),Z3514⟩,⟨Z977,Z1638,Z2764,Z3764⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3932,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1212,(R u7 Z1971 7),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R u6 Z635 6),Z4010,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1420,(R Z2300 u61 61),Z3337⟩,⟨⟨Z858,Z4089,Z858,Z858⟩,Z1550,Z2653,Z3591⟩,⟨Z1004,(R u43 Z1751 43),(R Z2805 u114 114),Z3809⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3826,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1022,(R u43 Z1763 43),Z2810⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3937,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1306,(R u71 Z1991 71),Z3052⟩,⟨⟨(R u6 Z650 6),Z4015,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1428,(R u48 Z2332 48),Z3372⟩,⟨⟨Z882,Z4097,Z882,Z882⟩,Z1563,Z2658,Z3602⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3868,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1074 6),Z1842,Z2836⟩,⟨⟨(R u106 Z466 106),Z3955,(R u106 Z466 106),(R u106 Z466 106)⟩,Z1356,(R u48 Z2028 48),Z3198⟩,⟨⟨(R u7 Z694 7),Z4034,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1482,(R u48 Z2392 48),Z3422⟩,⟨⟨Z924,(R Z4136 u109 109),Z924,Z924⟩,Z1583,Z2690,Z3656⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3899,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u7 Z1120 7),(R (R (R Z1900 u69 69) u97 97) u109 109),Z2858⟩,⟨⟨Z542,Z3977,Z542,Z542⟩,Z1384,(R u106 Z2161 106),Z3245⟩,⟨⟨Z739,(R Z4056 u114 114),Z739,Z739⟩,Z1516,(R (R u48 Z2458 48) u64 64),Z3471⟩,⟨⟨Z952,Z4159,Z952,Z952⟩,Z1618,(R Z2750 u125 125),Z3737⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3915,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1168,(R u70 Z1944 70),Z2889⟩,⟨⟨Z584,(R Z3997 u109 109),Z584,Z584⟩,Z1408,(R u48 Z2241 48),(R Z3314 u112 112)⟩,⟨⟨(R u1 Z804 1),Z4075,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1536,(R (R Z2641 u113 113) u123 123),Z3545⟩,⟨Z984,(R (R Z1661 u41 41) u49 49),Z2781,Z3784⟩⟩⟩,⟨⟨⟨⟨Z35,Z3830,Z35,Z35⟩,Z1037,(R (R Z1798 u97 97) u107 107),Z2814⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3943,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z1999 71),Z3096⟩,⟨⟨(R u70 Z667 70),Z4019,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1450 u25 25) u61 61),(R Z2354 u42 42),Z3378⟩,⟨⟨Z898,Z4101,Z898,Z898⟩,Z1567,Z2662,Z3616⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3879,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1089 70),Z1849,Z2840⟩,⟨⟨Z480,(R Z3965 u114 114),Z480,Z480⟩,(R (R Z1372 u89 89) u123 123),Z2049,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u7 Z706 7),(R Z4041 u114 114),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1492,Z2396,Z3436⟩,⟨⟨Z931,(R Z4147 u114 114),Z931,Z931⟩,Z1589,(R Z2695 u114 114),Z3670⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3903,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1130 7),(R u6 Z1909 6),Z2869⟩,⟨⟨Z552,Z3981,Z552,Z552⟩,Z1388,(R u43 (R Z2192 u41 41) 43),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u48 Z749 48),Z4060,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1520,(R u58 Z2559 58),Z3498⟩,⟨⟨Z960,Z4163,Z960,Z960⟩,Z1623,Z2754,Z3756⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3925 u114 114),(R u71 Z302 71),(R u71 Z302 71)⟩,Z1176,(R u70 Z1951 70),Z2906⟩,⟨⟨Z599,Z4003,Z599,Z599⟩,Z1413,(R u106 Z2265 106),Z3319⟩,⟨⟨(R u65 Z830 65),(R Z4081 u109 109),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1540,(R (R Z2646 u113 113) u123 123),Z3566⟩,⟨Z993,(R Z1715 u42 42),Z2788,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3858,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1051 u69 69),Z1823,Z2820⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3947,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R Z1321 u122 122),(R u71 Z2004 71),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u70 Z674 70),Z4026,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1457,Z2382,Z3385⟩,⟨⟨Z905,Z4108,Z905,Z905⟩,Z1572,Z2666,Z3620⟩⟩,⟨⟨⟨Z164,Z3883,Z164,Z164⟩,(R u70 Z1097 70),Z1860,Z2845⟩,⟨⟨(R u43 Z490 43),Z3969,(R u43 Z490 43),(R u43 Z490 43)⟩,Z1376,(R u106 (R u105 Z2144 105) 106),(R Z3210 u122 122)⟩,⟨⟨(R u71 Z720 71),Z4045,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1497,(R (R (R Z2429 u107 107) u109 109) u112 112),Z3443⟩,⟨⟨Z939,(R Z4151 u114 114),Z939,Z939⟩,(R Z1609 u64 64),Z2703,Z3716⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3907,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1146 71),(R u6 Z1918 6),(R Z2881 u64 64)⟩,⟨⟨Z567,Z3985,Z567,Z567⟩,Z1393,(R (R u43 (R Z2196 u41 41) 43) u59 59),Z3294⟩,⟨⟨(R u48 Z758 48),Z4064,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1526,Z2594,Z3508⟩,⟨⟨Z974,Z4167,Z974,Z974⟩,Z1635,Z2758,Z3761⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3929,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1204,(R u7 Z1965 7),Z2910⟩,⟨⟨(R (R (R Z631 u69 69) u73 73) u109 109),Z4007,(R (R (R Z631 u69 69) u73 73) u109 109),(R (R (R Z631 u69 69) u73 73) u109 109)⟩,Z1417,Z2285,Z3328⟩,⟨⟨Z847,Z4086,Z847,Z847⟩,Z1546,Z2650,Z3577⟩,⟨Z1001,Z1746,(R Z2801 u114 114),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3862,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1060 6),Z1830,Z2832⟩,⟨⟨(R Z447 u42 42),Z3951,(R Z447 u42 42),(R Z447 u42 42)⟩,(R (R Z1345 u25 25) u59 59),(R u48 Z2019 48),Z3158⟩,⟨⟨Z682,Z4030,Z682,Z682⟩,(R Z1478 u125 125),(R u48 (R u43 Z2387 43) 48),Z3405⟩,⟨⟨Z913,Z4112,Z913,Z913⟩,Z1578,Z2680,Z3641⟩⟩,⟨⟨⟨Z190,Z3895,Z190,Z190⟩,(R u70 Z1103 70),(R Z1875 u5 5),Z2850⟩,⟨⟨(R (R Z522 u73 73) u107 107),Z3973,(R (R Z522 u73 73) u107 107),(R (R Z522 u73 73) u107 107)⟩,Z1380,(R u106 (R u105 Z2150 105) 106),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z727 71),Z4049,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1511,(R u48 Z2439 48),Z3462⟩,⟨⟨Z948,Z4155,Z948,Z948⟩,(R Z1613 u64 64),(R (R Z2726 u49 49) u61 61),Z3722⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3911,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1153 71),(R u70 Z1935 70),(R Z2885 u64 64)⟩,⟨⟨Z578,Z3989,Z578,Z578⟩,Z1403,(R u48 (R u43 Z2230 43) 48),Z3301⟩,⟨⟨(R Z789 u112 112),Z4071,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1531,(R (R Z2620 u49 49) u59 59),Z3515⟩,⟨Z979,Z1639,Z2765,Z3775⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3933,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1213,(R u7 Z1974 7),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R u6 Z638 6),Z4011,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1421,(R (R Z2301 u41 41) u61 61),Z3339⟩,⟨⟨Z860,Z4090,Z860,Z860⟩,Z1552,Z2654,Z3593⟩,⟨Z1009,Z1752,Z2806,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3827,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1025 u5 5),Z1769,Z2811⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3938,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1307,(R u71 Z1993 71),(R u58 Z3066 58)⟩,⟨⟨(R u6 Z651 6),Z4016,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1430,(R u48 Z2333 48),Z3373⟩,⟨⟨(R Z894 u114 114),Z4098,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1564,Z2659,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3873,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1077 6),Z1846,Z2837⟩,⟨⟨(R Z468 u73 73),Z3956,(R Z468 u73 73),(R Z468 u73 73)⟩,Z1365,Z2034,Z3199⟩,⟨⟨(R u7 Z697 7),Z4035,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1483,(R u43 Z2393 43),Z3432⟩,⟨⟨Z926,(R Z4137 u109 109),Z926,Z926⟩,Z1584,Z2691,Z3658⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3900,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u7 Z1122 7),(R (R (R Z1903 u69 69) u97 97) u109 109),Z2859⟩,⟨⟨Z549,Z3978,Z549,Z549⟩,Z1385,(R (R u106 Z2169 106) u122 122),Z3246⟩,⟨⟨(R u48 Z743 48),Z4057,(R u48 Z743 48),(R u48 Z743 48)⟩,Z1517,(R (R u48 Z2459 48) u64 64),Z3472⟩,⟨⟨Z954,Z4160,Z954,Z954⟩,Z1620,(R (R Z2751 u113 113) u125 125),Z3739⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3916,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1170,(R u70 Z1946 70),Z2890⟩,⟨⟨Z590,(R Z3998 u109 109),Z590,Z590⟩,Z1410,(R u48 Z2242 48),(R Z3315 u112 112)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4076,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1537,(R (R Z2642 u113 113) u123 123),Z3546⟩,⟨Z990,Z1693,Z2782,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3831,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1039,Z1799,Z2815⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3944,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z2000 71),Z3097⟩,⟨⟨(R u70 Z668 70),Z4020,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1451 u25 25) u61 61),(R u106 Z2372 106),Z3380⟩,⟨⟨Z900,(R Z4104 u109 109),Z900,Z900⟩,Z1569,Z2663,Z3617⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3880,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1091 70),Z1850,Z2841⟩,⟨⟨(R u43 Z481 43),(R Z3966 u114 114),(R u43 Z481 43),(R u43 Z481 43)⟩,(R Z1373 u123 123),(R Z2059 u112 112),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z709,Z4042,Z709,Z709⟩,Z1493,Z2398,Z3437⟩,⟨⟨Z933,(R Z4148 u114 114),Z933,Z933⟩,Z1595,(R Z2696 u114 114),Z3689⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3904,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1139 71),(R u6 Z1912 6),Z2875⟩,⟨⟨Z553,Z3982,Z553,Z553⟩,Z1389,(R (R u43 (R Z2193 u41 41) 43) u59 59),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z751,Z4061,Z751,Z751⟩,Z1522,Z2560,Z3500⟩,⟨⟨Z961,Z4164,Z961,Z961⟩,Z1626,Z2755,Z3758⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z3926 u114 114),(R u71 Z303 71),(R u71 Z303 71)⟩,Z1178,Z1952,Z2907⟩,⟨⟨(R Z601 u5 5),Z4004,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1414,Z2269,Z3320⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4083 u114 114),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1541,Z2647,Z3572⟩,⟨Z998,(R Z1718 u42 42),Z2793,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3859,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1053 u69 69),Z1824,Z2821⟩,⟨⟨Z421,Z3948,Z421,Z421⟩,Z1322,Z2005,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u70 Z676 70),Z4027,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1468,(R u48 (R u43 Z2383 43) 48),Z3386⟩,⟨⟨Z907,Z4109,Z907,Z907⟩,Z1573,Z2667,Z3625⟩⟩,⟨⟨⟨Z187,Z3884,Z187,Z187⟩,(R u70 Z1099 70),Z1863,Z2846⟩,⟨⟨(R u43 Z493 43),Z3970,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1377,(R u106 (R u105 Z2145 105) 106),Z3211⟩,⟨⟨(R u71 Z721 71),Z4046,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1506,(R (R (R Z2430 u107 107) u109 109) u112 112),Z3445⟩,⟨⟨Z942,(R Z4152 u114 114),Z942,Z942⟩,(R Z1610 u64 64),Z2710,Z3718⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3908,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1148 71),(R u6 Z1920 6),Z2882⟩,⟨⟨Z574,Z3986,Z574,Z574⟩,Z1394,Z2223,Z3295⟩,⟨⟨Z760,Z4065,Z760,Z760⟩,Z1528,(R (R Z2615 u49 49) u59 59),Z3510⟩,⟨Z975,Z1636,Z2759,Z3762⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3930,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1207,(R u7 Z1967 7),Z2911⟩,⟨⟨(R (R (R Z632 u69 69) u73 73) u109 109),Z4008,(R (R (R Z632 u69 69) u73 73) u109 109),(R (R (R Z632 u69 69) u73 73) u109 109)⟩,Z1418,(R (R Z2297 u41 41) u61 61),Z3333⟩,⟨⟨Z849,Z4087,Z849,Z849⟩,Z1547,Z2651,Z3578⟩,⟨Z1002,Z1747,(R Z2802 u114 114),Z3806⟩⟩⟩,⟨⟨⟨⟨Z88,Z3863,Z88,Z88⟩,(R u6 Z1065 6),Z1833,Z2833⟩,⟨⟨Z459,Z3952,Z459,Z459⟩,(R (R Z1346 u25 25) u59 59),(R u48 Z2022 48),(R u58 Z3176 58)⟩,⟨⟨Z686,Z4031,Z686,Z686⟩,(R (R Z1479 u89 89) u125 125),(R u48 (R u43 Z2388 43) 48),Z3408⟩,⟨⟨Z916,(R (R Z4133 u109 109) u114 114),Z916,Z916⟩,Z1579,Z2681,Z3651⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3896,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1113 7),(R Z1876 u5 5),Z2855⟩,⟨⟨(R (R Z526 u73 73) u107 107),Z3974,(R (R Z526 u73 73) u107 107),(R (R Z526 u73 73) u107 107)⟩,Z1381,(R u106 (R u105 Z2152 105) 106),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z729 71),Z4050,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1512,(R u48 Z2446 48),Z3463⟩,⟨⟨Z949,Z4156,Z949,Z949⟩,Z1614,Z2730,Z3724⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3912,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1155 71),(R u70 Z1938 70),Z2886⟩,⟨⟨Z579,Z3990,Z579,Z579⟩,Z1404,(R u43 Z2232 43),Z3303⟩,⟨⟨(R Z790 u112 112),Z4072,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1533,Z2626,Z3517⟩,⟨Z980,(R u1 Z1644 1),Z2766,Z3776⟩⟩,⟨⟨⟨Z315,Z3934,Z315,Z315⟩,Z1269,(R u7 Z1976 7),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R u6 Z642 6),Z4012,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1422,(R (R Z2302 u41 41) u61 61),Z3341⟩,⟨⟨Z866,(R Z4093 u109 109),Z866,Z866⟩,Z1553,Z2655,Z3595⟩,⟨Z1011,(R u43 Z1754 43),Z2807,Z3817⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
